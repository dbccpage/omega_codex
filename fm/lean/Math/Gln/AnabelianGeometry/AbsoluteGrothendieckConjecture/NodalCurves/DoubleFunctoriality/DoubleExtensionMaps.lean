import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleExtension

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

section
variable {p : ℕ} [Fact p.Prime]
  {F D F' D' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] [CompactSpace D'] [T2Space D']
  [TotallyDisconnectedSpace D']
  {n G G' : ℕ} {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F}
  {t : Fin n → D} {c0 : Fin n}
  {x' : Fin n → F'} {A' B' : Fin G' → (⊤ : Subgroup D')} {j j' : F' →* D'} {r' : D' →* F'}
  {t' : Fin n → D'} {c0' : Fin n}

theorem exists_hom_doubles_with_leftInverse (hD : Dbl p x A B i i' r t c0) (hD' : Dbl p x' A' B' j j' r' t' c0') (φ : F ≃* F')
    (hφ : Continuous φ) (u : ℤ_[p]ˣ) (f : Fin n → F') (hf : ∀ c, IsPadicPower₄ p (x' c) u ((f c)⁻¹ * φ (x c) * f c)) :
    ∃ (h : D →* D') (h' : D' →* D) (s : D'), Continuous h ∧ Continuous h' ∧ (∀ z, h' (h z) = z) ∧
      (∀ z, h (i z) = j (φ z)) ∧ ∀ z, h (i' z) = s * j' (φ z) * s⁻¹ := by
  have hφs : Continuous φ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) hφ
  obtain ⟨h, ⟨hc, hi, hi', ht⟩, -⟩ := hD.2.2.2.2.2.2.2.2.2.1 D' hD'.1 (j.comp φ.toMonoidHom)
    ((MulAut.conj (fn_tau j j' t' f c0)).toMonoidHom.comp (j'.comp φ.toMonoidHom))
    (fun c => fn_tau j j' t' f c * (fn_tau j j' t' f c0)⁻¹)
    (hD'.2.2.1.comp hφ) ((continuous_const.mul (hD'.2.2.2.1.comp hφ)).mul continuous_const)
    (mul_inv_cancel _) (fun c => by
      have key := fn_dpow hD' c (hf c)
      simp only [map_mul, map_inv] at key
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, fn_tau]
      calc j (φ (x c)) = j (f c) * ((j (f c))⁻¹ * j (φ (x c)) * j (f c)) * (j (f c))⁻¹ := by group
        _ = _ := by rw [key]; group)
  obtain ⟨h', ⟨hc', hi2, hi2', ht2⟩, -⟩ := hD'.2.2.2.2.2.2.2.2.2.1 D hD.1 (i.comp φ.symm.toMonoidHom)
    ((MulAut.conj ((i (φ.symm (f c0')))⁻¹ * t c0' * i' (φ.symm (f c0')))).toMonoidHom.comp
      (i'.comp φ.symm.toMonoidHom))
    (fun c => (i (φ.symm (f c)))⁻¹ * t c * i' (φ.symm (f c)) *
      ((i (φ.symm (f c0')))⁻¹ * t c0' * i' (φ.symm (f c0')))⁻¹)
    (hD.2.2.1.comp hφs) ((continuous_const.mul (hD.2.2.2.1.comp hφs)).mul continuous_const)
    (mul_inv_cancel _) (fun c => by
      have h1 := padicPower_conj (φ.symm (f c)) (padicPower_map (φ.symm : F' →* F) hφs (padicPower_symm (hf c)))
      simp only [MonoidHom.coe_coe, map_mul, map_inv, MulEquiv.symm_apply_apply] at h1
      rw [show φ.symm (f c) * ((φ.symm (f c))⁻¹ * x c * φ.symm (f c)) * (φ.symm (f c))⁻¹ = x c by
        group] at h1
      have key := fn_dpow hD c h1
      simp only [map_mul, map_inv] at key
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      calc i (φ.symm (x' c)) = (i (φ.symm (f c)))⁻¹ *
            (i (φ.symm (f c)) * i (φ.symm (x' c)) * (i (φ.symm (f c)))⁻¹) * i (φ.symm (f c)) := by group
        _ = _ := by rw [key]; group)
  have ht0 : t c0 = 1 := hD.2.2.2.2.2.2.2.1
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hi hi' hi2 hi2'
  obtain ⟨h0, -, huniq⟩ := hD.2.2.2.2.2.2.2.2.2.1 D hD.1 i i' t hD.2.2.1 hD.2.2.2.1 ht0
    hD.2.2.2.2.2.2.2.2.1
  have e2 := huniq (MonoidHom.id D) ⟨continuous_id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have e1 := huniq (h'.comp h) ⟨hc'.comp hc, fun z => ?_, fun z => ?_, fun c => ?_⟩
  · have e := e1.trans e2.symm
    refine ⟨h, h', fn_tau j j' t' f c0, hc, hc', fun z => DFunLike.congr_fun e z, hi, hi'⟩
  · simp only [MonoidHom.comp_apply, hi, hi2, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  · simp only [MonoidHom.comp_apply, hi', hi2, hi2', ht2, map_mul, map_inv, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, MulAut.conj_apply, fn_tau, ht0]
    group
  · simp only [MonoidHom.comp_apply, ht, hi2, hi2', ht2, map_mul, map_inv, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, fn_tau, ht0]
    group
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
