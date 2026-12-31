import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.TwoIndependentHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_retract_closed_surfaceGroup (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hSG : AbsoluteGrothendieck.DeterminantFactorization.IsProPSurfaceGroup₂ p F) :
    ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : IsTopologicalGroup D) (_ : CompactSpace D)
      (_ : T2Space D) (_ : TotallyDisconnectedSpace D) (G : ℕ) (A B : Fin G → (⊤ : Subgroup D))
      (i : F →* D) (r : D →* F), ProP p D ∧ SurfSys p ⊤ G A B ∧ Continuous i ∧ Continuous r ∧
        ∀ z, r (i z) = z := by
  obtain ⟨hP, hsurf | ⟨g, n, α, β, x, hM⟩⟩ := hSG
  · obtain ⟨G, A, B, hS⟩ := hsurf
    exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      G, A, B, MonoidHom.id F, MonoidHom.id F, hP, hS, continuous_id, continuous_id, fun _ => rfl⟩
  · obtain ⟨D, i1, i2, i3, i4, i5, i6, A, B, i, i', r, t, c0, hD, -⟩ :=
      AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p F g n α β x hP hM
    exact ⟨D, i1, i2, i3, i4, i5, i6, _, A, B, i, r, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.2.1,
      hD.2.2.2.2.2.1⟩

theorem gr_hom_comap {F D : Type} [Group F] [TopologicalSpace F] [Group D] [TopologicalSpace D]
    (i : F →* D) (hi : Continuous i) {U : Subgroup D} {M : D → ℤ_[p]} (hM : IsHom p U M) :
    IsHom p (U.comap i) (fun x => M (i x)) :=
  ⟨hM.1.comp hi.continuousOn (fun _ hx => hx), fun x hx y hy => by
    simp only [map_mul]
    exact hM.2 _ hx _ hy⟩

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D]

theorem not_procyclic_of_surfSys {g : ℕ} {a b : Fin g → (⊤ : Subgroup D)} (hS : SurfSys p ⊤ g a b) :
    ¬ ∃ c : D, (⊤ : Subgroup D) ≤ Cyc c := by
  rintro ⟨c, hc⟩
  have hPg : IsPGroup p (Multiplicative (ZMod p × ZMod p)) := by
    intro w
    refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [pow_one, toAdd_pow, toAdd_one]
    ext <;> simp
  have hg : 0 < g := by have := hS.1; omega
  let α : Fin g → (Multiplicative (ZMod p × ZMod p)) := fun j => if j.val = 0 then Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) else 1
  let β : Fin g → (Multiplicative (ZMod p × ZMod p)) := fun j => if j.val = 0 then Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) else 1
  have hcomm : ∀ u v : (Multiplicative (ZMod p × ZMod p)), u * v * u⁻¹ * v⁻¹ = 1 := fun u v => by
    rw [mul_comm u v, mul_inv_cancel_right, mul_inv_cancel]
  have hrel : (List.ofFn fun j => α j * β j * (α j)⁻¹ * (β j)⁻¹).prod = 1 := by
    simp only [hcomm, List.ofFn_const]
    rw [List.prod_replicate, one_pow]
  obtain ⟨t, ⟨htl, hta, htb⟩, -⟩ := hS.2.2 (Multiplicative (ZMod p × ZMod p)) hPg α β hrel
  let f : D →* (⊤ : Subgroup D) :=
    { toFun := fun x => ⟨x, Subgroup.mem_top x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hf : Continuous f := continuous_id.subtype_mk _
  let t' : D →* (Multiplicative (ZMod p × ZMod p)) := t.comp f
  have ht'l : IsLocallyConstant t' := htl.comp_continuous hf
  let K : Subgroup D := (Subgroup.zpowers (t' c)).comap t'
  have hKc : IsClosed (K : Set D) := by
    rw [← isOpen_compl_iff]
    have := ht'l ((Subgroup.zpowers (t' c) : Set (Multiplicative (ZMod p × ZMod p)))ᶜ)
    rwa [Set.preimage_compl] at this
  have hcK : Cyc c ≤ K := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.cyc_le_of_isClosed₂ hKc
    (Subgroup.mem_comap.2 (Subgroup.mem_zpowers _))
  have h0 : (⟨0, hg⟩ : Fin g).val = 0 := rfl
  have ha : t' (a ⟨0, hg⟩ : D) = Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) := by
    show t ⟨(a ⟨0, hg⟩ : D), _⟩ = _
    rw [hta]
    simp [α]
  have hb : t' (b ⟨0, hg⟩ : D) = Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) := by
    show t ⟨(b ⟨0, hg⟩ : D), _⟩ = _
    rw [htb]
    simp [β]
  have h1 := hcK (hc (Subgroup.mem_top (a ⟨0, hg⟩ : D)))
  have h2 := hcK (hc (Subgroup.mem_top (b ⟨0, hg⟩ : D)))
  rw [Subgroup.mem_comap, ha, Subgroup.mem_zpowers_iff] at h1
  rw [Subgroup.mem_comap, hb, Subgroup.mem_zpowers_iff] at h2
  obtain ⟨k, hk⟩ := h1
  obtain ⟨m, hm⟩ := h2
  set v := Multiplicative.toAdd (t' c) with hvdef
  have e1 : (k : ZMod p) * v.1 = 1 := by
    have h := congrArg Multiplicative.toAdd hk
    rw [toAdd_zpow, toAdd_ofAdd] at h
    have h' := congrArg Prod.fst h
    simpa [zsmul_eq_mul] using h'
  have e2 : (k : ZMod p) * v.2 = 0 := by
    have h := congrArg Multiplicative.toAdd hk
    rw [toAdd_zpow, toAdd_ofAdd] at h
    have h' := congrArg Prod.snd h
    simpa [zsmul_eq_mul] using h'
  have e3 : (m : ZMod p) * v.2 = 1 := by
    have h := congrArg Multiplicative.toAdd hm
    rw [toAdd_zpow, toAdd_ofAdd] at h
    have h' := congrArg Prod.snd h
    simpa [zsmul_eq_mul] using h'
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_mul] at e1
    exact zero_ne_one e1
  have hv : v.2 = 0 := (mul_eq_zero.1 e2).resolve_left hk0
  rw [hv, mul_zero] at e3
  exact zero_ne_one e3
end

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
