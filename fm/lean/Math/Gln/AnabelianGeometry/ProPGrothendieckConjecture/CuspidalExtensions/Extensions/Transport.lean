import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Shuffles
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.LiftConstruction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Part01

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
theorem xa_tr (hON : MarkedAutomorphismsLift) {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' B'' P E' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Pf F]
    [Group E] [TopologicalSpace E] [Pf E] [Group B'] [TopologicalSpace B'] [Group B''] [TopologicalSpace B''] [Group P] [TopologicalSpace P] [Pf P]
    [Group E'] [TopologicalSpace E'] [Pf E'] {χ : B →* ℤ_[p]ˣ} {M : Mx χ g n F E} {r : B' →* E} (A : AddedCusp M r P E') (hy : 2 < 2 * g + n)
    (r' : B'' →* E) (θ : B' →ₜ* B'') (hθ : Function.Bijective θ) (a : E) (ha : ∀ x, r' (θ x) = a * r x * a⁻¹) : Nonempty (AddedCusp M r' P E') := by
  obtain ⟨β₀, b1, b2, b3, s, b4⟩ := hON p g n P F (FilledGroupOfAddedCusp A hy) M.S (KernelConj M a) (χ (M.π a)) (continuous_kernelConj_apply M continuous_const continuous_id)
    (M.mark a _ (j_kernelConj M a)) A.old
  obtain ⟨β, hβ⟩ := exists_continuousMulEquiv_of_bijective_compact β₀.toMonoidHom b1 β₀.bijective
  replace b2 : ∀ q, A.φ (β q) = KernelConj M a (A.φ q) := fun q => by rw [hβ]; exact b2 q
  replace b3 : ∀ t, β (A.N.S.c (Fin.last n) (ofAdd t)) = A.N.S.c (Fin.last n) (ofAdd (χ (M.π a) * t)) := fun t => by rw [hβ]; exact b3 t
  replace b4 : ∀ i, IsConj (A.N.S.c (s i) (ofAdd (χ (M.π a) : ℤ_[p]))) (β (A.N.S.c i (ofAdd 1))) := fun i => by rw [hβ]; exact b4 i
  obtain ⟨c, hc⟩ := exists_conj_action_markedExtension A.N
  have hχ : ∀ x, χ (M.π (r' (θ x))) = χ (M.π (r x)) := fun x => by simp [ha]
  let f : E' →ₜ* E := ⟨(MulAut.conj a).toMonoidHom.comp A.f.toMonoidHom, (continuous_const.mul A.f.continuous).mul continuous_const⟩
  have hf : ∀ e, f e = a * A.f e * a⁻¹ := fun _ => rfl
  have fj : ∀ q, f (A.N.j (β.symm q)) = M.j (A.φ q) := fun q => by
    rw [hf, A.fj, ← j_kernelConj, ← b2, β.apply_symm_apply]
  have hb : ∀ e, M.π (f e) = M.π (r' (θ (A.N.π e))) := fun e => by simp [hf, ha, A.base]
  let N : Mx (χ.comp (M.π.toMonoidHom.comp r')) g (n + 1) P E' :=
    { S := A.N.S
      j := A.N.j.comp ⟨β.symm.toMulEquiv.toMonoidHom, β.symm.continuous_toFun⟩
      π := θ.comp A.N.π
      inj := A.N.inj.comp β.symm.injective
      surj := hθ.2.comp A.N.surj
      ex := fun e => by
        change θ (A.N.π e) = 1 ↔ ∃ q, A.N.j (β.symm q) = e
        rw [map_eq_one_iff θ hθ.1, A.N.ex]
        exact β.symm.surjective.exists
      mark := fun e σ hσ => by
        change ∀ q, A.N.j (β.symm (σ q)) = e * A.N.j (β.symm q) * e⁻¹ at hσ
        change A.N.S.HasCuspExponent σ (χ (M.π (r' (θ (A.N.π e)))))
        refine ⟨fun i => ?_, om_comp_eq_mul_om A σ ⟨(KernelConj M (f e)).toMonoidHom, continuous_kernelConj_apply M continuous_const continuous_id⟩ _ ?_ fun q => M.inj ?_⟩
        · have h1 : σ (A.N.S.c i (ofAdd 1)) = β (c e (β.symm (A.N.S.c i (ofAdd 1)))) := by
            rw [← β.symm_apply_eq]; exact A.N.inj (by rw [hσ, hc])
          obtain ⟨i, rfl⟩ := s.surjective i
          have h2 := isConj_map_of_isConj_cusp _ _ β _ (b4 i) ((χ (M.π a))⁻¹ : ℤ_[p]ˣ) _ (.refl _)
          rw [Units.mul_inv] at h2
          have h3 := (β.symm.toMulEquiv.toMonoidHom.map_isConj h2).symm
          change IsConj (β.symm (β _)) (β.symm _) at h3
          rw [β.symm_apply_apply] at h3
          obtain ⟨k, hk⟩ := (A.N.mark e _ (hc e)).1 i
          have h4 := isConj_map_of_isConj_cusp _ _ β _ (b4 k) _ _ (isConj_map_of_isConj_cusp _ _ _ _ hk _ _ h3)
          rw [mul_left_comm, Units.mul_inv, mul_one] at h4
          rw [h1, hχ]
          exact ⟨_, h4⟩
        · rw [← hb]; exact M.mark _ _ (j_kernelConj M _)
        · change _ = M.j (KernelConj M (f e) (A.φ q))
          rw [j_kernelConj, ← fj, ← fj, hσ, map_mul, map_mul, map_inv] }
  refine ⟨⟨N, f, A.φ, fj, hb, A.onto, A.ker, A.old, A.orientationCompat, fun x => ?_⟩⟩
  obtain ⟨x, rfl⟩ := hθ.2 x
  obtain ⟨e, h1, rfl⟩ := exists_mem_subgroupD_proj_eq A x
  refine ⟨e, rfl, by rw [hf, ha, h1.1], ?_⟩
  have b5 : ∀ t, β.symm (A.N.S.c (Fin.last n) (ofAdd t)) = A.N.S.c (Fin.last n) (ofAdd ((((χ (M.π a))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * t)) := fun t => by
    rw [β.symm_apply_eq, b3, Units.mul_inv_cancel_left]
  change e * A.N.j (β.symm (A.N.S.c _ _)) * e⁻¹ = A.N.j (β.symm (A.N.S.c _ _))
  rw [← j_kernelConj, b5, b5, h1.2, hχ, mul_one, mul_comm]
theorem XA_of : MovingCuspExists₂ → MarkedAutomorphismsLift → AddedCuspTheoremProfiniteBase := by
  intro xb hON p _ g n K Ω _ _ _ _ _ B F E _ _ _ _ _ _ _ _ _ ρ M hg hρ h
  have := isProfiniteGroup_galoisGroup K Ω
  have := gal_int K Ω
  have key : ∀ w : {w : Ideal (𝓞 Ω) // w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w}, ∃ J : Subgroup (Ω ≃ₐ[K] Ω),
      J.relIndex (w.1.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E'),
      Nonempty (AddedCusp M ((J.comap ρ.toMonoidHom).comap M.π.toMonoidHom).subtype P E') := by
    rintro ⟨w, hw, hp⟩
    obtain ⟨w', J, hw', e, hJ, P, E', _, _, _, _, _, _, ⟨A⟩⟩ := h (w.comap (algebraMap (𝓞 K) (𝓞 Ω))) (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w)
      (by simpa [Ideal.mem_comap] using hp)
    obtain ⟨x, rfl⟩ := gal_trans K Ω w' w e
    obtain ⟨a, rfl⟩ := (hρ.comp M.surj) x
    refine ⟨J.map (MulAut.conj (ρ (M.π a))).toMonoidHom, ?_, P, E', _, _, inferInstance, _, _, inferInstance, ?_⟩
    · rwa [gal_inertia, Function.comp_apply, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj _).injective]
    · refine xa_tr hON A hg _ ⟨((MulAut.conj a).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun y => ⟨ρ (M.π y.1), y.2, show _ = ρ (M.π (a * y.1 * a⁻¹)) by simp⟩,
        ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _⟩ ⟨fun y z hz => ?_, fun y => ?_⟩ a fun _ => rfl
      · exact Subtype.ext ((MulAut.conj a).injective (congrArg Subtype.val hz))
      · refine ⟨⟨a⁻¹ * y.1 * a, ?_⟩, Subtype.ext ?_⟩
        · have h1 := Subgroup.mem_map_equiv.1 (show ρ (M.π y.1) ∈ J.map (MulAut.conj (ρ (M.π a))).toMonoidHom from y.2)
          change ρ (M.π _) ∈ J
          simpa using h1
        · change a * (a⁻¹ * y.1 * a) * a⁻¹ = y.1
          group
  choose J hJ hE using key
  have : Nonempty {w : Ideal (𝓞 Ω) // w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w} := by
    obtain ⟨v, hv, hp⟩ := gal_place K p
    obtain ⟨w, hw, rfl⟩ := gal_over K Ω v
    exact ⟨w, hw, by simpa [Ideal.mem_comap] using hp⟩
  exact xb p g n B F E _ _ M _ hg (filtration_AL_holds p _ B _ _ ρ J hρ ((local_subgroup_family_lemma_holds p _ _ _ _ (places_lemma_one_holds p K Ω)).2 J hJ)) hE
end ProPGrothendieck.CuspidalExtension
