import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.FilledGroup

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
theorem mem_filtration_of_commutator_mem₂ (hCI : NoInvariantFunctional) {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F : Type} [Group B] [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F)
    (h : 2 < 2 * g + n) {la : B →* ℤ_[p]ˣ} {ac : B →* MulAut F} (Γ : MeasureFilteredGroup₂ la ac) (a : B) (ha : a ∈ Γ.H 1)
    (hq : ∀ q, ∃ σ, la σ = 1 ∧ ac σ = MulAut.conj q ∧ ∀ j, a * σ * a⁻¹ * σ⁻¹ ∈ Γ.H j) (j : ℕ) : a ∈ Γ.H j := by
  induction j with
  | zero => exact Γ.anti 0 ha
  | succ j ih =>
    refine (Γ.ker j a ih).2 fun k φ => ?_
    have hadd := (Γ.ms j a ih).1 k
    have key := hCI p g n F S j k (AddMonoidHom.mk' (Γ.pr j a k) hadd) h (fun q φ ψ hψ => by
      obtain ⟨σ, h1, h2, h3⟩ := hq q
      change Γ.pr j a k φ = Γ.pr j a k ψ
      have h4 := Γ.mul j k φ _ (h3 j) _ ((Γ.no j).conj_mem a ih σ)
      rw [(Γ.ker j _ (h3 j)).1 (h3 _), zero_add, Γ.cj σ j a ih k φ ψ (fun t => by simp [h1, h2, hψ]),
        show a * σ * a⁻¹ * σ⁻¹ * (σ * a * σ⁻¹) = a * (σ * σ⁻¹) by group, mul_inv_cancel, mul_one] at h4
      exact h4) (φ - LocallyConstant.const _ (φ 1)) (sub_self (φ 1))
    change Γ.pr j a k _ = 0 at key
    have h5 := hadd (φ - LocallyConstant.const _ (φ 1)) (LocallyConstant.const _ (φ 1))
    rwa [sub_add_cancel, key, Γ.co j a ih, add_zero] at h5
theorem cuspConjugacy_KJ_of_GS_CI_CU : FilledCuspFiltrationLemma → NoInvariantFunctional → HyperbolicSurfaceCuspLemma → FunctionFieldExtensionLemma1 := by
  intro hGS hCI hCU p _ g n B F E _ _ _ _ _ _ _ _ _ χ M B' P E' _ _ _ _ _ _ _ _ _ r A x h hx hq
  obtain ⟨Bs, Γ, hB, hH, -⟩ := hGS p g n P F (FilledGroupOfAddedCusp A h)
  let ρ : LastCuspNormalisingLifts A →* Bs := (((KernelConj A.N).prod (((((KernelConj M).comp r).prod (χ.comp (M.π.toMonoidHom.comp r)))).comp
    A.N.π.toMonoidHom)).comp (LastCuspNormalisingLifts A).subtype).codRestrict Bs fun e => (hB _).2 (Bl_congr_kernelConj A A hCU h _ (filledGroup_N_refl A) e.1 e.2)
  have hρ : ∀ e, (ρ e).1 = (KernelConj A.N e.1, KernelConj M (r (A.N.π e.1)), χ (M.π (r (A.N.π e.1)))) := fun _ => rfl
  obtain ⟨e, he, rfl⟩ := exists_mem_subgroupD_proj_eq A x
  have key := mem_filtration_of_commutator_mem₂ hCI M.S h Γ (ρ ⟨e, he⟩) ?_ ?_
  · obtain ⟨t, ht⟩ := (hH _).1 key
    have h1 : KernelConj A.N e = MulAut.conj (A.N.S.c (Fin.last n) (ofAdd t)) := congrArg Prod.fst ht
    refine ⟨hx, (A.N.j (A.N.S.c (Fin.last n) (ofAdd t)))⁻¹ * e, by simp [Mx_proj_comp_j], ?_, fun q => ?_⟩
    · rw [map_mul, map_inv, A.fj, phi_last_cusp_generator_eq_one, he.1, hx]; simp
    · have h2 := j_kernelConj A.N e q
      rw [h1, MulAut.conj_apply, map_mul, map_mul, map_inv] at h2
      change _ * _ = _ * _
      rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 h2.symm]
      group
  · rw [Γ.one]
    refine ⟨MonoidHom.mem_ker.2 ?_, MonoidHom.mem_ker.2 ?_⟩
    · change χ (M.π (r (A.N.π e))) = 1
      simp [hx]
    · change KernelConj M (r (A.N.π e)) = 1
      simp [hx]
  · intro q
    obtain ⟨y, hy, h1, z, h2, -, h3⟩ := hq q
    obtain ⟨d, hd, rfl⟩ := exists_mem_subgroupD_proj_eq A y
    refine ⟨ρ ⟨d, hd⟩, ?_, ?_, (hH _).2 ?_⟩
    · change χ (M.π (r (A.N.π d))) = 1
      rw [hy, Mx_proj_comp_j, map_one]
    · change KernelConj M (r (A.N.π d)) = _
      rw [hy, kernelConj_j_eq_conj]
    · rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
      generalize hw : (⟨e, he⟩ * ⟨d, hd⟩ * ⟨e, he⟩⁻¹ * ⟨d, hd⟩⁻¹ : LastCuspNormalisingLifts A) = w
      have h4 : A.N.π w.1 = A.N.π z := by rw [h2, ← hw]; simp
      rw [← h2, ← h4] at h1
      obtain ⟨s, hs⟩ := (A.N.ex (w.1 * z⁻¹)).1 (by simp [h4])
      have h5 : KernelConj A.N z = 1 := by
        ext u; apply A.N.inj; rw [j_kernelConj, (h3 u).eq]; simp
      have h6 : KernelConj A.N w.1 = MulAut.conj s := by rw [← kernelConj_j_eq_conj A.N, hs, map_mul, map_inv, h5, inv_one, mul_one]
      have h7 := w.2.2 1
      rw [h6, h1, map_one M.π, map_one χ, Units.val_one, mul_one] at h7
      obtain ⟨t, ht⟩ := ((hCU p g (n + 1) P A.N.S (by omega)).2.2 (Fin.last n)).2.1 s (mul_inv_eq_iff_eq_mul.1 h7)
      refine ⟨toAdd t, ?_⟩
      rw [hρ, h6, h1, ht, map_one M.π, map_one χ, map_one (KernelConj M)]
      rfl
end ProPGrothendieck.CuspidalExtension
