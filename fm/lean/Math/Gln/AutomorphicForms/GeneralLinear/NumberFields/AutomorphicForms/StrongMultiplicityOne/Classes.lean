import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Orthogonality
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MultOne
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous RightTranslationOperator₂ IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev IsModulus₂ AdeleTopologyProperties IsChar)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant mu0 cv)
open GeneralLinearForms.GodementJacquet (ip n2)
open GeneralLinearForms.ClassicalMaassForms (Good tw)
variable [AdeleTopologyProperties k]

namespace CuspFormClasses
open TranslateOrthogonality
omit [AdeleTopologyProperties k] in
theorem symm {φ ψ : G k n → ℂ} (h : Agree φ ψ) : Agree ψ φ := h.mono fun _ ⟨a, x, y⟩ => ⟨a, y, x⟩
omit [AdeleTopologyProperties k] in
theorem trans {φ ψ χ : G k n → ℂ} (h0 : ψ ≠ 0) (h : Agree φ ψ) (h' : Agree ψ χ) : Agree φ χ :=
  (h.and h').mono fun v ⟨⟨a, x, y⟩, b, z, t⟩ => ⟨a, x, GeneralLinearForms.Main.Top.satake_parameters_unique k v n ψ b a h0 z y ▸ t⟩
theorem agree_of_inner_ne_zero (hn : 0 < n) {φ ψ : AdelicBoundedContinuous k n} (hφ : φ ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))) (hψ : ψ ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))) (h : ip φ ψ ≠ 0)
    (s : ∀ᶠ v in cofinite, ∃ a, Sat v φ a) (t : ∀ᶠ v in cofinite, ∃ a, Sat v ψ a) : Agree ⇑φ ⇑ψ :=
  (s.and t).mono fun v ⟨⟨a, x⟩, b, y⟩ => by
    obtain rfl : a = b := by
      by_contra ne
      exact h (GeneralLinearForms.Main.Top.s_GodementJacquet_St_orth k n φ ψ v a b hn ⟨φ.continuous, ⟨_, φ.norm_coe_le_norm⟩, hφ.1.1, hφ.2⟩
        ⟨ψ.continuous, ⟨_, ψ.norm_coe_le_norm⟩, hψ.1.1, hψ.2⟩ x y ne)
    exact ⟨a, x, y⟩
end CuspFormClasses
open TranslateOrthogonality CuspFormClasses in
theorem cls (hn : 0 < n) (hr : St_reg k n) (hp : St_perp k n) (hb : BipolarKernelExistence k n) : St_cls k n := by
  intro f hf hZ V w hw w0
  have hC : {φ : AdelicBoundedContinuous k n | IsCuspForm ⇑φ ∧ IsPositiveScalarInvariant φ ∧ Agree ⇑f ⇑φ} ⊆ CentralInvariantCuspForms := fun φ h => ⟨(GeneralLinearForms.Main.Top.adelicAnalysis_cusp_holds k n φ).1 h.1, h.2.1⟩
  have VZ : V ⊆ CentralInvariantCuspForms := perp_subset_centralInvariantCuspForms _
  have gV : IsCarrierOfGoodSubmodule V := (hp _ (perp_subset_centralInvariantCuspForms _)).1
  have lev : ∀ e ∈ V, IsEigenform ⇑e → (∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M ⇑e) → Agree ⇑f ⇑e := fun e he ei l => by
    by_contra ne
    suffices h : e ∈ perp {φ : AdelicBoundedContinuous k n | IsCuspForm ⇑φ ∧ IsPositiveScalarInvariant φ ∧ Agree ⇑f ⇑φ} from
      ei.1.ne (by rw [show e = 0 from inter_perp hn _ ⟨h, he⟩]; rfl)
    refine ⟨VZ he, fun φ hφ y => ?_⟩
    by_contra i
    obtain ⟨c, s, -⟩ := GeneralLinearForms.Main.Top.s_ClassAdmissibility_St_clX k ⟨n, hn, e, ei.1⟩ e y ⟨ei.1, ei.2.mono fun _ ⟨a, x⟩ => ⟨a, x, x⟩, l⟩
    have s' : Agree ⇑e ⇑(RightTranslationOperator₂ y e) := s
    exact ne (trans hφ.1.ne hφ.2.2 (symm (trans c.ne s' (agree_of_inner_ne_zero hn (rightTranslate_mem_ZZ (VZ he) y) (hC hφ) i
      (s'.mono fun _ ⟨a, _, x⟩ => ⟨a, x⟩) (hφ.2.2.mono fun _ ⟨a, _, x⟩ => ⟨a, x⟩)))))
  have hA : ({w} : Set (AdelicBoundedContinuous k n)) ⊆ V := Set.singleton_subset_iff.2 hw
  have le : perp (perp {w}) ⊆ V := (perp_anti (perp_anti hA)).trans (perp_perp_perp hn (perp_subset_centralInvariantCuspForms _)).subset
  refine ⟨le.antisymm fun u hu => ⟨VZ hu, fun p hq y => ?_⟩, fun ew => ?_⟩
  · have h0 : V ∩ perp {w} ⊆ {0} := fun x hx => by
      by_contra x0
      obtain ⟨e, he, ei, l, -⟩ := (hp _ (Set.inter_subset_left.trans VZ)).2.2.2 (isCarrierOfGoodSubmodule_inter gV (hp _ (hA.trans VZ)).1) x hx x0
      obtain ⟨e', he', ei', l', -⟩ := (hp _ (perp_subset_centralInvariantCuspForms _)).2.2.2 (hp _ (perp_subset_centralInvariantCuspForms _)).1 w (sub_perp_perp hn (hA.trans VZ) rfl) w0
      obtain ⟨y, hy⟩ := GeneralLinearForms.Main.Top.s_ClassAdmissibility_St_no k ⟨n, hn, f, hf.1⟩ e' e ⟨ei'.1, lev e' (le he') ei' l', l'⟩
        ⟨ei.1, lev e he.1 ei l, l⟩
      exact hy (he'.2 e he.2 y)
    obtain ⟨Λ, r, e⟩ := exists_regular_functional_eq_inner hn hr p
    rw [← e]
    refine ((hb V VZ gV).2 {w} hA h0 _ (rightTranslate_mem_of_isCarrierOfGoodSubmodule gV hu y)).1 Λ r ?_
    rintro _ rfl
    funext x
    rw [cf, e]
    exact orth_symm hn hq.1 (VZ hw) (hq.2 _ rfl) x
  · obtain ⟨e, he, ei, l, i⟩ := (hp V VZ).2.2.2 gV w hw w0
    exact trans ei.1.ne (lev e he ei l) (symm (agree_of_inner_ne_zero hn (VZ hw) (VZ he) i ew.2 ei.2))

end GeneralLinearForms.MultOne
