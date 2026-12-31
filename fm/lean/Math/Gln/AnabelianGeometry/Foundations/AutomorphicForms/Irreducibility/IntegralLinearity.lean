import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Main
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {N N' : B.HDiv ka K} {φ F : Fam ka K k → Om}

theorem kn_of_kn_add (a : 0 ≤ N) (b : 0 ≤ N') {h : Fam ka K k} (hh : IsInPrincipalCongruenceLevel (N + N') h) : IsInPrincipalCongruenceLevel N h := fun V => cong_of_cong_add (a V) (b V) (hh V)
theorem cuspForm_level_add (h : IsCuspFormWithoutCentralCharacter N φ) (b : 0 ≤ N') : IsCuspFormWithoutCentralCharacter (N + N') φ :=
  ⟨add_nonneg h.1 b, h.2.1, fun g x hg hx => h.2.2.1 g x hg (kn_of_kn_add h.1 b hx), h.2.2.2⟩
theorem au_top_add_level (h : IsLeftRightInvariantOfLevel ⊤ N φ) (b : 0 ≤ N') : IsLeftRightInvariantOfLevel ⊤ (N + N') φ :=
  ⟨add_nonneg h.1 b, fun g hg γ hγ x hx => h.2 g hg γ hγ x (kn_of_kn_add h.1 b hx)⟩
theorem isC0_of_isFiniteOrderCuspForm (h : IsFiniteOrderCuspForm N φ) : IsCuspFormWithoutCentralCharacter N φ := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

theorem sum_range_mul_of_periodic₂ (p : ℤ → Om) (e : ℕ) (h : ∀ d, p (d + e) = p d) (n : ℕ) : ∑ d ∈ Finset.range (n * e), p d = n * ∑ d ∈ Finset.range e, p d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_mul, one_mul, add_comm, Finset.sum_range_add]
    simp only [Nat.cast_add, add_comm (e : ℤ), h, ih]; push_cast; ring

variable (g0 : G0) (fs : CuspFormsFiniteSupport) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
include g0 fr

theorem adelicCongruenceSubgroup_add_le_and_relIndex_ne_zero (a : 0 ≤ N) (b : 0 ≤ N') : AdelicCongruenceSubgroup k (N + N') ≤ AdelicCongruenceSubgroup k N ∧ (AdelicCongruenceSubgroup k (N + N')).relIndex (AdelicCongruenceSubgroup k N) ≠ 0 := by
  obtain ⟨-, -, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  refine ⟨Subgroup.closure_mono fun h hh => kn_of_kn_add a b hh, fun e => (gN _ (add_nonneg a b)).2.1 (Subgroup.relIndex_eq_zero_of_le_right ?_ e)⟩
  exact Subgroup.closure_mono fun h hh => kn_of_kn_add le_rfl a (by simpa using hh)

include fs
theorem finiteSupport_degree_part_cusp_mul (h : IsCuspFormWithoutCentralCharacter N' φ) (au : IsLeftRightInvariantOfLevel ⊤ N (φ * F)) (d) : HasFiniteDoubleCosetSupport (cG ka ⊤) (AdelicCongruenceSubgroup k N) (cut d (φ * F)) := by
  have le := (adelicCongruenceSubgroup_add_le_and_relIndex_ne_zero (k := k) g0 fr au.1 h.1).1
  obtain ⟨-, -, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  obtain ⟨gJ, -, gS, gI⟩ := gN N au.1
  obtain ⟨gJ', -, -, gI'⟩ := gN _ (add_nonneg au.1 h.1)
  refine ⟨(gI d _ au).1, ?_, fun g hg => (gS g (ite_ne_right_iff.1 hg).1.1).1⟩
  let π : DoubleCosetQuotient₃ (cG ka ⊤) (AdelicCongruenceSubgroup k (N + N')) → DoubleCosetQuotient₃ (cG ka ⊤) (AdelicCongruenceSubgroup k N) := Quot.map id fun a b ⟨γ, hγ, x, hx, e⟩ => ⟨γ, hγ, x, le hx, e⟩
  refine ((finite_doubleCosets_cuspForm_support_of_degree fs fr gJ' d).image π).subset fun x hx => ⟨Quot.mk _ (Quot.out x), ?_, Quot.out_eq x⟩
  have := eq_of_iv_of_doubleCoset_eq (gI' d _ (au_top_add_level au h.1)).1 (Quot.out_eq (Quot.mk _ (Quot.out x)))
  have a := ite_ne_right_iff.1 (this.trans_ne hx)
  exact ⟨a.1.1, a.1.2, φ, add_comm N N' ▸ cuspForm_level_add h au.1, left_ne_zero_of_mul a.2⟩

theorem exists_itg_add_level_eq_mul (lv : MassLevelChange) {N₁} (h : IsCuspFormWithoutCentralCharacter N₁ φ) (au : IsLeftRightInvariantOfLevel ⊤ N (φ * F)) (b : 0 ≤ N') :
    ∃ c : Om, c ≠ 0 ∧ ∀ d, DegreeClassIntegral (N + N') d (φ * F) = c * DegreeClassIntegral N d (φ * F) := by
  have := fr.2.2.1
  have le := adelicCongruenceSubgroup_add_le_and_relIndex_ne_zero (k := k) g0 fr au.1 b
  obtain ⟨-, -, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  refine ⟨_, Nat.cast_ne_zero.2 le.2, fun d => ?_⟩
  rw [((gN _ au.1).2.2.2 d _ au).2, ((gN _ (add_nonneg au.1 b)).2.2.2 d _ (au_top_add_level au b)).2]
  exact ((lv _ Om _ _ _ le.1 le.2 _).1 (finiteSupport_degree_part_cusp_mul g0 fs fr h au d)).2

theorem itg_add_deg_of_central_invariant (m0 : M0) (h : IsCuspFormWithoutCentralCharacter N' φ) (au : IsLeftRightInvariantOfLevel ⊤ N (φ * F)) {z : Fam ka K k} (az : IsAdelicFamily z) (cz : z ∈ Subgroup.center _) {e : ℕ} (dz : IsDeg z e)
    (hz : ∀ g, IsAdelicFamily g → (φ * F) (z * g) = (φ * F) g) (d : ℤ) : DegreeClassIntegral N (d + e) (φ * F) = DegreeClassIntegral N d (φ * F) := by
  have := fr.2.2.1
  obtain ⟨g1, -, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  have c := Subgroup.mem_center_iff.1 cz
  have H := ((m0 _ Om _ _ _ 0 (finiteSupport_degree_part_cusp_mul g0 fs fr h au (d + e))).2.2.2 1 z).2
  have : MulAut.conj z = 1 := by ext1 x; simp [← c]
  rw [map_one, this, one_smul, one_smul] at H
  rw [((gN _ au.1).2.2.2 _ _ au).2, ((gN _ au.1).2.2.2 _ _ au).2, ← H]
  congr 1
  funext g
  rw [inv_one, one_mul, cut, cut]
  refine if_ctx_congr ⟨fun a => ?_, fun a => ⟨adelic_mul a.1 az, isDeg_mul_add₂ a.2 dz⟩⟩ (fun a => by rw [c, hz _ a.1]) fun _ => rfl
  have := g1 _ _ a.1 az
  simpa using And.intro this.1 (this.2.2 _ _ a.2 dz)

omit g0 in
theorem degreeClassIntegral_linear_combination {n : ℕ} (h : IsCuspFormWithoutCentralCharacter N F) (f : Fin n → Fam ka K k → Om) (c : Fin n → Om) (e : ∀ g, IsAdelicFamily g → φ g = ∑ i, c i * f i g) (d) :
    DegreeClassIntegral N d (φ * F) = ∑ i, c i * DegreeClassIntegral N d (f i * F) := by
  simp only [DegreeClassIntegral, mul_finsum]
  rw [← finsum_sum_comm]
  · refine finsum_congr fun x => ?_
    simp only [finsum_eq_if]
    split_ifs with a
    · simp only [Pi.mul_apply, e _ a.1, Finset.sum_mul, Finset.sum_div, mul_assoc, mul_div_assoc]
    · simp
  · refine fun i _ => (fs ka K Om gen K0 om ψ k fr N d).subset fun x hx => ?_
    rw [Function.mem_support, finsum_eq_if] at hx
    have a := ite_ne_right_iff.1 (right_ne_zero_of_mul hx)
    exact ⟨a.1.1, a.1.2, F, h, fun z => a.2 (by simp [z])⟩
end PadicSections.G.FunctionFieldLanglands.B2
