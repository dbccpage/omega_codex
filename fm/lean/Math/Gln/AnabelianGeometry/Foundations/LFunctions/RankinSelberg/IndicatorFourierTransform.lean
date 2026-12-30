import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.CharacterTwist
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.MirabolicCosets
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem kn_of_le {N N' : B.HDiv ka K} (h0 : 0 ≤ N) (hl : N ≤ N') {h : Fam ka K k} (hh : IsInPrincipalCongruenceLevel N' h) : IsInPrincipalCongruenceLevel N h := fun V =>
  cong_of_cong_add (b := N' V - N V) (h0 V) (sub_nonneg.2 (hl V)) (by simpa using hh V)

theorem au_top_of_isC0 {N : B.HDiv ka K} {φ : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) : IsLeftRightInvariantOfLevel ⊤ N φ := by
  refine ⟨h.1, fun g hg γ _ x hx => ?_⟩
  rw [mul_assoc]
  exact (h.2.1 _ (adelic_mul hg (ad_of_kn hx)) γ).trans (h.2.2.1 g x hg hx)

theorem cuspForm_translate_of_conj_level {N N' : B.HDiv ka K} {φ : Fam ka K k → Om} {d : Fam ka K k} (h : IsCuspFormWithoutCentralCharacter N φ) (hd : IsAdelicFamily d) (h0 : 0 ≤ N')
    (hc : ∀ h, IsInPrincipalCongruenceLevel N' h → IsInPrincipalCongruenceLevel N (d⁻¹ * h * d)) : IsCuspFormWithoutCentralCharacter N' fun g => φ (g * d) := by
  refine ⟨h0, fun g hg γ => ?_, fun g x hg hx => ?_, fun j h1 h2 g hg => ?_⟩
  · simp only [mul_assoc]; exact h.2.1 _ (adelic_mul hg hd) γ
  · have := h.2.2.1 _ _ (adelic_mul hg hd) (hc x hx)
    simpa [mul_assoc] using this
  · simp only [mul_assoc]; exact h.2.2.2 j h1 h2 _ (adelic_mul hg hd)

theorem heckeEigenAt_translate_of_apply_eq_one {sq : Om} {φ : Fam ka K k → Om} {d : Fam ka K k} {V : P ka K} {A : Multiset Om} (h : EigAt sq φ V A) (hd : IsAdelicFamily d) (h1 : d V = 1) :
    EigAt sq (fun g => φ (g * d)) V A := by
  refine ⟨h.1, fun n t ht g hg => ?_⟩
  have e : ∀ x : GL (Fin k) K, g * Pi.mulSingle V x * d = g * d * Pi.mulSingle V x := fun x => by
    funext U
    by_cases hU : U = V
    · subst hU; simp [h1]
    · simp [Pi.mulSingle_eq_of_ne hU]
  simp only [e]
  exact h.2 n t ht _ (adelic_mul hg hd)

variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem finiteSupport_degree_part_cusp_mul_invariant (g0 : G0) (fs : CuspFormsFiniteSupport) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {N N₀ : B.HDiv ka K} {φ φ' : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N₀ φ)
    (au : IsLeftRightInvariantOfLevel ⊤ N (φ * φ')) (n : ℤ) : DoubleCosetMass.HasFiniteDoubleCosetSupport (cG ka ⊤) (AdelicCongruenceSubgroup k N) (cut n (φ * φ')) := by
  obtain ⟨-, -, gc⟩ := g0 ka K Om gen K0 om ψ k fr
  have p0 : 0 ≤ N + N₀ := add_nonneg au.1 h.1
  have h' : IsCuspFormWithoutCentralCharacter (N + N₀) φ := ⟨p0, h.2.1, fun g x hg hx => h.2.2.1 g x hg (kn_of_le h.1 (le_add_of_nonneg_left au.1) hx), h.2.2.2⟩
  have mG : ∀ γ : GL (Fin k) K, cst γ ∈ cG ka ⊤ := fun γ => Subgroup.subset_closure ⟨γ, trivial, rfl⟩
  have iv := ((gc _ p0).2.2.2 n φ (au_top_of_isC0 h')).1
  have cz : ∀ (f : Fam ka K k → Om) g, cut n f g ≠ 0 ↔ (IsAdelicFamily g ∧ IsDeg g n) ∧ f g ≠ 0 := fun f g => by
    unfold cut; split_ifs with H <;> simp [H]
  refine ⟨((gc _ au.1).2.2.2 n _ au).1, ?_, fun g hg => ((gc _ au.1).2.2.1 g ((cz _ _).1 hg).1.1).1⟩
  refine ((fs ka K Om gen K0 om ψ k fr (N + N₀) n).image (fun c => Quot.mk _ (Quot.out c))).subset fun c hc => ?_
  have inv : ∀ {X : Type} (F : Fam ka K k → X), (∀ g γ x, IsInPrincipalCongruenceLevel (N + N₀) x → F g = F (cst γ * g * x)) → ∀ g,
      F (Quot.out (Quot.mk _ g : Cls (N + N₀) k)) = F g := fun F hF g =>
    congrArg (Quot.lift F (by rintro a b ⟨γ, x, hx, rfl⟩; exact hF a γ x hx)) (Quot.out_eq (Quot.mk _ g : Cls (N + N₀) k))
  refine ⟨Quot.mk _ (Quot.out c), ?_, ?_⟩
  · have hc := (cz _ _).1 hc
    have := (cz φ _).2 ⟨hc.1, left_ne_zero_of_mul hc.2⟩
    rw [← inv (cut n φ) (fun g γ x hx => (iv g _ (mG γ) x (Subgroup.subset_closure hx)).symm), cz] at this
    exact ⟨this.1.1, this.1.2, φ, h', this.2⟩
  · refine (inv (fun g => (Quot.mk _ g : DoubleCosetMass.DoubleCosetQuotient₃ (cG ka ⊤) (AdelicCongruenceSubgroup k N))) (fun g γ x hx => Quot.sound ⟨_, mG γ, x, Subgroup.subset_closure
      (kn_of_le au.1 (le_add_of_nonneg_right h.1) hx), rfl⟩) _).trans (Quot.out_eq c)

open Pointwise in
theorem degreeClassIntegral_translate (hM : DoubleCosetMass.M0) (lv : DoubleCosetMass.MassLevelChange) (g0 : G0) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {N N' : B.HDiv ka K} {f : Fam ka K k → Om} {d : Fam ka K k} {e : ℤ}
    (au : IsLeftRightInvariantOfLevel ⊤ N f) (hf : ∀ n, DoubleCosetMass.HasFiniteDoubleCosetSupport (cG ka ⊤) (AdelicCongruenceSubgroup k N) (cut n f)) (hd : IsAdelicFamily d) (he : IsDeg d e) (h0 : 0 ≤ N')
    (hc : ∀ h, IsInPrincipalCongruenceLevel N' h → IsInPrincipalCongruenceLevel N (d⁻¹ * h * d)) : ∃ c : Om, c ≠ 0 ∧ ∀ n, DegreeClassIntegral N' n (fun g => f (g * d)) = c * DegreeClassIntegral N (n + e) f := by
  obtain ⟨ga, -, gc⟩ := g0 ka K Om gen K0 om ψ k fr
  have := fr.2.2.1
  have mem : ∀ x, x ∈ MulAut.conj d⁻¹ • AdelicCongruenceSubgroup k N' ↔ IsInPrincipalCongruenceLevel N' (d * x * d⁻¹) := fun x => by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, (gc _ h0).1]; simp
  have le : MulAut.conj d⁻¹ • AdelicCongruenceSubgroup k N' ≤ AdelicCongruenceSubgroup k N := fun x hx => by
    have := hc _ ((mem x).1 hx)
    exact ((gc _ au.1).1 x).2 (by simpa [mul_assoc] using this)
  have ix : (MulAut.conj d⁻¹ • AdelicCongruenceSubgroup k N').relIndex (AdelicCongruenceSubgroup k N) ≠ 0 := by
    obtain ⟨-, N₃, l3, -, h3⟩ := (gc _ h0).2.2.1 _ (isAdelicFamily_inv hd)
    intro H
    apply (gc _ (h0.trans l3)).2.1
    refine Subgroup.relIndex_eq_zero_of_le_left (fun x hx => (mem x).2 ?_) (Subgroup.relIndex_eq_zero_of_le_right (fun x hx => ?_) H)
    · simpa using h3 x (((gc _ (h0.trans l3)).1 x).1 hx)
    · exact Subgroup.subset_closure (kn_of_le le_rfl au.1 (((gc _ au.1).1 x).1 hx))
  refine ⟨_, Nat.cast_ne_zero.2 ix, fun n => ?_⟩
  have au' : IsLeftRightInvariantOfLevel ⊤ N' fun g => f (g * d) := ⟨h0, fun g hg γ hγ x hx => by
    have := au.2 _ (adelic_mul hg hd) γ hγ _ (hc x hx)
    simpa [mul_assoc] using this⟩
  obtain ⟨f1, e1⟩ := (lv _ Om _ _ _ le ix _).1 (hf (n + e))
  have e2 := ((hM _ Om _ _ _ 0 f1).2.2.2 1 d).2
  rw [map_one, one_smul, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at e2
  rw [((gc _ h0).2.2.2 n _ au').2, ((gc _ au.1).2.2.2 _ _ au).2, ← e1, ← e2]
  congr 1
  funext g
  simp only [cut, inv_one, one_mul]
  refine if_congr ⟨fun H => ?_, fun H => ?_⟩ rfl rfl
  · have a := adelic_mul H.1 hd
    obtain ⟨l, hl⟩ := (ga _ _ a a).2.1.exists
    have := (ga _ _ a hd).2.2 _ _ hl he
    rw [mul_inv_cancel_right] at this
    rw [(ga _ _ H.1 H.1).2.1.unique H.2 this, sub_add_cancel]
    exact ⟨a, hl⟩
  · have := ga _ _ H.1 hd
    rw [mul_inv_cancel_right] at this
    exact ⟨this.1, by simpa using this.2.2 _ _ H.2 he⟩

theorem itg_eq_mul_itg_of_eq_mul_on_deg {N : B.HDiv ka K} {n : ℤ} {f f' : Fam ka K k → Om} {c : Om} (h : ∀ g, IsAdelicFamily g → IsDeg g n → f g = c * f' g) :
    DegreeClassIntegral N n f = c * DegreeClassIntegral N n f' := by
  unfold DegreeClassIntegral
  rw [mul_finsum]
  refine finsum_congr fun x => ?_
  generalize Quot.out x = g
  rw [finsum_eq_if, finsum_eq_if]
  split_ifs with H
  · rw [h _ H.1 H.2, mul_div_assoc]
  · simp

theorem whittaker_mul_right_eq_mul (wu : WhittakerFunctionUniqueness₂) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {φ W : Fam ka K (k + 1) → Om} (hW : IsWhittakerFunction₂ om ψ φ W) {h : Fam ka K (k + 1)} (hh : IsAdelicFamily h) {c : Om}
    (e : ∀ g, IsAdelicFamily g → φ (g * h) = c * φ g) (g : Fam ka K (k + 1)) : W (g * h) = c * W g := by
  have w := wu ka K Om gen K0 om ψ k fr
  have := congrFun ((w _ _ φ W ((w φ W _ _ hW).2.1 (-c) ((w φ W φ W hW).2.2 h hh))).1 fun g hg => by simp [e g hg]) g
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  linear_combination this

theorem fourierTransform_indicator_zero_ne_zero [CharZero Om] [Finite ka] {I : Type} [Fintype I] {p : PlaceIndexedVector ka K I → Prop} {Φ' : PlaceIndexedVector ka K I → Om} (h : FT om ψ gen (fun y => if p y then 1 else 0) Φ')
    {e : PlaceIndexedVector ka K I} (he : p e) : Φ' 0 ≠ 0 := by
  obtain ⟨D₁, D₂, R, -, h1, h2, -, h3, h4⟩ := h
  have z : (fun _ : P ka K => (0 : K)) = 0 := rfl
  rw [h4 0 (fun i => zero_mem _), if_pos (fun u _ => by simp [z])]
  obtain ⟨r, ⟨hr, hr'⟩, -⟩ := h3 e (h1 e (by simp [he]))
  have pr' : p r := by
    by_contra H
    simpa [H, he] using h2 r _ hr'
  refine mul_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')) ?_
  simpa [pr, z] using ⟨r, hr, pr'⟩
end PadicSections.G.FunctionFieldLanglands.B2
