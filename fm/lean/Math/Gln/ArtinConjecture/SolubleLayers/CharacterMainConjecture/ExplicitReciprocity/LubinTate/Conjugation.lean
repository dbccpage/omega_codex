import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.UniformisersDigits
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false

namespace CoverConjugation
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  (U : Unif p K) {L : Cover p K (Fin 1)}

theorem pow_mul_digit {M : Type} [Monoid M] {t : M} {f : ℕ} (h : t ^ p ^ f = t) (n : ℕ) : t ^ p ^ (f * n) = t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul t, ih, h]

theorem pow_mod_digit {M : Type} [Monoid M] {t : M} {f : ℕ} (h : t ^ p ^ f = t) (n : ℕ) : t ^ p ^ (n % f) = t ^ p ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n f, pow_add, pow_mul t, pow_mul_digit h]

theorem finite_digits : Finite {t : K // t ^ p ^ U.f = t} :=
  Nat.finite_of_card_ne_zero (by rw [LF.card_digits]; exact pow_ne_zero _ hp.out.ne_zero)

open Polynomial in
theorem modEq_of_digits {a b : ℕ} (h : ∀ t : K, t ^ p ^ U.f = t → t ^ p ^ a = t ^ p ^ b) : a ≡ b [MOD U.f] := by
  have := @Fintype.ofFinite _ (finite_digits U)
  have e : (X ^ p ^ (a % U.f) : K[X]) = X ^ p ^ (b % U.f) := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ (Subtype.val_injective (p := fun t : K => t ^ p ^ U.f = t)) (fun t => ?_) ?_
    · simpa [pow_mod_digit t.2] using h t t.2
    · rw [← Nat.card_eq_fintype_card, LF.card_digits, natDegree_X_pow, natDegree_X_pow]
      apply max_lt <;> exact Nat.pow_lt_pow_right hp.out.one_lt (Nat.mod_lt _ (LF.f_pos U))
  have := congrArg natDegree e
  rw [natDegree_X_pow, natDegree_X_pow] at this
  exact Nat.pow_right_injective hp.out.two_le this

open Polynomial in
theorem exists_digit (τ : Emb p K) {z : ℂ_[p]} (h : z ^ p ^ U.f = z) : ∃ t : K, t ^ p ^ U.f = t ∧ τ t = z := by
  by_contra! H
  have := @Fintype.ofFinite _ (finite_digits U)
  refine FiniteField.X_pow_card_pow_sub_X_ne_zero ℂ_[p] (LF.f_pos U).ne' hp.out.one_lt
    (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun o : Option {t : K // t ^ p ^ U.f = t} => o.elim z (τ ·.1)) ?_ ?_ ?_)
  · rintro (_ | a) (_ | b) e
    · rfl
    · exact (H b b.2 e.symm).elim
    · exact (H a a.2 e).elim
    · exact congrArg some (Subtype.ext (τ.injective e))
  · rintro (_ | a)
    · simp [h]
    · simp [← map_pow, a.2]
  · rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (LF.f_pos U).ne' hp.out.one_lt, Fintype.card_option,
      ← Nat.card_eq_fintype_card, LF.card_digits]
    omega

theorem digit_pow (σ τ : Emb p K) {t : K} (h : t ^ p ^ U.f = t) : σ t ^ p ^ U.d τ = τ t ^ p ^ U.d σ := by
  have h1 := LF.norm_digit U h
  refine LF.digit_unique (n := p ^ U.f) (a := σ t ^ p ^ U.d τ) ?_ ?_ ⟨?_, by simp⟩ ⟨?_, U.residue σ τ t h1⟩
  · rw [Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) Ser.norm_p_lt (LF.f_pos U).ne'
  · rw [norm_pow, LF.norm_emb]; exact pow_le_one₀ (norm_nonneg _) h1
  all_goals rw [pow_right_comm, ← map_pow, h]

def Fixes (g : Γ p) (j : ℕ) : Prop := ∀ z : ℂ_[p], z ^ p ^ U.f = z → σC g z ^ p ^ j = z

theorem exists_fixes (g : Γ p) : ∃ j, Fixes U g j := by
  obtain ⟨τ⟩ := LF.nonempty_emb p K
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (LF.f_pos U)
  refine ⟨U.d τ + m * U.d ((σCa g).comp τ), fun z hz => ?_⟩
  obtain ⟨t, ht, rfl⟩ := exists_digit U τ hz
  change (σCa g).comp τ t ^ _ = _
  rw [pow_add, pow_mul, digit_pow U _ _ ht, ← pow_mul, ← pow_add, ← one_add_mul, add_comm, ← hm, pow_mul_digit hz]

theorem continuous_σC (g : Γ p) : Continuous (σC g) := (AddMonoidHomClass.isometry_of_norm _ (norm_σC g)).continuous

theorem exists_tw {ι X : Type} (D : Disc p ι X) (g : Γ p) (j : ℕ) (x : X) : ∃ y, ∀ i b, D.T y i b = σC g (D.T x i b) ^ p ^ j := by
  obtain ⟨y, hy⟩ := D.surj (fun i => (σC g).toMonoidHom.compAddChar (D.T x i) ^ p ^ j) fun i => by
    simpa [norm_σC] using pow_lt_one₀ (norm_nonneg _) (D.lt x i) (pow_ne_zero j hp.out.ne_zero)
  exact ⟨y, by simp [hy]⟩

theorem addChar_ppow (t : AddChar (PInvertedNaturals p) ℂ_[p]) (l : ℤ) (j : ℕ) : t (ppow p l) ^ p ^ j = t (ppow p (l + j)) := by
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  ext
  change p ^ j • (p : ℚ) ^ l = (p : ℚ) ^ (l + j)
  simp [zpow_add₀ this, mul_comm]

variable {U}

theorem q_tw (hL : L.IsStd U) {g : Γ p} {j : ℕ} {x y : L.X} (h : ∀ i b, L.D.T y i b = σC g (L.D.T x i b) ^ p ^ j)
    {σ τ : Emb p K} (e : ∀ a, σ a = σC g (τ a)) {m : ℤ} (hm : (U.d σ + j : ℤ) = U.d τ + U.f * m) :
    L.q σ y = σ U.π ^ m * σC g (L.q τ x) := by
  refine (hL σ y).unique ?_
  refine ((Equiv.addRight m).hasSum_iff.2 (((hL τ x).map (σC g) (continuous_σC g)).mul_left (σ U.π ^ m))).congr_fun fun i => ?_
  simp only [Fin.sum_univ_one, Function.comp, Equiv.coe_addRight, map_mul, map_zpow₀, ← e]
  rw [h, ← map_pow, addChar_ppow, ← mul_assoc, ← zpow_add₀ (by simpa using U.ne)]
  congr 1
  · congr 1; simp
  · congr 3; linear_combination hm

theorem exists_smul {σ : Emb p K} {v x : L.X} (hv : L.IsBase (fun _ => σ) v) (h : L.q σ x = 0) : ∃ a : K, x = a • v := by
  obtain ⟨a, ha⟩ := hv.zeros.near _ (L.D.rad_lt x) (pure x) (by simp) fun _ => h ▸ tendsto_pure_nhds _ _
  exact ⟨a, L.D.inj (funext fun i => AddChar.ext _ _ fun b => tendsto_nhds_unique (tendsto_pure_nhds (L.D.T · i b) x) (ha i b))⟩

variable (two : 2 ≤ Module.finrank ℚ_[p] K) {σ : Emb p K} {v : L.X} (hv : L.IsBase (fun _ => σ) v)
include two hv

theorem exists_q_ne : ∃ τ, L.q τ v ≠ 0 := by
  obtain ⟨τ, hτ⟩ := Fintype.exists_ne_of_one_lt_card (by rwa [LF.card_emb]) σ
  exact ⟨τ, hv.ne τ (by simpa using hτ)⟩

theorem ext_q {x y : L.X} (h : ∀ τ, L.q τ x = L.q τ y) : x = y := by
  have h0 τ : L.q τ (x - y) = 0 := by simpa [h] using L.q_add τ (x - y) y
  obtain ⟨a, ha⟩ := exists_smul hv (h0 σ)
  obtain ⟨τ, hτ⟩ := exists_q_ne two hv
  have : a = 0 := by simpa [ha, L.q_smul, hτ] using h0 τ
  rwa [this, zero_smul, sub_eq_zero] at ha

theorem exists_linear (hL : L.IsStd U) {g : Γ p} {j : ℕ} (H : Fixes U g j) : ∃ φ : L.X →ₗ[K] L.X,
    (∀ x i b, L.D.T (φ x) i b = σC g (L.D.T x i b) ^ p ^ j) ∧ ∀ τ x, L.q ((σCa g).comp τ) (φ x) = 0 ↔ L.q τ x = 0 := by
  choose φ hφ using exists_tw L.D g j
  have key (σ τ : Emb p K) (e : ∀ a, σ a = σC g (τ a)) : ∃ c ≠ 0, ∀ x, L.q σ (φ x) = c * σC g (L.q τ x) := by
    obtain ⟨m, hm⟩ := (modEq_of_digits U (a := U.d τ) (b := U.d σ + j) fun t ht => τ.injective <| by
      change τ _ = τ _
      rw [map_pow, map_pow, pow_add, pow_mul, ← digit_pow U σ τ ht, pow_right_comm, e, H _ (by rw [← map_pow, ht])]).dvd
    exact ⟨_, zpow_ne_zero m (by simpa using U.ne), fun x => q_tw hL (hφ x) e (by push_cast at hm; linarith)⟩
  have pre (σ : Emb p K) : ∃ τ : Emb p K, ∀ a, σ a = σC g (τ a) :=
    ⟨(σCa g⁻¹).comp σ, fun a => by change _ = σC g (σC g⁻¹ _); rw [← σC_mul, mul_inv_cancel, σC_one]; rfl⟩
  refine ⟨⟨⟨φ, fun x y => ext_q two hv fun σ => ?_⟩, fun a x => ext_q two hv fun σ => ?_⟩, hφ, fun τ x => ?_⟩
  · obtain ⟨τ, e⟩ := pre σ
    obtain ⟨c, -, hc⟩ := key σ τ e
    simp [L.q_add, hc, mul_add]
  · obtain ⟨τ, e⟩ := pre σ
    obtain ⟨c, -, hc⟩ := key σ τ e
    simp [L.q_smul, hc, e, mul_left_comm]
  · obtain ⟨c, h0, hc⟩ := key ((σCa g).comp τ) τ fun _ => rfl
    simp [hc, h0]

omit two hv in
theorem mem_coefficientFieldInCp_of_fixed {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {z : ℂ_[p]} (h : ∀ g ∈ E.fixingSubgroup, σC g z = z) : z ∈ CoefficientFieldInCp E := by
  refine (isClosed_coefficientFieldInCp E).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨r, h0, hr⟩ := exists_pos_mul_lt hε ((p : ℝ) ^ p)
  obtain ⟨b, hb, hz⟩ := axC E.fixingSubgroup z r h0 fun g hg => by simpa [h g hg] using h0.le
  refine ⟨b, ⟨b, ?_, rfl⟩, by rw [dist_eq_norm]; exact hz.trans_lt hr⟩
  exact (InfiniteGalois.fixedField_fixingSubgroup E).le fun g => hb g g.2

end CoverConjugation

variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}
variable (hL : L.IsStd U) (two : 2 ≤ Module.finrank ℚ_[p] K) {v : L.X} (hv : L.IsBase (fun _ => emb K s) v)
include hL two hv

theorem T_pi_smul (x : L.X) (b) : L.D.T (U.π • x) 0 b = L.D.T x 0 b ^ p ^ U.f := by
  obtain ⟨y, hy⟩ := CoverConjugation.exists_tw L.D 1 U.f x
  have : U.π • x = y := CoverConjugation.ext_q two hv fun τ => by
    rw [CoverConjugation.q_tw hL hy (σ := τ) (τ := τ) (m := 1) (by simp [σC_one]) (by simp), σC_one, zpow_one, L.q_smul]
  rw [this, hy, σC_one]

theorem smul_mor (hE : ∀ t : Qp p, t ^ p ^ U.f = t → t ∈ E) (a : K) : L.D.IsMor L.D (CoefficientIntegersInCp E) (a • ·) := fun i b => by
  have hf := Disc.mem_int.1 ((L.smul_mor a).int i b)
  have hs := Disc.isSeries_coeff hf.1
  refine hs.mem fun e => ⟨CoverConjugation.mem_coefficientFieldInCp_of_fixed fun g hg => ?_, (Disc.norm_le_iff hf.1).1 hf.2 e⟩
  obtain ⟨φ, hφ, -⟩ := CoverConjugation.exists_linear two hv hL (g := g⁻¹) (j := 0) fun z hz => by
    obtain ⟨t, ht, rfl⟩ := CoverConjugation.exists_digit U (emb K 1) hz
    rw [pow_zero, pow_one]
    exact (σC_coe g⁻¹ t).trans (congrArg _ (inv_mem hg ⟨t, hE t (by exact_mod_cast ht)⟩))
  have hT x i b : σC g (L.D.T (φ x) i b) = L.D.T x i b := by simp [hφ, ← σC_mul, σC_one]
  refine (congrFun (Disc.IsSeries.coeff_eq (c := fun e => σC g (L.D.coeff (fun x => L.D.T (a • x) i b) e)) ⟨?_, fun x => ?_⟩) e).symm
  · simpa only [norm_σC] using hs.conv
  · have := (hs.sum (φ x)).map (σC g) (CoverConjugation.continuous_σC g)
    simpa only [← φ.map_smul, Function.comp_def, map_mul, Disc.mon, map_prod, hT] using this

theorem exists_conj {v₁} (h₁ : L.IsBase (fun _ => emb K 1) v₁) : ∃ (j : ℕ) (c : K), c ≠ 0 ∧ (∀ y : Fl p, y ^ p ^ U.f = y → σF s y ^ p ^ j = y) ∧
    ∀ (a : K) b, σC s (L.D.T (a • v₁) 0 b) ^ p ^ j = L.D.T (a • c • v) 0 b := by
  obtain ⟨j, hj⟩ := CoverConjugation.exists_fixes U s
  obtain ⟨φ, hφ, hq⟩ := CoverConjugation.exists_linear two hv hL hj
  have e : (σCa s).comp (emb K 1) = emb K s := AlgHom.ext fun a => σC_coe s a
  obtain ⟨c, hc⟩ := CoverConjugation.exists_smul hv (x := φ v₁) (e ▸ (hq _ _).2 (by simpa using h₁.zeros.zero 0 1))
  refine ⟨j, c, ?_, fun y hy => tilt_ext_untilt_rt fun n => ?_, fun a b => by rw [← hφ, φ.map_smul, hc]⟩
  · rintro rfl
    obtain ⟨τ, hτ⟩ := CoverConjugation.exists_q_ne two h₁
    exact hτ ((hq τ _).1 (by rw [hc, L.q_smul, map_zero, zero_mul]))
  · have : rt n (σF s y) = σF s (rt n y) := by rw [← tiltRoot_apply_pow n (σF s (rt n y)), ← map_pow, tiltRoot_pow₂]
    rw [map_pow, this, map_pow, untilt_σF]
    refine Subtype.ext (hj (rt n y).untilt ?_)
    simpa using congrArg (fun y => ((rt n y).untilt : ℂ_[p])) hy

end ArtinSoluble.C.Rec.Leg
