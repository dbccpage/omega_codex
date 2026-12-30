import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
section

open PadicHodge PadicHodge.Z
open scoped Matrix

namespace TameTaylorWilesSystems
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def qq : Ainf p := ∑ i ∈ Finset.range p, (mu p + 1) ^ i
def ww : Ainf p := ∑ i ∈ Finset.range (p - 1), ((p.choose (i + 1) / p : ℕ) : Ainf p) * mu p ^ i
def qt : Ainf p := qq p * Ring.inverse (ww p)
variable {p} {n n' : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def WachFrobeniusMatrix (X : GL (Fin n) A) (μ : Fin n → ℕ) : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A) :=
  X.val.map (aR p A) * Matrix.diagonal fun j => iR p A (qt p) ^ μ j
structure IsFontaineLaffaille (h : ℕ) (X : GL (Fin n) A) (μ : Fin n → ℕ) (ρ : Γ p → GL (Fin n) A)
    (Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) : Prop where
  le : ∀ j, μ j ≤ h
  phi : Y.map (mφ p A).R = Y * WachFrobeniusMatrix X μ
  inv : ∃ Y', Y * Y' = iR p A (mu p) ^ h • (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))
  gal : ∀ g, ∃ W : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A),
    (ρ g).val.map (aR p A) * Y.map (mσ A g).R = Y * (1 + iR p A (mu p) ^ (p - 1) • W)
def Fil (μ : Fin n → ℕ) (μ' : Fin n' → ℕ) (U : Matrix (Fin n) (Fin n') A) : Prop :=
  ∀ i j, μ i < μ' j → U i j = 0
def weightScaledMatrix (p : ℕ) (μ : Fin n → ℕ) (μ' : Fin n' → ℕ) (U : Matrix (Fin n) (Fin n') A) :
    Matrix (Fin n) (Fin n') A := Matrix.of fun i j => (p : A) ^ (μ i - μ' j) * U i j
def IsFiniteLocalPadicAlgebra (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] : Prop :=
  Module.Finite ℤ_[p] A ∧ IsLocalRing A

namespace T
variable (p)
def FontaineLaffailleExistence : Prop := ∀ (n h : ℕ) (A : Type) [CommRing A] [Algebra ℤ_[p] A] (X : GL (Fin n) A)
  (μ : Fin n → ℕ), IsFiniteLocalPadicAlgebra p A → h + 2 ≤ p → (∀ j, μ j ≤ h) → (∃ ρ Y, IsFontaineLaffaille (p := p) h X μ ρ Y) ∧
  (∀ ρ Y, IsFontaineLaffaille (p := p) h X μ ρ Y → BreuilKisin.Hom ⊤ ρ ∧ BreuilKisin.IsPadicContinuousAtOne ⊤ ρ ∧ ∀ ρ' Y', IsFontaineLaffaille (p := p) h X μ ρ' Y' →
    ∃ c : GL (Fin n) A, Y' = c.val.map (aR p A) * Y ∧ ∀ g, ρ' g = c * ρ g * c⁻¹) ∧
  ∀ (A' : Type) [CommRing A'] [Algebra ℤ_[p] A'] (f : A →ₐ[ℤ_[p]] A'),
    (∀ ρ Y, IsFontaineLaffaille (p := p) h X μ ρ Y → IsFontaineLaffaille h (Matrix.GeneralLinearGroup.map f.toRingHom X) μ
      (BreuilKisin.psh f.toRingHom ρ) (Y.map (mx f).R)) ∧
    (Function.Surjective f → Nontrivial A' → ∀ ρ' Y',
      IsFontaineLaffaille (p := p) h (Matrix.GeneralLinearGroup.map f.toRingHom X) μ ρ' Y' →
      ∃ ρ Y, IsFontaineLaffaille h X μ ρ Y ∧ BreuilKisin.psh f.toRingHom ρ = ρ' ∧ Y.map (mx f).R = Y')
def FontaineLaffailleFunctorial : Prop := ∀ (n n' h : ℕ) (A : Type) [CommRing A] [Algebra ℤ_[p] A] (X : GL (Fin n) A)
  (X' : GL (Fin n') A) μ μ' ρ ρ' Y Y' (U : Matrix (Fin n) (Fin n') A), IsFiniteLocalPadicAlgebra p A → h + 2 ≤ p →
  IsFontaineLaffaille (p := p) h X μ ρ Y → IsFontaineLaffaille (p := p) h X' μ' ρ' Y' → Fil μ μ' U → U * X'.val = X.val * weightScaledMatrix p μ μ' U →
  ∃ (c : Matrix (Fin n) (Fin n') A) (W : Matrix (Fin n) (Fin n') (AinfWithCoefficients p A)),
    c.map (aR p A) * Y' = Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • W) ∧
    ∀ g, (ρ g).val * c = c * (ρ' g).val
def FontaineLaffailleCrystalline : Prop := ∀ (n h : ℕ) (E : PadicHodge.PadicCoeffField p) (X : GL (Fin n) (PadicHodge.OE E)) μ ρ Y,
  FiniteDimensional ℚ_[p] E → h + 2 ≤ p → IsFontaineLaffaille (p := p) h X μ ρ Y →
  Crys ⊤ (toL ρ) ∧ DeR ⊤ (toL ρ) ∧ HasHT ⊤ (toL ρ) 1 (Finset.univ.val.map fun i => (μ i : ℤ))
def AxLemmaSmallConstant : Prop := ∀ (H : Subgroup (Γ p)) (x : ℂ_[p]) (r : ℝ), 0 < r → (∀ g ∈ H, ‖σC g x - x‖ ≤ r) →
  ∃ b : Qp p, (∀ g ∈ H, g b = b) ∧ ‖x - b‖ ≤ (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * r
def FontaineLaffailleFullyFaithful : Prop := ∀ (n n' h : ℕ) (A : Type) [CommRing A] [Algebra ℤ_[p] A] (X : GL (Fin n) A)
  (X' : GL (Fin n') A) μ μ' ρ ρ' Y Y' (c : Matrix (Fin n) (Fin n') A), IsFiniteLocalPadicAlgebra p A → (p : A) = 0 →
  4 * h + 7 ≤ p → IsFontaineLaffaille (p := p) h X μ ρ Y → IsFontaineLaffaille (p := p) h X' μ' ρ' Y' →
  (∀ g, (ρ g).val * c = c * (ρ' g).val) →
  ∃ (U : Matrix (Fin n) (Fin n') A) (W : Matrix (Fin n) (Fin n') (AinfWithCoefficients p A)), Fil μ μ' U ∧
    U * X'.val = X.val * weightScaledMatrix p μ μ' U ∧
    c.map (aR p A) * Y' = Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • W)
def FontaineLaffailleSubobjects : Prop := ∀ (n h : ℕ) (A : Type) [Field A] [Algebra ℤ_[p] A] (X : GL (Fin n) A) μ ρ Y
  (V : Submodule A (Fin n → A)), Finite A → 4 * h + 7 ≤ p → IsFontaineLaffaille (p := p) h X μ ρ Y →
  (∀ g, ∀ v ∈ V, (ρ g).val *ᵥ v ∈ V) →
  ∃ (n' : ℕ) (X' : GL (Fin n') A) (μ' : Fin n' → ℕ) (U c : Matrix (Fin n) (Fin n') A)
    (ρ' : Γ p → GL (Fin n') A) (Y' : _) (W : Matrix (Fin n) (Fin n') (AinfWithCoefficients p A)),
    IsFontaineLaffaille h X' μ' ρ' Y' ∧ Fil μ μ' U ∧ U * X'.val = X.val * weightScaledMatrix p μ μ' U ∧
    c.map (aR p A) * Y' = Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • W) ∧
    LinearMap.range c.mulVecLin = V ∧ Function.Injective c.mulVecLin ∧
    ∀ (i : ℕ) (v : Fin n' → A), (∀ a, μ a < i → (U *ᵥ v) a = 0) → ∀ b, μ' b < i → v b = 0
def FontaineLaffailleEssentialSurjectivity : Prop := ∀ (n h : ℕ) (E : PadicHodge.PadicCoeffField p) (ρ : Γ p → GL (Fin n) (PadicHodge.OE E)),
  FiniteDimensional ℚ_[p] E → 4 * h + 7 ≤ p → IsRepL ⊤ (toL ρ) → BreuilKisin.IsCrystallineWithBasis ⊤ ρ h →
  ∃ X μ Y, IsFontaineLaffaille (p := p) h X μ ρ Y
end T
end
end TameTaylorWilesSystems
end
section

open Polynomial PadicHodge
namespace TameTaylorWilesSystems
variable {p : ℕ} [Fact p.Prime]

noncomputable def axLemmaBound (p n : ℕ) : ℝ := (p : ℝ) / ((p : ℝ) - 1) ^ 2 * (1 - 1 / (p : ℝ) ^ Nat.log p n)

theorem axLemmaBound_mono {m n : ℕ} (h : m ≤ n) : axLemmaBound p m ≤ axLemmaBound p n := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp1 (Nat.log_mono_right h))
theorem axLemmaBound_nonneg (n : ℕ) : 0 ≤ axLemmaBound p n := by
  simpa [axLemmaBound] using axLemmaBound_mono (p := p) (Nat.zero_le n)
theorem axLemmaBound_le (n : ℕ) : axLemmaBound p n ≤ (p : ℝ) / ((p : ℝ) - 1) ^ 2 :=
  mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem ex_choose (m : ℕ) (hm : 2 ≤ m) : ∃ (q : ℕ) (e : ℝ), 0 < q ∧ q < m ∧ 0 ≤ e ∧
    1 ≤ ‖(m.choose q : Qp p)‖ * ((p : ℝ) ^ e) ^ (m - q) ∧ axLemmaBound p (m - q) + e ≤ axLemmaBound p m := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  by_cases h : ∀ i ∈ Finset.Icc 1 (m - 1), m.choose i ≡ 0 [MOD p]
  · have e := Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (p := p) (by omega : 0 < m) h
    generalize multiplicity p m = k at e
    subst e
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by rcases k with _ | k <;> simp at hm ⊢⟩
    have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hd : (0 : ℝ) < (p ^ (k + 1) - p ^ k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    refine ⟨p ^ k, 1 / (p ^ (k + 1) - p ^ k : ℕ), pow_pos hp.pos _, hlt, by positivity, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, one_div_mul_cancel hd.ne', Real.rpow_one,
        norm_natCast_padicAlgClosure, Padic.norm_eq_zpow_neg_valuation (by
          exact_mod_cast (Nat.choose_pos hlt.le).ne'), Padic.valuation_natCast,
        ← Nat.factorization_def _ hp, Nat.factorization_choose_prime_pow hp hlt.le (pow_pos hp.pos _).ne']
      simp [hp.factorization, hp0.ne']
    · have l1 : Nat.log p (p ^ (k + 1) - p ^ k) ≤ k := by
        have := Nat.log_lt_of_lt_pow (b := p) (x := k + 1) (y := p ^ (k + 1) - p ^ k) (by omega)
          (by have := pow_pos hp.pos k; omega)
        omega
      have l2 : axLemmaBound p (p ^ (k + 1) - p ^ k) ≤ (p : ℝ) / ((p : ℝ) - 1) ^ 2 * (1 - 1 / (p : ℝ) ^ k) := by
        refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp1.le l1)
      refine (add_le_add_left l2 _).trans ?_
      rw [axLemmaBound, Nat.log_pow hp.one_lt, Nat.cast_sub hlt.le]
      push_cast
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      rw [show (p : ℝ) ^ (k + 1) - p ^ k = p ^ k * (p - 1) by ring]
      apply le_of_eq
      field_simp
      ring
  · push Not at h
    obtain ⟨q, hq, h⟩ := h
    rw [Finset.mem_Icc] at hq
    refine ⟨q, 0, by omega, by omega, le_rfl, ?_, ?_⟩
    · rw [norm_natCast_padicAlgClosure, Padic.norm_natCast_eq_one_iff.2
        ((hp.coprime_iff_not_dvd).2 fun d => h (Nat.modEq_zero_iff_dvd.2 d))]
      simp
    · simpa using axLemmaBound_mono (Nat.sub_le m q)

theorem ax_aux (H : Subgroup (Γ p)) (n : ℕ) : ∀ (a : Qp p) (P : (Qp p)[X]) (r : ℝ), P ≠ 0 →
    P.natDegree ≤ n → (∀ g ∈ H, P.map (g : Qp p →+* Qp p) = P) → P.IsRoot a →
    (∀ g ∈ H, ‖g a - a‖ ≤ r) → ∃ b, (∀ g ∈ H, g b = b) ∧ ‖a - b‖ ≤ (p : ℝ) ^ axLemmaBound p n * r := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a P r hP hn hi ha hr
  have hr0 : 0 ≤ r := by simpa using hr 1 H.one_mem
  by_cases hfix : ∀ g ∈ H, g a = a
  · exact ⟨a, hfix, by simp; positivity⟩
  push Not at hfix
  obtain ⟨g₀, hg₀, hne⟩ := hfix
  have hr1 : 0 < r := (norm_pos_iff.2 (sub_ne_zero.2 hne)).trans_le (hr g₀ hg₀)
  let S := P.roots.toFinset.filter fun b => ∃ g ∈ H, g a = b
  have hS : ∀ b, b ∈ S ↔ ∃ g ∈ H, g a = b := fun b => by
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP, and_iff_right_iff_imp]
    rintro ⟨g, hg, rfl⟩
    rw [← hi g hg]
    exact IsRoot.map (f := (g : Qp p →+* Qp p)) ha
  have hm : 2 ≤ S.card := Finset.one_lt_card.2 ⟨_, (hS _).2 ⟨g₀, hg₀, rfl⟩, _, (hS _).2 ⟨1, H.one_mem, rfl⟩, hne⟩
  have hmn : S.card ≤ n := (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans hn))
  let f : (Qp p)[X] := ∏ b ∈ S, (X - C b)
  have hf : f.Monic := monic_prod_X_sub_C _ _
  have hfd : f.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card _ _
  have hfi : ∀ g ∈ H, f.map (g : Qp p →+* Qp p) = f := fun g hg => by
    simp only [f, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_bij (fun b _ => g b) (fun b hb => ?_) (fun _ _ _ _ h => g.injective h)
      (fun b hb => ?_) fun _ _ => rfl
    · obtain ⟨h, hh, rfl⟩ := (hS _).1 hb
      exact (hS _).2 ⟨g * h, mul_mem hg hh, rfl⟩
    · obtain ⟨h, hh, rfl⟩ := (hS _).1 hb
      exact ⟨(g⁻¹ * h) a, (hS _).2 ⟨_, mul_mem (inv_mem hg) hh, rfl⟩, by simp⟩
  obtain ⟨q, e, hq0, hq, he, h1, h2⟩ := ex_choose (p := p) S.card hm
  have hd : (hasseDeriv q f).natDegree = S.card - q := by rw [natDegree_hasseDeriv, hfd]
  obtain ⟨β, hβ, hb⟩ := exists_root_near (hasseDeriv q f) (by omega) a
  have hl : (hasseDeriv q f).leadingCoeff = S.card.choose q := by
    rw [leadingCoeff, hd, hasseDeriv_coeff, Nat.sub_add_cancel hq.le, ← hfd, hf.coeff_natDegree, mul_one]
  have h3 : ‖(hasseDeriv q f).eval a‖ ≤ r ^ (S.card - q) := by
    have := coeff_prod_le r hr0 (S.val.map fun b => b - a) (fun b hb => by
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
      obtain ⟨h, hh, rfl⟩ := (hS _).1 hc
      exact hr h hh) q
    have e : ((S.val.map fun b => b - a).map fun b => X - C b).prod = taylor a f := by
      rw [Multiset.map_map, taylor_apply, Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun b _ => ?_
      simp; ring
    rw [e, taylor_coeff, Multiset.card_map, Finset.card_val] at this
    refine le_of_mul_le_mul_right ?_ (pow_pos hr1 q)
    rwa [← pow_add, Nat.sub_add_cancel hq.le]
  rw [hl, hd] at hb
  have h4 : ‖a - β‖ ≤ (p : ℝ) ^ e * r := by
    refine le_of_pow_le_pow_left₀ (by omega : S.card - q ≠ 0) (by positivity) ?_
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left (hb.trans h3) (show 0 ≤ ((p : ℝ) ^ e) ^ (S.card - q) by positivity)
    nlinarith [pow_nonneg (norm_nonneg (a - β)) (S.card - q)]
  have h5 : r ≤ (p : ℝ) ^ e * r := le_mul_of_one_le_left hr0 (Real.one_le_rpow hp1 he)
  obtain ⟨b, hb1, hb2⟩ := ih (S.card - q) (by omega) β (hasseDeriv q f) ((p : ℝ) ^ e * r)
    (by rintro h; rw [h] at hd; simp at hd; omega) hd.le (fun g hg => by
      ext k
      rw [coeff_map, hasseDeriv_coeff, map_mul, map_natCast, ← coeff_map, hfi g hg]) hβ fun g hg => by
      have : g β - β = (g a - a) + ((a - β) + -g (a - β)) := by rw [map_sub]; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hr g hg).trans h5) ?_)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h4 ?_)
      rwa [norm_neg, norm_gal]
  have h6 := axLemmaBound_mono (p := p) hmn
  have h7 := axLemmaBound_nonneg (p := p) (S.card - q)
  refine ⟨b, hb1, ?_⟩
  rw [← sub_add_sub_cancel a β b]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h4.trans ?_) (hb2.trans ?_))
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) hr0
  · rw [← mul_assoc, ← Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) hr0


theorem ax0 (H : Subgroup (Γ p)) (a : Qp p) (r : ℝ) (hr : ∀ g ∈ H, ‖g a - a‖ ≤ r) :
    ∃ b, (∀ g ∈ H, g b = b) ∧ ‖a - b‖ ≤ (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * r := by
  have hi : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  obtain ⟨b, h1, h2⟩ := ax_aux H _ a ((minpoly ℚ_[p] a).map (algebraMap _ _)) r
    (Polynomial.map_ne_zero (minpoly.ne_zero hi)) le_rfl (fun g _ => by
      rw [Polynomial.map_map]; congr 1; ext x; simp) (by simp [IsRoot, eval_map_algebraMap]) hr
  refine ⟨b, h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (by simpa using hr 1 H.one_mem))⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).pos) (axLemmaBound_le _)

variable (p) in
theorem ax : T.AxLemmaSmallConstant p := by
  intro H x r h0 hr
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := Qp p)) x r h0
  rw [dist_eq_norm] at ha
  obtain ⟨b, h1, h2⟩ := ax0 H a r fun g hg => by
    rw [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub, ← σC_coe]
    have : σC g a - a = (σC g x - x) + ((x - a) + -σC g (x - a)) := by rw [map_sub]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hr g hg) ?_)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.le ?_)
    rw [norm_neg, norm_σC]; exact ha.le
  refine ⟨b, h1, ?_⟩
  rw [← sub_add_sub_cancel x a b]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha.le.trans ?_) ?_)
  · exact le_mul_of_one_le_left h0.le (Real.one_le_rpow (by exact_mod_cast (Fact.out : p.Prime).pos) (by positivity))
  · rwa [← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends]
end TameTaylorWilesSystems
end
section

open Matrix

namespace TameTaylorWilesSystems.Fr
noncomputable section
variable {F : Type} [Field F]

def Zsp {m : ℕ} (P : Fin m → Prop) : Submodule F (Fin m → F) where
  carrier := {v | ∀ b, P b → v b = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb b h => by simp [ha b h, hb b h]
  smul_mem' := fun c v hv b h => by simp [hv b h]

theorem mem_Zsp {m : ℕ} {P : Fin m → Prop} {v : Fin m → F} : v ∈ Zsp P ↔ ∀ b, P b → v b = 0 := Iff.rfl

theorem finrank_Zsp {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    Module.finrank F (Zsp (F := F) P) = (Finset.univ.filter fun b => ¬ P b).card := by
  let f : (Fin m → F) →ₗ[F] ({b // P b} → F) := LinearMap.funLeft F F Subtype.val
  have hs : Function.Surjective f := LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective
  have hk : LinearMap.ker f = Zsp P := by
    ext v
    simp only [LinearMap.mem_ker, mem_Zsp, f, funext_iff, LinearMap.funLeft_apply,
      Pi.zero_apply, Subtype.forall]
  have := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hs, finrank_top, hk, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype] at this
  have e := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun b => P b)
  rw [Finset.card_univ, Fintype.card_fin] at e
  omega

theorem cnt {m : ℕ} (ν : Fin m → ℕ) (w : ℕ) : (Finset.univ.filter fun b => ¬ ν b < w).card =
    (Finset.univ.filter fun b => w = ν b).card + (Finset.univ.filter fun b => ¬ ν b < w + 1).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun b _ h1 h2 => by omega)]
  congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega

theorem count_map_univ_eq_card_filter {m : ℕ} (ν : Fin m → ℕ) (w : ℕ) :
    (Finset.univ.val.map ν).count w = (Finset.univ.filter fun b => w = ν b).card := by
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]

theorem weight_multiset_le_of_strict_injective {n n' : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} {U : Matrix (Fin n) (Fin n') F}
    (fil : Fil μ μ' U) (st : ∀ (i : ℕ) (v : Fin n' → F), (∀ a, μ a < i → (U *ᵥ v) a = 0) →
      ∀ b, μ' b < i → v b = 0) :
    Finset.univ.val.map μ' ≤ Finset.univ.val.map μ := by
  have ml : ∀ i, ∀ v ∈ Zsp (F := F) (μ' · < i), U.mulVecLin v ∈ Zsp (F := F) (μ · < i) :=
    fun i v hv a ha => by
      rw [mulVecLin_apply, mulVec, dotProduct]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : μ' b < i
      · rw [hv b hb, mul_zero]
      · rw [fil a b (by omega), zero_mul]
  have inj : Function.Injective U.mulVecLin := (injective_iff_map_eq_zero _).2 fun v hv => funext fun b =>
    st (Finset.univ.sup μ' + 1) v (fun a _ => by rw [← mulVecLin_apply, hv]; rfl) b
      (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ b)))
  let S := fun i => (Zsp (F := F) (μ' · < i)).map U.mulVecLin
  have dS : ∀ i, Module.finrank F (S i) = Module.finrank F (Zsp (F := F) (μ' · < i)) := fun i =>
    (Submodule.equivMapOfInjective _ inj _).finrank_eq.symm
  have key : ∀ i, Module.finrank F (S i) + Module.finrank F (Zsp (F := F) (μ · < i + 1)) ≤
      Module.finrank F (Zsp (F := F) (μ · < i)) + Module.finrank F (S (i + 1)) := fun i => by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S i) (Zsp (F := F) (μ · < i + 1))
    have h2 : S i ⊔ Zsp (F := F) (μ · < i + 1) ≤ Zsp (F := F) (μ · < i) :=
      sup_le (Submodule.map_le_iff_le_comap.2 fun v hv => ml i v hv) fun v hv a ha => hv a (by omega)
    have h3 : S i ⊓ Zsp (F := F) (μ · < i + 1) ≤ S (i + 1) := by
      rintro w ⟨⟨v, hv, rfl⟩, hw⟩
      exact ⟨v, fun b hb => st (i + 1) v hw b hb, rfl⟩
    have := Submodule.finrank_mono h2
    have := Submodule.finrank_mono h3
    omega
  refine Multiset.le_iff_count.2 fun w => ?_
  have := key w
  rw [dS, dS, finrank_Zsp, finrank_Zsp, finrank_Zsp, finrank_Zsp, cnt μ' w, cnt μ w] at this
  rw [count_map_univ_eq_card_filter, count_map_univ_eq_card_filter]
  omega

theorem sum_castLE {n i : ℕ} (hi : i ≤ n) (f : Fin n → F) (hf : ∀ k : Fin n, i ≤ k.val → f k = 0) :
    ∑ k, f k = ∑ k : Fin i, f (Fin.castLE hi k) := by
  rw [show ∑ k : Fin i, f (Fin.castLE hi k) = ∑ k ∈ Finset.univ.map (Fin.castLEEmb hi), f k by
    rw [Finset.sum_map]; rfl]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hf k ?_).symm
  by_contra h
  exact hk (Finset.mem_map.2 ⟨⟨k, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem card_lt {n i : ℕ} (hi : i ≤ n) :
    (Finset.univ.filter fun a : Fin n => ¬ i ≤ a.val).card = i := by
  have : (Finset.univ.filter fun a : Fin n => ¬ i ≤ a.val) = Finset.univ.map (Fin.castLEEmb hi) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h => ⟨⟨a, by omega⟩, Fin.ext rfl⟩, fun ⟨b, e⟩ => by rw [← e]; simp [Fin.castLEEmb]⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem block_det {n m i : ℕ} (hi : i ≤ n) {M : Matrix (Fin n) (Fin n) F} (hM : M.BlockTriangular id)
    {c : Matrix (Fin n) (Fin m) F} (hc : Function.Injective c.mulVecLin)
    (hr : LinearMap.range c.mulVecLin = Zsp (F := F) (fun a : Fin n => i ≤ a.val))
    {N : Matrix (Fin m) (Fin m) F} (e : M * c = c * N) :
    ∃ _ : m = i, N.det = ∏ a : Fin i, M (Fin.castLE hi a) (Fin.castLE hi a) := by
  have hm : m = i := by
    have h1 := LinearMap.finrank_range_of_inj hc
    rw [hr, finrank_Zsp, card_lt hi, Module.finrank_fin_fun] at h1
    exact h1.symm
  subst hm
  refine ⟨rfl, ?_⟩
  set emb := Fin.castLE hi
  have z : ∀ a : Fin n, m ≤ a.val → ∀ b, c a b = 0 := fun a ha b => by
    have : c.mulVecLin (Pi.single b 1) ∈ Zsp (F := F) (fun a : Fin n => m ≤ a.val) := hr ▸ ⟨_, rfl⟩
    simpa [mulVec_single_one] using this a ha
  let B := c.submatrix emb id
  have top : ∀ (v : Fin m → F) a, (c *ᵥ v) (emb a) = (B *ᵥ v) a := fun v a => rfl
  have hB : IsUnit B := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    apply hc
    ext a
    simp only [mulVecLin_apply]
    by_cases ha : m ≤ a.val
    · simp [mulVec, dotProduct, z a ha]
    · have := congrFun hvw ⟨a, by omega⟩
      rwa [← top, ← top] at this
  have e2 : M.submatrix emb emb * B = B * N := by
    ext a b
    have := congrFun (congrFun e (emb a)) b
    rw [Matrix.mul_apply, sum_castLE hi _ fun k hk => by rw [z k hk b, mul_zero]] at this
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact this
  have e3 := congrArg Matrix.det e2
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at e3
  have hd : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hB).ne_zero
  rw [← mul_left_cancel₀ hd e3, Matrix.det_of_isUpperTriangular]
  · rfl
  · intro a b hab
    exact hM (show emb b < emb a from hab)

end
end TameTaylorWilesSystems.Fr
end
section

open PadicHodge
namespace TameTaylorWilesSystems.T
def FontaineLaffaillePeriodMatrix (p : ℕ) [Fact p.Prime] : Prop := ∀ (n h : ℕ) (E : PadicHodge.PadicCoeffField p) (X : GL (Fin n) (PadicHodge.OE E)) μ ρ Y,
  FiniteDimensional ℚ_[p] E → h + 2 ≤ p → IsFontaineLaffaille (p := p) h X μ ρ Y →
  ∃ (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (M : GL (Fin n) (BdRPlusWithCoefficients p (OE E))),
    BreuilKisin.Inv ⊤ ρ P ∧ P * Q = tB p (OE E) ^ h • (1 : Matrix (Fin n) (Fin n) _) ∧
    P.map (BreuilKisin.fB (OE E)) = P * (X.val * Matrix.diagonal fun j => (p : OE E) ^ μ j).map (BreuilKisin.aB (OE E)) ∧
    P.map (iota p (OE E)) = M.val * Matrix.diagonal fun j => xiD p (OE E) ^ μ j
def HodgeFiltrationCoefficientRational (p : ℕ) [Fact p.Prime] : Prop := ∀ (n h : ℕ) (E : PadicHodge.PadicCoeffField p) (ρ : Γ p → GL (Fin n) (PadicHodge.OE E))
  (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))), FiniteDimensional ℚ_[p] E → BreuilKisin.Inv ⊤ ρ P →
  P * Q = tB p (OE E) ^ h • (1 : Matrix (Fin n) (Fin n) _) →
  ∃ (γ : Matrix (Fin n) (Fin n) (OE E)) (μ : Fin n → ℕ) (M : GL (Fin n) (BdRPlusWithCoefficients p (OE E))), γ.det ≠ 0 ∧
    P.map (iota p (OE E)) * γ.map (coeffAinfToBdRPlus p (OE E) ∘ aR p (OE E)) = M.val * Matrix.diagonal fun j => xiD p (OE E) ^ μ j
end TameTaylorWilesSystems.T
end
