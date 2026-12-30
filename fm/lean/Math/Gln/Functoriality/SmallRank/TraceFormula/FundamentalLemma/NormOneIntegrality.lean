import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisInduction
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.SelfDualLatticeClasses
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.PowerBasisFunctional
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.TraceDual
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FactorClasses
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.KappaLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.DifferentSign
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.NormFormLattices
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteQuotients
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.SelfDualLattices
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.NormOneIntegral
open UnitaryTraceFormula.IntegralClosureIndex Polynomial
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}

theorem fld_int (hF : LF F q ϖ) {E : Type} [CommRing E] [Algebra F E] [FiniteDimensional F E] (hE : IsField E)
    (σ : E ≃ₐ[F] E) {x : E} (h : x * σ x = 1) : IsIntegral (oF F) x := by
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field E := hE.toField
  have h1 : spectralNorm F E x = spectralNorm F E (σ x) := spectralNorm_eq_of_equiv σ x
  have h2 : spectralNorm F E x * spectralNorm F E (σ x) = 1 := by
    have := map_mul (spectralMulAlgNorm F E) x (σ x)
    rw [h, map_one] at this
    simpa only [spectralMulAlgNorm_def] using this.symm
  refine UnitaryTraceFormula.OrbitalIntegralFormula.spec_int ?_
  rw [← h1] at h2
  nlinarith [spectralNorm_nonneg (K := F) x]

theorem mul_f_pow {R : Type} [CommRing R] {f : R} (hf : f * f = f) (t : R) (n : ℕ) : f * (t * f) ^ n = f * t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ih]
    linear_combination t ^ n * t * hf

theorem nonsplit_gen (hF : LF F q ϖ) {R : Type} [CommRing R] [Algebra F R] [FiniteDimensional F R] {f : R} (hf : f * f = f)
    (hne : f ≠ 0) (τ : R ≃ₐ[F] R) (hτ : τ f = f) (hfld : ∀ x : R, x * f ≠ 0 → ∃ y, x * y = f) {t : R} (ht : t * τ t = 1) :
    IsIntegral (oF F) (t * f) := by
  let I : Ideal R := Ideal.span {1 - f}
  have hI : ∀ x, x ∈ I ↔ x * f = 0 := by
    intro x
    constructor
    · intro h
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
      linear_combination (-c) * hf
    · intro h
      refine Ideal.mem_span_singleton'.2 ⟨x, ?_⟩
      linear_combination -h
  have hE : IsField (R ⧸ I) := by
    refine ⟨⟨0, 1, ?_⟩, mul_comm, ?_⟩
    · intro h
      have : (1 : R) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact h.symm
      exact hne (by simpa using (hI 1).1 this)
    · intro x hx
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hu : u * f ≠ 0 := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.2 ((hI u).2 h))
      obtain ⟨y, hy⟩ := hfld u hu
      refine ⟨Ideal.Quotient.mk I y, ?_⟩
      rw [← map_mul, hy, ← map_one (Ideal.Quotient.mk I)]
      refine Ideal.Quotient.eq.2 ((hI _).2 ?_)
      linear_combination hf
  have hIm : I = I.map ((τ : R ≃ₐ[F] R) : R →+* R) := by
    simp only [I, Ideal.map_span, Set.image_singleton]
    congr 2
    show 1 - f = τ (1 - f)
    rw [map_sub, map_one, hτ]
  let σ : (R ⧸ I) ≃ₐ[F] (R ⧸ I) := Ideal.quotientEquivAlg I I τ hIm
  haveI : FiniteDimensional F (R ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F I).toLinearMap (Ideal.Quotient.mkₐ_surjective F I)
  have hx : Ideal.Quotient.mk I t * σ (Ideal.Quotient.mk I t) = 1 := by
    have : σ (Ideal.Quotient.mk I t) = Ideal.Quotient.mk I (τ t) := rfl
    rw [this, ← map_mul, ht, map_one]
  obtain ⟨g, hg, he⟩ := fld_int hF hE σ hx
  have h0 : eval₂ (algebraMap (oF F) R) t g ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
    exact he
  have h1 : eval₂ (algebraMap (oF F) R) t g * f = 0 := (hI _).1 h0
  have h2 : f * eval₂ (algebraMap (oF F) R) (t * f) g = f * eval₂ (algebraMap (oF F) R) t g := by
    simp only [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, mul_f_pow hf, mul_left_comm]
  refine ⟨X * g, monic_X.mul hg, ?_⟩
  rw [eval₂_mul, eval₂_X]
  linear_combination t * h2 + t * h1

variable {A : Type} [CommRing A] [Algebra F A]

def cj (a b : F) (A : Type) [CommRing A] [Algebra F A] : QuadraticBaseChange₂ a b A ≃ₐ[F] QuadraticBaseChange₂ a b A where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' r := star_inclusion (algebraMap F A r)

variable {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}

theorem fld_B (hd : Dec (F := F) a b e π s) {i : Fin k} (hi : i ∉ s) (x : QuadraticBaseChange₂ a b A) (hx : x * iA a b (e i) ≠ 0) :
    ∃ y, x * y = iA a b (e i) := by
  have he := hd.idem i
  have hn0 := hd.ne i
  by_cases hn : QuadraticAlgebra.norm x * e i = 0
  · exfalso
    have hxr : x * iA a b (e i) = ⟨x.re * e i, x.im * e i⟩ := by
      ext <;> simp [iA]
    set u := x.re
    set v := x.im
    have hnd : (u * u + algebraMap F A b * u * v - algebraMap F A a * v * v) * e i = 0 := hn
    by_cases hv : v * e i = 0
    · have hu : u * e i = 0 := by
        by_contra hu
        obtain ⟨y, hy⟩ := hd.field i u hu
        apply hn0
        have h1 : u * u * e i = 0 := by
          linear_combination hnd - (algebraMap F A b * u) * hv + (algebraMap F A a * v) * hv
        linear_combination (y * y) * h1 - (u * y + e i) * e i * hy - (e i + 1) * he
      exact hx (by rw [hxr, hu, hv]; rfl)
    · obtain ⟨y, hy⟩ := hd.field i v hv
      refine hi ((hd.spl i).2 ⟨- u * y * e i, ?_, ?_⟩)
      · linear_combination (- u * y) * he
      · linear_combination (y * y) * hnd + (u * u * y * y - algebraMap F A b * u * y + algebraMap F A a * (e i + 1)) * he +
          (- algebraMap F A b * u * y * e i + algebraMap F A a * e i * (v * y + e i)) * hy
  · obtain ⟨y, hy⟩ := hd.field i _ hn
    refine ⟨star x * iA a b y, ?_⟩
    have h1 := QuadraticAlgebra.algebraMap_norm_eq_mul_star x
    have h2 : iA a b (QuadraticAlgebra.norm x) * iA a b y = iA a b (e i) := by rw [← map_mul, hy]
    rw [← mul_assoc, ← h1]; exact h2

theorem nonsplit (hF : LF F q ϖ) [FiniteDimensional F A] (hd : Dec (F := F) a b e π s) {i : Fin k} (hi : i ∉ s) {t : QuadraticBaseChange₂ a b A}
    (ht : star t * t = 1) : IsIntegral (oF F) (t * iA a b (e i)) := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  refine nonsplit_gen hF (f := iA a b (e i)) (by rw [← map_mul, hd.idem]) ?_ (cj a b A) (star_inclusion _) (fld_B hd hi) ?_
  · intro h
    exact hd.ne i (QuadraticAlgebra.algebraMap_injective (h.trans (map_zero _).symm))
  · show t * star t = 1
    rw [mul_comm]; exact ht
end UnitaryTraceFormula.Fl.NormOneIntegral
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.NormOneIntegral
open UnitaryTraceFormula.IntegralClosureIndex Function
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A]
variable {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}
  {p : Fin k → QuadraticBaseChange₂ a b A} {r : Fin k → Aˣ} {W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)}

theorem no_line (hF : LF F q ϖ) {V : Type} [AddCommGroup V] [Module F V] {M : Submodule (oF F) V} (hM : M.FG) {v : V}
    (hv : v ≠ 0) (h : ∀ j : ℕ, (ϖ ^ j)⁻¹ • v ∈ M) : False := by
  haveI := hF.ultra
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F V, φ v ≠ 0 := by
    by_contra hc
    exact hv ((Module.forall_dual_apply_eq_zero_iff F v).1 fun φ => by_contra fun h => hc ⟨φ, h⟩)
  obtain ⟨T, rfl⟩ := hM
  have hb : ∀ y ∈ Submodule.span (oF F) (T : Set V), ‖φ y‖ ≤ ∑ t ∈ T, ‖φ t‖ := by
    intro y hy
    have h0 : 0 ≤ ∑ t ∈ T, ‖φ t‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    induction hy using Submodule.span_induction with
    | mem x hx => exact Finset.single_le_sum (f := fun t => ‖φ t‖) (fun _ _ => norm_nonneg _) hx
    | zero => simpa using h0
    | add x y _ _ hx hy =>
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    | smul c x _ hx =>
      have hc := (mem_integers_iff_norm_le_one₁₈ hF).1 c.2
      have e1 : c • x = (c : F) • x := rfl
      rw [e1, map_smul, smul_eq_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hx
  have hp := norm_pos_iff.2 hφ
  have hϖ := norm_pos_iff.2 hF.ne
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((∑ t ∈ T, ‖φ t‖) / ‖φ v‖) ((one_lt_inv₀ hϖ).2 hF.lt)
  have h1 := hb _ (h j)
  rw [map_smul, smul_eq_mul, norm_mul, norm_inv, norm_pow] at h1
  rw [div_lt_iff₀ hp, inv_pow] at hj
  exact absurd h1 (not_le.2 hj)

theorem normOneElement_p (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) (n : Fin k → ℤ) {i : Fin k} (hi : i ∈ s) :
    ((TorusElementOfExponents s r W n : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * p i = iA a b ((r i ^ (- n i) : Aˣ) : A) * p i := by
  have P := S.pd i hi
  have h1 := prod_fix S hd (p_E S hi) (fun l => - n l) n _ (Finset.erase_subset i s) (Finset.notMem_erase _ _)
  have h2 := p_E S hi
  unfold TorusElementOfExponents
  rw [← Finset.mul_prod_erase s _ hi, Units.val_mul, mul_assoc, h1, val_torusFactor S hi]
  linear_combination (-1 : QuadraticBaseChange₂ a b A) * h2 + iA a b ((r i ^ (- n i) : Aˣ) : A) * P.idem + iA a b ((r i ^ n i : Aˣ) : A) * P.orth

theorem normOneElement_ps (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) (n : Fin k → ℤ) {i : Fin k} (hi : i ∈ s) :
    ((TorusElementOfExponents s r W n : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * star (p i) = iA a b ((r i ^ n i : Aˣ) : A) * star (p i) := by
  have P := S.pd i hi
  have h1 := prod_fix S hd (ps_E S hi) (fun l => - n l) n _ (Finset.erase_subset i s) (Finset.notMem_erase _ _)
  have h2 := ps_E S hi
  have h3 : star (p i) * star (p i) = star (p i) := by rw [← star_mul', P.idem]
  unfold TorusElementOfExponents
  rw [← Finset.mul_prod_erase s _ hi, Units.val_mul, mul_assoc, h1, val_torusFactor S hi]
  linear_combination (-1 : QuadraticBaseChange₂ a b A) * h2 + iA a b ((r i ^ (- n i) : Aˣ) : A) * P.orth + iA a b ((r i ^ n i : Aˣ) : A) * h3

theorem torusElementOfExponents_add (n n' : Fin k → ℤ) : TorusElementOfExponents s r W (n + n') = TorusElementOfExponents s r W n * TorusElementOfExponents s r W n' := by
  unfold TorusElementOfExponents
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Tm
  simp only [Pi.add_apply, neg_add, zpow_add, map_mul, starUnit_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem unit_factor (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {i : Fin k} (hi : i ∈ s) {r0 : A}
    (h1 : r0 * e i = r0) (h0 : r0 ≠ 0) : ∃ (m : ℤ) (u v : A), IsIntegral (oF F) u ∧ IsIntegral (oF F) v ∧ u * v = e i ∧
      r0 = ((r i ^ m : Aˣ) : A) * u := by
  have he := hd.idem i
  have hpe := hd.pe i hi
  have hxc : ∀ c : A, c * e i = c → (r i : A) * c = π i * c := by
    intro c hc
    rw [S.hr i hi]; linear_combination (-1 : A) * hc
  have hxn : ∀ (n : ℕ) (c : A), c * e i = c → (r i : A) ^ n * c = π i ^ n * c := by
    intro n
    induction n with
    | zero => intro c _; simp
    | succ n ih =>
      intro c hc
      rw [pow_succ, pow_succ, mul_assoc, mul_assoc, hxc c hc, ih (π i * c) (by rw [mul_assoc, hc])]
  obtain ⟨n, u, v, hu, hv, huv, h⟩ := hd.unif i hi r0 h1 h0
  have hei := int_idem (F := F) he
  rcases h with h | h
  · refine ⟨n, u * e i, v * e i, hu.mul hei, hv.mul hei, by linear_combination e i * e i * huv + (e i + 1) * he, ?_⟩
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hxn n _ (by linear_combination u * he), ← mul_assoc, ← h, h1]
  · have hue : u * e i = u := by rw [← h]; linear_combination π i ^ n * h1
    refine ⟨-n, u, v, hu, hv, huv, ?_⟩
    have e1 : ((r i ^ (n : ℤ) : Aˣ) : A) * r0 = u := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, hxn n _ h1, mul_comm, h]
    rw [← e1, zpow_neg, ← mul_assoc, Units.inv_mul, one_mul]

variable [FiniteDimensional F A]

theorem dec_T (hF : LF F q ϖ) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ TT a b A) :
    ∃ n : Fin k → ℤ, (∀ i, i ∉ s → n i = 0) ∧ (TorusElementOfExponents s r W n)⁻¹ * t ∈ T0 a b A := by
  have h1 : ∀ i, i ∈ s → ∃ (m : ℤ) (u v : A), IsIntegral (oF F) u ∧ IsIntegral (oF F) v ∧ u * v = e i ∧
      (t : QuadraticBaseChange₂ a b A) * p i = iA a b (((r i ^ m : Aˣ) : A) * u) * p i := by
    intro i hi
    have P := S.pd i hi
    obtain ⟨r0, hr0, hr1⟩ := P.rho t
    have h0 : r0 ≠ 0 := by
      rintro rfl
      have h2 : p i = 0 := by
        have := congrArg (fun x => ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * x) hr1
        simpa using this
      apply hd.ne i
      apply QuadraticAlgebra.algebraMap_injective
      have := P.sum
      rw [h2] at this
      simpa using this.symm
    obtain ⟨m, u, v, hu, hv, huv, h⟩ := unit_factor S hd hi hr0 h0
    exact ⟨m, u, v, hu, hv, huv, by rw [← h]; exact hr1⟩
  choose! m u v hu hv huv hm using h1
  let n : Fin k → ℤ := fun i => if i ∈ s then - m i else 0
  have hn : ∀ i ∈ s, - n i = m i := fun i hi => by simp [n, hi]
  refine ⟨n, fun i hi => by simp [n, hi], ?_⟩
  have hT : (TorusElementOfExponents s r W n)⁻¹ * t ∈ TT a b A := Subgroup.mul_mem _ (Subgroup.inv_mem _ (torusElementOfExponents_mem_torus n)) ht
  obtain ⟨t', ht'⟩ : ∃ t', t' = (TorusElementOfExponents s r W n)⁻¹ * t := ⟨_, rfl⟩
  rw [← ht'] at hT ⊢
  have hst : star (t' : QuadraticBaseChange₂ a b A) * t' = 1 := mem_TT.1 hT
  have hVt : ((TorusElementOfExponents s r W n : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * t' = t := by
    rw [ht', ← Units.val_mul, mul_inv_cancel_left]
  have hp1 : ∀ i ∈ s, (t' : QuadraticBaseChange₂ a b A) * p i = iA a b (u i) * p i := by
    intro i hi
    have e1 := normOneElement_p S hd n hi
    rw [hn i hi] at e1
    have e2 := hm i hi
    have e3 : ((TorusElementOfExponents s r W n : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * ((t' : QuadraticBaseChange₂ a b A) * p i) =
        ((TorusElementOfExponents s r W n : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * (iA a b (u i) * p i) := by
      rw [← mul_assoc, hVt, e2, mul_left_comm _ (iA a b (u i)), e1]
      simp only [iA, map_mul]
      ring
    exact (Units.mul_right_inj _).1 e3
  have hp2 : ∀ i ∈ s, (t' : QuadraticBaseChange₂ a b A) * star (p i) = iA a b (v i) * star (p i) := by
    intro i hi
    have a1 := ps_E S hi
    have a2 : iA a b (u i) * iA a b (v i) = iA a b (e i) := by rw [← map_mul, huv i hi]
    have a3 : star (t' : QuadraticBaseChange₂ a b A) * star (p i) = iA a b (u i) * star (p i) := by
      rw [← star_mul', hp1 i hi, star_mul', star_inclusion]
    have a4 : (t' : QuadraticBaseChange₂ a b A) * star (t' : QuadraticBaseChange₂ a b A) = 1 := by rw [mul_comm]; exact hst
    linear_combination (-(t' : QuadraticBaseChange₂ a b A)) * a1 - (t' : QuadraticBaseChange₂ a b A) * star (p i) * a2 -
      iA a b (v i) * (t' : QuadraticBaseChange₂ a b A) * a3 + iA a b (v i) * star (p i) * a4
  have hint : IsIntegral (oF F) (t' : QuadraticBaseChange₂ a b A) := by
    have e1 : (1 : QuadraticBaseChange₂ a b A) = ∑ i, iA a b (e i) := by
      rw [← map_sum, hd.one, map_one]
    have e2 : (t' : QuadraticBaseChange₂ a b A) = ∑ i, (t' : QuadraticBaseChange₂ a b A) * iA a b (e i) := by
      rw [← Finset.mul_sum, ← e1, mul_one]
    rw [e2]
    refine sum_mem (S := integralClosure (oF F) (QuadraticBaseChange₂ a b A)) fun i _ => ?_
    by_cases hi : i ∈ s
    · have P := S.pd i hi
      rw [← P.sum, mul_add, hp1 i hi, hp2 i hi]
      exact ((isIntegral_inclusion₂ (hu i hi)).mul P.int).add ((isIntegral_inclusion₂ (hv i hi)).mul (ps_int S hi))
    · exact nonsplit hF hd hi hst
  exact Subgroup.subset_closure ⟨hst, hint⟩

omit [FiniteDimensional F A] in
theorem act_pow (g : (QuadraticBaseChange₂ a b A)ˣ) (ρ : Aˣ) {P : QuadraticBaseChange₂ a b A} (h : (g : QuadraticBaseChange₂ a b A) * P = iA a b (ρ : A) * P) (j : ℕ) :
    ((g ^ j : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * P = iA a b ((ρ ^ j : Aˣ) : A) * P := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul, mul_assoc, h, mul_left_comm, ih]
    simp only [iA, map_mul]
    ring

omit [FiniteDimensional F A] in
theorem act_inv (g : (QuadraticBaseChange₂ a b A)ˣ) (ρ : Aˣ) {P : QuadraticBaseChange₂ a b A} (h : (g : QuadraticBaseChange₂ a b A) * P = iA a b (ρ : A) * P) :
    ((g⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * P = iA a b ((ρ⁻¹ : Aˣ) : A) * P := by
  have e1 : iA a b ((ρ⁻¹ : Aˣ) : A) * iA a b (ρ : A) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  refine (Units.mul_right_inj g).1 ?_
  rw [Units.mul_inv_cancel_left, mul_left_comm, h, ← mul_assoc, e1, one_mul]

variable [IsReduced A]

theorem all_int (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {n : Fin k → ℤ}
    (hT : TorusElementOfExponents s r W n ∈ T0 a b A) {i : Fin k} (hi : i ∈ s) (hne : n i ≠ 0) (m : ℤ) :
    IsIntegral (oF F) (iA a b ((r i ^ m : Aˣ) : A) * p i) := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  have P := S.pd i hi
  have h := normOneElement_p S hd n hi
  have hg : ∀ j : ℕ, IsIntegral (oF F) (iA a b (((r i ^ (- n i)) ^ j : Aˣ) : A) * p i) := by
    intro j
    rw [← act_pow _ _ h]
    exact ((mem_integralUnits.1 (T0_int (pow_mem hT j))).1).mul P.int
  have hg' : ∀ j : ℕ, IsIntegral (oF F) (iA a b ((((r i ^ (- n i))⁻¹) ^ j : Aˣ) : A) * p i) := by
    intro j
    rw [← act_pow _ _ (act_inv _ _ h)]
    exact ((mem_integralUnits.1 (T0_int (pow_mem (inv_mem hT) j))).1).mul P.int
  obtain ⟨c, hc, hci⟩ : ∃ c : ℤ, c ≤ m ∧ IsIntegral (oF F) (iA a b ((r i ^ c : Aˣ) : A) * p i) := by
    have hm1 : -m ≤ (m.natAbs : ℤ) := by omega
    have hm0 : (0 : ℤ) ≤ m.natAbs := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨n i * m.natAbs, by nlinarith, ?_⟩
      have := hg' m.natAbs
      rwa [← zpow_neg, neg_neg, ← zpow_natCast, ← zpow_mul] at this
    · refine ⟨- n i * m.natAbs, by nlinarith, ?_⟩
      have := hg m.natAbs
      rwa [← zpow_natCast, ← zpow_mul] at this
  have e1 : iA a b ((r i ^ m : Aˣ) : A) * p i =
      (iA a b ((r i ^ c : Aˣ) : A) * p i) * (iA a b ((r i ^ (m - c) : Aˣ) : A) * p i) := by
    have e2 : r i ^ m = r i ^ c * r i ^ (m - c) := by rw [← zpow_add]; congr 1; ring
    rw [e2, Units.val_mul]
    simp only [iA, map_mul]
    linear_combination (-(algebraMap A (QuadraticBaseChange₂ a b A) ((r i ^ c : Aˣ) : A) * algebraMap A (QuadraticBaseChange₂ a b A) ((r i ^ (m - c) : Aˣ) : A))) * P.idem
  rw [e1]
  exact hci.mul ((isIntegral_inclusion₂ (r_int hF S hd hi (by omega))).mul P.int)

theorem torusElementOfExponents_inj (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {n : Fin k → ℤ}
    (hn : ∀ i, i ∉ s → n i = 0) (hT : TorusElementOfExponents s r W n ∈ T0 a b A) : n = 0 := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  by_contra hc
  obtain ⟨i, hne⟩ := Function.ne_iff.1 hc
  have hne : n i ≠ 0 := hne
  have hi : i ∈ s := by
    by_contra h; exact hne (hn i h)
  have P := S.pd i hi
  have he := hd.idem i
  have hinv : algebraMap F A ϖ⁻¹ * algebraMap F A ϖ = 1 := by rw [← map_mul, inv_mul_cancel₀ hF.ne, map_one]
  have hx1 : (algebraMap F A ϖ * e i) * e i = algebraMap F A ϖ * e i := by
    linear_combination algebraMap F A ϖ * he
  have hx0 : algebraMap F A ϖ * e i ≠ 0 := by
    intro h0
    apply hd.ne i
    linear_combination algebraMap F A ϖ⁻¹ * h0 - e i * hinv
  obtain ⟨m, u, v, hu, hv, huv, h⟩ := unit_factor S hd hi hx1 hx0
  obtain ⟨y, hy⟩ : ∃ y, y = iA a b v * (iA a b ((r i ^ (-m) : Aˣ) : A) * p i) := ⟨_, rfl⟩
  have hyi : IsIntegral (oF F) y := by
    rw [hy]; exact (isIntegral_inclusion₂ hv).mul (all_int hF hq S hd hT hi hne _)
  have hy1 : ϖ • y = p i := by
    have a1 : iA a b (algebraMap F A ϖ) * iA a b (e i) = iA a b ((r i ^ m : Aˣ) : A) * iA a b u := by
      rw [← map_mul, h, map_mul]
    have a2 : iA a b u * iA a b v = iA a b (e i) := by rw [← map_mul, huv]
    have a3 : iA a b ((r i ^ (-m) : Aˣ) : A) * iA a b ((r i ^ m : Aˣ) : A) = 1 := by
      rw [← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one]
    have a4 := p_E S hi
    have e0 : ϖ • y = iA a b (algebraMap F A ϖ) * y := Algebra.smul_def _ _
    rw [e0, hy]
    linear_combination (-(iA a b (algebraMap F A ϖ)) * iA a b v * iA a b ((r i ^ (-m) : Aˣ) : A)) * a4 +
      (iA a b v * iA a b ((r i ^ (-m) : Aˣ) : A) * p i) * a1 + (iA a b v * iA a b u * p i) * a3 + p i * a2 + a4
  have hy2 : y = ϖ⁻¹ • p i := by
    rw [← hy1, smul_smul, inv_mul_cancel₀ hF.ne, one_smul]
  have hp0 : p i ≠ 0 := by
    intro h0
    apply hd.ne i
    apply QuadraticAlgebra.algebraMap_injective
    have := P.sum
    rw [h0] at this
    simpa using this.symm
  refine no_line hF (isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hF).1 hp0 fun j => ?_
  induction j with
  | zero =>
    have e0 : (ϖ ^ 0)⁻¹ • p i = p i := by simp
    rw [e0]; exact P.int
  | succ j ih =>
    have e1 : (ϖ ^ (j + 1))⁻¹ • p i = ((ϖ ^ j)⁻¹ • p i) * y := by
      rw [hy2, smul_mul_smul_comm, P.idem, pow_succ, mul_inv]
    rw [e1]
    exact IsIntegral.mul ih hyi
end UnitaryTraceFormula.Fl.NormOneIntegral
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.NormOneIntegral
open UnitaryTraceFormula.IntegralClosureIndex Function
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}
variable {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}
  {p : Fin k → QuadraticBaseChange₂ a b A} {r : Fin k → Aˣ} {W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)}

theorem smulLattice_eq_unit_scale (t : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : smL t L = sc t L := by
  ext y
  rw [mem_sc]
  simp only [smL, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_latticeStabilizer {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} {u : (QuadraticBaseChange₂ a b A)ˣ} : u ∈ latticeStabiliser₂ L ↔ sc u L = L := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => rw [← smulLattice_eq_unit_scale]; exact hx
    | one => exact sc_one L
    | mul x y _ _ hx hy => rw [sc_mul, hy, hx]
    | inv x _ hx =>
      have := sc_inv_sc x L
      rwa [hx] at this
  · intro h
    exact Subgroup.subset_closure (by show smL u L = L; rw [smulLattice_eq_unit_scale, h])

theorem inv_ot_mul_mem_T0 {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ TT a b A) : (ot (((⟨t, ht⟩ : TT a b A)) : TorusQuotient a b A))⁻¹ * t ∈ T0 a b A := by
  have h1 : ((Quotient.out (s := QuotientGroup.leftRel _) (((⟨t, ht⟩ : TT a b A)) : TorusQuotient a b A) : TT a b A) : TorusQuotient a b A) =
      (((⟨t, ht⟩ : TT a b A)) : TorusQuotient a b A) := QuotientGroup.out_eq' _
  have := QuotientGroup.eq.1 h1
  rw [Subgroup.mem_subgroupOf] at this
  simpa [ot] using this

set_option linter.unusedSectionVars false
variable [FiniteDimensional F A] [IsReduced A]

theorem sd_iff (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (c : Aˣ)
    {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} : L ∈ SelfDualStableLattices (a := a) (b := b) lam X (c : A) ↔ L ∈ SDh a b lam X (c : A) := by
  haveI := hF.ultra
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun y => ?_⟩
    rw [forall_integral_form_iff_norm_le_one hF hq (fun y hy => (h2 y hy).2), ← LatticeVolumeRatio.mem_perp (LatticeVolumeRatio.good_unitaryPairing hF hq hnd c), h3]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, perp_sd hF hq hnd c h2 h3⟩

theorem L0_move (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {c : A} {t u : (QuadraticBaseChange₂ a b A)ˣ} (h : t⁻¹ * u ∈ T0 a b A)
    {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : sc u L ∈ L0 F a b lam X c) : sc t L ∈ L0 F a b lam X c := by
  have := sc_L0 hF hq (Subgroup.inv_mem _ h) hL
  have e : (t⁻¹ * u)⁻¹ * u = t := by rw [mul_inv_rev, inv_inv, mul_comm u⁻¹ t, inv_mul_cancel_right]
  rwa [← sc_mul, e] at this

theorem exists_orbit_exponents (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {c : A}
    {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : L ∈ SDh a b lam X c) :
    ∃ n : Fin k → ℤ, (∀ i, i ∉ s → n i = 0) ∧ sc (TorusElementOfExponents s r W n) L ∈ L0 F a b lam X c := by
  obtain ⟨τ, h1, -⟩ := orb_L0 hF hq hL
  obtain ⟨n, hn, ht⟩ := dec_T hF S hd (torusQuotient_out_mem_torus τ)
  exact ⟨n, hn, L0_move hF hq ht h1⟩

theorem orbit_exponents_unique (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {c : A}
    {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : L ∈ SDh a b lam X c) {n n' : Fin k → ℤ} (hn : ∀ i, i ∉ s → n i = 0)
    (hn' : ∀ i, i ∉ s → n' i = 0) (h1 : sc (TorusElementOfExponents s r W n) L ∈ L0 F a b lam X c) (h2 : sc (TorusElementOfExponents s r W n') L ∈ L0 F a b lam X c) :
    n = n' := by
  have t1 : TorusElementOfExponents s r W n ∈ TT a b A := torusElementOfExponents_mem_torus n
  have t2 : TorusElementOfExponents s r W n' ∈ TT a b A := torusElementOfExponents_mem_torus n'
  have r1 := inv_ot_mul_mem_T0 t1
  have r2 := inv_ot_mul_mem_T0 t2
  have m1 : sc (ot (((⟨_, t1⟩ : TT a b A)) : TorusQuotient a b A)) L ∈ L0 F a b lam X c := L0_move hF hq r1 h1
  have m2 : sc (ot (((⟨_, t2⟩ : TT a b A)) : TorusQuotient a b A)) L ∈ L0 F a b lam X c := L0_move hF hq r2 h2
  have e := (orb_L0 hF hq hL).unique m1 m2
  rw [← e] at r2
  have h3 := Subgroup.mul_mem _ (Subgroup.inv_mem _ r1) r2
  have e2 : ((ot (((⟨_, t1⟩ : TT a b A)) : TorusQuotient a b A))⁻¹ * TorusElementOfExponents s r W n)⁻¹ * ((ot (((⟨_, t1⟩ : TT a b A)) : TorusQuotient a b A))⁻¹ * TorusElementOfExponents s r W n') =
      TorusElementOfExponents s r W (n' - n) := by
    have e3 : TorusElementOfExponents s r W n' = TorusElementOfExponents s r W n * TorusElementOfExponents s r W (n' - n) := by
      rw [← torusElementOfExponents_add]; congr 1; abel
    rw [e3]; group
  rw [e2] at h3
  have := torusElementOfExponents_inj hF hq S hd (fun i hi => by simp [hn i hi, hn' i hi]) h3
  exact (sub_eq_zero.1 this).symm

def TorusExponentsInLattice (s : Finset (Fin k)) (r : Fin k → Aˣ) (W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A))
    (w : (QuadraticBaseChange₂ a b A)ˣ) : Set (Fin k → ℤ) :=
  {n | (∀ i, i ∉ s → n i = 0) ∧ ((TorusElementOfExponents s r W n * w : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ L}

theorem unitaryLatticeCount_count (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0)
    (hR : Lat (F := F) (MonogenicOrder (F := F) X)) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) (c : Aˣ) (w : (QuadraticBaseChange₂ a b A)ˣ) :
    (∀ L ∈ L0 F a b lam X (c : A), (TorusExponentsInLattice s r W L w).Finite) ∧
    UnitaryLatticeCount (a := a) (b := b) lam X ((c : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) =
      ∑ L ∈ (fin_L0 (X := X) (lam := lam) hF hq hnd hR c).toFinset, (TorusExponentsInLattice s r W L w).ncard := by
  let cw : Aˣ := c * QuadraticUnitNorm a b A w
  have hcw : (cw : A) = (c : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) := rfl
  have hfin := finite_stableSelfDualLatticesWithOne (X := X) (lam := lam) (a := a) (b := b) hF hq hnd cw hR
  have hy : ∀ x, x ∈ StableSelfDualLatticesWithOne a b lam X (cw : A) → sc w x ∈ SDh a b lam X (c : A) := fun x hC =>
    ⟨lat_sc hF w (isLattice_of_stableSelfDualLatticesWithOne hF hq hnd cw hR hC), St_sc hC.1 w, selfDual_scale_of_mul_norm w hC.2.2⟩
  have hex : ∀ x, x ∈ StableSelfDualLatticesWithOne a b lam X (cw : A) → ∃ n : Fin k → ℤ, (∀ i, i ∉ s → n i = 0) ∧
      sc (TorusElementOfExponents s r W n) (sc w x) ∈ L0 F a b lam X (c : A) := fun x hC => exists_orbit_exponents hF hq S hd (hy x hC)
  choose! nx hnx1 hnx2 using hex
  let f : Submodule (oF F) (QuadraticBaseChange₂ a b A) → Submodule (oF F) (QuadraticBaseChange₂ a b A) := fun x => sc (TorusElementOfExponents s r W (nx x) * w) x
  let phi : Submodule (oF F) (QuadraticBaseChange₂ a b A) → (Fin k → ℤ) → Submodule (oF F) (QuadraticBaseChange₂ a b A) := fun L n => sc (TorusElementOfExponents s r W n * w)⁻¹ L
  have key1 : ∀ L ∈ L0 F a b lam X (c : A), ∀ n ∈ TorusExponentsInLattice s r W L w,
      phi L n ∈ StableSelfDualLatticesWithOne a b lam X (cw : A) ∧ f (phi L n) = L ∧ nx (phi L n) = n := by
    intro L hL n hn
    have hC : phi L n ∈ StableSelfDualLatticesWithOne a b lam X (cw : A) := by
      refine ⟨St_sc hL.1.2.1 _, ?_, selfDual_scale_of_mul_norm _ ?_⟩
      · rw [mem_sc, inv_inv, mul_one]; exact hn.2
      · have e : (cw : A) * QuadraticAlgebra.norm (((TorusElementOfExponents s r W n * w)⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = (c : A) := by
          have e1 : QuadraticAlgebra.norm (((TorusElementOfExponents s r W n * w : (QuadraticBaseChange₂ a b A)ˣ)) : QuadraticBaseChange₂ a b A) *
              QuadraticAlgebra.norm (((TorusElementOfExponents s r W n * w)⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = 1 := by
            rw [← map_mul, Units.mul_inv, map_one]
          have e2 : QuadraticAlgebra.norm (((TorusElementOfExponents s r W n * w : (QuadraticBaseChange₂ a b A)ˣ)) : QuadraticBaseChange₂ a b A) = QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) := by
            simp only [Units.val_mul, map_mul, norm_TT (torusElementOfExponents_mem_torus n), one_mul]
          rw [e2] at e1
          rw [hcw, mul_assoc, e1, mul_one]
        rw [e]
        exact hL.1.2.2
    have hm : sc (TorusElementOfExponents s r W n) (sc w (phi L n)) = L := by
      rw [← sc_mul]; exact sc_sc_inv _ _
    have hnn : nx (phi L n) = n :=
      orbit_exponents_unique hF hq S hd (hy _ hC) (hnx1 _ hC) hn.1 (hnx2 _ hC) (by rw [hm]; exact hL)
    refine ⟨hC, ?_, hnn⟩
    show sc (TorusElementOfExponents s r W (nx (phi L n)) * w) (phi L n) = L
    rw [hnn]; exact sc_sc_inv _ _
  have key2 : ∀ x, x ∈ StableSelfDualLatticesWithOne a b lam X (cw : A) → nx x ∈ TorusExponentsInLattice s r W (f x) w ∧ phi (f x) (nx x) = x := by
    intro x hC
    refine ⟨⟨hnx1 x hC, ?_⟩, sc_inv_sc _ _⟩
    show ((TorusElementOfExponents s r W (nx x) * w : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ sc (TorusElementOfExponents s r W (nx x) * w) x
    rw [mem_sc, Units.inv_mul]
    exact hC.2.1
  have hinj : ∀ L ∈ L0 F a b lam X (c : A), Set.InjOn (phi L) (TorusExponentsInLattice s r W L w) := by
    intro L hL n hn n' hn' e
    rw [← (key1 L hL n hn).2.2, ← (key1 L hL n' hn').2.2, e]
  have hNf : ∀ L ∈ L0 F a b lam X (c : A), (TorusExponentsInLattice s r W L w).Finite := by
    intro L hL
    exact Set.Finite.of_finite_image (hfin.subset (by
      rintro _ ⟨n, hn, rfl⟩
      exact (key1 L hL n hn).1)) (hinj L hL)
  refine ⟨hNf, ?_⟩
  have hcard : UnitaryLatticeCount (a := a) (b := b) lam X ((c : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) = hfin.toFinset.card := by
    rw [← hcw]
    show Nat.card (StableSelfDualLatticesWithOne a b lam X (cw : A)) = _
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  rw [hcard, Finset.card_eq_sum_card_fiberwise (f := f) (t := (fin_L0 (X := X) (lam := lam) hF hq hnd hR c).toFinset)]
  · refine Finset.sum_congr rfl fun L hL => ?_
    have hL' : L ∈ L0 F a b lam X (c : A) := (Set.Finite.mem_toFinset _).1 hL
    rw [← (hinj L hL').ncard_image, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hC, rfl⟩
      exact ⟨nx x, (key2 x hC).1, (key2 x hC).2⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨(key1 L hL' n hn).1, (key1 L hL' n hn).2.1⟩
  · intro x hx
    have hC : x ∈ StableSelfDualLatticesWithOne a b lam X (cw : A) := (Set.Finite.mem_toFinset _).1 hx
    refine Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 ?_)
    show sc (TorusElementOfExponents s r W (nx x) * w) x ∈ L0 F a b lam X (c : A)
    rw [sc_mul]
    exact hnx2 x hC
end UnitaryTraceFormula.Fl.NormOneIntegral
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false
noncomputable section
namespace UnitaryTraceFormula.Fl.NormOneIntegral
open UnitaryTraceFormula.IntegralClosureIndex Function
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}
variable {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}
  {p : Fin k → QuadraticBaseChange₂ a b A} {r : Fin k → Aˣ} {W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)}

def compactTorusLatticeAction (a b : F) (A : Type) [CommRing A] [Algebra F A] : MulAction (T0 a b A) (Submodule (oF F) (QuadraticBaseChange₂ a b A)) where
  smul t L := sc (t : (QuadraticBaseChange₂ a b A)ˣ) L
  one_smul L := sc_one L
  mul_smul x y L := sc_mul _ _ L

theorem rel_orb (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) :
    (latticeStabiliser₂ L).relIndex (T0 a b A) = (Set.range fun t : T0 a b A => sc (t : (QuadraticBaseChange₂ a b A)ˣ) L).ncard := by
  letI := compactTorusLatticeAction (F := F) a b A
  have h := MulAction.index_stabilizer (T0 a b A) L
  have e : MulAction.stabilizer (T0 a b A) L = (latticeStabiliser₂ L).subgroupOf (T0 a b A) := by
    ext t
    rw [Subgroup.mem_subgroupOf, mem_latticeStabilizer, MulAction.mem_stabilizer_iff]
    rfl
  rw [e] at h
  exact h

theorem latticeStabilizer_unit_scale (t : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : latticeStabiliser₂ (sc t L) = latticeStabiliser₂ L := by
  ext u
  rw [mem_latticeStabilizer, mem_latticeStabilizer, ← sc_mul, mul_comm, sc_mul]
  constructor
  · intro h
    have := congrArg (sc t⁻¹) h
    rwa [sc_inv_sc, sc_inv_sc] at this
  · intro h
    rw [h]

theorem torusElementOfExponents_zero : TorusElementOfExponents s r W 0 = 1 := by
  have h := torusElementOfExponents_add (s := s) (r := r) (W := W) 0 0
  rw [add_zero] at h
  exact (mul_eq_left.1 h.symm)

variable [FiniteDimensional F A] [IsReduced A]

theorem hermitianOrbital_L0 (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0)
    (hR : Lat (F := F) (MonogenicOrder (F := F) X)) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) (c : Aˣ) :
    SelfDualOrbitCount (a := a) (b := b) lam X (c : A) = (fin_L0 (X := X) (lam := lam) hF hq hnd hR c).toFinset.card := by
  let mk : Submodule (oF F) (QuadraticBaseChange₂ a b A) → Quotient (torusOrbitSetoid a b A) := fun L => Quotient.mk (torusOrbitSetoid a b A) L
  let T := (fin_L0 (X := X) (lam := lam) hF hq hnd hR c).toFinset
  have hT : ∀ L, L ∈ T ↔ L ∈ L0 F a b lam X (c : A) := fun L => Set.Finite.mem_toFinset _
  have hrel : ∀ L L', mk L = mk L' → ∃ t ∈ TT a b A, L' = sc t L := by
    intro L L' h
    obtain ⟨t, ht, e⟩ := Quotient.exact h
    exact ⟨t, ht, e.trans (smulLattice_eq_unit_scale t L)⟩
  have hmk : ∀ (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) t, t ∈ TT a b A → mk (sc t L) = mk L := by
    intro L t ht
    refine Quotient.sound ?_
    exact (torusOrbitSetoid a b A).symm ⟨t, ht, (smulLattice_eq_unit_scale t L).symm⟩
  have hout : ∀ o, mk (Quotient.out o) = o := fun o => Quotient.out_eq o
  unfold SelfDualOrbitCount
  have hsupp : (Function.support fun o : Quotient (torusOrbitSetoid a b A) => if (Quotient.out o) ∈ SelfDualStableLattices (a := a) (b := b) lam X (c : A) then
      (latticeStabiliser₂ (Quotient.out o)).relIndex (T0 a b A) else 0) ⊆ ↑(T.image mk) := by
    intro o ho
    have hs : Quotient.out o ∈ SelfDualStableLattices (a := a) (b := b) lam X (c : A) := by
      by_contra hn
      exact ho (if_neg hn)
    obtain ⟨τ, h1, -⟩ := orb_L0 hF hq ((sd_iff hF hq hnd c).1 hs)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, (hT _).2 h1, ?_⟩)
    show mk _ = o
    rw [hmk _ _ (torusQuotient_out_mem_torus τ), hout]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.card_eq_sum_card_image mk T]
  refine Finset.sum_congr rfl fun o ho => ?_
  obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.1 ho
  have hL₁' := (hT _).1 hL₁
  obtain ⟨t, ht, e⟩ := hrel _ _ (hout (mk L₁))
  have hL₂ : Quotient.out (mk L₁) = sc t⁻¹ L₁ := by
    have h3 := sc_inv_sc t (Quotient.out (mk L₁))
    rw [← e] at h3
    exact h3.symm
  have hsd : Quotient.out (mk L₁) ∈ SelfDualStableLattices (a := a) (b := b) lam X (c : A) := by
    rw [hL₂]
    exact (sd_iff hF hq hnd c).2 (selfDualHermitian_smul_torus hF (Subgroup.inv_mem _ ht) hL₁'.1)
  rw [if_pos hsd, hL₂, latticeStabilizer_unit_scale, rel_orb, ← Set.ncard_coe_finset]
  congr 1
  ext L
  simp only [Set.mem_range, Finset.coe_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t0, rfl⟩
    exact ⟨(hT _).2 (sc_L0 hF hq t0.2 hL₁'), hmk _ _ (T0_le_TT t0.2)⟩
  · rintro ⟨hL, hm⟩
    obtain ⟨t', ht', e'⟩ := hrel _ _ hm.symm
    obtain ⟨n, hn, h0⟩ := dec_T hF S hd ht'
    refine ⟨⟨_, h0⟩, ?_⟩
    have hy := sc_L0 hF hq h0 hL₁'
    have e2 : sc (TorusElementOfExponents s r W n) (sc ((TorusElementOfExponents s r W n)⁻¹ * t') L₁) = L := by
      rw [← sc_mul, mul_inv_cancel_left, ← e']
    have hz : n = 0 := by
      refine orbit_exponents_unique hF hq S hd hy.1 hn (fun _ _ => rfl) ?_ ?_
      · rw [e2]; exact (hT _).1 hL
      · rw [torusElementOfExponents_zero, sc_one]; exact hy
    have e3 : ∀ Y : Submodule (oF F) (QuadraticBaseChange₂ a b A), sc (TorusElementOfExponents s r W n) Y = Y := fun Y => by rw [hz, torusElementOfExponents_zero, sc_one]
    exact (e3 _).symm.trans e2
end UnitaryTraceFormula.Fl.NormOneIntegral
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl
open UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.Fl.NormOneIntegral

theorem NormOneIntegral.mem_iff_sub {V : Type} [AddCommGroup V] {R : Type} [Ring R] [Module R V] {L : Submodule R V} {x x' : V}
    (h : x - x' ∈ L) : x ∈ L ↔ x' ∈ L :=
  ⟨fun hx => by simpa using L.sub_mem hx h, fun hx => by simpa using L.add_mem h hx⟩

theorem ug : UnitaryGermIdentity := by
  intro F _ q ϖ a b A _ _ X lam hD hred k e π s hd h
  obtain ⟨hF, hq, hfd, hadj, hint, hsd⟩ := hD
  haveI := hfd
  haveI := hred
  have hR := isLattice_monogenicOrder hF hadj hint
  have hnd := nondegenerate_of_isSelfDualOrder₂ hF hsd hR
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  obtain ⟨p, r, W, S⟩ := factorData_exists hF hq hd
  have hO := isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hF
  have hc : ∀ L : Submodule (oF F) (QuadraticBaseChange₂ a b A), ∃ c : ℕ, L ∈ L0 F a b lam X (h : A) → ∀ y ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A), ϖ ^ c • y ∈ L := by
    intro L
    by_cases hL : L ∈ L0 F a b lam X (h : A)
    · obtain ⟨c, hc⟩ := bdd hF hL.1.1 hO.1
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' hL⟩
  choose cL hcL using hc
  let T := (fin_L0 (X := X) (lam := lam) (a := a) (b := b) hF hq hnd hR h).toFinset
  have hT : ∀ L, L ∈ T ↔ L ∈ L0 F a b lam X (h : A) := fun L => Set.Finite.mem_toFinset _
  refine ⟨T.sup cL, fun M hM => ?_⟩
  have norms_le_uniformBound : ∀ L ∈ T, ∀ d ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A), ϖ ^ M • d ∈ L := by
    intro L hL d hdm
    have h1 : cL L ≤ M := (Finset.le_sup hL).trans hM
    have h2 := hcL L ((hT L).1 hL) d hdm
    have e1 : ϖ ^ M • d = ϖ ^ (M - cL L) • (ϖ ^ cL L • d) := by
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel h1]
    rw [e1]
    exact smul_mem_lattice_of_norm_le_one hF h2 (norm_uniformizer_pow_le_one hF _)
  let Q : Submodule (oF F) (QuadraticBaseChange₂ a b A) → (Fin k → ℤ) → (Fin k → ℤ) → Prop :=
    fun L α β => ((ExponentPairElement hF s r W M α β : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ L
  let wS : Finset (Fin k) → (QuadraticBaseChange₂ a b A)ˣ := fun S' => pu hF (QuadraticBaseChange₂ a b A) M * ∏ i ∈ S', W i (r i)
  have hNz : ∀ L, ∀ S', S' ⊆ s → TorusExponentsInLattice s r W L (wS S') = SupportedExponentPairs (Q L) s S' := by
    intro L S' hS'
    ext n
    refine and_congr_right fun _ => ?_
    show _ ↔ ((ExponentPairElement hF s r W M (ind S' - n) n : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ L
    rw [exponentPairElement_indicator_sub hF M hS', mul_comm]
  have hsh : ∀ S', S' ⊆ s → sh e π S' ((h : A) * algebraMap F A (ϖ ^ (2 * M))) =
      (h : A) * QuadraticAlgebra.norm ((wS S' : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) := by
    intro S' hS'
    rw [latticeClass_norm_aux hF S hd M hS']
    unfold sh
    rw [mul_assoc]
  have hg : ∀ L ∈ T, ExponentCountingHypotheses (Q L) s := by
    intro L hL
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro α β i hi h0 j hj
      obtain ⟨d, hdm, ed⟩ := generator_up hF S hd M α β hi h0 hj
      exact NormOneIntegral.mem_iff_sub (by rw [ed]; exact norms_le_uniformBound L hL d hdm)
    · intro α β i hi h0 j hj
      obtain ⟨d, hdm, ed⟩ := generator_dn hF S hd M α β hi h0 hj
      exact NormOneIntegral.mem_iff_sub (by rw [ed]; exact norms_le_uniformBound L hL d hdm)
    · intro S' hS'
      rw [← hNz L S' hS']
      exact (unitaryLatticeCount_count hF hq hnd hR S hd h (wS S')).1 L ((hT L).1 hL)
    · obtain ⟨d, hdm, ed⟩ := generator_pos hF S hd M (α := ind s) (β := 0)
        (fun i _ => by unfold ind; split_ifs <;> norm_num) (fun _ _ => le_rfl)
      show ((ExponentPairElement hF s r W M (ind s) 0 : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ L
      rw [ed]; exact norms_le_uniformBound L hL d hdm
  have hcnt : ∀ S' ∈ s.powerset, (UnitaryLatticeCount (a := a) (b := b) lam X (sh e π S' ((h : A) * algebraMap F A (ϖ ^ (2 * M)))) : ℤ) =
      ∑ L ∈ T, ((SupportedExponentPairs (Q L) s S').ncard : ℤ) := by
    intro S' hS'
    have hS'' := Finset.mem_powerset.1 hS'
    rw [hsh S' hS'', (unitaryLatticeCount_count hF hq hnd hR S hd h (wS S')).2]
    push_cast
    exact Finset.sum_congr rfl fun L _ => by rw [hNz L S' hS'']
  have e1 : ∀ S' ∈ s.powerset, (-1 : ℤ) ^ (s.card - S'.card) *
      (UnitaryLatticeCount (a := a) (b := b) lam X (sh e π S' ((h : A) * algebraMap F A (ϖ ^ (2 * M)))) : ℤ) =
      ∑ L ∈ T, (-1 : ℤ) ^ (s.card - S'.card) * ((SupportedExponentPairs (Q L) s S').ncard : ℤ) := fun S' hS' => by
    rw [hcnt S' hS', Finset.mul_sum]
  unfold dif
  beta_reduce
  rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.sum_congr rfl fun L hL => comb s (Q L) (hg L hL),
    hermitianOrbital_L0 hF hq hnd hR S hd h]
  simp [T]

end UnitaryTraceFormula.Fl
end
end
section
set_option linter.unusedVariables false
namespace UnitaryTraceFormula.Fl
theorem latticeKappa_of_sub (jr : JacquetRallisIdentity) (e1 : EpsilonEqOne) (e2 : EpsilonTwist) (nrm : SelfDualNormalisation) (dec : ReducedAlgebraDecomposition) (ug : UnitaryGermIdentity) (gg : GG) : KappaLatticeIdentity₂ :=
  kappaLatticeIdentity_of_epsilon (kappaFundamentalLemma_of_jacquetRallis jr nrm dec productDecomposition_holds ug gg) e1 e2
theorem of_sub2 (jr : JacquetRallisIdentity) (e1 : EpsilonEqOne) (e2 : EpsilonTwist) (nrm : SelfDualNormalisation) (uniformiserDecomposition_holds : UniformiserDecomposition) (ug : UnitaryGermIdentity) (cls : NormClassRepresentatives) (etaClassFunction_holds : EtaClassFunction)
    (etaFstClassFunction_holds : EtaFstClassFunction) (orbitalIsClassFunction_holds : OrbitalIsClassFunction) (gg3 : GeneralLinearIdentityDeepPoints) : KappaLatticeIdentity₂ :=
  kappaLatticeIdentity_of_epsilon (kappaFundamentalLemma_of_jacquetRallis_classFunctions jr nrm uniformiserDecomposition_holds ug cls etaClassFunction_holds etaFstClassFunction_holds orbitalIsClassFunction_holds gg3) e1 e2
theorem of_sub3 (jr : JacquetRallisIdentity) (cw : GeneralLinearCountEqSigned) (ws : SignedCountScaling) (etaUniformiserProduct_holds₂ : EtaUniformiserProduct) (fs0 : StableLatticeFiniteness) (prj : ProjectionStableLattices) (fib : GraphLatticeFibreCount) (latticeSignProduct_holds₂ : LatticeSignProduct) (pw : AlternatingSumProductIdentity)
    (pw1 : AlternatingDualSumSupport) (pw2 : AlternatingSumSupport) : KappaLatticeIdentity₂ :=
  of_sub2 jr epsilonEqOne_holds epsilonTwist_holds nrm uniformiserDecomposition_holds ug cls etaClassFunction_holds etaFstClassFunction_holds orbitalIsClassFunction_holds (gg3 cw ws etaUniformiserProduct_holds₂ (prd fs0 prj fib latticeSignProduct_holds₂ pw pw1 pw2))
end UnitaryTraceFormula.Fl
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon NormFormValuation

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F}
variable (hl : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r)
include hl hq hn

theorem TT_le_T0 : TT a b A ≤ T0 a b A := by
  intro t ht
  apply Subgroup.subset_closure
  refine ⟨mem_TT.1 ht, ?_⟩
  rw [isIntegral_iff_quadraticMaxNorm hl hq]
  have e := nu_norm_eq_nB_sq hl hq hn (t : QuadraticBaseChange₂ a b A)
  rw [norm_TT ht, show nu F (1 : A) = 1 from spectralNorm_one] at e
  nlinarith [zero_le_nB (F := F) (t : QuadraticBaseChange₂ a b A)]

theorem unitaryOrbitalIntegral_field {φ : QuadraticBaseChange₂ a b A → ℂ} (hI : IsCompactTorusInvariant (F := F) φ) (w : QuadraticBaseChange₂ a b A) : UnitaryTorusOrbitalIntegral φ w = φ w := by
  unfold UnitaryTorusOrbitalIntegral
  haveI : Subsingleton (TT a b A ⧸ (T0 a b A).subgroupOf (TT a b A)) := by
    constructor; intro x y
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective y
    apply QuotientGroup.eq.2
    rw [Subgroup.mem_subgroupOf]
    exact TT_le_T0 hl hq hn ((s⁻¹ * t).2)
  rw [finsum_eq_single _ (1 : TT a b A ⧸ (T0 a b A).subgroupOf (TT a b A))
    (fun x hx => (hx (Subsingleton.elim _ _)).elim)]
  exact hI _ (TT_le_T0 hl hq hn (Subtype.property _)) w

omit hq hn in
theorem int_unit (x : Aˣ) : IsIntegral (oF F) (x : A) ↔ 0 ≤ algebraNormValuation ϖ x := by
  rw [nu_int]
  have := nu_le_nu_iff_normValuation_le hl x 1
  rw [Units.val_one, show nu F (1 : A) = 1 from spectralNorm_one, UnitaryTraceFormula.OrbitalIntegralFormula.vN_one_of_Ub (Ub_of_LF hl)] at this
  exact this

theorem isIntegral_inv_mul_iff_normValuation_le (u : Aˣ) (w : (QuadraticBaseChange₂ a b A)ˣ) :
    IsIntegral (oF F) (algebraMap A (QuadraticBaseChange₂ a b A) ((u⁻¹ : Aˣ) : A) * (w : QuadraticBaseChange₂ a b A)) ↔
      2 * algebraNormValuation ϖ u ≤ algebraNormValuation ϖ (UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w) := by
  rw [← mem_Ob', mem_scaledIntegerLattice hl hq hn, ← pow_le_pow_iff_left₀ (zero_le_nB _) (nu_nonneg _) two_ne_zero, ← nu_norm_eq_nB_sq hl hq hn]
  have := nu_le_nu_iff_normValuation_le hl (UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w) (u * u)
  rw [Units.val_mul, nu_mul, ← sq] at this
  rw [show QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) = ((UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w : Aˣ) : A) from rfl, this,
    UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ (Ub_of_LF hl)]
  constructor <;> intro h <;> linarith

theorem norm_even {p : Aˣ} (hp : ∀ t : Aˣ, ∃ j : ℤ, algebraNormValuation ϖ t = j * algebraNormValuation ϖ p) (w : (QuadraticBaseChange₂ a b A)ˣ) :
    ∃ k : ℤ, algebraNormValuation ϖ (UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w) = 2 * k * algebraNormValuation ϖ p := by
  have hu := Ub_of_LF hl
  have hN := nu_norm_eq_nB_sq hl hq hn (w : QuadraticBaseChange₂ a b A)
  have hNpos : 0 < nu F (QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) :=
    nu_pos (UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w)
  obtain ⟨x0, hx0⟩ : ∃ x0 : Aˣ, nB (F := F) (w : QuadraticBaseChange₂ a b A) = nu F (x0 : A) := by
    rcases le_total (nu F (w : QuadraticBaseChange₂ a b A).im) (nu F (w : QuadraticBaseChange₂ a b A).re) with h1 | h1
    · have hre : (w : QuadraticBaseChange₂ a b A).re ≠ 0 := by
        intro e
        rw [nB_eq_def, e, show nu F (0 : A) = 0 from spectralNorm_zero] at hN
        have : nu F (w : QuadraticBaseChange₂ a b A).im = 0 := le_antisymm (by rw [e, show nu F (0 : A) = 0 from spectralNorm_zero] at h1; exact h1) (nu_nonneg _)
        rw [this, max_self] at hN; rw [hN] at hNpos; norm_num at hNpos
      exact ⟨Units.mk0 _ hre, by rw [nB_eq_def, max_eq_left h1]; rfl⟩
    · have him : (w : QuadraticBaseChange₂ a b A).im ≠ 0 := by
        intro e
        rw [nB_eq_def, e, show nu F (0 : A) = 0 from spectralNorm_zero] at hN
        have : nu F (w : QuadraticBaseChange₂ a b A).re = 0 := le_antisymm (by rw [e, show nu F (0 : A) = 0 from spectralNorm_zero] at h1; exact h1) (nu_nonneg _)
        rw [this, max_self] at hN; rw [hN] at hNpos; norm_num at hNpos
      exact ⟨Units.mk0 _ him, by rw [nB_eq_def, max_eq_right h1]; rfl⟩
  have e2 : nu F ((UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w : Aˣ) : A) = nu F ((x0 * x0 : Aˣ) : A) := by
    rw [Units.val_mul, nu_mul, ← sq, ← hx0]; exact hN
  have e3 : algebraNormValuation ϖ (UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w) = algebraNormValuation ϖ (x0 * x0) :=
    le_antisymm ((nu_le_nu_iff_normValuation_le hl _ _).1 e2.ge) ((nu_le_nu_iff_normValuation_le hl _ _).1 e2.le)
  obtain ⟨j, hj⟩ := hp x0
  exact ⟨j, by rw [e3, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, hj]; ring⟩

omit hn in
theorem class_of (harf3 : ∀ u : Aˣ, u ∈ OAu (F := F) A → ∃ w : QuadraticBaseChange₂ a b A, QuadraticAlgebra.norm w = (u : A))
    {p : Aˣ} (c hh : Aˣ) (k : ℤ) (hk : algebraNormValuation ϖ c = algebraNormValuation ϖ hh + 2 * k * algebraNormValuation ϖ p) :
    ∃ w : (QuadraticBaseChange₂ a b A)ˣ, (c : A) = hh * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) := by
  have hu := Ub_of_LF hl
  let u0 : Aˣ := c * hh⁻¹ * (p ^ k)⁻¹ * (p ^ k)⁻¹
  have hu0 : u0 ∈ OAu (F := F) A := by
    rw [UnitaryTraceFormula.OrbitalIntegralFormula.mem_integralUnits_iff hu]
    simp only [u0, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub hu, hk]; ring
  obtain ⟨w0, hw0⟩ := harf3 u0 hu0
  have hw0u : IsUnit w0 := by rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, hw0]; exact u0.isUnit
  refine ⟨hw0u.unit * UnitaryTraceFormula.LatticeSignEpsilon.uB (p ^ k), ?_⟩
  rw [Units.val_mul, IsUnit.unit_spec, map_mul, hw0]
  have e : QuadraticAlgebra.norm (((UnitaryTraceFormula.LatticeSignEpsilon.uB (a := a) (b := b) (p ^ k)) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) =
      ((p ^ k : Aˣ) : A) ^ 2 := by
    show QuadraticAlgebra.norm (⟨((p ^ k : Aˣ) : A), 0⟩ : QuadraticBaseChange₂ a b A) = _
    rw [QuadraticAlgebra.norm_def]; simp; ring
  rw [e]
  simp only [u0, Units.val_mul, Units.val_inv_eq_inv_val]
  have h1 : ((p ^ k : Aˣ) : A) ≠ 0 := (p ^ k).ne_zero
  have h2 : (hh : A) ≠ 0 := hh.ne_zero
  field_simp

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon NormFormValuation FourierIndexRatio

lemma finsum_neg_one_pow_add_nat (a : ℤ) (n : ℕ) : ∑ᶠ j : ℤ, (if a ≤ j ∧ j ≤ a + n then (-1 : ℂ) ^ j else 0) =
    if Even n then (-1 : ℂ) ^ a else 0 := by
  induction n with
  | zero =>
    have e : (fun j : ℤ => if a ≤ j ∧ j ≤ a + ((0 : ℕ) : ℤ) then (-1 : ℂ) ^ j else 0) =
        fun j => if j = a then (-1 : ℂ) ^ a else 0 := by
      funext j
      by_cases h : j = a
      · subst h; simp
      · rw [if_neg h, if_neg]; omega
    rw [e, finsum_eq_single _ a (fun j hj => if_neg hj)]
    simp
  | succ n ih =>
    have e : (fun j : ℤ => if a ≤ j ∧ j ≤ a + ((n + 1 : ℕ) : ℤ) then (-1 : ℂ) ^ j else 0) =
        fun j => (if a ≤ j ∧ j ≤ a + n then (-1 : ℂ) ^ j else 0) + (if j = a + n + 1 then (-1 : ℂ) ^ (a + n + 1) else 0) := by
      funext j
      by_cases h1 : a ≤ j ∧ j ≤ a + n
      · rw [if_pos (by push_cast; omega), if_pos h1, if_neg (by omega), add_zero]
      · by_cases h2 : j = a + n + 1
        · subst h2; rw [if_pos (by push_cast; omega), if_neg h1, if_pos rfl, zero_add]
        · rw [if_neg (by push_cast; omega), if_neg h1, if_neg h2, add_zero]
    have hf : (Function.support fun j : ℤ => if a ≤ j ∧ j ≤ a + n then (-1 : ℂ) ^ j else 0).Finite := by
      refine (Set.finite_Icc a (a + n)).subset fun j hj => ?_
      by_contra hc
      apply hj
      beta_reduce
      rw [if_neg]
      intro h; exact hc ⟨h.1, h.2⟩
    have hg : (Function.support fun j : ℤ => if j = a + n + 1 then (-1 : ℂ) ^ (a + n + 1) else 0).Finite :=
      (Set.finite_singleton (a + n + 1)).subset fun j hj => by
        by_contra hc; apply hj; beta_reduce; rw [if_neg (fun e => hc (Set.mem_singleton_iff.2 e))]
    rw [e, finsum_add_distrib hf hg, ih, finsum_eq_single _ (a + n + 1) (fun j hj => if_neg hj), if_pos rfl]
    have hm : ((-1 : ℂ)) ≠ 0 := by norm_num
    rw [zpow_add₀ hm, zpow_add₀ hm, zpow_one]
    rcases Nat.even_or_odd n with hn | hn
    · have h1 : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 (Even.add_one hn)
      have hz : Even (n : ℤ) := by exact_mod_cast hn
      rw [if_pos hn, if_neg h1, hz.neg_one_zpow]; ring
    · have h1 : Even (n + 1) := Odd.add_one hn
      rw [if_neg (Nat.not_even_iff_odd.2 hn), if_pos h1]
      have : Odd (n : ℤ) := by exact_mod_cast hn
      rw [this.neg_one_zpow]; ring

lemma finsum_neg_one_pow_Icc (a b : ℤ) : ∑ᶠ j : ℤ, (if a ≤ j ∧ j ≤ b then (-1 : ℂ) ^ j else 0) =
    if a ≤ b ∧ Even (b - a) then (-1 : ℂ) ^ a else 0 := by
  rcases lt_or_ge b a with h | h
  · rw [if_neg (by omega)]
    apply finsum_eq_zero_of_forall_eq_zero
    intro j; rw [if_neg (by omega)]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    subst hn
    rw [finsum_neg_one_pow_add_nat]
    by_cases he : Even n
    · rw [if_pos he, if_pos ⟨h, by simp only [add_sub_cancel_left]; exact_mod_cast he⟩]
    · rw [if_neg he, if_neg]
      rintro ⟨-, h2⟩
      apply he
      simp only [add_sub_cancel_left] at h2
      exact_mod_cast h2

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F}
  {ψ : AddChar F ℂ}

theorem isIntegralUnitInvariant_aux (u v τ : Aˣ) : IsIntegralUnitInvariant (F := F) (gb lam ψ u v τ) := by
  intro t ht x y
  have hi := (UnitaryTraceFormula.IntegralClosureIndex.mem_integralUnits (F := F) (E := A)).1 ht
  unfold gb
  simp only
  have e1 : IsIntegral (oF F) (((u⁻¹ : Aˣ) : A) * ((t : A) * x)) ↔ IsIntegral (oF F) (((u⁻¹ : Aˣ) : A) * x) := by
    constructor
    · intro h
      have := hi.2.mul h
      rwa [show ((t⁻¹ : Aˣ) : A) * (((u⁻¹ : Aˣ) : A) * ((t : A) * x)) = ((u⁻¹ : Aˣ) : A) * x by
        rw [show ((t⁻¹ : Aˣ) : A) * (((u⁻¹ : Aˣ) : A) * ((t : A) * x)) = ((u⁻¹ : Aˣ) : A) * x * (((t⁻¹ : Aˣ) : A) * t) by ring,
          Units.inv_mul, mul_one]] at this
    · intro h
      have := hi.1.mul h
      rwa [show (t : A) * (((u⁻¹ : Aˣ) : A) * x) = ((u⁻¹ : Aˣ) : A) * ((t : A) * x) by ring] at this
  have e2 : IsIntegral (oF F) (((v⁻¹ : Aˣ) : A) * (((t⁻¹ : Aˣ) : A) * y)) ↔ IsIntegral (oF F) (((v⁻¹ : Aˣ) : A) * y) := by
    constructor
    · intro h
      have := hi.1.mul h
      rwa [show (t : A) * (((v⁻¹ : Aˣ) : A) * (((t⁻¹ : Aˣ) : A) * y)) = ((v⁻¹ : Aˣ) : A) * y by
        rw [show (t : A) * (((v⁻¹ : Aˣ) : A) * (((t⁻¹ : Aˣ) : A) * y)) = ((v⁻¹ : Aˣ) : A) * y * ((t : A) * ((t⁻¹ : Aˣ) : A)) by ring,
          Units.mul_inv, mul_one]] at this
    · intro h
      have := hi.2.mul h
      rwa [show ((t⁻¹ : Aˣ) : A) * (((v⁻¹ : Aˣ) : A) * y) = ((v⁻¹ : Aˣ) : A) * (((t⁻¹ : Aˣ) : A) * y) by ring] at this
  have e3 : (τ : A) * ((t : A) * x) * (((t⁻¹ : Aˣ) : A) * y) = (τ : A) * x * y := by
    rw [show (τ : A) * ((t : A) * x) * (((t⁻¹ : Aˣ) : A) * y) = (τ : A) * x * y * ((t : A) * ((t⁻¹ : Aˣ) : A)) by ring,
      Units.mul_inv, mul_one]
  rw [e3]
  by_cases h : IsIntegral (oF F) (((u⁻¹ : Aˣ) : A) * x) ∧ IsIntegral (oF F) (((v⁻¹ : Aˣ) : A) * y)
  · rw [if_pos h, if_pos ⟨e1.2 h.1, e2.2 h.2⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨e1.1 h'.1, e2.1 h'.2⟩)]

theorem reg_gl {δ : Aˣ} (hδ : Dlt lam δ) (u v τ w : Aˣ) (hw : τ * u * v = w)
    (hi : IsIntegral (oF F) (((w⁻¹ : Aˣ) : A) * δ)) :
    ∀ y : A, (∀ x : A, IsIntegral (oF F) x → ‖lam ((v : A) * x * y)‖ ≤ 1) →
      IsIntegral (oF F) ((((τ * u)⁻¹ : Aˣ) : A) * y) := by
  intro y H
  have h1 : IsIntegral (oF F) (((δ⁻¹ : Aˣ) : A) * ((v : A) * y)) := (hδ _).1 fun x hx => by
    rw [show x * ((v : A) * y) = (v : A) * x * y by ring]; exact H x hx
  have e : (((τ * u)⁻¹ : Aˣ) : A) * y = (((w⁻¹ : Aˣ) : A) * δ) * (((δ⁻¹ : Aˣ) : A) * ((v : A) * y)) := by
    rw [← hw]
    simp only [mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
    have : (δ : A) ≠ 0 := δ.ne_zero
    have : (v : A) ≠ 0 := v.ne_zero
    field_simp
  rw [e]; exact hi.mul h1

theorem schwartz_gb (hl : LF F q ϖ) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (hψ : HasUnitConductor₂ ϖ ψ) (u v τ : Aˣ)
    (hreg : ∀ y : A, (∀ x : A, IsIntegral (oF F) x → ‖lam ((v : A) * x * y)‖ ≤ 1) →
      IsIntegral (oF F) ((((τ * u)⁻¹ : Aˣ) : A) * y)) : IsSchwartzBruhat₄ (F := F) (gb lam ψ u v τ) := by
  haveI := hl.ultra
  have hO := isLattice_integralClosureLattice (E := A) hl
  have hU := lat_sc hl u hO
  have hV := lat_sc hl v hO
  have g0 := good_b0 hnd
  have g1 := LatticeVolumeRatio.good_splitPairing hnd
  have e1 : gb lam ψ u v τ = gf lam ψ (sc u (IntegralClosureLattice F A)) (sc v (IntegralClosureLattice F A)) (τ : A) := by funext z; rfl
  have hr : sc τ⁻¹ (perp (b0 lam) (sc v (IntegralClosureLattice F A))) ≤ sc u (IntegralClosureLattice F A) := by
    intro y hy
    have hy' := (LatticeVolumeRatio.mem_perp g0).1 (mem_E.1 hy)
    have := hreg ((τ : A) * y) fun x hx => by
      have := hy' ((v : A) * x) (by rw [mem_sc, Units.inv_mul_cancel_left]; exact hx)
      simpa [b0] using this
    have e : (((τ * u)⁻¹ : Aˣ) : A) * ((τ : A) * y) = ((u⁻¹ : Aˣ) : A) * y := by
      rw [mul_inv_rev, Units.val_mul, mul_assoc, ← mul_assoc _ (τ : A) y]
      simp
    rw [e] at this
    exact this
  have hD : Lat (F := F) (perp (b0 lam) (sc v (IntegralClosureLattice F A))) := LatticeVolumeRatio.lat_perp hl g0 hV
  have hE := lat_sc hl τ⁻¹ hD
  obtain ⟨T, hT⟩ := rep_ex hl hU hE
  rw [e1, gf_eq_sum_bas hl hnd hψ τ hr hT]
  exact (FourierIndexRatio.four_sum hl g1 hψ T _ fun i _ => LatticeVolumeRatio.schwartz_bas hl g1 hψ (lat_prod hl hE hV) _ _).1

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon NormFormValuation FourierIndexRatio

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F}
  {ψ : AddChar F ℂ}

lemma neg_one_odd (a f : ℤ) (hf : Odd f) : (-1 : ℂ) ^ (a * f) = (-1 : ℂ) ^ a := by
  rcases Int.even_or_odd a with ha | ha
  · rw [(ha.mul_right f).neg_one_zpow, ha.neg_one_zpow]
  · rw [(ha.mul hf).neg_one_zpow, ha.neg_one_zpow]

theorem linearOrbitalIntegral_eq_addChar_mul_ite (hl : LF F q ϖ) {p : Aˣ} (hp0 : 0 < algebraNormValuation ϖ p) (hp : ∀ t : Aˣ, ∃ j : ℤ, algebraNormValuation ϖ t = j * algebraNormValuation ϖ p)
    (hodd : Odd (algebraNormValuation ϖ p)) (u1 v1 σ c : Aˣ) (a1 b1 c1 : ℤ) (ha : algebraNormValuation ϖ u1 = a1 * algebraNormValuation ϖ p)
    (hb : algebraNormValuation ϖ v1 = b1 * algebraNormValuation ϖ p) (hc : algebraNormValuation ϖ c = c1 * algebraNormValuation ϖ p) :
    GeneralLinearOrbitalIntegral ϖ (gb lam ψ u1 v1 σ) (c : A) =
      ψ (lam ((σ : A) * c)) * (if a1 ≤ c1 - b1 ∧ Even (c1 - b1 - a1) then (-1 : ℂ) ^ a1 else 0) := by
  have ub := Ub_of_LF hl
  rw [UnitaryTraceFormula.OrbitalIntegralFormula.orb_formula ub hp0 hp (isIntegralUnitInvariant_aux u1 v1 σ), hodd.neg_one_zpow]
  have hP : (p : A) ≠ 0 := p.ne_zero
  have key : ∀ j : ℤ, (-1 : ℂ) ^ j * gb lam ψ u1 v1 σ ((p : A) ^ j, (c : A) * (p : A) ^ (-j)) =
      ψ (lam ((σ : A) * c)) * (if a1 ≤ j ∧ j ≤ c1 - b1 then (-1 : ℂ) ^ j else 0) := by
    intro j
    unfold gb
    simp only
    have i1 : IsIntegral (oF F) (((u1⁻¹ : Aˣ) : A) * (p : A) ^ j) ↔ a1 ≤ j := by
      rw [show ((u1⁻¹ : Aˣ) : A) * (p : A) ^ j = ((u1⁻¹ * p ^ j : Aˣ) : A) by
        rw [Units.val_mul, Units.val_zpow_eq_zpow_val], int_unit hl, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub ub,
        UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub ub, ha, show -(a1 * algebraNormValuation ϖ p) + j * algebraNormValuation ϖ p = (j - a1) * algebraNormValuation ϖ p by ring,
        mul_nonneg_iff_of_pos_right hp0]
      omega
    have i2 : IsIntegral (oF F) (((v1⁻¹ : Aˣ) : A) * ((c : A) * (p : A) ^ (-j))) ↔ j ≤ c1 - b1 := by
      rw [show ((v1⁻¹ : Aˣ) : A) * ((c : A) * (p : A) ^ (-j)) = ((v1⁻¹ * (c * p ^ (-j)) : Aˣ) : A) by
        rw [Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val], int_unit hl, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub,
        UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub ub, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub, UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub ub, hb, hc,
        show -(b1 * algebraNormValuation ϖ p) + (c1 * algebraNormValuation ϖ p + -j * algebraNormValuation ϖ p) = (c1 - b1 - j) * algebraNormValuation ϖ p by ring,
        mul_nonneg_iff_of_pos_right hp0]
      omega
    have e : (σ : A) * (p : A) ^ j * ((c : A) * (p : A) ^ (-j)) = (σ : A) * c := by
      rw [zpow_neg]; field_simp
    rw [e]
    by_cases h : a1 ≤ j ∧ j ≤ c1 - b1
    · rw [if_pos ⟨i1.2 h.1, i2.2 h.2⟩, if_pos h]; ring
    · rw [if_neg (fun h' => h ⟨i1.1 h'.1, i2.1 h'.2⟩), if_neg h]; ring
  have hfin : (Function.support fun j : ℤ => if a1 ≤ j ∧ j ≤ c1 - b1 then (-1 : ℂ) ^ j else 0).Finite := by
    refine (Set.finite_Icc a1 (c1 - b1)).subset fun j hj => ?_
    by_contra hc'
    apply hj
    beta_reduce
    rw [if_neg]
    intro h; exact hc' ⟨h.1, h.2⟩
  rw [finsum_congr key, ← mul_finsum, finsum_neg_one_pow_Icc]

theorem match_t (hl : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r)
    (harf3 : ∀ u : Aˣ, u ∈ OAu (F := F) A → ∃ w : QuadraticBaseChange₂ a b A, QuadraticAlgebra.norm w = (u : A))
    {p : Aˣ} (hp0 : 0 < algebraNormValuation ϖ p) (hp : ∀ t : Aˣ, ∃ j : ℤ, algebraNormValuation ϖ t = j * algebraNormValuation ϖ p) (hodd : Odd (algebraNormValuation ϖ p))
    (hh u1 v1 σ u' : Aˣ) (t' : A) (hσ : (σ : A) * hh = t') (hv : algebraNormValuation ϖ v1 = algebraNormValuation ϖ hh + 2 * algebraNormValuation ϖ u' - algebraNormValuation ϖ u1) :
    (∀ w : (QuadraticBaseChange₂ a b A)ˣ, GeneralLinearOrbitalIntegral ϖ (gb lam ψ u1 v1 σ) ((hh : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) =
      (-1 : ℂ) ^ algebraNormValuation ϖ u1 * ub a b lam ψ u' t' (w : QuadraticBaseChange₂ a b A)) ∧
    ∀ c : Aˣ, (¬ ∃ w : (QuadraticBaseChange₂ a b A)ˣ, (c : A) = hh * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) →
      GeneralLinearOrbitalIntegral ϖ (gb lam ψ u1 v1 σ) (c : A) = 0 := by
  have ub' := Ub_of_LF hl
  obtain ⟨a1, ha⟩ := hp u1
  obtain ⟨e, he⟩ := hp hh
  obtain ⟨m, hm⟩ := hp u'
  have hb : algebraNormValuation ϖ v1 = (e + 2 * m - a1) * algebraNormValuation ϖ p := by rw [hv, ha, he, hm]; ring
  constructor
  · intro w
    obtain ⟨k, hk⟩ := norm_even hl hq hn hp w
    have hc : algebraNormValuation ϖ (hh * UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w) = (e + 2 * k) * algebraNormValuation ϖ p := by
      rw [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub', he, hk]; ring
    have e1 : (hh : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) = ((hh * UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w : Aˣ) : A) := rfl
    rw [e1, linearOrbitalIntegral_eq_addChar_mul_ite hl hp0 hp hodd u1 v1 σ _ a1 (e + 2 * m - a1) (e + 2 * k) ha hb hc, ha, neg_one_odd a1 _ hodd]
    unfold ub
    rw [isIntegral_inv_mul_iff_normValuation_le hl hq hn, hk, hm]
    have e2 : (σ : A) * ((hh * UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w : Aˣ) : A) = t' * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) := by
      rw [← hσ, Units.val_mul, mul_assoc]; rfl
    rw [e2]
    by_cases h : m ≤ k
    · rw [if_pos ⟨by omega, ⟨k - m, by omega⟩⟩, if_pos (by nlinarith)]; ring
    · rw [if_neg (fun h' => h (by omega)), if_neg (fun h' => h (by nlinarith))]; ring
  · intro c hnot
    obtain ⟨c1, hc⟩ := hp c
    rw [linearOrbitalIntegral_eq_addChar_mul_ite hl hp0 hp hodd u1 v1 σ c a1 (e + 2 * m - a1) c1 ha hb hc]
    by_cases h : a1 ≤ c1 - (e + 2 * m - a1) ∧ Even (c1 - (e + 2 * m - a1) - a1)
    · exfalso
      apply hnot
      obtain ⟨r, hr⟩ := h.2
      exact class_of (p := p) hl hq harf3 c hh (r + m) (by rw [hc, he]; linear_combination (algebraNormValuation ϖ p) * hr)
    · rw [if_neg h, mul_zero]

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon NormFormValuation FourierIndexRatio

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F}
  {ψ : AddChar F ℂ}

lemma orb_smul' (k : ℂ) (G : A × A → ℂ) (c : A) : GeneralLinearOrbitalIntegral ϖ (fun x => k * G x) c = k * GeneralLinearOrbitalIntegral ϖ G c := by
  unfold GeneralLinearOrbitalIntegral
  rw [mul_finsum]
  exact finsum_congr fun t => by ring

lemma orbitalIntegral_finset_sum (hl : LF F q ϖ) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (hψ : HasUnitConductor₂ ϖ ψ) {ι : Type}
    (S : Finset ι) (Q : ι → A × A → ℂ) (hQ : ∀ i ∈ S, IsSchwartzBruhat₄ (F := F) (Q i)) (c : Aˣ) :
    GeneralLinearOrbitalIntegral ϖ (fun x => ∑ i ∈ S, Q i x) (c : A) = ∑ i ∈ S, GeneralLinearOrbitalIntegral ϖ (Q i) c := by
  have g1 := LatticeVolumeRatio.good_splitPairing hnd
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := orb_smul' (ϖ := ϖ) 0 (fun _ : A × A => (0 : ℂ)) (c : A)
    simpa using this
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : IsSchwartzBruhat₄ (F := F) (fun x => ∑ j ∈ s, Q j x) :=
      (FourierIndexRatio.four_sum hl g1 hψ s Q fun j hj => hQ j (Finset.mem_insert_of_mem hj)).1
    rw [UnitaryTraceFormula.AdditiveCharacterInduction.orb_add hl (hQ i (Finset.mem_insert_self i s)) hs c, ih fun j hj => hQ j (Finset.mem_insert_of_mem hj)]

lemma neg_one_eq (m n : ℤ) (h : Even (m - n)) : (-1 : ℂ) ^ m = (-1 : ℂ) ^ n := by
  have e : m = n + (m - n) := by ring
  rw [e, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), h.neg_one_zpow, mul_one]

lemma intCast_eta_eq_neg_one_zpow (ϖ : F) (t : Aˣ) : ((unitNormParitySign ϖ t : ℤ) : ℂ) = (-1 : ℂ) ^ algebraNormValuation ϖ t := by
  unfold unitNormParitySign
  push_cast
  rcases Int.even_or_odd (algebraNormValuation ϖ t) with h | h
  · rw [h.neg_one_zpow, (Int.natAbs_even.2 h).neg_one_pow]
  · rw [h.neg_one_zpow, (Int.natAbs_odd.2 h).neg_one_pow]

theorem schwartz_ub {δ p : Aˣ} (C : Ctx q ϖ a b lam ψ δ p) (u t : Aˣ) : IsSchwartzBruhat₄ (F := F) (ub a b lam ψ u (t : A)) := by
  have hl := C.hl
  haveI := hl.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) (a := a) (b := b) hl C.h
  have ub' := Ub_of_LF hl
  rw [eq_ite_mem_scaledIntegerLattice]
  set K : ℕ := (algebraNormValuation ϖ δ - algebraNormValuation ϖ t - 2 * algebraNormValuation ϖ u).toNat with hK
  set r : Aˣ := u * p ^ K with hr
  have hp1 : 1 ≤ algebraNormValuation ϖ p := C.hp0
  have hvr : algebraNormValuation ϖ r = algebraNormValuation ϖ u + K * algebraNormValuation ϖ p := by
    rw [hr, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub', ← zpow_natCast, UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub ub']
  have hK0 : (0 : ℤ) ≤ K := Int.natCast_nonneg K
  have hK1 : algebraNormValuation ϖ δ - algebraNormValuation ϖ t - 2 * algebraNormValuation ϖ u ≤ K := by rw [hK]; exact Int.self_le_toNat _
  have hv : algebraNormValuation ϖ δ ≤ algebraNormValuation ϖ (t * r * r) := by
    rw [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub', UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub', hvr]
    nlinarith
  have hle : ScaledIntegerLattice (a := a) (b := b) (F := F) r ≤ ScaledIntegerLattice u := Ob_le_of_vN_le hl C.h C.hn (by rw [hvr]; nlinarith)
  have hO := isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hl
  have hMr : Lat (F := F) (ScaledIntegerLattice (a := a) (b := b) (F := F) r) := lat_sc hl _ hO
  have hMu : Lat (F := F) (ScaledIntegerLattice (a := a) (b := b) (F := F) u) := lat_sc hl _ hO
  refine schwartzBruhat_twist hl (LatticeVolumeRatio.good_unitaryPairing hl C.h C.hnd t) C.hψ hMr hMu (cocycle_Ee_of_vN_le C t r hv) ?_ (fun x hx => hx)
  intro x m hm
  constructor
  · intro h
    have := (ScaledIntegerLattice (a := a) (b := b) (F := F) u).sub_mem h (hle hm)
    simpa using this
  · intro h
    exact (ScaledIntegerLattice (a := a) (b := b) (F := F) u).add_mem h (hle hm)

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon NormFormValuation FourierIndexRatio

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F}
  {ψ : AddChar F ℂ}

theorem matching_fourier_field (hl : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (hψ : HasUnitConductor₂ ϖ ψ)
    (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r)
    (hodd0 : ∃ t : Aˣ, Odd (algebraNormValuation ϖ t))
    (harf3 : ∀ u : Aˣ, u ∈ OAu (F := F) A → ∃ w : QuadraticBaseChange₂ a b A, QuadraticAlgebra.norm w = (u : A))
    (P1 : ∀ u v τ : Aˣ, (∀ y : A, (∀ x : A, IsIntegral (oF F) x → ‖lam ((v : A) * x * y)‖ ≤ 1) →
      IsIntegral (oF F) ((((τ * u)⁻¹ : Aˣ) : A) * y)) →
      four (splitPairing lam) ψ (gb lam ψ u v τ) = fun z => ((q : ℂ) ^ algebraNormValuation ϖ τ) * gb lam ψ (τ * u) (τ * v) (-τ⁻¹) z)
    (P2 : ∀ hh u δ t : Aˣ, Dlt lam δ → IsIntegral (oF F) ((((t * u * u)⁻¹ : Aˣ) : A) * δ) →
      four (bU lam (hh : A)) ψ (ub a b lam ψ u t) = fun y =>
        ((-1 : ℂ) ^ algebraNormValuation ϖ (δ * t⁻¹) * (q : ℂ) ^ algebraNormValuation ϖ (t * hh⁻¹)) *
          ub a b lam ψ (t * u * hh⁻¹) (-((hh : A) ^ 2) * ((t⁻¹ : Aˣ) : A)) y)
    (P3 : ∀ δ : Aˣ, Dlt lam δ → ∀ φ : QuadraticBaseChange₂ a b A → ℂ, IsSchwartzBruhat₄ (F := F) φ → IsCompactTorusInvariant (F := F) φ →
      ∃ (u : Aˣ) (S : Finset Aˣ) (c : Aˣ → ℂ), (∀ t ∈ S, IsIntegral (oF F) ((((t * u * u)⁻¹ : Aˣ) : A) * δ)) ∧
        ∀ w, φ w = ∑ t ∈ S, c t * ub a b lam ψ u (t : A) w)
    (hh : Aˣ) {φ : QuadraticBaseChange₂ a b A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) φ) (hI : IsCompactTorusInvariant (F := F) φ) :
    ∃ Ψ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Ψ ∧ IsIntegralUnitInvariant (F := F) Ψ ∧ OrbitalIntegralsMatch₂ ϖ lam (hh : A) Ψ φ ∧
      OrbitalIntegralsMatch₂ ϖ lam (hh : A) (four (splitPairing lam) ψ Ψ) (fun x => (eps (a := a) (b := b) q lam (hh : A) : ℂ) * four (bU lam (hh : A)) ψ φ x) := by
  haveI := hl.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  have ub' := Ub_of_LF hl
  obtain ⟨p, hp0, hp⟩ := UnitaryTraceFormula.OrbitalIntegralFormula.unif (A := A) ub'
  have hodd : Odd (algebraNormValuation ϖ p) := by
    obtain ⟨t, ht⟩ := hodd0
    obtain ⟨j, hj⟩ := hp t
    rw [hj] at ht
    exact Int.Odd.of_mul_right ht
  obtain ⟨δ, hδ⟩ := exists_dual_generator hl hnd
  have C : Ctx q ϖ a b lam ψ δ p := ⟨hl, hq, hn, hnd, hψ, hδ, hp0, hp⟩
  obtain ⟨u, S, c, hreg, hφ⟩ := P3 δ hδ φ hS hI
  have g1 := LatticeVolumeRatio.good_splitPairing hnd
  have gU := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hl hq hnd hh
  set v : Aˣ := hh * u * u with hvdef
  have hw : ∀ t : Aˣ, t * hh⁻¹ * 1 * v = t * u * u := by
    intro t; ext
    simp only [hvdef, Units.val_mul, Units.val_one, Units.val_inv_eq_inv_val]
    have : (hh : A) ≠ 0 := hh.ne_zero
    field_simp
  have hR := fun t (ht : t ∈ S) => reg_gl hδ 1 v (t * hh⁻¹) (t * u * u) (hw t) (hreg t ht)
  set Q : Aˣ → A × A → ℂ := fun t z => c t * gb lam ψ 1 v (t * hh⁻¹) z with hQdef
  have hQ : ∀ t ∈ S, IsSchwartzBruhat₄ (F := F) (Q t) := fun t ht => LatticeVolumeRatio.isSchwartzBruhat_smul (c t) (schwartz_gb hl hnd hψ 1 v (t * hh⁻¹) (hR t ht))
  obtain ⟨hΨS, hΨ4⟩ := FourierIndexRatio.four_sum hl g1 hψ S Q hQ
  have hUS : ∀ t ∈ S, IsSchwartzBruhat₄ (F := F) (fun w => c t * ub a b lam ψ u (t : A) w) :=
    fun t _ => LatticeVolumeRatio.isSchwartzBruhat_smul _ (schwartz_ub C u t)
  obtain ⟨-, hφ4⟩ := FourierIndexRatio.four_sum hl gU hψ S (fun t w => c t * ub a b lam ψ u (t : A) w) hUS
  have hφe : φ = fun w => ∑ t ∈ S, c t * ub a b lam ψ u (t : A) w := funext hφ
  have hσ1 : ∀ t : Aˣ, (((t * hh⁻¹ : Aˣ)) : A) * hh = t := by
    intro t; rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  have hv1 : ∀ t : Aˣ, algebraNormValuation ϖ v = algebraNormValuation ϖ hh + 2 * algebraNormValuation ϖ u - algebraNormValuation ϖ (1 : Aˣ) := by
    intro t; rw [hvdef, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub', UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub', UnitaryTraceFormula.OrbitalIntegralFormula.vN_one_of_Ub ub']; ring
  have M1 := fun t => match_t (lam := lam) (ψ := ψ) hl hq hn harf3 hp0 hp hodd hh 1 v (t * hh⁻¹) u (t : A) (hσ1 t) (hv1 t)
  have hσ2 : ∀ t : Aˣ, (((-(t * hh⁻¹)⁻¹ : Aˣ)) : A) * hh = -((hh : A) ^ 2) * ((t⁻¹ : Aˣ) : A) := by
    intro t
    simp only [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val]
    have : (hh : A) ≠ 0 := hh.ne_zero
    have : (t : A) ≠ 0 := t.ne_zero
    field_simp
  have hv2 : ∀ t : Aˣ, algebraNormValuation ϖ (t * hh⁻¹ * v) = algebraNormValuation ϖ hh + 2 * algebraNormValuation ϖ (t * u * hh⁻¹) - algebraNormValuation ϖ (t * hh⁻¹ * 1) := by
    intro t
    simp only [hvdef, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub', UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub ub', UnitaryTraceFormula.OrbitalIntegralFormula.vN_one_of_Ub ub']; ring
  have M2 := fun t => match_t (lam := lam) (ψ := ψ) hl hq hn harf3 hp0 hp hodd hh (t * hh⁻¹ * 1) (t * hh⁻¹ * v)
    (-(t * hh⁻¹)⁻¹) (t * u * hh⁻¹) (-((hh : A) ^ 2) * ((t⁻¹ : Aˣ) : A)) (hσ2 t) (hv2 t)
  set Q' : Aˣ → A × A → ℂ := fun t z => c t * (((q : ℂ) ^ algebraNormValuation ϖ (t * hh⁻¹)) *
    gb lam ψ (t * hh⁻¹ * 1) (t * hh⁻¹ * v) (-(t * hh⁻¹)⁻¹) z) with hQ'def
  have hQ4 : ∀ t ∈ S, four (splitPairing lam) ψ (Q t) = Q' t := by
    intro t ht
    funext z
    rw [LatticeVolumeRatio.four_smul hl g1 hψ (c t) (schwartz_gb hl hnd hψ 1 v (t * hh⁻¹) (hR t ht)) z, P1 1 v (t * hh⁻¹) (hR t ht)]
  have hQ' : ∀ t ∈ S, IsSchwartzBruhat₄ (F := F) (Q' t) := fun t ht => hQ4 t ht ▸ LatticeVolumeRatio.schwartz_fourier hl g1 hψ (hQ t ht)
  have e4 : four (splitPairing lam) ψ (fun z => ∑ t ∈ S, Q t z) = fun z => ∑ t ∈ S, Q' t z := by
    funext z; rw [hΨ4 z]; exact Finset.sum_congr rfl fun t ht => by rw [hQ4 t ht]
  have hinv4 : IsCompactTorusInvariant (F := F) (fun x => (eps (a := a) (b := b) q lam (hh : A) : ℂ) * four (bU lam (hh : A)) ψ φ x) := by
    intro t' ht' w'
    simp only
    rw [invariant_fourier_unitary hl hq hnd hψ hh hS hI t' ht' w']
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  refine ⟨fun z => ∑ t ∈ S, Q t z, hΨS, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro t' ht' x y
    simp only [hQdef]
    exact Finset.sum_congr rfl fun t _ => by rw [isIntegralUnitInvariant_aux 1 v (t * hh⁻¹) t' ht' x y]
  · intro w
    rw [unitaryOrbitalIntegral_field hl hq hn hI, hφ w]
    have e1 : (hh : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) = ((hh * UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w : Aˣ) : A) := rfl
    rw [e1, orbitalIntegral_finset_sum hl hnd hψ S Q hQ]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [hQdef]
    rw [orb_smul', ← e1, (M1 t).1 w, UnitaryTraceFormula.OrbitalIntegralFormula.vN_one_of_Ub ub', zpow_zero, one_mul]
  · intro c0 hc0
    rw [orbitalIntegral_finset_sum hl hnd hψ S Q hQ]
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [hQdef]
    rw [orb_smul', (M1 t).2 c0 hc0, mul_zero]
  · intro w
    rw [unitaryOrbitalIntegral_field hl hq hn hinv4, e4]
    have e1 : (hh : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) = ((hh * UnitaryTraceFormula.IntegralClosureIndex.QuadraticUnitNorm a b A w : Aˣ) : A) := rfl
    rw [e1, orbitalIntegral_finset_sum hl hnd hψ S Q' hQ', hφe, hφ4 (w : QuadraticBaseChange₂ a b A), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [hQ'def]
    rw [orb_smul', orb_smul', ← e1, (M2 t).1 w,
      LatticeVolumeRatio.four_smul hl gU hψ (c t) (schwartz_ub C u t) (w : QuadraticBaseChange₂ a b A), P2 hh u δ t hδ (hreg t ht),
      eps_val hl hq hnd hδ hh]
    push_cast
    rw [intCast_eta_eq_neg_one_zpow, intCast_eta_eq_neg_one_zpow]
    have hs : (-1 : ℂ) ^ algebraNormValuation ϖ δ * (-1 : ℂ) ^ algebraNormValuation ϖ hh * (-1 : ℂ) ^ algebraNormValuation ϖ (δ * t⁻¹) = (-1 : ℂ) ^ algebraNormValuation ϖ (t * hh⁻¹ * 1) := by
      rw [← zpow_add₀ hm1, ← zpow_add₀ hm1]
      apply neg_one_eq
      simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ ub', UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub ub', UnitaryTraceFormula.OrbitalIntegralFormula.vN_one_of_Ub ub']
      exact ⟨algebraNormValuation ϖ δ + algebraNormValuation ϖ hh - algebraNormValuation ϖ t, by ring⟩
    rw [← hs]
    ring
  · intro c0 hc0
    rw [e4, orbitalIntegral_finset_sum hl hnd hψ S Q' hQ']
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [hQ'def]
    rw [orb_smul', orb_smul', (M2 t).2 c0 hc0, mul_zero, mul_zero]

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section

namespace UnitaryTraceFormula.Fl

theorem w2f : W2f := by
  intro F _ q ϖ a b A _ _ lam ψ hW hA hh φ hS hI
  have hS1 := FourierQuadraticAlgebra.arS F q ϖ a b A lam ψ hW hA
  have hF1 := FourierQuadraticAlgebra.existsNormOddValuation_holds F q ϖ a b A lam ψ hW hA
  have hF3 := FourierQuadraticAlgebra.unitIsNorm_holds F q ϖ a b A lam ψ hW hA
  have P1 := FourierQuadraticAlgebra.pg1 F q ϖ a b A lam ψ hW hA
  have P2 := FourierQuadraticAlgebra.pg2 F q ϖ a b A lam ψ hW hA
  have P3 := FourierQuadraticAlgebra.pg3 F q ϖ a b A lam ψ hW hA
  obtain ⟨hF, hq, hfd, hred, hnd, hψ⟩ := hW
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field A := hA.toField
  by_cases hrt : FourierQuadraticAlgebra.HasQuadraticRoot a b A
  · obtain ⟨r, hr⟩ := hrt
    exact FourierQuadraticAlgebra.matching_fourier_split hF hq hnd hψ hr (hS1 ⟨r, hr⟩) hh hS hI
  · have hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r := fun r hr => hrt ⟨r, hr⟩
    exact FourierQuadraticAlgebra.matching_fourier_field hF hq hnd hψ hn (hF1 hrt) (hF3 hrt) P1 (P2 hrt) (P3 hrt) hh hS hI

end UnitaryTraceFormula.Fl
end
end
