import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.StepwiseImageEnv
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.IntegralBasis

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open MumfordTateTateForms.LU (PadicSubfieldElementCondition)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open MvPowerSeries (coeff constantCoeff)
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)}
  {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r} {w : FixedPlaceWindow m o} {j n : ℕ} {e : Fin n → ℕ} {F G : PS n ℂ_[p]}
  {ι κ σ ν μ S R : Type} [Fintype ι] [Fintype κ] [Fintype σ] [Fintype ν] [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [CommRing S] [CommRing R]
theorem jetMatrix_apply₂ (F : PS n R) (y x : ExponentBox₅ e) : jm e F y x = if mon x ≤ mon y then coeff (mon y - mon x) F else 0 := by
  rw [jm, MvPowerSeries.coeff_mul_monomial, mul_one]
theorem mon_inj' {y x : ExponentBox₅ e} (h : mon x = mon y) : x = y := funext fun v => Fin.ext (DFunLike.congr_fun h v)
theorem coeff_tr (x : Fin n → R) (a : Fin n → ℕ) (β : Fin n →₀ ℕ) :
    coeff β (∏ i, (.C (x i) + .X i : PS n R) ^ a i) = ∏ i, ((a i).choose (β i) * x i ^ (a i - β i) : R) := by
  have h : ∀ i, (.C (x i) + .X i : PS n R) ^ a i = ∑ k ∈ Finset.range (a i + 1), .monomial (.single i k) ((a i).choose k * x i ^ (a i - k)) := fun i => by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPowerSeries.X_pow_eq, ← map_pow, ← map_natCast (MvPowerSeries.C (σ := Fin n) (R := R)), mul_assoc, ← map_mul, ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial, add_zero, one_mul, mul_comm]
  have s : ∀ k : Fin n → ℕ, β = ∑ i, Finsupp.single i (k i) ↔ k = β := fun k => ⟨fun h => funext fun i => by simp [h, Finsupp.finset_sum_apply, Finsupp.single_apply],
    fun h => by rw [h, Finsupp.univ_sum_single]⟩
  simp only [h, Finset.prod_univ_sum, MvPowerSeries.prod_monomial, map_sum, MvPowerSeries.coeff_monomial, s, Finset.sum_ite_eq']
  split_ifs with l
  · rfl
  · obtain ⟨i, l⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 l)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt (by simpa using l)]; simp)).symm
variable (w) in
theorem FixedPlaceWindow.rk_jet {Q Y : Type} [Fintype Q] [Fintype Y] [DecidableEq Y] (F : Matrix Q Y (PS n (o.O j))) (x : Fin n → o.O j) {I : Matrix Y Q (o.O j)} {k : ℕ}
    (h : I * F.map constantCoeff = (p : o.O j) ^ k • 1) (ε : σ ≃ (ι × Y) × ExponentBox₅ e) {t : Matrix ((ι × ExponentBox₅ e) × Q) σ (o.O j)} (d : ∀ y s, t y s =
      if y.1.1 = (ε s).1.1 then coeff (mon y.1.2) (F y.2 (ε s).1.2 * ∏ i, (.C (x i) + .X i) ^ ((ε s).2 i : ℕ)) else 0) : card σ * (1 - k / r j : ℝ) ≤ w.S.rk t := by
  let J : Matrix ((ι × ExponentBox₅ e) × Q) ((ι × Y) × ExponentBox₅ e) (o.O j) := fun y z => if y.1.1 = z.1.1 then jm e (F y.2 z.1.2) y.1.2 z.2 else 0
  let U : Matrix ((ι × Y) × ExponentBox₅ e) σ (o.O j) := fun z s => if z.1 = (ε s).1 then coeff (mon z.2) (∏ i, (.C (x i) + .X i : PS n _) ^ ((ε s).2 i : ℕ)) else 0
  have a : t = J * U := by
    ext y s; rw [d, cut_ser e]; by_cases h : y.1.1 = (ε s).1.1 <;> simp [J, U, Matrix.mul_apply, sum_prod_type (α₂ := ExponentBox₅ e), jm, h]
  have c : card ((ι × Y) × ExponentBox₅ e) * (1 - k / r j : ℝ) ≤ w.S.rk J := by
    refine (w.rk_left (t := fun (y : (ι × ExponentBox₅ e) × Q) (z : (ι × Y) × ExponentBox₅ e) => if y.1 = (z.1.1, z.2) then constantCoeff (F y.2 z.1.2) else 0) (s := fun z y => if y.1 = (z.1.1, z.2) then I z.1.2 y.2 else 0) ?_).trans
      (w.S.rk_tri (d' := fun y => lex y.1.2) (d := fun z => lex z.2) fun ⟨⟨i, y⟩, q⟩ z => ⟨fun l => by simp [J, jetMatrix_apply₂, mt lex_le l.not_ge], ?_⟩)
    · ext ⟨⟨i, y⟩, q⟩ ⟨⟨i', y'⟩, q'⟩
      have := congrFun₂ h y y'
      by_cases l : i = i' ∧ q = q'
      · simpa [Matrix.mul_apply, sum_prod_type (α₂ := Q), l, one_apply] using this
      · rw [Matrix.smul_apply, one_apply_ne fun e => l (by cases e; exact ⟨rfl, rfl⟩), _root_.smul_zero]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases v : z.1 = (i, q)
        · exact mul_eq_zero_of_right _ (if_neg fun e => l (Prod.mk.inj (v.symm.trans e)))
        · exact mul_eq_zero_of_left (if_neg v) _
    · by_cases l : y = z.2 <;> simp [J, jetMatrix_apply₂, lex_inj, l]
  have g : card σ * (1 - (0 : ℕ) / r j : ℝ) ≤ w.S.rk U := by
    have bd : ∀ z : ExponentBox₅ e, lex z ≤ Finset.univ.sup fun z : ExponentBox₅ e => lex z := fun z => Finset.le_sup (f := fun z : ExponentBox₅ e => lex z) (Finset.mem_univ z)
    refine (w.rk_left (t := mx _ ε) (s := mx _ ε.symm) (by rw [functionMatrix_mul₂]; ext; simp [mx, one_apply])).trans (w.S.rk_tri (d' := fun z => (Finset.univ.sup fun z : ExponentBox₅ e => lex z) - lex z.2)
      (d := fun s => (Finset.univ.sup fun z : ExponentBox₅ e => lex z) - lex (ε s).2) fun z s => ⟨fun l => ?_, ?_⟩)
    · obtain ⟨i, l⟩ := not_forall.1 (mt (lex_le (a := z.2) (c := (ε s).2)) (by beta_reduce at l; omega))
      simp only [U, coeff_tr]; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt (n := (ε s).2 i) (not_le.1 l)]; simp), ite_self]
    · have := bd z.2; have := bd (ε s).2
      by_cases l : z.2 = (ε s).2
      · simp [U, mx, Prod.ext_iff (x := z), l, coeff_tr, show ∀ (a : ExponentBox₅ e) i, mon a i = a i from fun _ _ => rfl]
      · rw [if_neg (fun q => l (lex_inj.1 (by beta_reduce at q; omega))), mx, if_neg fun q => l (congrArg Prod.snd q)]
  have := (w.S.rk_mul U J).2.2
  rw [← card_congr ε] at this c
  simp only [Nat.cast_zero, zero_div, sub_zero, mul_one] at g
  rw [a]; linarith
namespace Pw
variable (o j n) in
def IntegralSeries₄ : Subring (PS n ℂ_[p]) where
  carrier := {F | ∀ β, coeff β F ∈ PadicFieldIntegerSubring (o.k j)}
  mul_mem' h h' β := by rw [MvPowerSeries.coeff_mul]; exact sum_mem fun _ _ => mul_mem (h _) (h' _)
  one_mem' β := by rw [MvPowerSeries.coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
  add_mem' h h' β := add_mem (h β) (h' β)
  zero_mem' _ := zero_mem _
  neg_mem' h β := neg_mem (h β)
variable (o j) in
def rs (F : PS n ℂ_[p]) : PS n (o.O j) := fun β => o.rd j (coeff β F)
theorem coeff_residueSeries (β) : coeff β (o.rs j F) = o.rd j (coeff β F) := rfl
variable (o j n) in
def rsH : o.IntegralSeries₄ j n →+* PS n (o.O j) where
  toFun F := o.rs j F
  map_one' := by ext β; simp [coeff_residueSeries, MvPowerSeries.coeff_one, apply_ite (o.rd j)]
  map_zero' := by ext β; simp [coeff_residueSeries]
  map_add' F G := MvPowerSeries.ext fun β => placeReduction_add (F.2 β) (G.2 β)
  map_mul' F G := MvPowerSeries.ext fun β => by
    rw [coeff_residueSeries, Subring.coe_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, placeReduction_sum fun _ => mul_mem (F.2 _) (G.2 _)]
    exact Finset.sum_congr rfl fun _ _ => placeReduction_mul (F.2 _) (G.2 _)
theorem seriesReduction_mul (h : F ∈ o.IntegralSeries₄ j n) (h' : G ∈ o.IntegralSeries₄ j n) : o.rs j (F * G) = o.rs j F * o.rs j G := (o.rsH j n).map_mul ⟨_, h⟩ ⟨_, h'⟩
theorem seriesReduction_sum {I : Type} [Fintype I] {f : I → PS n ℂ_[p]} (h : ∀ i, f i ∈ o.IntegralSeries₄ j n) : o.rs j (∑ i, f i) = ∑ i, o.rs j (f i) :=
  MvPowerSeries.ext fun β => by simp only [coeff_residueSeries, map_sum, placeReduction_sum fun i => h i β]
theorem seriesReduction_prime_pow_mul (k : ℕ) (h : F ∈ o.IntegralSeries₄ j n) : o.rs j ((p : PS n ℂ_[p]) ^ k * F) = (p : o.O j) ^ k • o.rs j F := by
  have := map_natCast (o.rsH j n) (p ^ k)
  rw [seriesReduction_mul (pow_mem (natCast_mem _ p) k) h, ← Nat.cast_pow, show o.rs j ((p ^ k : ℕ) : PS n ℂ_[p]) = _ from this, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
theorem C_mem {x} (h : x ∈ PadicFieldIntegerSubring (o.k j)) : .C x ∈ o.IntegralSeries₄ j n := fun β => by rw [MvPowerSeries.coeff_C]; split_ifs; exacts [h, zero_mem _]
theorem seriesReduction_prod_translate {x : Fin n → ℂ_[p]} (h : ∀ i, x i ∈ PadicFieldIntegerSubring (o.k j)) (a : Fin n → ℕ) : ∏ i, (.C (x i) + .X i : PS n ℂ_[p]) ^ a i ∈ o.IntegralSeries₄ j n ∧
    o.rs j (∏ i, (.C (x i) + .X i) ^ a i) = ∏ i, (.C (o.rd j (x i)) + .X i) ^ a i := by
  have m := fun β : Fin n →₀ ℕ => (∏ i, ((a i).choose (β i) * ⟨_, h i⟩ ^ (a i - β i) : PadicFieldIntegerSubring (o.k j))).2
  simp only [SubmonoidClass.coe_finset_prod] at m
  refine ⟨fun β => coeff_tr x a β ▸ m β, MvPowerSeries.ext fun β => ?_⟩
  rw [coeff_residueSeries, coeff_tr, coeff_tr]
  refine (placeReduction_eq_projection (m β)).trans ?_
  rw [show (⟨_, m β⟩ : PadicFieldIntegerSubring (o.k j)) = ∏ i, ((a i).choose (β i) * ⟨_, h i⟩ ^ (a i - β i) : PadicFieldIntegerSubring (o.k j)) from Subtype.ext (by simp)]
  simp only [placeReduction_eq_projection (h _), map_prod, map_mul, map_pow, map_natCast]
theorem jetMatrix_integral (h : F ∈ o.IntegralSeries₄ j n) : o.PadicMatrixCondition j (jm e F) := fun _ _ => by rw [jetMatrix_apply₂]; split_ifs; exacts [h _, zero_mem _]
theorem residue_jetMatrix (y x) : o.rd j (jm e F y x) = jm e (o.rs j F) y x := by simp [jetMatrix_apply₂, apply_ite (o.rd j), coeff_residueSeries]
end Pw
theorem alg_of {oK : K →+* S} {χ : S →+* Matrix ν ν ℂ_[p]} (h : ∀ U : Set S, U.Finite → ∃ (L : IntermediateField ℚ ℂ_[p]) (χ' : S →+* Matrix ν ν ℂ_[p]), FiniteDimensional ℚ L ∧
    (∀ x ∈ L, x ∈ o.k j) ∧ (∀ x, io x ∈ L) ∧ (∀ f y x, χ' f y x ∈ L) ∧ (∀ x, χ' (oK x) = io x • 1) ∧ ∀ f ∈ U, ∀ y x, ‖χ' f y x - χ f y x‖ ≤ ((p : ℝ) ^ r j)⁻¹) :
    Alq o j oK χ := fun U fin i => by
  obtain ⟨L, χ', _, lk, li, le, ln, nr⟩ := h U fin
  letI : Algebra K L := (io.codRestrict L li).toAlgebra
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let ψ : S →+* Matrix ν ν L :=
    { toFun := fun f y x => ⟨_, le f y x⟩, map_one' := by ext; simp [one_apply, apply_ite Subtype.val], map_zero' := by ext; simp
      map_mul' := fun _ _ => by ext; simp [Matrix.mul_apply], map_add' := fun _ _ => by ext; simp }
  have N := fun f a y x => Pw.residue_eq_of_norm_sub_le (i f a y x) (lk _ (le f y x)) (nr f a y x)
  obtain ⟨ω, a, c⟩ := MumfordTateTateForms.LU.exists_basis_norm_le_one_repr (F := K) (algebraMap L ℂ_[p]) _ ((fin.prod (Set.finite_univ (α := ν × ν))).image fun z => ψ z.1 z.2.1 z.2.2)
    (by rintro _ ⟨z, a, rfl⟩; exact (mem_admissible_iff.1 (N _ a.1 _ _).1).2)
  exact ⟨{ L := L, B := _, ω := ω, s := algebraMap L ℂ_[p], s_eq := fun _ => rfl, mem := fun x => mem_admissible_iff.2 ⟨lk _ (ω x).2, a x⟩, χ := ψ
           lin := fun x => by ext y z; exact (congrFun₂ (ln x) y z).trans (by by_cases h : y = z <;> simp [one_apply, h]; rfl) },
    fun f d y x => ⟨fun q => mem_admissible_iff.2 ⟨(o.fin j).2.2 _, c _ ⟨(f, y, x), ⟨d, trivial⟩, rfl⟩ q⟩, (N f d y x).2⟩⟩
variable {ι κ : ExponentialSizeIndexSets b} {k : ℕ → ℕ}
theorem nearlyInvertible_of_rank_ge {t : Mat o.O κ ι} (s : ι.Sim κ) (l : Lil b (k ·) (r ·)) (h : ∀ᶠ j in (b.U : Filter ℕ), card (ι.ι j) * (1 - k j / r j : ℝ) ≤ w.S.rk (t j)) : w.S.AsymptoticMatrixCondition t := by
  have a : ι.Lil fun j => k j / r j * card (ι.ι j) := by
    unfold ExponentialSizeIndexSets.Lil
    simp only [mul_div_cancel_right₀ _ (ι.pos _).ne']; exact l
  refine UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨s, a.of_le (h.mono fun j h => ?_)⟩
  have := (w.S.rk_le (t j)).1
  constructor <;> linarith
theorem cl_pow (l : Lil b (k ·) (r ·)) {y y' : w.S.SubobjectSequence ι} (h : ∀ᶠ j in (b.U : Filter ℕ), (y j).map ((p : o.O j) ^ k j • (1 : Matrix (ι.ι j) (ι.ι j) _)) ≤ y' j) : cl ι y ≤ cl ι y' := by
  refine UltrafilterModuleSystem.cl_le_iff.2 ((UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.1 (nearlyInvertible_of_rank_ge (w := w) (t := fun j => (p : o.O j) ^ k j • 1) (.refl ι) l (.of_forall fun j => w.rk_pow (k j)))).2.of_le
    (h.mono fun j h => ⟨sub_nonneg.2 (sub_length_mono inf_le_left), ?_⟩))
  have := sub_length_mono (le_inf ((sub_map_smul_le _ _ _).trans_eq (Sub.map_one _)) h)
  rw [w.S.rk_eq]; linarith [length_le_length_map_add_colength (w.S.mass j) ((p : o.O j) ^ k j • (1 : Matrix (ι.ι j) (ι.ι j) _)) (y j)]

end TranscendenceDegreeOne.E
