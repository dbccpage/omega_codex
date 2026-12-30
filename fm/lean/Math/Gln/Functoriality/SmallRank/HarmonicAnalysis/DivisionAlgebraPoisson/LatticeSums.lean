import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MinimalVectorMajorants
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.ArchimedeanData
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
section
open scoped Topology ENNReal Classical
open MeasureTheory Filter Matrix
open RankinSelbergTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GodementJacquetIntegrability
def bk (τ r K : ℝ) (k : ℤ) : ℝ := if 0 ≤ k then Real.exp (-(K - r) * (k * τ)) else Real.exp (-r * (k * τ))
theorem zero_le_bk (τ r K k) : 0 ≤ bk τ r K k := by unfold bk; split_ifs <;> positivity
theorem rl {c δ r K : ℝ} (c0 : 0 < c) (δ0 : 0 < δ) (r0 : 0 ≤ r) (hK : r ≤ K) : ∃ κ > (0 : ℝ), ∀ s L : ℝ, δ ≤ L →
    (1 + c * Real.exp s * L) ^ (-K) ≤ κ * (1 + L) ^ (-r) *
      (if 0 ≤ s then Real.exp (-(K - r) * s) else Real.exp (-r * s)) := by
  set d := min c 1 with hd
  have d0 : 0 < d := lt_min c0 one_pos
  have dc : d ≤ c := min_le_left _ _
  have d1 : d ≤ 1 := min_le_right _ _
  have dd0 : 0 < d * δ := by positivity
  refine ⟨d ^ (-r) * (d * δ) ^ (-(K - r)) + d ^ (-r), by positivity, fun s L hL => ?_⟩
  have L0 : 0 < L := δ0.trans_le hL
  have et : 0 < Real.exp s := Real.exp_pos s
  have P : 0 < 1 + c * Real.exp s * L := by positivity
  have a0 : 0 ≤ d ^ (-r) * (d * δ) ^ (-(K - r)) := by positivity
  have a1 : 0 ≤ d ^ (-r) := by positivity
  have spl : (1 + c * Real.exp s * L) ^ (-K) =
      (1 + c * Real.exp s * L) ^ (-r) * (1 + c * Real.exp s * L) ^ (-(K - r)) := by
    rw [← Real.rpow_add P]; congr 1; ring
  split_ifs with hs
  · have t1 : 1 ≤ Real.exp s := Real.one_le_exp hs
    have h1 : d * (1 + L) ≤ 1 + c * Real.exp s * L := by
      have : d * L ≤ c * Real.exp s * L := by
        have : d * 1 ≤ c * Real.exp s := mul_le_mul dc t1 zero_le_one c0.le
        nlinarith
      nlinarith
    have h2 : d * δ * Real.exp s ≤ 1 + c * Real.exp s * L := by
      have : d * δ * Real.exp s ≤ c * Real.exp s * L := by
        have : d * δ ≤ c * L := mul_le_mul dc hL δ0.le c0.le
        nlinarith
      linarith
    have b1 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.2 r0)
    have b2 := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (neg_nonpos.2 (sub_nonneg.2 hK))
    rw [Real.mul_rpow d0.le (by positivity)] at b1
    rw [Real.mul_rpow dd0.le et.le, ← Real.exp_mul, mul_comm s] at b2
    rw [spl]
    calc _ ≤ (d ^ (-r) * (1 + L) ^ (-r)) * ((d * δ) ^ (-(K - r)) * Real.exp (-(K - r) * s)) :=
          mul_le_mul b1 b2 (by positivity) (by positivity)
      _ = (d ^ (-r) * (d * δ) ^ (-(K - r))) * (1 + L) ^ (-r) * Real.exp (-(K - r) * s) := by ring
      _ ≤ _ := by
        have : 0 ≤ (1 + L) ^ (-r) * Real.exp (-(K - r) * s) := by positivity
        nlinarith [mul_nonneg a1 this]
  · have t1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.2 (not_le.1 hs).le
    have h1 : d * Real.exp s * (1 + L) ≤ 1 + c * Real.exp s * L := by
      have : d * Real.exp s ≤ 1 := by nlinarith
      have : d * Real.exp s * L ≤ c * Real.exp s * L := by gcongr
      nlinarith
    have b1 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.2 r0)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow d0.le et.le, ← Real.exp_mul, mul_comm s] at b1
    have b3 : (1 + c * Real.exp s * L) ^ (-K) ≤ (1 + c * Real.exp s * L) ^ (-r) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [mul_pos (mul_pos c0 et) L0]) (by linarith)
    calc _ ≤ _ := b3
      _ ≤ _ := b1
      _ = d ^ (-r) * (1 + L) ^ (-r) * Real.exp (-r * s) := by ring
      _ ≤ _ := by
        have : 0 ≤ (1 + L) ^ (-r) * Real.exp (-r * s) := by positivity
        nlinarith [mul_nonneg a0 this]
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
def Tm (M : ℕ) (c τ K : ℝ) (ξ : ι → E) (k : ℤ) : ℝ :=
  if Lev M (rv ξ) then (1 + c * Real.exp (k * τ) * ‖inf (rv ξ)‖) ^ (-K) else 0
theorem zero_le_Tm (M c τ K) (hc : 0 < c) (ξ : ι → E) (k) : 0 ≤ Tm M c τ K ξ k := by
  unfold Tm; split_ifs <;> positivity
theorem lat_sum [Nonempty ι] {r : ℝ} (hr : nd E ι < r) {M : ℕ} (M0 : 0 < M) :
    Summable (fun ξ : {ξ : ι → E // ξ ≠ 0} => wt M r (rv ξ.1)) := by
  obtain ⟨c, -, h⟩ := th_bd (K := E) (ι := ι) hr
  have := (h M 1 (fun x => (wt M r x : ℂ)) 1 M0 (bd_wt M r)).1
  simpa [act_one, abs_of_nonneg (wt_nonneg _ _ _)] using this
theorem sum_k [Nonempty ι] {r K c τ : ℝ} (hr : nd E ι < r) (hK : r ≤ K) (c0 : 0 < c) (τ0 : 0 < τ) {M : ℕ}
    (M0 : 0 < M) : ∃ κ > (0 : ℝ), ∀ k : ℤ, ∑' ξ : {ξ : ι → E // ξ ≠ 0}, ENNReal.ofReal (Tm M c τ K ξ.1 k) ≤
      ENNReal.ofReal (κ * bk τ r K k) := by
  have r0 : 0 ≤ r := zero_le_nd.trans hr.le
  obtain ⟨δ, δ0, hδ⟩ := norm_inf_rationalVector_lower_bound (K := E) (ι := ι) M0
  obtain ⟨κ, κ0, h⟩ := rl c0 δ0 r0 hK
  have S := lat_sum (E := E) (ι := ι) hr M0
  set P := ∑' ξ : {ξ : ι → E // ξ ≠ 0}, wt M r (rv ξ.1) with hP
  have P0 : 0 ≤ P := tsum_nonneg fun _ => wt_nonneg _ _ _
  refine ⟨κ * (P + 1), by positivity, fun k => ?_⟩
  have hb := zero_le_bk τ r K k
  have e : ∀ ξ : {ξ : ι → E // ξ ≠ 0}, Tm M c τ K ξ.1 k ≤ κ * bk τ r K k * wt M r (rv ξ.1) := fun ξ => by
    unfold Tm wt; split_ifs with e
    · have := h (k * τ) _ (hδ ξ.1 ξ.2 e)
      refine this.trans_eq ?_
      unfold bk
      by_cases hk : 0 ≤ k
      · have : 0 ≤ (k : ℝ) * τ := mul_nonneg (by exact_mod_cast hk) τ0.le
        simp only [this, hk, if_true]; ring
      · have : ¬ 0 ≤ (k : ℝ) * τ := by
          have : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hk
          exact not_le.2 (mul_neg_of_neg_of_pos this τ0)
        simp only [this, hk, if_false]; ring
    · simp
  calc _ ≤ ∑' ξ : {ξ : ι → E // ξ ≠ 0}, ENNReal.ofReal (κ * bk τ r K k * wt M r (rv ξ.1)) :=
        ENNReal.tsum_le_tsum fun ξ => ENNReal.ofReal_le_ofReal (e ξ)
    _ = ENNReal.ofReal (∑' ξ : {ξ : ι → E // ξ ≠ 0}, κ * bk τ r K k * wt M r (rv ξ.1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (by positivity) (wt_nonneg _ _ _)) (S.mul_left _)).symm
    _ ≤ _ := by
        rw [tsum_mul_left, ← hP]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ κ * bk τ r K k := by positivity
        nlinarith
theorem sum_bd [Nonempty ι] {r K c τ : ℝ} (hr : nd E ι < r) (hK : r ≤ K) (c0 : 0 < c) (τ0 : 0 < τ) {M : ℕ}
    (M0 : 0 < M) : ∃ κ > (0 : ℝ), ∀ {X : Type} (l : X → ι → E), Function.Injective l → (∀ x, l x ≠ 0) →
      ∀ (F : X × ℤ → ℝ≥0∞) (w : ℤ → ℝ≥0∞), (∀ x k, F (x, k) ≤ w k * ENNReal.ofReal (Tm M c τ K (l x) k)) →
      ∑' p, F p ≤ ∑' k, w k * ENNReal.ofReal (κ * bk τ r K k) := by
  obtain ⟨κ, κ0, h⟩ := sum_k (E := E) (ι := ι) hr hK c0 τ0 M0
  refine ⟨κ, κ0, fun {X} l li ln F w hF => ?_⟩
  have e0 : ∑' p, F p = ∑' k, ∑' x, F (x, k) := by
    rw [← ENNReal.tsum_comm]; exact ENNReal.tsum_prod (f := fun a b => F (a, b))
  rw [e0]
  refine ENNReal.tsum_le_tsum fun k => ?_
  calc _ ≤ ∑' x, w k * ENNReal.ofReal (Tm M c τ K (l x) k) := ENNReal.tsum_le_tsum fun x => hF x k
    _ = w k * ∑' x, ENNReal.ofReal (Tm M c τ K (l x) k) := ENNReal.tsum_mul_left
    _ ≤ _ := by
      gcongr
      refine le_trans ?_ (h k)
      exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun x : X => (⟨l x, ln x⟩ : {ξ : ι → E // ξ ≠ 0}))
        (fun a b e => li (congrArg Subtype.val e)) (fun ξ => ENNReal.ofReal (Tm M c τ K ξ.1 k))
theorem fin_k (τ r K : ℝ) (κ : ℝ) (s : Finset ℤ) (C : ℝ≥0∞) (hC : C ≠ ⊤) (w : ℤ → ℝ≥0∞) (hw : ∀ k, k ∉ s → w k = 0)
    (hw' : ∀ k, w k ≤ C) : ∑' k, w k * ENNReal.ofReal (κ * bk τ r K k) ≠ ⊤ := by
  rw [tsum_eq_sum (s := s) fun k hk => by rw [hw k hk, zero_mul]]
  exact ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top ((hw' k).trans_lt hC.lt_top).ne ENNReal.ofReal_ne_top
theorem geo_k {τ r K ρ : ℝ} (τ0 : 0 < τ) (h1 : r * τ < ρ) (h2 : ρ < (K - r) * τ) (κ C : ℝ) (C0 : 0 ≤ C) (κ0 : 0 ≤ κ) :
    ∑' k : ℤ, ENNReal.ofReal (C * Real.exp (ρ * k)) * ENNReal.ofReal (κ * bk τ r K k) ≠ ⊤ := by
  have nn : ∀ k : ℤ, 0 ≤ C * Real.exp (ρ * k) * (κ * bk τ r K k) := fun k =>
    mul_nonneg (by positivity) (mul_nonneg κ0 (zero_le_bk _ _ _ _))
  have S : Summable fun k : ℤ => C * Real.exp (ρ * k) * (κ * bk τ r K k) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · have g : Summable fun m : ℕ => Real.exp (ρ - (K - r) * τ) ^ m :=
        summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.2 (by linarith))
      refine (g.mul_left (C * κ)).congr fun m => ?_
      have : (0 : ℤ) ≤ (m : ℤ) := by positivity
      simp only [bk, this, if_true, Int.cast_natCast, ← Real.exp_nat_mul]
      have : (m : ℝ) * (ρ - (K - r) * τ) = ρ * m + -(K - r) * (m * τ) := by ring
      rw [this, Real.exp_add]; ring
    · have g : Summable fun m : ℕ => Real.exp (r * τ - ρ) ^ m :=
        summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.2 (by linarith))
      have g' := (g.mul_left (C * κ * Real.exp (ρ * 0) * 1))
      refine (summable_nat_add_iff 1).1 ?_
      refine ((summable_nat_add_iff 1).2 (g.mul_left (C * κ))).congr fun m => ?_
      have : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by push_cast; omega
      simp only [bk, this, if_false, Int.cast_neg, Int.cast_natCast, ← Real.exp_nat_mul]
      push_cast
      have : ((m : ℝ) + 1) * (r * τ - ρ) = ρ * -(m + 1) + -r * (-(m + 1) * τ) := by ring
      rw [this, Real.exp_add]; ring
  have : ∀ k : ℤ, ENNReal.ofReal (C * Real.exp (ρ * k)) * ENNReal.ofReal (κ * bk τ r K k) =
      ENNReal.ofReal (C * Real.exp (ρ * k) * (κ * bk τ r K k)) := fun k =>
    (ENNReal.ofReal_mul (by positivity)).symm
  simp_rw [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg nn S]
  exact ENNReal.ofReal_ne_top
end SimpleTraceFormula.GodementJacquetIntegrability
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
theorem psi_smul (i : A.I) (a : E) (b : B) : A.ψ i (a • b) = A.φ i a • A.ψ i b := by
  rw [Algebra.smul_def, map_mul, A.scal, smul_eq_diagonal_mul]; rfl
theorem li [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (i : A.I) :
    LinearIndependent ℂ fun j => A.ψ i (e j) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg j0
  obtain ⟨a, c, h⟩ := DefiniteUnitaryGroup.az (E := E) (B := B) ((e.coord j0).smulRight (1 : B))
  have hz : ∀ P Q : Matrix (Fin n) (Fin n) ℂ, ∑ j, g j • (P * A.ψ i (e j) * Q) = 0 := fun P Q => by
    have : P * (∑ j, g j • A.ψ i (e j)) * Q = ∑ j, g j • (P * A.ψ i (e j) * Q) := by
      simp [Finset.mul_sum, Finset.sum_mul]
    rw [← this, hg]; simp
  have h1 : ∑ j, g j • A.ψ i ((e.coord j0).smulRight (1 : B) (e j)) = 0 := by
    simp only [h, map_sum, map_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => hz _ _
  simp only [LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self, psi_smul, map_one,
    Finsupp.single_apply] at h1
  rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj]) (by simp)] at h1
  simpa using h1
include e in
theorem card_eq [FiniteDimensional E B] (hd : Module.finrank E B = n ^ 2) :
    Fintype.card ι = Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) := by
  rw [Module.finrank_matrix, ← Module.finrank_eq_card_basis e, hd]; simp [sq]
include e in
theorem ne_ι [FiniteDimensional E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) : Nonempty ι :=
  Fintype.card_pos_iff.1 (by rw [card_eq e hd, Module.finrank_matrix]; simpa using Nat.mul_pos hn hn)
include e in
def bI [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) (i : A.I) :
    Module.Basis ι ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  have := ne_ι e hn hd
  basisOfLinearIndependentOfCardEqFinrank (li A e hn i) (card_eq e hd)
include e in
theorem bI_apply [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
    (i : A.I) (j : ι) : bI A e hn hd i j = A.ψ i (e j) := by
  simp [bI]
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP)
open AutomorphyLiftingStatement (Ad)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
variable (n E B) in
abbrev BA' : Type := Ad E ⊗[E] B
abbrev AdelicDivisionAlgebra : Type := (A.I → Matrix (Fin n) (Fin n) ℂ) × (Ad E ⊗[E] B)
def cw (i : A.I) : ℂ →+* ℂ := if A.φ i = AutomorphicRepresentationsGL.coE (DivisionAlgebraAdeles.wI A i) then RingHom.id ℂ else starRingEnd ℂ
theorem placeConj_involutive (i : A.I) (z : ℂ) : cw A i (cw A i z) = z := by
  unfold cw; split_ifs <;> simp
theorem cw_phi_eq_coE (i : A.I) (r : E) : cw A i (A.φ i r) = AutomorphicRepresentationsGL.coE (DivisionAlgebraAdeles.wI A i) r := by
  unfold cw; split_ifs with h
  · simp [h]
  · rcases InfinitePlace.embedding_mk_eq (A.φ i) with h' | h'
    · exact absurd h'.symm h
    · change _ = (InfinitePlace.mk (A.φ i)).embedding r
      rw [h']; rfl
theorem continuous_placeConj (i : A.I) : Continuous (cw A i) := by
  unfold cw; split_ifs
  · exact continuous_id
  · exact Complex.continuous_conj
instance empty_case : IsEmpty (RP E) := ⟨fun w => by
  have := IsTotallyComplex.isComplex w.1
  exact (InfinitePlace.not_isReal_iff_isComplex.2 this) w.2⟩
def sc : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E →+* AdelicDivisionAlgebra A :=
  (RingHom.pi fun i => (Matrix.scalar (Fin n)).comp ((cw A i).comp ((Pi.evalRingHom (fun _ : CP E => ℂ)
    (DivisionAlgebraAdeles.wI A i)).comp ((RingHom.snd _ _).comp (RingHom.fst _ _))))).prod
    ((algebraMap (Ad E) (Ad E ⊗[E] B)).comp (RingHom.snd _ _))
def rB : B →+* AdelicDivisionAlgebra A := (RingHom.pi fun i => A.ψ i).prod Algebra.TensorProduct.includeRight.toRingHom
variable [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
def cf : AdelicDivisionAlgebra A →+ (ι → LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) where
  toFun x j := (((fun _ => 0), fun w => cw A (A.ix w) ((bI A e hn hd (A.ix w)).repr (x.1 (A.ix w)) j)),
    (e.baseChange (Ad E)).repr x.2 j)
  map_zero' := by funext j; ext <;> simp
  map_add' x y := by funext j; ext <;> simp
theorem cf_sc_mul_eq_smul (a : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) (x : AdelicDivisionAlgebra A) : cf A e hn hd (sc A a * x) = a • cf A e hn hd x := by
  funext j
  refine Prod.ext (Prod.ext (funext fun w => isEmptyElim w) (funext fun w => ?_)) ?_
  · simp only [cf, sc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, Pi.mul_apply, RingHom.prod_apply,
      RingHom.pi_apply, RingHom.coe_comp, Function.comp_apply, Pi.evalRingHom_apply, RingHom.coe_fst,
      RingHom.coe_snd, DivisionAlgebraAdeles.placeOfIndex_index, Pi.smul_apply, smul_eq_mul, Prod.snd_mul]
    rw [scalar_apply, ← smul_eq_diagonal_mul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, placeConj_involutive]
  · simp only [cf, sc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_mul, RingHom.prod_apply,
      RingHom.coe_comp, Function.comp_apply, RingHom.coe_snd, Pi.smul_apply, smul_eq_mul]
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
theorem sc_comm (a : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) (x : AdelicDivisionAlgebra A) : sc A a * x = x * sc A a := by
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [sc, Prod.fst_mul, Pi.mul_apply, RingHom.prod_apply, RingHom.pi_apply, RingHom.coe_comp,
      Function.comp_apply]
    exact (scalar_commute _ (fun _ => Commute.all _ _) _).eq
  · simp only [Prod.snd_mul, sc, RingHom.prod_apply, RingHom.coe_comp, Function.comp_apply]
    exact Algebra.commutes (R := Ad E) _ _
theorem eq_sum_sc_cf_mul_rB (x : AdelicDivisionAlgebra A) : x = ∑ j, sc A (cf A e hn hd x j) * rB A (e j) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · rw [Prod.fst_sum, Finset.sum_apply]
    conv_lhs => rw [← (bI A e hn hd i).sum_repr (x.1 i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cf, sc, rB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, Pi.mul_apply, RingHom.prod_apply,
      RingHom.pi_apply, RingHom.coe_comp, Function.comp_apply, Pi.evalRingHom_apply, RingHom.coe_fst,
      RingHom.coe_snd, DivisionAlgebraAdeles.index_placeOfIndex, placeConj_involutive, bI_apply]
    rw [scalar_apply, ← smul_eq_diagonal_mul]
  · rw [Prod.snd_sum]
    conv_lhs => rw [← (e.baseChange (Ad E)).sum_repr x.2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cf, sc, rB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_mul, RingHom.prod_apply,
      RingHom.coe_comp, Function.comp_apply, RingHom.coe_snd, Module.Basis.baseChange_apply]
    rw [Algebra.smul_def]; rfl
theorem cf_rB_eq_rv_repr (b : B) : cf A e hn hd (rB A b) = RankinSelbergTheory.rv (e.repr b) := by
  funext j
  refine Prod.ext (Prod.ext (funext fun w => isEmptyElim w) (funext fun w => ?_)) ?_
  · have h1 : A.ψ (A.ix w) b = ∑ k, A.φ (A.ix w) (e.repr b k) • bI A e hn hd (A.ix w) k := by
      conv_lhs => rw [← e.sum_repr b]
      rw [map_sum]
      simp only [psi_smul, bI_apply]
    simp only [cf, rB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingHom.prod_apply, RingHom.pi_apply, h1,
      Module.Basis.repr_sum_self, cw_phi_eq_coE, DivisionAlgebraAdeles.placeOfIndex_index]
    rfl
  · simp only [cf, rB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingHom.prod_apply]
    change (e.baseChange (Ad E)).repr (1 ⊗ₜ b) j = _
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]; rfl
theorem adelicCoordinates_basis (j : ι) : cf A e hn hd (rB A (e j)) = Pi.single j 1 := by
  rw [cf_rB_eq_rv_repr, e.repr_self]
  funext k
  by_cases h : k = j
  · subst h; simp [RankinSelbergTheory.rv]
  · simp [RankinSelbergTheory.rv, h]
def adelicDivisionAlgebraCoordinates : RingCoordinates₂ (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) (AdelicDivisionAlgebra A) ι where
  sc := sc A
  c := cf A e hn hd
  β j := rB A (e j)
  comm := sc_comm A
  c_sc := cf_sc_mul_eq_smul A e hn hd
  dec := eq_sum_sc_cf_mul_rB A e hn hd
  c_β := adelicCoordinates_basis A e hn hd
theorem continuous_adelicCoordinates₂ : Continuous (cf A e hn hd) := by
  refine continuous_pi fun j => Continuous.prodMk (Continuous.prodMk continuous_const
    (continuous_pi fun w => (continuous_placeConj A _).comp ?_)) ((DivisionAlgebraAdeles.cont_repr e j).comp continuous_snd)
  exact (((bI A e hn hd (A.ix w)).coord j).continuous_of_finiteDimensional).comp
    ((continuous_apply _).comp continuous_fst)
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP)
open AutomorphyLiftingStatement (Ad)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
def u : DivisionAlgebraAdelicUnits A →* AdelicDivisionAlgebra A :=
  ((MonoidHom.pi fun i => (Units.coeHom _).comp (Pi.evalMonoidHom _ i)).comp (MonoidHom.fst _ _)).prod
    ((Units.coeHom _).comp (MonoidHom.snd _ _))
def LeftMulAdelicGL (x : DivisionAlgebraAdelicUnits A) : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) :=
  ⟨(adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A x), (adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A x⁻¹),
    by rw [← RingCoordinates₂.Lm_mul, ← map_mul, inv_mul_cancel, map_one, RingCoordinates₂.Lm_one],
    by rw [← RingCoordinates₂.Lm_mul, ← map_mul, mul_inv_cancel, map_one, RingCoordinates₂.Lm_one]⟩
def RightMulAdelicGL (x : DivisionAlgebraAdelicUnits A) : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) :=
  ⟨(adelicDivisionAlgebraCoordinates A e hn hd).RightMulCoordMatrix (u A x), (adelicDivisionAlgebraCoordinates A e hn hd).RightMulCoordMatrix (u A x⁻¹),
    by rw [← RingCoordinates₂.Rm_map_mul, ← map_mul, mul_inv_cancel, map_one, RingCoordinates₂.rightMulMatrix_one],
    by rw [← RingCoordinates₂.Rm_map_mul, ← map_mul, inv_mul_cancel, map_one, RingCoordinates₂.rightMulMatrix_one]⟩
theorem Lu_mul_rev (x y : DivisionAlgebraAdelicUnits A) : LeftMulAdelicGL A e hn hd (x * y) = LeftMulAdelicGL A e hn hd y * LeftMulAdelicGL A e hn hd x :=
  Units.ext (by simp [LeftMulAdelicGL, RingCoordinates₂.Lm_mul])
theorem Ru_map_mul (x y : DivisionAlgebraAdelicUnits A) : RightMulAdelicGL A e hn hd (x * y) = RightMulAdelicGL A e hn hd x * RightMulAdelicGL A e hn hd y :=
  Units.ext (by simp [RightMulAdelicGL, RingCoordinates₂.Rm_map_mul])
theorem toAdelicGL_mul (a b : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) : LocalHarmonicAnalysis.FlathNumberField.tG (a * b) = LocalHarmonicAnalysis.FlathNumberField.tG a * LocalHarmonicAnalysis.FlathNumberField.tG b := by
  rw [← LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self (LocalHarmonicAnalysis.FlathNumberField.tG a * LocalHarmonicAnalysis.FlathNumberField.tG b), map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
def ab : DivisionAlgebraAdelicUnits A →* ℝ where
  toFun x := RankinSelbergTheory.ad (LocalHarmonicAnalysis.FlathNumberField.tG (LeftMulAdelicGL A e hn hd x))
  map_one' := by
    have : LeftMulAdelicGL A e hn hd 1 = 1 := Units.ext (by simp [LeftMulAdelicGL, RingCoordinates₂.Lm_one])
    rw [this, show (1 : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) = LocalHarmonicAnalysis.FlathNumberField.jG 1 from (map_one _).symm, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]
    have h := RankinSelbergTheory.ad_mul (1 : AutomorphicRepresentationsGL.GA E ι) 1
    rw [mul_one] at h
    exact (mul_eq_left₀ (RankinSelbergTheory.ad_pos 1).ne').mp h.symm
  map_mul' x y := by rw [Lu_mul_rev, toAdelicGL_mul, RankinSelbergTheory.ad_mul, mul_comm]
omit [IsTotallyComplex E] [FiniteDimensional E B] [Algebra.IsCentral E B] in
variable {A} in
def trB (b : B) : E := LinearMap.trace E B (LinearMap.mulLeft E b)
def Tr : AdelicDivisionAlgebra A →+ LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E where
  toFun x := ∑ j, cf A e hn hd x j * LocalHarmonicAnalysis.FlathNumberField.φK E (trB (e j))
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
theorem Tr_sc (a : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) (x : AdelicDivisionAlgebra A) : Tr A e hn hd (sc A a * x) = a * Tr A e hn hd x := by
  simp [Tr, cf_sc_mul_eq_smul, Finset.mul_sum, mul_assoc]
def AdelicTraceGramMatrix : Matrix ι ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) := (adelicDivisionAlgebraCoordinates A e hn hd).BasisGramMatrix (Tr A e hn hd)
def localTraceAddChar (w : AdelicSymplecticBasics.Pl E) : AddChar (LocalAlgebraAt B w) ℂ :=
  (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK E).compAddMonoidHom ((Tr A e hn hd).comp ((AddMonoidHom.inr _ _).comp (DivisionAlgebraAdeles.singleAdelicAlgebra w).toAddMonoidHom))
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP)
open AutomorphyLiftingStatement (Ad)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
section tr
variable {E : Type} [Field E] {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
theorem algebraTrace_add (x y : B) : trB (E := E) (x + y) = trB x + trB y := by
  have : LinearMap.mulLeft E (x + y) = LinearMap.mulLeft E x + LinearMap.mulLeft E y := by ext; simp [add_mul]
  simp [trB, this]
theorem algebraTrace_smul (a : E) (x : B) : trB (E := E) (a • x) = a * trB x := by
  have : LinearMap.mulLeft E (a • x) = a • LinearMap.mulLeft E x := by ext; simp
  simp [trB, this]
theorem algebraTrace_mul_comm (x y : B) : trB (E := E) (x * y) = trB (y * x) := by
  simp only [trB, LinearMap.mulLeft_mul]
  exact LinearMap.trace_comp_comm' _ _
theorem algebraTrace_sum {κ : Type} (s : Finset κ) (a : κ → E) (b : κ → B) :
    trB (E := E) (∑ k ∈ s, a k • b k) = ∑ k ∈ s, a k * trB (b k) := by
  induction s using Finset.induction_on with
  | empty => simp [trB]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, algebraTrace_add, algebraTrace_smul, ih]
theorem trB_finset_sum {κ : Type} (s : Finset κ) (b : κ → B) :
    trB (E := E) (∑ k ∈ s, b k) = ∑ k ∈ s, trB (b k) := by
  induction s using Finset.induction_on with
  | empty => simp [trB]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, algebraTrace_add, ih]
theorem algebraTrace_one [CharZero E] : trB (E := E) (1 : B) ≠ 0 := by
  simp only [trB, LinearMap.mulLeft_one, LinearMap.trace_id]
  exact_mod_cast Module.finrank_pos.ne'
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
def RationalTraceGramMatrix : Matrix ι ι E := Matrix.of fun j k => trB (E := E) (e j * e k)
theorem GE_symm : (RationalTraceGramMatrix e)ᵀ = RationalTraceGramMatrix e := by ext j k; simp [RationalTraceGramMatrix, algebraTrace_mul_comm]
theorem GE_det [CharZero E] : (RationalTraceGramMatrix e).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv'⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hv : ∀ w, v ⬝ᵥ RationalTraceGramMatrix e *ᵥ w = 0 := fun w => by rw [dotProduct_mulVec, hv', zero_dotProduct]
  have hb : ∀ w : ι → E, v ⬝ᵥ RationalTraceGramMatrix e *ᵥ w = trB ((∑ j, v j • e j) * ∑ k, w k • e k) := fun w => by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, trB_finset_sum, algebraTrace_smul]
    simp only [dotProduct, mulVec, RationalTraceGramMatrix, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h0 := hv0
  have hx : (∑ j, v j • e j) ≠ 0 := by
    intro h; exact h0 (funext fun j => (Fintype.linearIndependent_iff.1 e.linearIndependent v h j))
  have := hv (e.repr (∑ j, v j • e j)⁻¹)
  rw [hb, e.sum_repr, mul_inv_cancel₀ hx] at this
  exact algebraTrace_one this
end tr
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
theorem adelicTrace_rational (b : B) : Tr A e hn hd (rB A b) = LocalHarmonicAnalysis.FlathNumberField.φK E (trB b) := by
  simp only [Tr, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cf_rB_eq_rv_repr, RankinSelbergTheory.rv, ← map_mul, ← map_sum]
  congr 1
  conv_rhs => rw [← e.sum_repr b]
  rw [algebraTrace_sum]
theorem Gm_eq : AdelicTraceGramMatrix A e hn hd = (RationalTraceGramMatrix e).map (LocalHarmonicAnalysis.FlathNumberField.φK E) := by
  refine Matrix.ext fun j k => ?_
  simp only [AdelicTraceGramMatrix, RingCoordinates₂.BasisGramMatrix, adelicDivisionAlgebraCoordinates, RationalTraceGramMatrix, map_apply, of_apply, ← map_mul, adelicTrace_rational]
theorem Gm_symm : (AdelicTraceGramMatrix A e hn hd)ᵀ = AdelicTraceGramMatrix A e hn hd := by
  rw [Gm_eq, ← transpose_map, GE_symm]
theorem Gm_unit : IsUnit (AdelicTraceGramMatrix A e hn hd).det := by
  rw [Gm_eq, show (RationalTraceGramMatrix e).map (LocalHarmonicAnalysis.FlathNumberField.φK E) = (LocalHarmonicAnalysis.FlathNumberField.φK E).mapMatrix (RationalTraceGramMatrix e) from rfl, ← RingHom.map_det]
  exact (Ne.isUnit (GE_det e)).map _
theorem crd_Rm_mul_Gm_eq_Gm_mul_transpose_Lm (z : AdelicDivisionAlgebra A) : (adelicDivisionAlgebraCoordinates A e hn hd).RightMulCoordMatrix z * AdelicTraceGramMatrix A e hn hd = AdelicTraceGramMatrix A e hn hd * ((adelicDivisionAlgebraCoordinates A e hn hd).Lm z)ᵀ :=
  (adelicDivisionAlgebraCoordinates A e hn hd).Rm_mul_Gm_eq_Gm_mul_transpose_Lm (Tr A e hn hd) (Tr_sc A e hn hd) z
theorem Gm_Rmt (z : AdelicDivisionAlgebra A) : AdelicTraceGramMatrix A e hn hd * ((adelicDivisionAlgebraCoordinates A e hn hd).RightMulCoordMatrix z)ᵀ = (adelicDivisionAlgebraCoordinates A e hn hd).Lm z * AdelicTraceGramMatrix A e hn hd := by
  have := congrArg transpose (crd_Rm_mul_Gm_eq_Gm_mul_transpose_Lm A e hn hd z)
  rw [transpose_mul, transpose_mul, transpose_transpose, Gm_symm] at this
  exact this
theorem absDet_toAdelicGL_eq_of_det_eq {M M' : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)} (h : M.val.det = M'.val.det) :
    RankinSelbergTheory.ad (LocalHarmonicAnalysis.FlathNumberField.tG M) = RankinSelbergTheory.ad (LocalHarmonicAnalysis.FlathNumberField.tG M') := by
  have e1 := LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA (LocalHarmonicAnalysis.FlathNumberField.tG M)
  have e2 := LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA (LocalHarmonicAnalysis.FlathNumberField.tG M')
  rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self] at e1 e2
  rw [RankinSelbergTheory.ad, RankinSelbergTheory.ad, LocalHarmonicAnalysis.FlathNumberField.injective_vI (e1.symm.trans (h.trans e2))]
theorem ab_R (x : DivisionAlgebraAdelicUnits A) : ab A e hn hd x = RankinSelbergTheory.ad (LocalHarmonicAnalysis.FlathNumberField.tG (RightMulAdelicGL A e hn hd x)) :=
  absDet_toAdelicGL_eq_of_det_eq ((adelicDivisionAlgebraCoordinates A e hn hd).det_rightMulMatrix_eq_det_leftMulMatrix (Tr A e hn hd) (Tr_sc A e hn hd) (Gm_unit A e hn hd) (u A x)).symm
end glob
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP)
open AutomorphyLiftingStatement (Ad)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
theorem vG_tG_eq_val (M : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) : LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ (LocalHarmonicAnalysis.FlathNumberField.tG M) = M.val := by
  rw [← LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self M]; rfl
theorem toAdelicGL_one : LocalHarmonicAnalysis.FlathNumberField.tG (1 : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) = 1 := by
  rw [show (1 : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) = LocalHarmonicAnalysis.FlathNumberField.jG 1 from (map_one _).symm, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]
theorem toAdelicGL_inv (M : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) : LocalHarmonicAnalysis.FlathNumberField.tG M⁻¹ = (LocalHarmonicAnalysis.FlathNumberField.tG M)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← toAdelicGL_mul, inv_mul_cancel, toAdelicGL_one])
theorem rv_vecMul_eq_vecMul_map (ζ : ι → E) (M : Matrix ι ι E) : RankinSelbergTheory.rv (ζ ᵥ* M) = RankinSelbergTheory.rv ζ ᵥ* M.map (LocalHarmonicAnalysis.FlathNumberField.φK E) := by
  funext j; simp [RankinSelbergTheory.rv, vecMul, dotProduct, map_sum]
def twoSidedMulMatrix (x z : DivisionAlgebraAdelicUnits A) : AutomorphicRepresentationsGL.GA E ι := LocalHarmonicAnalysis.FlathNumberField.tG (RightMulAdelicGL A e hn hd z * LeftMulAdelicGL A e hn hd x⁻¹)
theorem act_g (x z : DivisionAlgebraAdelicUnits A) (ξ : B) :
    cf A e hn hd (u A x⁻¹ * rB A ξ * u A z) = RankinSelbergTheory.act (RankinSelbergTheory.rv (e.repr ξ)) (twoSidedMulMatrix A e hn hd x z) := by
  rw [RankinSelbergTheory.act, twoSidedMulMatrix, vG_tG_eq_val, Units.val_mul, ← vecMul_vecMul, mul_assoc]
  have h1 := (adelicDivisionAlgebraCoordinates A e hn hd).c_mul_left (u A x⁻¹) (rB A ξ * u A z)
  have h2 := (adelicDivisionAlgebraCoordinates A e hn hd).c_mul_right (rB A ξ) (u A z)
  have h3 : (adelicDivisionAlgebraCoordinates A e hn hd).c (rB A ξ) = RankinSelbergTheory.rv (e.repr ξ) := cf_rB_eq_rv_repr A e hn hd ξ
  show (adelicDivisionAlgebraCoordinates A e hn hd).c _ = _
  rw [h1, h2, h3]; rfl
theorem act_invTranspose_twoSidedMulMatrix (x z : DivisionAlgebraAdelicUnits A) (ζ : ι → E) :
    RankinSelbergTheory.act (RankinSelbergTheory.rv (ζ ᵥ* RationalTraceGramMatrix e)) (RankinSelbergTheory.iT (twoSidedMulMatrix A e hn hd x z)) =
      cf A e hn hd (u A z⁻¹ * rB A (e.equivFun.symm ζ) * u A x) ᵥ* AdelicTraceGramMatrix A e hn hd := by
  have hv : LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ (twoSidedMulMatrix A e hn hd x z)⁻¹ = (adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A x) * (adelicDivisionAlgebraCoordinates A e hn hd).RightMulCoordMatrix (u A z⁻¹) := by
    rw [twoSidedMulMatrix, ← toAdelicGL_inv, vG_tG_eq_val, _root_.mul_inv_rev, Units.val_mul]
    show (adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A x⁻¹⁻¹) * (adelicDivisionAlgebraCoordinates A e hn hd).RightMulCoordMatrix (u A z⁻¹) = _
    rw [inv_inv]
  have hR : RankinSelbergTheory.act (RankinSelbergTheory.rv (ζ ᵥ* RationalTraceGramMatrix e)) (RankinSelbergTheory.iT (twoSidedMulMatrix A e hn hd x z)) = RankinSelbergTheory.rv ζ ᵥ* ((adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A z⁻¹) *
      (adelicDivisionAlgebraCoordinates A e hn hd).RightMulCoordMatrix (u A x) * AdelicTraceGramMatrix A e hn hd) := by
    have hM : AdelicTraceGramMatrix A e hn hd * LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ (RankinSelbergTheory.iT (twoSidedMulMatrix A e hn hd x z)) = (adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A z⁻¹) *
        (adelicDivisionAlgebraCoordinates A e hn hd).RightMulCoordMatrix (u A x) * AdelicTraceGramMatrix A e hn hd := by
      rw [RankinSelbergTheory.iT, vG_tG_eq_val, Units.val_mk, hv, transpose_mul, ← mul_assoc, Gm_Rmt, mul_assoc, ← crd_Rm_mul_Gm_eq_Gm_mul_transpose_Lm, mul_assoc]
    rw [RankinSelbergTheory.act, rv_vecMul_eq_vecMul_map, ← Gm_eq A e hn hd, vecMul_vecMul, hM]
  have h1 := (adelicDivisionAlgebraCoordinates A e hn hd).c_mul_right (u A z⁻¹ * rB A (e.equivFun.symm ζ)) (u A x)
  have h2 := (adelicDivisionAlgebraCoordinates A e hn hd).c_mul_left (u A z⁻¹) (rB A (e.equivFun.symm ζ))
  have h3 : (adelicDivisionAlgebraCoordinates A e hn hd).c (rB A (e.equivFun.symm ζ)) = RankinSelbergTheory.rv ζ := by
    rw [show (adelicDivisionAlgebraCoordinates A e hn hd).c = cf A e hn hd from rfl, cf_rB_eq_rv_repr]
    congr 1; exact e.equivFun.apply_symm_apply ζ
  rw [hR]
  change _ = (adelicDivisionAlgebraCoordinates A e hn hd).c _ ᵥ* _
  rw [h1, h2, h3, vecMul_vecMul, vecMul_vecMul, mul_assoc]
theorem ad_g (x z : DivisionAlgebraAdelicUnits A) : RankinSelbergTheory.ad (twoSidedMulMatrix A e hn hd x z) = ab A e hn hd (x⁻¹ * z) := by
  rw [twoSidedMulMatrix, toAdelicGL_mul, RankinSelbergTheory.ad_mul, ← ab_R, map_mul, mul_comm]; rfl
def vecMulGEEquiv : (ι → E) ≃ (ι → E) where
  toFun ζ := ζ ᵥ* RationalTraceGramMatrix e
  invFun η := η ᵥ* (RationalTraceGramMatrix e)⁻¹
  left_inv ζ := by simp [vecMul_vecMul, Matrix.mul_nonsing_inv _ (Ne.isUnit (GE_det e))]
  right_inv η := by simp [vecMul_vecMul, Matrix.nonsing_inv_mul _ (Ne.isUnit (GE_det e))]
theorem poisson_summation_divisionAlgebra (Φ : RankinSelbergTheory.AdelicRowVector E ι → ℂ) (hΦ : RankinSelbergTheory.RapidDecayWithFourier Φ) (x z : DivisionAlgebraAdelicUnits A) :
    Summable (fun ξ : B => Φ (cf A e hn hd (u A x⁻¹ * rB A ξ * u A z))) ∧
    Summable (fun ξ : B => RankinSelbergTheory.FT Φ (cf A e hn hd (u A z⁻¹ * rB A ξ * u A x) ᵥ* AdelicTraceGramMatrix A e hn hd)) ∧
    ∑' ξ : B, Φ (cf A e hn hd (u A x⁻¹ * rB A ξ * u A z)) = ((ab A e hn hd (x⁻¹ * z) : ℝ) : ℂ)⁻¹ *
      ∑' ξ : B, RankinSelbergTheory.FT Φ (cf A e hn hd (u A z⁻¹ * rB A ξ * u A x) ᵥ* AdelicTraceGramMatrix A e hn hd) := by
  obtain ⟨⟨hc, N, hN, hb⟩, ⟨-, N', hN', hb'⟩⟩ := hΦ
  obtain ⟨C, hC⟩ := hb (RankinSelbergTheory.nd E ι + 1)
  obtain ⟨C', hC'⟩ := hb' (RankinSelbergTheory.nd E ι + 1)
  have hk : RankinSelbergTheory.nd E ι < RankinSelbergTheory.nd E ι + 1 := lt_add_one _
  have eL : (fun ξ : B => Φ (cf A e hn hd (u A x⁻¹ * rB A ξ * u A z))) =
      (fun η => Φ (RankinSelbergTheory.act (RankinSelbergTheory.rv η) (twoSidedMulMatrix A e hn hd x z))) ∘ e.equivFun.toEquiv := funext fun ξ => by
    simp only [Function.comp_apply, act_g, LinearEquiv.coe_toEquiv, Module.Basis.equivFun_apply]
  have eR : (fun ξ : B => RankinSelbergTheory.FT Φ (cf A e hn hd (u A z⁻¹ * rB A ξ * u A x) ᵥ* AdelicTraceGramMatrix A e hn hd)) =
      (fun η => RankinSelbergTheory.FT Φ (RankinSelbergTheory.act (RankinSelbergTheory.rv η) (RankinSelbergTheory.iT (twoSidedMulMatrix A e hn hd x z)))) ∘ (e.equivFun.toEquiv.trans (vecMulGEEquiv e)) :=
    funext fun ξ => by
      simp only [Function.comp_apply, Equiv.trans_apply]
      rw [show vecMulGEEquiv e (e.equivFun.toEquiv ξ) = e.equivFun ξ ᵥ* RationalTraceGramMatrix e from rfl, act_invTranspose_twoSidedMulMatrix]
      simp
  have s1 := hC.sum_act hN hk (twoSidedMulMatrix A e hn hd x z)
  have s2 := hC'.sum_act hN' hk (RankinSelbergTheory.iT (twoSidedMulMatrix A e hn hd x z))
  refine ⟨?_, ?_, ?_⟩
  · rw [eL]; exact (Equiv.summable_iff e.equivFun.toEquiv).2 s1
  · rw [eR]; exact (Equiv.summable_iff _).2 s2
  · have t1 := Equiv.tsum_eq e.equivFun.toEquiv (fun η => Φ (RankinSelbergTheory.act (RankinSelbergTheory.rv η) (twoSidedMulMatrix A e hn hd x z)))
    have t2 := Equiv.tsum_eq (e.equivFun.toEquiv.trans (vecMulGEEquiv e))
      (fun η => RankinSelbergTheory.FT Φ (RankinSelbergTheory.act (RankinSelbergTheory.rv η) (RankinSelbergTheory.iT (twoSidedMulMatrix A e hn hd x z))))
    rw [eL, eR, Function.comp_def, Function.comp_def, t1, t2, RankinSelbergTheory.poisson hc hC hC' hN hN' hk, ad_g]
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
def PS (P : ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (B : Type) [DivisionRing B]
    [Algebra E B] [FiniteDimensional E B] [Algebra.IsCentral E B] (A : Arch n (E := E) B) (S : Finset (Pl E))
    (ι : Type) [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B) (hn : 0 < n)
    (hd : Module.finrank E B = n ^ 2), Fr A S → Prop) : Prop :=
  ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (B : Type) [DivisionRing B] [Algebra E B]
    [FiniteDimensional E B] [Algebra.IsCentral E B] (A : Arch n (E := E) B) (S : Finset (Pl E)) (ι : Type)
    [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B) (hn : 0 < n) (hd : Module.finrank E B = n ^ 2),
    1 < n → (∀ w ∈ S, ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) → (∀ w ∉ S, Nonempty (Spl B n w)) →
    ∀ f : Fr A S, P n E B A S ι e hn hd f
section defs
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {ι : Type} [Fintype ι] [DecidableEq ι]
  [FiniteDimensional E B] [Algebra.IsCentral E B]
def ka (e : Module.Basis ι E B) (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) {S : Finset (Pl E)} (f : Fr A S)
    (g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) : RankinSelbergTheory.AdelicRowVector E ι :=
  cf A e hn hd (u A (f.j g))
def zeroAtPlaces₂ (S : Finset (Pl E)) (y : RankinSelbergTheory.AdelicRowVector E ι) : RankinSelbergTheory.AdelicRowVector E ι :=
  fun j => ((y j).1, (y j).2 - ∑ w ∈ S, DefiniteUnitaryGroup.singleTerm₂ w (DefiniteUnitaryGroup.ev w (y j).2))
def PhV (e : Module.Basis ι E B) (S : Finset (Pl E)) (Φ0 : RankinSelbergTheory.AdelicRowVector E ι → ℂ) (m : S → ℕ) (y : RankinSelbergTheory.AdelicRowVector E ι) : ℂ :=
  Φ0 y * ∏ w : S, (BoundedConductorFiniteness.PrincipalUnitSet w.1 (m w)).indicator 1 (∑ j, DefiniteUnitaryGroup.ev w.1 (y j).2 ⊗ₜ[E] e j : LocalAlgebraAt B w.1)
end defs
def ModulusEqDetPow : Prop := PS fun n E _ _ _ B _ _ _ _ A S _ _ _ e hn hd f => ∀ g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S,
  ab A e hn hd (f.j g) = AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n
def ModulusRamifiedNorm : Prop := PS fun _ E _ _ _ B _ _ _ _ A S _ _ _ e hn hd f => ∀ x : ∀ w : S, (LocalAlgebraAt B w.1)ˣ,
  ab A e hn hd (BoundedConductorFiniteness.jS f x) = ∏ w, BoundedConductorFiniteness.nm w.1 ((x w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1)
def LocalTraceCharactersBoundedConductor : Prop := PS fun _ _ _ _ _ B _ _ _ _ A S _ _ _ e hn hd _ => ∀ w ∈ S, BoundedConductorFiniteness.GoodPsi (localTraceAddChar A e hn hd w)
def PoissonTestFunctions : Prop := PS fun n E _ _ _ B _ _ _ _ A S ι _ _ e hn hd f => ∀ U ∈ 𝓝 (1 : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S),
  ∃ (Φ0 : RankinSelbergTheory.AdelicRowVector E ι → ℂ) (ε : ℝ), 0 < ε ∧
    (∀ y t : RankinSelbergTheory.AdelicRowVector E ι, (∀ j, (t j).1 = 0 ∧ ∀ v ∉ S, DefiniteUnitaryGroup.ev v (t j).2 = 0) → Φ0 (y + t) = Φ0 y) ∧
    (∀ m : S → ℕ, (∀ w, 1 ≤ m w) → RankinSelbergTheory.RapidDecayWithFourier (PhV e S Φ0 m)) ∧
    Continuous (fun g => Φ0 (ka e hn hd f g)) ∧
    (∀ g, 0 ≤ (Φ0 (ka e hn hd f g)).re ∧ (Φ0 (ka e hn hd f g)).im = 0) ∧ Φ0 (ka e hn hd f 1) ≠ 0 ∧
    (∀ g, Φ0 (ka e hn hd f g) ≠ 0 →
      |Real.log (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n)| < ε → g ∈ U) ∧
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℝ, ∃ C, ∀ y, ‖Φ0 y‖ ≤ C * (1 + ‖RankinSelbergTheory.inf y‖) ^ (-k) ∧ (Φ0 y ≠ 0 → RankinSelbergTheory.Lev N (zeroAtPlaces₂ S y))
def GodementJacquetIntegrable : Prop := PS fun n E _ _ _ B _ _ _ _ A S ι _ _ e hn hd f => ∀ (m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)), IsTwoSidedHaarMeasure m₀ →
  ∀ N : ℕ, 0 < N →
  (∃ k₀ : ℝ, ∀ k ≥ k₀, ∀ c d : ℝ, 0 < c → IntegrableOn (fun g => (1 + ‖RankinSelbergTheory.inf (ka e hn hd f g)‖) ^ (-k) *
      (if RankinSelbergTheory.Lev N (zeroAtPlaces₂ S (ka e hn hd f g)) then (1 : ℝ) else 0))
      {g | c ≤ AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n ∧
        AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n ≤ d} m₀) ∧
  ∃ σ₀ : ℝ, ∀ σ ≥ σ₀, ∃ k : ℝ, Integrable (fun g => (1 + ‖RankinSelbergTheory.inf (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)‖) ^ (-k) *
      (if RankinSelbergTheory.Lev N (zeroAtPlaces₂ S (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)) then (1 : ℝ) else 0) *
      (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n) ^ (-σ)) m₀
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped SimpleTraceFormula.BoundedConductorFiniteness
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
def FourierTransformFactorisation : Prop := PS fun n E _ _ _ B _ _ _ _ A S ι _ _ e hn hd f => ∀ Φ0 : RankinSelbergTheory.AdelicRowVector E ι → ℂ,
  (∀ y t : RankinSelbergTheory.AdelicRowVector E ι, (∀ j, (t j).1 = 0 ∧ ∀ v ∉ S, DefiniteUnitaryGroup.ev v (t j).2 = 0) → Φ0 (y + t) = Φ0 y) →
  (∀ m : S → ℕ, (∀ w, 1 ≤ m w) → RankinSelbergTheory.RapidDecayWithFourier (PhV e S Φ0 m)) →
  ∀ μ : ∀ w : S, Measure (LocalAlgebraAt B w.1), (∀ w, (μ w).IsAddHaarMeasure) →
  ∃ H : RankinSelbergTheory.AdelicRowVector E ι → ℂ, Continuous H ∧
    (∃ N : ℕ, 0 < N ∧ ∀ k : ℝ, ∃ C, ∀ v, ‖H v‖ ≤ C * (1 + ‖RankinSelbergTheory.inf v‖) ^ (-k) ∧ (H v ≠ 0 → RankinSelbergTheory.Lev N (zeroAtPlaces₂ S v))) ∧
    ∀ m : S → ℕ, (∀ w, 1 ≤ m w) → ∀ y : DivisionAlgebraAdelicUnits A,
      RankinSelbergTheory.FT (PhV e S Φ0 m) (cf A e hn hd (u A y) ᵥ* AdelicTraceGramMatrix A e hn hd) =
        H (ka e hn hd f (f.e y).1 ᵥ* AdelicTraceGramMatrix A e hn hd) *
          ∏ w : S, BoundedConductorFiniteness.FT (localTraceAddChar A e hn hd w.1) (μ w) ((BoundedConductorFiniteness.PrincipalUnitSet w.1 (m w)).indicator 1)
            (((f.e y).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1)
def AdelicModulusProperties : Prop := PS fun _ _ _ _ _ B _ _ _ _ A _ _ _ _ e hn hd _ =>
  Continuous (ab A e hn hd) ∧ (∀ ξ : Bˣ, ab A e hn hd (rationalUnits A ξ) = 1) ∧ ab A e hn hd (two A) ≠ 1
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP GA)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl Fv)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
namespace AdelicModulusComputation
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
variable (E B) in
def tw (w : Pl E) : LocalAlgebraAt B w →ₗ[Fv E w] Fv E w :=
  LinearMap.trace (Fv E w) (LocalAlgebraAt B w) ∘ₗ (Algebra.lmul (Fv E w) (LocalAlgebraAt B w)).toLinearMap
omit [IsTotallyComplex E] [Algebra.IsCentral E B] in
theorem algebraTrace_eq_sum_repr (b : B) : (trB b : E) = ∑ j, e.repr b j * trB (e j) := by
  let T : B →ₗ[E] E := LinearMap.trace E B ∘ₗ (Algebra.lmul E B).toLinearMap
  have h : ∀ c : B, (trB c : E) = T c := fun _ => rfl
  simp only [h]
  calc T b = T (∑ j, e.repr b j • e j) := by rw [e.sum_repr]
    _ = _ := by rw [map_sum]; simp only [map_smul, smul_eq_mul]
omit [IsTotallyComplex E] [Algebra.IsCentral E B] in
theorem tw_tmul (w : Pl E) (a : Fv E w) (b : B) :
    tw E B w (a ⊗ₜ[E] b) = a * algebraMap E (Fv E w) (trB b) := by
  have e1 : (Algebra.lmul (Fv E w) (LocalAlgebraAt B w) (a ⊗ₜ[E] b) : Module.End (Fv E w) (LocalAlgebraAt B w)) =
      a • (LinearMap.mulLeft E b).baseChange (Fv E w) :=
    TensorProduct.AlgebraTensorModule.ext fun c d => by
      simp [LinearMap.baseChange_tmul, TensorProduct.smul_tmul']
  change LinearMap.trace (Fv E w) (LocalAlgebraAt B w) (Algebra.lmul (Fv E w) (LocalAlgebraAt B w) (a ⊗ₜ[E] b)) = _
  rw [e1, map_smul, LinearMap.trace_baseChange]
  rfl
omit [IsTotallyComplex E] [Algebra.IsCentral E B] in
theorem tw_comm (w : Pl E) (x y : LocalAlgebraAt B w) : tw E B w (x * y) = tw E B w (y * x) := by
  change LinearMap.trace (Fv E w) (LocalAlgebraAt B w) (Algebra.lmul (Fv E w) (LocalAlgebraAt B w) (x * y)) =
    LinearMap.trace (Fv E w) (LocalAlgebraAt B w) (Algebra.lmul (Fv E w) (LocalAlgebraAt B w) (y * x))
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul]
theorem cf0 (y : Ad E ⊗[E] B) (j : ι) :
    cf A e hn hd ((0, y) : AdelicDivisionAlgebra A) j = (0, (e.baseChange (Ad E)).repr y j) := by
  refine Prod.ext (Prod.ext (funext fun w => isEmptyElim w) (funext fun w => ?_)) rfl
  simp [cf]
theorem tr0 (y : Ad E ⊗[E] B) : Tr A e hn hd ((0, y) : AdelicDivisionAlgebra A) =
    (0, ∑ j, (e.baseChange (Ad E)).repr y j * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (trB (e j))) := by
  change ∑ j, cf A e hn hd ((0, y) : AdelicDivisionAlgebra A) j * LocalHarmonicAnalysis.FlathNumberField.φK E (trB (e j)) = _
  simp only [cf0]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_sum]
    rfl
omit [IsTotallyComplex E] [Algebra.IsCentral E B] in
theorem singleAdele_mul_algebraMap (w : Pl E) (a : Fv E w) (c : E) :
    DefiniteUnitaryGroup.singleTerm₂ w (a * algebraMap E (Fv E w) c) = DefiniteUnitaryGroup.singleTerm₂ w a * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) c := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, Algebra.smul_def, mul_comm]
theorem adelicTrace_single (w : Pl E) (t : LocalAlgebraAt B w) : Tr A e hn hd (0, DivisionAlgebraAdeles.singleAdelicAlgebra w t) = (0, DefiniteUnitaryGroup.singleTerm₂ w (tw E B w t)) := by
  rw [tr0]
  congr 1
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib, hx, hy]
  | tmul a b =>
    rw [tw_tmul, singleAdele_mul_algebraMap]
    have : DivisionAlgebraAdeles.singleAdelicAlgebra w (a ⊗ₜ[E] b) = DefiniteUnitaryGroup.singleTerm₂ w a ⊗ₜ[E] b := rfl
    rw [this, algebraTrace_eq_sum_repr e b, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul]
    ring
theorem adelicChar_singleAdele (w : Pl E) (a : Fv E w) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar (DefiniteUnitaryGroup.singleTerm₂ w a) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w a := by
  rw [← LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update]
  congr 1
theorem localTraceAddChar_eq (w : Pl E) (t : LocalAlgebraAt B w) : localTraceAddChar A e hn hd w t = (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w (tw E B w t) : ℂ) := by
  change LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK E (Tr A e hn hd (0, DivisionAlgebraAdeles.singleAdelicAlgebra w t)) = _
  rw [adelicTrace_single, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap]
  simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI, adelicChar_singleAdele]
omit [IsTotallyComplex E] [Algebra.IsCentral E B] in
theorem tw_one (w : Pl E) (c : Fv E w) : tw E B w (c ⊗ₜ[E] 1) = c * algebraMap E (Fv E w) (Module.finrank E B : E) := by
  rw [tw_tmul]
  congr 2
  change LinearMap.trace E B (LinearMap.mulLeft E 1) = _
  rw [LinearMap.mulLeft_one, LinearMap.trace_id]
theorem good (w : Pl E) (hw : ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) : BoundedConductorFiniteness.GoodPsi (localTraceAddChar A e hn hd w) := by
  have hf : (fun t => localTraceAddChar A e hn hd w t) = fun t => (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w (tw E B w t) : ℂ) := funext (localTraceAddChar_eq A e hn hd w)
  refine ⟨?_, fun x y => by rw [localTraceAddChar_eq, localTraceAddChar_eq, tw_comm], fun y hy => ?_⟩
  · change Continuous fun t => localTraceAddChar A e hn hd w t
    rw [hf]
    have : IsModuleTopology (Fv E w) (LocalAlgebraAt B w) := ⟨rfl⟩
    have h1 : Continuous (tw E B w) := IsModuleTopology.continuous_of_linearMap _
    exact continuous_subtype_val.comp ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w).comp h1)
  · obtain ⟨u, rfl⟩ := hw y hy
    have hne : ∃ b, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w b ≠ 1 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w (DFunLike.ext _ _ fun b => by rw [h b]; rfl)
    obtain ⟨b, hb⟩ := hne
    have hN : algebraMap E (Fv E w) (Module.finrank E B : E) ≠ 0 := by
      rw [hd]
      refine (map_ne_zero _).2 (Nat.cast_ne_zero.2 (pow_ne_zero 2 hn.ne'))
    refine ⟨((b / algebraMap E (Fv E w) (Module.finrank E B : E)) ⊗ₜ[E] (1 : B)) * (u⁻¹ : (LocalAlgebraAt B w)ˣ), ?_⟩
    rw [localTraceAddChar_eq, Units.inv_mul_cancel_right, tw_one, div_mul_cancel₀ _ hN]
    exact fun h => hb (Circle.ext (by simpa using h))
end AdelicModulusComputation
theorem psi : LocalTraceCharactersBoundedConductor := fun _ _ _ _ _ _ _ _ _ _ A _ _ _ _ e hn hd _ hS _ _ w hw => AdelicModulusComputation.good A e hn hd w (hS w hw)
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP GA scA aI)
open AutomorphyLiftingStatement (Ad)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt)
open RankinSelbergTheory
open LocalHarmonicAnalysis.FlathNumberField (tG jG adelicMatrixHom₂ ideleToAdele)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GodementJacquetIntegrability
open SimpleTraceFormula.DivisionAlgebraPoissonSum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
theorem continuous_unitsToAdelicAlgebra : Continuous (u A) := by
  have h : ⇑(u A) = fun x : DivisionAlgebraAdelicUnits A => ((fun i => ((x.1 i : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ),
      ((x.2 : (Ad E ⊗[E] B)ˣ) : Ad E ⊗[E] B)) : AdelicDivisionAlgebra A) := rfl
  rw [h]
  refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
  · exact Units.continuous_val.comp ((continuous_apply i).comp continuous_fst)
  · exact Units.continuous_val.comp continuous_snd
theorem gRm_cont : Continuous fun z : AdelicDivisionAlgebra A => (adelicDivisionAlgebraCoordinates A e hn hd).RightMulCoordMatrix z :=
  continuous_matrix fun j l => (continuous_apply l).comp ((continuous_adelicCoordinates₂ A e hn hd).comp (continuous_const.mul continuous_id))
theorem gLm_cont : Continuous fun z : AdelicDivisionAlgebra A => (adelicDivisionAlgebraCoordinates A e hn hd).Lm z :=
  continuous_matrix fun j l => (continuous_apply l).comp ((continuous_adelicCoordinates₂ A e hn hd).comp (continuous_id.mul continuous_const))
theorem val_toAdelicGL (g : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) : adelicMatrixHom₂ (tG g) = g.val := congrArg Units.val (LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self g)
def RightMulAdelicHom : DivisionAlgebraAdelicUnits A →* GA E ι where
  toFun x := tG (RightMulAdelicGL A e hn hd x)
  map_one' := by
    have : RightMulAdelicGL A e hn hd 1 = 1 := Units.ext (by simp [RightMulAdelicGL, RingCoordinates₂.rightMulMatrix_one])
    rw [this, show (1 : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) = jG 1 from (map_one _).symm, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]
  map_mul' x y := by rw [Ru_map_mul, toAdelicGL_mul]
def LeftMulAdelicGroup (x : DivisionAlgebraAdelicUnits A) : GA E ι := tG (LeftMulAdelicGL A e hn hd x)
theorem vG_RH_eq_Rm (x : DivisionAlgebraAdelicUnits A) : adelicMatrixHom₂ (RightMulAdelicHom A e hn hd x) = (adelicDivisionAlgebraCoordinates A e hn hd).RightMulCoordMatrix (u A x) := val_toAdelicGL _
theorem vG_LH_eq_Lm (x : DivisionAlgebraAdelicUnits A) : adelicMatrixHom₂ (LeftMulAdelicGroup A e hn hd x) = (adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A x) := val_toAdelicGL _
theorem cf_mul_eq_act_RH (y z : AdelicDivisionAlgebra A) (x : DivisionAlgebraAdelicUnits A) (h : z = u A x) : cf A e hn hd (y * z) = act (cf A e hn hd y) (RightMulAdelicHom A e hn hd x) := by
  rw [act, vG_RH_eq_Rm, ← h]; exact (adelicDivisionAlgebraCoordinates A e hn hd).c_mul_right y z
theorem cf_mul_eq_act_LH (x : DivisionAlgebraAdelicUnits A) (z : AdelicDivisionAlgebra A) : cf A e hn hd (u A x * z) = act (cf A e hn hd z) (LeftMulAdelicGroup A e hn hd x) := by
  rw [act, vG_LH_eq_Lm]; exact (adelicDivisionAlgebraCoordinates A e hn hd).c_mul_left _ z
section top
variable [ContinuousInv (DivisionAlgebraAdelicUnits A)]
theorem gRu_cont : Continuous (RightMulAdelicGL A e hn hd) := Units.continuous_iff.2 ⟨(gRm_cont A e hn hd).comp (continuous_unitsToAdelicAlgebra A),
  (gRm_cont A e hn hd).comp ((continuous_unitsToAdelicAlgebra A).comp continuous_inv)⟩
theorem gLu_cont : Continuous (LeftMulAdelicGL A e hn hd) := Units.continuous_iff.2 ⟨(gLm_cont A e hn hd).comp (continuous_unitsToAdelicAlgebra A),
  (gLm_cont A e hn hd).comp ((continuous_unitsToAdelicAlgebra A).comp continuous_inv)⟩
theorem continuous_RH : Continuous (RightMulAdelicHom A e hn hd) :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.continuous_iff.2 (by
    have : jG ∘ (RightMulAdelicHom A e hn hd) = RightMulAdelicGL A e hn hd := funext fun x => LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
    rw [this]; exact gRu_cont A e hn hd)
theorem continuous_LH : Continuous (LeftMulAdelicGroup A e hn hd) :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.continuous_iff.2 (by
    have : jG ∘ (LeftMulAdelicGroup A e hn hd) = LeftMulAdelicGL A e hn hd := funext fun x => LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
    rw [this]; exact gLu_cont A e hn hd)
theorem continuous_adelicModulus : Continuous (ab A e hn hd) := ad_cont.comp (continuous_LH A e hn hd)
end top
theorem adelicModulus_pos (x : DivisionAlgebraAdelicUnits A) : 0 < ab A e hn hd x := ad_pos _
theorem unitsToAdelicAlgebra_rational (ξ : Bˣ) : u A (rationalUnits A ξ) = rB A ξ := rfl
def τ₂ : ℝ := Real.log 2
theorem τ₂_pos : 0 < τ₂ := Real.log_pos one_lt_two
theorem unitsToAdelicAlgebra_two : u A (two A) = sc A (ideleToAdele (aI τ₂ : AutomorphicRepresentationsGL.IdeleGroup₃ E)) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · have h2 : Complex.exp (τ₂ : ℝ) = 2 := by
      rw [← Complex.ofReal_exp, τ₂, Real.exp_log two_pos]; norm_num
    show ((Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 (2 : ℂ) two_ne_zero) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.scalar (Fin n) (cw A i (Complex.exp (τ₂ : ℝ)))
    rw [h2, map_ofNat]
    rfl
  · show (1 : Ad E ⊗[E] B) = algebraMap (Ad E) (Ad E ⊗[E] B) 1
    rw [map_one]
theorem RingCoordinates.Rm_sc_eq_diagonal {R M : Type} [CommRing R] [Ring M] (K : RingCoordinates₂ R M ι) (a : R) : K.RightMulCoordMatrix (K.sc a) = Matrix.diagonal fun _ => a := by
  ext j l
  simp only [RingCoordinates₂.RightMulCoordMatrix, Matrix.of_apply, ← K.comm, K.c_sc, K.c_β, Pi.smul_apply, Pi.single_apply, diagonal_apply, smul_eq_mul]
  split_ifs <;> simp_all [eq_comm]
theorem RingCoordinates.Lm_sc {R M : Type} [CommRing R] [Ring M] (K : RingCoordinates₂ R M ι) (a : R) : K.Lm (K.sc a) = Matrix.diagonal fun _ => a := by
  ext j l
  simp only [RingCoordinates₂.Lm, Matrix.of_apply, K.c_sc, K.c_β, Pi.smul_apply, Pi.single_apply, diagonal_apply, smul_eq_mul]
  split_ifs <;> simp_all [eq_comm]
theorem RH_two_eq_scA : RightMulAdelicHom A e hn hd (two A) = (scA (aI τ₂) : GA E ι) := by
  refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext ?_)
  show adelicMatrixHom₂ _ = adelicMatrixHom₂ _
  rw [vG_RH_eq_Rm, vG_scA_eq_diagonal, unitsToAdelicAlgebra_two]
  exact RingCoordinates.Rm_sc_eq_diagonal (adelicDivisionAlgebraCoordinates A e hn hd) _
theorem LH_two_eq_scA : LeftMulAdelicGroup A e hn hd (two A) = (scA (aI τ₂) : GA E ι) := by
  refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext ?_)
  show adelicMatrixHom₂ _ = adelicMatrixHom₂ _
  rw [vG_LH_eq_Lm, vG_scA_eq_diagonal, unitsToAdelicAlgebra_two]
  exact RingCoordinates.Lm_sc (adelicDivisionAlgebraCoordinates A e hn hd) _
theorem centralScalar_zpow (τ : ℝ) (k : ℤ) : (scA (aI τ) : GA E ι) ^ k = scA (aI (k * τ)) := by
  induction k using Int.induction_on with
  | zero => simp [AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]
  | succ k h => rw [_root_.zpow_add_one, h, ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add]; push_cast; congr 2; ring
  | pred k h => rw [_root_.zpow_sub_one, h, ← AutomorphicRepresentationsGL.adelicScalar_inv, ← AutomorphicRepresentationsGL.aI_neg_eq_inv, ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add]; push_cast; congr 2; ring
theorem RH_two_zpow_eq_scA (k : ℤ) : RightMulAdelicHom A e hn hd (two A ^ k) = (scA (aI (k * τ₂)) : GA E ι) := by
  rw [map_zpow, RH_two_eq_scA, centralScalar_zpow]
theorem adelicCoordinates_rational_zpow_mul (ξ : Bˣ) (k : ℤ) (x : DivisionAlgebraAdelicUnits A) : cf A e hn hd (u A (rationalUnits A ξ * two A ^ k * x)) =
    act (rv (e.repr ξ.val)) (scA (aI (k * τ₂)) * RightMulAdelicHom A e hn hd x) := by
  rw [mul_assoc, map_mul, unitsToAdelicAlgebra_rational, cf_mul_eq_act_RH A e hn hd _ _ _ rfl, cf_rB_eq_rv_repr, map_mul, RH_two_zpow_eq_scA]
theorem adelicCoordinates_mul_rational_zpow (ξ : Bˣ) (k : ℤ) (x : DivisionAlgebraAdelicUnits A) : cf A e hn hd (u A (x * (rationalUnits A ξ * two A ^ k))) =
    act (rv (e.repr ξ.val)) (scA (aI (k * τ₂)) * LeftMulAdelicGroup A e hn hd x) := by
  rw [map_mul, cf_mul_eq_act_LH, map_mul, unitsToAdelicAlgebra_rational, cf_mul_eq_act_RH A e hn hd _ _ _ rfl, cf_rB_eq_rv_repr, RH_two_zpow_eq_scA, ← act_mul]
def GG : GA E ι := tG (Matrix.nonsingInvUnit _ (Gm_unit A e hn hd))
theorem act_gram_eq_vecMul (y : AdelicRowVector E ι) : act y (GG A e hn hd) = y ᵥ* AdelicTraceGramMatrix A e hn hd := by
  rw [act, GG, val_toAdelicGL]; rfl
def rh (S : Finset (AdelicSymplecticBasics.Pl E)) (y : AdelicRowVector E ι) : AdelicRowVector E ι :=
  fun j => (0, ∑ w ∈ S, DefiniteUnitaryGroup.singleTerm₂ w (DefiniteUnitaryGroup.ev w (y j).2))
theorem zS_eq_sub_rh (S : Finset (AdelicSymplecticBasics.Pl E)) (y : AdelicRowVector E ι) : zeroAtPlaces₂ S y = y - rh S y := by
  funext j
  refine Prod.ext ?_ rfl
  simp [zeroAtPlaces₂, rh]
theorem ab_rat' (ξ : Bˣ) : ab A e hn hd (rationalUnits A ξ) = 1 := by
  set M : Matrix ι ι E := Matrix.of fun j l => e.repr (ξ.val * e j) l with hM
  have h1 : (adelicDivisionAlgebraCoordinates A e hn hd).Lm (rB A ξ.val) = M.map (LocalHarmonicAnalysis.FlathNumberField.φK E) := by
    ext1 j l
    show cf A e hn hd (rB A ξ.val * rB A (e j)) l = _
    rw [← map_mul, cf_rB_eq_rv_repr]; rfl
  have h2 : M.det ≠ 0 := fun h0 => by
    have u1 : IsUnit ((LeftMulAdelicGL A e hn hd (rationalUnits A ξ)).val).det := (Matrix.isUnit_iff_isUnit_det _).1 (LeftMulAdelicGL A e hn hd (rationalUnits A ξ)).isUnit
    have : (LeftMulAdelicGL A e hn hd (rationalUnits A ξ)).val = M.map (LocalHarmonicAnalysis.FlathNumberField.φK E) := h1
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at u1
    exact not_isUnit_zero u1
  have h3 : LeftMulAdelicGroup A e hn hd (rationalUnits A ξ) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E ι (Matrix.GeneralLinearGroup.mkOfDetNeZero M h2) := by
    refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext ?_)
    rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
    show adelicMatrixHom₂ _ = _
    rw [vG_LH_eq_Lm]
    exact h1
  show RankinSelbergTheory.ad (LeftMulAdelicGroup A e hn hd (rationalUnits A ξ)) = 1
  rw [h3, ad_rat]
theorem ab_eq (x : DivisionAlgebraAdelicUnits A) : ab A e hn hd x = RankinSelbergTheory.ad (RightMulAdelicHom A e hn hd x) := ab_R A e hn hd x
theorem ab_two_k (k : ℤ) : ab A e hn hd (two A ^ k) = Real.exp (nd E ι * τ₂ * k) := by
  rw [ab_eq, RH_two_zpow_eq_scA, ad_a]; congr 1; ring
theorem ab_γ (ξ : Bˣ) (k : ℤ) : ab A e hn hd (rationalUnits A ξ * two A ^ k) = Real.exp (nd E ι * τ₂ * k) := by
  rw [map_mul, ab_rat', ab_two_k, one_mul]
section S
variable {S : Finset (AdelicSymplecticBasics.Pl E)} (f : Fr A S)
theorem component_embedding_eq_one_of_mem (g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) (w : AdelicSymplecticBasics.Pl E) (h : w ∈ S) : DefiniteUnitaryGroup.pr B w ((f.j g).2 : Ad E ⊗[E] B) = 1 := by
  have := f.ram (f.j g) ⟨w, h⟩
  have e1 : f.e (f.j g) = (g, 1) := f.e.apply_symm_apply _
  rw [e1] at this
  exact (congrArg Units.val this).symm
theorem eval_coordinate_eq_eval_one_of_mem_places (g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) (w : AdelicSymplecticBasics.Pl E) (h : w ∈ S) (j : ι) :
    DefiniteUnitaryGroup.ev w (ka e hn hd f g j).2 = DefiniteUnitaryGroup.ev w (ka e hn hd f 1 j).2 := by
  have a : ∀ g', DefiniteUnitaryGroup.ev w (ka e hn hd f g' j).2 = (e.baseChange (DefiniteUnitaryGroup.Ew E w)).repr (DefiniteUnitaryGroup.pr B w ((f.j g').2 : Ad E ⊗[E] B)) j :=
    fun g' => (DivisionAlgebraAdeles.repr_localProj e w _ j).symm
  rw [a, a, component_embedding_eq_one_of_mem A f _ w h, component_embedding_eq_one_of_mem A f _ w h]
theorem rh_eq_of_ev_eq {y y' : AdelicRowVector E ι} (h : ∀ w ∈ S, ∀ j, DefiniteUnitaryGroup.ev w (y j).2 = DefiniteUnitaryGroup.ev w (y' j).2) : rh S y = rh S y' :=
  funext fun j => Prod.ext rfl (Finset.sum_congr rfl fun w hw => by rw [h w hw j])
theorem rh_ka_eq_rh_ka_one (g) : rh S (ka e hn hd f g) = rh S (ka e hn hd f 1) :=
  rh_eq_of_ev_eq fun w hw j => eval_coordinate_eq_eval_one_of_mem_places A e hn hd f g w hw j
theorem rh_ka_vecMul_Gm_eq (g) : rh S (ka e hn hd f g ᵥ* AdelicTraceGramMatrix A e hn hd) = rh S (ka e hn hd f 1 ᵥ* AdelicTraceGramMatrix A e hn hd) :=
  rh_eq_of_ev_eq fun w hw j => by
    simp only [vecMul, dotProduct, Prod.snd_sum, Prod.snd_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [eval_coordinate_eq_eval_one_of_mem_places A e hn hd f g w hw]
end S
end SimpleTraceFormula.GodementJacquetIntegrability
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP GA)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl Fv)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
namespace AdelicModulusComputation
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
theorem ev_repr (v : Pl E) (X : Ad E ⊗[E] B) (j : ι) :
    AutomorphicRepresentationsGL.ev v ((e.baseChange (Ad E)).repr X j) = (e.baseChange (Fv E v)).repr (DefiniteUnitaryGroup.pr B v X) j := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a b =>
    have : DefiniteUnitaryGroup.pr B v (a ⊗ₜ[E] b) = (a v : Fv E v) ⊗ₜ[E] b := rfl
    rw [this, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, Algebra.smul_def,
      map_mul]
    rfl
theorem fin_det (x : DivisionAlgebraAdelicUnits A) (v : Pl E) :
    AutomorphicRepresentationsGL.ev v ((AutomorphicRepresentationsGL.adelicDet (LocalHarmonicAnalysis.FlathNumberField.tG (LeftMulAdelicGL A e hn hd x))).2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) =
      Algebra.norm (Fv E v) (DefiniteUnitaryGroup.pr B v (x.2 : Ad E ⊗[E] B)) := by
  rw [Algebra.norm_eq_matrix_det (e.baseChange (Fv E v)), ← det_transpose]
  change AutomorphicRepresentationsGL.ev v (Matrix.det (((adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A x)).map (RingHom.snd _ _))) = _
  rw [RingHom.map_det]
  congr 1
  ext j l
  simp only [RingHom.mapMatrix_apply, map_apply, transpose_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Module.Basis.baseChange_apply]
  have h : (((adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A x)) j l).2 = (e.baseChange (Ad E)).repr ((x.2 : Ad E ⊗[E] B) * (1 ⊗ₜ e j)) l := rfl
  rw [RingHom.coe_snd, h, ev_repr, map_mul]
  rfl
theorem norm_placeConj₂ (i : A.I) (z : ℂ) : ‖cw A i z‖ = ‖z‖ := by
  unfold cw; split_ifs <;> simp
theorem inf_det (x : DivisionAlgebraAdelicUnits A) (w : CP E) :
    ‖((AutomorphicRepresentationsGL.adelicDet (LocalHarmonicAnalysis.FlathNumberField.tG (LeftMulAdelicGL A e hn hd x))).1.2 w : ℂ)‖ = ‖(x.1 (A.ix w)).val.det‖ ^ n := by
  rw [← norm_pow, ← SupercuspidalOrbitalVanishing.norm_mat, ← norm_placeConj₂ A (A.ix w) (Algebra.norm ℂ _),
    Algebra.norm_eq_matrix_det (bI A e hn hd (A.ix w)), ← det_transpose, RingHom.map_det]
  change ‖Matrix.det (((adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A x)).map (LocalHarmonicAnalysis.FlathNumberField.eC w))‖ = _
  congr 2
  ext j l
  simp only [RingHom.mapMatrix_apply, map_apply, transpose_apply, Algebra.leftMulMatrix_eq_repr_mul, bI_apply]
  rfl
end AdelicModulusComputation
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP GA)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl Fv)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
namespace AdelicModulusComputation
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
theorem ab_eq (x : DivisionAlgebraAdelicUnits A) : ab A e hn hd x = (∏ w : CP E, (‖(x.1 (A.ix w)).val.det‖ ^ n) ^ 2) *
    ∏ᶠ v : Pl E, ‖Algebra.norm (Fv E v) (DefiniteUnitaryGroup.pr B v (x.2 : Ad E ⊗[E] B))‖ := by
  change AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (LocalHarmonicAnalysis.FlathNumberField.tG (LeftMulAdelicGL A e hn hd x))) = _
  unfold AutomorphicRepresentationsGL.abI
  rw [Fintype.prod_empty, one_mul]
  simp only [inf_det, fin_det]
theorem ideleNorm_eq_prod₂ (t : AutomorphicRepresentationsGL.IdeleGroup₃ E) : AutomorphicRepresentationsGL.abI t = (∏ w : CP E, ‖(t.1.2 w : ℂ)‖ ^ 2) * ∏ᶠ v : Pl E, ‖AutomorphicRepresentationsGL.ev v (t.2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖ := by
  unfold AutomorphicRepresentationsGL.abI
  rw [Fintype.prod_empty, one_mul]
theorem norm_det_placeConj (i : A.I) (g : GL (Fin n) ℂ) : ‖(DivisionAlgebraAdeles.sw A i g).val.det‖ = ‖g.val.det‖ := by
  unfold DivisionAlgebraAdeles.sw; split_ifs
  · rfl
  · change ‖(g.val.map (starRingEnd ℂ)).det‖ = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp
theorem spl_norm {w : Pl E} (ψ : Spl B n w) (y : (LocalAlgebraAt B w)ˣ) :
    Algebra.norm (Fv E w) (y : LocalAlgebraAt B w) = (spl ψ y).val.det ^ n := by
  rw [← Algebra.norm_eq_of_algEquiv ψ, SupercuspidalOrbitalVanishing.norm_mat]; rfl
theorem spl_inj {w : Pl E} (ψ : Spl B n w) {y : (LocalAlgebraAt B w)ˣ} (h : spl ψ y = 1) : y = 1 :=
  Units.ext (ψ.injective (by
    have h' : ψ (y : LocalAlgebraAt B w) = 1 := congrArg Units.val h
    rw [Units.val_one, map_one]; exact h'))
variable {A} {S : Finset (Pl E)}
theorem modulus_eq_abs_det_pow (f : Fr A S) (g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) :
    ab A e hn hd (f.j g) = AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n := by
  have he : f.e (f.j g) = (g, 1) := f.e.apply_symm_apply _
  have hi := f.inf (f.j g)
  rw [he] at hi
  rw [ab_eq, ← AutomorphicRepresentationsGL.idelicNorm_pow, ideleNorm_eq_prod₂]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    have h1 : (g.1).2 w = DivisionAlgebraAdeles.sw A (A.ix w) ((f.j g).1 (A.ix w)) := by
      have := congrArg (fun a => a.2 w) hi
      simpa [DivisionAlgebraAdeles.archimedeanInclusion_eq] using this
    have h2 : (((AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n).1.2 w : ℂ) = ((g.1).2 w).val.det ^ n := by
      simp [AutomorphicRepresentationsGL.adelicDet]
    rw [h2, h1, norm_pow, norm_det_placeConj]
  · refine finprod_congr fun v => ?_
    have h2 : AutomorphicRepresentationsGL.ev v (((AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n).2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) = (cp v g.2.1).val.det ^ n := by
      simp only [AutomorphicRepresentationsGL.adelicDet, Prod.pow_snd, Units.val_pow_eq_pow_val, map_pow]
      congr 1
      exact RingHom.map_det _ _
    rw [h2]
    by_cases hv : v ∈ S
    · have h3 := f.ram (f.j g) ⟨v, hv⟩
      rw [he] at h3
      have h4 : (cp v g.2.1) = 1 := by
        have := g.2.2
        simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf] at this
        exact this v hv
      have h5 : DefiniteUnitaryGroup.pr B v ((f.j g).2 : Ad E ⊗[E] B) = 1 := (congrArg Units.val h3).symm
      rw [h4, h5]; simp
    · have h3 := f.fin (f.j g) v hv
      rw [he] at h3
      change ‖Algebra.norm (Fv E v) ((prB v (f.j g).2 : (LocalAlgebraAt B v)ˣ) : LocalAlgebraAt B v)‖ = _
      rw [spl_norm (f.ψ v hv), ← h3]
theorem ab_jS_eq_prod_nm (f : Fr A S) (x : ∀ w : S, (LocalAlgebraAt B w.1)ˣ) :
    ab A e hn hd (BoundedConductorFiniteness.jS f x) = ∏ w, BoundedConductorFiniteness.nm w.1 ((x w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) := by
  have he : f.e (BoundedConductorFiniteness.jS f x) = (1, x) := f.e.apply_symm_apply _
  have hi := f.inf (BoundedConductorFiniteness.jS f x)
  rw [he] at hi
  have h1 : (BoundedConductorFiniteness.jS f x).1 = 1 := (DivisionAlgebraAdeles.archimedeanGLEquiv A).injective (by rw [map_one]; exact hi.symm)
  have h2 : ∀ v ∉ S, DefiniteUnitaryGroup.pr B v ((BoundedConductorFiniteness.jS f x).2 : Ad E ⊗[E] B) = 1 := fun v hv => by
    have h3 := f.fin (BoundedConductorFiniteness.jS f x) v hv
    rw [he] at h3
    have : spl (f.ψ v hv) (prB v (BoundedConductorFiniteness.jS f x).2) = 1 := by rw [← h3]; exact map_one _
    exact congrArg Units.val (spl_inj _ this)
  have h3 : ∀ w : S, DefiniteUnitaryGroup.pr B w.1 ((BoundedConductorFiniteness.jS f x).2 : Ad E ⊗[E] B) = (x w : LocalAlgebraAt B w.1) := fun w => by
    have := f.ram (BoundedConductorFiniteness.jS f x) w
    rw [he] at this
    exact (congrArg Units.val this).symm
  rw [ab_eq, h1]
  simp only [Pi.one_apply, Units.val_one, det_one, norm_one, one_pow, Finset.prod_const_one, one_mul]
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ (fun v hv => by
    by_contra hc
    exact hv (by simp [h2 v hc]))]
  rw [← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun w _ => by rw [h3]; rfl
end AdelicModulusComputation
theorem modulusEqDetPow_holds : ModulusEqDetPow := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e hn hd _ _ _ f g => AdelicModulusComputation.modulus_eq_abs_det_pow e hn hd f g
theorem mods : ModulusRamifiedNorm := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e hn hd _ _ _ f x => AdelicModulusComputation.ab_jS_eq_prod_nm e hn hd f x
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP GA)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
namespace AdelicModulus
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
theorem continuous_toAdelicGL : Continuous (LocalHarmonicAnalysis.FlathNumberField.tG : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) → GA E ι) :=
  ((continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).prodMk
    (continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w))).prodMk (SymplecticTransfer.glMap_cont continuous_snd)
theorem u_cont : Continuous (u A) := by
  change Continuous fun x : DivisionAlgebraAdelicUnits A => ((fun i => ((x.1 i : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)),
    ((x.2 : (Ad E ⊗[E] B)ˣ) : Ad E ⊗[E] B))
  have h1 : ∀ i, Continuous fun x : DivisionAlgebraAdelicUnits A => x.1 i := fun i => (continuous_apply i).comp continuous_fst
  have h2 : Continuous fun x : DivisionAlgebraAdelicUnits A => x.2 := continuous_snd
  exact (continuous_pi fun i => Units.continuous_val.comp (h1 i)).prodMk (Units.continuous_val.comp h2)
theorem Lm_cont : Continuous fun z : AdelicDivisionAlgebra A => (adelicDivisionAlgebraCoordinates A e hn hd).Lm z := by
  refine continuous_matrix fun j l => ?_
  change Continuous fun z : AdelicDivisionAlgebra A => cf A e hn hd (z * rB A (e j)) l
  exact (continuous_apply l).comp ((continuous_adelicCoordinates₂ A e hn hd).comp (continuous_mul_const _))
theorem continuous_leftMulAdelicGL : Continuous (LeftMulAdelicGL A e hn hd) :=
  Units.continuous_iff.2 ⟨(Lm_cont A e hn hd).comp (u_cont A),
    (Lm_cont A e hn hd).comp ((u_cont A).comp continuous_inv)⟩
theorem ab_cont : Continuous (ab A e hn hd) :=
  RankinSelbergTheory.ad_cont.comp (continuous_toAdelicGL.comp (continuous_leftMulAdelicGL A e hn hd))
omit [IsTotallyComplex E] [FiniteDimensional E B] [Algebra.IsCentral E B] in
def RationalLeftMulMatrix (b : B) : Matrix ι ι E := Matrix.of fun j l => e.repr (b * e j) l
theorem leftMulMatrix_rational (b : B) : (adelicDivisionAlgebraCoordinates A e hn hd).Lm (rB A b) = (RationalLeftMulMatrix e b).map (LocalHarmonicAnalysis.FlathNumberField.φK E) := by
  refine Matrix.ext fun j l => ?_
  change cf A e hn hd (rB A b * rB A (e j)) l = _
  rw [← map_mul, cf_rB_eq_rv_repr]
  rfl
theorem ab_rat (ξ : Bˣ) : ab A e hn hd (rationalUnits A ξ) = 1 := by
  have hv : (LeftMulAdelicGL A e hn hd (rationalUnits A ξ)).val = (RationalLeftMulMatrix e (ξ : B)).map (LocalHarmonicAnalysis.FlathNumberField.φK E) := leftMulMatrix_rational A e hn hd _
  have hdet : (RationalLeftMulMatrix e (ξ : B)).det ≠ 0 := by
    intro h
    have h1 : IsUnit (LeftMulAdelicGL A e hn hd (rationalUnits A ξ)).val.det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)
    rw [hv, show (RationalLeftMulMatrix e (ξ : B)).map (LocalHarmonicAnalysis.FlathNumberField.φK E) = (LocalHarmonicAnalysis.FlathNumberField.φK E).mapMatrix (RationalLeftMulMatrix e (ξ : B)) from rfl,
      ← RingHom.map_det, h, map_zero] at h1
    exact not_isUnit_zero h1
  have hL : LeftMulAdelicGL A e hn hd (rationalUnits A ξ) =
      LocalHarmonicAnalysis.FlathNumberField.jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E ι (GeneralLinearGroup.mkOfDetNeZero (RationalLeftMulMatrix e (ξ : B)) hdet)) := by
    rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
    exact Units.ext hv
  change RankinSelbergTheory.ad (LocalHarmonicAnalysis.FlathNumberField.tG (LeftMulAdelicGL A e hn hd (rationalUnits A ξ))) = 1
  rw [hL, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self, RankinSelbergTheory.ad_rat]
theorem ab_two : ab A e hn hd (two A) ≠ 1 := by
  have h1 : ∀ w : CP E, ‖((two A).1 (A.ix w)).val.det‖ = 2 ^ n := fun w => by
    change ‖(Matrix.scalar (Fin n) (2 : ℂ)).det‖ = _
    simp [Matrix.scalar_apply, Matrix.det_diagonal]
  have h2 : ∀ v : Pl E, ‖Algebra.norm (AdelicSymplecticBasics.Fv E v) (DefiniteUnitaryGroup.pr B v ((two A).2 : Ad E ⊗[E] B))‖ = 1 := fun v => by
    change ‖Algebra.norm (AdelicSymplecticBasics.Fv E v) (DefiniteUnitaryGroup.pr B v (1 : Ad E ⊗[E] B))‖ = 1
    simp
  rw [AdelicModulusComputation.ab_eq]
  simp only [h1, h2, finprod_one, mul_one, Finset.prod_const]
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  have : Nonempty (CP E) := ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
  have hc : (1 : ℝ) < (((2 : ℝ) ^ n) ^ n) ^ 2 :=
    one_lt_pow₀ (one_lt_pow₀ (one_lt_pow₀ one_lt_two hn.ne') hn.ne') two_ne_zero
  exact (one_lt_pow₀ hc (Finset.card_pos.2 Finset.univ_nonempty).ne').ne' 
end AdelicModulus
theorem adelicModulusProperties_holds : AdelicModulusProperties := by
  intro n E _ _ _ B _ _ _ _ A S ι _ _ e hn hd _ _ _ _
  exact ⟨AdelicModulus.ab_cont A e hn hd, AdelicModulus.ab_rat A e hn hd, AdelicModulus.ab_two A e hn hd⟩
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField Topology Classical
open NumberField Filter
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct ideleToAdele)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum.EquidistributionTestFunctions
variable {K : Type} [Field K] [NumberField K]
theorem prod_le_pow_card_of_nonneg {α : Type} (s : Finset α) (f : α → ℝ) (R : ℝ) (h0 : ∀ u ∈ s, 0 ≤ f u)
    (h1 : ∀ u ∈ s, f u ≤ R) : ∏ u ∈ s, f u ≤ R ^ s.card := by
  calc ∏ u ∈ s, f u ≤ ∏ _u ∈ s, R := Finset.prod_le_prod₀ h0 h1
    _ = _ := by simp
theorem prod_le_fac {α : Type} (s : Finset α) (f : α → ℝ) {R : ℝ} (hR : 1 ≤ R) (h0 : ∀ u ∈ s, 0 ≤ f u)
    (h1 : ∀ u ∈ s, f u ≤ R) {w : α} (hw : w ∈ s) : ∏ u ∈ s, f u ≤ f w * R ^ s.card := by
  rw [← Finset.mul_prod_erase s f hw]
  refine mul_le_mul_of_nonneg_left ?_ (h0 w hw)
  calc ∏ u ∈ s.erase w, f u ≤ R ^ (s.erase w).card :=
        prod_le_pow_card_of_nonneg _ _ _ (fun u hu => h0 u (Finset.mem_of_mem_erase hu)) fun u hu => h1 u (Finset.mem_of_mem_erase hu)
    _ ≤ R ^ s.card := pow_le_pow_right₀ hR (Finset.card_le_card (Finset.erase_subset _ _))
theorem finiteIdeleNorm_le_norm_eval {a : (FiniteAdeles₄ K)ˣ} (h : a.val ∈ IntegralFiniteAdeles₃ K) (v : AdelicSymplecticBasics.Pl K) : abF a ≤ ‖ev v a.val‖ := by
  classical
  have hs : Function.mulSupport (fun v => ‖ev v a.val‖) ⊆ ((insert v (finite_mulSupport_norm_ev a).toFinset : Finset _) : Set _) := by
    intro u hu
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr hu
  unfold abF
  rw [finprod_eq_prod_of_mulSupport_subset _ hs]
  have := prod_le_fac (insert v (finite_mulSupport_norm_ev a).toFinset) (fun v => ‖ev v a.val‖) le_rfl
    (fun _ _ => norm_nonneg _) (fun u _ => h u) (Finset.mem_insert_self v _)
  simpa using this
theorem finiteIdeleNorm_le_one₂ {a : (FiniteAdeles₄ K)ˣ} (h : a.val ∈ IntegralFiniteAdeles₃ K) : abF a ≤ 1 := by
  classical
  unfold abF
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := (finite_mulSupport_norm_ev a).toFinset) (by simp)]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun u _ => h u
def nU (N : ℕ) (h : 0 < N) : (FiniteAdeles₄ K)ˣ :=
  Units.map (algebraMap K (FiniteAdeles₄ K)).toMonoidHom (Units.mk0 (N : K) (by exact_mod_cast h.ne'))
theorem natUnit_val (N : ℕ) (h : 0 < N) : (nU (K := K) N h).val = (N : FiniteAdeles₄ K) := by
  simp [nU]
theorem nat_mem (N : ℕ) : (N : FiniteAdeles₄ K) ∈ IntegralFiniteAdeles₃ K := natCast_mem _ _
variable [IsTotallyComplex K]
theorem ideleAbs_eq_prod_norm_sq_mul_finite (x : IdeleGroup₃ K) : abI x = (∏ w, ‖(x.1.2 w : ℂ)‖ ^ 2) * abF x.2 := by
  rw [ideleNorm_eq_prod, Fintype.prod_empty, one_mul]
theorem inv_cpt {Q : Set (AdeleRingProduct K)} (hQ : IsCompact Q) {c : ℝ} (hc : 0 < c) :
    ∃ Δ : Set (AdeleRingProduct K), IsCompact Δ ∧ ∀ a : IdeleGroup₃ K, ideleToAdele a ∈ Q → c ≤ abI a → ideleToAdele a⁻¹ ∈ Δ := by
  obtain ⟨R, hR⟩ := ((hQ.image (continuous_snd.comp continuous_fst :
    Continuous fun x : AdeleRingProduct K => x.1.2)).isBounded).exists_norm_le
  obtain ⟨N, N0, hN⟩ := RankinSelbergTheory.den_cpt (hQ.image (continuous_snd : Continuous fun x : AdeleRingProduct K => x.2))
  set R1 := max R 1 with hR1
  have R1a : 1 ≤ R1 := le_max_right _ _
  set r := Fintype.card (CP K)
  have hab : 0 < abF (nU (K := K) N N0) := finiteIdeleNorm_pos₂ _
  set c1 := c * abF (nU (K := K) N N0) / (R1 ^ 2) ^ r with hc1
  have c1p : 0 < c1 := by positivity
  have key : ∀ a : IdeleGroup₃ K, ideleToAdele a ∈ Q → c ≤ abI a →
      (∀ w, c1 ≤ ‖(a.1.2 w : ℂ)‖ ^ 2) ∧ ∀ v, c1 ≤ ‖ev v (nU (K := K) N N0 * a.2).val‖ ∧
        (nU (K := K) N N0 * a.2).val ∈ IntegralFiniteAdeles₃ K := by
    intro a ha hca
    have hb : ∀ w, ‖(a.1.2 w : ℂ)‖ ≤ R1 := fun w =>
      (norm_le_pi_norm (fun w => (a.1.2 w : ℂ)) w).trans ((hR _ ⟨_, ha, rfl⟩).trans (le_max_left _ _))
    have hO : (nU (K := K) N N0 * a.2).val ∈ IntegralFiniteAdeles₃ K := by
      rw [Units.val_mul, natUnit_val]; exact hN _ ⟨_, ha, rfl⟩
    have hm : abF (nU (K := K) N N0 * a.2) = abF (nU (K := K) N N0) * abF a.2 := finiteIdelicNorm_mul _ _
    have h1 := finiteIdeleNorm_le_one₂ hO
    have hb2 : ∀ w, ‖(a.1.2 w : ℂ)‖ ^ 2 ≤ R1 ^ 2 := fun w => pow_le_pow_left₀ (norm_nonneg _) (hb w) 2
    have hpos : 0 < abF a.2 := finiteIdeleNorm_pos₂ _
    have hP : 0 < (R1 ^ 2) ^ r := by positivity
    rw [ideleAbs_eq_prod_norm_sq_mul_finite] at hca
    refine ⟨fun w => ?_, fun v => ⟨?_, hO⟩⟩
    · have h2 := prod_le_fac Finset.univ (fun w => ‖(a.1.2 w : ℂ)‖ ^ 2) (R := R1 ^ 2) (one_le_pow₀ R1a)
        (fun _ _ => by positivity) (fun u _ => hb2 u) (Finset.mem_univ w)
      rw [Finset.card_univ] at h2
      rw [hc1, div_le_iff₀ hP]
      have h3 : c * abF (nU (K := K) N N0) ≤
          (∏ w, ‖(a.1.2 w : ℂ)‖ ^ 2) * (abF a.2 * abF (nU (K := K) N N0)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hca hab.le
      have h4 : abF a.2 * abF (nU (K := K) N N0) ≤ 1 := by rw [mul_comm, ← hm]; exact h1
      refine h3.trans ((mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => by positivity) h4).trans h2)
    · refine le_trans ?_ (finiteIdeleNorm_le_norm_eval hO v)
      rw [hm, hc1, div_le_iff₀ hP]
      have h2 : ∏ w, ‖(a.1.2 w : ℂ)‖ ^ 2 ≤ (R1 ^ 2) ^ r := by
        have := prod_le_pow_card_of_nonneg Finset.univ (fun w => ‖(a.1.2 w : ℂ)‖ ^ 2) (R1 ^ 2) (fun _ _ => by positivity) fun u _ => hb2 u
        simpa [Finset.card_univ] using this
      have h3 : c ≤ (R1 ^ 2) ^ r * abF a.2 := hca.trans (mul_le_mul_of_nonneg_right h2 hpos.le)
      calc c * abF (nU (K := K) N N0) ≤ (R1 ^ 2) ^ r * abF a.2 * abF (nU (K := K) N N0) :=
            mul_le_mul_of_nonneg_right h3 hab.le
        _ = _ := by ring
  have hT : {v : AdelicSymplecticBasics.Pl K | SymplecticTransfer.qv v ≤ 1 / c1}.Finite := by
    have := (SymplecticTransfer.tendsto_residueCard_cofinite_atTop (F := K)).eventually (eventually_gt_atTop (1 / c1))
    rw [Filter.eventually_cofinite] at this
    exact this.subset fun v hv => not_lt.2 hv
  have hU : {x : FiniteAdeles₄ K | ∀ v ∈ hT.toFinset, ‖ev v x‖ < c1} ∈ 𝓝 (0 : FiniteAdeles₄ K) := by
    have h : ∀ v ∈ hT.toFinset, {x : FiniteAdeles₄ K | ‖ev v x‖ < c1} ∈ 𝓝 (0 : FiniteAdeles₄ K) := fun v _ =>
      ((continuous_norm.comp (ev_cont v)).isOpen_preimage _ isOpen_Iio).mem_nhds (by simpa using c1p)
    have h2 := (Filter.biInter_finset_mem hT.toFinset).2 h
    convert h2 using 1
    ext x; simp
  obtain ⟨M, M0, hM⟩ := RankinSelbergTheory.D.small hU
  have hM1 := hM 1 (one_mem _)
  rw [mul_one] at hM1
  refine ⟨Metric.closedBall 0 (1 / c1 + 1) ×ˢ {y | (M : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K},
    (isCompact_closedBall _ _).prod (RankinSelbergTheory.isCompact_finiteAdele_level M0), fun a ha hca => ?_⟩
  obtain ⟨k1, k2⟩ := key a ha hca
  constructor
  · rw [mem_closedBall_zero_iff, Prod.norm_def]
    have hρ : 0 ≤ 1 / c1 + 1 := by positivity
    refine max_le ((pi_norm_le_iff_of_nonneg hρ).2 fun w => isEmptyElim w)
      ((pi_norm_le_iff_of_nonneg hρ).2 fun w => ?_)
    have h1 : ‖(ideleToAdele a⁻¹).1.2 w‖ = ‖(a.1.2 w : ℂ)‖⁻¹ := by
      change ‖(((a.1.2 w)⁻¹ : ℂˣ) : ℂ)‖ = _
      simp
    rw [h1]
    have h2 := k1 w
    have tp : 0 < ‖(a.1.2 w : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
    set t := ‖(a.1.2 w : ℂ)‖
    have h3 : (t⁻¹) ^ 2 ≤ 1 / c1 := by
      rw [inv_pow, one_div]; exact inv_anti₀ c1p h2
    have h4 : 0 < t⁻¹ := inv_pos.2 tp
    nlinarith
  · intro v
    set b := nU (K := K) N N0 * a.2 with hb
    have hinv : (a.2⁻¹ : (FiniteAdeles₄ K)ˣ) = b⁻¹ * nU (K := K) N N0 := by rw [hb]; group
    have hclaim : ‖ev v (M : FiniteAdeles₄ K)‖ ≤ ‖ev v b.val‖ := by
      by_cases h1 : ‖ev v b.val‖ < 1
      · have h2 := (SymplecticTransfer.norm_lt_one_iff _).1 h1
        have h3 : SymplecticTransfer.qv v ≤ 1 / c1 := by
          have h4 := (k2 v).1.trans h2
          rw [le_inv_comm₀ c1p (SymplecticTransfer.residueCard_pos₃ v)] at h4
          simpa using h4
        exact (hM1 v (hT.mem_toFinset.2 h3)).le.trans (k2 v).1
      · exact (nat_mem M v).trans (not_lt.1 h1)
    have e1 : (M : FiniteAdeles₄ K) * (ideleToAdele a⁻¹).2 = (M : FiniteAdeles₄ K) * ((b⁻¹ : (FiniteAdeles₄ K)ˣ)).val * (N : FiniteAdeles₄ K) := by
      change (M : FiniteAdeles₄ K) * ((a.2⁻¹ : (FiniteAdeles₄ K)ˣ)).val = _
      rw [hinv, Units.val_mul, natUnit_val, mul_assoc]
    rw [e1, map_mul, map_mul, norm_mul, norm_mul]
    have h5 := nrm_mul_inv b v
    have h6 : ‖ev v ((b⁻¹ : (FiniteAdeles₄ K)ˣ)).val‖ = ‖ev v b.val‖⁻¹ := eq_inv_of_mul_eq_one_right h5
    have bp : 0 < ‖ev v b.val‖ := lt_of_lt_of_le c1p (k2 v).1
    rw [h6]
    calc ‖ev v (M : FiniteAdeles₄ K)‖ * ‖ev v b.val‖⁻¹ * ‖ev v (N : FiniteAdeles₄ K)‖ ≤ 1 * 1 :=
          mul_le_mul ((mul_inv_le_iff₀ bp).2 (by simpa using hclaim)) (nat_mem N v) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
end SimpleTraceFormula.DivisionAlgebraPoissonSum.EquidistributionTestFunctions
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP GA)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct ideleToAdele)
open AutomorphyLiftingStatement (Ad)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum.EquidistributionTestFunctions
theorem Lm_dec {R M ι : Type} [CommRing R] [Ring M] [Fintype ι] [DecidableEq ι] (K : RingCoordinates₂ R M ι) (x : M) :
    K.Lm x = ∑ j, K.c x j • K.Lm (K.β j) := by
  ext k l
  have h : x * K.β k = ∑ j, K.sc (K.c x j) * (K.β j * K.β k) := by
    conv_lhs => rw [K.dec x]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [Matrix.sum_apply]
  simp only [RingCoordinates₂.Lm, Matrix.of_apply, Matrix.smul_apply]
  rw [h, K.c_sum_sc]
  simp [Finset.sum_apply]
theorem units_cpt {R : Type} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {P : Set R}
    (hP : IsCompact P) : IsCompact {g : Rˣ | g.val ∈ P ∧ (g⁻¹ : Rˣ).val ∈ P} := by
  have h := (Units.isClosedEmbedding_embedProduct (α := R)).isCompact_preimage
    (hP.prod (hP.image MulOpposite.continuous_op))
  convert h using 1
  ext g
  simp [Units.embedProduct]
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B]
theorem sc_cont : Continuous (sc A) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
  · change Continuous fun a : AdeleRingProduct E => Matrix.scalar (Fin n) (cw A i (a.1.2 (DivisionAlgebraAdeles.wI A i)))
    have h : Continuous fun a : AdeleRingProduct E => cw A i (a.1.2 (DivisionAlgebraAdeles.wI A i)) :=
      (continuous_placeConj A i).comp ((continuous_apply _).comp (continuous_snd.comp continuous_fst))
    simp only [Matrix.scalar_apply]
    exact (continuous_pi fun _ => h).matrix_diagonal
  · change Continuous fun a : AdeleRingProduct E => algebraMap (Ad E) (Ad E ⊗[E] B) a.2
    simp only [Algebra.algebraMap_eq_smul_one]
    exact Continuous.smul (f := fun a : AdeleRingProduct E => (a.2 : Ad E)) (g := fun _ => (1 : Ad E ⊗[E] B)) continuous_snd continuous_const
def dc (c : RankinSelbergTheory.AdelicRowVector E ι) : AdelicDivisionAlgebra A := ∑ j, sc A (c j) * rB A (e j)
theorem continuous_dc₂ : Continuous (dc A e) :=
  continuous_finsetSum _ fun j _ => ((sc_cont A).comp (continuous_apply j)).mul continuous_const
variable (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
theorem dc_cf_eq_self (x : AdelicDivisionAlgebra A) : dc A e (cf A e hn hd x) = x := (eq_sum_sc_cf_mul_rB A e hn hd x).symm
def mt (y : RankinSelbergTheory.AdelicRowVector E ι) : Matrix ι ι (AdeleRingProduct E) := ∑ j, y j • (adelicDivisionAlgebraCoordinates A e hn hd).Lm (rB A (e j))
theorem continuous_leftMulMatrix_of_coords : Continuous (mt A e hn hd) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
theorem leftMulMatrix_eq_of_coords (x : AdelicDivisionAlgebra A) : (adelicDivisionAlgebraCoordinates A e hn hd).Lm x = mt A e hn hd (cf A e hn hd x) := Lm_dec _ x
def dI (x : DivisionAlgebraAdelicUnits A) : AutomorphicRepresentationsGL.IdeleGroup₃ E := AutomorphicRepresentationsGL.adelicDet (LocalHarmonicAnalysis.FlathNumberField.tG (LeftMulAdelicGL A e hn hd x))
theorem vI_dI_eq_det (x : DivisionAlgebraAdelicUnits A) : ideleToAdele (dI A e hn hd x) = (mt A e hn hd (cf A e hn hd (u A x))).det := by
  have h := LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA (LocalHarmonicAnalysis.FlathNumberField.tG (LeftMulAdelicGL A e hn hd x))
  rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self] at h
  rw [dI, ← h, ← leftMulMatrix_eq_of_coords]; rfl
theorem modulus_eq_ideleAbs_det (x : DivisionAlgebraAdelicUnits A) : ab A e hn hd x = AutomorphicRepresentationsGL.abI (dI A e hn hd x) := rfl
theorem coords_inv_eq_smul_vecMul_adjugate (x : DivisionAlgebraAdelicUnits A) : cf A e hn hd (u A x⁻¹) = ideleToAdele (dI A e hn hd x)⁻¹ •
    (cf A e hn hd 1 ᵥ* (mt A e hn hd (cf A e hn hd (u A x))).adjugate) := by
  set L := LeftMulAdelicGL A e hn hd x with hL
  have h1 : L.val = mt A e hn hd (cf A e hn hd (u A x)) := leftMulMatrix_eq_of_coords A e hn hd _
  have h2 : (L⁻¹ : GL ι (AdeleRingProduct E)).val = (adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A x⁻¹) := rfl
  have h3 : ideleToAdele (dI A e hn hd x)⁻¹ * L.val.det = 1 := by
    rw [h1, ← vI_dI_eq_det, ← map_mul, inv_mul_cancel, map_one]
  have h4 : ideleToAdele (dI A e hn hd x)⁻¹ • L.val.adjugate = (L⁻¹ : GL ι (AdeleRingProduct E)).val := by
    have h5 : L.val.adjugate * L.val = L.val.det • 1 := Matrix.adjugate_mul _
    have h6 : L.val * (L⁻¹ : GL ι (AdeleRingProduct E)).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc ideleToAdele (dI A e hn hd x)⁻¹ • L.val.adjugate
        = ideleToAdele (dI A e hn hd x)⁻¹ • (L.val.adjugate * (L.val * (L⁻¹ : GL ι (AdeleRingProduct E)).val)) := by rw [h6, mul_one]
      _ = (L⁻¹ : GL ι (AdeleRingProduct E)).val := by
        rw [← mul_assoc, h5, smul_mul_assoc, one_mul, smul_smul, h3, one_smul]
  have h7 := (adelicDivisionAlgebraCoordinates A e hn hd).c_mul_left (u A x⁻¹) 1
  rw [mul_one] at h7
  change cf A e hn hd (u A x⁻¹) = cf A e hn hd 1 ᵥ* (adelicDivisionAlgebraCoordinates A e hn hd).Lm (u A x⁻¹) at h7
  rw [h7, ← h2, ← h4, h1, Matrix.vecMul_smul]
theorem cpt {Q : Set (RankinSelbergTheory.AdelicRowVector E ι)} (hQ : IsCompact Q) {c : ℝ} (hc : 0 < c) :
    ∃ C : Set (DivisionAlgebraAdelicUnits A), IsCompact C ∧ ∀ x : DivisionAlgebraAdelicUnits A, cf A e hn hd (u A x) ∈ Q → c ≤ ab A e hn hd x → x ∈ C := by
  have hdet : Continuous fun y : RankinSelbergTheory.AdelicRowVector E ι => (mt A e hn hd y).det := (continuous_leftMulMatrix_of_coords A e hn hd).matrix_det
  obtain ⟨Δ, hΔ, h⟩ := inv_cpt (hQ.image hdet) hc
  have hΨ : Continuous fun p : AdeleRingProduct E × RankinSelbergTheory.AdelicRowVector E ι =>
      p.1 • (cf A e hn hd 1 ᵥ* (mt A e hn hd p.2).adjugate) :=
    continuous_fst.smul (continuous_const.matrix_vecMul
      ((continuous_leftMulMatrix_of_coords A e hn hd).comp continuous_snd).matrix_adjugate)
  set Q' := (fun p : AdeleRingProduct E × RankinSelbergTheory.AdelicRowVector E ι => p.1 • (cf A e hn hd 1 ᵥ* (mt A e hn hd p.2).adjugate)) '' (Δ ×ˢ Q)
  have hQ' : IsCompact Q' := (hΔ.prod hQ).image hΨ
  set P : Set (AdelicDivisionAlgebra A) := dc A e '' Q ∪ dc A e '' Q'
  have hP : IsCompact P := (hQ.image (continuous_dc₂ A e)).union (hQ'.image (continuous_dc₂ A e))
  have hP1 : ∀ i, IsCompact ((fun p : AdelicDivisionAlgebra A => p.1 i) '' P) := fun i =>
    hP.image ((continuous_apply i).comp continuous_fst)
  have hP2 : IsCompact ((fun p : AdelicDivisionAlgebra A => p.2) '' P) := hP.image continuous_snd
  refine ⟨(Set.pi Set.univ fun i => {g : GL (Fin n) ℂ | g.val ∈ (fun p : AdelicDivisionAlgebra A => p.1 i) '' P ∧
      (g⁻¹ : GL (Fin n) ℂ).val ∈ (fun p : AdelicDivisionAlgebra A => p.1 i) '' P}) ×ˢ
      {g : FiniteAdelicUnits₂ E B | g.val ∈ (fun p : AdelicDivisionAlgebra A => p.2) '' P ∧ (g⁻¹ : FiniteAdelicUnits₂ E B).val ∈ (fun p : AdelicDivisionAlgebra A => p.2) '' P},
    (isCompact_univ_pi fun i => units_cpt (hP1 i)).prod (units_cpt hP2), fun x hx hab => ?_⟩
  have m1 : u A x ∈ P := Or.inl ⟨_, hx, dc_cf_eq_self A e hn hd _⟩
  have m2 : u A x⁻¹ ∈ P := by
    refine Or.inr ⟨_, ⟨(ideleToAdele (dI A e hn hd x)⁻¹, cf A e hn hd (u A x)), ⟨?_, hx⟩, (coords_inv_eq_smul_vecMul_adjugate A e hn hd x).symm⟩,
      dc_cf_eq_self A e hn hd _⟩
    exact h _ ⟨_, hx, (vI_dI_eq_det A e hn hd x).symm⟩ hab
  exact ⟨fun i _ => ⟨⟨_, m1, rfl⟩, ⟨_, m2, rfl⟩⟩, ⟨_, m1, rfl⟩, ⟨_, m2, rfl⟩⟩
end SimpleTraceFormula.DivisionAlgebraPoissonSum.EquidistributionTestFunctions
end
end
section
open scoped NumberField TensorProduct Topology Classical ENNReal
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA scA aI)
open AutomorphyLiftingStatement (Ad)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt)
open RankinSelbergTheory
open LocalHarmonicAnalysis.FlathNumberField (tG jG adelicMatrixHom₂ ideleToAdele)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GodementJacquetIntegrability
open SimpleTraceFormula.DivisionAlgebraPoissonSum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
theorem est [Nonempty ι] {T : Set (GA E ι)} (hT : IsCompact T) {N : ℕ} (N0 : 0 < N) {r K : ℝ} (hr : nd E ι < r)
    (hK : r ≤ K) : ∃ κ > (0 : ℝ), ∀ (F : Bˣ × ℤ → ℝ≥0∞) (w : ℤ → ℝ≥0∞),
      (∀ ξ k, F (ξ, k) ≠ 0 → ∃ t ∈ T, Lev N (act (rv (e.repr ξ.val)) (scA (aI (k * τ₂)) * t)) ∧
        F (ξ, k) ≤ w k * ENNReal.ofReal ((1 + ‖inf (act (rv (e.repr ξ.val)) (scA (aI (k * τ₂)) * t))‖) ^ (-K))) →
      ∑' p, F p ≤ ∑' k, w k * ENNReal.ofReal (κ * bk τ₂ r K k) := by
  obtain ⟨c₀, M₀, c1, M0, h⟩ := act_bd hT.inv
  have c0 : 0 < c₀ := one_pos.trans_le c1
  obtain ⟨κ, κ0, hs⟩ := sum_bd (E := E) (ι := ι) hr hK (inv_pos.2 c0) τ₂_pos (Nat.mul_pos N0 M0)
  refine ⟨κ, κ0, fun F w hF => hs (fun ξ : Bˣ => ⇑(e.repr ξ.val)) (fun a b h => ?_) (fun ξ h => ?_) F w fun ξ k => ?_⟩
  · exact Units.ext (e.repr.injective (DFunLike.coe_injective h))
  · have : e.repr ξ.val = 0 := DFunLike.coe_injective h
    exact ξ.ne_zero (e.repr.map_eq_zero_iff.1 this)
  by_cases h0 : F (ξ, k) = 0
  · rw [h0]; exact zero_le
  obtain ⟨t, ht, hl, hb⟩ := hF ξ k h0
  refine hb.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
  set y := act (rv (e.repr ξ.val)) (scA (aI (k * τ₂)) * t) with hy
  obtain ⟨h1, h2⟩ := h t⁻¹ (Set.inv_mem_inv.2 ht) y
  have e1 : act y t⁻¹ = ideleToAdele (aI (k * τ₂) : AutomorphicRepresentationsGL.IdeleGroup₃ E) • rv (e.repr ξ.val) := by
    rw [hy, ← act_mul, mul_inv_cancel_right, act_scalarIdele]
  rw [e1] at h1 h2
  have lev := (lev_a _ _ _).1 (h2 N hl)
  rw [inf_a, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  unfold Tm
  rw [if_pos lev]
  have K0 : 0 ≤ K := zero_le_nd.trans (hr.le.trans hK)
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 K0)
  have : c₀⁻¹ * Real.exp (k * τ₂) * ‖inf (rv (e.repr ξ.val))‖ ≤ ‖inf y‖ := by
    rw [mul_assoc, inv_mul_le_iff₀ c0]; exact h1
  linarith
def γp (p : Bˣ × ℤ) : DivisionAlgebraAdelicUnits A := rationalUnits A p.1 * two A ^ p.2
theorem γ_mem (p : Bˣ × ℤ) : γp A p ∈ RationalUnitsLattice A :=
  mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _))
def γe (hu : ∀ g, g ∈ RationalUnitsLattice A ↔ ∃! p : Bˣ × ℤ, g = rationalUnits A p.1 * two A ^ p.2) : Bˣ × ℤ ≃ RationalUnitsLattice A :=
  Equiv.ofBijective (fun p => ⟨γp A p, γ_mem A p⟩) ⟨fun a b h =>
    ((hu _).1 (γ_mem A a)).unique rfl (congrArg Subtype.val h), fun g => by
      obtain ⟨p, hp, -⟩ := (hu g.1).1 g.2
      exact ⟨p, Subtype.ext hp.symm⟩⟩
section fin
variable {S : Finset (AdelicSymplecticBasics.Pl E)} (f : Fr A S) [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] [LG (ArchimedeanGL₄ E n)] [LG (FiniteAdelicGLAwayFrom₂ n S)]
  [∀ w : S, LG (LocalAlgebraAt B w.1)ˣ]
def TensorIndicatorFunction (F : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℝ≥0∞) (W : Set (∀ w : S, (LocalAlgebraAt B w.1)ˣ)) (z : DivisionAlgebraAdelicUnits A) : ℝ≥0∞ :=
  F (f.e z).1 * W.indicator 1 (f.e z).2
theorem fin_of (hu : ∀ g, g ∈ RationalUnitsLattice A ↔ ∃! p : Bˣ × ℤ, g = rationalUnits A p.1 * two A ^ p.2)
    (hD : ∃ D : Set (DivisionAlgebraAdelicUnits A), MeasurableSet D ∧ (∃ Q, IsCompact Q ∧ D ⊆ Q) ∧ ∀ μ, IsFundamentalDomain (RationalUnitsLattice A) D μ)
    (h1 : ∀ μ : Measure (DivisionAlgebraAdelicUnits A), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ)
    (h2 : ∀ (w : S) (μ : Measure (LocalAlgebraAt B w.1)ˣ), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ)
    (m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)) [IsTwoSidedHaarMeasure m₀] (F : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℝ≥0∞) (hF : Measurable F)
    {W : Set (∀ w : S, (LocalAlgebraAt B w.1)ˣ)} (hW : IsCompact W) (hW1 : W ∈ 𝓝 1) (φ : RationalUnitsLattice A ≃ RationalUnitsLattice A)
    (hb : ∀ Q : Set (DivisionAlgebraAdelicUnits A), IsCompact Q → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x ∈ Q,
      ∑' p, TensorIndicatorFunction A f F W ((φ (γe A hu p) : DivisionAlgebraAdelicUnits A) * x) ≤ C) : ∫⁻ g, F g ∂m₀ < ⊤ := by
  obtain ⟨D, -, ⟨Q, hQ, hDQ⟩, hDf⟩ := hD
  have : IsTwoSidedHaarMeasure (Measure.haar : Measure (DivisionAlgebraAdelicUnits A)) := h1 _ inferInstance
  have : ∀ w : S, IsTwoSidedHaarMeasure (Measure.haar : Measure (LocalAlgebraAt B w.1)ˣ) := fun w => h2 w _ inferInstance
  have hWm : MeasurableSet W := hW.measurableSet
  set m' : Measure (∀ w : S, (LocalAlgebraAt B w.1)ˣ) := Measure.pi fun w => Measure.haar with hm'
  have hWp : m' W ≠ 0 := (Measure.measure_pos_of_mem_nhds m' hW1).ne'
  refine GodementJacquetIntegrability.of_ext f.e Measure.haar m₀ m' F hF hWm hWp ?_
  obtain ⟨C, hC, hc⟩ := hb Q hQ
  have hm : Measurable (TensorIndicatorFunction A f F W) :=
    (hF.comp (measurable_fst.comp f.e.continuous.measurable)).mul
      ((measurable_one.indicator hWm).comp (measurable_snd.comp f.e.continuous.measurable))
  refine GodementJacquetIntegrability.unfold Measure.haar (hDf _) hQ hDQ (TensorIndicatorFunction A f F W) hm C hC fun x hx => ?_
  have := ((γe A hu).trans φ).tsum_eq (fun γ : RationalUnitsLattice A => TensorIndicatorFunction A f F W ((γ : DivisionAlgebraAdelicUnits A) * x))
  rw [← this]
  exact hc x hx
end fin
end SimpleTraceFormula.GodementJacquetIntegrability
end
end
section
open scoped NumberField TensorProduct Topology Classical ENNReal
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA scA aI)
open AutomorphyLiftingStatement (Ad)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt)
open RankinSelbergTheory
open LocalHarmonicAnalysis.FlathNumberField (tG jG adelicMatrixHom₂ ideleToAdele)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GodementJacquetIntegrability
open SimpleTraceFormula.DivisionAlgebraPoissonSum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
  {S : Finset (AdelicSymplecticBasics.Pl E)} (f : Fr A S) [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] [LG (ArchimedeanGL₄ E n)] [LG (FiniteAdelicGLAwayFrom₂ n S)]
  [∀ w : S, LG (LocalAlgebraAt B w.1)ˣ]
structure Dat (A : Arch n (E := E) B) (S : Finset (AdelicSymplecticBasics.Pl E)) [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)]
    [∀ w : S, LG (LocalAlgebraAt B w.1)ˣ] : Prop where
  hu : ∀ g, g ∈ RationalUnitsLattice A ↔ ∃! p : Bˣ × ℤ, g = rationalUnits A p.1 * two A ^ p.2
  hD : ∃ D : Set (DivisionAlgebraAdelicUnits A), MeasurableSet D ∧ (∃ Q, IsCompact Q ∧ D ⊆ Q) ∧ ∀ μ, IsFundamentalDomain (RationalUnitsLattice A) D μ
  h1 : ∀ μ : Measure (DivisionAlgebraAdelicUnits A), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ
  h2 : ∀ (w : S) (μ : Measure (LocalAlgebraAt B w.1)ˣ), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ
theorem j_cont : Continuous f.j := f.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
theorem continuous_inclusionAtS : Continuous (BoundedConductorFiniteness.jS f) := f.e.symm.continuous.comp (continuous_const.prodMk continuous_id)
theorem j_eq (z : DivisionAlgebraAdelicUnits A) : f.j (f.e z).1 * BoundedConductorFiniteness.jS f (f.e z).2 = z := by
  apply f.e.injective
  rw [map_mul]
  show f.e (f.e.symm _) * f.e (f.e.symm _) = _
  rw [f.e.apply_symm_apply, f.e.apply_symm_apply]
  simp
theorem continuous_frameCoords : Continuous (ka e hn hd f) := (continuous_adelicCoordinates₂ A e hn hd).comp ((continuous_unitsToAdelicAlgebra A).comp (j_cont A f))
theorem cpt_bd {X : Type} [TopologicalSpace X] {Q : Set X} (hQ : IsCompact Q) {g : X → ℝ} (hg : Continuous g)
    (h0 : ∀ x, 0 < g x) : ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∀ x ∈ Q, b₁ ≤ g x ∧ g x ≤ b₂ := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 1, one_pos, by simp⟩
  obtain ⟨a, -, hmin⟩ := hQ.exists_isMinOn hne hg.continuousOn
  obtain ⟨b, -, hmax⟩ := hQ.exists_isMaxOn hne hg.continuousOn
  exact ⟨g a, h0 a, g b, h0 b, fun x hx => ⟨hmin hx, hmax hx⟩⟩
theorem lev_of {y ρ : AdelicRowVector E ι} (h : rh S y = ρ) {N M : ℕ} (hρ : Lev M ρ) (hl : Lev N (zeroAtPlaces₂ S y)) : Lev (N * M) y := by
  rw [zS_eq_sub_rh, h] at hl
  have : y = (y - ρ) + ρ := by abel
  rw [this]
  exact (hl.mul M).add (mul_comm M N ▸ hρ.mul N)
theorem base_meas {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] {Y : G → AdelicRowVector E ι} (hY : Continuous Y)
    {ρ : AdelicRowVector E ι} (hρ : ∀ g, rh S (Y g) = ρ) (K : ℝ) (N : ℕ) :
    Measurable fun g => (1 + ‖inf (Y g)‖) ^ (-K) * (if Lev N (zeroAtPlaces₂ S (Y g)) then (1 : ℝ) else 0) := by
  have c1 : Continuous fun g => (1 + ‖inf (Y g)‖) ^ (-K) :=
    (continuous_const.add (inf_cont.norm.comp hY)).rpow_const fun g => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)))
  have hU : MeasurableSet {g | Lev N (zeroAtPlaces₂ S (Y g))} := by
    have : {g | Lev N (zeroAtPlaces₂ S (Y g))} = (fun g => Y g - ρ) ⁻¹' {x | Lev N x} := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_preimage, zS_eq_sub_rh, hρ]
    rw [this]
    exact ((lev_open N).preimage (hY.sub continuous_const)).measurableSet
  exact c1.measurable.mul (Measurable.ite hU measurable_const measurable_const)
theorem int_of {G : Type} [MeasurableSpace G] {m : Measure G} {h : G → ℝ} (hf : Measurable h) (h0 : ∀ g, 0 ≤ h g)
    (hl : ∫⁻ g, ENNReal.ofReal (h g) ∂m < ⊤) : Integrable h m :=
  ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).2 hl⟩
theorem ex_W : ∃ W : Set (∀ w : S, (LocalAlgebraAt B w.1)ˣ), IsCompact W ∧ W ∈ 𝓝 1 := by
  obtain ⟨W, hW, hW1⟩ := exists_compact_mem_nhds (1 : ∀ w : S, (LocalAlgebraAt B w.1)ˣ)
  exact ⟨W, hW, hW1⟩
theorem ne_zero_and_mem_of_Ft_ne_zero {F : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℝ≥0∞} {W : Set (∀ w : S, (LocalAlgebraAt B w.1)ˣ)} {z : DivisionAlgebraAdelicUnits A} (h : TensorIndicatorFunction A f F W z ≠ 0) :
    F (f.e z).1 ≠ 0 ∧ (f.e z).2 ∈ W ∧ TensorIndicatorFunction A f F W z = F (f.e z).1 := by
  have h2 : (f.e z).2 ∈ W := by
    by_contra hn'
    exact h (by simp [TensorIndicatorFunction, Set.indicator_of_notMem hn'])
  have h3 : TensorIndicatorFunction A f F W z = F (f.e z).1 := by simp [TensorIndicatorFunction, Set.indicator_of_mem h2]
  exact ⟨h3 ▸ h, h2, h3⟩
end SimpleTraceFormula.GodementJacquetIntegrability
end
end
section
open scoped NumberField TensorProduct Topology Classical ENNReal
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA scA aI)
open AutomorphyLiftingStatement (Ad)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt)
open RankinSelbergTheory
open LocalHarmonicAnalysis.FlathNumberField (tG jG adelicMatrixHom₂ ideleToAdele)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GodementJacquetIntegrability
open SimpleTraceFormula.DivisionAlgebraPoissonSum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
  {S : Finset (AdelicSymplecticBasics.Pl E)} (f : Fr A S) [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] [LG (ArchimedeanGL₄ E n)] [LG (FiniteAdelicGLAwayFrom₂ n S)]
  [∀ w : S, LG (LocalAlgebraAt B w.1)ˣ]
theorem fin_shell {ν : ℝ} (ν0 : 0 < ν) (a D : ℝ) (a0 : 0 < a) (D0 : 0 < D) :
    {k : ℤ | a ≤ Real.exp (ν * k) ∧ Real.exp (ν * k) ≤ D}.Finite := by
  refine (Set.finite_Icc ⌊Real.log a / ν⌋ ⌈Real.log D / ν⌉).subset fun k hk => ?_
  have h1 : Real.log a ≤ ν * k := (Real.log_le_iff_le_exp a0).2 hk.1
  have h2 : ν * k ≤ Real.log D := (Real.le_log_iff_exp_le D0).2 hk.2
  have h3 : Real.log a / ν ≤ k := by rw [div_le_iff₀' ν0]; exact h1
  have h4 : (k : ℝ) ≤ Real.log D / ν := by rw [le_div_iff₀' ν0]; exact h2
  exact ⟨Int.floor_le_iff.2 (by linarith [Int.lt_floor_add_one (Real.log a / ν)]) , Int.le_ceil_iff.2 (by linarith [Int.ceil_lt_add_one (Real.log D / ν)])⟩
theorem part1 (dt : Dat A S) (mj : ∀ g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S, ab A e hn hd (f.j g) =
      AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n)
    (m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)) [IsTwoSidedHaarMeasure m₀] {N : ℕ} (N0 : 0 < N) {K : ℝ} (hK : nd E ι + 1 ≤ K) {c d : ℝ} (c0 : 0 < c) :
    IntegrableOn (fun g => (1 + ‖RankinSelbergTheory.inf (ka e hn hd f g)‖) ^ (-K) *
      (if RankinSelbergTheory.Lev N (zeroAtPlaces₂ S (ka e hn hd f g)) then (1 : ℝ) else 0))
      {g | c ≤ AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n ∧
        AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n ≤ d} m₀ := by
  have : Nonempty ι := ne_ι (e := e) hn hd
  have hnd : 0 < nd E ι := archimedeanDimension_pos
  set ν := nd E ι * τ₂ with hν
  have ν0 : 0 < ν := mul_pos hnd τ₂_pos
  set f₁ : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℝ := fun g => (1 + ‖RankinSelbergTheory.inf (ka e hn hd f g)‖) ^ (-K) *
      (if RankinSelbergTheory.Lev N (zeroAtPlaces₂ S (ka e hn hd f g)) then (1 : ℝ) else 0) with hf₁
  set sh : Set (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) := {g | c ≤ ab A e hn hd (f.j g) ∧ ab A e hn hd (f.j g) ≤ d} with hsh
  have esh : {g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S | c ≤ AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n ∧
      AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n ≤ d} = sh := by
    ext g; simp only [hsh, mj]
  rw [esh]
  have cab : Continuous fun g => ab A e hn hd (f.j g) := (continuous_adelicModulus A e hn hd).comp (j_cont A f)
  have shm : MeasurableSet sh :=
    ((isClosed_le continuous_const cab).inter (isClosed_le cab continuous_const)).measurableSet
  have f₁m : Measurable f₁ := base_meas (continuous_frameCoords A e hn hd f) (rh_ka_eq_rh_ka_one A e hn hd f) K N
  have f₁0 : ∀ g, 0 ≤ f₁ g := fun g => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  rw [← integrable_indicator_iff shm]
  have hm : Measurable (sh.indicator f₁) := f₁m.indicator shm
  refine int_of hm (fun g => Set.indicator_nonneg (fun g _ => f₁0 g) g) ?_
  obtain ⟨W, hW, hW1⟩ := ex_W (B := B) (S := S)
  obtain ⟨M₀, M0, hM⟩ := lev_cpt (isCompact_singleton (x := rh S (ka e hn hd f 1)))
  refine fin_of A f dt.hu dt.hD dt.h1 dt.h2 m₀ _ hm.ennreal_ofReal hW hW1 (Equiv.refl _) fun Q hQ => ?_
  have cQ : IsCompact ((fun p : DivisionAlgebraAdelicUnits A × ∀ w : S, (LocalAlgebraAt B w.1)ˣ => p.1 * (BoundedConductorFiniteness.jS f p.2)⁻¹) '' (Q ×ˢ W)) :=
    (hQ.prod hW).image (continuous_fst.mul ((continuous_inclusionAtS A f).comp continuous_snd).inv)
  set Q' := (fun p : DivisionAlgebraAdelicUnits A × ∀ w : S, (LocalAlgebraAt B w.1)ˣ => p.1 * (BoundedConductorFiniteness.jS f p.2)⁻¹) '' (Q ×ˢ W) with hQ'
  obtain ⟨b₁, b₁0, b₂, b₂0, hb⟩ := cpt_bd cQ (continuous_adelicModulus A e hn hd) (adelicModulus_pos A e hn hd)
  have hr : nd E ι < nd E ι + 1 := by linarith
  obtain ⟨κ, κ0, hκ⟩ := est e (cQ.image (continuous_RH A e hn hd)) (Nat.mul_pos N0 M0) hr hK
  have hfin := fin_shell ν0 (c / b₂) (max (d / b₁) 1) (by positivity) (lt_max_of_lt_right one_pos)
  set w : ℤ → ℝ≥0∞ := fun k => if k ∈ hfin.toFinset then 1 else 0 with hw
  refine ⟨_, fin_k τ₂ (nd E ι + 1) K κ hfin.toFinset 1 ENNReal.one_ne_top w (fun k hk => by simp only [hw, if_neg hk])
    (fun k => by simp only [hw]; split_ifs <;> simp), fun x hx => ?_⟩
  refine hκ _ w fun ξ k h0 => ?_
  set z := ((Equiv.refl _ (γe A dt.hu (ξ, k))) : DivisionAlgebraAdelicUnits A) * x with hz
  have zz : z = rationalUnits A ξ * two A ^ k * x := rfl
  obtain ⟨a1, a2, a3⟩ := ne_zero_and_mem_of_Ft_ne_zero A f h0
  set g := (f.e z).1 with hg
  set s := (f.e z).2 with hs
  have hjg : f.j g = rationalUnits A ξ * two A ^ k * (x * (BoundedConductorFiniteness.jS f s)⁻¹) := by
    rw [← mul_assoc, ← zz, eq_mul_inv_iff_mul_eq]; exact j_eq A f z
  have hx' : x * (BoundedConductorFiniteness.jS f s)⁻¹ ∈ Q' := ⟨(x, s), ⟨hx, a2⟩, rfl⟩
  have hy : ka e hn hd f g = act (rv (e.repr ξ.val)) (scA (aI (k * τ₂)) * RightMulAdelicHom A e hn hd (x * (BoundedConductorFiniteness.jS f s)⁻¹)) := by
    rw [← adelicCoordinates_rational_zpow_mul, ← hjg]; rfl
  have a4 : ENNReal.ofReal (sh.indicator f₁ g) ≠ 0 := a1
  have a5 : 0 < sh.indicator f₁ g := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 a4)
  have a6 : g ∈ sh := by
    by_contra hn'
    rw [Set.indicator_of_notMem hn'] at a5
    exact lt_irrefl _ a5
  rw [Set.indicator_of_mem a6] at a5
  have a7 : Lev N (zeroAtPlaces₂ S (ka e hn hd f g)) := by
    by_contra hn'
    simp [hf₁, hn'] at a5
  refine ⟨_, ⟨_, hx', rfl⟩, ?_, ?_⟩
  · rw [← hy]; exact lev_of (rh_ka_eq_rh_ka_one A e hn hd f g) (hM _ rfl) a7
  rw [← hy, a3]
  have hab : ab A e hn hd (f.j g) = Real.exp (ν * k) * ab A e hn hd (x * (BoundedConductorFiniteness.jS f s)⁻¹) := by
    rw [hjg, map_mul, ab_γ]
  obtain ⟨b1, b2⟩ := hb _ hx'
  have hk : k ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    have p0 := adelicModulus_pos A e hn hd (x * (BoundedConductorFiniteness.jS f s)⁻¹)
    have et := Real.exp_pos (ν * k)
    constructor
    · rw [div_le_iff₀ b₂0]
      calc c ≤ _ := a6.1
        _ = _ := hab
        _ ≤ _ := by gcongr
    · refine le_max_of_le_left ?_
      rw [le_div_iff₀ b₁0]
      calc _ ≤ _ := by gcongr
        _ = _ := hab.symm
        _ ≤ d := a6.2
  simp only [hw, if_pos hk, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  show sh.indicator f₁ g ≤ _
  rw [Set.indicator_of_mem a6]
  simp [hf₁, a7]
end SimpleTraceFormula.GodementJacquetIntegrability
end
end
section
open scoped NumberField TensorProduct Topology Classical ENNReal
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA scA aI)
open AutomorphyLiftingStatement (Ad)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt)
open RankinSelbergTheory
open LocalHarmonicAnalysis.FlathNumberField (tG jG adelicMatrixHom₂ ideleToAdele)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GodementJacquetIntegrability
open SimpleTraceFormula.DivisionAlgebraPoissonSum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
  {S : Finset (AdelicSymplecticBasics.Pl E)} (f : Fr A S) [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] [LG (ArchimedeanGL₄ E n)] [LG (FiniteAdelicGLAwayFrom₂ n S)]
  [∀ w : S, LG (LocalAlgebraAt B w.1)ˣ]
theorem part2 (dt : Dat A S) (mj : ∀ g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S, ab A e hn hd (f.j g) =
      AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n)
    (m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)) [IsTwoSidedHaarMeasure m₀] {N : ℕ} (N0 : 0 < N) {σ : ℝ} (hσ : (nd E ι + 1) / nd E ι + 1 ≤ σ) :
    Integrable (fun g => (1 + ‖RankinSelbergTheory.inf (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)‖) ^ (-(nd E ι + 1 + σ * nd E ι + 1)) *
      (if RankinSelbergTheory.Lev N (zeroAtPlaces₂ S (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)) then (1 : ℝ) else 0) *
      (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n) ^ (-σ)) m₀ := by
  have : Nonempty ι := ne_ι (e := e) hn hd
  have hnd : 0 < nd E ι := archimedeanDimension_pos
  set ν := nd E ι * τ₂ with hν
  have τ0 := τ₂_pos
  have ν0 : 0 < ν := mul_pos hnd τ0
  have σ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  set r := nd E ι + 1 with hr'
  set K := r + σ * nd E ι + 1 with hK'
  have hr : nd E ι < r := by rw [hr']; linarith
  have hK : r ≤ K := by rw [hK']; nlinarith [mul_pos σ0 hnd]
  set Y : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → AdelicRowVector E ι := fun g => ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd with hY
  have Yc : Continuous Y := ((continuous_frameCoords A e hn hd f).comp continuous_inv).matrix_vecMul continuous_const
  have Yr : ∀ g, rh S (Y g) = rh S (ka e hn hd f 1 ᵥ* AdelicTraceGramMatrix A e hn hd) := fun g => rh_ka_vecMul_Gm_eq A e hn hd f g⁻¹
  set b : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℝ := fun g => (1 + ‖inf (Y g)‖) ^ (-K) *
      (if Lev N (zeroAtPlaces₂ S (Y g)) then (1 : ℝ) else 0) with hb'
  set f₂ : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℝ := fun g => b g * (ab A e hn hd (f.j g)) ^ (-σ) with hf₂
  have ef : (fun g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S => (1 + ‖RankinSelbergTheory.inf (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)‖) ^ (-K) *
      (if RankinSelbergTheory.Lev N (zeroAtPlaces₂ S (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)) then (1 : ℝ) else 0) *
      (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n) ^ (-σ)) = f₂ := by
    funext g; simp only [hf₂, hb', hY, mj]
  rw [ef]
  have cab : Continuous fun g => ab A e hn hd (f.j g) := (continuous_adelicModulus A e hn hd).comp (j_cont A f)
  have bm : Measurable b := base_meas Yc Yr K N
  have f₂m : Measurable f₂ := bm.mul
    (cab.rpow_const fun g => Or.inl (adelicModulus_pos A e hn hd _).ne').measurable
  have b0 : ∀ g, 0 ≤ b g := fun g => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  have f₂0 : ∀ g, 0 ≤ f₂ g := fun g => mul_nonneg (b0 g) (Real.rpow_nonneg (adelicModulus_pos A e hn hd _).le _)
  refine int_of f₂m f₂0 ?_
  obtain ⟨W, hW, hW1⟩ := ex_W (B := B) (S := S)
  obtain ⟨M₀, M0, hM⟩ := lev_cpt (isCompact_singleton (x := rh S (ka e hn hd f 1 ᵥ* AdelicTraceGramMatrix A e hn hd)))
  refine fin_of A f dt.hu dt.hD dt.h1 dt.h2 m₀ _ f₂m.ennreal_ofReal hW hW1 (Equiv.inv _) fun Q hQ => ?_
  have cQ : IsCompact ((fun p : DivisionAlgebraAdelicUnits A × ∀ w : S, (LocalAlgebraAt B w.1)ˣ => BoundedConductorFiniteness.jS f p.2 * p.1⁻¹) '' (Q ×ˢ W)) :=
    (hQ.prod hW).image (((continuous_inclusionAtS A f).comp continuous_snd).mul continuous_fst.inv)
  set Q' := (fun p : DivisionAlgebraAdelicUnits A × ∀ w : S, (LocalAlgebraAt B w.1)ˣ => BoundedConductorFiniteness.jS f p.2 * p.1⁻¹) '' (Q ×ˢ W) with hQ'
  obtain ⟨b₁, b₁0, b₂, b₂0, hb⟩ := cpt_bd cQ (continuous_adelicModulus A e hn hd) (adelicModulus_pos A e hn hd)
  have cT : Continuous fun x => LeftMulAdelicGroup A e hn hd x * GG A e hn hd := (continuous_LH A e hn hd).mul continuous_const
  obtain ⟨κ, κ0, hκ⟩ := est e (cQ.image cT) (Nat.mul_pos N0 M0) hr hK
  set w : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (b₂ ^ σ * Real.exp (σ * ν * k)) with hw
  have hρ1 : r * τ₂ < σ * ν := by
    have : (r / nd E ι + 1) * nd E ι ≤ σ * nd E ι := by gcongr
    rw [add_mul, div_mul_cancel₀ _ hnd.ne'] at this
    have : r * τ₂ + nd E ι * τ₂ ≤ σ * nd E ι * τ₂ := by nlinarith
    rw [hν]; nlinarith [mul_pos hnd τ0]
  have hρ2 : σ * ν < (K - r) * τ₂ := by
    have : K - r = σ * nd E ι + 1 := by rw [hK']; ring
    rw [this, hν]; nlinarith
  refine ⟨_, geo_k τ0 hρ1 hρ2 κ (b₂ ^ σ) (by positivity) κ0.le, fun x hx => ?_⟩
  refine hκ _ w fun ξ k h0 => ?_
  set z := (rationalUnits A ξ * two A ^ k)⁻¹ * x with hz
  have h0' : TensorIndicatorFunction A f (fun g => ENNReal.ofReal (f₂ g)) W z ≠ 0 := h0
  obtain ⟨a1, a2, a3⟩ := ne_zero_and_mem_of_Ft_ne_zero A f h0'
  set g := (f.e z).1 with hg
  set s := (f.e z).2 with hs
  have hj : f.j g * BoundedConductorFiniteness.jS f s = z := j_eq A f z
  set x' := BoundedConductorFiniteness.jS f s * x⁻¹ with hx''
  have hjg : f.j g⁻¹ = x' * (rationalUnits A ξ * two A ^ k) := by
    have h1 : f.j g = z * (BoundedConductorFiniteness.jS f s)⁻¹ := eq_mul_inv_of_mul_eq hj
    rw [map_inv, h1, hz, hx'']
    simp [mul_assoc]
  have hx' : x' ∈ Q' := ⟨(x, s), ⟨hx, a2⟩, rfl⟩
  have hy : Y g = act (rv (e.repr ξ.val)) (scA (aI (k * τ₂)) * (LeftMulAdelicGroup A e hn hd x' * GG A e hn hd)) := by
    show ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd = _
    rw [← act_gram_eq_vecMul A e hn hd, ← mul_assoc, act_mul, ← adelicCoordinates_mul_rational_zpow, ← hjg]; rfl
  have a5 : 0 < f₂ g := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 a1)
  have a7 : Lev N (zeroAtPlaces₂ S (Y g)) := by
    by_contra hn'
    simp [hf₂, hb', hn'] at a5
  refine ⟨_, ⟨_, hx', rfl⟩, ?_, ?_⟩
  · rw [← hy]; exact lev_of (Yr g) (hM _ rfl) a7
  rw [← hy]
  refine (le_of_eq a3).trans ?_
  have hp : 0 ≤ b₂ ^ σ * Real.exp (σ * ν * k) := by positivity
  rw [hw]
  show ENNReal.ofReal (f₂ g) ≤ ENNReal.ofReal _ * _
  rw [← ENNReal.ofReal_mul hp]
  refine ENNReal.ofReal_le_ofReal ?_
  have pa := adelicModulus_pos A e hn hd (f.j g)
  have pb := adelicModulus_pos A e hn hd x'
  have h1 : ab A e hn hd (f.j g) * (ab A e hn hd x' * Real.exp (ν * k)) = 1 := by
    have := map_one (ab A e hn hd)
    rw [← mul_inv_cancel (f.j g), map_mul, ← map_inv, hjg, map_mul, ab_γ] at this
    exact this
  have h2 : (ab A e hn hd (f.j g)) ^ (-σ) = ab A e hn hd x' ^ σ * Real.exp (σ * ν * k) := by
    rw [Real.rpow_neg pa.le, ← Real.inv_rpow pa.le, inv_eq_of_mul_eq_one_right h1,
      Real.mul_rpow pb.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  have h3 : ab A e hn hd x' ^ σ ≤ b₂ ^ σ := Real.rpow_le_rpow pb.le (hb _ hx').2 σ0.le
  have h4 : b g = (1 + ‖inf (Y g)‖) ^ (-K) := by simp [hb', a7]
  show b g * _ ≤ _
  rw [h2, h4, mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) (by positivity)
end SimpleTraceFormula.GodementJacquetIntegrability
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
theorem godementJacquetIntegrable_holds (so : AdelicGroupProperties) (sf : DivisionIdeleGroupProperties) : GodementJacquetIntegrable := by
  intro n E _ _ _ B _ _ _ _ A S ι _ _ e hn hd h1 h2 h3 f m₀ hm N N0
  obtain ⟨-, hlg, hlw, -, -, hu1, hu2, hc, -, hu, hD, -⟩ := sf n E B A S h1 inferInstance hd h2 h3
  have := (so E n).lgI
  have := (so E n).lgS S
  have : ∀ w : S, LG (LocalAlgebraAt B w.1)ˣ := fun w => hlw w.1
  have dt : GodementJacquetIntegrability.Dat A S := ⟨hu, hD, hu1, fun w => hu2 w.1 w.2⟩
  have mj' := modulusEqDetPow_holds n E B A S ι e hn hd h1 h2 h3 f
  exact ⟨⟨nd E ι + 1, fun k hk c d c0 => GodementJacquetIntegrability.part1 A e hn hd f dt mj' m₀ N0 hk c0⟩,
    ⟨(nd E ι + 1) / nd E ι + 1, fun σ hσ => ⟨_, GodementJacquetIntegrability.part2 A e hn hd f dt mj' m₀ N0 hσ⟩⟩⟩
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
