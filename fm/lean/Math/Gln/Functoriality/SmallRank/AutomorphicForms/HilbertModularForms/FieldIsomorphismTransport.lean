import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.SerreConjecture
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.IntegralModel
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.FieldIsomorphismTransport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pull)
open AutomorphicComparison (Rp GLv)
open RamanujanSelberg RamanujanSelberg.CompletionIsometryTransport
theorem tr2 {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) {n : ℕ} (π : Cusp K (Fin n)) :
    ∃ π' : Cusp k (Fin n), π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) ∧ (π.Unitary → π'.Unitary) ∧
      ∀ v, ((π'.loc (plE σ v)).Sph ↔ (π.loc v).Sph) ∧ ((π.loc v).Sph → satR π' (plE σ v) = satR π v) := by
  let π' : Cusp k (Fin n) := ⟨_, isCusp_map_adelicTransport σ π.2⟩
  have e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) := rfl
  refine ⟨π', e, fun hu => unit_tr σ hu e, fun v => ?_⟩
  obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (plE σ v) v ((isConj_iff σ).2 rfl) (over_placeTransport σ v)
  have tp : IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
  have I : IsIsomorphicRep (pull c (π.loc v)) (π'.loc (plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (plE σ v)).2.2.1 _ c3
  refine ⟨both (fun _ _ => sph_iso) (fun _ _ => sph_iso) (fun _ => sph_pull tp) (fun _ => sph_pull tp.symm) I, fun _ => ?_⟩
  show Classical.epsilon _ = Classical.epsilon _
  congr 1
  funext t
  exact propext (exists_congr fun α => and_congr_left' (both (fun _ _ => heckeEigenvalues_of_iso) (fun _ _ => heckeEigenvalues_of_iso)
    (fun _ => heckeEigenvalues_pullback tp) (fun _ => heckeEigenvalues_pullback tp.symm) I))
end SolubleTowers.FieldIsomorphismTransport
end
end
section
open NumberField IsDedekindDomain Matrix AutomorphicRepresentationsGL Function
open AdelicSymplecticBasics (toV)
open scoped Classical
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
open H
variable {F : Type} [Field F] [NumberField F]
theorem int_of_O {a : F} (h : algebraMap F (FiniteAdeles₄ F) a ∈ IntegralFiniteAdeles₃ F) : IsIntegral ℤ a := by
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F a fun v => (LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff v a).1 (h v)
  exact y.isIntegral_coe
theorem O_of_int (a : 𝓞 F) : algebraMap F (FiniteAdeles₄ F) (a : F) ∈ IntegralFiniteAdeles₃ F := fun v => by
  rw [ev_alg]; exact SymplecticTransfer.norm_toCompletion_integer_le_one a
variable {J : Type} [Fintype J]
def IsScaledIntegralVector (t : (FiniteAdeles₄ F)ˣ) (x : J → F) : Prop := ∀ j, t.val * algebraMap F (FiniteAdeles₄ F) (x j) ∈ IntegralFiniteAdeles₃ F
theorem lat_of {t : (FiniteAdeles₄ F)ˣ} {x : J → F} (h : IsScaledIntegralVector t x) : lat J t x = 1 := if_pos h
theorem lat_not {t : (FiniteAdeles₄ F)ˣ} {x : J → F} (h : ¬ IsScaledIntegralVector t x) : lat J t x = 0 := if_neg h
theorem lat_supp (t : (FiniteAdeles₄ F)ˣ) : support (lat (F := F) J t) = {x | IsScaledIntegralVector t x} := by
  ext x
  by_cases h : IsScaledIntegralVector t x
  · simp [lat_of h, h]
  · simp [lat_not h, h]
theorem quadraticForm_mulVec_of_isometry [DecidableEq J] (S B : Matrix J J ℤ) (h : Bᵀ * S * B = S) (x : J → F) :
    GramQuadraticForm S ((B.map (Int.cast : ℤ → F)) *ᵥ x) = GramQuadraticForm S x := by
  have e : (B.map (Int.cast : ℤ → F))ᵀ * S.map (Int.cast : ℤ → F) * B.map (Int.cast : ℤ → F) = S.map (Int.cast : ℤ → F) := by
    have := congrArg (Int.castRingHom F).mapMatrix h
    simp only [map_mul, RingHom.mapMatrix_apply, transpose_map] at this
    exact this
  unfold GramQuadraticForm
  conv_rhs => rw [← e]
  simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
theorem lp_inv (B : Matrix J J ℤ) {t : (FiniteAdeles₄ F)ˣ} {x : J → F} (h : IsScaledIntegralVector t x) : IsScaledIntegralVector t ((B.map (Int.cast : ℤ → F)) *ᵥ x) := fun j => by
  have : t.val * algebraMap F (FiniteAdeles₄ F) (((B.map (Int.cast : ℤ → F)) *ᵥ x) j) = ∑ k, (B j k : FiniteAdeles₄ F) * (t.val * algebraMap F (FiniteAdeles₄ F) (x k)) := by
    simp only [mulVec, dotProduct, map_apply, map_sum, map_mul, map_intCast, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  exact sum_mem fun k _ => mul_mem (intCast_mem _ _) (h k)
theorem exists_cf_eq_mul_int_of_pow_eq_one [DecidableEq J] {p : ℕ} (hp : p.Prime) (S B : Matrix J J ℤ) (hB : Bᵀ * S * B = S) (h1 : B ^ p = 1) (hd : (B - 1).det ≠ 0)
    (t : (FiniteAdeles₄ F)ˣ) {ξ : F} (hξ : ξ ≠ 0) : ∃ m : ℤ, cf S (lat J t) ξ = p * m := by
  have e : {x | GramQuadraticForm S x = ξ} ∩ support (lat (F := F) J t) = {x | GramQuadraticForm S x = ξ ∧ IsScaledIntegralVector t x} := by rw [lat_supp]; rfl
  by_cases hT : {x : J → F | GramQuadraticForm S x = ξ ∧ IsScaledIntegralVector t x}.Finite
  · have := hT.fintype
    have : Fact p.Prime := ⟨hp⟩
    have c1 : cf S (lat J t) ξ = (Fintype.card {x : J → F | GramQuadraticForm S x = ξ ∧ IsScaledIntegralVector t x} : ℂ) := by
      unfold cf
      rw [← finsum_mem_inter_support, e, finsum_mem_congr rfl (fun x hx => lat_of hx.2), finsum_mem_eq_finite_toFinset_sum _ hT]
      simp [Set.Finite.card_toFinset]
    let B' := B.map (Int.cast : ℤ → F)
    let f : Function.End {x : J → F | GramQuadraticForm S x = ξ ∧ IsScaledIntegralVector t x} := fun x => ⟨B' *ᵥ x.1, by rw [quadraticForm_mulVec_of_isometry S B hB]; exact x.2.1, lp_inv B x.2.2⟩
    have hn : ∀ n x, ((f ^ n) x).1 = (B' ^ n) *ᵥ x.1 := fun n x => by
      induction n with
      | zero => rw [pow_zero, pow_zero, one_mulVec]; rfl
      | succ n ih => rw [pow_succ', pow_succ', Function.End.mul_def]; simp only [Function.comp]; rw [← mulVec_mulVec, ← ih]
    have hB1 : B' ^ p = 1 := by
      have := congrArg (Int.castRingHom F).mapMatrix h1
      rw [map_pow, map_one] at this; exact this
    have hf : f ^ p ^ 1 = 1 := by
      refine funext fun x => Subtype.ext ?_
      rw [pow_one, hn, hB1, one_mulVec]; rfl
    have hc := Equiv.Perm.card_fixedPoints_modEq hf
    have h0 : Fintype.card (fixedPoints f) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨x, hx⟩ => hξ ?_⟩
      have h2 : B' *ᵥ x.1 = x.1 := congrArg Subtype.val hx
      have h3 : (B' - 1) *ᵥ x.1 = 0 := by rw [sub_mulVec, h2, one_mulVec, sub_self]
      have h4 : (B' - 1).det ≠ 0 := by
        have : B' - 1 = (Int.castRingHom F).mapMatrix (B - 1) := by simp [B', map_sub]
        rw [this, ← RingHom.map_det]; simpa using hd
      have h5 := eq_zero_of_mulVec_eq_zero h4 h3
      rw [← x.2.1, h5]; simp [GramQuadraticForm]
    rw [h0] at hc
    obtain ⟨m, hm⟩ := (Nat.modEq_zero_iff_dvd.1 hc)
    exact ⟨m, by rw [c1, hm]; push_cast; ring⟩
  · refine ⟨0, ?_⟩
    unfold cf
    rw [finsum_mem_eq_zero_of_infinite]; · simp
    rw [e]; exact hT
theorem eq_zero_of_quadraticForm_eq_zero [IsTotallyReal F] (S : Matrix J J ℤ) (h : IsPosDefIntMatrix S) {x : J → F} (hq : GramQuadraticForm S x = 0) : x = 0 := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h1 := congrArg (reE ⟨w, IsTotallyReal.isReal w⟩) hq
  by_contra hx
  have h2 : (fun j => reE ⟨w, IsTotallyReal.isReal w⟩ (x j)) ≠ 0 := fun h0 => hx (funext fun j => by
    simpa using congrFun h0 j)
  have h3 := PosDef.dotProduct_mulVec_pos h h2
  simp only [GramQuadraticForm, dotProduct, mulVec, map_sum, map_mul, map_zero, map_apply, map_intCast] at h1
  simp only [dotProduct, mulVec, map_apply, star_trivial, Pi.star_apply] at h3
  exact h3.ne' h1
theorem blk_dot {r : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin r) (Fin r) R) (x y : Fin r × Fin 8 → R) :
    y ⬝ᵥ (blockDiagonal fun _ => M) *ᵥ x = ∑ k, (fun i => y (i, k)) ⬝ᵥ M *ᵥ fun i => x (i, k) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, blockDiagonal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp
theorem pd8 {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (h : IsPosDefIntMatrix S) : IsPosDefIntMatrix (S8 S) := by
  unfold IsPosDefIntMatrix S8
  rw [blockDiagonal_map _ _ (by simp)]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold IsHermitian; rw [blockDiagonal_conjTranspose]; congr 1; funext k; exact h.1
  · rw [blk_dot]
    obtain ⟨⟨i, k⟩, hik⟩ := Function.ne_iff.1 hx
    refine Finset.sum_pos' (fun l _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
    · by_cases h0 : (fun i => x (i, l)) = 0
      · simp [h0]
      · exact (PosDef.dotProduct_mulVec_pos h h0).le
    · exact PosDef.dotProduct_mulVec_pos h fun h0 => hik (congrFun h0 i)
theorem level_lat₂ (t : (FiniteAdeles₄ F)ˣ) : HasSomeSchwartzLevel (lat (F := F) J t) := by
  obtain ⟨N1, p1, h1⟩ := RankinSelbergTheory.den_one t.val
  obtain ⟨N2, p2, h2⟩ := RankinSelbergTheory.den_one (t⁻¹).val
  have hN1 : ((N1 * N2 : ℕ) : FiniteAdeles₄ F) * t.val ∈ IntegralFiniteAdeles₃ F := by
    have : ((N1 * N2 : ℕ) : FiniteAdeles₄ F) * t.val = (N2 : FiniteAdeles₄ F) * ((N1 : FiniteAdeles₄ F) * t.val) := by push_cast; ring
    rw [this]; exact mul_mem (natCast_mem _ _) h1
  have hN2 : ((N1 * N2 : ℕ) : FiniteAdeles₄ F) * (t⁻¹).val ∈ IntegralFiniteAdeles₃ F := by
    have : ((N1 * N2 : ℕ) : FiniteAdeles₄ F) * (t⁻¹).val = (N1 : FiniteAdeles₄ F) * ((N2 : FiniteAdeles₄ F) * (t⁻¹).val) := by push_cast; ring
    rw [this]; exact mul_mem (natCast_mem _ _) h2
  have hp : 0 < N1 * N2 := Nat.mul_pos p1 p2
  generalize N1 * N2 = N at hN1 hN2 hp
  have key : ∀ u : J → 𝓞 F, ∀ j, t.val * algebraMap F (FiniteAdeles₄ F) ((N : F) * (u j : F)) ∈ IntegralFiniteAdeles₃ F := fun u j => by
    have : t.val * algebraMap F (FiniteAdeles₄ F) ((N : F) * (u j : F)) = ((N : FiniteAdeles₄ F) * t.val) * algebraMap F (FiniteAdeles₄ F) (u j : F) := by
      rw [map_mul, map_natCast]; ring
    rw [this]; exact mul_mem hN1 (O_of_int _)
  refine ⟨N, hp, fun x hx j => ?_, fun x u => ?_⟩
  · have hl : IsScaledIntegralVector t x := by
      by_contra h; exact hx (lat_not h)
    apply int_of_O
    have : algebraMap F (FiniteAdeles₄ F) ((N : F) * x j) = ((N : FiniteAdeles₄ F) * (t⁻¹).val) * (t.val * algebraMap F (FiniteAdeles₄ F) (x j)) := by
      rw [map_mul, map_natCast, mul_assoc, ← mul_assoc (t⁻¹).val, Units.inv_mul, one_mul]
    rw [this]; exact mul_mem hN2 (hl j)
  · have hs : ∀ j, t.val * algebraMap F (FiniteAdeles₄ F) ((x + fun j => (N : F) * (u j : F)) j) =
        t.val * algebraMap F (FiniteAdeles₄ F) (x j) + t.val * algebraMap F (FiniteAdeles₄ F) ((N : F) * (u j : F)) := fun j => by
      rw [Pi.add_apply, map_add, mul_add]
    by_cases h : IsScaledIntegralVector t x
    · rw [lat_of h, lat_of fun j => by rw [hs]; exact add_mem (h j) (key u j)]
    · rw [lat_not h, lat_not fun h' => h fun j => by
        have := sub_mem (h' j) (key u j)
        rwa [hs, add_sub_cancel_right] at this]
theorem cycS : CyclotomicFormAutomorphism := fun p hp => by
  obtain ⟨A, S, hS, h1, h2, h3⟩ := exists_posDef_isometry_order_prime p hp
  refine ⟨A, S, hS, h1, h2, h3, fun F _ _ _ t => ⟨level_lat₂ t, ?_, fun ξ hξ => ?_⟩⟩
  · have e : {x : Fin (p - 1) × Fin 8 → F | GramQuadraticForm (S8 S) x = 0} = {0} := by
      ext x; constructor
      · exact fun h => eq_zero_of_quadraticForm_eq_zero _ (pd8 hS) h
      · rintro rfl; simp [GramQuadraticForm]
    unfold cf
    rw [e, finsum_mem_singleton]
    exact lat_of fun j => by simp
  · refine exists_cf_eq_mul_int_of_pow_eq_one hp (S8 S) (blockDiagonal fun _ => A) ?_ ?_ ?_ t hξ
    · rw [S8, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, h1]
    · have e : ∀ n, (blockDiagonal fun _ : Fin 8 => A) ^ n = blockDiagonal fun _ : Fin 8 => A ^ n := fun n => by
        induction n with
        | zero => simp only [pow_zero]; exact blockDiagonal_one.symm
        | succ n ih => rw [pow_succ, ih, ← blockDiagonal_mul]; simp only [pow_succ]
      rw [e, h2]; exact blockDiagonal_one
    · have : (blockDiagonal fun _ : Fin 8 => A) - 1 = blockDiagonal fun _ : Fin 8 => A - 1 := by
        rw [← blockDiagonal_one, ← blockDiagonal_sub]; rfl
      rw [this, det_blockDiagonal]; simpa using h3
end SolubleTowers.AdelicCoefficientSystems
end
end
section
open NumberField Matrix AutomorphicRepresentationsGL
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
open H
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem det_diagonal_units {A : Type} [CommRing A] (a d : Aˣ) : (dd a d).val.det = a * d := by simp [dd, det_fin_two]
theorem gr_smul (a : ℂ) {c : F → ℂ} (h : HasPolynomialGrowthCoeffs c) : HasPolynomialGrowthCoeffs (a • c) := by
  obtain ⟨N, A, C, hN, h⟩ := h
  refine ⟨N, A, ‖a‖ * C, hN, fun ξ => ⟨fun hn => (h ξ).1 (fun h0 => hn (by simp [h0])), ?_⟩⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h ξ).2 (norm_nonneg _)
theorem ser_smul (a : ℂ) (c : F → ℂ) : ser (a • c) = fun z => a * ser c z := funext fun z => by
  simp only [ser, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left
def dl (ξ : Fˣ) (c : F → ℂ) : F → ℂ := fun η => c (ξ * η)
theorem growth_dilate {c : F → ℂ} (h : HasPolynomialGrowthCoeffs c) {ξ : Fˣ} (hξ : Pos (ξ : F)) : HasPolynomialGrowthCoeffs (dl ξ c) := by
  obtain ⟨N, A, C, hN, h⟩ := h
  obtain ⟨M, hM, a, ha⟩ := CellEstimates.exists_den ((ξ : F)⁻¹)
  have hC : 0 ≤ C := by
    have := (h 0).2
    simp only [map_zero, abs_zero, Finset.sum_const_zero, add_zero, one_pow, mul_one] at this
    exact (norm_nonneg _).trans this
  refine ⟨M * N, A, C * (1 + ∑ w, |reE w (ξ : F)|) ^ A, Nat.mul_pos hM hN, fun η => ⟨fun hne => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (h (ξ * η)).1 hne
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · left; simpa using h1
      · right; intro w
        have := h1 w
        rw [map_mul] at this
        exact (mul_pos_iff_of_pos_left (hξ w)).1 this
    · have : ((M * N : ℕ) : F) * η = (a : F) * ((N : F) * (ξ * η)) := by
        rw [ha]; push_cast; field_simp
      rw [this]
      exact (a.isIntegral_coe).mul h2
  · have hX : 0 ≤ ∑ w, |reE w (ξ : F)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hY : 0 ≤ ∑ w, |reE w η| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB : 1 + ∑ w, |reE w ((ξ : F) * η)| ≤ (1 + ∑ w, |reE w (ξ : F)|) * (1 + ∑ w, |reE w η|) := by
      have : ∑ w, |reE w ((ξ : F) * η)| ≤ (∑ w, |reE w (ξ : F)|) * ∑ w, |reE w η| := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [map_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun w => |reE w η|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)) (abs_nonneg _)
      nlinarith
    calc ‖dl ξ c η‖ ≤ C * (1 + ∑ w, |reE w ((ξ : F) * η)|) ^ A := (h _).2
      _ ≤ C * ((1 + ∑ w, |reE w (ξ : F)|) * (1 + ∑ w, |reE w η|)) ^ A :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB _) hC
      _ = _ := by rw [mul_pow, mul_assoc]
def DiagonalAutomorphyConstant (k : ℕ) (ξ : Fˣ) : ℂ := (∏ w, (((√(reE w (ξ : F)) : ℝ) : ℂ))⁻¹) ^ k
theorem realEmbedding_matrix_apply (γ : GL (Fin 2) F) (w) (i j) : (re2 γ w).val i j = reE w (γ.val i j) := rfl
theorem PG_dd_one_of_pos {ξ : Fˣ} (h : Pos (ξ : F)) : HasTotallyPositiveDet₂ (dd ξ 1 : GL (Fin 2) F) := fun w => by
  rw [det_diagonal_units]; simpa using h w
theorem act_diagonal_one_complex (ξ : Fˣ) (z : Pt F) : act (re2 (dd ξ 1 : GL (Fin 2) F)) z = fun w => (reE w (ξ : F) : ℂ) * z w := funext fun w => by
  simp [act, moebiusAction₃, realEmbedding_matrix_apply, dd]
theorem weightFactor_diagonal_eq_constant (k) {ξ : Fˣ} (z : Pt F) : jk k (re2 (dd ξ 1 : GL (Fin 2) F)) z = DiagonalAutomorphyConstant k ξ := by
  simp only [jk, DiagonalAutomorphyConstant, jj, realEmbeddingGL2_det, det_diagonal_units, realEmbedding_matrix_apply]
  simp [dd]
theorem ee_dilation (η : F) (ξ : Fˣ) (z : Pt F) : ee η (fun w => (reE w (ξ : F) : ℂ) * z w) = ee ((ξ : F) * η) z := by
  unfold ee
  have : ∑ w, (reE w η : ℂ) * ((reE w (ξ : F) : ℂ) * z w) = ∑ w, (reE w ((ξ : F) * η) : ℂ) * z w :=
    Finset.sum_congr rfl fun w _ => by rw [map_mul]; push_cast; ring
  rw [this]
theorem ser_dil (ξ : Fˣ) (c : F → ℂ) (z : Pt F) : ser (dl ξ c) (fun w => (reE w (ξ : F) : ℂ) * z w) = ser c z := by
  simp only [ser, dl, ee_dilation]
  exact (Equiv.mulLeft₀ (ξ : F) ξ.ne_zero).tsum_eq fun μ => c μ * ee μ z
theorem R_dil (k) {ξ : Fˣ} (c : F → ℂ) : R k (dd ξ 1 : GL (Fin 2) F) (ser (DiagonalAutomorphyConstant k ξ • dl ξ c)) (ser c) := fun z hz => by
  rw [act_diagonal_one_complex, weightFactor_diagonal_eq_constant, ser_smul]
  show DiagonalAutomorphyConstant k ξ * ser (dl ξ c) _ = _
  rw [ser_dil]
theorem R.smul {k} {γ : GL (Fin 2) F} {c c' : F → ℂ} (a : ℂ) (h : R k γ (ser c) (ser c')) : R k γ (ser (a • c)) (ser (a • c')) := fun z hz => by
  rw [ser_smul, ser_smul]
  simp only
  rw [h z hz]; ring
theorem positiveDet_sc (η : Fˣ) : HasTotallyPositiveDet₂ (dd η η : GL (Fin 2) F) := fun w => by
  rw [det_diagonal_units, map_mul]; exact mul_self_pos.2 ((map_ne_zero _).2 η.ne_zero)
theorem act_sc (η : Fˣ) (z : Pt F) : act (re2 (dd η η : GL (Fin 2) F)) z = z := funext fun w => by
  have := (map_ne_zero (reE w)).2 η.ne_zero
  have h2 : ((reE w (η : F) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 this
  simp [act, moebiusAction₃, realEmbedding_matrix_apply, dd]
theorem R_sc (m) (η : Fˣ) (f : Pt F → ℂ) : R (2 * m) (dd η η : GL (Fin 2) F) f f := fun z hz => by
  have : jk (2 * m) (re2 (dd η η : GL (Fin 2) F)) z = 1 := by
    simp only [jk]
    rw [pow_mul]
    have : (∏ w, jj (re2 (dd η η : GL (Fin 2) F) w) (z w)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun w _ => ?_
      have h1 := (map_ne_zero (reE w)).2 η.ne_zero
      have h2 : ((reE w (η : F) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
      simp only [jj, realEmbeddingGL2_det, det_diagonal_units, realEmbedding_matrix_apply]
      have h3 : ((√(reE w ((η : F) * η)) : ℝ) : ℂ) ^ 2 = (reE w (η : F) : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by rw [map_mul]; exact mul_self_nonneg _), map_mul]; push_cast; ring
      have e10 : (dd η η : GL (Fin 2) F).val 1 0 = 0 := by simp [dd]
      have e11 : (dd η η : GL (Fin 2) F).val 1 1 = η := by simp [dd]
      rw [e10, e11, map_zero]
      simp only [Complex.ofReal_zero, zero_mul, zero_add, div_pow]
      rw [h3]; exact div_self (pow_ne_zero _ h2)
    rw [this, one_pow]
  rw [act_sc, this, one_mul]
end SolubleTowers.AdelicCoefficientSystems
end
end
section
open NumberField IsDedekindDomain Matrix AutomorphicRepresentationsGL
open AdelicSymplecticBasics (toV Fv)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
open H
variable {F : Type} [Field F] [NumberField F]
abbrev ie : Fˣ →* (FiniteAdeles₄ F)ˣ := FiniteAdeleRing.unitEmbedding (𝓞 F) F
abbrev dt {A : Type} [CommRing A] : GL (Fin 2) A →* Aˣ := GeneralLinearGroup.det
section mat
variable {A : Type} [CommRing A]
theorem diagonal_mul_diagonal_units (a d a' d' : Aˣ) : dd a d * dd a' d' = dd (a * a') (d * d') := by
  refine Units.ext ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem diagonal_one_one : (dd 1 1 : GL (Fin 2) A) = 1 := by
  refine Units.ext ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [dd]
theorem diagonal_units_inv (a d : Aˣ) : (dd a d)⁻¹ = dd a⁻¹ d⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [diagonal_mul_diagonal_units, mul_inv_cancel, mul_inv_cancel, diagonal_one_one])
theorem dt_dd_eq_mul (a d : Aˣ) : dt (dd a d) = a * d := Units.ext (by simp [dd, det_fin_two])
theorem sc_comm (c : Aˣ) (g : GL (Fin 2) A) : dd c c * g = g * dd c c := by
  refine Units.ext ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [dd, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
theorem mul_sc (c : Aˣ) (g : GL (Fin 2) A) (i j) : (g * dd c c).val i j = g.val i j * c := by
  fin_cases j <;> simp [dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem inv_val (u : GL (Fin 2) A) : (u⁻¹).val = ((dt u)⁻¹).val • adjugate u.val := by
  have h : u.val * (((dt u)⁻¹).val • adjugate u.val) = 1 := by
    rw [Matrix.mul_smul, mul_adjugate, smul_smul]
    have : ((dt u)⁻¹).val * u.val.det = 1 := Units.inv_mul (dt u)
    rw [this, one_smul]
  calc (u⁻¹).val = (u⁻¹).val * (u.val * (((dt u)⁻¹).val • adjugate u.val)) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
end mat
theorem iota_apply (γ : GL (Fin 2) F) (i j) : (ι γ).val i j = algebraMap F (FiniteAdeles₄ F) (γ.val i j) := rfl
theorem adelicEmbedding_diagonal (a d : Fˣ) : ι (dd a d) = dd (ie a) (ie d) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [iota_apply, dd]
theorem dt_iota_eq_ie_dt (γ : GL (Fin 2) F) : dt (ι γ) = ie (dt γ) :=
  Units.ext (show (ι γ).val.det = algebraMap F (FiniteAdeles₄ F) γ.val.det from ((algebraMap F (FiniteAdeles₄ F)).map_det γ.val).symm)
variable {N : ℕ}
theorem K0_mul {a b : FiniteAdelicGL2₂ F} (ha : K0 N a) (hb : K0 N b) : K0 N (a * b) := by
  refine ⟨fun i j v => ?_, fun v => ?_⟩
  · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    refine SymplecticTransfer.norm_add_le_of_le_local ?_ ?_ <;> rw [norm_mul] <;> exact mul_le_one₀ (ha.1 _ _ v) (norm_nonneg _) (hb.1 _ _ v)
  · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    refine SymplecticTransfer.norm_add_le_of_le_local ?_ ?_ <;> rw [norm_mul]
    · exact (mul_le_mul (ha.2 v) (hb.1 _ _ v) (norm_nonneg _) (norm_nonneg _)).trans (by simp)
    · exact (mul_le_mul (ha.1 _ _ v) (hb.2 v) (norm_nonneg _) zero_le_one).trans (by simp)
theorem K0_inv {u : FiniteAdelicGL2₂ F} (h : K0 N u) (hd : ∀ v, ‖ev v ((dt u)⁻¹).val‖ = 1) : K0 N u⁻¹ := by
  have e : ∀ i j v, ‖ev v ((u⁻¹).val i j)‖ = ‖ev v (adjugate u.val i j)‖ := fun i j v => by
    rw [inv_val, Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul, hd, one_mul]
  refine ⟨fun i j v => ?_, fun v => ?_⟩
  · rw [e, adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [h.1 _ _ v, map_neg]
  · rw [e, adjugate_fin_two]
    simp [h.2 v, map_neg]
theorem K0_sc {u : FiniteAdelicGL2₂ F} (h : K0 N u) {c : (FiniteAdeles₄ F)ˣ} (hc : ∀ v, ‖ev v c.val‖ = 1) : K0 N (u * dd c c) := by
  refine ⟨fun i j v => ?_, fun v => ?_⟩
  · rw [mul_sc, map_mul, norm_mul, hc, mul_one]; exact h.1 i j v
  · rw [mul_sc, map_mul, norm_mul, hc, mul_one]; exact h.2 v
theorem K0_one : K0 N (1 : FiniteAdelicGL2₂ F) := by
  refine ⟨fun i j v => ?_, fun v => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · simp
def LevelSubgroupWithDeterminantIn (U : Subgroup (FiniteAdeles₄ F)ˣ) (hU : ∀ u ∈ U, ∀ v, ‖ev v u.val‖ = 1) (N : ℕ) : Subgroup (FiniteAdelicGL2₂ F) where
  carrier := {u | K0 N u ∧ dt u ∈ U}
  mul_mem' ha hb := ⟨K0_mul ha.1 hb.1, by rw [map_mul]; exact mul_mem ha.2 hb.2⟩
  one_mem' := ⟨K0_one, by rw [map_one]; exact one_mem _⟩
  inv_mem' {u} h := ⟨K0_inv h.1 (hU _ (inv_mem h.2)), by rw [map_inv]; exact inv_mem h.2⟩
variable {U : Subgroup (FiniteAdeles₄ F)ˣ} {hU : ∀ u ∈ U, ∀ v, ‖ev v u.val‖ = 1}
theorem mem_levelSubgroup_iff_det_mem {u : FiniteAdelicGL2₂ F} : u ∈ LevelSubgroupWithDeterminantIn U hU N ↔ K0 N u ∧ dt u ∈ U := Iff.rfl
theorem dd_one_mem_Kp_of_mem {u : (FiniteAdeles₄ F)ˣ} (h : u ∈ U) : dd u 1 ∈ LevelSubgroupWithDeterminantIn U hU N := by
  refine ⟨⟨fun i j v => ?_, fun v => by simp [dd]⟩, by rw [dt_dd_eq_mul, mul_one]; exact h⟩
  fin_cases i <;> fin_cases j <;> simp [dd, hU u h v]
variable (U) in
def PositiveSquaresIdeleSubgroup : Subgroup (FiniteAdeles₄ F)ˣ where
  carrier := {y | ∃ ξ : Fˣ, Pos (ξ : F) ∧ ∃ z, ∃ u ∈ U, y = ie ξ * z ^ 2 * u}
  mul_mem' := by
    rintro _ _ ⟨ξ, hξ, z, u, hu, rfl⟩ ⟨ξ', hξ', z', u', hu', rfl⟩
    refine ⟨ξ * ξ', fun w => ?_, z * z', u * u', mul_mem hu hu', ?_⟩
    · rw [Units.val_mul, map_mul]; exact mul_pos (hξ w) (hξ' w)
    · simp only [map_mul, mul_pow]; ac_rfl
  one_mem' := ⟨1, fun w => by simp, 1, 1, one_mem _, by simp⟩
  inv_mem' := by
    rintro _ ⟨ξ, hξ, z, u, hu, rfl⟩
    refine ⟨ξ⁻¹, fun w => ?_, z⁻¹, u⁻¹, inv_mem hu, ?_⟩
    · rw [Units.val_inv_eq_inv_val, map_inv₀]; exact inv_pos.2 (hξ w)
    · simp only [map_inv, mul_inv, inv_pow]
theorem decomp {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : ∀ u ∈ U, dd u 1 ∈ K)
    (hS : ∀ s : FiniteAdelicGL2₂ F, s.val.det = 1 → ∃ γ : GL (Fin 2) F, γ.val.det = 1 ∧ (ι γ)⁻¹ * s ∈ K) {g : FiniteAdelicGL2₂ F} (hg : dt g ∈ PositiveSquaresIdeleSubgroup U) :
    ∃ (γ : GL (Fin 2) F) (z : (FiniteAdeles₄ F)ˣ), ∃ u ∈ K, HasTotallyPositiveDet₂ γ ∧ g = ι γ * dd z z * u := by
  obtain ⟨ξ, hξ, z, u0, hu0, e⟩ := hg
  have h1 : ((dd z z)⁻¹ * (ι (dd ξ 1))⁻¹ * g * (dd u0 1)⁻¹ : FiniteAdelicGL2₂ F).val.det = 1 := by
    have : dt ((dd z z)⁻¹ * (ι (dd ξ 1))⁻¹ * g * (dd u0 1)⁻¹ : FiniteAdelicGL2₂ F) = 1 := by
      simp only [map_mul, map_inv, e, adelicEmbedding_diagonal, dt_dd_eq_mul, mul_one, map_one]
      rw [pow_two]
      group
    exact congrArg Units.val this
  obtain ⟨γ, hγ, hκ⟩ := hS _ h1
  refine ⟨dd ξ 1 * γ, z, _, mul_mem hκ (hK _ hu0), ?_, ?_⟩
  · intro w; rw [Units.val_mul, det_mul, hγ, mul_one, det_diagonal_units]; simpa using hξ w
  · rw [map_mul, mul_assoc (ι (dd ξ 1)) (ι γ), (sc_comm z (ι γ)).symm]
    group
end SolubleTowers.AdelicCoefficientSystems
end
end
section
open NumberField Matrix AutomorphicRepresentationsGL Topology
open AdelicSymplecticBasics (toV Fv)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
open H
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
theorem cE (i j : Fin 2) : Continuous fun u : FiniteAdelicGL2₂ F => u.val i j := Continuous.matrix_elem Units.continuous_val i j
theorem continuous_adelic_det : Continuous (dt : FiniteAdelicGL2₂ F → (FiniteAdeles₄ F)ˣ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Continuous.matrix_det Units.continuous_val
  · have : (fun u : FiniteAdelicGL2₂ F => ((dt u)⁻¹ : (FiniteAdeles₄ F)ˣ).val) = fun u => (u⁻¹).val.det := funext fun u => by
      rw [← map_inv]; rfl
    show Continuous fun u : FiniteAdelicGL2₂ F => ((dt u)⁻¹ : (FiniteAdeles₄ F)ˣ).val
    rw [this]
    exact Continuous.matrix_det (Units.continuous_val.comp continuous_inv)
theorem nat_ne (hN : 0 < N) (v : AdelicSymplecticBasics.Pl F) : (N : Fv F v) ≠ 0 := by
  have : toV v (N : F) ≠ 0 := (map_ne_zero _).2 (Nat.cast_ne_zero.2 hN.ne')
  simpa using this
theorem le_iff (hN : 0 < N) (x : FiniteAdeles₄ F) : (∀ v, ‖ev v x‖ ≤ ‖(N : Fv F v)‖) ↔ algebraMap F (FiniteAdeles₄ F) ((N : F)⁻¹) * x ∈ IntegralFiniteAdeles₃ F := by
  refine forall_congr' fun v => ?_
  have h0 := norm_pos_iff.2 (nat_ne hN v)
  rw [map_mul, ev_alg, norm_mul, map_inv₀, map_natCast, norm_inv, inv_mul_le_iff₀ h0, mul_one]
theorem K0_open (hN : 0 < N) : IsOpen {u : FiniteAdelicGL2₂ F | K0 N u} := by
  have e : {u : FiniteAdelicGL2₂ F | K0 N u} = (⋂ i, ⋂ j, {u : FiniteAdelicGL2₂ F | u.val i j ∈ IntegralFiniteAdeles₃ F}) ∩ {u | algebraMap F (FiniteAdeles₄ F) ((N : F)⁻¹) * u.val 1 0 ∈ IntegralFiniteAdeles₃ F} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, ← le_iff hN]
    rfl
  rw [e]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_integralFiniteAdeles₄.preimage (cE i j)) ?_
  exact isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul (cE 1 0))
theorem isOpen_levelSubgroup_det {U : Subgroup (FiniteAdeles₄ F)ˣ} (hU) (hUo : IsOpen (U : Set (FiniteAdeles₄ F)ˣ)) (hN : 0 < N) : IsOpen (LevelSubgroupWithDeterminantIn U hU N : Set (FiniteAdelicGL2₂ F)) :=
  (K0_open hN).inter (hUo.preimage continuous_adelic_det)
theorem hs_fin {U : Subgroup (FiniteAdeles₄ F)ˣ} (hUo : IsOpen (U : Set (FiniteAdeles₄ F)ˣ)) : (PositiveSquaresIdeleSubgroup U).FiniteIndex := by
  let W : Subgroup (IdeleGroup₃ F) :=
    { carrier := {a | (∀ w, 0 < (a.1.1 w : ℝ)) ∧ ∃ z, ∃ u ∈ U, a.2 = z ^ 2 * u}
      mul_mem' := by
        rintro a b ⟨ha, z, u, hu, e⟩ ⟨hb, z', u', hu', e'⟩
        refine ⟨fun w => ?_, z * z', u * u', mul_mem hu hu', ?_⟩
        · simpa using mul_pos (ha w) (hb w)
        · rw [Prod.snd_mul, e, e', mul_pow]; ac_rfl
      one_mem' := ⟨fun w => by simp, 1, 1, one_mem _, by simp⟩
      inv_mem' := by
        rintro a ⟨ha, z, u, hu, e⟩
        refine ⟨fun w => ?_, z⁻¹, u⁻¹, inv_mem hu, ?_⟩
        · simpa using ha w
        · rw [Prod.snd_inv, e, mul_inv, inv_pow] }
  let Z : Subgroup (IdeleGroup₃ F) := (WeilDeligneTheory.principalIdele₄ F).range ⊔ W
  have hY : IsOpen {a : IdeleGroup₃ F | (∀ w, 0 < (a.1.1 w : ℝ)) ∧ a.2 ∈ U} := by
    have h1 : IsOpen {x : RP F → ℝˣ | ∀ w, 0 < (x w : ℝ)} := by
      have : {x : RP F → ℝˣ | ∀ w, 0 < (x w : ℝ)} = ⋂ w, {x | 0 < (x w : ℝ)} := by ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (Units.continuous_val.comp (continuous_apply w))
    exact (h1.preimage (continuous_fst.comp continuous_fst)).inter (hUo.preimage continuous_snd)
  have hZ : IsOpen (Z : Set (IdeleGroup₃ F)) := by
    refine Subgroup.isOpen_of_mem_nhds Z (g := 1) (Filter.mem_of_superset (hY.mem_nhds ?_) fun a ha => ?_)
    · exact ⟨fun w => by simp, one_mem _⟩
    · exact (le_sup_right : W ≤ Z) ⟨ha.1, 1, a.2, ha.2, by simp⟩
  have hf : Z.FiniteIndex := (ClassFieldsTheory.openSub F Z hZ).2.2.1 le_sup_left
  have h := Subgroup.relIndex_comap_ne_zero (MonoidHom.inr ((RP F → ℝˣ) × (CP F → ℂˣ)) (FiniteAdeles₄ F)ˣ) (J := Z) (K := ⊤)
    (by rw [Subgroup.relIndex_top_right]; exact hf.index_ne_zero)
  rw [Subgroup.comap_top, Subgroup.relIndex_top_right] at h
  haveI : (Z.comap (MonoidHom.inr ((RP F → ℝˣ) × (CP F → ℂˣ)) (FiniteAdeles₄ F)ˣ)).FiniteIndex := ⟨h⟩
  refine Subgroup.finiteIndex_of_le (H := Z.comap (MonoidHom.inr ((RP F → ℝˣ) × (CP F → ℂˣ)) (FiniteAdeles₄ F)ˣ)) fun y hy => ?_
  obtain ⟨a, ⟨ξ, rfl⟩, b, ⟨hb, z, u, hu, e⟩, hab⟩ := Subgroup.mem_sup.1 hy
  refine ⟨ξ, fun w => ?_, z, u, hu, ?_⟩
  · have h1 := congrArg (fun a : IdeleGroup₃ F => ((a.1.1 w : ℝˣ) : ℝ)) hab
    have h2 := hb w
    have h3 : reE w (ξ : F) * (b.1.1 w : ℝ) = 1 := h1
    exact (mul_pos_iff_of_pos_right h2).1 (by rw [h3]; exact one_pos)
  · have h1 := congrArg Prod.snd hab
    have h2 : ie ξ * b.2 = y := h1
    rw [← h2, e, mul_assoc]
end SolubleTowers.AdelicCoefficientSystems
end
end
section
open NumberField IsDedekindDomain Matrix AutomorphicRepresentationsGL
open AdelicSymplecticBasics (toV Fv)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
open H
structure Dat (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (w : ℕ) where
  U : Subgroup (FiniteAdeles₄ F)ˣ
  hU : ∀ u ∈ U, ∀ v, ‖ev v u.val‖ = 1
  hUo : IsOpen (U : Set (FiniteAdeles₄ F)ˣ)
  hsq : ∀ (ξ : Fˣ) (z : (FiniteAdeles₄ F)ˣ), ie ξ * z ^ 2 ∈ U → IsSquare ξ
  N : ℕ
  hN : 0 < N
  hw : 2 ∣ w
  c : (FiniteAdeles₄ F)ˣ → F → ℂ
  ex : ∀ γ : GL (Fin 2) F, γ.val.det = 1 → ∃ c', HasPolynomialGrowthCoeffs c' ∧ R w γ (ser c') (ser (c 1))
  gr : ∀ t, HasPolynomialGrowthCoeffs (c t)
  rk : ∀ (t : (FiniteAdeles₄ F)ˣ) (γ : GL (Fin 2) F), γ.val.det = 1 → K0 N ((ι γ)⁻¹ * dd t t⁻¹) → R w γ (ser (((ab t : ℝ) : ℂ) ^ w • c t)) (ser (c 1))
  sa : ∀ K : Subgroup (FiniteAdelicGL2₂ F), IsOpen (K : Set (FiniteAdelicGL2₂ F)) → ∀ s : FiniteAdelicGL2₂ F, s.val.det = 1 → ∃ γ : GL (Fin 2) F, γ.val.det = 1 ∧ (ι γ)⁻¹ * s ∈ K
  uq : ∀ c c' : F → ℂ, HasPolynomialGrowthCoeffs c → HasPolynomialGrowthCoeffs c' → (∀ z, Up z → ser c z = ser c' z) → c = c'
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {w : ℕ} (D : Dat F w)
namespace Dat
abbrev K : Subgroup (FiniteAdelicGL2₂ F) := LevelSubgroupWithDeterminantIn D.U D.hU D.N
theorem K_open : IsOpen (D.K : Set (FiniteAdelicGL2₂ F)) := isOpen_levelSubgroup_det _ D.hUo D.hN
abbrev θ : Pt F → ℂ := ser (D.c 1)
theorem totallyPositiveDet_of_det_eq_one {δ : GL (Fin 2) F} (h : δ.val.det = 1) : HasTotallyPositiveDet₂ δ := fun v => by rw [h]; simp
theorem ab_one : ab (1 : (FiniteAdeles₄ F)ˣ) = 1 := finiteIdelicNorm_one
include D in
theorem R_sc' (η : Fˣ) (f : Pt F → ℂ) : R w (dd η η : GL (Fin 2) F) f f := by
  obtain ⟨m, hm⟩ := D.hw
  rw [hm]; exact R_sc m η f
theorem stab {δ : GL (Fin 2) F} (hδ : HasTotallyPositiveDet₂ δ) {s : (FiniteAdeles₄ F)ˣ} (h : ι δ * dd s s ∈ D.K) : R w δ D.θ D.θ := by
  have h1 : ie (dt δ) * s ^ 2 ∈ D.U := by
    have := h.2
    rwa [map_mul, dt_iota_eq_ie_dt, dt_dd_eq_mul, ← pow_two] at this
  obtain ⟨η, he⟩ := D.hsq _ _ h1
  let δ₁ : GL (Fin 2) F := dd η⁻¹ η⁻¹ * δ
  have hd1 : dt δ₁ = 1 := by
    simp only [δ₁, map_mul, dt_dd_eq_mul, he]; group
  have hv1 : δ₁.val.det = 1 := congrArg Units.val hd1
  have he1 : ι δ₁ * dd (s * ie η) (s * ie η) = ι δ * dd s s := by
    simp only [δ₁, map_mul, adelicEmbedding_diagonal]
    rw [map_inv, mul_comm s, ← diagonal_mul_diagonal_units (ie η) (ie η) s s, mul_assoc, ← mul_assoc _ (dd (ie η) _), ← sc_comm (ie η) (ι δ), ← mul_assoc, ← mul_assoc, diagonal_mul_diagonal_units]
    simp [diagonal_one_one]
  have hc : ∀ v, ‖ev v (s * ie η).val‖ = 1 := fun v => by
    have h2 : (s * ie η) ^ 2 ∈ D.U := by
      have := h.2
      rw [← he1, map_mul, dt_iota_eq_ie_dt, hd1, dt_dd_eq_mul, map_one, one_mul, ← pow_two] at this
      exact this
    have h3 := D.hU _ h2 v
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  have hc' : ∀ v, ‖ev v ((s * ie η)⁻¹).val‖ = 1 := fun v => by
    have := nrm_mul_inv (s * ie η) v
    rwa [hc, one_mul] at this
  have hk : K0 D.N (ι δ₁) := by
    have := K0_sc (N := D.N) h.1 hc'
    rwa [← he1, mul_assoc, ← diagonal_units_inv, mul_inv_cancel, mul_one] at this
  have h2 := D.rk 1 δ₁⁻¹ (by
    have : dt δ₁⁻¹ = 1 := by rw [map_inv, hd1, inv_one]
    exact congrArg Units.val this) (by
    have e : (ι δ₁⁻¹)⁻¹ * dd 1 1⁻¹ = ι δ₁ := by rw [inv_one, diagonal_one_one, mul_one, map_inv, inv_inv]
    rwa [e])
  rw [ab_one] at h2
  simp only [Complex.ofReal_one, one_pow, one_smul] at h2
  have h3 := R.inv (totallyPositiveDet_of_det_eq_one (by
    have : dt δ₁⁻¹ = 1 := by rw [map_inv, hd1, inv_one]
    exact congrArg Units.val this)) h2
  rw [inv_inv] at h3
  have h4 := R.mul (positiveDet_sc η) (totallyPositiveDet_of_det_eq_one hv1) (D.R_sc' η D.θ) h3
  have e : dd η η * δ₁ = δ := by
    simp only [δ₁]; rw [← mul_assoc, diagonal_mul_diagonal_units]; simp [diagonal_one_one]
  rwa [e] at h4
def IsCoefficientSystemAt (g : FiniteAdelicGL2₂ F) (c : F → ℂ) : Prop := HasPolynomialGrowthCoeffs c ∧ ∃ (γ : GL (Fin 2) F) (z : (FiniteAdeles₄ F)ˣ), ∃ u ∈ D.K, HasTotallyPositiveDet₂ γ ∧ g = ι γ * dd z z * u ∧ R w γ (ser c) D.θ
variable {D}
theorem chain {g : FiniteAdelicGL2₂ F} {c c'' : F → ℂ} {δ : GL (Fin 2) F} (hδ : HasTotallyPositiveDet₂ δ) (h : D.IsCoefficientSystemAt g c) (h' : D.IsCoefficientSystemAt (ι δ * g) c'') : R w δ (ser c'') (ser c) := by
  obtain ⟨-, γ, z, u, hu, hγ, rfl, r⟩ := h
  obtain ⟨-, γ', z', u', hu', hγ', e, r'⟩ := h'
  have hε : HasTotallyPositiveDet₂ (γ'⁻¹ * δ * γ) := (hγ'.inv.mul hδ).mul hγ
  have hm : ι (γ'⁻¹ * δ * γ) * dd (z * z'⁻¹) (z * z'⁻¹) ∈ D.K := by
    have e2 : ι (γ'⁻¹ * δ * γ) * dd (z * z'⁻¹) (z * z'⁻¹) = u' * u⁻¹ := by
      have e3 : ι δ * ι γ * dd z z = ι γ' * dd z' z' * u' * u⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, ← e]; group
      rw [← diagonal_mul_diagonal_units, map_mul, map_mul, map_inv, ← diagonal_units_inv, ← mul_assoc, mul_assoc (ι γ')⁻¹, mul_assoc (ι γ')⁻¹ , e3]
      rw [mul_assoc (ι γ'), mul_assoc (ι γ'), inv_mul_cancel_left, mul_assoc (dd z' z') u', sc_comm z' (u' * u⁻¹), mul_inv_cancel_right]
    rw [e2]; exact mul_mem hu' (inv_mem hu)
  have r3 := (r'.mul hγ' hε (D.stab hε hm)).mul (hγ'.mul hε) hγ.inv (R.inv hγ r)
  have e4 : γ' * (γ'⁻¹ * δ * γ) * γ⁻¹ = δ := by group
  rwa [e4] at r3
theorem IsCoefficientSystemAt.uniq {g : FiniteAdelicGL2₂ F} {c c' : F → ℂ} (h : D.IsCoefficientSystemAt g c) (h' : D.IsCoefficientSystemAt g c') : c = c' := by
  have h2 : D.IsCoefficientSystemAt (ι 1 * g) c' := by rwa [map_one, one_mul]
  have := chain HasTotallyPositiveDet₂.one h h2
  exact (D.uq _ _ h'.1 h.1 fun z hz => R.eq this hz).symm
theorem IsCoefficientSystemAt.right {g : FiniteAdelicGL2₂ F} {c : F → ℂ} (h : D.IsCoefficientSystemAt g c) {k : FiniteAdelicGL2₂ F} (hk : k ∈ D.K) : D.IsCoefficientSystemAt (g * k) c := by
  obtain ⟨h0, γ, z, u, hu, hγ, rfl, r⟩ := h
  exact ⟨h0, γ, z, u * k, mul_mem hu hk, hγ, by group, r⟩
theorem IsCoefficientSystemAt.cen {g : FiniteAdelicGL2₂ F} {c : F → ℂ} (h : D.IsCoefficientSystemAt g c) (s : (FiniteAdeles₄ F)ˣ) : D.IsCoefficientSystemAt (dd s s * g) c := by
  obtain ⟨h0, γ, z, u, hu, hγ, rfl, r⟩ := h
  refine ⟨h0, γ, s * z, u, hu, hγ, ?_, r⟩
  rw [← diagonal_mul_diagonal_units, ← mul_assoc, ← mul_assoc, sc_comm s (ι γ), mul_assoc (ι γ)]
variable (D)
theorem exR {γ : GL (Fin 2) F} (hγ : HasTotallyPositiveDet₂ γ) : ∃ c, HasPolynomialGrowthCoeffs c ∧ R w γ (ser c) D.θ := by
  let ξ : Fˣ := dt γ
  have hξ : Pos (ξ : F) := hγ
  have h1 : ((dd ξ 1)⁻¹ * γ : GL (Fin 2) F).val.det = 1 := by
    have : dt ((dd ξ 1)⁻¹ * γ : GL (Fin 2) F) = 1 := by
      simp only [map_mul, map_inv, dt_dd_eq_mul, mul_one, ξ]; group
    exact congrArg Units.val this
  obtain ⟨c', g', r⟩ := D.ex _ h1
  refine ⟨DiagonalAutomorphyConstant w ξ • dl ξ c', gr_smul _ (growth_dilate g' hξ), ?_⟩
  have := (R_dil w (ξ := ξ) c').mul (PG_dd_one_of_pos hξ) (totallyPositiveDet_of_det_eq_one h1) r
  rwa [mul_inv_cancel_left] at this
theorem exists_decomposition_of_det_mem {g : FiniteAdelicGL2₂ F} (hg : dt g ∈ PositiveSquaresIdeleSubgroup D.U) : ∃ c, D.IsCoefficientSystemAt g c := by
  obtain ⟨γ, z, u, hu, hγ, e⟩ := decomp (fun u hu => dd_one_mem_Kp_of_mem (hU := D.hU) (N := D.N) hu) (D.sa _ D.K_open) hg
  obtain ⟨c, g', r⟩ := D.exR hγ
  exact ⟨c, g', γ, z, u, hu, hγ, e, r⟩
def b0 (g : FiniteAdelicGL2₂ F) : F → ℂ := if h : ∃ c, D.IsCoefficientSystemAt g c then h.choose else 0
theorem b0_spec {g : FiniteAdelicGL2₂ F} (hg : dt g ∈ PositiveSquaresIdeleSubgroup D.U) : D.IsCoefficientSystemAt g (D.b0 g) := by
  have h := D.exists_decomposition_of_det_mem hg
  rw [b0, dif_pos h]; exact h.choose_spec
variable {D}
theorem b0_eq {g : FiniteAdelicGL2₂ F} {c : F → ℂ} (h : D.IsCoefficientSystemAt g c) : D.b0 g = c := by
  have h' : ∃ c, D.IsCoefficientSystemAt g c := ⟨c, h⟩
  rw [b0, dif_pos h']; exact h'.choose_spec.uniq h
end Dat
end SolubleTowers.AdelicCoefficientSystems
end
end
section
open NumberField IsDedekindDomain Matrix AutomorphicRepresentationsGL
open AdelicSymplecticBasics (toV Fv)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
open H
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {w : ℕ} (D : Dat F w)
namespace Dat
abbrev Q : Type := (FiniteAdeles₄ F)ˣ ⧸ PositiveSquaresIdeleSubgroup D.U
def tau (y : (FiniteAdeles₄ F)ˣ) : (FiniteAdeles₄ F)ˣ := (QuotientGroup.mk y : D.Q).out
theorem tau_mem (y : (FiniteAdeles₄ F)ˣ) : (D.tau y)⁻¹ * y ∈ PositiveSquaresIdeleSubgroup D.U := QuotientGroup.eq.1 (Quotient.out_eq' (QuotientGroup.mk y : D.Q))
theorem tau_eq {y y' : (FiniteAdeles₄ F)ˣ} (h : y⁻¹ * y' ∈ PositiveSquaresIdeleSubgroup D.U) : D.tau y = D.tau y' := by
  unfold tau; rw [QuotientGroup.eq.2 h]
abbrev T (g : FiniteAdelicGL2₂ F) : FiniteAdelicGL2₂ F := dd (D.tau (dt g)) 1
theorem in0 (g : FiniteAdelicGL2₂ F) : dt (g * (D.T g)⁻¹) ∈ PositiveSquaresIdeleSubgroup D.U := by
  have := D.tau_mem (dt g)
  rwa [map_mul, map_inv, dt_dd_eq_mul, mul_one, mul_comm]
def b : FourierCoefficientFamily F := fun g => ((√(ab (D.tau (dt g))) : ℝ) : ℂ) ^ w • D.b0 (g * (D.T g)⁻¹)
def Kf : Subgroup (FiniteAdelicGL2₂ F) := ⨅ q : D.Q, D.K.comap (MulAut.conj (dd q.out 1 : FiniteAdelicGL2₂ F)).toMonoidHom
theorem mem_Kf {u : FiniteAdelicGL2₂ F} : u ∈ D.Kf ↔ ∀ q : D.Q, (dd q.out 1 : FiniteAdelicGL2₂ F) * u * (dd q.out 1 : FiniteAdelicGL2₂ F)⁻¹ ∈ D.K := by
  simp [Kf, Subgroup.mem_iInf, MulAut.conj_apply]
theorem Kf_open : IsOpen (D.Kf : Set (FiniteAdelicGL2₂ F)) := by
  have : Finite D.Q := by
    have := hs_fin D.hUo
    exact Subgroup.finite_quotient_of_finiteIndex
  rw [Kf, Subgroup.coe_iInf]
  refine isOpen_iInter_of_finite fun q => ?_
  exact D.K_open.preimage (f := fun y : FiniteAdelicGL2₂ F => (dd q.out 1 : FiniteAdelicGL2₂ F) * y * (dd q.out 1 : FiniteAdelicGL2₂ F)⁻¹) (by fun_prop)
theorem U_le {u : (FiniteAdeles₄ F)ˣ} (h : u ∈ D.U) : u ∈ PositiveSquaresIdeleSubgroup D.U := ⟨1, fun w => by simp, 1, u, h, by simp⟩
theorem iota_mem {δ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ δ) : ie (dt δ) ∈ PositiveSquaresIdeleSubgroup D.U := ⟨dt δ, h, 1, 1, one_mem _, by simp⟩
theorem mf : IsParallelWeightModularForm w D.b := by
  refine ⟨fun g => gr_smul _ (D.b0_spec (D.in0 g)).1, fun δ hδ g z hz => ?_⟩
  have e : D.tau (dt (ι δ * g)) = D.tau (dt g) := (D.tau_eq (by
    rw [map_mul, dt_iota_eq_ie_dt, mul_comm (ie _), inv_mul_cancel_left]
    exact D.iota_mem hδ)).symm
  have h1 := D.b0_spec (D.in0 g)
  have h2 := D.b0_spec (D.in0 (ι δ * g))
  rw [T, e, ← T, mul_assoc] at h2
  have r := chain hδ h1 h2
  simp only [b]
  rw [e, T, e, ← T, mul_assoc]
  exact r.smul _ z hz
theorem right_inv {u : FiniteAdelicGL2₂ F} (hu : u ∈ D.Kf) (g : FiniteAdelicGL2₂ F) : D.b (g * u) = D.b g := by
  have hq := D.mem_Kf.1 hu (QuotientGroup.mk (dt g))
  have hU : dt u ∈ D.U := by
    have := hq.2
    simpa using this
  have e : D.tau (dt (g * u)) = D.tau (dt g) := (D.tau_eq (by
    rw [map_mul, inv_mul_cancel_left]; exact D.U_le hU)).symm
  simp only [b]
  rw [e, T, e, ← T]
  have h1 := (D.b0_spec (D.in0 g)).right hq
  have e2 : g * (D.T g)⁻¹ * ((dd (QuotientGroup.mk (dt g) : D.Q).out 1 : FiniteAdelicGL2₂ F) * u * (dd (QuotientGroup.mk (dt g) : D.Q).out 1 : FiniteAdelicGL2₂ F)⁻¹) = g * u * (D.T g)⁻¹ := by
    show g * (D.T g)⁻¹ * (D.T g * u * (D.T g)⁻¹) = _
    group
  rw [e2] at h1
  rw [b0_eq h1]
theorem cen (s : (FiniteAdeles₄ F)ˣ) (g : FiniteAdelicGL2₂ F) : D.b (dd s s * g) = D.b g := by
  have e : D.tau (dt (dd s s * g)) = D.tau (dt g) := (D.tau_eq (by
    rw [map_mul, dt_dd_eq_mul, mul_comm, mul_inv_cancel_right]
    exact ⟨1, fun w => by simp, s, 1, one_mem _, by simp [pow_two]⟩)).symm
  simp only [b]
  rw [e, T, e, ← T]
  have h1 := (D.b0_spec (D.in0 g)).cen s
  rw [← mul_assoc] at h1
  rw [b0_eq h1]
end Dat
end SolubleTowers.AdelicCoefficientSystems
end
end
section
open NumberField IsDedekindDomain Matrix AutomorphicRepresentationsGL
open AdelicSymplecticBasics (toV Fv)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
open H
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {w : ℕ} (D : Dat F w)
theorem ab_eq (y : (FiniteAdeles₄ F)ˣ) : ab y = abF y := rfl
def Q0 (ξ : Fˣ) : ℝ := ∏ v, √(reE v (ξ : F))
theorem Q0_pos {ξ : Fˣ} (h : Pos (ξ : F)) : 0 < Q0 ξ := Finset.prod_pos fun v _ => Real.sqrt_pos.2 (h v)
theorem diagonalAutomorphyConstant_eq_inv_pow (k) (ξ : Fˣ) : DiagonalAutomorphyConstant k ξ = (((Q0 ξ)⁻¹ : ℝ) : ℂ) ^ k := by
  simp only [DiagonalAutomorphyConstant, Q0]
  rw [Finset.prod_inv_distrib]
  push_cast
  rfl
theorem ab_rat {ξ : Fˣ} (h : Pos (ξ : F)) : ab (ie ξ) = ((Q0 ξ)⁻¹) ^ 2 := by
  have h1 := ideleNorm_principal_eq_one ξ
  rw [ideleNorm_eq_prod] at h1
  have : IsEmpty (CP F) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)⟩
  have h2 : ∏ v : RP F, |((principalIdele₂ F ξ).1.1 v : ℝ)| = Q0 ξ ^ 2 := by
    rw [Q0, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.sq_sqrt (h v).le]
    exact abs_of_pos (h v)
  rw [h2, Fintype.prod_empty, mul_one] at h1
  have h3 := (Q0_pos h).ne'
  rw [ab_eq, inv_pow]
  exact eq_inv_of_mul_eq_one_right h1
namespace Dat
theorem scal {t y z : (FiniteAdeles₄ F)ˣ} {ξ : Fˣ} {u : (FiniteAdeles₄ F)ˣ} (hξ : Pos (ξ : F)) (hu : u ∈ D.U) (e : t⁻¹ * y = ie ξ * z ^ 2 * u) :
    ((√(ab t) : ℝ) : ℂ) ^ w * DiagonalAutomorphyConstant w ξ * ((ab z : ℝ) : ℂ) ^ w = ((√(ab y) : ℝ) : ℂ) ^ w := by
  have hy : y = t * (ie ξ * z ^ 2 * u) := by rw [← e, mul_inv_cancel_left]
  have hu1 : ab u = 1 := by
    have h := (mem_integralFiniteAdeleUnits_iff.2 (D.hU u hu))
    exact finiteIdeleNorm_eq_one_of_integral h.1 h.2
  have ht := finiteIdeleNorm_pos₂ t
  have hz := finiteIdeleNorm_pos₂ z
  have hq := Q0_pos hξ
  have h1 : ab y = (√(ab t) * (Q0 ξ)⁻¹ * ab z) ^ 2 := by
    have hp : abF (z ^ 2) = abF z ^ 2 := by rw [pow_two, finiteIdelicNorm_mul, pow_two]
    rw [mul_pow, mul_pow, Real.sq_sqrt ((ab_eq t).symm ▸ ht.le), ← ab_rat hξ, hy]
    simp only [ab_eq, finiteIdelicNorm_mul, hp]
    rw [ab_eq] at hu1
    rw [hu1]; ring
  have h2 : √(ab y) = √(ab t) * (Q0 ξ)⁻¹ * ab z := by
    rw [h1]
    exact Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_pos.2 hq).le) ((ab_eq z).symm ▸ hz.le))
  rw [h2, diagonalAutomorphyConstant_eq_inv_pow]
  push_cast
  rw [mul_pow, mul_pow]
theorem val (y : (FiniteAdeles₄ F)ˣ) : ∃ (z : (FiniteAdeles₄ F)ˣ) (ξ : Fˣ), Pos (ξ : F) ∧ D.b (dd y 1) = ((√(ab y) : ℝ) : ℂ) ^ w • dl ξ (D.c z) := by
  have e0 : dt (dd y 1 : FiniteAdelicGL2₂ F) = y := by rw [dt_dd_eq_mul, mul_one]
  obtain ⟨ξ, hξ, z, u, hu, e⟩ := D.tau_mem y
  obtain ⟨t, ht⟩ : ∃ t, t = D.tau y := ⟨_, rfl⟩
  rw [← ht] at e
  have hdz : (dd z z⁻¹ : FiniteAdelicGL2₂ F).val.det = 1 := by
    have : dt (dd z z⁻¹ : FiniteAdelicGL2₂ F) = 1 := by rw [dt_dd_eq_mul, mul_inv_cancel]
    exact congrArg Units.val this
  obtain ⟨γ, hγ, hκ⟩ := D.sa _ D.K_open _ hdz
  have r := D.rk z γ hγ hκ.1
  have hD : D.IsCoefficientSystemAt (dd y 1 * (dd t 1)⁻¹) (DiagonalAutomorphyConstant w ξ • dl ξ (((ab z : ℝ) : ℂ) ^ w • D.c z)) := by
    refine ⟨gr_smul _ (growth_dilate (gr_smul _ (D.gr z)) hξ), dd ξ 1 * γ, z, (ι γ)⁻¹ * dd z z⁻¹ * dd u 1, mul_mem hκ (dd_one_mem_Kp_of_mem hu),
      (PG_dd_one_of_pos hξ).mul (totallyPositiveDet_of_det_eq_one hγ), ?_, (R_dil w _).mul (PG_dd_one_of_pos hξ) (totallyPositiveDet_of_det_eq_one hγ) r⟩
    have h2 : ∀ A b X Y : FiniteAdelicGL2₂ F, A * b * dd z z * (b⁻¹ * X * Y) = A * dd z z * X * Y := fun A b X Y => by
      rw [mul_assoc A b, (sc_comm z b).symm]; group
    rw [map_mul, h2, adelicEmbedding_diagonal, diagonal_units_inv, map_one, diagonal_mul_diagonal_units, diagonal_mul_diagonal_units, diagonal_mul_diagonal_units, diagonal_mul_diagonal_units]
    have h3 : y * t⁻¹ = ie ξ * 1 * z * z * u := by
      rw [mul_comm, e, pow_two, mul_one]; simp only [mul_assoc]
    rw [h3]
    simp
  have hb : D.b (dd y 1) = ((√(ab t) : ℝ) : ℂ) ^ w • D.b0 (dd y 1 * (dd t 1)⁻¹) := by
    simp only [b, T, e0]; rw [← ht]
  refine ⟨z, ξ, hξ, ?_⟩
  rw [hb, b0_eq hD, ← D.scal hξ hu e]
  funext η
  simp only [Pi.smul_apply, dl, smul_eq_mul]
  ring
end Dat
end SolubleTowers.AdelicCoefficientSystems
end
end
section
open NumberField IsDedekindDomain Matrix AutomorphicRepresentationsGL
open scoped Classical
noncomputable section
namespace SolubleTowers.H
open SolubleTowers.AdelicCoefficientSystems
theorem cycS : CyclotomicFormAutomorphism := SolubleTowers.AdelicCoefficientSystems.cycS
theorem thE (hP : ThP) (hA : ThetaSeriesSL2Stable) (hK : ThK) (hC : CyclotomicFormAutomorphism) (hS : StrongApproximationReduction) (hQ : OpenSubgroupDetectsSquares) (hR : FourierSeriesBasicProperties) : ThE := by
  intro F _ _ _ p hp
  obtain ⟨A, S, hPD, -, -, -, hL⟩ := hC p hp
  obtain ⟨N, hN, hk⟩ := hK F (p - 1) S hPD
  obtain ⟨U, hUo, hU, hsq⟩ := hQ F
  have h8 := pd8 hPD
  have hcard : Fintype.card (Fin (p - 1) × Fin 8) = 2 * (4 * (p - 1)) := by simp; ring
  obtain ⟨hP1, -⟩ := hP F _ (S8 S) (4 * (p - 1)) h8 hcard
  let D : Dat F (4 * (p - 1)) :=
    { U := U, hU := hU, hUo := hUo, hsq := hsq, N := N, hN := hN, hw := ⟨2 * (p - 1), by ring⟩
      c := fun t => cf (S8 S) (lat _ t)
      ex := fun γ hd => by
        obtain ⟨φ', hφ, r⟩ := hA F _ (S8 S) (4 * (p - 1)) (lat _ 1) h8 hcard (hL F 1).1 γ hd
        exact ⟨cf (S8 S) φ', (hP1 _ hφ).1, r⟩
      gr := fun t => (hP1 _ (hL F t).1).1
      rk := fun t γ hd hk' z hz => by
        rw [ser_smul]
        exact hk t γ hd hk' z hz
      sa := fun K h => (hS F K h).1
      uq := (hR F).2.1 }
  refine ⟨D.b, D.Kf, D.mf, D.Kf_open, fun u hu g => D.right_inv hu g, fun s g => D.cen s g, fun y => ?_⟩
  obtain ⟨z, ξ, hξ, e⟩ := D.val y
  refine ⟨?_, fun η hη => ?_⟩
  · rw [e]
    show _ * cf (S8 S) (lat _ z) ((ξ : F) * 0) = _
    rw [mul_zero, (hL F z).2.1, mul_one]
  · obtain ⟨m, hm⟩ := (hL F z).2.2 ((ξ : F) * η) (mul_ne_zero ξ.ne_zero hη)
    refine ⟨m, ?_⟩
    rw [e]
    show _ * cf (S8 S) (lat _ z) ((ξ : F) * η) = _
    rw [hm]
end SolubleTowers.H
end
end
