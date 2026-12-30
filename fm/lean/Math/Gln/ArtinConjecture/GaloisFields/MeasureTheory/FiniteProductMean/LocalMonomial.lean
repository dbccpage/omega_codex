import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LocalPolynomialMean
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FiniteProductMean.ProductInequalities
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FinitePlacesProduct
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGaloisProofs.LocalTraceVariables

theorem primePower_injective {B : Base} (v : B.V) : Function.Injective (fun sk : PlaceSide (B.split v) × ℕ+ => mkP v sk.1 sk.2) := by
  rintro ⟨⟨s, hs⟩, k⟩ ⟨⟨s', hs'⟩, k'⟩ h
  simp only [mkP] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem mem_range_primePower {B : Base} (v : B.V) (p : B.P) :
    p ∈ Set.range (fun sk : PlaceSide (B.split v) × ℕ+ => mkP v sk.1 sk.2) ↔ pl p = v := by
  constructor
  · rintro ⟨sk, rfl⟩; rfl
  · intro h
    rcases p with ⟨⟨w, s, k⟩, hp⟩
    simp only [pl] at h
    subst h
    exact ⟨(⟨s, hp⟩, k), rfl⟩

def nuOf {B : Base} (v : B.V) (μ : B.P →₀ ℕ) : PlaceSide (B.split v) × ℕ+ →₀ ℕ :=
  Finsupp.comapDomain (fun sk : PlaceSide (B.split v) × ℕ+ => mkP v sk.1 sk.2) μ (primePower_injective v).injOn

theorem regroup {B : Base} {M : Type} [CommMonoid M] (P : Finset B.V) (μ : B.P →₀ ℕ)
    (hμ : ∀ p ∈ μ.support, pl p ∈ P) (F : B.P → ℕ → M) :
    μ.prod F = ∏ v ∈ P, (nuOf v μ).prod (fun sk e => F (mkP v sk.1 sk.2) e) := by
  unfold Finsupp.prod
  rw [← Finset.prod_fiberwise_of_maps_to (g := pl) hμ]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [nuOf, Finsupp.comapDomain_support]
  simp only [Finsupp.comapDomain_apply]
  rw [Finset.prod_preimage' (fun sk : PlaceSide (B.split v) × ℕ+ => mkP v sk.1 sk.2) μ.support _
    (fun p => F p (μ p))]
  symm
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, mem_range_primePower]

theorem x_eq {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (v : B.V) (s : PlaceSide (B.split v)) (k : ℕ+) (g : W.K) :
    W.x i (mkP v s k) g = LocalSideVariable W.n (B.split v) (W.ζ i v) s k (g v) := by
  obtain ⟨s, hs⟩ := s
  simp [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, LocalSideVariable, pl, deg, mu, mkP]
  first | done | (split_ifs with h <;> simp [h] at * <;> cases s <;> simp)

theorem measurable_x {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) : Measurable fun g : W.K => W.x i p g := by
  have : BorelSpace (grp W.n (B.split (pl p))) := ⟨rfl⟩
  have e : (fun g : W.K => W.x i p g) = (fun y => LocalSideVariable W.n (B.split (pl p)) (W.ζ i (pl p)) ⟨p.1.2.1, p.2⟩ p.1.2.2 y) ∘
      (fun g : W.K => g (pl p)) := by
    funext g
    exact x_eq W i (pl p) ⟨p.1.2.1, p.2⟩ p.1.2.2 g
  rw [e]
  exact (continuous_PLX₂ _ _ _ _ _).measurable.comp (measurable_pi_apply _)

theorem measurable_lengthFiltration {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (l : ℝ) (f : W.K → ℂ) (hf : f ∈ W.LenK i l) :
    Measurable f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, -, -, rfl⟩ := hx
    unfold mono Finsupp.prod
    exact Finset.measurable_prod _ fun p _ => (measurable_x W i p).pow_const _
  | zero => exact measurable_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.const_smul c

theorem mono_eq {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (P : Finset B.V) (μ : B.P →₀ ℕ)
    (hμ : ∀ p ∈ μ.support, pl p ∈ P) (g : W.K) :
    mono (fun p => W.x i p g) μ = ∏ v ∈ P, localMonomial W.n (B.split v) (W.ζ i v) (nuOf v μ) (g v) := by
  unfold mono localMonomial
  rw [regroup P μ hμ]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [x_eq]

theorem len_eq {B : Base} (P : Finset B.V) (μ : B.P →₀ ℕ) (hμ : ∀ p ∈ μ.support, pl p ∈ P) :
    len μ = ∏ v ∈ P, B.q v ^ localWeightedDegree (nuOf v μ) := by
  unfold len
  rw [regroup P μ hμ (fun p k => nm p ^ k)]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold localWeightedDegree Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun sk _ => ?_
  simp only [nm, pl, deg, mkP]
  rw [← pow_mul]

theorem norm_le_length_of_two_le {B : Base} (hq : ∀ v, 2 ≤ B.q v) (μ : B.P →₀ ℕ) (p : B.P) (hp : p ∈ μ.support) :
    nm p ≤ len μ := by
  have h1 : ∀ r : B.P, 1 ≤ nm r := fun r => Nat.one_le_pow _ _ (by have := hq (pl r); omega)
  unfold len Finsupp.prod
  calc nm p ≤ nm p ^ μ p := Nat.le_self_pow (Finsupp.mem_support_iff.1 hp) _
    _ ≤ ∏ r ∈ μ.support, nm r ^ μ r :=
      Finset.single_le_prod' (f := fun r => nm r ^ μ r) (fun r _ => Nat.one_le_pow _ _ (h1 r)) hp

theorem residueCard_place_le_norm {B : Base} (p : B.P) : B.q (pl p) ≤ nm p :=
  Nat.le_self_pow (PNat.ne_zero _) _

theorem localFactor_eq_onLocalGroup {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (v : B.V) (a : B.P → ℂ) (c : PlaceSide (B.split v) → ℕ+ → ℂ)
    (hac : ∀ (s : PlaceSide (B.split v)) (k : ℕ+), a (mkP v s k) = c s k) (g : W.K) :
    LocalExponentialFactor₂ W i v a g = LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) c (g v) := by
  have hx : ∀ p : {p : B.P // pl p = v}, W.x i p.1 g = W.x i p.1 (Pi.mulSingle v (g v)) := by
    rintro ⟨p, hp⟩
    subst hp
    simp [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, Pi.mulSingle_eq_same]
  have h1 : LocalExponentialFactor₂ W i v a g = LocalExponentialFactor₂ W i v a (Pi.mulSingle v (g v)) := by
    unfold LocalExponentialFactor₂
    congr 2
    exact tsum_congr fun p => by rw [hx p]
  rw [h1, localFactor_mulSingle₂ W i v a c hac]

def p0 {B : Base} (v : B.V) : B.P := mkP v ⟨false, fun h => absurd h (by simp)⟩ 1

theorem nm_p0_eq_q {B : Base} (v : B.V) : nm (p0 v) = B.q v := by
  simp [p0, nm, pl, deg, mkP]

theorem p0_inj {B : Base} : Function.Injective (p0 (B := B)) := by
  intro v w h
  simp only [p0, mkP] at h
  have := congrArg (fun p : B.P => p.1.1) h
  simpa using this

theorem fin_places {B : Base} (hAx : Places.HasBoundedNormMultiplicity B.toPlaces) (l : ℝ) : {v : B.V | (B.q v : ℝ) ≤ l}.Finite := by
  obtain ⟨-, M, hM⟩ := hAx
  have h1 : ∀ m : ℕ, {v : B.V | B.q v = m}.Finite := by
    intro m
    have : {v : B.V | B.q v = m} = p0 ⁻¹' {p : B.P | nm p = m} := by
      ext v; simp [nm_p0_eq_q]
    rw [this]
    exact (hM m).1.preimage p0_inj.injOn
  have h2 : {v : B.V | (B.q v : ℝ) ≤ l} ⊆ ⋃ m ∈ Finset.range (⌊l⌋₊ + 1), {v : B.V | B.q v = m} := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, exists_prop]
    refine ⟨B.q v, ?_, rfl⟩
    have : B.q v ≤ ⌊l⌋₊ := Nat.le_floor hv
    omega
  exact Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => h1 m) h2

theorem card_fiber {B : Base} (hAx : Places.HasBoundedNormMultiplicity B.toPlaces) (M : ℕ) (hM : ∀ m, {p : B.P | nm p = m}.Finite ∧
    {p : B.P | nm p = m}.ncard ≤ M) (P : Finset B.V) (m : ℕ) : (P.filter fun v => B.q v = m).card ≤ M := by
  have h1 : ((P.filter fun v => B.q v = m).image p0 : Set B.P) ⊆ {p : B.P | nm p = m} := by
    intro p hp
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨v, ⟨-, hv⟩, rfl⟩ := hp
    simp [nm_p0_eq_q, hv]
  have h2 := Set.ncard_le_ncard h1 (hM m).1
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ p0_inj] at h2
  exact h2.trans (hM m).2

theorem sum_q2 {B : Base} (hAx : Places.HasBoundedNormMultiplicity B.toPlaces) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Finset B.V,
    ∑ v ∈ P, ((B.q v : ℝ) ^ (-2 : ℝ)) ≤ C := by
  obtain ⟨hq, M, hM⟩ := hAx
  refine ⟨M * 2, by positivity, fun P => ?_⟩
  have e1 : ∀ v, ((B.q v : ℝ) ^ (-2 : ℝ)) = 1 / ((B.q v : ℕ) : ℝ) ^ 2 := by
    intro v
    rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
    norm_cast
  simp only [e1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := B.q) (t := P.image B.q) (fun v hv => Finset.mem_image_of_mem _ hv)]
  have e2 : ∀ m ∈ P.image B.q, ∑ v ∈ P with B.q v = m, 1 / ((B.q v : ℕ) : ℝ) ^ 2 =
      (P.filter fun v => B.q v = m).card * (1 / (m : ℝ) ^ 2) := by
    intro m _
    rw [Finset.sum_congr rfl (g := fun _ => 1 / (m : ℝ) ^ 2) (fun v hv => by
      rw [(Finset.mem_filter.1 hv).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl e2]
  calc ∑ m ∈ P.image B.q, ((P.filter fun v => B.q v = m).card : ℝ) * (1 / (m : ℝ) ^ 2)
      ≤ ∑ m ∈ P.image B.q, (M : ℝ) * (1 / (m : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun m _ => ?_
        gcongr
        exact_mod_cast card_fiber ⟨hq, M, hM⟩ M hM P m
    _ = (M : ℝ) * ∑ m ∈ P.image B.q, (1 / (m : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * (Real.pi ^ 2 / 6) := by
        gcongr
        exact sum_le_hasSum _ (fun m _ => by positivity) hasSum_zeta_two
    _ ≤ (M : ℝ) * 2 := by
        gcongr
        have h1 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le two_ne_zero
        norm_num at h1 ⊢
        linarith
end ArtinGaloisProofs.FinitePlacesProduct
