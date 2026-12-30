import Gln.ArtinConjecture.GaloisFields.MeasureTheory.LocalMean.CoefficientSummability
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalTraceVariables
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6

def mkP {B : Base} (v : B.V) (s : PlaceSide (B.split v)) (k : ℕ+) : B.P := ⟨(v, s.1, k), s.2⟩

theorem conj_primePower {B : Base} (v : B.V) (s : PlaceSide (B.split v)) (k : ℕ+) : bar (mkP v s k) = mkP v (ConjugateSide s) k := by
  by_cases hsp : B.split v
  · have e : ConjugateSide s = ⟨!s.1, fun _ => hsp⟩ := dif_pos hsp
    rw [e]; exact dif_pos hsp
  · have e : ConjugateSide s = s := dif_neg hsp
    rw [e]; exact dif_neg hsp

def eqv {B : Base} (v : B.V) : {p : B.P // pl p = v} ≃ PlaceSide (B.split v) × ℕ+ where
  toFun p := (⟨p.1.1.2.1, fun hs => by rw [← p.2]; exact p.1.2 hs⟩, p.1.1.2.2)
  invFun sk := ⟨mkP v sk.1 sk.2, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨w, s, m⟩, hp⟩, hv⟩
    simp only [pl] at hv
    subst hv
    rfl
  right_inv := by
    rintro ⟨⟨s, hs⟩, m⟩
    rfl

theorem localFactor_mulSingle₂ {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (v : B.V) (a : B.P → ℂ) (c : PlaceSide (B.split v) → ℕ+ → ℂ)
    (hac : ∀ (s : PlaceSide (B.split v)) (k : ℕ+), a (mkP v s k) = c s k) (y : grp W.n (B.split v)) :
    LocalExponentialFactor₂ W i v a (Pi.mulSingle v y) = LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) c y := by
  have e1 : (∑' p : {p : B.P // pl p = v}, a p * W.x i p (Pi.mulSingle v y)) =
      ∑' sk : PlaceSide (B.split v) × ℕ+, c sk.1 sk.2 * LocalSideVariable W.n (B.split v) (W.ζ i v) sk.1 sk.2 y := by
    rw [← (eqv v).symm.tsum_eq]
    refine tsum_congr fun sk => ?_
    obtain ⟨⟨s, hs⟩, k⟩ := sk
    simp only [eqv, Equiv.coe_fn_symm_mk]
    rw [hac ⟨s, hs⟩ k]
    congr 1
    simp [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, LocalSideVariable, pl, deg, mu, mkP, Pi.mulSingle_eq_same]
    first | done | (split_ifs with h <;> simp [h] at *)
  have e2 : (∑' p : {p : B.P // pl p = v}, a p * a (bar p)) =
      ∑' sk : PlaceSide (B.split v) × ℕ+, c sk.1 sk.2 * c (ConjugateSide sk.1) sk.2 := by
    rw [← (eqv v).symm.tsum_eq]
    refine tsum_congr fun sk => ?_
    obtain ⟨⟨s, hs⟩, k⟩ := sk
    simp only [eqv, Equiv.coe_fn_symm_mk]
    rw [hac ⟨s, hs⟩ k]
    congr 1
    rw [conj_primePower, hac]
  unfold LocalExponentialFactor₂ LocalFactorOnLocalGroup
  rw [e1, e2]

theorem term_eq (M : Multiset ℂ) (q k : ℕ) (u d : ℂ) :
    ((M.map (· ^ k)).sum / d) * (((q ^ k : ℕ) : ℂ) ^ (-u)) = (M.map fun β => (β * (q : ℂ) ^ (-u)) ^ k).sum / d := by
  have h : (((q ^ k : ℕ) : ℂ) ^ (-u)) = ((q : ℂ) ^ (-u)) ^ k := by
    rw [Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]
  rw [h, div_mul_eq_mul_div, ← Multiset.sum_map_mul_right]
  exact congrArg (fun M => M.sum / d) (Multiset.map_congr rfl fun β _ => (mul_pow β _ k).symm)

theorem shiftedData_eq_localCoefficient {B : Base} (W : TowerWithFamilies B) {m m' : ℕ} (π : Fin m → B.Form) (ρ : Fin m' → B.Form) (v : B.V)
    (hv : v ∉ W.S) (rA : Fin m → PlaceSide (B.split v) → Multiset ℂ) (rB : Fin m' → PlaceSide (B.split v) → Multiset ℂ)
    (hA : ∀ a (s : PlaceSide (B.split v)) (k : ℕ+), B.dat (π a) (mkP v s k) =
      ((rA a s).map (· ^ (k : ℕ))).sum / (Real.sqrt (k : ℕ) : ℂ))
    (hB : ∀ j (s : PlaceSide (B.split v)) (k : ℕ+), B.dat (ρ j) (mkP v s k) =
      ((rB j s).map (· ^ (k : ℕ))).sum / (Real.sqrt (k : ℕ) : ℂ))
    (z : (Fin m → ℂ) × (Fin m' → ℂ)) (s : PlaceSide (B.split v)) (k : ℕ+) :
    dz W π ρ z (mkP v s k) = PLc (B.q v) rA rB z s k := by
  have hv' : pl (mkP v s k) ∉ W.S := hv
  unfold dz PLc
  simp only [Pi.sub_apply, Finset.sum_apply]
  rw [sub_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sh, TowerWithFamilies.dat, off]
    rw [if_neg hv', hB j s k]
    exact term_eq _ _ _ _ _
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [sh, TowerWithFamilies.dat, off]
    rw [if_neg hv', hA a s k]
    exact term_eq _ _ _ _ _

theorem localMean_eq_one {B : Base} (W : TowerWithFamilies B) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (i : W.Fam) (v : B.V)
    (a : B.P → ℂ) (ha : ∀ p, pl p = v → a p = 0) : LocalFactorMean W i v a = 1 := by
  have := hp
  have h1 : ∀ g, LocalExponentialFactor₂ W i v a g = 1 := by
    intro g
    unfold LocalExponentialFactor₂
    have e1 : ∀ p : {p : B.P // pl p = v}, a p * W.x i p g = 0 := fun p => by rw [ha p.1 p.2, zero_mul]
    have e2 : ∀ p : {p : B.P // pl p = v}, a p * a (bar p) = 0 := fun p => by rw [ha p.1 p.2, zero_mul]
    simp only [e1, e2, tsum_zero, zero_div, sub_zero, Complex.exp_zero]
  unfold LocalFactorMean
  simp only [h1]
  rw [integral_const]
  simp [TowerWithFamilies.μK]

theorem dz_eq_zero_of_mem_S {B : Base} (W : TowerWithFamilies B) {m m' : ℕ} (π : Fin m → B.Form) (ρ : Fin m' → B.Form) (v : B.V)
    (hv : v ∈ W.S) (z : (Fin m → ℂ) × (Fin m' → ℂ)) (p : B.P) (hp : pl p = v) : dz W π ρ z p = 0 := by
  have hv' : pl p ∈ W.S := hp ▸ hv
  unfold dz
  simp [sh, TowerWithFamilies.dat, off, hv']
end ArtinGaloisProofs.LocalTraceVariables
