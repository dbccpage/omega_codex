import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.RationalEndomorphisms
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ParallelogramLaw
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.FormalGroup
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.KernelBound
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Degree
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
noncomputable section
namespace TotallyRealModularity.X
def ReductionEndomorphismsOfInputs : Prop := KernelDivisorComparison → FrobeniusQuotientEndomorphism → GaloisFrobeniusCombinationOnTorsion → ExistsNonsquareDegreeOnReductions
def CMCriterionAlgClosureOfInputs : Prop := ExistsNonsquareDegreeOnReductions → EndomorphismLiftCharZero → EndomorphismRationality → CMCriterionAlgClosure
def CMCritOf : Prop := CMTypeViaPrimes → CMCriterionAlgClosure → SerreCMCriterion
def SatoTateNonCMOfCMCriterion : Prop := SerreCMCriterion → (ForAllTotallyRealCurves fun _ _ _ W => IsModularRepresentationForm W → ¬ IsOfCMType W → SatoTate W) → SatoTateNonCMTotallyReal
end TotallyRealModularity.X
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsLocalRing EllipticTateModule EllipticTateModule.GoodReductionValuationRing
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealModularity.X.L

theorem hN1 : T.N1 := n1 pointMap_additivity_holds fg (t_red fg) kernelBound_places_statement_holds (deg pointMap_additivity_holds EllipticTateModule.loc (t_red fg))
theorem goodReductionBasics_holds : T.GoodReductionBasics := goodReductionBasics₂ pointMap_additivity_holds (t_red fg) fg hN1 (n2 pointMap_additivity_holds fg (t_red fg) kernelBound_places_statement_holds (deg pointMap_additivity_holds EllipticTateModule.loc (t_red fg)))
  (n2s pointMap_additivity_holds fg (t_red fg) kernelBound_places_statement_holds (deg pointMap_additivity_holds EllipticTateModule.loc (t_red fg))) ta (existenceProperty pointMap_additivity_holds hN1 ta)

theorem off_of_off_union_left {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B P :=
  fun p hp => h p (Finset.mem_union_left _ hp)
theorem off_of_off_union_right {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B' P :=
  fun p hp => h p (Finset.mem_union_right _ hp)

theorem integral_at_almost_all_places (S : Finset Qb) : ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (O : ValuationSubring Qb),
    P.IsMaximal → Off B P → IsValuationRingOf O P → ∀ x ∈ S, x ∈ O := by
  have : Algebra.IsAlgebraic ℤ Qb := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).2 inferInstance
  obtain ⟨y, y0, hy⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ S
  refine ⟨y.natAbs.primeFactors, fun P O hP hB h x hx => ?_⟩
  obtain ⟨p, hp, pP⟩ := exp hP
  refine (frac hP h).2 ⟨⟨_, hy x hx⟩, y, fun c => hB p ?_ hp pP, by simp [mul_comm]⟩
  exact Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 ((int_mem hp hP pP y).1 c), by simpa using y0⟩

def rh {O : ValuationSubring Qb} {W : WeierstrassCurve Qb} {W' : WeierstrassCurve (ResidueField O)}
    (h : Gd O.valuation (rs O) W W') : Pt W →+ Pt W' :=
  AddMonoidHom.mk' (red O.valuation (rs O) W W') (t_red fg _ _ _ _ _ _ _ h).2.1

theorem charP {O : ValuationSubring Qb} {P : Ideal Zb} {p : ℕ} (hO : IsValuationRingOf O P) (hp : p.Prime)
    (pP : (p : Zb) ∈ P) : CharP (ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (th hO), th0]; exact pP)

theorem natP {P : Ideal Zb} {p s : ℕ} (hp : p.Prime) (hm : P.IsMaximal) (pP : (p : Zb) ∈ P)
    (hs : (s : Zb) ∈ P) : p ∣ s :=
  Int.natCast_dvd_natCast.1 ((int_mem hp hm pP s).1 (by simpa using hs))

theorem bij {O : ValuationSubring Qb} {P : Ideal Zb} {W : WeierstrassCurve Qb}
    {W' : WeierstrassCurve (ResidueField O)} (hO : IsValuationRingOf O P) (h : Gd O.valuation (rs O) W W')
    (h0 : W.Δ ≠ 0) {s : ℕ} (hs : (s : Zb) ∉ P) (Q : Pt W') (hQ : s • Q = 0) : ∃ T, s • T = 0 ∧ rh h T = Q := by
  have := O.isAlgClosed_residueField
  have s0 : s ≠ 0 := by rintro rfl; exact hs (by simp)
  have sR : (s : ResidueField O) ≠ 0 := by
    rw [← map_natCast (th hO), Ne, th0]; exact hs
  have hv : O.valuation (s : Qb) = 1 := by simpa using v1 hO hs
  have d' := (t_red fg _ _ _ _ _ _ _ h).1
  let f : {T : Pt W // s • T = 0} → {Q : Pt W' // s • Q = 0} :=
    fun T => ⟨rh h T, by rw [← map_nsmul, T.2, map_zero]⟩
  have hf : Function.Injective f := fun a b c => Subtype.ext (sub_eq_zero.1 (torsion_eq_zero_of_reduction_eq_zero (t_red fg) fg h hv
    (by rw [smul_sub, a.2, b.2, sub_zero]) (by
      have := congrArg Subtype.val c
      change rh h a.1 = rh h b.1 at this
      rw [← sub_eq_zero, ← map_sub] at this; exact this)))
  have := (hN1 _ W' s d' s0).2.1
  obtain ⟨T, hT⟩ := (hf.bijective_of_nat_card_le (by
    rw [(hN1 _ W' s d' s0).2.2 sR, (hN1 _ W s h0 s0).2.2 (by exact_mod_cast s0)])).2 ⟨Q, hQ⟩
  exact ⟨T.1, T.2, congrArg Subtype.val hT⟩

theorem reductionEndomorphismsOfInputs_holds : ReductionEndomorphismsOfInputs := by
  intro _ hE hG k W hW hD
  obtain ⟨N, hN, hsq, hG⟩ := hG k W hW hD
  refine ⟨N, hN, hsq, fun B => ?_⟩
  obtain ⟨B₀, hB₀⟩ := integral_at_almost_all_places {W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.Δ⁻¹}
  obtain ⟨P, p, a, m, n, s, φ, hm, hoff, hp, pP, hq, hga, hφ, hps, hquad, hT⟩ := hG (B ∪ B₀ ∪ {2})
  obtain ⟨O, hO⟩ := exO hm
  have hI : IsIntegralUnitDiscriminant O.valuation W := (intC_iff_coeffs_mem hW.ne).2 (hB₀ P O hm (off_of_off_union_right (off_of_off_union_left hoff)) hO)
  let W' : WeierstrassCurve (ResidueField O) := ⟨rs O W.a₁, rs O W.a₂, rs O W.a₃, rs O W.a₄, rs O W.a₆⟩
  have hGd : Gd O.valuation (rs O) W W' := ⟨rd O, hI, rfl⟩
  have ha : a = T.trF W' p := by
    have : GoodAt k W P (T.trF W' (normOfPlaceUnder k P)) :=
      ⟨O, 1, W', hO, by simp [VariableChange.one_def], by rwa [one_smul], rfl⟩
    rw [← hq]; exact ((goodReductionBasics_holds k W hW).2 P a hm hga).1 _ this
  have := hW.fd
  have := O.isAlgClosed_residueField
  have := charP hO hp pP
  have : Fact p.Prime := ⟨hp⟩
  let F := frobenius (ResidueField O) p
  have hFx : ∀ x, F x = x ^ p := frobenius_def p
  have hσ : ∀ a, th hO (φ • a) = F (th hO a) := fun a => by
    rw [hFx, ← map_pow, ← sub_eq_zero, ← map_sub, th0, ← hq]; exact hφ.2 a
  have hl := WeilDeligneTheory.frob_loc hφ
  have hπ : ∀ x, O.valuation x ≤ 1 → rs O ((φ : Qb →+* Qb) x) = F (rs O x) := fun x hx =>
    residue_decomposition_smul hm hO hl.1 F hσ ((O.valuation_le_one_iff _).1 hx)
  have hWφ := weierstrassCurve_map_gal_eq hW hl.2
  have hWF : W'.map F = W' := map_reduction_eq hGd _ F hWφ hπ
  have fr : ∀ Q, rh hGd (act W φ Q) = pm W' W' F (rh hGd Q) := reduction_map_comm_action (t_red fg) hGd _ F hWφ (fun x => by
      rw [O.valuation_le_one_iff, O.valuation_le_one_iff]
      exact smul_mem_valuationSubring_iff hm hO ((mem_Dec.1 hl.1).symm ▸ hO)) hπ
  have p2 : p ≠ 2 := fun c => hoff 2 (by simp) Nat.prime_two (c ▸ pP)
  have hsP : (s : Zb) ∉ P := fun c => hps (dvd_mul_of_dvd_left (natP hp hm pP c) _)
  obtain ⟨γ, C, hC, hNr⟩ := hE (ResidueField O) p W' F m n s N hp p2 hFx hWF (t_red fg _ _ _ _ _ _ _ hGd).1
    hps hN (by rw [← ha]; exact hquad) (fun Q hQ => by
      obtain ⟨T, hT0, rfl⟩ := bij hO hGd hW.ne hsP Q hQ
      rw [← fr, ← map_zsmul, ← map_zsmul, ← map_add, hT T hT0, map_zero])
  exact ⟨P, O, W', γ, C, hm, off_of_off_union_left (off_of_off_union_left hoff), hO, hGd, hC, hNr⟩
end TotallyRealModularity.X.L
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsLocalRing EllipticTateModule EllipticTateModule.GoodReductionValuationRing
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X.L
section res
variable {O : ValuationSubring Qb} {x y : Qb}
theorem vle (h : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem residue_add_of_mem (hx : x ∈ O) (hy : y ∈ O) : rs O (x + y) = rs O x + rs O y := (rd O).add x y (vle hx) (vle hy)
theorem residue_mul_of_mem (hx : x ∈ O) (hy : y ∈ O) : rs O (x * y) = rs O x * rs O y := (rd O).mul x y (vle hx) (vle hy)
theorem residue_zero₄ : rs O 0 = 0 := by rw [rs, dif_pos O.zero_mem]; exact map_zero _
theorem residue_one₂ : rs O 1 = 1 := (rd O).one
theorem rs_map_two : rs O 2 = 2 := by
  rw [show (2 : Qb) = 1 + 1 by norm_num, residue_add_of_mem O.one_mem O.one_mem, residue_one₂]; norm_num
theorem residue_sub_of_mem (hx : x ∈ O) (hy : y ∈ O) : rs O (x - y) = rs O x - rs O y := by
  rw [eq_sub_iff_add_eq, ← residue_add_of_mem (O.sub_mem hx hy) hy, sub_add_cancel]
theorem residue_prod_of_mem {ι : Type} (s : Finset ι) (z : ι → Qb) (h : ∀ i ∈ s, z i ∈ O) :
    rs O (∏ i ∈ s, z i) = ∏ i ∈ s, rs O (z i) := by
  induction s using Finset.induction_on with
  | empty => simpa using residue_one₂
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, z i ∈ O := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, residue_mul_of_mem (h a (Finset.mem_insert_self _ _))
      (prod_mem h'), ih h']
theorem ne_zero_of_residue_ne_zero (hx : x ∈ O) (h : rs O x ≠ 0) : x ≠ 0 := fun c => h (by rw [c, residue_zero₄])
end res

section pts
variable {K : Type} [Field K] {W : WeierstrassCurve K}
theorem xCoord_neg (P : Pt W) : xc (-P) = xc P := by
  cases P with
  | zero => rfl
  | some x y h => rw [Affine.Point.neg_some]; rfl
theorem ps_neg (P : Pt W) : X.ps (-P) = -X.ps P := by
  cases P with
  | zero => exact neg_zero.symm
  | some x y h => rw [Affine.Point.neg_some]; simp only [X.ps, Affine.negY]; ring
theorem ps_zero_iff (P : Pt W) : X.ps P = 0 ↔ 2 • P = 0 := by
  cases P with
  | zero => exact ⟨fun _ => smul_zero _, fun _ => rfl⟩
  | some x y h =>
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
    simp only [X.ps, Affine.negY, true_and]
    exact ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩
theorem neg_two {P : Pt W} (h : 2 • P = 0) : -P = P := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg] at h; exact h.symm
theorem eq_two {P Q : Pt W} (hP : P ≠ 0) (hQ : Q ≠ 0) (h2 : 2 • Q = 0) (hx : xc P = xc Q) : P = Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' h' =>
      change x = x' at hx; subst hx
      rcases Affine.Y_eq_of_X_eq h.1 h'.1 rfl with c | c
      · subst c; rfl
      · rw [← neg_two h2, Affine.Point.neg_some]; subst c; rfl
def Ψ (W : WeierstrassCurve K) (x : K) : K := 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) + (W.a₁ * x + W.a₃) ^ 2
theorem ps_sq {x y : K} (h : W.toAffine.Nonsingular x y) : X.ps (.some x y h : Pt W) ^ 2 = Ψ W x := by
  have := (Affine.equation_iff x y).1 h.1
  simp only [X.ps, Ψ]; linear_combination 4 * this
theorem nrm_neg {γ : Pt W →+ Pt W} {C : Finset (Pt W)} (h : X.Nrm γ C) : X.Nrm (-γ) C :=
  ⟨fun P => by rw [h.ker, AddMonoidHom.neg_apply, neg_eq_zero], fun Q hQ => by
    obtain ⟨κ, k0, hk⟩ := h.x Q hQ
    exact ⟨κ, k0, fun P hP => by simp only [AddMonoidHom.neg_apply, xCoord_neg]; exact hk P hP⟩, by
    obtain ⟨e, e0, he⟩ := h.y
    exact ⟨-e, neg_ne_zero.2 e0, fun P hP => by rw [AddMonoidHom.neg_apply, ps_neg, he P hP, neg_mul]⟩⟩
theorem ker_tors {γ : Pt W →+ Pt W} {C : Finset (Pt W)} (h : ∀ P, P ∈ C ↔ γ P = 0) {P : Pt W} (hP : P ∈ C) :
    C.card • P = 0 := by
  have e : Nat.card γ.ker = C.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by rw [AddMonoidHom.mem_ker, h])
  have := card_nsmul_eq_zero' (G := γ.ker) (x := ⟨P, (h P).1 hP⟩)
  rw [e] at this
  simpa using congrArg Subtype.val this
end pts

theorem odd_two {A : Type} [AddCommGroup A] {N : ℕ} (hN : Odd N) {x : A} (h1 : N • x = 0) (h2 : 2 • x = 0) :
    x = 0 := by
  obtain ⟨k, rfl⟩ := hN
  have : (2 * k + 1) • x = k • (2 • x) + x := by rw [add_nsmul, one_nsmul, ← mul_nsmul', mul_comm]
  rwa [this, h2, nsmul_zero, zero_add] at h1

theorem pigeon {α : Type} (Ds : Finset α) (G : Finset ℕ → α → Prop) (hm : ∀ B B' d, B ⊆ B' → G B' d → G B d)
    (h : ∀ B, ∃ d ∈ Ds, G B d) : ∃ d ∈ Ds, ∀ B, G B d := by
  by_contra hc
  push_neg at hc
  choose Bf hBf using hc
  obtain ⟨d, hd, hG⟩ := h (Ds.attach.biUnion fun d => Bf d.1 d.2)
  exact hBf d hd (hm _ _ d (Finset.subset_biUnion_of_mem (fun d : Ds => Bf d.1 d.2)
    (Finset.mem_attach _ ⟨d, hd⟩)) hG)

theorem two_pts {W : WeierstrassCurve Qb} (h0 : W.Δ ≠ 0) :
    ∃ T₁ T₂ : Pt W, T₁ ≠ 0 ∧ T₂ ≠ 0 ∧ T₁ ≠ T₂ ∧ 2 • T₁ = 0 ∧ 2 • T₂ = 0 := by
  have h4 := (hN1 Qb W 2 h0 two_ne_zero).2.2 two_ne_zero
  have hS : {P : Pt W | 2 • P = 0}.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]; exact h4.trans (by norm_num)
  have fS : {P : Pt W | 2 • P = 0}.Finite := Set.finite_of_ncard_pos (by rw [hS]; norm_num)
  obtain ⟨T₁, h1, h1'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := {0}) (t := {P : Pt W | 2 • P = 0})
    (by rw [hS, Set.ncard_singleton]; norm_num)
  obtain ⟨T₂, h2, h2'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := {0, T₁})
    (t := {P : Pt W | 2 • P = 0}) (by rw [hS]; exact (Set.ncard_insert_le _ _).trans_lt (by
      rw [Set.ncard_singleton]; norm_num))
  exact ⟨T₁, T₂, fun c => h1' (by simp [c]), fun c => h2' (by simp [c]), fun c => h2' (by simp [c]), h1, h2⟩

section place
variable {O : ValuationSubring Qb} {P : Ideal Zb} {W : WeierstrassCurve Qb}
  {W' : WeierstrassCurve (ResidueField O)}
theorem notin (hm : P.IsMaximal) {s : ℕ} (s0 : s ≠ 0) (h : Off s.primeFactors P) : (s : Zb) ∉ P := fun c => by
  obtain ⟨p, hp, pP⟩ := exp hm
  exact h p (Nat.mem_primeFactors.2 ⟨hp, natP hp hm pP c, s0⟩) hp pP
theorem xCoord_reduction_and_psi_reduction (gd : Gd O.valuation (rs O) W W') {Q : Pt W} (hx : xc Q ∈ O) :
    xc (rh gd Q) = rs O (xc Q) ∧ X.ps (rh gd Q) = rs O (X.ps Q) := by
  cases Q with
  | zero =>
    rw [show (Affine.Point.zero : Pt W) = 0 from rfl, map_zero]; exact ⟨residue_zero₄.symm, residue_zero₄.symm⟩
  | some x y h =>
    change x ∈ O at hx
    obtain ⟨hy, h', e⟩ := (t_red fg _ _ _ _ _ _ _ gd).2.2.2.1 x y h (vle hx)
    have hy' : y ∈ O := (O.valuation_le_one_iff _).1 hy
    change red O.valuation (rs O) W W' _ = _ at e
    change xc (red O.valuation (rs O) W W' _) = _ ∧ X.ps (red O.valuation (rs O) W W' _) = _
    rw [e]
    refine ⟨rfl, ?_⟩
    have a1 : W'.a₁ = rs O W.a₁ := by rw [gd.eq]
    have a3 : W'.a₃ = rs O W.a₃ := by rw [gd.eq]
    have i1 : W.a₁ ∈ O := (O.valuation_le_one_iff _).1 gd.int.a₁
    have i3 : W.a₃ ∈ O := (O.valuation_le_one_iff _).1 gd.int.a₃
    have i2 : (2 : Qb) ∈ O := O.add_mem _ _ O.one_mem O.one_mem |> fun h => by simpa [one_add_one_eq_two] using h
    simp only [X.ps]
    rw [residue_add_of_mem (O.add_mem _ _ (O.mul_mem _ _ i2 hy') (O.mul_mem _ _ i1 hx)) i3,
      residue_add_of_mem (O.mul_mem _ _ i2 hy') (O.mul_mem _ _ i1 hx), residue_mul_of_mem i2 hy', residue_mul_of_mem i1 hx, rs_map_two, a1, a3]
theorem rz (gd : Gd O.valuation (rs O) W W') {Q : Pt W} (hQ : Q ≠ 0) (hx : xc Q ∈ O) : rh gd Q ≠ 0 := fun c =>
  (((t_red fg _ _ _ _ _ _ _ gd).2.2.1 Q).1 c).elim hQ fun h => (vle hx).not_gt h
theorem reduction_injective_on_torsion (hO : IsValuationRingOf O P) (gd : Gd O.valuation (rs O) W W') {s : ℕ} (hs : (s : Zb) ∉ P) {Q Q' : Pt W}
    (hQ : s • Q = 0) (hQ' : s • Q' = 0) (e : rh gd Q = rh gd Q') : Q = Q' :=
  sub_eq_zero.1 (torsion_eq_zero_of_reduction_eq_zero (t_red fg) fg gd (by simpa using v1 hO hs) (by rw [smul_sub, hQ, hQ', sub_zero])
    (show rh gd (Q - Q') = 0 by rw [map_sub, e, sub_self]))
end place
end TotallyRealModularity.X.L
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsLocalRing EllipticTateModule EllipticTateModule.GoodReductionValuationRing
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X.L

structure Pl (W : WeierstrassCurve Qb) (N : ℕ) (B : Finset ℕ) (C : Finset (Pt W)) (T₁ T₂ R₁ R₂ : Pt W) where
  P : Ideal Zb
  O : ValuationSubring Qb
  W' : WeierstrassCurve (ResidueField O)
  γ : Pt W' →+ Pt W'
  C' : Finset (Pt W')
  max : P.IsMaximal
  off : Off B P
  ctr : IsValuationRingOf O P
  gd : Gd O.valuation (rs O) W W'
  card : C'.card = N
  nrm : X.Nrm γ C'
  mem : ∀ T, T ∈ C ↔ N • T = 0 ∧ rh gd T ∈ C'
  r1 : rh gd R₁ = γ (rh gd T₁)
  r2 : rh gd R₂ = γ (rh gd T₂)

variable {W : WeierstrassCurve Qb} {N : ℕ} {T₁ T₂ : Pt W}

theorem stage1 (hΔ : W.Δ ≠ 0) (hN : Odd N) (hR : X.Red W N) (h1 : 2 • T₁ = 0) (h2 : 2 • T₂ = 0) :
    ∃ (C : Finset (Pt W)) (R₁ R₂ : Pt W), 2 • R₁ = 0 ∧ 2 • R₂ = 0 ∧
      ∀ B, Nonempty (Pl W N B C T₁ T₂ R₁ R₂) := by
  have N0 : N ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hN)
  have hA : {P : Pt W | N • P = 0}.Finite := Set.finite_coe_iff.1 (hN1 Qb W N hΔ N0).2.1
  have hA2 : {P : Pt W | 2 • P = 0}.Finite := Set.finite_coe_iff.1 (hN1 Qb W 2 hΔ two_ne_zero).2.1
  obtain ⟨⟨C, R₁, R₂⟩, hd, hall⟩ := pigeon (hA.toFinset.powerset ×ˢ (hA2.toFinset ×ˢ hA2.toFinset))
    (fun B d => Nonempty (Pl W N B d.1 T₁ T₂ d.2.1 d.2.2))
    (fun B B' d hB ⟨pl⟩ => ⟨{ pl with off := fun p hp => pl.off p (hB hp) }⟩) fun B => by
      obtain ⟨P, O, W', γ, C', hm, off, ctr, gd, card, nrm⟩ := hR (B ∪ ({2} ∪ N.primeFactors))
      have h2P : ((2 : ℕ) : Zb) ∉ P := fun c => off 2 (by simp) Nat.prime_two c
      have t : ∀ T : Pt W, 2 • T = 0 → 2 • γ (rh gd T) = 0 := fun T hT => by
        rw [← map_nsmul, ← map_nsmul, hT, map_zero, map_zero]
      obtain ⟨R₁, e1, f1⟩ := bij ctr gd hΔ h2P _ (t T₁ h1)
      obtain ⟨R₂, e2, f2⟩ := bij ctr gd hΔ h2P _ (t T₂ h2)
      refine ⟨(hA.toFinset.filter fun T => rh gd T ∈ C', R₁, R₂), ?_, ⟨⟨P, O, W', γ, C', hm, off_of_off_union_left off, ctr, gd,
        card, nrm, fun T => by simp, f1, f2⟩⟩⟩
      simp only [Finset.mem_product, Finset.mem_powerset, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨Finset.filter_subset _ _, e1, e2⟩
  simp only [Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hd
  exact ⟨C, R₁, R₂, hd.2.1, hd.2.2, hall⟩

section pl
variable {B : Finset ℕ} {C : Finset (Pt W)} {R₁ R₂ : Pt W} (pl : Pl W N B C T₁ T₂ R₁ R₂)
  (hΔ : W.Δ ≠ 0) (hN : Odd N) (h2P : ((2 : ℕ) : Zb) ∉ pl.P) (hNP : (N : Zb) ∉ pl.P)
include hΔ hNP in
theorem img : pl.C' = C.image (rh pl.gd) := by
  ext T'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨T, hT, rfl⟩ := bij pl.ctr pl.gd hΔ hNP T' (by
    have := ker_tors pl.nrm.ker h; rwa [pl.card] at this)
    exact Finset.mem_image.2 ⟨T, (pl.mem T).2 ⟨hT, h⟩, rfl⟩
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 h
    exact ((pl.mem T).1 hT).2
include hNP in
theorem injC : Set.InjOn (rh pl.gd) C := fun a ha b hb e =>
  reduction_injective_on_torsion pl.ctr pl.gd hNP ((pl.mem a).1 ha).1 ((pl.mem b).1 hb).1 e
include hΔ hNP in
theorem cardC : C.card = N := by
  rw [← pl.card, img pl hΔ hNP, Finset.card_image_of_injOn (injC pl hNP)]
include hN h2P in
theorem r0 {T : Pt W} (hT : T ≠ 0) (h2 : 2 • T = 0) (hC : N • rh pl.gd T = 0) : False :=
  hT (reduction_injective_on_torsion pl.ctr pl.gd h2P h2 (smul_zero _) (by
    rw [map_zero]; exact odd_two hN hC (by rw [← map_nsmul, h2, map_zero])))
include hN h2P in
theorem reduction_twoTorsion_notMem {T : Pt W} (hT : T ≠ 0) (h2 : 2 • T = 0) : rh pl.gd T ∉ pl.C' := fun c =>
  r0 pl hN h2P hT h2 (by have := ker_tors pl.nrm.ker c; rwa [pl.card] at this)
include hN h2P in
theorem reduction_ne_zero_and_ne (h1 : 2 • T₁ = 0) (h2 : 2 • T₂ = 0) (t1 : T₁ ≠ 0) (t2 : T₂ ≠ 0) (t12 : T₁ ≠ T₂) :
    rh pl.gd R₁ ≠ 0 ∧ rh pl.gd R₂ ≠ 0 ∧ rh pl.gd R₁ ≠ rh pl.gd R₂ := by
  refine ⟨fun c => reduction_twoTorsion_notMem pl hN h2P t1 h1 ((pl.nrm.ker _).2 (pl.r1 ▸ c)),
    fun c => reduction_twoTorsion_notMem pl hN h2P t2 h2 ((pl.nrm.ker _).2 (pl.r2 ▸ c)), fun c => ?_⟩
  rw [pl.r1, pl.r2, ← sub_eq_zero, ← map_sub, ← map_sub, ← pl.nrm.ker] at c
  exact r0 pl hN h2P (sub_ne_zero.2 t12) (by rw [smul_sub, h1, h2, sub_zero])
    (by have := ker_tors pl.nrm.ker c; rwa [pl.card] at this)
end pl

def I (C : Finset (Pt W)) (P : Pt W) : Finset Qb :=
  C.image (fun T => xc (P + T)) ∪ C.image (fun T => X.ps (P + T)) ∪ C.image (fun T => xc (P - T))

theorem I_mem {O : ValuationSubring Qb} {C : Finset (Pt W)} {P : Pt W} (h : ∀ z ∈ I C P, z ∈ O) {T : Pt W}
    (hT : T ∈ C) : xc (P + T) ∈ O ∧ X.ps (P + T) ∈ O ∧ xc (P - T) ∈ O :=
  ⟨h _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT))),
    h _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun T => X.ps (P + T)) hT))),
    h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun T => xc (P - T)) hT))⟩

theorem rsU {O : ValuationSubring Qb} (u : O) : rs O (u : Qb) = residue O u := dif_pos u.2
section loc
variable {O : ValuationSubring Qb} {W' : WeierstrassCurve (ResidueField O)} (gd : Gd O.valuation (rs O) W W')
include gd in
theorem coef : W.a₁ ∈ O ∧ W.a₂ ∈ O ∧ W.a₃ ∈ O ∧ W.a₄ ∈ O ∧ W.a₆ ∈ O :=
  ⟨(O.valuation_le_one_iff _).1 gd.int.a₁, (O.valuation_le_one_iff _).1 gd.int.a₂,
    (O.valuation_le_one_iff _).1 gd.int.a₃, (O.valuation_le_one_iff _).1 gd.int.a₄,
    (O.valuation_le_one_iff _).1 gd.int.a₆⟩
include gd in
theorem rs_map_Psi {u : Qb} (hu : u ∈ O) : rs O (Ψ W u) = Ψ W' (rs O u) := by
  obtain ⟨i1, i2, i3, i4, i6⟩ := coef gd
  have e : Ψ W u = ((4 * ((⟨u, hu⟩ : O) ^ 3 + ⟨W.a₂, i2⟩ * ⟨u, hu⟩ ^ 2 + ⟨W.a₄, i4⟩ * ⟨u, hu⟩ + ⟨W.a₆, i6⟩) +
      (⟨W.a₁, i1⟩ * ⟨u, hu⟩ + ⟨W.a₃, i3⟩) ^ 2 : O) : Qb) := by
    simp only [Ψ]; push_cast; rfl
  rw [e, rsU, Ψ, gd.eq]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  simp only [← rsU]
include gd in
theorem residue_weierstrass_equation {x y : Qb} (hx : x ∈ O) (hy : y ∈ O) :
    rs O (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) =
      rs O y ^ 2 + W'.a₁ * rs O x * rs O y + W'.a₃ * rs O y -
        (rs O x ^ 3 + W'.a₂ * rs O x ^ 2 + W'.a₄ * rs O x + W'.a₆) := by
  obtain ⟨i1, i2, i3, i4, i6⟩ := coef gd
  have e : y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
      (((⟨y, hy⟩ : O) ^ 2 + ⟨W.a₁, i1⟩ * ⟨x, hx⟩ * ⟨y, hy⟩ + ⟨W.a₃, i3⟩ * ⟨y, hy⟩ -
        ((⟨x, hx⟩ : O) ^ 3 + ⟨W.a₂, i2⟩ * ⟨x, hx⟩ ^ 2 + ⟨W.a₄, i4⟩ * ⟨x, hx⟩ + ⟨W.a₆, i6⟩) : O) : Qb) := by simp
  rw [e, rsU, gd.eq]
  simp only [map_add, map_sub, map_mul, map_pow]
  simp only [← rsU]
end loc

section pl
variable {B : Finset ℕ} {C : Finset (Pt W)} {R₁ R₂ : Pt W} (pl : Pl W N B C T₁ T₂ R₁ R₂)
  (hΔ : W.Δ ≠ 0) (hNP : (N : Zb) ∉ pl.P)
include hΔ hNP
theorem reduction_xNumerator_eq {P : Pt W} (h : ∀ z ∈ I C P, z ∈ pl.O) (h1 : xc T₁ ∈ pl.O) :
    X.nx pl.C' (rh pl.gd T₁) (rh pl.gd P) = rs pl.O (X.nx C T₁ P) := by
  rw [X.nx, X.nx, img pl hΔ hNP, Finset.prod_image (injC pl hNP), residue_prod_of_mem _ _ fun T hT =>
    pl.O.sub_mem (I_mem h hT).1 h1]
  refine Finset.prod_congr rfl fun T hT => ?_
  rw [← map_add, (xCoord_reduction_and_psi_reduction pl.gd (I_mem h hT).1).1, (xCoord_reduction_and_psi_reduction pl.gd h1).1, residue_sub_of_mem (I_mem h hT).1 h1]
theorem reduction_yNumerator_eq {P : Pt W} (h : ∀ z ∈ I C P, z ∈ pl.O) : X.ny pl.C' (rh pl.gd P) = rs pl.O (X.ny C P) := by
  rw [X.ny, X.ny, img pl hΔ hNP, Finset.prod_image (injC pl hNP), residue_prod_of_mem _ _ fun T hT => (I_mem h hT).2.1]
  refine Finset.prod_congr rfl fun T hT => ?_
  rw [← map_add, (xCoord_reduction_and_psi_reduction pl.gd (I_mem h hT).1).2]
theorem notC {P : Pt W} (hP : P ∉ C) (h : ∀ z ∈ I C P, z ∈ pl.O) : rh pl.gd P ∉ pl.C' := fun c => by
  rw [img pl hΔ hNP] at c
  obtain ⟨T, hT, e⟩ := Finset.mem_image.1 c
  refine rz pl.gd (Q := P - T) (fun c => hP (sub_eq_zero.1 c ▸ hT)) (I_mem h hT).2.2 ?_
  rw [map_sub, e, sub_self]
end pl
end TotallyRealModularity.X.L
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsLocalRing EllipticTateModule EllipticTateModule.GoodReductionValuationRing
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X.L
variable {W : WeierstrassCurve Qb} {N : ℕ} {T₁ T₂ : Pt W}

theorem ps_sq' {K : Type} [Field K] {V : WeierstrassCurve K} (Q : Pt V) (hQ : Q ≠ 0) :
    X.ps Q ^ 2 = Ψ V (xc Q) := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => exact ps_sq h

theorem exists_place_integral_off_finite {C : Finset (Pt W)} {R₁ R₂ : Pt W} (hN : Odd N) (hall : ∀ B, Nonempty (Pl W N B C T₁ T₂ R₁ R₂))
    (S : Finset Qb) : ∃ (B : Finset ℕ) (pl : Pl W N B C T₁ T₂ R₁ R₂), (∀ z ∈ S, z ∈ pl.O) ∧
      ((2 : ℕ) : Zb) ∉ pl.P ∧ (N : Zb) ∉ pl.P := by
  have N0 : N ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hN
  obtain ⟨B, hB⟩ := integral_at_almost_all_places S
  obtain ⟨pl⟩ := hall (B ∪ ({2} ∪ N.primeFactors))
  exact ⟨_, pl, hB pl.P pl.O pl.max (off_of_off_union_left pl.off) pl.ctr, fun c => pl.off 2 (by simp) Nat.prime_two c,
    notin pl.max N0 (off_of_off_union_right (off_of_off_union_right pl.off))⟩

theorem stage2 (hΔ : W.Δ ≠ 0) (hN : Odd N) (t1 : T₁ ≠ 0) (t2 : T₂ ≠ 0) (t12 : T₁ ≠ T₂) (h1 : 2 • T₁ = 0)
    (h2 : 2 • T₂ = 0) {C : Finset (Pt W)} {R₁ R₂ : Pt W} (hR2 : 2 • R₂ = 0)
    (hall : ∀ B, Nonempty (Pl W N B C T₁ T₂ R₁ R₂)) :
    ∃ κ e : Qb, ∀ S : Finset Qb, ∃ (O : ValuationSubring Qb) (W' : WeierstrassCurve (ResidueField O))
      (gd : Gd O.valuation (rs O) W W') (γ : Pt W' →+ Pt W'), (∀ z ∈ S, z ∈ O) ∧
      (∀ P ∈ C, γ (rh gd P) = 0) ∧ ∀ P ∉ C, (∀ z ∈ I C P, z ∈ O) → γ (rh gd P) ≠ 0 ∧
        xc (γ (rh gd P)) = rs O (κ * X.nx C T₁ P + xc R₁) ∧ X.ps (γ (rh gd P)) = rs O (e * X.ny C P) := by
  obtain ⟨pl₀⟩ := hall ∅
  have tC : ∀ T ∈ C, N • T = 0 := fun T hT => ((pl₀.mem T).1 hT).1
  have T2C : T₂ ∉ C := fun c => t2 (odd_two hN (tC _ c) h2)
  have fx : ∀ {B} (pl : Pl W N B C T₁ T₂ R₁ R₂), ((2 : ℕ) : Zb) ∉ pl.P → (N : Zb) ∉ pl.P → xc T₁ ∈ pl.O →
      xc R₁ ∈ pl.O → ∃ κ' : ResidueField pl.O, ∀ P ∉ C, (∀ z ∈ I C P, z ∈ pl.O) →
        xc (pl.γ (rh pl.gd P)) = κ' * rs pl.O (X.nx C T₁ P) + rs pl.O (xc R₁) := by
    intro B pl h2P hNP i1 iR
    obtain ⟨κ', -, hk⟩ := pl.nrm.x _ (reduction_twoTorsion_notMem pl hN h2P t1 h1)
    refine ⟨κ', fun P hP hI => ?_⟩
    rw [hk _ (notC pl hΔ hNP hP hI), reduction_xNumerator_eq pl hΔ hNP hI i1, ← pl.r1, (xCoord_reduction_and_psi_reduction pl.gd iR).1]
  have dR : ∀ {B} (pl : Pl W N B C T₁ T₂ R₁ R₂), ((2 : ℕ) : Zb) ∉ pl.P → xc R₁ ∈ pl.O → xc R₂ ∈ pl.O →
      rs pl.O (xc R₂) ≠ rs pl.O (xc R₁) := by
    intro B pl h2P iR1 iR2 c
    obtain ⟨n1, n2, n12⟩ := reduction_ne_zero_and_ne pl hN h2P h1 h2 t1 t2 t12
    rw [← (xCoord_reduction_and_psi_reduction pl.gd iR1).1, ← (xCoord_reduction_and_psi_reduction pl.gd iR2).1] at c
    exact n12 (eq_two n1 n2 (by rw [← map_nsmul, hR2, map_zero]) c.symm)
  have nx0 : X.nx C T₁ T₂ ≠ 0 := by
    obtain ⟨B, pl, hS, h2P, hNP⟩ := exists_place_integral_off_finite hN hall (I C T₂ ∪ {xc T₁, xc R₁, xc R₂})
    have i1 : xc T₁ ∈ pl.O := hS _ (by simp)
    have iR1 : xc R₁ ∈ pl.O := hS _ (by simp)
    have iR2 : xc R₂ ∈ pl.O := hS _ (by simp)
    obtain ⟨κ', hk⟩ := fx pl h2P hNP i1 iR1
    have e2 := hk T₂ T2C fun z hz => hS z (Finset.mem_union_left _ hz)
    rw [← pl.r2, (xCoord_reduction_and_psi_reduction pl.gd iR2).1] at e2
    exact fun c => dR pl h2P iR1 iR2 (by rw [e2, c, residue_zero₄, mul_zero, zero_add])
  obtain ⟨P₃, hP₃⟩ := (hN1 Qb W (2 * N) hΔ (by have := hN.pos; omega)).1 T₁
  have P3C : P₃ ∉ C := fun c => t1 (by rw [← hP₃, ← smul_smul, tC _ c, smul_zero])
  have ny0 : X.ny C P₃ ≠ 0 := Finset.prod_ne_zero_iff.2 fun T hT c => t1 (by
    have c2 := (ps_zero_iff _).1 c
    have : (2 * N) • P₃ = N • (2 • (P₃ + T)) - 2 • (N • T) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_comm N 2]; abel
    rw [← hP₃, this, c2, tC T hT, smul_zero, smul_zero, sub_zero])
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Ψ W ((X.nx C T₁ T₂)⁻¹ * (xc R₂ - xc R₁) *
    X.nx C T₁ P₃ + xc R₁)) two_pos
  refine ⟨(X.nx C T₁ T₂)⁻¹ * (xc R₂ - xc R₁), sq / X.ny C P₃, fun S => ?_⟩
  set κ := (X.nx C T₁ T₂)⁻¹ * (xc R₂ - xc R₁) with hκd
  set e := sq / X.ny C P₃ with hed
  obtain ⟨B, pl, hS, h2P, hNP⟩ := exists_place_integral_off_finite hN hall
    (S ∪ I C T₂ ∪ I C P₃ ∪ {xc T₁, xc R₁, xc R₂, κ, e, sq, (X.ny C P₃)⁻¹})
  have mS : ∀ z ∈ S, z ∈ pl.O := fun z hz => hS z (by simp [hz])
  have hI2 : ∀ z ∈ I C T₂, z ∈ pl.O := fun z hz => hS z (by simp [hz])
  have hI3 : ∀ z ∈ I C P₃, z ∈ pl.O := fun z hz => hS z (by simp [hz])
  have i1 : xc T₁ ∈ pl.O := hS _ (by simp)
  have iR1 : xc R₁ ∈ pl.O := hS _ (by simp)
  have iR2 : xc R₂ ∈ pl.O := hS _ (by simp)
  have iκ : κ ∈ pl.O := hS _ (by simp)
  have ie : e ∈ pl.O := hS _ (by simp)
  have isq : sq ∈ pl.O := hS _ (by simp)
  have iinv : (X.ny C P₃)⁻¹ ∈ pl.O := hS _ (by simp)
  have inx : ∀ P, (∀ z ∈ I C P, z ∈ pl.O) → X.nx C T₁ P ∈ pl.O := fun P hI =>
    prod_mem fun T hT => pl.O.sub_mem (I_mem hI hT).1 i1
  have iny : ∀ P, (∀ z ∈ I C P, z ∈ pl.O) → X.ny C P ∈ pl.O := fun P hI =>
    prod_mem fun T hT => (I_mem hI hT).2.1
  obtain ⟨κ', hk⟩ := fx pl h2P hNP i1 iR1
  have e2 := hk T₂ T2C hI2
  rw [← pl.r2, (xCoord_reduction_and_psi_reduction pl.gd iR2).1] at e2
  have hκ : κ' = rs pl.O κ := by
    have a : rs pl.O κ * rs pl.O (X.nx C T₁ T₂) = rs pl.O (xc R₂) - rs pl.O (xc R₁) := by
      rw [← residue_mul_of_mem iκ (inx _ hI2), ← residue_sub_of_mem iR2 iR1, hκd, mul_comm, ← mul_assoc, mul_inv_cancel₀ nx0, one_mul]
    have n : rs pl.O (X.nx C T₁ T₂) ≠ 0 := fun c => dR pl h2P iR1 iR2 (by rw [e2, c, mul_zero, zero_add])
    exact mul_right_cancel₀ n (by rw [a, e2]; ring)
  have hX : ∀ P ∉ C, (∀ z ∈ I C P, z ∈ pl.O) →
      xc (pl.γ (rh pl.gd P)) = rs pl.O (κ * X.nx C T₁ P + xc R₁) := fun P hP hI => by
    rw [hk P hP hI, hκ, ← residue_mul_of_mem iκ (inx P hI), ← residue_add_of_mem (mul_mem iκ (inx P hI)) iR1]
  obtain ⟨e', -, he⟩ := pl.nrm.y
  have hY : ∀ P ∉ C, (∀ z ∈ I C P, z ∈ pl.O) → X.ps (pl.γ (rh pl.gd P)) = e' * rs pl.O (X.ny C P) :=
    fun P hP hI => by rw [he _ (notC pl hΔ hNP hP hI), reduction_yNumerator_eq pl hΔ hNP hI]
  have sgn : e' = rs pl.O e ∨ e' = -rs pl.O e := by
    have g0 : pl.γ (rh pl.gd P₃) ≠ 0 := fun c => notC pl hΔ hNP P3C hI3 ((pl.nrm.ker _).2 c)
    have r0 : rs pl.O (X.ny C P₃) ≠ 0 := fun c => by
      have := residue_mul_of_mem (iny _ hI3) iinv
      rw [mul_inv_cancel₀ ny0, residue_one₂, c, zero_mul] at this
      exact one_ne_zero this
    have q := ps_sq' _ g0
    rw [hY P₃ P3C hI3, hX P₃ P3C hI3, ← rs_map_Psi pl.gd (add_mem (mul_mem iκ (inx _ hI3)) iR1), ← hsq,
      pow_two sq, residue_mul_of_mem isq isq, show sq = e * X.ny C P₃ by rw [hed, div_mul_cancel₀ _ ny0],
      residue_mul_of_mem ie (iny _ hI3), ← pow_two, sq_eq_sq_iff_eq_or_eq_neg] at q
    rcases q with q | q
    · exact .inl (mul_right_cancel₀ r0 q)
    · exact .inr (mul_right_cancel₀ r0 (by rw [q]; ring))
  obtain ⟨γ', hker, hxx, hyy⟩ : ∃ γ' : Pt pl.W' →+ Pt pl.W', (∀ Q, γ' Q = 0 ↔ pl.γ Q = 0) ∧
      (∀ Q, xc (γ' Q) = xc (pl.γ Q)) ∧ ∀ P ∉ C, (∀ z ∈ I C P, z ∈ pl.O) →
        X.ps (γ' (rh pl.gd P)) = rs pl.O e * rs pl.O (X.ny C P) := by
    rcases sgn with s | s
    · exact ⟨pl.γ, fun _ => Iff.rfl, fun _ => rfl, fun P hP hI => by rw [hY P hP hI, s]⟩
    · refine ⟨-pl.γ, fun Q => by rw [AddMonoidHom.neg_apply, neg_eq_zero], fun Q => xCoord_neg _,
        fun P hP hI => ?_⟩
      rw [AddMonoidHom.neg_apply, ps_neg, hY P hP hI, s]; ring
  refine ⟨pl.O, pl.W', pl.gd, γ', mS, fun P hP => (hker _).2 ((pl.nrm.ker _).1 ((pl.mem P).1 hP).2),
    fun P hP hI => ⟨fun c => notC pl hΔ hNP hP hI ((pl.nrm.ker _).2 ((hker _).1 c)), by rw [hxx, hX P hP hI],
      by rw [hyy P hP hI, ← residue_mul_of_mem ie (iny P hI)]⟩⟩
end TotallyRealModularity.X.L
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsLocalRing EllipticTateModule EllipticTateModule.GoodReductionValuationRing
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X.L
variable {W : WeierstrassCurve Qb}

theorem coords {O : ValuationSubring Qb} {W' : WeierstrassCurve (ResidueField O)} (gd : Gd O.valuation (rs O) W W')
    {Q : Pt W'} {x y : Qb} (hQ : Q ≠ 0) (hx : xc Q = rs O x) (hy : X.ps Q = rs O (2 * y + W.a₁ * x + W.a₃))
    (ix : x ∈ O) (iy : y ∈ O) (i2 : (2 : Qb)⁻¹ ∈ O) : ∃ h, Q = .some (rs O x) (rs O y) h := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x' y' h =>
    change x' = _ at hx
    subst hx
    obtain ⟨i1, -, i3, -, -⟩ := coef gd
    have t : (2 : Qb) ∈ O := by simpa using natCast_mem O 2
    have t2 : (2 : ResidueField O) ≠ 0 := fun c => by
      have := residue_mul_of_mem t i2
      rw [mul_inv_cancel₀ two_ne_zero, residue_one₂, rs_map_two, c, zero_mul] at this
      exact one_ne_zero this
    change 2 * y' + W'.a₁ * rs O x + W'.a₃ = _ at hy
    rw [residue_add_of_mem (add_mem (mul_mem t iy) (mul_mem i1 ix)) i3, residue_add_of_mem (mul_mem t iy) (mul_mem i1 ix),
      residue_mul_of_mem t iy, residue_mul_of_mem i1 ix, rs_map_two, gd.eq] at hy
    have : y' = rs O y := mul_left_cancel₀ t2 (by simpa using hy)
    subst this
    exact ⟨h, rfl⟩

theorem build (hΔ : W.Δ ≠ 0) {C : Finset (Pt W)} {T₁ R₁ : Pt W} {κ e : Qb}
    (GP : ∀ S : Finset Qb, ∃ (O : ValuationSubring Qb) (W' : WeierstrassCurve (ResidueField O))
      (gd : Gd O.valuation (rs O) W W') (γ : Pt W' →+ Pt W'), (∀ z ∈ S, z ∈ O) ∧
      (∀ P ∈ C, γ (rh gd P) = 0) ∧ ∀ P ∉ C, (∀ z ∈ I C P, z ∈ O) → γ (rh gd P) ≠ 0 ∧
        xc (γ (rh gd P)) = rs O (κ * X.nx C T₁ P + xc R₁) ∧ X.ps (γ (rh gd P)) = rs O (e * X.ny C P)) :
    ∃ f : Pt W →+ Pt W, (∀ P, P ∈ C ↔ f P = 0) ∧
      ∀ P ∉ C, xc (f P) = κ * X.nx C T₁ P + xc R₁ ∧ X.ps (f P) = e * X.ny C P := by
  let Xf : Pt W → Qb := fun P => κ * X.nx C T₁ P + xc R₁
  let Yf : Pt W → Qb := fun P => 2⁻¹ * (e * X.ny C P - W.a₁ * Xf P - W.a₃)
  have hps : ∀ P, e * X.ny C P = 2 * Yf P + W.a₁ * Xf P + W.a₃ := fun P => by simp only [Yf]; ring
  let S : Pt W → Finset Qb := fun P => I C P ∪ {Xf P, Yf P, 2⁻¹}
  have loc : ∀ P ∉ C, ∀ (O : ValuationSubring Qb) (W' : WeierstrassCurve (ResidueField O))
      (gd : Gd O.valuation (rs O) W W') (γ : Pt W' →+ Pt W'), (∀ z ∈ S P, z ∈ O) →
      (∀ P ∉ C, (∀ z ∈ I C P, z ∈ O) → γ (rh gd P) ≠ 0 ∧
        xc (γ (rh gd P)) = rs O (κ * X.nx C T₁ P + xc R₁) ∧ X.ps (γ (rh gd P)) = rs O (e * X.ny C P)) →
      ∃ h, γ (rh gd P) = .some (rs O (Xf P)) (rs O (Yf P)) h := by
    intro P hP O W' gd γ hS hG
    obtain ⟨a, b, c⟩ := hG P hP fun z hz => hS z (Finset.mem_union_left _ hz)
    exact coords gd a b (by rw [c, hps]) (hS _ (by simp [S])) (hS _ (by simp [S])) (hS _ (by simp [S]))
  have eqn : ∀ P ∉ C, W.toAffine.Equation (Xf P) (Yf P) := fun P hP => by
    by_contra hE0
    rw [Affine.equation_iff] at hE0
    have hE : Yf P ^ 2 + W.a₁ * Xf P * Yf P + W.a₃ * Yf P - (Xf P ^ 3 + W.a₂ * Xf P ^ 2 + W.a₄ * Xf P + W.a₆) ≠ 0 :=
      sub_ne_zero.2 hE0
    obtain ⟨O, W', gd, γ, hS, -, hG⟩ := GP (S P ∪ {(Yf P ^ 2 + W.a₁ * Xf P * Yf P + W.a₃ * Yf P -
      (Xf P ^ 3 + W.a₂ * Xf P ^ 2 + W.a₄ * Xf P + W.a₆))⁻¹})
    obtain ⟨h, -⟩ := loc P hP O W' gd γ (fun z hz => hS z (Finset.mem_union_left _ hz)) hG
    have ix : Xf P ∈ O := hS _ (by simp [S])
    have iy : Yf P ∈ O := hS _ (by simp [S])
    have := (Affine.equation_iff _ _).1 h.1
    rw [← sub_eq_zero, ← residue_weierstrass_equation gd ix iy] at this
    have m := residue_mul_of_mem (sub_mem (add_mem (add_mem (pow_mem iy 2) (mul_mem (mul_mem (coef gd).1 ix) iy))
      (mul_mem (coef gd).2.2.1 iy)) (add_mem (add_mem (add_mem (pow_mem ix 3) (mul_mem (coef gd).2.1
        (pow_mem ix 2))) (mul_mem (coef gd).2.2.2.1 ix)) (coef gd).2.2.2.2)) (hS _ (by simp)
      : (Yf P ^ 2 + W.a₁ * Xf P * Yf P + W.a₃ * Yf P - (Xf P ^ 3 + W.a₂ * Xf P ^ 2 + W.a₄ * Xf P + W.a₆))⁻¹ ∈ O)
    rw [mul_inv_cancel₀ hE, residue_one₂, this, zero_mul] at m
    exact one_ne_zero m
  let f₀ : Pt W → Pt W := fun P => if h : P ∈ C then 0 else
    .some (Xf P) (Yf P) ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 (eqn P h))
  have rf : ∀ P (O : ValuationSubring Qb) (W' : WeierstrassCurve (ResidueField O))
      (gd : Gd O.valuation (rs O) W W') (γ : Pt W' →+ Pt W'), (∀ z ∈ S P, z ∈ O) →
      (∀ P ∈ C, γ (rh gd P) = 0) → (∀ P ∉ C, (∀ z ∈ I C P, z ∈ O) → γ (rh gd P) ≠ 0 ∧
        xc (γ (rh gd P)) = rs O (κ * X.nx C T₁ P + xc R₁) ∧ X.ps (γ (rh gd P)) = rs O (e * X.ny C P)) →
      rh gd (f₀ P) = γ (rh gd P) := by
    intro P O W' gd γ hS hC hG
    by_cases hP : P ∈ C
    · simp only [f₀, dif_pos hP, map_zero, hC P hP]
    obtain ⟨h, e1⟩ := loc P hP O W' gd γ hS hG
    rw [e1]
    simp only [f₀, dif_neg hP]
    obtain ⟨-, _, e2⟩ := (t_red fg _ _ _ _ _ _ _ gd).2.2.2.1 _ _
      ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 (eqn P hP)) (vle (hS _ (by simp [S])))
    exact e2
  have add : ∀ P R, f₀ (P + R) = f₀ P + f₀ R := fun P R => by
    by_contra hD0
    have hD := sub_ne_zero.2 hD0
    rw [sub_add_eq_sub_sub] at hD
    obtain ⟨O, W', gd, γ, hS, hC, hG⟩ := GP (S P ∪ S R ∪ S (P + R) ∪ {xc (f₀ (P + R) - f₀ P - f₀ R)})
    refine rz gd hD (hS _ (by simp)) ?_
    rw [map_sub, map_sub, rf _ O W' gd γ (fun z hz => hS z (by simp [hz])) hC hG,
      rf _ O W' gd γ (fun z hz => hS z (by simp [hz])) hC hG, rf _ O W' gd γ (fun z hz => hS z (by simp [hz])) hC hG,
      map_add, map_add, sub_sub, sub_self]
  refine ⟨AddMonoidHom.mk' f₀ add, fun P => ⟨fun h => by simp [f₀, h], fun h => ?_⟩, fun P hP => ?_⟩
  · by_contra hP
    simp [f₀, hP] at h
  · simp only [AddMonoidHom.mk'_apply, f₀, dif_neg hP]
    exact ⟨rfl, (hps P).symm⟩

theorem lif : X.EndomorphismLiftCharZero := by
  intro W N hΔ hN hR
  obtain ⟨T₁, T₂, t1, t2, t12, h1, h2⟩ := two_pts hΔ
  obtain ⟨C, R₁, R₂, -, hR2, hall⟩ := stage1 hΔ hN hR h1 h2
  obtain ⟨κ, e, GP⟩ := stage2 hΔ hN t1 t2 t12 h1 h2 hR2 hall
  obtain ⟨f, hk, hf⟩ := build hΔ GP
  obtain ⟨B, pl, -, -, hNP⟩ := exists_place_integral_off_finite hN hall ∅
  exact ⟨f, C, T₁, κ, xc R₁, e, cardC pl hΔ hNP, hk, hf⟩
end TotallyRealModularity.X.L

namespace TotallyRealModularity.X
theorem rat : EndomorphismRationality := L.ratL
theorem lif : EndomorphismLiftCharZero := L.lif
theorem reductionEndomorphismsOfInputs_holds : ReductionEndomorphismsOfInputs := L.reductionEndomorphismsOfInputs_holds
end TotallyRealModularity.X
end
end
