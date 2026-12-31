import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.StableLineStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnramifiedApproximation
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FunctionFieldStatements
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Criterion
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LegendreCurves
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial IsLocalRing ModularityOverCMFields.CurveReductionLemmas
open EllipticTateModule.GoodReductionValuationRing
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.ReductionKernelTorsionCount

theorem exists_bound_valuation_le_one (z : Qb) : ∃ b : ℕ, ∀ (l : ℕ) (O : ValuationSubring Qb) (P : Ideal Zb), l.Prime → b < l → P.IsMaximal →
    (l : Zb) ∈ P → IsValuationRingOf O P → O.valuation z ≤ 1 := by
  have ha : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨m, m0, hm⟩ := ha.exists_integral_multiple
  refine ⟨m.natAbs, fun l O P lp lb hP lP h => ?_⟩
  have hmP : ((m : ℤ) : Zb) ∉ P := fun c => by
    have cop : IsCoprime m (l : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime l m.natAbs := (Nat.Prime.coprime_iff_not_dvd lp).2 fun d =>
        absurd (Nat.le_of_dvd (Int.natAbs_pos.2 m0) d) (by omega)
      simpa [Int.gcd, Nat.coprime_comm] using this.symm
    obtain ⟨u, w, huw⟩ := cop
    have : (1 : Zb) ∈ P := by
      have e : (1 : Zb) = (u : Zb) * (m : Zb) + (w : Zb) * (l : Zb) := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) huw.symm
      rw [e]; exact P.add_mem (P.mul_mem_left _ c) (P.mul_mem_left _ lP)
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 this)
  have v1' : O.valuation (m : Qb) = 1 := by simpa using v1 h hmP
  have hx := (h ⟨m • z, hm⟩).1
  have : O.valuation (m • z) ≤ 1 := (O.valuation_le_one_iff _).2 hx
  rwa [zsmul_eq_mul, map_mul, v1', one_mul] at this
end ModularityOverCMFields.ReductionKernelTorsionCount
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial IsLocalRing ModularityOverCMFields.CurveReductionLemmas
open EllipticTateModule.GoodReductionValuationRing
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.ReductionKernelTorsionCount

theorem cnt {l : ℕ} {K' : Type} [Field K'] {O : ValuationSubring Qb} {e : Fin 3 → Qb} {W' : WeierstrassCurve K'}
    (r : Pt (lg e) →+ Pt W') (lp : l.Prime) (hA : Nat.card {T : Pt (lg e) // l • T = 0} = l ^ 2)
    (hF : Finite {T : Pt (lg e) // l • T = 0})
    (hk : ∀ T, r T = 0 ↔ E1 O.valuation T) (c1 : Nat.card {Q : Pt W' // l • Q = 0} = l)
    (hs : ∀ Q : Pt W', l • Q = 0 → ∃ T : Pt (lg e), l • T = 0 ∧ r T = Q) :
    Nat.card {T : Pt (lg e) // l • T = 0 ∧ E1 O.valuation T} = l := by
  let A : AddSubgroup (Pt (lg e)) := (nsmulAddMonoidHom l : Pt (lg e) →+ Pt (lg e)).ker
  have mA : ∀ T, T ∈ A ↔ l • T = 0 := fun T => by simp [A, AddMonoidHom.mem_ker]
  let φ : A →+ Pt W' := r.comp A.subtype
  have eA : Nat.card A = l ^ 2 := by
    rw [← hA]; exact Nat.card_congr ⟨fun x => ⟨x.1, (mA _).1 x.2⟩, fun x => ⟨x.1, (mA _).2 x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have eK : Nat.card φ.ker = Nat.card {T : Pt (lg e) // l • T = 0 ∧ E1 O.valuation T} :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, (mA _).1 x.1.2, (hk _).1 (AddMonoidHom.mem_ker.1 x.2)⟩,
      fun x => ⟨⟨x.1, (mA _).2 x.2.1⟩, AddMonoidHom.mem_ker.2 ((hk _).2 x.2.2)⟩, fun _ => rfl, fun _ => rfl⟩
  have eR : Nat.card φ.range = l := by
    rw [← c1]
    refine Nat.card_congr ⟨fun x => ⟨x.1, ?_⟩, fun x => ⟨x.1, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨y, hy⟩ := x.2
      rw [← hy, ← map_nsmul]
      have : l • y = 0 := Subtype.ext ((mA _).1 y.2)
      rw [this, map_zero]
    · obtain ⟨T, hT, hr⟩ := hs x.1 x.2
      exact ⟨⟨T, (mA _).2 hT⟩, hr⟩
  have := AddSubgroup.card_mul_index φ.ker
  rw [AddSubgroup.index_ker, eR, eA, eK] at this
  exact Nat.eq_of_mul_eq_mul_right lp.pos (by rw [this]; ring)

theorem card_torsion_kernelOfReduction {k : Fld} {e : Fin 3 → Qb} {l : ℕ} [hp : Fact l.Prime] {O : ValuationSubring Qb} {P : Ideal Zb}
    (hW : IsEllipticCurveOver k (lg e)) (hm : P.IsMaximal) (lP : (l : Zb) ∈ P) (h : IsValuationRingOf O P) (l5 : 5 < l)
    (hi : IsIntegralUnitDiscriminant O.valuation (lg e)) (sp : SplC l (tf k (lg e) 5)) :
    Nat.card {T : Pt (lg e) // l • T = 0 ∧ E1 O.valuation T} = l := by
  have := hW.fd
  let W' : WeierstrassCurve (ResidueField O) :=
    ⟨rs O (lg e).a₁, rs O (lg e).a₂, rs O (lg e).a₃, rs O (lg e).a₄, rs O (lg e).a₆⟩
  have G : Gd O.valuation (rs O) (lg e) W' := ⟨rd O, hi, rfl⟩
  have gA : GoodAt k (lg e) P (T.trF W' (normOfPlaceUnder k P)) :=
    ⟨O, 1, W', h, ⟨k.one_mem, k.zero_mem, k.zero_mem, k.zero_mem⟩, by rw [one_smul]; exact G, rfl⟩
  obtain ⟨q, nd, -⟩ := L.fiveTorsionSplitOrdinary_holds k (lg e) l P _ hW hp.out l5 sp hm lP gA
  have : CharP (ResidueField O) l := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (th h), th0]; exact lP)
  have := O.isAlgClosed_residueField
  have : Fact l.Prime := hp
  let F : ResidueField O →+* ResidueField O := frobenius (ResidueField O) l
  have hFq : ∀ x, F x = x ^ normOfPlaceUnder k P := fun x => by rw [q]; rfl
  have R := L.red _ _ _ _ _ _ _ G
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
  have fr : ∀ a : Zb, th h (φ • a) = F (th h a) := fun a => by
    rw [hFq, ← map_pow, ← sub_eq_zero, ← map_sub, th0]; exact hφ.2 a
  have hl := WeilDeligneTheory.frob_loc hφ
  have w := weierstrassCurve_map_gal_eq hW hl.2
  have wF : W'.map F = W' := map_reduction_eq G _ F w fun x hx => residue_decomposition_smul hm h hl.1 F fr ((O.valuation_le_one_iff _).1 hx)
  obtain ⟨qd, -, cd⟩ := L.n2 _ l 1 l W' F (T.trF W' (normOfPlaceUnder k P)) hp.out one_pos (pow_one l).symm (fun x => by rw [hFq, q]) wF R.1 (by rw [q])
  obtain ⟨Fi, Fa, -⟩ := (L.pm _ _ W').1 F W' wF.symm
  have c1 : Nat.card {Q : Pt W' // l • Q = 0} = l := by
    let F' := AddMonoidHom.mk' _ Fa
    have : ∀ Q, T.trF W' (normOfPlaceUnder k P) • Q + (-1 : ℤ) • pm W' W' F Q = 0 ↔ l • Q = 0 := fun Q => by
      rw [← map_eq_zero_iff F' Fi, map_add, map_zsmul, map_zsmul, eq_neg_of_add_eq_zero_right (qd Q)]
      simp only [F', AddMonoidHom.mk'_apply, neg_smul, one_smul, sub_eq_add_neg, neg_add_rev, neg_neg]
    have c := (cd (T.trF W' (normOfPlaceUnder k P)) (-1) (by rwa [q] at nd ⊢)).1
    simp only [this] at c
    have : (Nat.card {Q : Pt W' // l • Q = 0} : ℤ) = l := by rw [c]; ring
    exact_mod_cast this
  have n1 := L.n1 _ (lg e) l hW.ne hp.out.ne_zero
  refine cnt (AddMonoidHom.mk' _ R.2.1) hp.out (n1.2.2 (by exact_mod_cast hp.out.ne_zero) ▸ rfl) n1.2.1 R.2.2.1 c1 fun Q hQ => ?_
  obtain ⟨T, hT, rT⟩ := L.ord _ _ _ _ _ _ _ l hp.out (by exact_mod_cast hp.out.ne_zero) G (fun z => by
    obtain ⟨x, rfl⟩ := residue_surjective z
    exact ⟨x, (O.valuation_le_one_iff _).2 x.2, dif_pos x.2⟩) c1 1 Q (by rwa [pow_one])
  exact ⟨T, by rwa [pow_one] at hT, rT⟩
end ModularityOverCMFields.ReductionKernelTorsionCount
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreReductionKernel
open ModularityOverCMFields.CurveReductionLemmas

theorem valuation_natCast_le_one₈ (O : ValuationSubring Qb) (n : ℕ) : O.valuation (n : Qb) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (natCast_mem O n)

theorem valuation_two_eq_one {l : ℕ} (O : ValuationSubring Qb) (hl : l.Prime) (h5 : 5 ≤ l) (hv : O.valuation (l : Qb) < 1) :
    O.valuation (2 : Qb) = 1 := by
  by_contra hne
  have h2 : O.valuation (2 : Qb) < 1 := lt_of_le_of_ne (by exact_mod_cast valuation_natCast_le_one₈ O 2) hne
  obtain ⟨k, hk⟩ := (hl.eq_two_or_odd').resolve_left (by omega)
  have e1 : (1 : Qb) = (l : Qb) - 2 * (k : Qb) := by rw [hk]; push_cast; ring
  have h3 : O.valuation (2 * (k : Qb)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_natCast_le_one₈ O k)) h2
  have h4 := O.valuation.map_sub (l : Qb) (2 * (k : Qb))
  rw [← e1, map_one] at h4
  exact absurd h4 (not_le.2 (max_lt hv h3))

theorem valuation_add_le_one {O : ValuationSubring Qb} {a b : Qb} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a + b) ≤ 1 := (O.valuation.map_add a b).trans (max_le ha hb)
theorem valuation_sub_le_one {O : ValuationSubring Qb} {a b : Qb} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a - b) ≤ 1 := (O.valuation.map_sub a b).trans (max_le ha hb)
theorem valuation_mul_le_one {O : ValuationSubring Qb} {a b : Qb} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem delta (e : Fin 3 → Qb) : (lg e).Δ = 16 * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, lg]
  ring

theorem integralCoefficients_of_goodOrdinary {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb} (h : GoodOrdinaryReductionAt l O e) : IsIntegralUnitDiscriminant O.valuation (lg e) := by
  have hi := h.int
  have h2 := valuation_two_eq_one O h.five.1 h.five.2.1 h.five.2.2
  have h16 : O.valuation (16 : Qb) = 1 := by
    have : (16 : Qb) = 2 ^ 4 := by norm_num
    rw [this, map_pow, h2, one_pow]
  refine ⟨by simp [lg], ?_, by simp [lg], ?_, ?_, ?_⟩
  · simp only [lg, Valuation.map_neg]; exact valuation_add_le_one (valuation_add_le_one (hi 0) (hi 1)) (hi 2)
  · simp only [lg]; exact valuation_add_le_one (valuation_add_le_one (valuation_mul_le_one (hi 0) (hi 1)) (valuation_mul_le_one (hi 0) (hi 2))) (valuation_mul_le_one (hi 1) (hi 2))
  · simp only [lg, Valuation.map_neg]; exact valuation_mul_le_one (valuation_mul_le_one (hi 0) (hi 1)) (hi 2)
  · rw [delta, map_mul, map_pow, map_mul, map_mul, h16, h.unit 0 1 (by decide), h.unit 0 2 (by decide),
      h.unit 1 2 (by decide)]
    simp

theorem distinctRoots_of_goodOrdinary {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb} (h : GoodOrdinaryReductionAt l O e) : DistinctRoots e := by
  have key : ∀ i j : Fin 3, i ≠ j → e i ≠ e j := fun i j hij hh => by
    have := h.unit i j hij
    rw [hh, sub_self, map_zero] at this
    exact zero_ne_one this
  exact ⟨key 0 1 (by decide), key 0 2 (by decide), key 1 2 (by decide)⟩

theorem nonsingular_twoTorsion_point {e : Fin 3 → Qb} (hd : DistinctRoots e) (i : Fin 3) : (lg e).toAffine.Nonsingular (e i) 0 := by
  obtain ⟨h1, h2, h3⟩ := hd
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [lg]
  refine ⟨?_, Or.inl ?_⟩
  · fin_cases i <;> simp <;> ring
  · have s1 := sub_ne_zero.2 h1
    have s2 := sub_ne_zero.2 h2
    have s3 := sub_ne_zero.2 h3
    fin_cases i
    · intro hh; apply mul_ne_zero s1 s2; simp at hh; linear_combination -hh
    · intro hh; apply mul_ne_zero s1 s3; simp at hh; linear_combination hh
    · intro hh; apply mul_ne_zero s2 s3; simp at hh; linear_combination -hh

def tw {e : Fin 3 → Qb} (hd : DistinctRoots e) (i : Fin 3) : Pt (lg e) := .some (e i) 0 (nonsingular_twoTorsion_point hd i)

theorem neg_tw {e : Fin 3 → Qb} (hd : DistinctRoots e) (i : Fin 3) : -tw hd i = tw hd i := by
  unfold tw
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp [WeierstrassCurve.Affine.negY, lg]

theorem tw_ne {e : Fin 3 → Qb} (hd : DistinctRoots e) (i : Fin 3) : tw hd i ≠ 0 := by
  intro h; cases h

theorem xCoord_twoTorsionPoint {e : Fin 3 → Qb} (hd : DistinctRoots e) (i : Fin 3) : xc (tw hd i) = e i := rfl

section good
variable {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb} (h : GoodOrdinaryReductionAt l O e)
include h

theorem kernelOfReduction_add {P Q : Pt (lg e)} (hP : E1 O.valuation P) (hQ : E1 O.valuation Q) : E1 O.valuation (P + Q) :=
  (EllipticTateModule.fg _ _ O.valuation _ P Q (integralCoefficients_of_goodOrdinary h) hP hQ).1
theorem kernelOfReduction_neg {P : Pt (lg e)} (hP : E1 O.valuation P) : E1 O.valuation (-P) :=
  (EllipticTateModule.fg _ _ O.valuation _ P P (integralCoefficients_of_goodOrdinary h) hP hP).2.1
theorem kernelOfReduction_sub {P Q : Pt (lg e)} (hP : E1 O.valuation P) (hQ : E1 O.valuation Q) : E1 O.valuation (P - Q) := by
  rw [sub_eq_add_neg]; exact kernelOfReduction_add h hP (kernelOfReduction_neg h hQ)
theorem kernelOfReduction_two_nsmul {P : Pt (lg e)} (hP : E1 O.valuation P) : E1 O.valuation (2 • P) := by
  rw [two_nsmul]; exact kernelOfReduction_add h hP hP
omit h in
theorem ne0 {P : Pt (lg e)} (hP : ¬ E1 O.valuation P) : P ≠ 0 := fun hh => hP (Or.inl hh)
omit h in
theorem vle {P : Pt (lg e)} (hP : ¬ E1 O.valuation P) : O.valuation (xc P) ≤ 1 :=
  not_lt.1 fun hh => hP (Or.inr hh)
omit h in
theorem hv1 {P : Pt (lg e)} (hP : ¬ E1 O.valuation P) : LocalNaiveHeight O.valuation P = 1 := max_eq_left (vle hP)

theorem legendreCurve_discriminant_ne_zero : (lg e).Δ ≠ 0 := by
  intro hh
  have := (integralCoefficients_of_goodOrdinary h).Δ
  rw [hh, map_zero] at this
  exact zero_ne_one this

theorem r2 {P Q : Pt (lg e)} (hP : ¬ E1 O.valuation P) (hQ : ¬ E1 O.valuation Q) (h1 : P ≠ Q) (h2 : P ≠ -Q) :
    LocalNaiveHeight O.valuation (P + Q) * LocalNaiveHeight O.valuation (P - Q) * O.valuation (xc P - xc Q) ^ 2 = 1 := by
  obtain ⟨t, _, ht, hl⟩ := EllipticTateModule.loc Qb (lg e) P Q (legendreCurve_discriminant_ne_zero h)
  have := hl _ O.valuation (integralCoefficients_of_goodOrdinary h)
  rw [ht (ne0 hP) (ne0 hQ) h1 h2, hv1 hP, hv1 hQ, map_pow] at this
  simpa using this

theorem r1 {P Q : Pt (lg e)} (hP : ¬ E1 O.valuation P) (hQ : ¬ E1 O.valuation Q)
    (hv : O.valuation (xc P - xc Q) < 1) : E1 O.valuation (P + Q) ∨ E1 O.valuation (P - Q) := by
  by_cases h1 : P = Q
  · right; left; rw [h1, sub_self]
  by_cases h2 : P = -Q
  · left; left; rw [h2, neg_add_cancel]
  by_contra hh
  push Not at hh
  have := r2 h hP hQ h1 h2
  rw [hv1 hh.1, hv1 hh.2, one_mul, one_mul] at this
  exact absurd this (ne_of_lt (pow_lt_one₀ zero_le hv (by norm_num)))

theorem tw_not (hd : DistinctRoots e) (i : Fin 3) : ¬ E1 O.valuation (tw hd i) := by
  rintro (hh | hh)
  · exact tw_ne hd i hh
  · exact absurd (h.int i) (not_le.2 hh)

theorem valuation_xCoord_sub_root_eq_one (hd : DistinctRoots e) (i : Fin 3) {Q : Pt (lg e)} (hQ : ¬ E1 O.valuation Q)
    (h2 : ¬ E1 O.valuation (Q + tw hd i)) : O.valuation (xc Q - e i) = 1 := by
  refine le_antisymm (valuation_sub_le_one (vle hQ) (h.int i)) (not_lt.1 fun hh => ?_)
  have := r1 h hQ (tw_not h hd i) hh
  rw [sub_eq_add_neg, neg_tw, or_self] at this
  exact h2 this

end good
end ModularityOverCMFields.LegendreReductionKernel
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreReductionKernel
open ModularityOverCMFields.CurveReductionLemmas

theorem two_tw {e : Fin 3 → Qb} (hd : DistinctRoots e) (i : Fin 3) : 2 • tw hd i = 0 := by
  rw [two_nsmul]; nth_rw 1 [← neg_tw hd i]; exact neg_add_cancel _

section quo
variable {l m : ℕ} {O : ValuationSubring Qb} {e f : Fin 3 → Qb} {C : Finset (Pt (lg e))}
  {φ : Pt (lg e) →+ Pt (lg f)} (h : GoodOrdinaryReductionAt l O e) (hQ : Quo e f C φ) (hm : ∀ T ∈ C, l ^ m • T = 0)
  (hE : ∀ T ∈ C, E1 O.valuation T → T = 0) (hf : O.valuation (f 0) ≤ 1)

omit hm in
include h in
theorem e1nsmul {P : Pt (lg e)} (hP : E1 O.valuation P) (n : ℕ) : E1 O.valuation (n • P) := by
  induction n with
  | zero => rw [zero_nsmul]; exact Or.inl rfl
  | succ n ih => rw [succ_nsmul]; exact kernelOfReduction_add h ih hP

include hQ in
theorem c0 : (0 : Pt (lg e)) ∈ C := (hQ.ker 0).2 (map_zero φ)
include hQ in
theorem legendrePoint_add_mem {S T : Pt (lg e)} (hS : S ∈ C) (hT : T ∈ C) : S + T ∈ C :=
  (hQ.ker _).2 (by rw [map_add, (hQ.ker S).1 hS, (hQ.ker T).1 hT, add_zero])
include hQ in
theorem nsmul_mem_torsionSubset {T : Pt (lg e)} (hT : T ∈ C) (n : ℕ) : n • T ∈ C :=
  (hQ.ker _).2 (by rw [map_nsmul, (hQ.ker T).1 hT, smul_zero])

include h hm in
theorem eq_zero_of_mem_of_two_smul_eq_zero {T : Pt (lg e)} (hT : T ∈ C) (h2 : 2 • T = 0) : T = 0 := by
  have hl : Nat.Coprime (l ^ m) 2 := Nat.Coprime.pow_left _
    ((Nat.coprime_primes h.five.1 Nat.prime_two).2 (by have := h.five.2.1; omega))
  have d1 := addOrderOf_dvd_of_nsmul_eq_zero (hm T hT)
  have d2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have d3 := Nat.dvd_gcd d1 d2
  rw [hl] at d3
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 d3)

include hE in
theorem not_mem_kernelOfReduction_of_ne_zero {T : Pt (lg e)} (hT : T ∈ C) (h0 : T ≠ 0) : ¬ E1 O.valuation T := fun hh => h0 (hE T hT hh)

include h hQ hm hE in
theorem eq_zero_of_add_twoTorsion_mem_kernelOfReduction (hd : DistinctRoots e) (i : Fin 3) {T : Pt (lg e)} (hT : T ∈ C) (hh : E1 O.valuation (T + tw hd i)) : T = 0 := by
  have := kernelOfReduction_two_nsmul h hh
  rw [nsmul_add, two_tw, add_zero] at this
  exact eq_zero_of_mem_of_two_smul_eq_zero h hm hT (hE _ (nsmul_mem_torsionSubset hQ hT 2) this)

include h hQ hm hE in
theorem ccu (hd : DistinctRoots e) (i : Fin 3) : O.valuation (cc C (e i)) = 1 := by
  unfold cc
  rw [map_prod]
  refine Finset.prod_eq_one fun T hT => ?_
  have h0 := (Finset.mem_erase.1 hT).1
  have hC := (Finset.mem_erase.1 hT).2
  exact valuation_xCoord_sub_root_eq_one h hd i (not_mem_kernelOfReduction_of_ne_zero hE hC h0) fun hh => h0 (eq_zero_of_add_twoTorsion_mem_kernelOfReduction h hQ hm hE hd i hC hh)

include h hm in
theorem twC (hd : DistinctRoots e) (i : Fin 3) : tw hd i ∉ C := fun hh => tw_ne hd i (eq_zero_of_mem_of_two_smul_eq_zero h hm hh (two_tw hd i))

include h in
theorem not_kernelOfReduction_twoTorsion_add (hd : DistinctRoots e) {i j : Fin 3} (hij : i ≠ j) : ¬ E1 O.valuation (tw hd i + tw hd j) := by
  intro hh
  have hne : e i ≠ e j := fun h' => by
    have := h.unit i j hij
    rw [h', sub_self, map_zero] at this
    exact zero_ne_one this
  have h1 : tw hd i ≠ tw hd j := fun h' => hne (congrArg xc h')
  have h2 : tw hd i ≠ - tw hd j := by rw [neg_tw]; exact h1
  have := r2 h (tw_not h hd i) (tw_not h hd j) h1 h2
  rw [sub_eq_add_neg, neg_tw, xCoord_twoTorsionPoint, xCoord_twoTorsionPoint, h.unit i j hij] at this
  rcases hh with hh | hh
  · exact h2 (eq_neg_of_add_eq_zero_left hh)
  · have h3 : 1 < LocalNaiveHeight O.valuation (tw hd i + tw hd j) := lt_of_lt_of_le hh (le_max_right _ _)
    have : LocalNaiveHeight O.valuation (tw hd i + tw hd j) ^ 2 = 1 := by simpa [sq] using this
    exact absurd this (ne_of_gt (one_lt_pow₀ h3 two_ne_zero))

include h hQ hm hE in
theorem funit {i j : Fin 3} (hij : i ≠ j) : O.valuation (f i - f j) = 1 := by
  have hd := distinctRoots_of_goodOrdinary h
  have hC := twC h hm hd i
  have h1 := hQ.nrm _ hC i
  have h2 := hQ.nrm _ hC j
  have z : ∏ T ∈ C, (xc (tw hd i + T) - e i) = 0 :=
    Finset.prod_eq_zero (c0 hQ) (by rw [add_zero, xCoord_twoTorsionPoint, sub_self])
  rw [z, zero_div] at h1
  have e1 : f i - f j = (∏ T ∈ C, (xc (tw hd i + T) - e j)) / cc C (e j) := by
    rw [← h2]; linear_combination -h1
  rw [e1, map_div₀, ccu h hQ hm hE hd j, div_one, map_prod]
  refine Finset.prod_eq_one fun T hT => ?_
  by_cases h0 : T = 0
  · subst h0
    rw [add_zero]
    refine valuation_xCoord_sub_root_eq_one h hd j (tw_not h hd i) (not_kernelOfReduction_twoTorsion_add h hd hij)
  · have n1 : ¬ E1 O.valuation (tw hd i + T) := fun hh =>
      h0 (eq_zero_of_add_twoTorsion_mem_kernelOfReduction h hQ hm hE hd i hT (by rwa [add_comm]))
    refine valuation_xCoord_sub_root_eq_one h hd j n1 fun hh => h0 ?_
    have := kernelOfReduction_two_nsmul h hh
    rw [nsmul_add, two_tw, add_zero, nsmul_add, two_tw, zero_add] at this
    exact eq_zero_of_mem_of_two_smul_eq_zero h hm hT (hE _ (nsmul_mem_torsionSubset hQ hT 2) this)

include h hQ hm hE hf in
theorem fint (i : Fin 3) : O.valuation (f i) ≤ 1 := by
  by_cases h0 : i = 0
  · rw [h0]; exact hf
  · have := valuation_add_le_one (le_of_eq (funit h hQ hm hE h0)) hf
    rwa [sub_add_cancel] at this

include h hQ hm hE hf in
theorem kernelOfReduction_map {P : Pt (lg e)} (hP : E1 O.valuation P) : E1 O.valuation (φ P) := by
  have hd := distinctRoots_of_goodOrdinary h
  by_cases h0 : P = 0
  · left; rw [h0, map_zero]
  have hv : 1 < O.valuation (xc P) := hP.resolve_left h0
  have hC : P ∉ C := fun hh => h0 (hE P hh hP)
  have h1 := hQ.nrm P hC 0
  rw [← Finset.mul_prod_erase C _ (c0 hQ), add_zero] at h1
  have h2 : O.valuation (∏ T ∈ C.erase 0, (xc (P + T) - e 0)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun T hT => ?_
    have t0 := (Finset.mem_erase.1 hT).1
    have tC := (Finset.mem_erase.1 hT).2
    have n1 : ¬ E1 O.valuation (P + T) := fun hh => by
      have := kernelOfReduction_sub h hh hP
      rw [add_sub_cancel_left] at this
      exact t0 (hE T tC this)
    refine valuation_xCoord_sub_root_eq_one h hd 0 n1 fun hh => t0 (eq_zero_of_add_twoTorsion_mem_kernelOfReduction h hQ hm hE hd 0 tC ?_)
    have := kernelOfReduction_sub h hh hP
    rwa [add_assoc, add_sub_cancel_left] at this
  have h3 : O.valuation (xc P - e 0) = O.valuation (xc P) :=
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (h.int 0) hv)
  have h4 : O.valuation (xc (φ P) - f 0) = O.valuation (xc P) := by
    rw [h1, map_div₀, ccu h hQ hm hE hd 0, div_one, map_mul, h2, mul_one, h3]
  right
  by_contra hh
  exact absurd (valuation_sub_le_one (not_lt.1 hh) hf) (not_le.2 (h4 ▸ hv))

include h hQ hm hE hf in
theorem pull {P : Pt (lg e)} (hP : E1 O.valuation (φ P)) : ∃ T ∈ C, E1 O.valuation (P + T) := by
  have hd := distinctRoots_of_goodOrdinary h
  by_contra hh
  push Not at hh
  have hC : P ∉ C := fun hc => hh (-P) ((hQ.ker _).2 (by rw [map_neg, (hQ.ker P).1 hc, neg_zero]))
    (Or.inl (add_neg_cancel P))
  rcases hP with hP | hP
  · exact hC ((hQ.ker P).2 hP)
  have h1 := hQ.nrm P hC 0
  have h2 : O.valuation (∏ T ∈ C, (xc (P + T) - e 0)) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one' fun T hT => valuation_sub_le_one (vle (hh T hT)) (h.int 0)
  have h3 : O.valuation (xc (φ P) - f 0) ≤ 1 := by
    rw [h1, map_div₀, ccu h hQ hm hE hd 0, div_one]; exact h2
  have := valuation_add_le_one h3 hf
  rw [sub_add_cancel] at this
  exact absurd this (not_le.2 hP)

include h hQ hm hE hf in
theorem goF : GoodOrdinaryReductionAt l O f := by
  refine ⟨h.five, fint h hQ hm hE hf, fun i j hij => funit h hQ hm hE hij, ?_⟩
  refine (Nat.card_eq_of_bijective
    (fun T : {T : Pt (lg e) // l • T = 0 ∧ E1 O.valuation T} =>
      (⟨φ T.1, by rw [← map_nsmul, T.2.1, map_zero], kernelOfReduction_map h hQ hm hE hf T.2.2⟩ :
        {T : Pt (lg f) // l • T = 0 ∧ E1 O.valuation T})) ⟨?_, ?_⟩).symm.trans h.ord
  · rintro ⟨S, _, s2⟩ ⟨T, _, t2⟩ hh
    have h1 : φ S = φ T := congrArg Subtype.val hh
    have h2 : S - T ∈ C := (hQ.ker _).2 (by rw [map_sub, h1, sub_self])
    exact Subtype.ext (sub_eq_zero.1 (hE _ h2 (kernelOfReduction_sub h s2 t2)))
  · rintro ⟨S, s1, s2⟩
    obtain ⟨P, rfl⟩ := hQ.onto S
    obtain ⟨T, hT, hA⟩ := pull h hQ hm hE hf s2
    have hφ : φ (P + T) = φ P := by rw [map_add, (hQ.ker T).1 hT, add_zero]
    have h3 : l • (P + T) ∈ C := (hQ.ker _).2 (by rw [map_nsmul, hφ, s1])
    exact ⟨⟨P + T, hE _ h3 (e1nsmul h hA l), hA⟩, Subtype.ext hφ⟩

end quo
end ModularityOverCMFields.LegendreReductionKernel
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreReductionKernel
open ModularityOverCMFields.CurveReductionLemmas

theorem quoShift (hC : Comp) {e e' : Fin 3 → Qb} {C : Finset (Pt (lg e))} {φ : Pt (lg e) →+ Pt (lg e')}
    (hd' : DistinctRoots e') (hQ : Quo e e' C φ) (r : Qb) : ∃ φ', Quo e (fun i => e' i + r) C φ' := by
  obtain ⟨-, -, -, h4⟩ := hC
  have hdd : DistinctRoots (fun i => e' i + r) :=
    ⟨fun h => hd'.1 (add_right_cancel h), fun h => hd'.2.1 (add_right_cancel h), fun h => hd'.2.2 (add_right_cancel h)⟩
  obtain ⟨ψ, hb, u, r', hu, hi, hψ⟩ := h4 (fun i => e' i + r) e' hdd hd' (by simp [lam])
  have hu2 : u ^ 2 = 1 := by
    have h1 : e' 0 + r = u ^ 2 * e' 0 + r' := hi 0
    have h2 : e' 1 + r = u ^ 2 * e' 1 + r' := hi 1
    have : (u ^ 2 - 1) * (e' 1 - e' 0) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h).symm hd'.1
  have hr : r' = r := by
    have h1 : e' 0 + r = u ^ 2 * e' 0 + r' := hi 0
    rw [hu2] at h1
    linear_combination -h1
  subst hr
  refine ⟨ψ.comp φ, ⟨fun P => ?_, hb.2.comp hQ.onto, ?_, fun P hP i => ?_⟩⟩
  · rw [hQ.ker P, AddMonoidHom.comp_apply, map_eq_zero_iff ψ hb.1]
  · obtain ⟨p₁, q₁, p₂, q₂, hfin⟩ := hQ.rat
    refine ⟨p₁ + MvPolynomial.C r' * q₁, q₁, MvPolynomial.C (u ^ 3) * p₂, q₂, hfin.subset ?_⟩
    intro P hP hne
    apply hP
    obtain ⟨x, y, h, hPe, a, b, h', hφ⟩ := hne
    refine ⟨x, y, h, hPe, a, b, ?_⟩
    have e1 : MvPolynomial.eval ![x, y] (p₁ + MvPolynomial.C r' * q₁) / MvPolynomial.eval ![x, y] q₁ =
        u ^ 2 * (MvPolynomial.eval ![x, y] p₁ / MvPolynomial.eval ![x, y] q₁) + r' := by
      rw [hu2, map_add, map_mul, MvPolynomial.eval_C]; field_simp
    have e2 : MvPolynomial.eval ![x, y] (MvPolynomial.C (u ^ 3) * p₂) / MvPolynomial.eval ![x, y] q₂ =
        u ^ 3 * (MvPolynomial.eval ![x, y] p₂ / MvPolynomial.eval ![x, y] q₂) := by
      rw [map_mul, MvPolynomial.eval_C]; ring
    rw [e1, e2, AddMonoidHom.comp_apply, hφ]
    exact hψ _ _ h'
  · rw [← hQ.nrm P hP i, AddMonoidHom.comp_apply]
    have hne : φ P ≠ 0 := fun h => hP ((hQ.ker P).2 h)
    rcases hp : φ P with _ | ⟨x, y, h⟩
    · exact absurd hp hne
    · obtain ⟨h', h3⟩ := hψ x y h
      rw [h3]
      show u ^ 2 * x + r' - (e' i + r') = x - e' i
      rw [hu2]; ring

theorem valuation_lambda_eq_one {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb} (h : GoodOrdinaryReductionAt l O e) : O.valuation (lam e) = 1 := by
  unfold lam
  rw [map_div₀, h.unit 1 0 (by decide), h.unit 2 0 (by decide), div_one]

theorem valuation_le_one_of_sub_one_lt_one {O : ValuationSubring Qb} {z : Qb} (h : O.valuation (z - 1) < 1) : O.valuation z ≤ 1 := by
  have := valuation_add_le_one (O := O) (a := z - 1) (b := 1) h.le (by simp)
  rwa [sub_add_cancel] at this

theorem nearMul {O : ValuationSubring Qb} {z w : Qb} (hz : O.valuation (z - 1) < 1) (hw : O.valuation (w - 1) < 1) :
    O.valuation (z * w - 1) < 1 := by
  have e1 : z * w - 1 = (z - 1) * w + (w - 1) := by ring
  rw [e1]
  refine lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ?_ hw)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_le_one_of_sub_one_lt_one hw)) hz

theorem nearCc {l : ℕ} {O : ValuationSubring Qb} {f : Fin 3 → Qb} (h : GoodOrdinaryReductionAt l O f) {D : Finset (Pt (lg f))}
    (hD : ∀ T ∈ D, T ≠ 0 → 1 < O.valuation (xc T)) : O.valuation (cc D (f 2) / cc D (f 1) - 1) < 1 := by
  unfold cc
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_induction _ (fun z => O.valuation (z - 1) < 1) (fun a b => nearMul) (by simp) fun T hT => ?_
  have hv := hD T (Finset.mem_erase.1 hT).2 (Finset.mem_erase.1 hT).1
  have h1 : O.valuation (xc T - f 1) = O.valuation (xc T) :=
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (h.int 1) hv)
  have hne : xc T - f 1 ≠ 0 := fun hh => by
    rw [hh, map_zero] at h1
    exact absurd (h1 ▸ hv) (not_lt.2 zero_le)
  have e1 : (xc T - f 2) / (xc T - f 1) - 1 = (f 1 - f 2) / (xc T - f 1) := by
    field_simp; ring
  rw [e1, map_div₀, h.unit 1 2 (by decide), h1]
  exact (div_lt_one₀ (zero_lt_one.trans hv)).2 hv

end ModularityOverCMFields.LegendreReductionKernel
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreReductionKernel
open ModularityOverCMFields.CurveReductionLemmas

theorem cardOf {α : Type} (S : Finset α) (p : α → Prop) (hs : ∀ x, x ∈ S ↔ p x) : Nat.card {x // p x} = S.card := by
  have e : {x // p x} ≃ {x // x ∈ S} := Equiv.subtypeEquivRight (fun x => (hs x).symm)
  rw [Nat.card_congr e]; simp

theorem oddOf {A : Type} [AddCommGroup A] (S : Finset A) (h0 : 0 ∈ S) (ha : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hn : ∀ x ∈ S, -x ∈ S) {q : ℕ} (hq : Odd q) (hk : ∀ x ∈ S, q • x = 0) : Odd S.card := by
  let G : AddSubgroup A :=
    { carrier := ↑S, add_mem' := fun {a b} x y => ha a x b y, zero_mem' := h0, neg_mem' := fun {a} x => hn a x }
  have hG : Nat.card G = S.card := cardOf S (· ∈ G) (fun x => Iff.rfl) 
  have : Finite G := Finite.of_injective (fun x : G => (⟨x.1, x.2⟩ : {y // y ∈ S}))
    fun a b hab => Subtype.ext (congrArg (fun z => z.1) hab)
  by_contra hodd
  have h2 : 2 ∣ Nat.card G := hG ▸ (Nat.not_odd_iff_even.1 hodd).two_dvd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 2 h2
  have h3 : q • x = 0 := Subtype.ext (hk x.1 x.2)
  have h4 := addOrderOf_dvd_of_nsmul_eq_zero h3
  rw [hx] at h4
  exact (Nat.not_even_iff_odd.2 hq) (even_iff_two_dvd.2 h4)

theorem valuation_lambda_pow_prime_sub_lt_one (hC : Comp) (hL : OddOrderSubgroupQuotient) {l : ℕ} {O : ValuationSubring Qb} {e f : Fin 3 → Qb}
    {C : Finset (Pt (lg e))} {φ : Pt (lg e) →+ Pt (lg f)} (h : GoodOrdinaryReductionAt l O e) (hQ : Quo e f C φ) (hc : C.card = l)
    (hl : ∀ T ∈ C, l • T = 0) (hE : ∀ T ∈ C, E1 O.valuation T → T = 0) (hf : O.valuation (f 0) ≤ 1) :
    O.valuation (lam f ^ l - lam e) < 1 := by
  have hp := h.five.1
  have hm : ∀ T ∈ C, l ^ 1 • T = 0 := by simpa using hl
  have hG := goF h hQ hm hE hf
  have hd := distinctRoots_of_goodOrdinary h
  have hdf := distinctRoots_of_goodOrdinary hG
  have hn := L.n1 Qb (lg e) l (legendreCurve_discriminant_ne_zero h) hp.ne_zero
  have hl0 : (l : Qb) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hfin : {P : Pt (lg e) | l • P = 0}.Finite := Set.finite_coe_iff.1 hn.2.1
  let B : Finset (Pt (lg e)) := hfin.toFinset
  have memB : ∀ P, P ∈ B ↔ l • P = 0 := fun P => by simp [B]
  have cardB : B.card = l ^ 2 := by rw [← cardOf B _ memB]; exact hn.2.2 hl0
  let A : Finset (Pt (lg e)) := B.filter (E1 O.valuation)
  have memA : ∀ P, P ∈ A ↔ (l • P = 0 ∧ E1 O.valuation P) := fun P => by simp [A, memB]
  have cardA : A.card = l := by rw [← cardOf A _ memA]; exact h.ord
  have hsub : (C ×ˢ A).image (fun p => p.1 + p.2) ⊆ B := by
    intro P hP
    obtain ⟨⟨c, a⟩, hca, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hca
    rw [memB, nsmul_add, hl _ h1, ((memA _).1 h2).1, add_zero]
  have hinj : Set.InjOn (fun p : Pt (lg e) × Pt (lg e) => p.1 + p.2) ↑(C ×ˢ A) := by
    rintro ⟨c, a⟩ h1 ⟨c', a'⟩ h2 hh
    obtain ⟨c1, a1⟩ := Finset.mem_product.1 (Finset.mem_coe.1 h1)
    obtain ⟨c2, a2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 h2)
    simp only at hh c1 a1 c2 a2
    have hcc : c - c' ∈ C := (hQ.ker _).2 (by rw [map_sub, (hQ.ker _).1 c1, (hQ.ker _).1 c2, sub_zero])
    have he : c - c' = a' - a := by rw [sub_eq_sub_iff_add_eq_add, add_comm a' c']; exact hh
    have z := hE _ hcc (he ▸ kernelOfReduction_sub h ((memA _).1 a2).2 ((memA _).1 a1).2)
    have z1 := sub_eq_zero.1 z
    have z2 := sub_eq_zero.1 (he.symm.trans z)
    rw [z1, z2]
  have himg : (C ×ˢ A).image (fun p => p.1 + p.2) = B := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, hc, cardA, cardB, sq])
  have hAinj : Set.InjOn φ ↑A := by
    intro a h1 b h2 hh
    have hcc : a - b ∈ C := (hQ.ker _).2 (by rw [map_sub, hh, sub_self])
    exact sub_eq_zero.1 (hE _ hcc (kernelOfReduction_sub h ((memA _).1 h1).2 ((memA _).1 h2).2))
  let D : Finset (Pt (lg f)) := A.image φ
  have cardD : D.card = l := by rw [Finset.card_image_of_injOn hAinj, cardA]
  have hDE : ∀ T ∈ D, E1 O.valuation T := fun T hT => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hT
    exact kernelOfReduction_map h hQ hm hE hf ((memA _).1 ha).2
  have hSub : CurveReductionLemmas.Sub D := by
    refine ⟨Finset.mem_image.2 ⟨0, (memA _).2 ⟨smul_zero _, Or.inl rfl⟩, map_zero φ⟩, ?_, ?_⟩
    · intro S hS T hT
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hT
      refine Finset.mem_image.2 ⟨a + b, (memA _).2 ⟨?_, kernelOfReduction_add h ((memA _).1 ha).2 ((memA _).1 hb).2⟩, map_add φ a b⟩
      rw [nsmul_add, ((memA _).1 ha).1, ((memA _).1 hb).1, add_zero]
    · rw [cardD]; exact hp.odd_of_ne_two (by have := h.five.2.1; omega)
  obtain ⟨f', -, ψ, hψ⟩ := hL f D hdf hSub
  have hBD : ∀ P, P ∈ B ↔ φ P ∈ D := by
    intro P
    constructor
    · intro hP
      rw [← himg] at hP
      obtain ⟨⟨c, a⟩, hca, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hca
      exact Finset.mem_image.2 ⟨a, h2, by simp [map_add, (hQ.ker _).1 h1]⟩
    · intro hP
      obtain ⟨a, ha, hh⟩ := Finset.mem_image.1 hP
      have hcc : P - a ∈ C := (hQ.ker _).2 (by rw [map_sub, hh, sub_self])
      have h3 := hl _ hcc
      rw [nsmul_sub, ((memA _).1 ha).1, sub_zero] at h3
      exact (memB _).2 h3
  have q1 := hC.1 e f f' C D B φ ψ hd hdf hQ hψ hBD
  have e2 := hC.2.1 e f' B (ψ.comp φ) l hd (hp.odd_of_ne_two (by have := h.five.2.1; omega)) memB q1
  have e3 := hC.2.2.1 f f' D ψ hdf hψ
  rw [cardD] at e3
  have hρ := nearCc hG (D := D) fun T hT h0 => (hDE T hT).resolve_left h0
  have hρ2 := nearMul hρ hρ
  have e4 : lam f ^ l - lam e = lam f ^ l * -((cc D (f 2) / cc D (f 1)) * (cc D (f 2) / cc D (f 1)) - 1) := by
    rw [← e2, e3]; ring
  rw [e4, map_mul, map_pow, valuation_lambda_eq_one hG, one_pow, one_mul, Valuation.map_neg]
  exact hρ2

end ModularityOverCMFields.LegendreReductionKernel
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreReductionKernel
open ModularityOverCMFields.CurveReductionLemmas

theorem valuation_pow_sub_pow_lt_one₁₃ {O : ValuationSubring Qb} {a b : Qb} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1)
    (hab : O.valuation (a - b) < 1) (n : ℕ) : O.valuation (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    rw [e1]
    refine lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' ha n)) hab
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) ih

theorem valuation_lambda_pow_card_sub_lt_one (hC : Comp) (hL : OddOrderSubgroupQuotient) {l : ℕ} {O : ValuationSubring Qb} (n : ℕ) : ∀ (e f : Fin 3 → Qb)
    (C : Finset (Pt (lg e))) (φ : Pt (lg e) →+ Pt (lg f)) (m : ℕ), C.card ≤ n → GoodOrdinaryReductionAt l O e → Quo e f C φ →
    (∀ T ∈ C, l ^ m • T = 0) → (∀ T ∈ C, E1 O.valuation T → T = 0) → O.valuation (f 0) ≤ 1 →
    O.valuation (lam f ^ C.card - lam e) < 1 := by
  induction n with
  | zero =>
    intro e f C φ m hc h hQ
    exact absurd (Finset.card_pos.2 ⟨0, c0 hQ⟩) (by omega)
  | succ n ih =>
    intro e f C φ m hc h hQ hm hE hf
    have hp := h.five.1
    have h5 := h.five.2.1
    have hd := distinctRoots_of_goodOrdinary h
    have hG := goF h hQ hm hE hf
    have hlf := hC.2.2.1 e f C φ hd hQ
    have hpos : 0 < C.card := Finset.card_pos.2 ⟨0, c0 hQ⟩
    by_cases h1 : C.card = 1
    · have hz : C.erase 0 = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (c0 hQ), h1]
      rw [hlf, h1, pow_one, pow_one]
      simp [cc, hz]
    obtain ⟨T, hT, hT0⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) (0 : Pt (lg e))
    have hex : ∃ j, l ^ j • T = 0 := ⟨m, hm T hT⟩
    have hj0 : Nat.find hex ≠ 0 := fun h0 => by
      have := Nat.find_spec hex
      rw [h0, pow_zero, one_smul] at this
      exact hT0 this
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hk1 : l ^ k • T ≠ 0 := Nat.find_min hex (by omega)
    have hk2 : l ^ (k + 1) • T = 0 := by have := Nat.find_spec hex; rwa [hk] at this
    obtain ⟨T₁, hTd⟩ : ∃ T₁, T₁ = l ^ k • T := ⟨_, rfl⟩
    have hl₁ : l • T₁ = 0 := by rw [hTd, smul_smul, ← pow_succ']; exact hk2
    have hT₁ : T₁ ∈ C := hTd ▸ nsmul_mem_torsionSubset hQ hT _
    have : Fact l.Prime := ⟨hp⟩
    have hord : addOrderOf T₁ = l := addOrderOf_eq_prime hl₁ (hTd ▸ hk1)
    let C₁ : Finset (Pt (lg e)) := (Finset.range l).image (fun i => i • T₁)
    have hmem : ∀ P, P ∈ C₁ ↔ ∃ i : ℕ, P = i • T₁ := fun P => by
      constructor
      · intro hP
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hP
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        refine Finset.mem_image.2 ⟨i % l, Finset.mem_range.2 (Nat.mod_lt _ hp.pos), ?_⟩
        rw [← hord]; exact mod_addOrderOf_nsmul T₁ i
    have hc₁ : C₁.card = l := by
      have : Set.InjOn (fun i : ℕ => i • T₁) ↑(Finset.range l) := by
        have := nsmul_injOn_Iio_addOrderOf (x := T₁)
        rw [hord] at this
        intro a ha b hb hh
        exact this (by simpa using ha) (by simpa using hb) hh
      rw [Finset.card_image_of_injOn this, Finset.card_range]
    have hsub₁ : ∀ P ∈ C₁, P ∈ C := fun P hP => by
      obtain ⟨i, rfl⟩ := (hmem P).1 hP
      exact nsmul_mem_torsionSubset hQ hT₁ i
    have hodd : Odd l := hp.odd_of_ne_two (by omega)
    have hS₁ : CurveReductionLemmas.Sub C₁ := by
      refine ⟨(hmem 0).2 ⟨0, (zero_smul _ _).symm⟩, ?_, by rw [hc₁]; exact hodd⟩
      intro S hS R hR
      obtain ⟨i, rfl⟩ := (hmem S).1 hS
      obtain ⟨j, rfl⟩ := (hmem R).1 hR
      exact (hmem _).2 ⟨i + j, (add_nsmul _ _ _).symm⟩
    obtain ⟨e₀, hd₀, φ₀, hq₀⟩ := hL e C₁ hd hS₁
    obtain ⟨φ₁, hq₁⟩ := quoShift hC hd₀ hq₀ (-(e₀ 0))
    have hf₁ : O.valuation ((fun i => e₀ i + -(e₀ 0)) 0) ≤ 1 := by simp
    generalize (fun i => e₀ i + -(e₀ 0)) = e₁ at φ₁ hq₁ hf₁
    have hl₁' : ∀ R ∈ C₁, l • R = 0 := fun R hR => by
      obtain ⟨i, rfl⟩ := (hmem R).1 hR
      rw [smul_comm, hl₁, smul_zero]
    have hE₁ : ∀ R ∈ C₁, E1 O.valuation R → R = 0 := fun R hR => hE R (hsub₁ R hR)
    have hm₁ : ∀ R ∈ C₁, l ^ 1 • R = 0 := by simpa using hl₁'
    have hG₁ := goF h hq₁ hm₁ hE₁ hf₁
    have base := valuation_lambda_pow_prime_sub_lt_one hC hL h hq₁ hc₁ hl₁' hE₁ hf₁
    let C' : Finset (Pt (lg e₁)) := C.image φ₁
    have hker : ∀ P R, φ₁ P = φ₁ R → P - R ∈ C₁ := fun P R hh =>
      (hq₁.ker _).2 (by rw [map_sub, hh, sub_self])
    have hcard : C.card = C'.card * l := by
      rw [Finset.card_eq_sum_card_image φ₁ C]
      refine Finset.sum_const_nat fun b hb => ?_
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hb
      have : C.filter (fun P => φ₁ P = φ₁ S) = C₁.image (· + S) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, hP⟩
          exact ⟨P - S, hker _ _ hP, sub_add_cancel _ _⟩
        · rintro ⟨c, hc', rfl⟩
          exact ⟨legendrePoint_add_mem hQ (hsub₁ c hc') hS, by rw [map_add, (hq₁.ker c).1 hc', zero_add]⟩
      rw [this, Finset.card_image_of_injective _ (add_left_injective S), hc₁]
    have hm' : ∀ R ∈ C', l ^ m • R = 0 := fun R hR => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hR
      rw [← map_nsmul, hm S hS, map_zero]
    have hE' : ∀ R ∈ C', E1 O.valuation R → R = 0 := fun R hR hh => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hR
      obtain ⟨c, hc', hA⟩ := pull h hq₁ hm₁ hE₁ hf₁ hh
      have := hE _ (legendrePoint_add_mem hQ hS (hsub₁ c hc')) hA
      have h2 := congrArg φ₁ this
      rwa [map_add, (hq₁.ker c).1 hc', add_zero, map_zero] at h2
    have hneg : ∀ S ∈ C, -S ∈ C := fun S hS =>
      (hQ.ker _).2 (by rw [map_neg, (hQ.ker S).1 hS, neg_zero])
    have h0' : (0 : Pt (lg e₁)) ∈ C' := Finset.mem_image.2 ⟨0, c0 hQ, map_zero φ₁⟩
    have hadd' : ∀ S ∈ C', ∀ R ∈ C', S + R ∈ C' := fun S hS R hR => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hR
      exact Finset.mem_image.2 ⟨a + b, legendrePoint_add_mem hQ ha hb, map_add φ₁ a b⟩
    have hneg' : ∀ S ∈ C', -S ∈ C' := fun S hS => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hS
      exact Finset.mem_image.2 ⟨-a, hneg a ha, map_neg φ₁ a⟩
    have hS' : CurveReductionLemmas.Sub C' := ⟨h0', hadd', oddOf C' h0' hadd' hneg' (hodd.pow) hm'⟩
    have hd₁ := distinctRoots_of_goodOrdinary hG₁
    obtain ⟨f₀, hdf₀, φ₂₀, hq₂₀⟩ := hL e₁ C' hd₁ hS'
    obtain ⟨φ₂, hq₂⟩ := quoShift hC hdf₀ hq₂₀ (-(f₀ 0))
    have hf₂ : O.valuation ((fun i => f₀ i + -(f₀ 0)) 0) ≤ 1 := by simp
    generalize (fun i => f₀ i + -(f₀ 0)) = f₂ at φ₂ hq₂ hf₂
    have hCD : ∀ P, P ∈ C ↔ φ₁ P ∈ C' := fun P => by
      constructor
      · exact fun hP => Finset.mem_image.2 ⟨P, hP, rfl⟩
      · intro hP
        obtain ⟨a, ha, hh⟩ := Finset.mem_image.1 hP
        have := legendrePoint_add_mem hQ (hsub₁ _ (hker P a hh.symm)) ha
        rwa [sub_add_cancel] at this
    have q3 := hC.1 e e₁ f₂ C₁ C' C φ₁ φ₂ hd hd₁ hq₁ hq₂ hCD
    have hlam : lam f₂ = lam f := (hC.2.2.1 e f₂ C (φ₂.comp φ₁) hd q3).trans hlf.symm
    have hpos' : 0 < C'.card := Finset.card_pos.2 ⟨0, h0'⟩
    have hle : C'.card ≤ n := by nlinarith
    have ihr := ih e₁ f₂ C' φ₂ m hle hG₁ hq₂ hm' hE' hf₂
    have hG₂ := goF hG₁ hq₂ hm' hE' hf₂
    have v1 : O.valuation (lam f₂ ^ C'.card) ≤ 1 := by rw [map_pow, valuation_lambda_eq_one hG₂, one_pow]
    have pw := valuation_pow_sub_pow_lt_one₁₃ v1 (le_of_eq (valuation_lambda_eq_one hG₁)) ihr l
    rw [hcard, pow_mul, ← hlam]
    have e5 : (lam f₂ ^ C'.card) ^ l - lam e =
        ((lam f₂ ^ C'.card) ^ l - lam e₁ ^ l) + (lam e₁ ^ l - lam e) := by ring
    rw [e5]
    exact lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt pw base)

end ModularityOverCMFields.LegendreReductionKernel
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreReductionKernel
open ModularityOverCMFields.CurveReductionLemmas

theorem ccFix {e : Fin 3 → Qb} (g : G) (hg : ∀ i, g (e i) = e i) {C : Finset (Pt (lg e))}
    (h0 : (0 : Pt (lg e)) ∈ C) (hact : ∀ T ∈ C, act (lg e) g T ∈ C) {a : Qb} (ha : g a = a) : g (cc C a) = cc C a := by
  have hmap : lg e = (lg e).map (g : Qb →+* Qb) := by
    ext <;> simp [lg, hg]
  obtain ⟨h1, -, h3⟩ := (L.pm Qb Qb (lg e)).1 (g : Qb →+* Qb) (lg e) hmap
  have hA0 : act (lg e) g 0 = 0 := rfl
  have hinj : Function.Injective (act (lg e) g) := h1
  have hx : ∀ T, xc (act (lg e) g T) = g (xc T) := h3
  have hsub : (C.erase 0).image (act (lg e) g) ⊆ C.erase 0 := by
    intro R hR
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hR
    exact Finset.mem_erase.2 ⟨fun hh => (Finset.mem_erase.1 hT).1 (hinj (hh.trans hA0.symm)),
      hact T (Finset.mem_erase.1 hT).2⟩
  have himg := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinj])
  unfold cc
  rw [map_prod]
  nth_rw 2 [← himg]
  rw [Finset.prod_image (fun x _ y _ hh => hinj hh)]
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [map_sub, ha, hx]

theorem etale_of_oddOrderSubgroupQuotient (hC : Comp) (hL : OddOrderSubgroupQuotient) : Etl := by
  intro l O P k e f C φ h hQ hf hm hE _
  have hG := goF h hQ hm hE hf
  refine ⟨hG, fun T hT => ⟨by rw [← map_nsmul, hT.1, map_zero], kernelOfReduction_map h hQ hm hE hf hT.2⟩,
    valuation_lambda_pow_card_sub_lt_one hC hL _ e f C φ _ le_rfl h hQ hm hE hf, fun hk hD hact g hg => ?_⟩
  have hfix : ∀ i, g (e i) = e i := fun i =>
    (IntermediateField.mem_fixingSubgroup_iff k g).1 (hD hg) _ (hk i)
  have c2 := ccFix g hfix (c0 hQ) (hact g hg) (hfix 2)
  have c1 := ccFix g hfix (c0 hQ) (hact g hg) (hfix 1)
  have hl : g (lam e) = lam e := by simp [lam, hfix]
  rw [hC.2.2.1 e f C φ (distinctRoots_of_goodOrdinary h) hQ]
  simp only [map_mul, map_pow, map_div₀, hl, c1, c2]

end ModularityOverCMFields.LegendreReductionKernel
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas

theorem etale_of_comp_of_oddOrderSubgroupQuotient (hC : Comp) (hL : OddOrderSubgroupQuotient) : Etl := LegendreReductionKernel.etale_of_oddOrderSubgroupQuotient hC hL

theorem decL : DecompositionFixedCongruence := by
  intro l O P k z z' hl hP hlP hO _ _ hz hz' hv
  refine (TotallyRealModularity.P.unr.2.1 P O hP hO).2.2 l hl hlP (z - z') (fun g hg => ?_) hv
  have hd : g ∈ Dec P := Ideal.inertia_le_stabilizer P hg
  rw [map_sub, hz g hd, hz' g hd]

end ModularityOverCMFields.CurveReductionLemmas
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreFormTorsion
open ModularityOverCMFields.CurveReductionLemmas

theorem cubic (a₂ a₄ a₆ : Qb) : ∃ e : Fin 3 → Qb, a₂ = -(e 0 + e 1 + e 2) ∧
    a₄ = e 0 * e 1 + e 0 * e 2 + e 1 * e 2 ∧ a₆ = -(e 0 * e 1 * e 2) := by
  let p : Polynomial Qb := Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
    Polynomial.C a₄ * Polynomial.X + Polynomial.C a₆
  have hp : p.degree = 3 := by
    simp only [p]
    compute_degree!
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by rw [hp]; decide)
  have hr' : r ^ 3 + a₂ * r ^ 2 + a₄ * r + a₆ = 0 := by
    simpa [p, Polynomial.IsRoot] using hr
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a₂ + r) ^ 2 - 4 * (a₄ + a₂ * r + r ^ 2)) (n := 2) (by norm_num)
  refine ⟨![r, (-(a₂ + r) + s) / 2, (-(a₂ + r) - s) / 2], ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val]
    ring
  · simp only [Matrix.cons_val]
    linear_combination (1 / 4 : Qb) * hs
  · simp only [Matrix.cons_val]
    linear_combination hr' - (r / 4) * hs

theorem legendre (W₀ : WeierstrassCurve Qb) [W₀.IsElliptic] :
    ∃ (e : Fin 3 → Qb) (V : VariableChange Qb), DistinctRoots e ∧ V • W₀ = lg e := by
  let V : VariableChange Qb := ⟨1, 0, -W₀.a₁ / 2, -W₀.a₃ / 2⟩
  obtain ⟨e, h2, h4, h6⟩ := cubic (V • W₀).a₂ (V • W₀).a₄ (V • W₀).a₆
  have hW : V • W₀ = lg e := by
    ext
    · simp only [lg, variableChange_a₁, V]
      simp
      ring
    · exact h2
    · simp only [lg, variableChange_a₃, V]
      simp
      ring
    · exact h4
    · exact h6
  refine ⟨e, V, ?_, hW⟩
  have hΔ : (lg e).Δ ≠ 0 := by
    rw [← hW]
    exact (V • W₀).isUnit_Δ.ne_zero
  have hf : (lg e).Δ = 16 * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ^ 2 := by
    simp only [lg, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
    ring
  rw [hf] at hΔ
  refine ⟨fun h => hΔ ?_, fun h => hΔ ?_, fun h => hΔ ?_⟩ <;> simp [h]

variable {F : Type} [Field F]

theorem evalBind (g : Fin 2 → MvPolynomial (Fin 2) F) (z : Fin 2 → F) (p : MvPolynomial (Fin 2) F) :
    MvPolynomial.eval z (MvPolynomial.bind₁ g p) = MvPolynomial.eval (fun i => MvPolynomial.eval z (g i)) p :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem ratVar (W₀ W₁ : WeierstrassCurve F) (V : VariableChange F) (ε : Pt W₁ ≃+ Pt W₀)
    (hε : ∀ x y h, ∃ h', ε (.some x y h) =
      .some (V.u ^ 2 * x + V.r) (V.u ^ 3 * y + V.u ^ 2 * V.s * x + V.t) h')
    (f : Pt W₁ →+ Pt W₁) (hf : RatEnd W₁ f) :
    TotallyRealModularity.X.IsRational W₀ (ε.toAddMonoidHom.comp (f.comp ε.symm.toAddMonoidHom)) := by
  obtain ⟨p₁, q₁, p₂, q₂, hfin⟩ := hf
  have hu : (V.u : F) ≠ 0 := V.u.ne_zero
  let c : F → MvPolynomial (Fin 2) F := fun a => MvPolynomial.C a
  let A : MvPolynomial (Fin 2) F := c ((V.u : F)⁻¹ ^ 2) * (MvPolynomial.X 0 - c V.r)
  let B : MvPolynomial (Fin 2) F := c ((V.u : F)⁻¹ ^ 3) * (MvPolynomial.X 1 - c V.t - c ((V.u : F) ^ 2 * V.s) * A)
  let Φ := MvPolynomial.bind₁ ![A, B]
  have hΦ : ∀ (x y : F) p, MvPolynomial.eval ![(V.u : F) ^ 2 * x + V.r,
      (V.u : F) ^ 3 * y + (V.u : F) ^ 2 * V.s * x + V.t] (Φ p) = MvPolynomial.eval ![x, y] p := by
    intro x y p
    rw [evalBind]
    congr 2
    have hA : MvPolynomial.eval ![(V.u : F) ^ 2 * x + V.r,
      (V.u : F) ^ 3 * y + (V.u : F) ^ 2 * V.s * x + V.t] A = x := by
      simp [A, c]
    funext i
    fin_cases i
    · exact hA
    · show MvPolynomial.eval _ B = y
      simp only [B, c, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, hA]
      simp
  refine ⟨Φ ((c ((V.u : F) ^ 2) * p₁ + c V.r * q₁) * q₂),
    Φ (c ((V.u : F) ^ 3) * p₂ * q₁ + c ((V.u : F) ^ 2 * V.s) * p₁ * q₂ + c V.t * q₁ * q₂), Φ (q₁ * q₂),
    (hfin.preimage ε.symm.injective.injOn).subset ?_⟩
  intro P hP hgood
  obtain ⟨x, y, h, hPe, h1, h2, h', hfe⟩ := hgood
  obtain ⟨h3, h4⟩ := hε x y h
  have hP' : P = .some _ _ h3 := by rw [← h4, ← hPe]; simp
  obtain ⟨h5, h6⟩ := hε _ _ h'
  apply hP
  have hgP : (ε.toAddMonoidHom.comp (f.comp ε.symm.toAddMonoidHom)) P = .some _ _ h5 := by
    show ε (f (ε.symm P)) = _
    rw [hfe, h6]
  have key : ∀ a b (ha : a = (V.u : F) ^ 2 * (p₁.eval ![x, y] / q₁.eval ![x, y]) + V.r)
      (hb : b = (V.u : F) ^ 3 * (p₂.eval ![x, y] / q₂.eval ![x, y]) +
        (V.u : F) ^ 2 * V.s * (p₁.eval ![x, y] / q₁.eval ![x, y]) + V.t),
      ∃ h'', (ε.toAddMonoidHom.comp (f.comp ε.symm.toAddMonoidHom)) P = .some a b h'' := by
    intro a b ha hb
    subst ha hb
    exact ⟨h5, hgP⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ![(V.u : F) ^ 2 * x + V.r,
    (V.u : F) ^ 3 * y + (V.u : F) ^ 2 * V.s * x + V.t] := ⟨_, rfl⟩
  obtain ⟨hh, he⟩ := key ((Φ ((c ((V.u : F) ^ 2) * p₁ + c V.r * q₁) * q₂)).eval z / (Φ (q₁ * q₂)).eval z)
    ((Φ (c ((V.u : F) ^ 3) * p₂ * q₁ + c ((V.u : F) ^ 2 * V.s) * p₁ * q₂ + c V.t * q₁ * q₂)).eval z /
      (Φ (q₁ * q₂)).eval z) (by
      simp only [hz, hΦ, c, map_mul, map_add, MvPolynomial.eval_C]
      field_simp) (by
      simp only [hz, hΦ, c, map_mul, map_add, MvPolynomial.eval_C]
      field_simp)
  subst hz
  refine ⟨_, _, h3, hh, hP', ?_, he⟩
  rw [hΦ, map_mul]
  exact mul_ne_zero h1 h2

theorem galLeg : GalLeg := by
  intro K _ _ _ W _
  let Ω := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  let τ : Ω ≃+* Qb := (IsAlgClosure.equiv ℚ Ω Qb).toRingEquiv
  let σ : K →+* Qb := (τ : Ω →+* Qb).comp (algebraMap K Ω)
  obtain ⟨e, V, hd, hV⟩ := legendre (W.map σ)
  refine ⟨σ, e, V, hd, hV, ?_⟩
  rintro ⟨f, hr, hn⟩
  obtain ⟨ε, hε, -⟩ := (L.pm Qb Qb (W.map σ)).2 V _ hV.symm
  have hg := ratVar (W.map σ) (lg e) V ε hε f hr
  obtain ⟨g', a, b⟩ := TotallyRealModularity.X.F.transport τ (W.baseChange Ω) (W.map σ)
    (by rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]) _ hg (fun n => by
      obtain ⟨Q, hQ⟩ := hn n
      refine ⟨ε Q, fun h => hQ ?_⟩
      have h2 : ε (f Q) = n • ε Q := by simpa using h
      apply ε.injective
      rw [h2, map_zsmul])
  exact ⟨g', a, b⟩

end ModularityOverCMFields.LegendreFormTorsion
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreFormTorsion
open ModularityOverCMFields.CurveReductionLemmas

theorem rv0 {l : ℕ} (hl : Odd l) (μ : Qb) : (rv l μ).coeff 0 = (l : Qb) := by
  have h := (TotallyRealModularity.P.cv (-(μ + 1)) μ).coeff_preΨ' l
  simp only [Nat.not_even_iff_odd.2 hl, if_false] at h
  rw [rv, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, h]

theorem newton {O : ValuationSubring Qb} {c w : Qb} {g : Qb[X]} {m : ℕ} (hm : 1 ≤ m) (gm : g.Monic)
    (gd : g.natDegree = m) (low : ∀ i < m, O.valuation (g.coeff i) ≤ O.valuation c)
    (h0 : O.valuation (g.coeff 0) = O.valuation c) (hc : O.valuation c ≠ 0) (hw : O.valuation w < 1)
    (hr : g.eval w = 0) : O.valuation w ^ m = O.valuation c := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Polynomial.eval_eq_sum_range, gd, Finset.sum_range_succ, Finset.sum_range_succ'] at hr
  have hl : g.coeff (n + 1) = 1 := by rw [← gd]; exact gm
  rw [hl, one_mul, pow_zero, mul_one] at hr
  set R := ∑ i ∈ Finset.range n, g.coeff (i + 1) * w ^ (i + 1) with hR
  have hRv : O.valuation R < O.valuation (g.coeff 0) := by
    rw [h0]
    refine lt_of_le_of_lt (b := O.valuation c * O.valuation w) (Valuation.map_sum_le _ fun i hi => ?_) ?_
    · rw [map_mul, map_pow]
      exact mul_le_mul' (low _ (by have := Finset.mem_range.1 hi; omega))
        (pow_le_of_le_one zero_le' hw.le (by omega))
    · calc O.valuation c * O.valuation w < O.valuation c * 1 :=
            mul_lt_mul_of_pos_left hw (zero_lt_iff.2 hc)
        _ = O.valuation c := mul_one _
  have e1 : w ^ (n + 1) = -(g.coeff 0 + R) := by linear_combination hr
  rw [← map_pow, e1, Valuation.map_neg, Valuation.map_add_eq_of_lt_left _ hRv, h0]

theorem wFix {e : Fin 3 → Qb} (g : G) (hg : ∀ i, g (e i) = e i) (S : Pt (lg e)) (hS : act (lg e) g S = S) :
    g (wh S) = wh S := by
  have hmap : lg e = (lg e).map (g : Qb →+* Qb) := by
    ext <;> simp [lg, hg]
  obtain ⟨-, -, h3⟩ := (L.pm Qb Qb (lg e)).1 (g : Qb →+* Qb) (lg e) hmap
  have hx : ∀ T, xc (act (lg e) g T) = g (xc T) := h3
  have h := hx S
  rw [hS] at h
  simp only [wh, map_div₀, map_sub, hg, ← h]

theorem wLt {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb} (h : GoodOrdinaryReductionAt l O e) {S : Pt (lg e)} (hS : S ≠ 0)
    (hE : E1 O.valuation S) : O.valuation (wh S) < 1 := by
  have h1 : 1 < O.valuation (xc S) := hE.resolve_left hS
  have h2 : O.valuation (xc S - e 0) = O.valuation (xc S) :=
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (h.int 0) h1)
  rw [wh, map_div₀, h.unit 2 0 (by decide), h2]
  exact (div_lt_one₀ (lt_trans zero_lt_one h1)).2 h1

theorem order {A : Type} [AddCommGroup A] {l : ℕ} {T : A} (hT : T ≠ 0) (n : ℕ) (h : l ^ n • T = 0) :
    ∃ j, l ^ j • T ≠ 0 ∧ l • (l ^ j • T) = 0 := by
  induction n with
  | zero => exact absurd (by simpa using h) hT
  | succ n ih =>
    by_cases h' : l ^ n • T = 0
    · exact ih h'
    · exact ⟨n, h', by rw [← mul_nsmul', ← pow_succ']; exact h⟩

theorem galEt : GalEt := by
  intro l O P k e L n hG hP hlP hC hD hq hk hS hT hI hCP hLC T hTL hE
  by_contra hne
  obtain ⟨hl, h5, hv⟩ := hG.five
  obtain ⟨j, hj1, hj2⟩ := order hne n (hT T hTL)
  set S := l ^ j • T with hSd
  have hSL : S ∈ L := by
    have : ∀ m : ℕ, m • T ∈ L := fun m => by
      induction m with
      | zero => simpa using hS.1
      | succ m ih => rw [succ_nsmul]; exact hS.2.1 _ ih _ hTL
    exact this _
  have hSE : E1 O.valuation S := LegendreReductionKernel.e1nsmul hG hE _
  have hne0 : O.valuation (l : Qb) ≠ 0 := by
    simpa using hl.ne_zero
  have hfin : (can l O e).Finite := by
    have : Finite (can l O e) := Nat.finite_of_card_ne_zero (by
      have := hG.ord
      show Nat.card {T : Pt (lg e) // l • T = 0 ∧ E1 O.valuation T} ≠ 0
      rw [this]; exact hl.ne_zero)
    exact Set.toFinite _
  obtain ⟨g, u, gm, gd, gsq, gu, gi, ui, u0⟩ := hCP l O e hfin.toFinset hG hfin.coe_toFinset
  have hlam : O.valuation (lam e) ≤ 1 := by
    rw [lam, map_div₀, hG.unit 2 0 (by decide), hG.unit 1 0 (by decide)]
    simp
  have hlow := hLC l O (lam e) g u hl h5 hv hlam gm gd gi ui u0 gu
  have hodd : Odd l := hl.odd_of_ne_two (by omega)
  have h0 : O.valuation (g.coeff 0) = O.valuation (l : Qb) := by
    have := congrArg (fun p => O.valuation (p.coeff 0)) gu
    simpa only [Polynomial.mul_coeff_zero, map_mul, u0, mul_one, rv0 hodd] using this
  have hroot : g.eval (wh S) = 0 := by
    have hz : (∏ T ∈ hfin.toFinset.erase 0, (X - Polynomial.C (wh T))).eval (wh S) = 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (i := S) (Finset.mem_erase.2 ⟨hj1, ?_⟩) (by simp)
      exact hfin.mem_toFinset.2 ⟨hj2, hSE⟩
    rw [gsq, Polynomial.eval_pow] at hz
    exact pow_eq_zero_iff (two_ne_zero) |>.1 hz
  have hw := wLt hG hj1 hSE
  have hm : 2 ≤ (l - 1) / 2 := by omega
  have key := newton (by omega) gm gd hlow h0 hne0 hw hroot
  have hfix : ∀ γ ∈ Ine P, γ (wh S) = wh S := fun γ hγ =>
    wFix γ (fun i => (IntermediateField.mem_fixingSubgroup_iff k γ).1
      (hD (Ideal.inertia_le_stabilizer P hγ)) _ (hk i)) S (hI γ hγ S hSL)
  have hle := (TotallyRealModularity.P.unr.2.1 P O hP hC).2.2 l hl hlP _ hfix hw
  have h2 : O.valuation (l : Qb) ≤ O.valuation (l : Qb) ^ 2 := by
    calc O.valuation (l : Qb) = O.valuation (wh S) ^ ((l - 1) / 2) := key.symm
      _ ≤ O.valuation (wh S) ^ 2 := pow_le_pow_of_le_one zero_le' hw.le hm
      _ ≤ O.valuation (l : Qb) ^ 2 := pow_le_pow_left₀ zero_le' hle 2
  have h3 : O.valuation (l : Qb) ^ 2 < O.valuation (l : Qb) := by
    rw [pow_two]
    calc O.valuation (l : Qb) * O.valuation (l : Qb) < O.valuation (l : Qb) * 1 :=
          mul_lt_mul_of_pos_left hv (zero_lt_iff.2 hne0)
      _ = O.valuation (l : Qb) := mul_one _
  exact absurd h2 (not_le.2 h3)

end ModularityOverCMFields.LegendreFormTorsion
end
end
section
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas

theorem galLeg : ModularityOverCMFields.CurveReductionLemmas.GalLeg := ModularityOverCMFields.LegendreFormTorsion.galLeg

theorem galEt : ModularityOverCMFields.CurveReductionLemmas.GalEt := ModularityOverCMFields.LegendreFormTorsion.galEt

end ModularityOverCMFields.CurveReductionLemmas

end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial IsLocalRing ModularityOverCMFields.CurveReductionLemmas
open EllipticTateModule.GoodReductionValuationRing EllipticTateModule.NonDihedralAuxiliaryChoice
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.ReductionKernelTorsionCount

theorem integralCoefficients_of_roots {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb} (hl : l.Prime) (h5 : 5 ≤ l)
    (hv : O.valuation (l : Qb) < 1) (hi : ∀ i, O.valuation (e i) ≤ 1)
    (hu : ∀ i j, i ≠ j → O.valuation (e i - e j) = 1) : IsIntegralUnitDiscriminant O.valuation (lg e) := by
  have h2 := ModularityOverCMFields.LegendreReductionKernel.valuation_two_eq_one O hl h5 hv
  have h16 : O.valuation (16 : Qb) = 1 := by
    have : (16 : Qb) = 2 ^ 4 := by norm_num
    rw [this, map_pow, h2, one_pow]
  refine ⟨by simp [lg], ?_, by simp [lg], ?_, ?_, ?_⟩
  · simp only [lg, Valuation.map_neg]; exact ModularityOverCMFields.LegendreReductionKernel.valuation_add_le_one (ModularityOverCMFields.LegendreReductionKernel.valuation_add_le_one (hi 0) (hi 1)) (hi 2)
  · simp only [lg]
    exact ModularityOverCMFields.LegendreReductionKernel.valuation_add_le_one (ModularityOverCMFields.LegendreReductionKernel.valuation_add_le_one (ModularityOverCMFields.LegendreReductionKernel.valuation_mul_le_one (hi 0) (hi 1)) (ModularityOverCMFields.LegendreReductionKernel.valuation_mul_le_one (hi 0) (hi 2)))
      (ModularityOverCMFields.LegendreReductionKernel.valuation_mul_le_one (hi 1) (hi 2))
  · simp only [lg, Valuation.map_neg]; exact ModularityOverCMFields.LegendreReductionKernel.valuation_mul_le_one (ModularityOverCMFields.LegendreReductionKernel.valuation_mul_le_one (hi 0) (hi 1)) (hi 2)
  · rw [ModularityOverCMFields.LegendreReductionKernel.delta, map_mul, map_pow, map_mul, map_mul, h16, hu 0 1 (by decide), hu 0 2 (by decide),
      hu 1 2 (by decide)]
    simp

theorem unitOf {O : ValuationSubring Qb} {z : Qb} (h0 : z ≠ 0) (a : O.valuation z ≤ 1) (b : O.valuation z⁻¹ ≤ 1) :
    O.valuation z = 1 := by
  refine le_antisymm a ?_
  rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at b

theorem ne_of_distinct_roots {e : Fin 3 → Qb} (hd : DistinctRoots e) : ∀ i j, i ≠ j → e i ≠ e j := by
  obtain ⟨a, b, c⟩ := hd
  intro i j hij
  match i, j, hij with
  | 0, 0, h => exact absurd rfl h
  | 0, 1, _ => exact a
  | 0, 2, _ => exact b
  | 1, 0, _ => exact a.symm
  | 1, 1, h => exact absurd rfl h
  | 1, 2, _ => exact c
  | 2, 0, _ => exact b.symm
  | 2, 1, _ => exact c.symm
  | 2, 2, h => exact absurd rfl h

theorem exMax {l : ℕ} (lp : l.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P := by
  obtain ⟨P, hP, hpP⟩ := Ideal.exists_le_maximal (Ideal.span {(l : Zb)}) (by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    have : IsUnit (l : ℤ) := (isUnit_map_iff (algebraMap ℤ Zb) (l : ℤ)).1 (by simpa using hu)
    exact (Nat.prime_iff_prime_int.1 lp).not_isUnit this)
  exact ⟨P, hP, hpP (Ideal.mem_span_singleton_self _)⟩

theorem exists_inertia_cyclotomicChar_ne_one {l : ℕ} [hl : Fact l.Prime] {P : Ideal Zb} (hm : P.IsMaximal) (lP : (l : Zb) ∈ P) :
    ∃ g ∈ Ine P, ez l g ≠ 1 := by
  obtain ⟨g, hg, he⟩ := EllipticTateModule.ine.2.1 l P hm lP (-1)
  refine ⟨g, hg, fun c => ?_⟩
  rw [c] at he
  have h2 : (2 : ℤ_[l]) = 0 := by
    have := congrArg (Units.val) he
    simp only [Units.val_one, Units.val_neg] at this
    linear_combination this
  have h3 : ((2 : ℕ) : ℤ_[l]) = 0 := by exact_mod_cast h2
  exact two_ne_zero (α := ℕ) (Nat.cast_injective (R := ℤ_[l]) (by simp at h3))
end ModularityOverCMFields.ReductionKernelTorsionCount
namespace ModularityOverCMFields.CurveReductionLemmas
theorem gPlace : GPlace := by
  intro k e N fN hO hek hd hkN b
  obtain ⟨-, -, -, a, -⟩ := L.existenceProperty k (lg e) hO
  have f5 : FiniteDimensional ℚ (N ⊔ tf k (lg e) 5 : Fld) := NonDihedralAuxiliaryChoice.fd_sup fN (a 5 (by norm_num)).1
  choose bi hbi using fun i => ModularityOverCMFields.ReductionKernelTorsionCount.exists_bound_valuation_le_one (e i)
  choose bd hbd using fun i j => ModularityOverCMFields.ReductionKernelTorsionCount.exists_bound_valuation_le_one (e i - e j)⁻¹
  obtain ⟨c, hc⟩ := (EllipticTateModule.sel L.cheb).1 _ ∅ f5
  obtain ⟨l, lp, lb, sl, -⟩ := hc (b + 5 + ∑ i, bi i + ∑ i, ∑ j, bd i j)
  have il : Fact l.Prime := ⟨lp⟩
  have bi' : ∀ i, bi i < l := fun i => by
    have := Finset.single_le_sum (f := bi) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  have bd' : ∀ i j, bd i j < l := fun i j => by
    have := Finset.single_le_sum (f := bd i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have := Finset.single_le_sum (f := fun i => ∑ j, bd i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨l, il, by omega, splitsCompletely_of_le₂ le_sup_left sl, fun P hm lP => ?_⟩
  have := hm
  have := hO.fd
  have D := sl P hm lP
  have DN : Dec P ≤ Gal k := fun g hg => Gal_anti (hkN.trans le_sup_left) (D hg)
  have q : normOfPlaceUnder k P = l := (placeNorm_eq_of_local_le_gal (k := ⊥) bot_le fun g hg => DN hg.1).trans (card_bot lp hm lP)
  refine ⟨DN, q, fun O h => ?_⟩
  have hv : O.valuation (l : Qb) < 1 := by simpa using ((h l).2).1 lP
  have int := fun i => hbi i l O P lp (bi' i) hm lP h
  have unit : ∀ i j, i ≠ j → O.valuation (e i - e j) = 1 := fun i j hij => by
    have ne : e i - e j ≠ 0 := sub_ne_zero.2 (ModularityOverCMFields.ReductionKernelTorsionCount.ne_of_distinct_roots hd i j hij)
    exact ModularityOverCMFields.ReductionKernelTorsionCount.unitOf ne (Valuation.map_sub_le _ (int i) (int j)) (hbd i j l O P lp (bd' i j) hm lP h)
  have l5 : 5 < l := by omega
  exact ⟨⟨lp, l5.le, hv⟩, int, unit, ModularityOverCMFields.ReductionKernelTorsionCount.card_torsion_kernelOfReduction hO hm lP h l5 (ModularityOverCMFields.ReductionKernelTorsionCount.integralCoefficients_of_roots lp l5.le hv int unit)
    (splitsCompletely_of_le₂ le_sup_right sl)⟩

theorem galLineOf : GalLineOf := by
  intro hC hL hV hP K _ _ _ W _ σ e V tc hd hV'
  let k : Fld := (σ.toRatAlgHom.fieldRange : Fld) ⊔ IntermediateField.adjoin ℚ (Set.range e)
  have fk : FiniteDimensional ℚ k := by
    have f1 : FiniteDimensional ℚ (σ.toRatAlgHom.fieldRange : Fld) :=
      (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finiteDimensional
    have f2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range e) : Fld) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    exact NonDihedralAuxiliaryChoice.fd_sup f1 f2
  have img : ∀ x, σ x ∈ k := fun x =>
    (le_sup_left : (σ.toRatAlgHom.fieldRange : Fld) ≤ k) ⟨x, rfl⟩
  have roots : ∀ i, e i ∈ k := fun i =>
    (le_sup_right : _ ≤ k) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have c2 := k.neg_mem (k.add_mem (k.add_mem (roots 0) (roots 1)) (roots 2))
  have c4 := k.add_mem (k.add_mem (k.mul_mem (roots 0) (roots 1)) (k.mul_mem (roots 0) (roots 2)))
    (k.mul_mem (roots 1) (roots 2))
  have c6 := k.neg_mem (k.mul_mem (k.mul_mem (roots 0) (roots 1)) (roots 2))
  have ovr : IsEllipticCurveOver k (lg e) := ⟨fk, k.zero_mem, c2, k.zero_mem, c4, c6, ModularityOverCMFields.LegendreTranslateComposition.legendre_discriminant_ne_zero hd⟩
  obtain ⟨N, fN, kN, hN⟩ := hC K W σ e V k tc ⟨fk, img, roots, hd, hV', ovr⟩
  obtain ⟨l, il, lb, sl, hpl⟩ := hP k e N fN ovr roots hd kN 5
  obtain ⟨⟨e', ρ, hT⟩, hh⟩ := (L.existenceProperty k (lg e) ovr).2.2.2.2 l
  obtain ⟨P₀, m₀, l₀⟩ := ModularityOverCMFields.ReductionKernelTorsionCount.exMax il.out
  obtain ⟨ν, ν', cν, cν', tr, pl⟩ := hN l sl lb e' ρ hT
  obtain ⟨-, ⟨Pe, me, le, he⟩, P1, m1, l1, h1⟩ := pl P₀ m₀ l₀
  have l2 : l ≠ 2 := by omega
  obtain ⟨g₀, hg₀, hz⟩ := ModularityOverCMFields.ReductionKernelTorsionCount.exists_inertia_cyclotomicChar_ne_one me le
  have g₀k : g₀ ∈ Gal k := (hpl Pe me le).1 (Ine_le_Dec Pe hg₀)
  have hc : ∀ g ∈ Ine Pe ⊓ Gal k, ν g = ez l g ∧ ν' g = 1 := by
    rcases (pl Pe me le).1 with c | c
    · exact absurd (((he g₀ ⟨hg₀, g₀k⟩).symm.trans (c g₀ ⟨hg₀, g₀k⟩).1)) hz
    · exact c
  have hdiff : ∃ g ∈ Gal k, ν g ≠ ν' g := ⟨g₀, g₀k, fun c => hz (by
    have := hc g₀ ⟨hg₀, g₀k⟩
    rw [← this.1, c, this.2])⟩
  obtain ⟨X, χ, hχ, hX⟩ := hL l (Gal k) ρ ν ν' (hh e' ρ hT).1 cν.1 cν'.1 tr hdiff
  obtain ⟨P, m, lP, h⟩ : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1 := by
    rcases hχ with rfl | hχ
    · exact ⟨P1, m1, l1, h1⟩
    · obtain rfl : χ = ν' := hχ
      exact ⟨Pe, me, le, fun g hg => (hc g hg).2⟩
  obtain ⟨Ls, hLs⟩ := hV l k e e' ρ X χ l2 ovr hT hX
  obtain ⟨O, hO⟩ := exO m
  obtain ⟨D, q, go⟩ := hpl P m lP
  refine ⟨k, l, O, P, Ls, fk, roots, go O hO, m, lP, hO, D, q, fun n => ?_⟩
  obtain ⟨a, b, c, d, f, g⟩ := hLs n
  exact ⟨a, b, c, d, f, fun x hx T hT' => g x (D (Ine_le_Dec P hx)) (h x ⟨hx, D (Ine_le_Dec P hx)⟩) T hT'⟩
end ModularityOverCMFields.CurveReductionLemmas
end
end
