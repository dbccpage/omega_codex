import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.Y
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL UnitarySimilitudeShimura.FromSplitPrimes
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {l : ℕ} [Fact l.Prime]

theorem ch2 {R : Type} [CommRing R] [Nontrivial R] (M : Matrix (Fin 2) (Fin 2) R) : M.charpoly = X ^ 2 - C M.trace * X + C M.det := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]

theorem sq2 {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : M * M = M.trace • M - M.det • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem two_mul_det_eq_trace_sq_sub_trace_mul_self₂ {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : 2 * M.det = M.trace ^ 2 - (M * M).trace := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem charpoly_eq_of_trace_eq_of_trace_mul_self_eq {K : Type} [Field K] [CharZero K] {M M' : Matrix (Fin 2) (Fin 2) K} (h1 : M.trace = M'.trace)
    (h2 : (M * M).trace = (M' * M').trace) : M.charpoly = M'.charpoly := by
  have : M.det = M'.det := by
    have a := two_mul_det_eq_trace_sq_sub_trace_mul_self₂ M; have b := two_mul_det_eq_trace_sq_sub_trace_mul_self₂ M'; rw [h1, h2, ← b] at a
    exact mul_left_cancel₀ two_ne_zero a
  rw [ch2, ch2, h1, this]

theorem charpoly_eq_prod_of_trace_of_trace_mul_self {M : Matrix (Fin 2) (Fin 2) ℂ} {μ : Fin 2 → ℂ} (h1 : M.trace = μ 0 + μ 1)
    (h2 : (M * M).trace = μ 0 ^ 2 + μ 1 ^ 2) : M.charpoly = ∏ a, (X - C (μ a)) := by
  have d : M.det = μ 0 * μ 1 := by
    have a := two_mul_det_eq_trace_sq_sub_trace_mul_self₂ M; rw [h1, h2] at a
    exact mul_left_cancel₀ two_ne_zero (a.trans (by ring))
  rw [ch2, Fin.prod_univ_two, h1, d, map_add, map_mul]; ring

theorem one_pow_add {R : Type} [Ring R] {N : R} (h : N * N = 0) (n : ℕ) : (1 + N) ^ n = 1 + (n : R) * N := by
  induction n with
  | zero => simp
  | succ n ih =>
    have z : (n : R) * N * N = 0 := by rw [mul_assoc, h, mul_zero]
    calc (1 + N) ^ (n + 1) = (1 + (n : R) * N) * (1 + N) := by rw [pow_succ, ih]
      _ = 1 + N + (n : R) * N + (n : R) * N * N := by noncomm_ring
      _ = 1 + ((n + 1 : ℕ) : R) * N := by rw [z]; push_cast; noncomm_ring

theorem tr_pow2 {R : Type} [CommRing R] [Nontrivial R] (M : Matrix (Fin 2) (Fin 2) R) {x y : R} (h1 : x + y = M.trace)
    (h2 : x * y = M.det) : ∀ n : ℕ, (M ^ n).trace = x ^ n + y ^ n ∧ (M ^ (n + 1)).trace = x ^ (n + 1) + y ^ (n + 1) := by
  have ch : M ^ 2 = M.trace • M - M.det • 1 := by rw [sq, sq2]
  intro n
  induction n with
  | zero => exact ⟨by simp [Matrix.trace_one]; norm_num, by simp [h1]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have : M ^ (n + 1 + 1) = M ^ n * M ^ 2 := by rw [pow_add M n 2]
    rw [this, ch, mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      mul_one, ← pow_succ, ih.1, ih.2, ← h1, ← h2, smul_eq_mul, smul_eq_mul]
    ring

theorem eq_one_of_pow_eq_one_of_trace_eq_two {M : Matrix (Fin 2) (Fin 2) ℂ} {e : ℕ} (he : 0 < e) (hp : M ^ e = 1) (ht : M.trace = 2) : M = 1 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - M.det) two_pos
  have T := fun n => (tr_pow2 M (x := 1 + s) (y := 1 - s) (by rw [ht]; ring) (by linear_combination -hs) n).1
  have t1 := T e
  rw [hp, Matrix.trace_one, Fintype.card_fin] at t1
  have d1 : ((1 + s) * (1 - s)) ^ e = 1 := by
    rw [show (1 + s) * (1 - s) = M.det by linear_combination -hs, ← Matrix.det_pow, hp, Matrix.det_one]
  have ex : ∀ x y : ℂ, (2 : ℂ) = x + y → x * y = 1 → x = 1 := fun x y a b => by
    have : (x - 1) ^ 2 = 0 := by linear_combination (-x) * a + (-1) * b
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have x1 : (1 + s) ^ e = 1 := ex ((1 + s) ^ e) ((1 - s) ^ e) (by push_cast at t1; exact t1) (by rw [← mul_pow, d1])
  have y1 : (1 - s) ^ e = 1 := ex ((1 - s) ^ e) ((1 + s) ^ e) (by push_cast at t1; rw [t1]; ring)
    (by rw [← mul_pow, show (1 - s) * (1 + s) = (1 + s) * (1 - s) by ring, d1])
  have n1 := Complex.norm_eq_one_of_pow_eq_one x1 he.ne'
  have n2 := Complex.norm_eq_one_of_pow_eq_one y1 he.ne'
  have s0 : s = 0 := by
    have a := Complex.sq_norm (1 + s); have b := Complex.sq_norm (1 - s)
    rw [n1] at a; rw [n2] at b
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im] at a b
    apply Complex.ext <;> simp <;> nlinarith
  have d : M.det = 1 := by rw [s0] at hs; linear_combination hs
  set N := M - 1 with hN
  have NN : N * N = 0 := by
    rw [hN, sub_mul, mul_sub, mul_sub, sq2 M, ht, d]; simp; rw [two_smul]; abel
  have := one_pow_add NN e
  rw [hN, add_sub_cancel, hp] at this
  have z : (e : Matrix (Fin 2) (Fin 2) ℂ) * N = 0 := by
    have := congrArg (· - 1) this; simpa using this.symm
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at z
  rcases z with z | z
  · exact absurd z (Nat.cast_ne_zero.2 he.ne')
  · exact sub_eq_zero.1 z

theorem unr_one (ι : Ql l ≃+* ℂ) {r : Rep 2 (Ol l)} {g : G} {e : ℕ} (he : 0 < e) (hp : r g ^ e = 1)
    (ht : ι (gen r g).val.trace = 2) : r g = 1 := by
  have ge : gen r g ^ e = 1 := by simp only [gen]; rw [← map_pow, hp, map_one]
  have A : (gen r g).val.map ι = (1 : Matrix (Fin 2) (Fin 2) (Ql l)).map ι := by
    rw [Matrix.map_one _ (map_zero ι) (map_one ι)]
    refine eq_one_of_pow_eq_one_of_trace_eq_two he ?_ ?_
    · have := Matrix.map_pow (gen r g).val ι.toRingHom e
      rw [← Units.val_pow_eq_pow_val, ge] at this
      rw [← show ((gen r g).val.map ι.toRingHom) = (gen r g).val.map ι from rfl, ← this]; simp
    · rw [← ht]; simp [Matrix.trace]
  have B : gen r g = 1 := Units.ext (Matrix.map_injective ι.injective A)
  exact UnitarySimilitudeShimura.FromSplitPrimes.gen_inj (by simpa [gen] using B)

theorem chQ_comp_completionNorm {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal)
    (χ : BaseChangeAndInduction.Chr (pk k P hP)) {g : G} (hg : g ∈ (pk k' P hP).W) :
    chQ (pk k' P hP) (χ.comp (completionNorm h hP)) g = chQ (pk k P hP) χ g := by
  have hg' : g ∈ (pk k P hP).W := ((E.memW (placeBelow_le_placeBelow h hP)).1 hg).1
  simp only [chQ, subgroupExtendByZero₃, dif_pos hg, dif_pos hg', MonoidHom.comp_apply]
  rw [BaseChangeAndInduction.SupportCharacterSeparation.localNorm_reciprocity (placeBelow_le_placeBelow h hP) ⟨g, hg⟩ hg']

theorem restrict_sum_chQ {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal)
    {I : Type} [Fintype I] (ξ : I → BaseChangeAndInduction.Chr (pk k P hP)) :
    restrictConjCharacter (pk k' P hP).W 1 (∑ a, chQ (pk k P hP) (ξ a)) = ∑ a, chQ (pk k' P hP) ((ξ a).comp (completionNorm h hP)) := by
  funext g
  by_cases hg : g ∈ (pk k' P hP).W
  · rw [Finset.sum_apply, restrictConjCharacter, subgroupExtendByZero₃, dif_pos hg, Finset.sum_apply]
    simp only [inv_one, one_mul, mul_one]
    exact Finset.sum_congr rfl fun a _ => (chQ_comp_completionNorm h hP (ξ a) hg).symm
  · rw [Finset.sum_apply, restrictConjCharacter, subgroupExtendByZero₃, dif_neg hg]
    exact (Finset.sum_eq_zero fun a _ => by simp [chQ, subgroupExtendByZero₃, hg]).symm

theorem nu_nm' {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) (z : ℂ) :
    (BaseChangeAndInduction.nu (pk k P hP) z).comp (completionNorm h hP) = BaseChangeAndInduction.nu (pk k' P hP) z := BaseChangeAndInduction.SupportCharacterSeparation.absValuePow_comp_localNorm (placeBelow_le_placeBelow h hP) z

theorem sqrt_q {q : ℕ} : (((√(q : ℝ)) : ℝ) : ℂ) = (q : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl

theorem zq {q : ℂ} (q0 : q ≠ 0) (z : ℂ) (j : ℤ) :
    (q ^ (1 / 2 : ℂ) * q ^ (-z)) ^ (-j) = q ^ ((j : ℂ) * z) * q ^ ((j : ℂ) * (-1 / 2)) := by
  rw [← Complex.cpow_add _ _ q0, ← Complex.cpow_int_mul, ← Complex.cpow_add _ _ q0]
  congr 1; push_cast; ring

theorem trW {k : Fld} [NumberField k] {P : Ideal Zb} (hP : P.IsMaximal) {ι : Ql l ≃+* ℂ} {r : Rep 2 (Ol l)}
    (ir : IsRep (Gal k) r) (z : Fin 2 → ℂ)
    (fr : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι k P r (∏ a, (X - C (((√(GaloisComparison.qq k P : ℝ)) : ℝ) * (GaloisComparison.qq k P : ℂ) ^ (-z a)))))
    (g : (pk k P hP).W) :
    ι (gen r g).val.trace = ∑ a, chQ (pk k P hP) (BaseChangeAndInduction.nu _ (z a) * BaseChangeAndInduction.nu _ (-1 / 2)) g := by
  obtain ⟨p1, p2, p3, -⟩ := WeilGroupRankOne.weil.phi (pk k P hP)
  have hF : IsFrob k P (Phi k P)⁻¹ := by
    have d1 := (WeilGroupRankOne.weil.ker (pk k P hP) 1 (one_mem _)).1.2 (one_mem _)
    have d2 := WeilGroupRankOne.weil.mul (pk k P hP) _ p1 _ (inv_mem p1)
    rw [mul_inv_cancel, d1, p2] at d2
    exact (WeilGroupRankOne.weil.ker (pk k P hP) _ (inv_mem p1)).2.1 (by linarith)
  have hu : ∀ g : (pk k P hP).W, (g : G) ∈ LocalInertiaGroup (pk k P hP).k (pk k P hP).P → weilGroupComplexRep hP ι ir g = 1 := fun g hg => by
    show (gen r g).val.map ι = 1
    have : r g = 1 := fr.1 g hg
    simp [gen, this]
  have R := GaloisRepresentationBasics.rho_eq (weilGroupComplexRep hP ι ir) hu g
  set μ : Fin 2 → ℂ := fun a => ((√(GaloisComparison.qq k P : ℝ)) : ℝ) * (GaloisComparison.qq k P : ℂ) ^ (-z a) with hμ
  have hc : ((weilGroupComplexRep hP ι ir).toHomUnits ⟨_, p1⟩).val.charpoly = GaloisRepresentationBasics.pol (Finset.univ.val.map μ) := by
    have e : ((weilGroupComplexRep hP ι ir).toHomUnits ⟨_, p1⟩).val = (gen r (Phi k P)).val.map ι.toRingHom := rfl
    have f := fr.2 _ hF
    rw [inv_inv] at f
    rw [e, Matrix.charpoly_map, f, GaloisRepresentationBasics.pol, Multiset.map_map]
    rfl
  rw [← trace_rho hP ι ir, R, GaloisRepresentationBasics.tr_zpow hc, Multiset.map_map]
  show _ = (Finset.univ.val.map fun a => chQ (pk k P hP) (BaseChangeAndInduction.nu _ (z a) * BaseChangeAndInduction.nu _ (-1 / 2)) g).sum
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  have q0 : (GaloisComparison.qq k P : ℂ) ≠ 0 := by exact_mod_cast (lt_trans one_pos p3).ne'
  simp only [Function.comp_apply, hμ, sqrt_q]
  rw [zq q0, chQ, subgroupExtendByZero_coe, MonoidHom.mul_apply, Units.val_mul]
  have o := fun s => ClassFieldsTheory.X.om_recL_eq_nrm ClassFieldsTheory.classFieldTheory_of_reciprocity (y := pk k P hP) s g
  rw [o, o, nrm, nrm]
  rfl
end HilbertGaloisRepresentation.A.Y
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.Y
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL UnitarySimilitudeShimura.FromSplitPrimes HilbertGaloisRepresentation.A
open QuaternionJacquetLanglands (IsSplitPlaceComponent)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {l : ℕ} [Fact l.Prime]

theorem split_ne {k E₀ : Fld} [NumberField k] [IsCMField k] {w : AutomorphicTensorProduct.Pl k} (h : UnitarySimilitudeShimura.SplitE E₀ w) : conjPlace k w ≠ w := fun e => by
  obtain ⟨x, h1, -, h2⟩ := h
  rw [e] at h2
  exact h2 h1

theorem cne (d : CMQuaternionData) {P : Ideal Zb} (hP : P.IsMaximal) (hD : Dec P ≤ Gal d.E₀) : conjPlace d.K (d.placeUnder₈ P hP) ≠ d.placeUnder₈ P hP :=
  split_ne (split_of_dec d.base.iq d.base.le hP hD)

theorem exT (U : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (d : CMQuaternionData) {σ χ} (c : QuaternionJacquetLanglands.Const d.Q.Γ σ) (p : QuaternionJacquetLanglands.Pair σ χ) {w : AutomorphyLiftingStatement.Pl d.K}
    (hw : conjPlace d.K w ≠ w) : ∃ τ, IsSplitPlaceComponent d.F σ χ w τ :=
  (U d.F d.K d.C d.Q (fun _ => rfl) d.two σ χ c p).2.2.2.2.2.2.2.2.1 w hw |>.1

theorem weil_trace_at_spherical_place (L : SplitPlaceLocalDictionary) {d : CMQuaternionData} {σ χ π} (tr : d.Tr σ χ π) {P : Ideal Zb} {hP : P.IsMaximal}
    (c : conjPlace d.K (d.placeUnder₈ P hP) ≠ d.placeUnder₈ P hP) {τ} (hτ : IsSplitPlaceComponent d.F σ χ (d.placeUnder₈ P hP) τ) (z : Fin 2 → ℂ)
    (hs : supp (cl (x := d.x P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ (z a))))
    (hz : ∀ a, |(z a).re| < 1 / 2) {ι : Ql l ≃+* ℂ} {r : Rep 2 (Ol l)} (ir : IsRep (Gal d.K) r)
    (fr : τ.Sph → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι d.K P r (d.hs τ)) (g : (pk d.K P hP).W) :
    ι (gen r g).val.trace = ∑ a, chQ (pk d.K P hP) (BaseChangeAndInduction.nu _ (z a) * BaseChangeAndInduction.nu _ (-1 / 2)) g := by
  have A := L d σ χ π P hP τ tr c hτ
  have sph := A.2.2.1 z hs hz
  have sat := A.2.2.2.2 z sph hs
  have f := fr sph
  rw [CMQuaternionData.hs, sat, Multiset.map_map] at f
  exact trW hP ir z f g

theorem cmp (U : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (ae : AeS) (L : SplitPlaceLocalDictionary) {d d' : CMQuaternionData} (h : d.K ≤ d'.K) {σ χ π σ' χ' π'} (tr : d.Tr σ χ π)
    (tr' : d'.Tr σ' χ' π') (hT : ∀ P hP, d'.TwistedLanglandsCharacter π' χ' P hP = restrictConjCharacter (d'.x P hP).W 1 (d.TwistedLanglandsCharacter π χ P hP))
    {ι : Ql l ≃+* ℂ} {r r' : Rep 2 (Ol l)} (a : d.IsAttachedAtSphericalPlaces ι σ χ r) (a' : d'.IsAttachedAtSphericalPlaces ι σ' χ' r') {g : G} (hg : g ∈ Gal d'.K) :
    (gen r g).val.trace = (gen r' g).val.trace := by
  obtain ⟨ir, ss, fr⟩ := a
  obtain ⟨ir', ss', fr'⟩ := a'
  have irk : IsRep (Gal d'.K) r := ⟨fun a ha b hb => ir.1 a (Gal_anti h ha) b (Gal_anti h hb), ir.2.mono (Gal_anti h)⟩
  obtain ⟨B, hB⟩ := off_of_finite (k := d.K) (Filter.eventually_cofinite.1 (ae d σ χ tr.cst tr.pair))
  refine tr_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) irk ir' (B ∪ {l}) (fun P hP o hD φ hφ => ?_) hg
  have oB := off_mono (B := B) (fun _ h => by simp [h]) o
  have ol : (l : Zb) ∉ P := o l (by simp) Fact.out
  have hE : Dec P ≤ Gal d.E₀ := hD.trans ((Gal_anti h).trans (Gal_anti d.base.le))
  have hE' : Dec P ≤ Gal d'.E₀ := hD.trans (Gal_anti d'.base.le)
  have c := cne d hP hE
  have c' := cne d' hP hE'
  obtain ⟨τ, hτ⟩ := exT U d tr.cst tr.pair c
  obtain ⟨τ', hτ'⟩ := exT U d' tr'.cst tr'.pair c'
  have sph : τ.Sph := by
    by_contra n
    exact hB P hP oB fun H => n (H τ hτ)
  have A := L d σ χ π P hP τ tr c hτ
  have A' := L d' σ' χ' π' P hP τ' tr' c' hτ'
  obtain ⟨z, hs, hz⟩ := A.2.2.2.1 sph
  have T1 := weil_trace_at_spherical_place L tr c hτ z hs hz ir (fr P hP ol hE τ hτ)
  have hTg := ((A.2.1 (fun a => BaseChangeAndInduction.nu _ (z a)) fun a => BaseChangeAndInduction.nu_cont _).1).1 hs
  have hTg' : d'.TwistedLanglandsCharacter π' χ' P hP = ∑ a, chQ (d'.x P hP) (BaseChangeAndInduction.nu _ (z a)) := by
    rw [hT, hTg]
    refine (restrict_sum_chQ h hP _).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [nu_nm']
  have hs' := ((A'.2.1 (fun a => BaseChangeAndInduction.nu _ (z a)) fun a => BaseChangeAndInduction.nu_cont _).1).2 hTg'
  have T2 := weil_trace_at_spherical_place L tr' c' hτ' z hs' hz ir' (fr' P hP ol hE' τ' hτ')
  have tt : ∀ g (m : g ∈ (pk d'.K P hP).W), (gen r g).val.trace = (gen r' g).val.trace := fun g m => by
    apply (ι).injective
    have m' : g ∈ (pk d.K P hP).W := ((E.memW (placeBelow_le_placeBelow h hP)).1 m).1
    refine (T1 ⟨g, m'⟩).trans (Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (T2 ⟨g, m⟩).symm)
    rw [← nu_nm' h hP, ← nu_nm' h hP, ← MonoidHom.mul_comp]
    exact (chQ_comp_completionNorm h hP _ m).symm
  have m : φ ∈ (pk d'.K P hP).W := Subgroup.subset_closure hφ
  have mi := inv_mem m
  have gk := inv_mem hφ.1
  refine charpoly_eq_of_trace_eq_of_trace_mul_self_eq (tt _ mi) ?_
  rw [← Units.val_mul, ← Units.val_mul, ← hom_gen irk.1 _ gk _ gk, ← hom_gen ir'.1 _ gk _ gk]
  exact tt _ (mul_mem mi mi)

theorem step (U : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (G : G0) (L : SplitPlaceLocalDictionary) (ae : AeS) (Fd : ClassFieldCompletionExtension) (Up : UpT) {d : CMQuaternionData} {ι : Ql l ≃+* ℂ} {σ χ π}
    {r : Rep 2 (Ol l)} {P : Ideal Zb} {hP : P.IsMaximal} {ξ : Fin 2 → BaseChangeAndInduction.Chr (pk d.K P hP)} (tr : d.Tr σ χ π)
    (sl : d.SplitsInQuadraticField l) (a : d.IsAttachedAtSphericalPlaces ι σ χ r) (hl : (l : Zb) ∉ P) (hc : ∀ a, Continuous (ξ a)) (sm : ∀ a, Small _ (ξ a))
    (hT : d.TwistedLanglandsCharacter π χ P hP = ∑ a, chQ _ (ξ a)) (g : (pk d.K P hP).W) (hg : WeilDeligneTheory.F.od (weilReciprocityMap (pk d.K P hP) g) ≠ 0) :
    (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal d.K, r g ^ e = 1) ∧
      ι (gen r g).val.trace = ∑ a, chQ (pk d.K P hP) (ξ a * BaseChangeAndInduction.nu _ (-1 / 2)) g := by
  obtain ⟨H, oH, iH, aH, uH⟩ := exists_H (weilReciprocityMap (pk d.K P hP) g) hg ξ hc
  obtain ⟨d', h, hF, sl', hD, mK, nH⟩ := Fd d l P hP H Fact.out sl oH iH
  obtain ⟨σ', χ', π', tr', hTT⟩ := Up d d' h σ χ π hF tr
  obtain ⟨r', a', -⟩ := G d' l ι σ' χ' tr'.cst tr'.pair tr'.nd sl'
  have c' := cne d' hP hD
  obtain ⟨τ', hτ'⟩ := exT U d' tr'.cst tr'.pair c'
  have A' := L d' σ' χ' π' P hP τ' tr' c' hτ'
  have un : ∀ a, ∃ z : ℂ, (ξ a).comp (completionNorm h hP) = BaseChangeAndInduction.nu (pk d'.K P hP) z ∧ |z.re| < 1 / 2 := fun a => by
    obtain ⟨t, ht, hb⟩ := small_up h hP (sm a)
    obtain ⟨z, e1, e2⟩ := unr_small (fun u hu => uH _ (nH u) (WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 ((AutomorphicTensorProduct.order_localNorm_eq_inertiaDegree_mul h (pk d.K P hP).v (pk d'.K P hP).v
      (und_pk_eq h hP) u).trans (mul_eq_zero_of_right _ (WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hu)))) a) hb
    exact ⟨z, e1, e2 ▸ ht⟩
  choose z hz hr using un
  have hT' : d'.TwistedLanglandsCharacter π' χ' P hP = ∑ a, chQ (d'.x P hP) (BaseChangeAndInduction.nu _ (z a)) := by
    rw [hTT, hT]
    refine (restrict_sum_chQ h hP ξ).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [hz]
  have hs' := ((A'.2.1 (fun a => BaseChangeAndInduction.nu _ (z a)) fun a => BaseChangeAndInduction.nu_cont _).1).2 hT'
  have fr' := a'.2.2 P hP hl hD τ' hτ'
  have T2 := weil_trace_at_spherical_place L tr' c' hτ' z hs' hr a'.1 fr'
  have irk : IsRep (Gal d'.K) r := ⟨fun x hx y hy => a.1.1 x (Gal_anti h hx) y (Gal_anti h hy), a.1.2.mono (Gal_anti h)⟩
  have ssk := GaloisRepresentationBasics.cliff 2 l d.K d'.K (gen r) inferInstance h (hom_gen a.1.1) a.2.1
  have tt : ∀ {g}, g ∈ Gal d'.K → (gen r g).val.trace = (gen r' g).val.trace := fun hg => cmp U ae L h tr tr' hTT a a' hg
  have X : Iso (Gal d'.K) (gen r') (gen r) := iso_tr a'.1.1 irk.1 a'.2.1 ssk fun g hg => (tt hg).symm
  have fk := frobeniusPolynomial_of_iso_of_decomposition_le le_rfl hP inf_le_right X (fr' (A'.2.2.1 z hs' hr))
  refine ⟨⟨H.index, Nat.pos_of_ne_zero iH, fun g₁ h₁ => ?_⟩, ?_⟩
  · let w : (pk d.K P hP).W := ⟨g₁, (WeilGroupRankOne.weil.le (pk d.K P hP)).1 h₁⟩
    have m : g₁ ^ H.index ∈ Gal d'.K := by
      have := mK (w ^ H.index) (by rw [map_pow]; exact Subgroup.pow_index_mem H _)
      simpa [w] using this
    rw [← hom_pow a.1.1 h₁.2]
    exact fk.1 _ ⟨pow_mem h₁.1 _, m⟩
  · have m := mK g aH
    have hD' := (WeilGroupRankOne.weil.le _).2 g.2
    let g' : (pk d'.K P hP).W := ⟨g, (E.memW (placeBelow_le_placeBelow h hP)).2 ⟨g.2, hD'.1, m⟩⟩
    have e := congrArg ι (tt m)
    refine e.trans ((T2 g').trans (Finset.sum_congr rfl fun a _ => ?_))
    rw [← hz, ← nu_nm' h hP (-1 / 2), ← MonoidHom.mul_comp]
    exact chQ_comp_completionNorm h hP _ g'.2

theorem key : QuaternionJacquetLanglands.RestrictionToUnitaryGroup → G0 → SplitPlaceLocalDictionary → AeS → ClassFieldCompletionExtension → UpT → Key := fun U G L ae Fd Up d l _ ι σ χ π r P hP ξ tr sl a hl hc sm hT => by
  have K := fun g hg => step U G L ae Fd Up tr sl a hl hc sm hT g hg
  let x := pk d.K P hP
  let Φ : x.W := ⟨_, ClassFieldsTheory.D.phi_W _⟩
  have o1 : WeilDeligneTheory.F.od (weilReciprocityMap x Φ) = 1 := ClassFieldsTheory.D.order_localReciprocity_frobenius ClassFieldsTheory.classFieldTheory_of_reciprocity _
  refine ⟨(K Φ (by rw [o1]; exact one_ne_zero)).1, fun g => ?_⟩
  by_cases h0 : WeilDeligneTheory.F.od (weilReciprocityMap x g) = 0
  · let θ : Fin 2 → BaseChangeAndInduction.Chr x := fun i => ξ i * BaseChangeAndInduction.nu _ (-1 / 2)
    have ch : ∀ i (w : x.W), chQ x (θ i) w = (θ i (weilReciprocityMap x w) : ℂ) := fun i w => by rw [chQ, subgroupExtendByZero_coe]
    have R := rec0 (weilGroupComplexRep hP ι a.1 g) (weilGroupComplexRep hP ι a.1 Φ) ((weilGroupComplexRep hP ι a.1).toHomUnits Φ).isUnit
      (fun i => (θ i (weilReciprocityMap x Φ) : ℂ)) (fun i => (θ i (weilReciprocityMap x g) : ℂ)) (fun i => Units.ne_zero _) (fun m hm => by
        rw [← map_pow, ← map_mul, trace_rho hP ι a.1]
        have od : WeilDeligneTheory.F.od (weilReciprocityMap x (g * Φ ^ m)) ≠ 0 := by
          rw [map_mul, map_pow, WeilDeligneTheory.F.completion_ord_mul, h0, ← zpow_natCast, WeilDeligneTheory.F.completion_ord_zpow, o1]
          simpa using hm.ne'
        rw [(K _ od).2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ch i, map_mul, map_pow, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val])
    rw [← trace_rho hP ι a.1, R]
    exact Finset.sum_congr rfl fun i _ => (ch i g).symm
  · exact (K g h0).2

theorem nu_small {x : Pt} {z : ℂ} (h : |z.re| < 1 / 2) : Small x (BaseChangeAndInduction.nu x z) := ⟨z.re, h, fun a => by
  have q0 := SymplecticTransfer.residueCard_pos₃ x.v
  have e : ∀ s : ℂ, (BaseChangeAndInduction.nu x s a : ℂ) = (SymplecticTransfer.qv x.v : ℂ) ^ (-(WeilDeligneTheory.E.F.od a : ℂ) * s) := fun s => by
    rw [← BaseChangeAndInduction.SupportCharacterSeparation.qc]; exact E.coe_normQuasicharacter _ _
  rw [e, e, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.norm_cpow_eq_rpow_re_of_pos q0]
  simp⟩

theorem chQ_nu_mul_nu_neg_half {k : Fld} [NumberField k] {P : Ideal Zb} (hP : P.IsMaximal) (z : ℂ) (w : (pk k P hP).W) :
    chQ (pk k P hP) (BaseChangeAndInduction.nu _ z * BaseChangeAndInduction.nu _ (-1 / 2)) w =
      (((√(GaloisComparison.qq k P : ℝ)) : ℝ) * (GaloisComparison.qq k P : ℂ) ^ (-z)) ^ (-deg k P w) := by
  obtain ⟨-, -, p3, -⟩ := WeilGroupRankOne.weil.phi (pk k P hP)
  have q0 : (GaloisComparison.qq k P : ℂ) ≠ 0 := by exact_mod_cast (lt_trans one_pos p3).ne'
  rw [sqrt_q, zq q0, chQ, subgroupExtendByZero_coe, MonoidHom.mul_apply, Units.val_mul]
  have o := fun s => ClassFieldsTheory.X.om_recL_eq_nrm ClassFieldsTheory.classFieldTheory_of_reciprocity (y := pk k P hP) s w
  rw [o, o, nrm, nrm]
  rfl

theorem unr_of {k : Fld} [NumberField k] {P : Ideal Zb} {hP : P.IsMaximal} {ι : Ql l ≃+* ℂ} {r : Rep 2 (Ol l)}
    (z : Fin 2 → ℂ) (fin : ∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1)
    (T : ∀ g : (pk k P hP).W, ι (gen r g).val.trace = ∑ a, chQ (pk k P hP) (BaseChangeAndInduction.nu _ (z a) * BaseChangeAndInduction.nu _ (-1 / 2)) g) :
    Unram k P r := fun g hg => by
  obtain ⟨e, e0, he⟩ := fin
  refine unr_one ι e0 (he g hg) ?_
  let w : (pk k P hP).W := ⟨g, (WeilGroupRankOne.weil.le (pk k P hP)).1 hg⟩
  have d0 : deg k P g = 0 := (WeilGroupRankOne.weil.ker (pk k P hP) g w.2).1.2 hg
  have := T w
  simp only [chQ_nu_mul_nu_neg_half, show deg k P (w : G) = 0 from d0] at this
  rw [show (gen r g) = gen r (w : G) from rfl, this]
  norm_num

theorem frob_of {k : Fld} [NumberField k] {P : Ideal Zb} {hP : P.IsMaximal} {ι : Ql l ≃+* ℂ} {r : Rep 2 (Ol l)}
    (ir : IsRep (Gal k) r) (z : Fin 2 → ℂ) (un : Unram k P r)
    (T : ∀ g : (pk k P hP).W, ι (gen r g).val.trace = ∑ a, chQ (pk k P hP) (BaseChangeAndInduction.nu _ (z a) * BaseChangeAndInduction.nu _ (-1 / 2)) g) :
    PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι k P r (∏ a, (X - C (((√(GaloisComparison.qq k P : ℝ)) : ℝ) * (GaloisComparison.qq k P : ℂ) ^ (-z a)))) := by
  refine ⟨un, fun φ hφ => ?_⟩
  have m : φ ∈ (pk k P hP).W := Subgroup.subset_closure hφ
  have d1 : deg k P φ = 1 := (WeilGroupRankOne.weil.ker (pk k P hP) φ m).2.2 hφ
  have d0 : deg k P 1 = 0 := (WeilGroupRankOne.weil.ker (pk k P hP) 1 (one_mem _)).1.2 (one_mem _)
  have d2 : deg k P (φ * φ⁻¹) = deg k P φ + deg k P φ⁻¹ := WeilGroupRankOne.weil.mul (pk k P hP) _ m _ (inv_mem m)
  rw [mul_inv_cancel, d0, d1] at d2
  let w : (pk k P hP).W := ⟨φ⁻¹, inv_mem m⟩
  have dw : deg k P (w : G) = -1 := by show deg k P φ⁻¹ = -1; linarith
  have dww : deg k P ((w * w : (pk k P hP).W) : G) = -2 := by
    have e : deg k P ((w : G) * w) = deg k P (w : G) + deg k P (w : G) := WeilGroupRankOne.weil.mul (pk k P hP) _ w.2 _ w.2
    rw [Subgroup.coe_mul, e, dw]; norm_num
  have t1 := T w
  have t2 := T (w * w)
  simp only [chQ_nu_mul_nu_neg_half, dw, dww, Fin.sum_univ_two] at t1 t2
  have e : ((gen r φ⁻¹).val.charpoly).map ι.toRingHom = (weilGroupComplexRep hP ι ir w).charpoly := (Matrix.charpoly_map _ _).symm
  rw [e]
  refine charpoly_eq_prod_of_trace_of_trace_mul_self ?_ ?_
  · rw [trace_rho hP ι ir]; simpa using t1
  · rw [← map_mul, trace_rho hP ι ir]; simpa using t2

theorem galoisRep_unitary_of_local_dictionaries : QuaternionJacquetLanglands.QuaternionToGL2Transfer → G0 → SplitPlaceLocalDictionary → InT → Key → UnitaryGaloisCompatibilityAwayFromL := fun J G L T K d l _ ι σ χ c p nd sl => by
  obtain ⟨π, jl⟩ := J d.F d.Q d.one_lt σ c nd
  have tr : d.Tr σ χ π := ⟨c, p, nd, jl⟩
  obtain ⟨r, a, pol⟩ := G d l ι σ χ c p nd sl
  have cont : ∀ (P hP) (z : Fin 2 → ℂ) (b), Continuous (BaseChangeAndInduction.nu (d.x P hP) (z b)) := fun _ _ _ _ => BaseChangeAndInduction.nu_cont _
  refine ⟨r, a.1, a.2.1, pol, fun P hP hl => ⟨fun hc hin => ?_, fun τ hne hτ => ?_⟩⟩
  · obtain ⟨z, hz, hT⟩ := T d σ χ π P hP tr hc hin
    have R := K d l ι σ χ π r P hP (fun b => BaseChangeAndInduction.nu _ (z b)) tr sl a hl (cont P hP z) (fun b => nu_small (hz b)) hT
    exact unr_of z R.1 R.2
  have A := L d σ χ π P hP τ tr hne hτ
  refine ⟨fun sph => ?_, fun ξ hc hs hun => ?_⟩
  · obtain ⟨z, hs, hz⟩ := A.2.2.2.1 sph
    have hT := ((A.2.1 (fun b => BaseChangeAndInduction.nu _ (z b)) (cont P hP z)).1).1 hs
    have R := K d l ι σ χ π r P hP (fun b => BaseChangeAndInduction.nu _ (z b)) tr sl a hl (cont P hP z) (fun b => nu_small (hz b)) hT
    rw [A.2.2.2.2 z sph hs, Multiset.map_map]
    exact frob_of a.1 z (unr_of z R.1 R.2) R.2
  · have B := A.2.1 ξ hc
    exact K d l ι σ χ π r P hP ξ tr sl a hl hc (B.2 hs hun) (B.1.1 hs)
end HilbertGaloisRepresentation.A.Y
namespace HilbertGaloisRepresentation.A
theorem key : QuaternionJacquetLanglands.RestrictionToUnitaryGroup → G0 → SplitPlaceLocalDictionary → AeS → ClassFieldCompletionExtension → UpT → Key := Y.key
theorem galoisRep_unitary_of_split_inert_dictionaries : QuaternionJacquetLanglands.QuaternionToGL2Transfer → G0 → SplitPlaceLocalDictionary → InT → Key → UnitaryGaloisCompatibilityAwayFromL := Y.galoisRep_unitary_of_local_dictionaries
end HilbertGaloisRepresentation.A
end
end
