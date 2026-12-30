import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.DescentSteps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.FromSplitPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {N l : ℕ} [Fact l.Prime]

abbrev pk (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : Pt := ptP k inferInstance P hP

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {P : Ideal Zb}

lemma frob_iff (h : k ≤ k') (hP : P.IsMaximal) (hl : loc k P ≤ Gal k') :
    (pk k' P hP).q = (pk k P hP).q ∧ ∀ φ, IsFrob k' P φ ↔ IsFrob k P φ := by
  obtain ⟨s, f, f0, q, d, -⟩ := WeilGroupRankOne.weil.sub (pk k P hP) (pk k' P hP) ⟨h, rfl⟩
  have mem : ∀ g ∈ (pk k P hP).W, g ∈ (pk k' P hP).W := fun g hg => by
    rw [s]; exact ⟨hg, hl ((WeilGroupRankOne.weil.le (pk k P hP)).2 hg)⟩
  obtain ⟨p1, p2, -, -⟩ := WeilGroupRankOne.weil.phi (pk k P hP)
  have f1 : f = 1 := by
    have := d _ (mem _ p1)
    rw [p2] at this
    have h1 : (f : ℤ) ∣ 1 := ⟨-deg (pk k' P hP).k (pk k' P hP).P (Phi (pk k P hP).k (pk k P hP).P), by linarith⟩
    exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1
  subst f1
  refine ⟨by simpa using q, fun φ => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have m : φ ∈ (pk k' P hP).W := Subgroup.subset_closure e
    have a := (WeilGroupRankOne.weil.ker (pk k' P hP) φ m).2.2 e
    have m' := (s.le m).1
    exact (WeilGroupRankOne.weil.ker (pk k P hP) φ m').2.1 (by rw [d φ m, a]; simp)
  · have m : φ ∈ (pk k P hP).W := Subgroup.subset_closure e
    have a := (WeilGroupRankOne.weil.ker (pk k P hP) φ m).2.2 e
    refine (WeilGroupRankOne.weil.ker (pk k' P hP) φ (mem φ m)).2.1 ?_
    have := d φ (mem φ m)
    rw [a] at this
    simpa using this.symm

lemma loc_eq (h : k ≤ k') (hl : loc k P ≤ Gal k') : loc k P = loc k' P :=
  le_antisymm (fun _ hg => ⟨hg.1, hl hg⟩) fun _ hg => ⟨hg.1, Gal_anti h hg.2⟩

theorem cris_iff {d : ℕ} {r : Rep N (Ol l)} (e : loc k P = loc k' P) :
    CrisBox d k P r ↔ CrisBox d k' P r := by
  have f1 : FiniteDimensional ℚ k := inferInstance
  have f2 : FiniteDimensional ℚ k' := inferInstance
  unfold CrisBox PadicHodge.cris PadicHodge.deRhamWithHodgeTateWeights PadicHodge.Loc PadicHodge.localGaloisComap
  simp only [e, f1, f2, true_and]
end

lemma hom_gen {H : Subgroup G} {r : Rep N (Ol l)} (h : IsHom H r) : IsHom H (gen r) := fun a ha b hb => by
  simp [gen, h a ha b hb]

lemma rep_gen {H : Subgroup G} {r : Rep N (Ol l)} (h : IsRep H r) : IsRepQ H (gen r) := ⟨hom_gen h.1, h.2⟩

lemma gen_inj {r r' : GL (Fin N) (Ol l)}
    (h : Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) r =
      Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) r') : r = r' := by
  ext i j
  have := congrArg (fun M : GL (Fin N) (Ql l) => M.val i j) h
  have e : r.val i j = r'.val i j := by simpa using this
  rw [e]

lemma dense_deg1 (hc : Chebotarev) {k : Fld} [NumberField k] {X : Type} [TopologicalSpace X] [T2Space X]
    {f f' : G → X} (h : ContinuousOn f (Gal k)) (h' : ContinuousOn f' (Gal k)) (B : Finset ℕ)
    (e : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Dec P ≤ Gal k → ∀ φ, IsFrob k P φ → f φ⁻¹ = f' φ⁻¹)
    {g} (hg : g ∈ Gal k) : f g = f' g := by
  by_contra ne
  have o := (isOpen_Gal k).mem_nhds hg
  have := ((h g hg).continuousAt o).ne_iff_eventually_ne ((h' g hg).continuousAt o) |>.1 ne
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  have := c.tendsto (by rwa [one_mul])
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  have fk : FiniteDimensional ℚ k := inferInstance
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fk hN)
  have := c1
  obtain ⟨P, p1, p2, p2', φ, p3, p4⟩ := hc ⊥ M c1 (c3.over bot_le) g⁻¹ (AutomorphicTensorProduct.mem_Gal_bot _)
    (B.filter Nat.Prime) (by simp)
  have := p1
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have q := hs (Gal_anti (le_sup_right.trans c2) p4)
  simp only [Set.mem_preimage, inv_mul_cancel_right, Set.mem_ofPred_eq] at q
  have kM : k ≤ M := le_sup_left.trans c2
  have hφ : φ ∈ Gal k := by
    have := mul_mem (Gal_anti kM p4) hg
    have := inv_mem ((mul_mem_cancel_right (inv_mem hg)).1 (Gal_anti kM p4))
    simpa using this
  have hD : Dec P ≤ Gal k := fun g' hg' => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc M bot_le p3 (AutomorphicTensorProduct.mem_Gal_bot g') hg'
    exact mul_mem (mul_mem (pow_mem hφ j) (Gal_anti kM (p2' hi))) (Gal_anti kM hn)
  have F := ((frob_iff (k := ⊥) (k' := k) bot_le p1 fun x hx => hD hx.1).2 φ).2 p3
  exact q (e P p1 (fun p a b => p2 p (by simp [a, b])) hD φ F)

theorem tr_deg1 {k : Fld} [NumberField k] {r r' : Rep N (Ol l)} (hc : Chebotarev) (h : IsRep (Gal k) r)
    (h' : IsRep (Gal k) r') (B : Finset ℕ)
    (e : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Dec P ≤ Gal k → ∀ φ, IsFrob k P φ →
      (gen r φ⁻¹).val.charpoly = (gen r' φ⁻¹).val.charpoly) {g} (hg : g ∈ Gal k) :
    (gen r g).val.trace = (gen r' g).val.trace :=
  dense_deg1 hc (f := fun g => (gen r g).val.trace) (f' := fun g => (gen r' g).val.trace)
    (continuous_id.matrix_trace.comp_continuousOn h.2) (continuous_id.matrix_trace.comp_continuousOn h'.2) B
    (fun P m o d φ hφ => by simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, e P m o d φ hφ]) hg

theorem iso_tr {H : Subgroup G} {r r' : Rep N (Ol l)} (h : IsHom H r) (h' : IsHom H r')
    (s : IsSemisimpleOn₂ H (gen r)) (s' : IsSemisimpleOn₂ H (gen r'))
    (t : ∀ g ∈ H, (gen r g).val.trace = (gen r' g).val.trace) : Iso H (gen r) (gen r') := by
  obtain ⟨X, hX⟩ := GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (ρ := GaloisRepresentationBasics.toH (hom_gen h)) (ρ' := GaloisRepresentationBasics.toH (hom_gen h'))
    (fun U hU => (s U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun U hU => (s' U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (funext fun g => t g g.2)
  exact ⟨X, fun g hg => by rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hX ⟨g, hg⟩).symm⟩

lemma rec0 {n : ℕ} {I : Type} [Fintype I] (A B : Matrix (Fin n) (Fin n) ℂ) (hB : IsUnit B) (c f : I → ℂ)
    (hc : ∀ i, c i ≠ 0) (h : ∀ m : ℕ, 0 < m → (A * B ^ m).trace = ∑ i, f i * c i ^ m) :
    A.trace = ∑ i, f i := by
  let L : ℂ[X] →ₗ[ℂ] ℂ :=
    { toFun := fun q => (A * aeval B q).trace - ∑ i, f i * q.eval (c i)
      map_add' := fun a b => by
        simp only [map_add, mul_add, Matrix.trace_add, eval_add, Finset.sum_add_distrib]; ring
      map_smul' := fun a b => by
        simp only [map_smul, Matrix.mul_smul, Matrix.trace_smul, eval_smul, smul_eq_mul, RingHom.id_apply,
          mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring }
  have L1 : ∀ q, L (X * q) = 0 := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
    | monomial m a =>
      have : (X : ℂ[X]) * monomial m a = a • X ^ (m + 1) := by
        rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]; ring
      rw [this, map_smul]
      have : L (X ^ (m + 1)) = 0 := by
        show (A * aeval B (X ^ (m + 1))).trace - ∑ i, f i * (X ^ (m + 1) : ℂ[X]).eval (c i) = 0
        simp [h (m + 1) (Nat.succ_pos m)]
      rw [this, smul_zero]
  let p : ℂ[X] := B.charpoly * ∏ i, (X - C (c i))
  have p0 : p.coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero]
    refine mul_ne_zero ?_ ?_
    · intro e
      have := Matrix.det_eq_sign_charpoly_coeff B
      rw [e, mul_zero] at this
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hB).ne_zero this
    · rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hc i
  have Lp : L p = 0 := by
    show (A * aeval B p).trace - ∑ i, f i * p.eval (c i) = 0
    have a : aeval B p = 0 := by simp [p, Matrix.aeval_self_charpoly]
    have b : ∀ i, p.eval (c i) = 0 := fun i => by
      simp only [p, eval_mul, eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
    simp [a, b]
  have dec := Polynomial.divX_mul_X_add p
  have : L 1 = 0 := by
    have e : L p = p.coeff 0 • L 1 := by
      conv_lhs => rw [← dec, mul_comm, map_add, L1, zero_add, ← mul_one (C (p.coeff 0)), ← smul_eq_C_mul, map_smul]
    rw [Lp] at e
    exact (smul_eq_zero.1 e.symm).resolve_left p0
  have e1 : L 1 = A.trace - ∑ i, f i := by
    show (A * aeval B (1 : ℂ[X])).trace - ∑ i, f i * (1 : ℂ[X]).eval (c i) = _
    simp
  rw [e1] at this
  exact sub_eq_zero.1 this
end UnitarySimilitudeShimura.FromSplitPrimes
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.FromSplitPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
section
variable {k : Fld} [NumberField k]

lemma exists_prime_mem_asIdeal (v : AutomorphicTensorProduct.Pl k) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
  have := hP
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  exact ⟨p, hp, e ▸ (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP⟩

lemma prime_uniq {v : AutomorphicTensorProduct.Pl k} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : (p : 𝓞 k) ∈ v.asIdeal)
    (b : (q : 𝓞 k) ∈ v.asIdeal) : p = q := by
  by_contra ne
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 ne)
  have e' : (x : 𝓞 k) * p + (y : 𝓞 k) * q = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) e
  have : (1 : 𝓞 k) ∈ v.asIdeal := e' ▸ add_mem (Ideal.mul_mem_left _ _ a) (Ideal.mul_mem_left _ _ b)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

lemma off_of_finite {S : Set (AutomorphicTensorProduct.Pl k)} (h : S.Finite) : ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (hP : P.IsMaximal),
    Off B P → (pk k P hP).v ∉ S := by
  choose p hp1 hp2 using exists_prime_mem_asIdeal (k := k)
  refine ⟨h.toFinset.image p, fun P hP o hv => ?_⟩
  let v : AutomorphicTensorProduct.Pl k := (pk k P hP).v
  have hv' : v ∈ S := hv
  exact o (p v) (Finset.mem_image_of_mem p (by simpa using hv')) (hp1 v) ((CharactersWithLocalConditions.nat_mem_under k P _).1 (hp2 v))

lemma off_mono {B B' : Finset ℕ} (h : B ⊆ B') {P : Ideal Zb} (o : Off B' P) : Off B P :=
  fun p hp => o p (h hp)

lemma natCast_mem_placeBelow_iff {P : Ideal Zb} (hP : P.IsMaximal) {p : ℕ} : (p : 𝓞 k) ∈ (pk k P hP).v.asIdeal ↔ (p : Zb) ∈ P :=
  CharactersWithLocalConditions.nat_mem_under k P p

variable [IsCMField k]

theorem split_of_dec {E₀ : Fld} (hE : ImaginaryQuadratic E₀) (le : E₀ ≤ k) {P : Ideal Zb} (hP : P.IsMaximal)
    (hD : Dec P ≤ Gal E₀) : SplitE E₀ (k := k) (pk k P hP).v := by
  obtain ⟨d, δ, d0, hδ, e⟩ := hE
  let ψ : k →+* ℂ := Classical.choice inferInstance
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_ext k ψ
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hck : ∀ x : k, c (x : Qb) = ((IsCMField.complexConj k x : k) : Qb) := fun x => by
    apply φ.injective
    rw [hc, hφ x, hφ, IsCMField.complexEmbedding_complexConj]
  have hcn : c ∉ Gal E₀ := fun hm => by
    have h1 : c δ = δ := CharactersWithLocalConditions.mem_Gal.1 hm δ (e ▸ IntermediateField.mem_adjoin_simple_self ℚ δ)
    have h2 := hc δ
    rw [h1] at h2
    obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 h2.symm
    have h3 : (φ δ) ^ 2 = -(d : ℂ) := by rw [← map_pow, hδ]; simp
    rw [ht] at h3
    have h4 : (t : ℝ) ^ 2 = -(d : ℝ) := by exact_mod_cast h3
    have : (0 : ℝ) < d := by exact_mod_cast d0
    nlinarith [sq_nonneg t]
  have fE : FiniteDimensional ℚ E₀ :=
    FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
      (IntermediateField.inclusion le).toRingHom.injective
  have nE : NumberField E₀ := CharactersWithLocalConditions.nf E₀
  have := hP
  have mx : (c⁻¹ • P).IsMaximal := WeilDeligneTheory.smul_max hP _
  by_cases eq : P.under (𝓞 E₀) = (c⁻¹ • P).under (𝓞 E₀)
  · exfalso
    obtain ⟨g, hgk, e2⟩ := CharactersWithLocalConditions.trans_primes E₀ P (c⁻¹ • P) eq
    have hd : g⁻¹ * c⁻¹ ∈ Dec P := by
      rw [CharactersWithLocalConditions.mem_Dec, mul_smul, e2, inv_smul_smul]
    have : c⁻¹ ∈ Gal E₀ := by
      have := mul_mem hgk (hD hd)
      rwa [mul_inv_cancel_left] at this
    exact hcn (by simpa using inv_mem this)
  · have m1 : (P.under (𝓞 E₀)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
    have m2 : ((c⁻¹ • P).under (𝓞 E₀)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
    obtain ⟨x, hx, hx'⟩ : ∃ x, x ∈ P.under (𝓞 E₀) ∧ x ∉ (c⁻¹ • P).under (𝓞 E₀) := by
      by_contra hn
      push Not at hn
      exact eq (m1.eq_of_le m2.ne_top hn)
    let y : 𝓞 k := RingOfIntegers.mapRingHom (incl le) x
    have ey : algebraMap (𝓞 k) Zb y = algebraMap (𝓞 E₀) Zb x := rfl
    refine ⟨y, ?_, ?_, ?_⟩
    · exact Ideal.mem_comap.2 (ey ▸ Ideal.mem_comap.1 hx)
    · exact ((x : E₀).2 : ((x : E₀) : Qb) ∈ E₀)
    · intro hy
      apply hx'
      have h1 : algebraMap (𝓞 k) Zb (IsCMField.ringOfIntegersComplexConj k y) = c • algebraMap (𝓞 k) Zb y :=
        Subtype.ext (hck y).symm
      have h2 : IsCMField.ringOfIntegersComplexConj k y ∈ (pk k P hP).v.asIdeal := hy
      have h3 : c • algebraMap (𝓞 k) Zb y ∈ P := h1 ▸ Ideal.mem_comap.1 h2
      refine Ideal.mem_comap.2 ((Ideal.mem_pointwise_smul_iff_inv_smul_mem).2 ?_)
      simpa [ey] using h3
end
end UnitarySimilitudeShimura.FromSplitPrimes
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.FromSplitPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {N l : ℕ} [Fact l.Prime]

def Pol (k : Fld) [NumberField k] (π : Cusp k (Fin N)) (P : Ideal Zb) (hP : P.IsMaximal) : ℂ[X] :=
  ((AutomorphicTensorProduct.sat (π.loc (pk k P hP).v)).map fun a => X - C ((SymplecticTransfer.qv (pk k P hP).v : ℂ) ^ ((N - 1) / 2) * a)).prod

def U (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] [IsCMField k] (π : Cusp k (Fin N)) (r : Rep N (Ol l)) : Prop :=
  ∀ P hP, ExistsPlaceOverOtherPrime π l P → (π.loc (pk k P hP).v).Sph →
    ((l : Zb) ∉ P → HasFrobeniusCharpoly ι k P r (Pol k π P hP)) ∧ ((l : Zb) ∈ P → π.Wt 0 → CrisBox (N - 1) k P r)

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {P : Ideal Zb}

lemma und_pk_eq (h : k ≤ k') (hP : P.IsMaximal) : AutomorphicTensorProduct.und h (pk k' P hP).v = (pk k P hP).v :=
  HeightOneSpectrum.ext (AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := h) (w := (pk k' P hP).v) rfl).symm

lemma residueCard_eq_of_decomposition_le (h : k ≤ k') (hP : P.IsMaximal) (hl : loc k P ≤ Gal k') :
    SymplecticTransfer.qv (pk k' P hP).v = SymplecticTransfer.qv (pk k P hP).v := by
  rw [← ClassFieldsTheory.H.residueCard_cast_eq, ← ClassFieldsTheory.H.residueCard_cast_eq, (frob_iff h hP hl).1]

lemma fd_one (h : k ≤ k') (hP : P.IsMaximal) (hl : loc k P ≤ Gal k') : AutomorphicTensorProduct.fd h (pk k' P hP).v = 1 := by
  have e1 := (WeilGroupRankOne.weil.phi (pk k P hP)).2.2
  have e2 := (WeilGroupRankOne.weil.phi (pk k' P hP)).2.2
  have a1 : Ideal.absNorm (AutomorphicTensorProduct.und h (pk k' P hP).v).asIdeal = (pk k P hP).q := by rw [und_pk_eq]; exact e1.2.symm
  have a2 : Ideal.absNorm (show AutomorphicTensorProduct.Pl k' from (pk k' P hP).v).asIdeal = (pk k P hP).q :=
    e2.2.symm.trans (frob_iff h hP hl).1
  show Nat.log (Ideal.absNorm (AutomorphicTensorProduct.und h (pk k' P hP).v).asIdeal) (Ideal.absNorm (show AutomorphicTensorProduct.Pl k' from (pk k' P hP).v).asIdeal) = 1
  rw [a1, a2]
  simpa using Nat.log_pow e1.1 1

lemma trace_eq_of_map_trace_eq {a b : GL (Fin N) (Ol l)}
    (h : (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) a).val.trace =
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) b).val.trace) : a.val.trace = b.val.trace := by
  have t : ∀ M : GL (Fin N) (Ol l), (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) M).val.trace =
      algebraMap (Ol l) (Ql l) M.val.trace := fun M => by
    simp [Matrix.trace, map_sum]
  rw [t, t] at h
  exact (FaithfulSMul.algebraMap_injective (Ol l) (Ql l)) h

lemma frobeniusPolynomial_of_iso_of_decomposition_le (h : k ≤ k') (hP : P.IsMaximal) (hl : loc k P ≤ Gal k') {ι : Ql l ≃+* ℂ} {r r' : Rep N (Ol l)}
    (X : Iso (Gal k') (gen r') (gen r)) {H : ℂ[X]} (f : HasFrobeniusCharpoly ι k' P r' H) : HasFrobeniusCharpoly ι k P r H := by
  obtain ⟨Y, hY⟩ := X
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have m : g ∈ Gal k' := hl ⟨Ine_le_Dec P hg.1, hg.2⟩
    have e1 : r' g = 1 := f.1 g ⟨hg.1, m⟩
    have e2 := hY g m
    apply gen_inj
    have e3 : gen r' g = 1 := by simp [gen, e1]
    rw [e3, mul_one, mul_inv_cancel] at e2
    simpa [gen] using e2
  · have hφ' := ((frob_iff h hP hl).2 φ).2 hφ
    rw [← f.2 φ hφ', hY φ⁻¹ (inv_mem hφ'.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj]

lemma cris_tr (Cr : CrystallineSemisimplificationTwist) (h : k ≤ k') (hl : loc k P ≤ Gal k') {r r' : Rep N (Ol l)} (ir : IsRep (Gal k') r)
    (ir' : IsRep (Gal k') r') (ss : IsSemisimpleOn₂ (Gal k') (gen r))
    (t : ∀ g ∈ Gal k', (gen r g).val.trace = (gen r' g).val.trace) {d : ℕ} (cb : CrisBox d k' P r') :
    CrisBox d k P r :=
  (cris_iff (loc_eq h hl)).2 ((Cr l k' P N d r' r ir' ir cb).1 ss fun g hg => trace_eq_of_map_trace_eq (t g hg).symm)

variable [IsCMField k] [IsCMField k'] {d : ℕ} {t : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem pol_eq (I : AutomorphicTensorProduct.In) (c : CycExt k k' d t σ η) (hd : d.Prime) (uk : AutomorphicTensorProduct.IsUnramifiedCMField k) (uk' : AutomorphicTensorProduct.IsUnramifiedCMField k')
    {π : Cusp k (Fin N)} {π' : Cusp k' (Fin N)} (hN : 0 < N) (u : π.Unitary) (u' : π'.Unitary)
    (wbc : AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) (hP : P.IsMaximal) (hl : loc k P ≤ Gal k')
    (sph : (π.loc (pk k P hP).v).Sph) : (π'.loc (pk k' P hP).v).Sph ∧ Pol k' π' P hP = Pol k π P hP := by
  have L := ((I.locS k k' d t σ η c hd uk uk' {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN} (by simpa [AutomorphicTensorProduct.Unit] using u)
    (by simpa [AutomorphicTensorProduct.Unit] using u')).2 wbc).2 (pk k' P hP).v
  rw [und_pk_eq c.le hP] at L
  obtain ⟨a, b⟩ := L.1 (by simpa [AutomorphicTensorProduct.SphI] using sph)
  refine ⟨by simpa [AutomorphicTensorProduct.SphI] using a, ?_⟩
  have e : AutomorphicTensorProduct.sat (π'.loc (pk k' P hP).v) = AutomorphicTensorProduct.sat (π.loc (pk k P hP).v) := by
    simpa [AutomorphicTensorProduct.satI, fd_one c.le hP hl] using b
  rw [Pol, Pol, e, residueCard_eq_of_decomposition_le c.le hP hl]

theorem tr_cmp (I : AutomorphicTensorProduct.In) (c : CycExt k k' d t σ η) (hd : d.Prime) (uk : AutomorphicTensorProduct.IsUnramifiedCMField k) (uk' : AutomorphicTensorProduct.IsUnramifiedCMField k')
    {π : Cusp k (Fin N)} {π' : Cusp k' (Fin N)} (hN : 0 < N) (u : π.Unitary) (u' : π'.Unitary)
    (wbc : AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) {s : AutomorphicTensorProduct.Pl k} {s' : AutomorphicTensorProduct.Pl k'} (hs : ScAt π l s)
    (hs' : ScAt π' l s') (es : AutomorphicTensorProduct.und c.le s' = s) {ι : Ql l ≃+* ℂ} {r r' : Rep N (Ol l)}
    (ir : IsRep (Gal k') r) (ir' : IsRep (Gal k') r')
    (a : ∀ P hP, ExistsPlaceOverOtherPrime π l P → Dec P ≤ Gal k' → (π.loc (pk k P hP).v).Sph → (l : Zb) ∉ P → HasFrobeniusCharpoly ι k P r (Pol k π P hP))
    (b : ∀ P hP, ExistsPlaceOverOtherPrime π' l P → Dec P ≤ Gal k' → (π'.loc (pk k' P hP).v).Sph → (l : Zb) ∉ P →
      HasFrobeniusCharpoly ι k' P r' (Pol k' π' P hP)) :
    ∀ g ∈ Gal k', (gen r g).val.trace = (gen r' g).val.trace := by
  obtain ⟨B, hB⟩ := off_of_finite (k := k) (S := {v | ¬ (π.loc v).Sph})
    ((I.glob k N π s hN).2.2.2.2.2.2.2.2.2.2.2.2 : ∀ᶠ u in Filter.cofinite, (π.loc u).Sph)
  obtain ⟨B', hB'⟩ := off_of_finite (k := k') (S := {v | ¬ (π'.loc v).Sph})
    ((I.glob k' N π' s' hN).2.2.2.2.2.2.2.2.2.2.2.2 : ∀ᶠ u in Filter.cofinite, (π'.loc u).Sph)
  obtain ⟨ps, pps, hps⟩ := exists_prime_mem_asIdeal s
  refine fun g hg => tr_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) ir ir' (B ∪ B' ∪ {ps, l}) (fun P hP o hD φ hφ => ?_) hg
  have oB := off_mono (B := B) (fun _ h => by simp [h]) o
  have oB' := off_mono (B := B') (fun _ h => by simp [h]) o
  have oP : (ps : Zb) ∉ P := o ps (by simp) pps
  have ol : (l : Zb) ∉ P := o l (by simp) Fact.out
  have hl : loc k P ≤ Gal k' := fun g hg => hD hg.1
  have sph : (π.loc (pk k P hP).v).Sph := by
    by_contra n; exact hB P hP oB n
  have sph' : (π'.loc (pk k' P hP).v).Sph := by
    by_contra n; exact hB' P hP oB' n
  have ne : ∀ p : ℕ, p.Prime → (p : Zb) ∈ P → (p : 𝓞 k) ∉ s.asIdeal := fun p hp hpP h =>
    oP ((prime_uniq hp pps h hps) ▸ hpP)
  have oth : ExistsPlaceOverOtherPrime π l P := ⟨s, hs, ne⟩
  have oth' : ExistsPlaceOverOtherPrime π' l P := ⟨s', hs', fun p hp hpP h => ne p hp hpP (by
    rw [← es, AutomorphicTensorProduct.placeBelow_asIdeal_eq]
    exact Ideal.mem_comap.2 (by simpa using h))⟩
  have f1 := a P hP oth hD sph ol
  have f2 := b P hP oth' hD sph' ol
  rw [(pol_eq I c hd uk uk' hN u u' wbc hP hl sph).2] at f2
  exact Polynomial.map_injective _ ι.injective ((f2.2 φ hφ).symm ▸ f1.2 φ (((frob_iff c.le hP hl).2 φ).1 hφ))
end

section main
variable {k k' E₀ E₁ : Fld} [NumberField k] [IsCMField k]

theorem lemA (G0 : GaloisRepAtSplitPlaces₂) (Q : StQ) (Bc : BaseChangePreservesAdmissible) (I : AutomorphicTensorProduct.In) (Cr : CrystallineSemisimplificationTwist) (ι : Ql l ≃+* ℂ) (π : Cusp k (Fin N))
    (h : Adm k E₀ π l) {r : Rep N (Ol l)} (ir : IsRep (Gal k) r) (ss : IsSemisimpleOn₂ (Gal k) (gen r))
    (h0 : ∀ P hP, ExistsPlaceOverOtherPrime π l P → SplitE (k := k) E₀ (pk k P hP).v → (π.loc (pk k P hP).v).Sph →
      ((l : Zb) ∉ P → HasFrobeniusCharpoly ι k P r (Pol k π P hP)) ∧ ((l : Zb) ∈ P → π.Wt 0 → CrisBox (N - 1) k P r)) :
    U ι k π r := by
  intro P hP ho sph
  have := hP
  obtain ⟨s, hs, hs2⟩ := ho
  obtain ⟨p, pp, pP⟩ := CharactersWithLocalConditions.exists_prime_under P
  obtain ⟨ps, pps, hps⟩ := exists_prime_mem_asIdeal s
  obtain ⟨un, -, bc⟩ := Bc k E₀ N π l h
  obtain ⟨E₁, k', nk', ck', t, σ, η, c, b', uk', hR⟩ := Q k E₀ {p, ps, l} h.base h.unr (fun q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    exacts [pp, pps, Fact.out])
  obtain ⟨π', a', wt, wbc, sc⟩ := bc k' E₁ 2 t σ η c Nat.prime_two b' uk' ⟨s, hs, (hR ps (by simp)).1 s hps⟩
  obtain ⟨un', -, -⟩ := Bc k' E₁ N π' l a'
  obtain ⟨r', ir', ss', -, fr⟩ := G0 k' E₁ N π' l ι a'
  have hN : 0 < N := lt_trans one_pos h.one
  obtain ⟨s', es'⟩ := AutomorphicTensorProduct.exists_placeUnder_eq c.le s
  have hs' : ScAt π' l s' := sc s' (es' ▸ hs) (es' ▸ (hR ps (by simp)).1 s hps)
  have irk : IsRep (Gal k') r := ⟨fun a ha b hb => ir.1 a (Gal_anti c.le ha) b (Gal_anti c.le hb),
    ir.2.mono (Gal_anti c.le)⟩
  have ssk := GaloisRepresentationBasics.cliff N l k k' (gen r) inferInstance c.le (hom_gen ir.1) ss
  have T := tr_cmp I c Nat.prime_two h.unr uk' hN un un' wbc hs hs' es' (ι := ι) irk ir'
    (fun P hP o hD sph hl => (h0 P hP o (split_of_dec h.base.iq h.base.le hP
      (hD.trans (Gal_anti c.le |>.trans (Gal_anti h.base.le)))) sph).1 hl)
    (fun P hP o hD sph hl => (fr P hP o (split_of_dec b'.iq b'.le hP (hD.trans (Gal_anti b'.le))) sph).1 hl)
  have X : Iso (Gal k') (gen r') (gen r) := iso_tr ir'.1 irk.1 ss' ssk fun g hg => (T g hg).symm
  have hl : loc k P ≤ Gal k' := (hR p (by simp)).2.2 P hP pP
  have oth' : ExistsPlaceOverOtherPrime π' l P := ⟨s', hs', fun q hq hqP h => hs2 q hq hqP (by
    rw [← es', AutomorphicTensorProduct.placeBelow_asIdeal_eq]
    exact Ideal.mem_comap.2 (by simpa using h))⟩
  have sp1 : SplitE (k := k') E₁ (pk k' P hP).v := (hR p (by simp)).2.1 _ ((natCast_mem_placeBelow_iff hP).2 pP)
  obtain ⟨sph', pe⟩ := pol_eq I c Nat.prime_two h.unr uk' hN un un' wbc hP hl sph
  obtain ⟨f1, f2⟩ := fr P hP oth' sp1 sph'
  exact ⟨fun a => frobeniusPolynomial_of_iso_of_decomposition_le c.le hP hl X (pe ▸ f1 a), fun a b => cris_tr Cr c.le hl irk ir' ssk T (f2 a (wt b))⟩

theorem isRep_and_semisimple_restrict (G0 : GaloisRepAtSplitPlaces₂) (Q : StQ) (Bc : BaseChangePreservesAdmissible) (I : AutomorphicTensorProduct.In) (Cr : CrystallineSemisimplificationTwist) (ι : Ql l ≃+* ℂ) [NumberField k']
    [IsCMField k'] {d : ℕ} {t : G} {σ : k' ≃+* k'} {η : Hecke k} (c : CycExt k k' d t σ η) (hd : d.Prime)
    {π : Cusp k (Fin N)} {π' : Cusp k' (Fin N)} (h : Adm k E₀ π l) (a' : Adm k' E₁ π' l) (hN : 0 < N)
    (wbc : AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) {s : AutomorphicTensorProduct.Pl k} {s' : AutomorphicTensorProduct.Pl k'} (hs : ScAt π l s)
    (hs' : ScAt π' l s') (es : AutomorphicTensorProduct.und c.le s' = s) {r : Rep N (Ol l)} (ir : IsRep (Gal k) r)
    (ss : IsSemisimpleOn₂ (Gal k) (gen r)) (hU : U ι k π r) :
    IsRep (Gal k') r ∧ IsSemisimpleOn₂ (Gal k') (gen r) ∧ U ι k' π' r := by
  obtain ⟨un, -, -⟩ := Bc k E₀ N π l h
  obtain ⟨un', -, -⟩ := Bc k' E₁ N π' l a'
  obtain ⟨r', ir', ss', -, fr⟩ := G0 k' E₁ N π' l ι a'
  have U' := lemA G0 Q Bc I Cr ι π' a' ir' ss' fr
  have irk : IsRep (Gal k') r := ⟨fun a ha b hb => ir.1 a (Gal_anti c.le ha) b (Gal_anti c.le hb),
    ir.2.mono (Gal_anti c.le)⟩
  have ssk := GaloisRepresentationBasics.cliff N l k k' (gen r) inferInstance c.le (hom_gen ir.1) ss
  have T := tr_cmp I c hd h.unr a'.unr hN un un' wbc hs hs' es (ι := ι) irk ir'
    (fun P hP o _ sph hl => (hU P hP o sph).1 hl) (fun P hP o _ sph hl => (U' P hP o sph).1 hl)
  have X : Iso (Gal k') (gen r') (gen r) := iso_tr ir'.1 irk.1 ss' ssk fun g hg => (T g hg).symm
  refine ⟨irk, ssk, fun P hP o sph => ?_⟩
  obtain ⟨f1, f2⟩ := U' P hP o sph
  have hl : loc k' P ≤ Gal k' := inf_le_right
  exact ⟨fun a => frobeniusPolynomial_of_iso_of_decomposition_le le_rfl hP hl X (f1 a), fun a b => cris_tr Cr le_rfl hl irk ir' ssk T (f2 a b)⟩
end main
end UnitarySimilitudeShimura.FromSplitPrimes
end
end
