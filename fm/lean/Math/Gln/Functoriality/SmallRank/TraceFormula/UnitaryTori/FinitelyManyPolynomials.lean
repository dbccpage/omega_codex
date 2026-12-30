import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.AdelicCentraliser
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CharacteristicPolynomial
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.CocompactTorusFiniteness
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationProperness.Reduction
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.EllipticCentraliserCocompact
section
open scoped NumberField Topology TensorProduct
open Matrix Polynomial NumberField
open AutomorphicRepresentationsGL (FiniteAdeles₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Fn
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem one_tmul_algebraMap₂ (a : E) : (1 : FiniteAdeles₄ E) ⊗ₜ[E] algebraMap E 𝔅 a = (algebraMap E (FiniteAdeles₄ E) a) • (1 : FiniteAdelicAlgebra E 𝔅) := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, Algebra.TensorProduct.one_def,
    Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
theorem fin_poly (hN : 0 < N) (S : SoftAt A) (e : FiniteAdelicUnits₃ E 𝔅 ≃ₜ* GL (Fin N) (FiniteAdeles₄ E)) (α : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E)
    (rat_e : ∀ b : 𝔅ˣ, (e (rat b)).val = (α b.val).map (algebraMap E (FiniteAdeles₄ E))) {Q : Set (FiniteAdelicUnits₃ E 𝔅)} (hQ : IsCompact Q) :
    {p : E[X] | ∃ γ : 𝔅ˣ, minpoly E γ.val = p ∧ p.natDegree = N ∧ A.EllI γ ∧ ∃ x, x⁻¹ * rat γ * x ∈ Q}.Finite := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, hfin⟩ := S
  have : IsModuleTopology (FiniteAdeles₄ E) (FiniteAdelicAlgebra E 𝔅) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousSMul (FiniteAdeles₄ E) (FiniteAdelicAlgebra E 𝔅)
  have := A.simple
  let Y : ℕ → Set (FiniteAdeles₄ E) := fun j => (fun g : GL (Fin N) (FiniteAdeles₄ E) => g.val.charpoly.coeff j) '' (e '' Q)
  have hY : ∀ j, IsCompact (Y j) := fun j => (hQ.image e.continuous).image (SimpleTraceFormula.AdelicGroupAwayFromS.cont_coeffG j)
  let c : ℝ := 2 ^ N
  let C : ℕ → Set E := fun j => {a | algebraMap E (FiniteAdeles₄ E) a ∈ Y j ∧ ∀ i, ‖A.φ i a‖ ≤ c}
  have hC : ∀ j, (C j).Finite := fun j => by
    have h1 := hfin ((fun a : FiniteAdeles₄ E => a • (1 : FiniteAdelicAlgebra E 𝔅)) '' Y j) c
      ((hY j).image (by fun_prop))
    refine (h1.preimage (f := algebraMap E 𝔅) (algebraMap E 𝔅).injective.injOn).subset fun a ha => ?_
    refine ⟨by rw [one_tmul_algebraMap₂]; exact ⟨_, ha.1, rfl⟩, fun i x y => ?_⟩
    rw [A.scal]
    by_cases h : x = y
    · simpa [h] using ha.2 i
    · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h, norm_zero]; positivity
  let φ : E[X] → Fin (N + 1) → E := fun p i => p.coeff i
  have inj : Set.InjOn φ {p | p.natDegree ≤ N} := fun p hp q hq e => Polynomial.ext fun j => by
    by_cases hj : j ≤ N
    · exact congrFun e ⟨j, Nat.lt_succ_of_le hj⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (not_le.1 hj)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (not_le.1 hj))]
  let s := {p : E[X] | p.natDegree ≤ N ∧ ∀ i : Fin (N + 1), p.coeff i ∈ C i}
  have hs : s.Finite := Set.Finite.of_finite_image ((Set.Finite.pi (t := fun i : Fin (N + 1) => C i)
    fun i => hC i).subset (by rintro _ ⟨p, hp, rfl⟩ i -; exact hp.2 i)) (inj.mono fun p hp => hp.1)
  refine hs.subset ?_
  rintro p ⟨γ, rfl, hd, hE, x, hx⟩
  refine ⟨hd.le, fun j => ⟨⟨_, ⟨_, hx, rfl⟩, ?_⟩, fun i => ?_⟩⟩
  · have e1 : (α γ.val).charpoly = minpoly E γ.val := by
      have : minpoly E (α γ.val) = minpoly E γ.val := minpoly.algEquiv_eq α γ.val
      rw [charpoly_eq_minpoly_of_natDegree (this ▸ hd), this]
    show (e (x⁻¹ * rat γ * x)).val.charpoly.coeff j = _
    rw [map_mul, map_mul, map_inv, SimpleTraceFormula.AdelicGroupAwayFromS.charpoly_conj_gl_commRing, rat_e, charpoly_map, e1, coeff_map]
  · have h1 := UnitaryBaseChange.UnitaryGeometricSide.charpoly_psi A hN i γ.val hd
    have h2 := coeff_le_of_roots_le (p := minpoly E γ.val) (f := A.φ i) (B := 1) j
      (minpoly.monic (Algebra.IsIntegral.isIntegral _)) (IsAlgClosed.splits _) fun z hz => by
        rw [← h1] at hz
        exact (hE i z (isRoot_of_mem_roots hz)).le
    rw [coeff_map, one_pow, one_mul] at h2
    refine h2.trans ?_
    rw [hd]
    show ((N.choose (j : ℕ) : ℕ) : ℝ) ≤ 2 ^ N
    exact_mod_cast Nat.choose_le_two_pow N (j : ℕ)
end UnitaryBaseChange.Fn
end
end
section
open scoped NumberField Topology TensorProduct
open Matrix Polynomial NumberField
open AutomorphicRepresentationsGL (FiniteAdeles₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Fn
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
section
variable (e : FiniteAdelicUnits₃ E 𝔅 ≃ₜ* GL (Fin N) (FiniteAdeles₄ E)) (α : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E)
  (rat_e : ∀ b : 𝔅ˣ, (e (rat b)).val = (α b.val).map (algebraMap E (FiniteAdeles₄ E)))
def βm (α : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) : 𝔅ˣ ≃* GL (Fin N) E := Units.mapEquiv α.toMulEquiv
theorem mp_β (γ : 𝔅ˣ) : minpoly E (βm α γ).val = minpoly E γ.val := minpoly.algEquiv_eq α γ.val
include α in
theorem conj_B (hN : 0 < N) {γ γ₀ : 𝔅ˣ} (h₀ : IsRegularSemisimpleUnit (E := E) N γ₀) (h : minpoly E γ.val = minpoly E γ₀.val) :
    ∃ b, γ = b⁻¹ * γ₀ * b := by
  have e0 := mp_β α γ₀
  have e1 := mp_β α γ
  have c0 : (βm α γ₀).val.charpoly = minpoly E γ₀.val := by rw [charpoly_eq_minpoly_of_natDegree (e0 ▸ h₀.2), e0]
  have c1 : (βm α γ).val.charpoly = minpoly E γ₀.val := by rw [charpoly_eq_minpoly_of_natDegree (e1 ▸ h ▸ h₀.2), e1, h]
  obtain ⟨c, hc⟩ := isConj_iff.1 (SimpleTraceFormula.EllipticCentraliserCocompact.isConj' hN (g := βm α γ₀) (g' := βm α γ) (c0 ▸ h₀.1) (c1.trans c0.symm))
  refine ⟨(βm α).symm c⁻¹, (βm α).injective ?_⟩
  rw [← hc]; simp
include rat_e in
theorem dat_rat (h0 : SimpleTraceFormula.AdelicGroupProperties) (hN : 0 < N) {γ : 𝔅ˣ} (hr : IsRegularSemisimpleUnit (E := E) N γ) : Dat (rat (E := E) (𝔅 := 𝔅)) γ := by
  refine Dat.map (r' := rf E (Fin N)) e (βm α) (fun b => Units.ext (rat_e b)) ?_
  set g := βm α γ
  have eg : minpoly E g.val = minpoly E γ.val := mp_β α γ
  have sep : (minpoly E g.val).Separable := eg ▸ hr.1
  have deg : (minpoly E g.val).natDegree = N := eg ▸ hr.2
  have cpg : g.val.charpoly = minpoly E g.val := charpoly_eq_minpoly_of_natDegree deg
  have hev : g.val.charpoly.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    intro h
    have h1 := det_eq_sign_charpoly_coeff g.val
    rw [h, mul_zero] at h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero h1
  have A1 := SimpleTraceFormula.ap1 h0 SimpleTraceFormula.conjugationProperFinitePlace_holds E N hN ∅ g.val.charpoly ⟨rf E (Fin N) g, SimpleTraceFormula.EllipticCentraliserCocompact.mem_GS_empty _⟩ (cpg ▸ sep) hev (fun w _ => by
    have : (SimpleTraceFormula.cp w (rf E (Fin N) g)).val = g.val.map (algebraMap E (AdelicSymplecticBasics.Fv E w)) := by ext i j; rfl
    rw [this, charpoly_map])
  refine ⟨rationalToFiniteAdelic_injective, fun x y hx hy => ?_,
    cc_all (fun n => h0 E n) N g.val.charpoly (charpoly_monic _) (cpg ▸ sep) hev (by simp) hN g rfl,
    ⟨GLIntegralAdeles E N, isOpen_glIntegralAdeles, fg_O hN g sep deg⟩⟩
  exact congrArg Subtype.val (A1.2.2.1 ⟨x, SimpleTraceFormula.EllipticCentraliserCocompact.mem_GS_empty _⟩ (Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext hx.eq))
    ⟨y, SimpleTraceFormula.EllipticCentraliserCocompact.mem_GS_empty _⟩ (Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext hy.eq)))
theorem nrm_conj {G : Type} [Group G] [StarMul G] (x d : G) :
    (star (star x * d * x))⁻¹ * (star x * d * x) = x⁻¹ * ((star d)⁻¹ * d) * x := by
  simp only [star_mul, star_star]; group
include rat_e in
theorem fin_of (A : Arc (E := E) 𝔅 N) (h0 : SimpleTraceFormula.AdelicGroupProperties) (hN : 0 < N) (S : SoftAt A)
    (hz : ConjugationProperness.ConjugationProperModCentralizer (E := E) (𝔅 := 𝔅) (N := N)) : FinAt A := by
  have S' := S
  obtain ⟨-, hs, hLG, -⟩ := S'
  have hsH : Continuous (star : FiniteAdelicUnits₃ E 𝔅 → FiniteAdelicUnits₃ E 𝔅) :=
    Units.continuous_iff.2 ⟨hs.comp Units.continuous_val, hs.comp Units.continuous_coe_inv⟩
  have hrs : ∀ b : 𝔅ˣ, rat (E := E) (star b) = star (rat b) := ConjugationProperness.rat_star
  have hrn : ∀ δ : 𝔅ˣ, rat (E := E) (twistedNorm₂ δ) = (star (rat δ))⁻¹ * rat δ := fun δ => by
    rw [twistedNorm₂, map_mul, map_inv, hrs]
  constructor
  · intro Q hQ
    have hP := fin_poly A hN S e α rat_e (hQ.image (f := fun y : FiniteAdelicUnits₃ E 𝔅 => (star y)⁻¹ * y) (hsH.inv.mul continuous_id))
    let T : E[X] → Set (Quotient (twS 𝔅)) := fun p => {q | IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ q.out) ∧ A.EllI (twistedNorm₂ q.out) ∧
      (∃ x, star x * rat q.out * x ∈ Q) ∧ minpoly E (twistedNorm₂ q.out).val = p}
    refine (hP.biUnion (t := T) fun p _ => ?_).subset fun q hq => ?_
    · by_cases hne : (T p).Nonempty
      swap
      · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.finite_empty
      obtain ⟨q₀, hq₀⟩ := hne
      obtain ⟨F, hF, hmain⟩ := tw hrs hsH (dat_rat e α rat_e h0 hN hq₀.1) (hz _ hq₀.1) rfl hQ
      refine (hF.image (Quotient.mk (twS 𝔅))).subset fun q hq => ?_
      obtain ⟨b, hb⟩ := conj_B α hN hq₀.1 (hq.2.2.2.trans hq₀.2.2.2.symm)
      have hb' : (star q.out)⁻¹ * q.out = b⁻¹ * twistedNorm₂ q₀.out * b := hb
      have n1 : (star (star b⁻¹ * q.out * b⁻¹))⁻¹ * (star b⁻¹ * q.out * b⁻¹) = twistedNorm₂ q₀.out := by
        calc _ = b * ((star q.out)⁻¹ * q.out) * b⁻¹ := by simp only [star_mul, star_star, star_inv]; group
          _ = _ := by rw [hb']; group
      obtain ⟨x, hx⟩ := hq.2.2.1
      have n2 : star (rat b * x) * rat (star b⁻¹ * q.out * b⁻¹) * (rat b * x) = star x * rat q.out * x := by
        simp only [map_mul, map_inv, hrs, star_mul, star_inv]; group
      obtain ⟨f, hf, c, hc⟩ := hmain _ n1 ⟨rat b * x, n2 ▸ hx⟩
      have e1 : q.out = star (c * b) * f * (c * b) := by
        calc q.out = star b * (star b⁻¹ * q.out * b⁻¹) * b := by simp only [star_inv]; group
          _ = _ := by rw [hc, star_mul]; group
      exact ⟨f, hf, (Quotient.sound (s := twS 𝔅) (a := f) (b := q.out)
        (⟨c * b, e1⟩ : ∃ b, q.out = star b * f * b)).trans (Quotient.out_eq q)⟩
    · obtain ⟨hr, he, ⟨x, hx⟩⟩ := hq
      refine Set.mem_biUnion ⟨twistedNorm₂ q.out, rfl, hr.2, he, x, ⟨_, hx, ?_⟩⟩ ⟨hr, he, ⟨x, hx⟩, rfl⟩
      show (star (star x * rat q.out * x))⁻¹ * (star x * rat q.out * x) = _
      rw [nrm_conj, hrn]
  · intro Q hQ
    have hQ₁ : IsCompact (Subtype.val '' Q : Set (FiniteAdelicUnits₃ E 𝔅)) := hQ.image continuous_subtype_val
    have hP := fin_poly A hN S e α rat_e hQ₁
    let T : E[X] → Set (ConjClasses (UnitarySubgroupOfUnits 𝔅)) := fun p => {q | IsRegularSemisimpleUnit (E := E) N q.out.1 ∧ A.EllI q.out.1 ∧
      (∃ x, x⁻¹ * rationalUnitaryInclusion q.out * x ∈ Q) ∧ minpoly E q.out.1.val = p}
    refine (hP.biUnion (t := T) fun p _ => ?_).subset fun q hq => ?_
    · by_cases hne : (T p).Nonempty
      swap
      · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.finite_empty
      obtain ⟨q₀, hq₀⟩ := hne
      have hb₀ : star q₀.out.1 * q₀.out.1 = 1 := q₀.out.2
      obtain ⟨F, hF, hmain⟩ := un hrs hsH (dat_rat e α rat_e h0 hN hq₀.1) (hz _ hq₀.1) hb₀ hQ₁
      have key : ∀ q ∈ T p, ∃ f ∈ F, ∃ g, g⁻¹ * q₀.out.1 * g = q.out.1 ∧ g * star g = f := fun q hq => by
        obtain ⟨g, hg⟩ := conj_B α hN hq₀.1 (hq.2.2.2.trans hq₀.2.2.2.symm)
        obtain ⟨x, hx⟩ := hq.2.2.1
        have h1 : star (g⁻¹ * q₀.out.1 * g) * (g⁻¹ * q₀.out.1 * g) = 1 := by rw [← hg]; exact q.out.2
        obtain ⟨f, hf, g', e1, e2⟩ := hmain g h1 ⟨x.1, x.2, by rw [← hg]; exact ⟨_, hx, rfl⟩⟩
        exact ⟨f, hf, g', e1.trans hg.symm, e2⟩
      choose! φ hφ1 hφ2 using key
      refine Set.Finite.of_injOn (f := φ) (fun q hq => hφ1 q hq) (fun q hq q' hq' ef => ?_) hF
      obtain ⟨g, g1, g2⟩ := hφ2 q hq
      obtain ⟨g', g1', g2'⟩ := hφ2 q' hq'
      have hw : (g⁻¹ * g') * star (g⁻¹ * g') = 1 := by
        simp only [star_mul, star_inv]
        calc _ = g⁻¹ * (g' * star g') * (star g)⁻¹ := by group
          _ = _ := by rw [g2', ← ef, ← g2]; group
      have hw' : star (g⁻¹ * g') * (g⁻¹ * g') = 1 := by
        have := eq_inv_of_mul_eq_one_right hw
        rw [this, inv_mul_cancel]
      have hc : IsConj q.out q'.out := by
        refine isConj_iff.2 ⟨⟨_, inv_mem (show g⁻¹ * g' ∈ UnitarySubgroupOfUnits 𝔅 from hw')⟩, Subtype.ext ?_⟩
        show (g⁻¹ * g')⁻¹ * q.out.1 * (g⁻¹ * g')⁻¹⁻¹ = q'.out.1
        rw [← g1, ← g1']; group
      exact (Quotient.out_eq q).symm.trans ((Quotient.sound hc).trans (Quotient.out_eq q'))
    · obtain ⟨hr, he, ⟨x, hx⟩⟩ := hq
      exact Set.mem_biUnion ⟨q.out.1, rfl, hr.2, he, x.1, ⟨_, hx, rfl⟩⟩ ⟨hr, he, ⟨x, hx⟩, rfl⟩
end
theorem matrixEllipticClassesFinite_of_centralizerProper (hc : ConjugationProperness.MatrixCentralizerProper) : ConjugationProperness.MatrixEllipticClassesFinite := fun h0 hS E _ _ _ n 𝔅 _ _ _ _ _ A Z hU hn ⟨M⟩ =>
  fin_of M.e M.α M.rat_e A h0 (by omega) (hS E 𝔅 (2 * n + 1) A (by omega)) (hc h0 hS E n 𝔅 A Z hU hn ⟨M⟩)
end UnitaryBaseChange.Fn
end
end
