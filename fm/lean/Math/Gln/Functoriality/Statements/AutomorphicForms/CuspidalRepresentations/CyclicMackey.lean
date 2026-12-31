import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationStatements
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.BaseChangeInduction
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.SelfTwistInduced
import Gln.Functoriality.Statements.NumberFields.Places.Fibres
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.R.RepCyclicMackeyCriteria

theorem deg_one {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    (h : Function.Bijective (algebraMap A B)) (w : Pl B) : w.asIdeal.inertiaDeg (𝓞 A) = 1 := by
  have d := ((TransferCuspidality.extension_family_identities A B).deg w)
  have e : Module.finrank A B = 1 := by
    refine finrank_eq_one (1 : B) one_ne_zero fun x => ?_
    obtain ⟨c, rfl⟩ := h.2 x
    exact ⟨c, by simp [Algebra.smul_def]⟩
  omega

theorem under_mem {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    (w : Pl B) (x : 𝓞 A) : x ∈ (w.under (𝓞 A)).asIdeal ↔ algebraMap (𝓞 A) (𝓞 B) x ∈ w.asIdeal := Iff.rfl

theorem coe_map {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    (x : 𝓞 A) : ((algebraMap (𝓞 A) (𝓞 B) x : 𝓞 B) : B) = algebraMap A B (x : A) := rfl

theorem baseChangeSatake_of_bijective {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    (h : Function.Bijective (algebraMap A B)) (a : TransferCuspidality.Fam A) (w : Pl B) : TransferCuspidality.bc B a w = a (w.under (𝓞 A)) := by
  simp [TransferCuspidality.bc, deg_one h w]

end TransferCuspidality.R.RepCyclicMackeyCriteria
namespace TransferCuspidality.R
open RepCyclicMackeyCriteria

theorem cjb : BaseChangeAutEqConj := by
  intro F K _ _ _ _ _ σ b
  refine Filter.Eventually.of_forall fun w w' hw => ?_
  let alg : Algebra K K := (σ.toRingEquiv : K →+* K).toAlgebra
  have bij : Function.Bijective (@algebraMap K K _ _ alg) := σ.toRingEquiv.bijective
  rw [@baseChangeSatake_of_bijective K K _ _ _ _ alg bij b w]
  congr 1
  apply IsDedekindDomain.HeightOneSpectrum.ext
  apply Ideal.ext
  intro x
  rw [hw, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, @under_mem K K _ _ _ _ alg w x]
  have e : σ • x = @algebraMap (𝓞 K) (𝓞 K) _ _ (@inst_ringOfIntegersAlgebra K K _ _ alg) x := by
    apply RingOfIntegers.coe_injective
    rfl
  rw [e]

end TransferCuspidality.R
namespace TransferCuspidality.R.RepCyclicMackeyCriteria
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K] {rec : LocalCorrespondence.Rec}

theorem fix_iff (kit : TransferCuspidality.CuspidalityInputs) (r4 : SingleTransfersOver rec K) (hK : SolubleTowers.Admissible K) (σ : Gal(K/F)) {n : ℕ} {π : AutomorphicRepresentation.Rep K n}
    {b : TransferCuspidality.Fam K} (u : IsUnitaryCuspidal π) (p : Par π b) : FixedBy rec σ.toRingEquiv π ↔ TransferCuspidality.IsGaloisConjugate σ b b := by
  let alg : Algebra K K := (σ.toRingEquiv : K →+* K).toAlgebra
  have h := (@SingleTransfersOver.res rec K _ _ r4 K _ _ alg hK n π b u p).2.1 π b u p
  have c := cjb F K σ b
  have l2 := kit.l2 F K
  refine h.trans ?_
  constructor
  · intro e
    have c' := l2.inv _ _ _ c
    rw [inv_inv] at c'
    exact l2.isoL σ _ _ _ ((kit.l0 K).symm _ _ e) c'
  · intro h1
    exact (l2.uniq σ⁻¹ b b _ (l2.inv _ _ _ h1)).1 c

theorem predicate_iff_characterization (kit : TransferCuspidality.CuspidalityInputs) (r0K : SatakeFamilyBasicsOver K) (r4 : SingleTransfersOver rec F) (hK : SolubleTowers.Admissible K) {n : ℕ} {π : AutomorphicRepresentation.Rep F n}
    {a : TransferCuspidality.Fam F} {f : Form F} (u : IsUnitaryCuspidal π) (p : Par π a) (pf : TransferCuspidality.Par f a) :
    (∃ (m : ℕ) (σ : AutomorphicRepresentation.Rep K m), IsUnitaryCuspidal σ ∧ IsCuspidalAutomorphicInduction rec σ π) ↔ ∃ g : Form K, SolubleTowers.IsWeakAutomorphicInduction₂ g f := by
  constructor
  · rintro ⟨m, σ, uσ, h⟩
    obtain ⟨b, pb, _, _⟩ := r0K.ex m σ uσ
    obtain ⟨g, _, hg⟩ := r0K.form m σ uσ
    have e := ((r4.ind K hK m σ b uσ pb).2.1 n π a u p).1 h
    refine ⟨g, b, pb.mono fun w x => hg w _ x, ?_⟩
    filter_upwards [pf, e] with v x y
    rw [y] at x
    exact x
  · rintro ⟨g, hg⟩
    obtain ⟨b, pg, e⟩ := TransferCuspidality.SelfTwistInduction.exists_iso_induction_of_isAI kit f a pf g hg
    have cb : TransferCuspidality.IsCuspidalFamily b := ⟨g, pg⟩
    obtain ⟨m, _, kb⟩ := (kit.dec K).rankC b cb
    obtain ⟨σ, uσ, pb⟩ := r0K.up m b cb kb
    exact ⟨m, σ, uσ, ((r4.ind K hK m σ b uσ pb).2.1 n π a u p).2 e⟩

theorem exists_form_baseChange_iff_cuspidal (kit : TransferCuspidality.CuspidalityInputs) {a : TransferCuspidality.Fam F} {f : Form F} (pf : TransferCuspidality.Par f a) :
    (∃ g : Form K, SolubleTowers.IsWeakBaseChange f g) ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.bc K a) := by
  have up := (kit.l1 F K).up (fun v => Sat v f.φ (a v)) pf
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    filter_upwards [hg, up] with w h1 h3
    obtain ⟨a', h1, h2⟩ := h1
    have := (kit.ops F).2.1 f _ _ _ h1 h3
    subst this
    exact h2
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    filter_upwards [hg, up] with w h1 h3
    exact ⟨_, h3, h1⟩

theorem induced_iff_exists_selfTwist (kit : TransferCuspidality.CuspidalityInputs) (yc : TransferCuspidality.PrimeCyclicExtensions) (r0 : SatakeFamilyBasicsOver F) (r0K : SatakeFamilyBasicsOver K) (tw : TwistCriterion) (r4 : SingleTransfersOver rec F) (cr : TransferCuspidality.TransferCuspidalityCriteria)
    (hF : SolubleTowers.Admissible F) (hK : SolubleTowers.Admissible K) (hG : IsGalois F K) (hp : (Module.finrank F K).Prime)
    {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (u : IsUnitaryCuspidal π) : (∃ (m : ℕ) (σ : AutomorphicRepresentation.Rep K m), IsUnitaryCuspidal σ ∧ IsCuspidalAutomorphicInduction rec σ π) ↔
      ∃ (χ : AutomorphicRepresentation.Rep F 1) (o : AutomorphicRepresentation.Rep K 1), ¬ IsOne χ ∧ Twist π χ π ∧ IsCuspidalBaseChange₂ rec χ o ∧ IsOne o := by
  obtain ⟨a, p, ca, _⟩ := r0.ex n π u
  obtain ⟨f, _, hf⟩ := r0.form n π u
  have pf : TransferCuspidality.Par f a := p.mono fun v e => hf v _ e
  have res := r4.res K hK n π a u p
  have c1 := (((cr F K).1 a ca res.1).2 (TransferCuspidality.SelfTwistInduction.abel hG hp)).trans (RepBaseChangeInductionCriteria.baseChange_abelian_selfTwist_criterion kit r0 r0K tw r4 hK u p)
  obtain ⟨-, -, hCr, -⟩ := yc F K hF hG hp
  have hU : SolubleTowers.IsAlmostEverywhereUnramifiedForm f := pf.mono fun v hv => ⟨_, hv⟩
  have hb := exists_form_baseChange_iff_cuspidal (K := K) kit pf
  rw [predicate_iff_characterization kit r0K r4 hK u p pf]
  by_cases hc : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.bc K a)
  · have h1 := c1.1 hc
    rcases hCr.1 f hU with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
    · exact absurd (hb.2 hc) h2
  · have h1 : ∃ (χ : AutomorphicRepresentation.Rep F 1) (o : AutomorphicRepresentation.Rep K 1), ¬ IsOne χ ∧ Twist π χ π ∧ IsCuspidalBaseChange₂ rec χ o ∧ IsOne o :=
      by_contra fun h => hc (c1.2 h)
    rcases hCr.1 f hU with ⟨h2, _⟩ | ⟨h2, _⟩
    · exact absurd (hb.1 h2) hc
    · exact ⟨fun _ => h1, fun _ => h2⟩

theorem rank_tw (kit : TransferCuspidality.CuspidalityInputs) {a : TransferCuspidality.Fam K} {n : ℕ} (c : Pl K → ℂ) (h : TransferCuspidality.Rank a n) : TransferCuspidality.Rank (TransferCuspidality.tw c a) n := by
  have r := (kit.l0 K).rank_tensorSatake _ _ 1 n ((kit.l0 K).rankS c) h
  rw [one_mul, ← (kit.l0 K).twE] at r
  exact r

theorem cuspidal_tensor_iff_twist_not_fixed (kit : TransferCuspidality.CuspidalityInputs) (r0 : SatakeFamilyBasicsOver F) (r0K : SatakeFamilyBasicsOver K) (tw : TwistCriterion) (r4 : SingleTransfersOver rec F) (r4K : SingleTransfersOver rec K) (td : TransferCuspidality.DihedralTensorCuspCriterion)
    (hF : SolubleTowers.Admissible F) (hK : SolubleTowers.Admissible K) (h2 : Module.finrank F K = 2) {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (u : IsUnitaryCuspidal π)
    (σ : Gal(K/F)) (hσ : σ ≠ 1) (μ : AutomorphicRepresentation.Rep K 1) (π' : AutomorphicRepresentation.Rep F 2) (uμ : IsUnitaryCuspidal μ) (hI : IsCuspidalAutomorphicInduction rec μ π') :
    (∃ P, IsCuspidalTensorProduct rec π π' P) ↔ ∃ B T : AutomorphicRepresentation.Rep K n, IsCuspidalBaseChange₂ rec π B ∧ IsUnitaryCuspidal T ∧ Twist B μ T ∧
      ¬ FixedBy rec σ.toRingEquiv T := by
  obtain ⟨a, p, ca, ka⟩ := r0.ex n π u
  obtain ⟨c0, p0, cc0, k0⟩ := r0K.ex 1 μ uμ
  obtain ⟨m, hm, e0⟩ := (kit.dec K).rank1 c0 ((kit.dec K).ofCusp _ cc0) k0
  have pm : Par μ (TransferCuspidality.sing m) := (r0K.uniq 1 μ c0 _ uμ p0).2 e0
  have u' : IsUnitaryCuspidal π' := by
    obtain ⟨ψ, _, h, _⟩ := hI
    exact h
  obtain ⟨a', p', _, _⟩ := r0.ex 2 π' u'
  have ei := ((r4.ind K hK 1 μ _ uμ pm).2.1 2 π' a' u' p').1 hI
  have pi' : Par π' (TransferCuspidality.automorphicInductionSatake F (TransferCuspidality.sing m)) := (r0.uniq 2 π' a' _ u' p').2 ei
  have t1 := ((r4.ten n 2 π π' a _ u u' p pi').2 (Or.inr (Or.inl (by norm_num)))).2.1
  have t2 := td F K hF h2 σ hσ a m ca hm
  have res := r4.res K hK n π a u p
  refine t1.trans (Iff.trans t2 ?_)
  constructor
  · rintro ⟨cb, nc⟩
    obtain ⟨B, hB⟩ := res.2.2.1.2 cb
    have uB : IsUnitaryCuspidal B := by
      obtain ⟨ψ, _, h, _⟩ := hB
      exact h
    obtain ⟨β, pβ, _, _⟩ := r0K.ex n B uB
    have pB : Par B (TransferCuspidality.bc K a) := (r0K.uniq n B β _ uB pβ).2 ((res.2.1 B β uB pβ).1 hB)
    have ct := SelfTwistInduction.cuspTw kit _ cb m hm
    obtain ⟨T, uT, pT⟩ := r0K.up n _ ct (rank_tw kit m ((kit.l1 F K).rank_baseChangeSatake a n ka))
    exact ⟨B, T, hB, uT, (tw K n B T μ _ _ m uB uT uμ pB pT pm).2 ((kit.l0 K).refl _),
      fun h => nc ((fix_iff kit r4K hK σ uT pT).1 h)⟩
  · rintro ⟨B, T, hB, uT, hT, nf⟩
    have uB : IsUnitaryCuspidal B := by
      obtain ⟨ψ, _, h, _⟩ := hB
      exact h
    obtain ⟨β, pβ, _, _⟩ := r0K.ex n B uB
    have pB : Par B (TransferCuspidality.bc K a) := (r0K.uniq n B β _ uB pβ).2 ((res.2.1 B β uB pβ).1 hB)
    obtain ⟨t, pt, _, _⟩ := r0K.ex n T uT
    have et := (tw K n B T μ _ t m uB uT uμ pB pt pm).1 hT
    have pT : Par T (TransferCuspidality.tw m (TransferCuspidality.bc K a)) := (r0K.uniq n T t _ uT pt).2 et
    exact ⟨res.2.2.1.1 ⟨B, hB⟩, fun h => nf ((fix_iff kit r4K hK σ uT pT).2 h)⟩

theorem member_V {M : Type} [Field M] [NumberField M] {l n : ℕ} {D D' : AutomorphicRepresentation.Rep M l} {ψ : AutomorphicRepresentation.Fam M n} (e : D'.V = D.V)
    (h : Member rec D ψ) : Member rec D' ψ := by
  obtain ⟨r, m, τ, hi, i, hs, hv⟩ := h
  exact ⟨r, m, τ, hi, i, hs, hv.trans e.symm⟩

theorem mackey_induction_criterion {a0 ε} (hL : LocalCorrespondence.IsLocalLanglandsData a0 ε rec) (kit : TransferCuspidality.CuspidalityInputs) (R3 : UnitarySumMembersCuspidality) {M : Type} [Field M] [NumberField M]
    (r0M : SatakeFamilyBasicsOver M) (r2 : TransferEigenvaluesOver rec K) (hM : SolubleTowers.Admissible M) (A₁ A₂ : Algebra K M) {n : ℕ} {π : AutomorphicRepresentation.Rep K n} {b : TransferCuspidality.Fam K}
    (u : IsUnitaryCuspidal π) (p : Par π b) :
    TransferCuspidality.NoCommonConstituent (@TransferCuspidality.bc K _ _ M _ _ A₁ b) (@TransferCuspidality.bc K _ _ M _ _ A₂ b) ↔ ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep M l) (ψ ψ' : AutomorphicRepresentation.Fam M n),
      @ResOf K _ _ n rec M _ _ A₁ π ψ ∧ @ResOf K _ _ n rec M _ _ A₂ π ψ' ∧ Member rec D ψ ∧ Member rec D ψ' := by
  have e1 := @TransferEigenvaluesOver.res rec K _ _ r2 M _ _ A₁ hM n π b u p
  have e2 := @TransferEigenvaluesOver.res rec K _ _ r2 M _ _ A₂ hM n π b u p
  have h3 := R3 a0 ε rec hL M
  constructor
  · rintro h ⟨l, D, ψ, ψ', s1, s2, m1, m2⟩
    have us1 : USum rec ψ := by
      obtain ⟨r, m, τ, hi, _⟩ := m1
      exact ⟨r, m, τ, hi⟩
    have us2 : USum rec ψ' := by
      obtain ⟨r, m, τ, hi, _⟩ := m2
      exact ⟨r, m, τ, hi⟩
    have q1 := h3 n ψ _ us1 (e1.2 ψ s1)
    have q2 := h3 n ψ' _ us2 (e2.2 ψ' s2)
    obtain ⟨D', uD, hv, m1'⟩ := q1.2.2.2.1 l D m1
    have m2' : Member rec D' ψ' := member_V hv m2
    obtain ⟨d, pd, _, _⟩ := r0M.ex l D' uD
    exact h ⟨d, (q1.2.2.1 l D' d uD pd).1 m1', (q2.2.2.1 l D' d uD pd).1 m2'⟩
  · rintro h ⟨d, o1, o2⟩
    obtain ⟨l, _, kd⟩ := (kit.dec M).rankC d o1.1
    obtain ⟨D, uD, pd⟩ := r0M.up l d o1.1 kd
    obtain ⟨ψ, s1, us1⟩ := e1.1
    obtain ⟨ψ', s2, us2⟩ := e2.1
    have q1 := h3 n ψ _ us1 (e1.2 ψ s1)
    have q2 := h3 n ψ' _ us2 (e2.2 ψ' s2)
    exact h ⟨l, D, ψ, ψ', s1, s2, (q1.2.2.1 l D d uD pd).2 o1, (q2.2.2.1 l D d uD pd).2 o2⟩

end TransferCuspidality.R.RepCyclicMackeyCriteria
namespace TransferCuspidality.R
open RepCyclicMackeyCriteria

theorem eCyc : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdjunctionInExtensions → TransferCuspidality.PrimeCyclicExtensions → TransferCuspidality.CompositeAdmissible₂ → SatakeFamilyBasics → TwistCriterion → ParameterFamilyComparison → TransferEigenvalues → UnitarySumMembersCuspidality → SingleTransfers → BaseChangeAutEqConj → TransferCuspidality.TransferCuspidalityCriteria → TransferCuspidality.DihedralTensorCuspCriterion →
    TransferCuspidality.MackeyAdm → CyclicMackeyCriteriaForAll := by
  intro kit _ yc aj r0 tw _ r2 r3 r4 _ cr td ma a0 ε rec hL F _ _ hF K _ _ _ hK
  have h4 := r4 a0 ε rec hL F hF
  have h4K := r4 a0 ε rec hL K hK
  have h2K := r2 a0 ε rec hL K hK
  refine ⟨fun hG hp n π u => ⟨induced_iff_exists_selfTwist kit yc (r0 F) (r0 K) tw h4 cr hF hK hG hp π u, fun h2 σ hσ μ π' uμ hI =>
    cuspidal_tensor_iff_twist_not_fixed kit (r0 F) (r0 K) tw h4 h4K td hF hK h2 π u σ hσ μ π' uμ hI⟩, fun n π u => ?_⟩
  obtain ⟨b, p, cb, _⟩ := (r0 K).ex n π u
  have ind := h4.ind K hK n π b u p
  refine ⟨fun hG => ?_, ?_⟩
  · refine ind.2.2.trans ((((cr F K).2 b cb ind.1).2 hG).trans ?_)
    exact forall₂_congr fun σ _ => not_congr (fix_iff kit h4K hK σ u p).symm
  · refine ind.2.2.trans ((ma F K ⟨hF, hK⟩ b cb).trans ?_)
    constructor
    · intro h M _ _ _ i j hij hs
      exact (mackey_induction_criterion hL kit r3 (r0 M) h2K (aj F K hK M i j hs) _ _ u p).1 (h M i j hij hs)
    · intro h M _ _ _ i j hij hs
      exact (mackey_induction_criterion hL kit r3 (r0 M) h2K (aj F K hK M i j hs) _ _ u p).2 (h M i j hij hs)

end TransferCuspidality.R
