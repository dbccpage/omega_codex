import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.RepBaseChangeInductionCriteria
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]

theorem par_cusp (kit : TransferCuspidality.CuspidalityInputs) (r0 : SatakeFamilyBasicsOver F) {n : ℕ} {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (u : IsUnitaryCuspidal π) (p : Par π a) :
    TransferCuspidality.IsCuspidalFamily a ∧ TransferCuspidality.Rank a n := by
  obtain ⟨a0, p0, c0, k0⟩ := r0.ex n π u
  have e := (r0.uniq n π a0 a u p0).1 p
  exact ⟨(kit.dec F).isoC _ _ e c0, (kit.l0 F).rankI _ _ n e k0⟩

theorem cusp_triv (kit : TransferCuspidality.CuspidalityInputs) : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.triv : TransferCuspidality.Fam F) := (kit.ops F).1

theorem rank_triv (kit : TransferCuspidality.CuspidalityInputs) : TransferCuspidality.Rank (TransferCuspidality.triv : TransferCuspidality.Fam F) 1 := by
  have h := (kit.l0 F).rankS fun _ => 1
  rwa [(kit.l0 F).sing1] at h

theorem tempered_zeta₂ (kit : TransferCuspidality.CuspidalityInputs) : TransferCuspidality.IsTemperedFamily₂ (TransferCuspidality.zeta F K) := Filter.Eventually.of_forall fun v z hz => by
  have h := (kit.l1 F K).zetaR v z hz
  have e : ‖z‖ ^ (Module.finrank F K).factorial = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_pos _).ne').1 e

theorem tempered_of_occ_zeta (kit : TransferCuspidality.CuspidalityInputs) {d : TransferCuspidality.Fam F} (h : TransferCuspidality.IsCuspidalConstituent d (TransferCuspidality.zeta F K)) : TransferCuspidality.IsTemperedFamily₂ d := by
  obtain ⟨_, r, _, e⟩ := h
  exact (((kit.l0 F).tempered_add_iff d r).1 ((kit.l0 F).tempered_of_iso₃ _ _ e (tempered_zeta₂ kit))).1

theorem constituent_zeta_iff_triv_constituent_baseChange (kit : TransferCuspidality.CuspidalityInputs) (adj : TransferCuspidality.AdjunctionInExtensions) {d : TransferCuspidality.Fam F} (cd : TransferCuspidality.IsCuspidalFamily d) (az : TransferCuspidality.Aut (TransferCuspidality.zeta F K))
    (ab : TransferCuspidality.Aut (TransferCuspidality.bc K d)) : TransferCuspidality.IsCuspidalConstituent d (TransferCuspidality.zeta F K) ↔ TransferCuspidality.IsCuspidalConstituent TransferCuspidality.triv (TransferCuspidality.bc K d) := by
  have ct : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.triv : TransferCuspidality.Fam K) := cusp_triv kit
  have at1 : TransferCuspidality.Aut (TransferCuspidality.triv : TransferCuspidality.Fam K) := (kit.dec K).ofCusp _ ct
  have l := ((adj F K).left d TransferCuspidality.triv at1 ab).2
  have s := (kit.pr K).symm _ _ ab at1
  rw [(kit.pr F).occ d _ cd az, (kit.pr K).occ _ _ ct ab, (kit.l1 F K).zetaE, l, s]

theorem baseChange_fixing_constituent_criterion {rec : LocalCorrespondence.Rec} (kit : TransferCuspidality.CuspidalityInputs) (adj : TransferCuspidality.AdjunctionInExtensions) (r0 : SatakeFamilyBasicsOver F) (r4 : SingleTransfersOver rec F) (hK : SolubleTowers.Admissible K)
    (az : TransferCuspidality.Aut (TransferCuspidality.zeta F K)) {n : ℕ} {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (u : IsUnitaryCuspidal π) (p : Par π a) :
    (∀ d, TransferCuspidality.IsCuspidalConstituent d (TransferCuspidality.zeta F K) → ¬ TransferCuspidality.Iso d (fun _ => {1}) → ¬ TransferCuspidality.IsCuspidalConstituent a (TransferCuspidality.tensorSatake a d)) ↔
      ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep F l) (ψ : AutomorphicRepresentation.Fam K l) (o : AutomorphicRepresentation.Rep K 1), IsUnitaryCuspidal D ∧ ¬ IsOne D ∧ Fixes rec D π ∧
        ResOf rec D ψ ∧ IsOne o ∧ Member rec o ψ := by
  constructor
  · rintro h ⟨l, D, ψ, o, uD, nD, fx, rs, oo, mm⟩
    obtain ⟨d, pd, cd, _⟩ := r0.ex l D uD
    have res := r4.res K hK l D d uD pd
    have oz := (constituent_zeta_iff_triv_constituent_baseChange kit adj cd az res.1).2 (res.2.2.2.1 ⟨ψ, o, rs, oo, mm⟩)
    exact h d oz (fun e => nD ((r0.one l D d uD pd).2 e)) ((r4.ten n l π D a d u uD p pd).1 fx).2
  · intro h d oz nd oa
    obtain ⟨l, _, kd⟩ := (kit.dec F).rankC d oz.1
    obtain ⟨D, uD, pd⟩ := r0.up l d oz.1 kd
    have res := r4.res K hK l D d uD pd
    obtain ⟨ψ, o, rs, oo, mm⟩ := res.2.2.2.2 ((constituent_zeta_iff_triv_constituent_baseChange kit adj oz.1 az res.1).1 oz)
    have tD : D.RepTemperedAlmostEverywhere := (r0.temp l D d uD pd).2 (tempered_of_occ_zeta kit oz)
    have fx := (((r4.ten n l π D a d u uD p pd).2 (Or.inr (Or.inr (Or.inr tD)))).2.2).2 oa
    exact h ⟨l, D, ψ, o, uD, fun e => nd ((r0.one l D d uD pd).1 e), fx, rs, oo, mm⟩

theorem baseChange_abelian_selfTwist_criterion {rec : LocalCorrespondence.Rec} (kit : TransferCuspidality.CuspidalityInputs) (r0 : SatakeFamilyBasicsOver F) (r0K : SatakeFamilyBasicsOver K) (tw : TwistCriterion) (r4 : SingleTransfersOver rec F) (hK : SolubleTowers.Admissible K)
    {n : ℕ} {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (u : IsUnitaryCuspidal π) (p : Par π a) :
    (¬ ∃ c, TransferCuspidality.IsNontrivialHeckeCharacter c ∧ TransferCuspidality.Iso (TransferCuspidality.bc K fun v => {c v}) (fun _ => {1}) ∧ TransferCuspidality.Iso (TransferCuspidality.tw c a) a) ↔
      ¬ ∃ (χ : AutomorphicRepresentation.Rep F 1) (o : AutomorphicRepresentation.Rep K 1), ¬ IsOne χ ∧ Twist π χ π ∧ IsCuspidalBaseChange₂ rec χ o ∧ IsOne o := by
  constructor
  · rintro h ⟨χ, o, nχ, t, b, oo⟩
    have uχ : IsUnitaryCuspidal χ := t.1
    obtain ⟨c0, p0, cc0, k0⟩ := r0.ex 1 χ uχ
    obtain ⟨c, hc, e⟩ := (kit.dec F).rank1 c0 ((kit.dec F).ofCusp _ cc0) k0
    have pc : Par χ (TransferCuspidality.sing c) := (r0.uniq 1 χ c0 _ uχ p0).2 e
    have nt : TransferCuspidality.IsNontrivialHeckeCharacter c := ⟨hc, fun h1 => nχ ((r0.one 1 χ _ uχ pc).2 (h1.mono fun v e => by simp [TransferCuspidality.sing, TransferCuspidality.triv, e]))⟩
    have i1 : TransferCuspidality.Iso a (TransferCuspidality.tw c a) := (tw F n π π χ a a c u u uχ p p pc).1 t
    obtain ⟨ψ, _, uo, _⟩ := id b
    obtain ⟨po, ppo, _, _⟩ := r0K.ex 1 o uo
    have res := r4.res K hK 1 χ (TransferCuspidality.sing c) uχ pc
    have e1 := (res.2.1 o po uo ppo).1 b
    have e2 := (r0K.one 1 o po uo ppo).1 oo
    exact h ⟨c, nt, (kit.l0 K).trans _ _ _ ((kit.l0 K).symm _ _ e1) e2, (kit.l0 F).symm _ _ i1⟩
  · rintro h ⟨c, hc, eb, et⟩
    obtain ⟨χ, uχ, pc⟩ := r0.up 1 (TransferCuspidality.sing c) hc.1 ((kit.l0 F).rankS c)
    obtain ⟨o, uo, po⟩ := r0K.up 1 TransferCuspidality.triv (cusp_triv kit) (rank_triv kit)
    have res := r4.res K hK 1 χ (TransferCuspidality.sing c) uχ pc
    refine h ⟨χ, o, fun e => hc.2 ?_, (tw F n π π χ a a c u u uχ p p pc).2 ((kit.l0 F).symm _ _ et),
      (res.2.1 o _ uo po).2 ((kit.l0 K).symm _ _ eb), (r0K.one 1 o _ uo po).2 ((kit.l0 K).refl _)⟩
    exact ((r0.one 1 χ _ uχ pc).1 e).mono fun v x => by simpa [TransferCuspidality.sing, TransferCuspidality.triv] using x

theorem baseChangeCuspidalityCriterion₃ {rec : LocalCorrespondence.Rec} (kit : TransferCuspidality.CuspidalityInputs) (adj : TransferCuspidality.AdjunctionInExtensions) (r0 : SatakeFamilyBasicsOver F) (r0K : SatakeFamilyBasicsOver K) (tw : TwistCriterion) (r4 : SingleTransfersOver rec F)
    (hF : SolubleTowers.Admissible F) (hK : SolubleTowers.Admissible K) (cr : TransferCuspidality.TransferCuspidalityCriteria) (ba : TransferCuspidality.BaseChangeInductionCriteria) : BaseChangeCuspidalityCriterion F rec K := by
  intro n π a u p
  have res := r4.res K hK n π a u p
  have ca := (par_cusp kit r0 u p).1
  obtain ⟨f, _, hf⟩ := r0.form n π u
  have pf : TransferCuspidality.Par f a := p.mono fun v e => hf v _ e
  have b := ba F K ⟨hF, hK⟩
  have c1 := ((cr F K).1 a ca res.1)
  refine ⟨res.2.2.1.trans c1.1, ?_, fun hA => ?_⟩
  · exact res.2.2.1.trans (((b.2.1 f a pf).2.2.1).trans (baseChange_fixing_constituent_criterion kit adj r0 r4 hK b.1 u p))
  · exact res.2.2.1.trans ((c1.2 hA).trans (baseChange_abelian_selfTwist_criterion kit r0 r0K tw r4 hK u p))

theorem baseChangeCuspidalRankTwo {rec : LocalCorrespondence.Rec} (kit : TransferCuspidality.CuspidalityInputs) (r0 : SatakeFamilyBasicsOver F) (r4 : SingleTransfersOver rec F) (hF : SolubleTowers.Admissible F) (hK : SolubleTowers.Admissible K)
    (ba : TransferCuspidality.BaseChangeInductionCriteria) (sc : TransferCuspidality.SymCrit) : BaseChangeCuspidalOfSymSixCuspidal F rec K := by
  intro π u h
  obtain ⟨a, p, ca, ka⟩ := r0.ex 2 π u
  obtain ⟨α, β, e⟩ := (kit.l3 F).two a ka
  have p2 : Par π (TransferCuspidality.two α β) := (r0.uniq 2 π a _ u p).2 e
  obtain ⟨f, fn, hf⟩ := r0.form 2 π u
  have pf : TransferCuspidality.Par f (TransferCuspidality.two α β) := p2.mono fun v e => hf v _ e
  have s := sc F hF f α β pf
  have c6 := ((r4.sym π α β 6 u p2).2.1).1 h
  have all := s.2.1.2 c6
  obtain ⟨nd, nb⟩ := s.2.2.2.1.1 all
  have b := (ba F K ⟨hF, hK⟩).2.1 f _ pf
  exact ((r4.res K hK 2 π _ u p2).2.2.1).2 (b.2.2.2.2 fn nd nb)

theorem automorphicInductionCriterion₂ {rec : LocalCorrespondence.Rec} (kit : TransferCuspidality.CuspidalityInputs) (r0K : SatakeFamilyBasicsOver K) (r4 : SingleTransfersOver rec F) (hK : SolubleTowers.Admissible K) (cr : TransferCuspidality.TransferCuspidalityCriteria) :
    AutomorphicInductionCriterion F rec K := by
  intro n π b u p
  have ind := r4.ind K hK n π b u p
  have c := (cr F K).2 b (par_cusp kit r0K u p).1 ind.1
  exact ⟨ind.2.2.trans c.1, fun g => ind.2.2.trans (c.2 g)⟩

end TransferCuspidality.R.RepBaseChangeInductionCriteria
namespace TransferCuspidality.R

theorem eExt : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdjunctionInExtensions → SatakeFamilyBasics → TwistCriterion → SingleTransfers → TransferCuspidality.TransferCuspidalityCriteria → TransferCuspidality.BaseChangeInductionCriteria → TransferCuspidality.SymCrit → ExtensionCriteriaForAll := by
  intro kit adj r0 tw r4 cr ba sc a ε rec hL F _ _ hF K _ _ _ hK
  have r := r4 a ε rec hL F hF
  exact ⟨RepBaseChangeInductionCriteria.baseChangeCuspidalityCriterion₃ kit adj (r0 F) (r0 K) tw r hF hK cr ba, RepBaseChangeInductionCriteria.baseChangeCuspidalRankTwo kit (r0 F) r hF hK ba sc,
    RepBaseChangeInductionCriteria.automorphicInductionCriterion₂ kit (r0 K) r hK cr⟩

end TransferCuspidality.R
