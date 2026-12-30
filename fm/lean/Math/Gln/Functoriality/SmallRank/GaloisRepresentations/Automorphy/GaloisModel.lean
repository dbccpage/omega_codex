import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
open NumberField
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World
structure PadicHodgeAndWeilGroupHypotheses : Prop where
  hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p
  hW : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.WeilDeligneProperties p
  hP : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.LocalPotDiagonalizable p
  b14 : LocalLiftingRing.CrystallineQuotientRingExists phD
  cft : WeilDeligneTheory.CFT
  cheb : WeilDeligneTheory.Cheb
  d41 : WeilDeligneTheory.DeligneEpsilonExistsUnique₂
  deligneEpsilonTheorem : WeilDeligneTheory.Del511
  a21 : WeilDeligneTheory.SolvableExtPrescribedCompletions
  a25 : WeilDeligneTheory.CMCharacterExistence
theorem PadicHodgeAndWeilGroupHypotheses.weilGroupTheorems_of_hypotheses (O : PadicHodgeAndWeilGroupHypotheses) : WeilGroupTheorems :=
  have a := WeilDeligneTheory.monodromy_and_kummer_and_steinberg
  ⟨a.1, a.2.2.1, (WeilDeligneTheory.mainCFT O.cft).1, a.2.2.2.2.2.2.2.2.1, (WeilDeligneTheory.mainCFT O.cft).2, (WeilDeligneTheory.mainEps O.cft O.d41 O.deligneEpsilonTheorem).1,
    a.2.2.2.2.1, a.2.2.2.2.2.2.1, (WeilDeligneTheory.mainLoc O.cft O.d41 O.deligneEpsilonTheorem (rest galoisHodgeTateData₂)).2.2, WeilDeligneTheory.chebotarev O.cheb⟩
theorem PadicHodgeAndWeilGroupHypotheses.nt (O : PadicHodgeAndWeilGroupHypotheses) : GaloisComparison.NumberTheoryFacts := WeilDeligneTheory.numberTheoreticInputs_of_cft_chebotarev O.cft O.cheb O.a21
theorem PadicHodgeAndWeilGroupHypotheses.ctx (O : PadicHodgeAndWeilGroupHypotheses) (P : GalP) (G : GlobalGLTheorems) (B : Bas) (a : T.ArtinFiniteOrderGaloisToHeckeCharacter) (c : T.CycOf) : Ctx :=
  ⟨galoisRepresentationFacts_of_weilGroupTheorems O.weilGroupTheorems_of_hypotheses B G, P, weilDeligneFacts_of_weilGroupTheorems O.weilGroupTheorems_of_hypotheses, PadicHodge.padicHodgeFacts_of_weilDeligneProperties O.hL O.hW, B, O.weilGroupTheorems_of_hypotheses, G, a, c, LocalLiftingRing.liftingRingHypotheses_of_laws (PadicHodge.laws O.hL) O.b14,
    LocalLiftingRing.latticesConnectOverExtension_of_laws (PadicHodge.laws O.hL) O.b14, O.cheb, WeilDeligneTheory.chrFin one_pos⟩
variable {m : ℕ} (O : PadicHodgeAndWeilGroupHypotheses) (X : Ctx) (hm : m.Prime) (h2 : m ≠ 2)
include O X hm h2
theorem pd9 : TensorProductLifting.PD (automorphicGaloisModel m) := PadicHodge.globalPotDiagonalizable_of_local O.hP O.hL (PadicHodge.local_connectedness_laws O.hL O.b14) m _ rfl rfl
theorem compatibilityLocalInputs_holds : LocalLiftingRing.CompatibilityLocalInputs (automorphicGaloisModel m) :=
  have od := hm.odd_of_ne_two h2
  { compat := compat X od
    printed := citedGlobalFacts_of_odd X od
    loc :=
    { stable_cris := PadicHodge.w_stable_cris O.hL _ rfl
      stable_eta := PadicHodge.w_stable_eta O.hL _ rfl
      stable_special₂ := PadicHodge.stable_special O.hL _ hm.pos rfl
      fontaineLaffaille_potDiagonalisable := fun π h _ _ ι P a b _ u _ => fontaineLaffaille_potDiagonalisable X.K X.P X.D X.Q X.B (pd9 O X hm h2) od π h ι P a b u
      ord_lift := PadicHodge.w_ord_lift O.hL _ (PadicHodge.local_connectedness_laws O.hL O.b14) rfl rfl rfl
      ss := fun π h l _ ι => (isGaloisRep_of_polarized X.K X.P hm.pos h l ι).ss
      special_regular := fun l _ k P ρ _ _ n _ s => (WeilDeligneTheory.spFacts m hm.pos).reg l k P ρ n (s.resolve_left fun h => n h.1).2
      sp_of := fun l _ k P ρ a b n r c d => .inr ⟨n, (WeilDeligneTheory.spFacts m hm.pos).of l k P ρ a b n r c d⟩
      pure := fun F E₀ π h l _ ι P φ => isPure_frobenius_monodromy_galoisRep X.K X.B X.D X.P hm.pos F E₀ π h l ι P φ } }
theorem automorphyLiftingInputs_holds : LocalLiftingRing.AutomorphyLiftingInputs (automorphicGaloisModel m) (ext m) :=
  have od := hm.odd_of_ne_two h2
  { automorphy_descent_rank_sq := fun F F' E₀ l _ ι R => automorphic_iff_soluble_baseChange X.K X.P (od.mul od) F F' E₀ l ι R
    tho17 := fun F E₀ l _ ι R R' a b c d e f g _ => thorne_minimal_automorphy_lifting X.K X.P X.Q X.dr.thorne
      (by nlinarith [hm.two_le]) F E₀ l ι R R' a b c d e f g
    tho12 := fun F E₀ l _ ι R π => thorne_ordinary_automorphy_lifting X.K X.P hm.pos F E₀ l ι R π
    b221 := fun F E₀ l _ ι R θ => automorphic_twist_iff X.K X.P X.Q X.chr od F E₀ l ι R θ
    b224 := fun F F' E₀ σ l _ ι R w θ a b c d e f g _ => automorphic_twist_of_tensor_induced X.K X.P hm od F F' E₀ σ l ι R w θ a b c d e f g
    ai := fun F F' E₀ σ l _ ι R w θ => ai X (satRes X.W) F F' E₀ σ l ι R w θ
    a25 := WeilDeligneTheory.a25 O.a25 PadicHodge.trans O.hL _ rfl
    tame := WeilDeligneTheory.tame' m
    chr_fin := WeilDeligneTheory.chrFin hm.pos
    potentiallyCrystalline_of_type := PadicHodge.pcr_of_pct _ rfl rfl
    cris_res := PadicHodge.w_cris_res O.hL _ rfl
    cris_ine := PadicHodge.cris_dg_of_eq_on_inertia O.hL _ rfl
    hodgeTateWeights_eq_consecutive := PadicHodge.exists_perm_hodgeWeight_eq O.hL _ _ rfl rfl rfl
    hodge_tate_weights_eq := fun F E₀ π lam l _ ι k P χ => hodge_tate_weights_eq X.K X.P X.Q hm.pos F E₀ π lam l ι k P χ
    wl_det := fun F E₀ π lam a b c l _ ι => det_mul_cyclotomic_pow_finite_order X hm.pos F E₀ π lam a b c l ι }
theorem potentialDiagonalizabilityInputs_holds (H : T.HeckeCM) (N : T.Norm) {J : ℕ} (w2 : ∃ s n, TensorProductLifting.AlgebraicModularFormInputs (automorphicGaloisModel m) (ext m) s n)
    (p63 : TensorProductLifting.UnitaryHeckeAlgebraExistsOverRank (automorphicGaloisModel m)) (p92 : TensorProductLifting.ResidualImageStructure (automorphicGaloisModel m) J) : LocalLiftingRing.PotentialDiagonalizabilityInputs (automorphicGaloisModel m) (ext m) J :=
  { pd := pd9 O X hm h2
    w2 := w2
    lemma71 := PadicHodge.w_lemma71 _ O.hW hm.pos rfl
    seed := seed X (satRes X.W) H N O.nt.pt hm h2
    ind := WeilDeligneTheory.indLift m
    p92 := p92
    p63 := p63 }
omit X hm h2 in
theorem is9 : LocalLiftingRing.HasConcreteFields phD (automorphicGaloisModel m) (ext m) := PadicHodge.w_is O.hL _ _ rfl rfl rfl rfl rfl
end AutomorphicRepresentationsGL
