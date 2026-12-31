import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.GaloisStepData
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MackeyFormula
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.BrauerDataLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MatchingUnderInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.TwistByHeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.AdequateResidualImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.AutomorphyLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Main
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.X.AttachedPairOverSubgroup
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open SolubleTowers.InductionMatching DworkFamily.BrauerCharacterPairing
open scoped Topology

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}

variable [NumberField (Lp ⊔ L : Fld)] {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

theorem ex_E (nd : NilpotentDescentRegular) (h : GaloisDescentHypotheses l n L Lp ι r μ π') {Γ : Type} [Group Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (nil : Group.IsNilpotent H) :
    ∃ (E : Fld) (_ : NumberField E) (le : L ≤ E) (f : Cusp E (Fin n)),
      (∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) ∧ Gal (Lp ⊔ L : Fld) ≤ Gal E ∧ IsAutomorphicOfWeight l n E ι r μ f := by
  let Hh : Subgroup G := (H.comap q).map (Gal L).subtype
  have memH : ∀ g : Gal L, (g : G) ∈ Hh ↔ q g ∈ H := fun g => by
    constructor
    · rintro ⟨y, hy, e⟩
      have : y = g := Subtype.ext e
      exact this ▸ hy
    · exact fun m => ⟨g, m, rfl⟩
  have hHL : Hh ≤ Gal L := fun g ⟨y, _, e⟩ => e ▸ y.2
  have hLL : Gal (Lp ⊔ L : Fld) ≤ Gal L := Gal_anti le_sup_right
  have hN : Gal (Lp ⊔ L : Fld) ≤ Hh := fun g hg => by
    have e : q ⟨g, hLL hg⟩ = 1 := (ker _).2 hg
    exact (memH ⟨g, hLL hg⟩).2 (e ▸ one_mem _)
  let E : Fld := IntermediateField.fixedField Hh
  have eE : Gal E = Hh := gal_fix hN
  have le : L ≤ E := le_of_Gal (by rw [eE]; exact hHL)
  have le2 : E ≤ Lp ⊔ L := le_of_Gal (by rw [eE]; exact hN)
  have fE : FiniteDimensional ℚ E := fd_le le2
  have nf : NumberField E := { to_finiteDimensional := fE }
  have sub : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H := fun g => by rw [eE]; exact memH g
  have hEL : Gal E ≤ Gal L := Gal_anti le
  let φ : Gal E →* H := MonoidHom.mk' (fun g => ⟨q ⟨g, hEL g.2⟩, (sub _).1 g.2⟩) fun a b => by
    apply Subtype.ext
    show q (⟨a, hEL a.2⟩ * ⟨b, hEL b.2⟩) = q _ * q _
    rw [map_mul]
  have hφ : Function.Surjective φ := fun x => by
    obtain ⟨z, hz⟩ := sur x
    exact ⟨⟨z, (sub z).2 (hz ▸ x.2)⟩, Subtype.ext hz⟩
  have hK : (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E) = φ.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    constructor
    · exact fun m => Subtype.ext ((ker _).2 m)
    · exact fun m => (ker ⟨g, hEL g.2⟩).1 (congrArg Subtype.val m)
  have cond : ∃ _ : ((Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)).Normal,
      Group.IsNilpotent (Gal E ⧸ (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)) := by
    rw [hK]
    exact ⟨inferInstance, Group.nilpotent_of_surjective
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.surjective⟩
  obtain ⟨f, au, -⟩ := nd l n L Lp E ι r μ π' h.odd h.one h.fd h.tr h.gal h.ram h.rep h.pol h.irr h.unr le le2 cond h.au
  exact ⟨E, nf, le, f, sub, by rw [eE]; exact hN, au⟩

theorem pair_x (nd : NilpotentDescentRegular) (I : In) (ar : SolubleTowers.ArtinReciprocityForCharacters) (hA : MtA) (h : GaloisDescentHypotheses l n L Lp ι r μ π') (pos : 0 < n)
    {Γ : Type} [Group Γ] [Finite Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (nil : Group.IsNilpotent H) (ψ : H →* ℂˣ) :
    ∃ p : BaseChangeAndInduction.UnitaryCuspFormPair L, (p.Pole ↔ ψ = 1) ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧
      eulerPolynomial₂ t = p.eul (PolarisedDeformation.pt L P hP).v ∧ ∀ g : Gal L, (g : G) ∈ WW L P →
        th2 ι (hf n) r g * SymmetricPowerDeduction.indChar H ψ (q g) = (t.map (· ^ (-deg L P g))).sum := by
  obtain ⟨E, nf, le, f, sub, hLE, au⟩ := ex_E nd h q sur ker H nil
  have hEL : Gal E ≤ Gal L := Gal_anti le
  obtain ⟨c, η, cc, art, fl, c1⟩ := DworkFamily.BrauerCharacterPairing.ex_c (Lp := Lp) ar q hEL ker sub ψ
  have u : f.Unitary := au.conjSelfDual₂.1
  have m1 := attached_implies_matches pos u au.att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA E {cf f pos} 0 (th ι (hf n) r) 0 m1
  have m2 := (tw c η fl art).2.2
  have e1 : twI η {cf f pos} = {cf (f.tw η) pos} := by simp [twI]
  rw [e1] at m2
  have e2 : dualI {cf f pos} = {cf f.dual pos} := by simp [dualI]
  have m3 := matchesAlmostEverywhere_dual I m1
  rw [e2] at m3
  let p : BaseChangeAndInduction.UnitaryCuspFormPair L := ⟨E, le, cf (f.tw η) pos, cf f.dual pos, m2.1 _ (Multiset.mem_singleton_self _),
    m3.1 _ (Multiset.mem_singleton_self _)⟩
  have rep : IsRep (Gal L) r := h.rep
  have τc : ∀ u ∈ Gal L, ∀ g ∈ Gal L, th2 ι (hf n) r (u⁻¹ * g * u) = th2 ι (hf n) r g :=
    fun u hu g hg => traceChar_conj_invariant rep _ hu hg
  refine ⟨p, ⟨fun hp => ?_, fun h1 => ?_⟩, ?_⟩
  ·
    have hp' : dualI {cf (f.tw η) pos} = {cf f.dual pos} := hp
    have m4 := matchesAlmostEverywhere_dual I m2
    rw [hp'] at m4
    have m5 := matchesAlmostEverywhere_dual I m4
    have e3 : dualI {cf f.dual pos} = {cf f pos} := by
      simp only [dualI, Multiset.map_singleton]
      exact congrArg (fun π => ({cf π pos} : Isob E)) f.dual_dual
    rw [e3] at m5
    simp only [inv_inv] at m5
    have one := DworkFamily.F.PrimeRankBrauerDescent.twist_one pos u au.att h.irr hLE c c1 m5
    ext x
    obtain ⟨z, hz⟩ := sur x
    have := cc ⟨z, (sub z).2 (hz ▸ x.2)⟩ z x rfl hz
    rw [one] at this
    rw [← this]
    rfl
  ·
    have c0 : ∀ g : Gal E, c g = 1 := fun g => by
      have := cc g ⟨g, hEL g.2⟩ ⟨q ⟨g, hEL g.2⟩, (sub _).1 g.2⟩ rfl rfl
      rw [this, h1]
      rfl
    have m4 : MatchesAlmostEverywhere₂ {cf (f.tw η) pos} (th ι (hf n) r) := matchesAlmostEverywhere_congr m2 fun g hg => by
      rw [Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ hg, c0 ⟨g, hg⟩]
      simp
    have e3 : ({cf (f.tw η) pos} : Isob E) = {cf f pos} := eq_of_matchesAlmostEverywhere I m4 m1
    show dualI {cf (f.tw η) pos} = {cf f.dual pos}
    rw [e3, e2]
  · obtain ⟨B, hB⟩ := pair_eulerFactor_induced_match I p (τ := tc (th2 ι (hf n) r) c) m2 m3
      (fun g hg => by
        simp only [tc, th2, Pi.mul_apply]
        ring)
      (res_cls' hEL _ τc c)
    refine ⟨B, fun P hP o => ?_⟩
    obtain ⟨t, t0, te, tg⟩ := hB P hP o
    refine ⟨t, t0, te, fun g hg => ?_⟩
    rw [← tg _ hg]
    exact (ind_fun sur sub ψ c cc _ τc g).symm
end DworkFamily.X.AttachedPairOverSubgroup
end
end
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.X.AttachedPairOverSubgroup
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open SolubleTowers.InductionMatching DworkFamily.BrauerCharacterPairing

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}

def Psi (b : GaloisDescentBrauerData l n L Lp ι r μ) (i : b.I) : G → ℂ :=
  induceCharacter (Gal L) (Gal (b.E i)) (restrictConjCharacter (Gal (b.E i)) 1 (tc (th ι (hf n) r) (b.c i)))

lemma finiteLevel_brauerCharacter_of_data [NumberField (Lp ⊔ L : Fld)] (b : GaloisDescentBrauerData l n L Lp ι r μ) (i : b.I) : HasFiniteLevel₅ (b.c i) := by
  refine ⟨Lp ⊔ L, inferInstance, fun g hg => ?_⟩
  have hL : (g : G) ∈ Gal L := Gal_anti (b.le i) g.2
  have e : b.q ⟨g, hL⟩ = 1 := (b.ker _).2 hg
  have : ((1 : b.H i) : b.Γ) = b.q ⟨g, hL⟩ := e.symm
  rw [b.cc i g ⟨g, hL⟩ 1 rfl this.symm, map_one]

lemma match_brauerSummand_Psi [NumberField (Lp ⊔ L : Fld)] (b : GaloisDescentBrauerData l n L Lp ι r μ) (hA : MtA) (hI : DworkFamily.BrauerGaloisStep.MtI) (rep : IsRep (Gal L) r) (i : b.I) :
    MatchesAlmostEverywhere₂ (b.A i) (Psi b i) := by
  have u : (b.f i).Unitary := (b.au i).conjSelfDual₂.1
  have m1 := attached_implies_matches b.pos u (b.au i).att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA (b.E i) {cf (b.f i) b.pos} 0 (th ι (hf n) r) 0 m1
  have m2 := (tw (b.c i) (b.η i) (finiteLevel_brauerCharacter_of_data b i) (b.art i)).2.2
  have e : twI (b.η i) {cf (b.f i) b.pos} = {cf ((b.f i).tw (b.η i)) b.pos} := by simp [twI]
  rw [e] at m2
  exact hI _ _ (b.le i) (b.A i) _ (tc (th ι (hf n) r) (b.c i))
    (res_cls' (Gal_anti (b.le i)) _ (fun u hu g hg => th_conj rep _ hu hg) _) m2 (b.un i) (b.wai i)

lemma psi_eq (b : GaloisDescentBrauerData l n L Lp ι r μ) (rep : IsRep (Gal L) r) (i : b.I) (g : Gal L) :
    Psi b i g = th ι (hf n) r g * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) :=
  ind_fun b.sur (b.sub i) (b.χ i) (b.c i) (b.cc i) _ (fun u hu g hg => th_conj rep _ hu hg) g

theorem pair (nd : NilpotentDescentRegular) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (I : AutomorphicTensorProduct.In) (ar : SolubleTowers.ArtinReciprocityForCharacters) (hA : SolubleTowers.MtA) (hI : DworkFamily.BrauerGaloisStep.MtI) : MackeyPoleCountRegular := by
  intro l n _ L Lp _ _ ι r μ π' h b i j
  have : Fintype b.Γ := Fintype.ofFinite _
  have rep : IsRep (Gal L) r := h.rep
  have ex := fun x : b.Γ => pair_x nd I ar hA h b.pos b.q b.sur b.ker (MackeySubgroup (b.H i) (b.H j) x) (nil_x (b.nil i) x)
    (psi (b.χ i) (b.χ j) x)
  choose Q hQ hE using ex
  have uA : AutomorphicTensorProduct.Unit (b.A i) := b.un i
  have uB : AutomorphicTensorProduct.Unit (dualI (b.A j)) := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (b.un j)
  have mA := match_brauerSummand_Psi b hA hI rep i
  have mB := SolubleTowers.InductionMatching.matchesAlmostEverywhere_dual I (match_brauerSummand_Psi b hA hI rep j)
  have hl : ∀ g : Gal L, Psi b i g * (fun g => Psi b j g⁻¹) (g : G) = th2 ι (hf n) r g *
      (SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) (b.q g)⁻¹) := fun g => by
    have e1 := psi_eq b rep i g
    have e2 := psi_eq b rep j g⁻¹
    rw [map_inv] at e2
    show Psi b i g * Psi b j ((g⁻¹ : Gal L) : G) = _
    rw [e1, e2, th2]
    show _ = th ι (hf n) r g * th ι (hf n) r ((g⁻¹ : Gal L) : G) * _
    ring
  have E := eul_eq b.q (b.χ i) (b.χ j) I uA uB mA mB Q (th2 ι (hf n) r) hl hE
  have C := px L _ _ (fun z : ((b.A i).ToType × (dualI (b.A j)).ToType) × Fin (Fintype.card (b.H i) * Fintype.card (b.H j)) =>
    pr0 z.1.1.1 z.1.2.1 (uA _ Multiset.coe_mem) (uB _ Multiset.coe_mem))
    (fun z : (Σ x : b.Γ, Fin (Fintype.card (MackeySubgroup (b.H i) (b.H j) x))) => Q z.1) E
  simp only [pair_pole_iff_eq_dual, hQ] at C
  rw [card_rep (fun u : (b.A i).ToType × (dualI (b.A j)).ToType => u.2.1 = dl u.1.1), card_pairs] at C
  have cr := card_sig (fun x => Fintype.card (MackeySubgroup (b.H i) (b.H j) x)) (fun x => psi (b.χ i) (b.χ j) x = 1)
  replace C : ((b.A i).map fun x => (dualI (b.A j)).count (dl x)).sum * (Fintype.card (b.H i) * Fintype.card (b.H j)) =
      ∑ x : b.Γ, if psi (b.χ i) (b.χ j) x = 1 then Fintype.card (MackeySubgroup (b.H i) (b.H j) x) else 0 := C.trans (by convert cr)
  have e0 : ((b.A i).map fun x => (dualI (b.A j)).count (dl x)).sum = ipI (b.A i) (b.A j) := by
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    exact Multiset.count_map_eq_count' _ _ cuspForm_dual_injective x
  rw [e0] at C
  have M := mackey_inner_indChar_eq_sum_card (b.χ i) (b.χ j)
  have C' := congrArg (Nat.cast : ℕ → ℂ) C
  push_cast at C'
  have N0 : (Fintype.card (b.H i) : ℂ) * Fintype.card (b.H j) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  apply mul_left_cancel₀ N0
  have M' : (Fintype.card (b.H i) : ℂ) * Fintype.card (b.H j) * b.ip i j =
      ∑ x : b.Γ, if psi (b.χ i) (b.χ j) x = 1 then (Fintype.card (MackeySubgroup (b.H i) (b.H j) x) : ℂ) else 0 := by
    rw [GaloisDescentBrauerData.ip, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
    exact M
  rw [M', mul_comm, C']
end DworkFamily.X.AttachedPairOverSubgroup
end
end
section

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.X
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers

theorem descCW (dt : AutomorphyTowerDescentRegular) (wo : T.WtOps) (I : AutomorphicTensorProduct.In) (hA : MtA) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (lo : K.Lo)
    (gl : BaseChangeAndInduction.Glob) (LG : BaseChangeAndInduction.GammaComparisonOverExtensions) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : DworkFamily.BrauerDescentLocalParameters.SameRefl) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) : DescCW := by
  intro l n _ L Lp _ _ ι r μ π' odd one fd tr gal ram rep pol irr unr au
  have nd : AttachedPairOverSubgroup.NilpotentDescentRegular := AttachedPairOverSubgroup.nilpotentDescentRegular_of_towerDescent dt
  have hI : DworkFamily.BrauerGaloisStep.MtI := DworkFamily.BrauerGaloisStep.mtI I
  have tw : DworkFamily.BrauerGaloisStep.FiniteLevelCharacterTwist := DworkFamily.BrauerGaloisStep.tw gl ar
  have h : AttachedPairOverSubgroup.GaloisDescentHypotheses l n L Lp ι r μ π' := ⟨odd, one, fd, tr, gal, ram, rep, pol, irr, unr, au⟩
  obtain ⟨b⟩ := AttachedPairOverSubgroup.nonempty_galoisDescentBrauerData nd ar ai tw fc h
  exact AttachedPairOverSubgroup.main wo hA hI (AttachedPairOverSubgroup.pair nd px I ar hA hI) tw (DworkFamily.inducedInfinitesimalChar_of_functionalEquation LG gl FE ss G MS) lo fc h b
end DworkFamily.X

end
end
section

namespace DworkFamily.X
open DworkFamily.F

open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem fontaineMazurOddResidueDegree_of_spec_of_lifting (s : UnitaryTraceFormula.TwistedSpectralExpansion) (liftM : AutomorphyLifting.X.LiftM) : DworkFamily.X.FontaineMazurOddResidueDegree :=
  have h := LocalLanglandsCorrespondence.Top.coh
  have O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of h
  have dT : AutomorphyTowerDescentRegular := automorphyTowerDescentRegular_of_DeT0_of_Up (AutomorphyLifting.tower_descent s) lifting_auxiliary_third_holds
  have dC : DescCW := descCW dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphyBiquadraticDescentRegular := automorphyBiquadraticDescentRegular_of_weakBaseChange O.op4.op1.dn (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWw := primeSwitchRegular_of_lifting liftM (AutomorphyLifting.automorphy_lifting_split s) (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialReductionRegular := step0w2 DworkFamily.Z.existsSplitPrime_holds DworkFamily.Z.omNeg DworkFamily.Z.cycTwr
    (DworkFamily.Z.psiEx_of DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    (exists_primes_with_order_divisible (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) bigl (DworkFamily.T.inducedRepIrreducibleAdequate_of_adequacy PolarisedDeformation.H.adequate₂)
  fontaineMazurOddResidueAssembly_holds DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_of_big_monodromy_Fq (residualMatchAnyImage_of_hilbert_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw
    dC dT dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable s0

theorem fontaineMazurCompatibleSystem_of_spec_of_lifting (s : UnitaryTraceFormula.TwistedSpectralExpansion) (liftM : AutomorphyLifting.X.LiftM) : DworkFamily.X.FontaineMazurSystemOddPrimeRank :=
  DworkFamily.X.fontaineMazurCompatibleSystem_of_oddResidueDegree (fontaineMazurOddResidueDegree_of_spec_of_lifting s liftM)

theorem fontaineMazurOddResidueDegree_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.X.FontaineMazurOddResidueDegree := fontaineMazurOddResidueDegree_of_spec_of_lifting s (AutomorphyLifting.X.lifting_monodromy s)

theorem fontaineMazurCompatibleSystem_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.X.FontaineMazurSystemOddPrimeRank := fontaineMazurCompatibleSystem_of_spec_of_lifting s (AutomorphyLifting.X.lifting_monodromy s)

end DworkFamily.X

end
