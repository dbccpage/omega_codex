import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.BlockChoiceDefs
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.InertiaFamily
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.InductiveData
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelBasePoints
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ChoiceOfForms
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.PureFirstLeg
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Main
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.Roots
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.VanishingOrder
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Main
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Determinant
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CriticalRatio.CriticalRatio
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
namespace ArtinAllFields.EF.ParallelLoci.Choice
open RankInduction₂ LocalAtP Filter
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {A : D.Cls} {𝔫 : Sh.Num D.K} {V : An.Block D 𝔫} (c : Choice V) (ord : Ordinary)
  {B : Bases (OO c.W) A} {𝔜 : Chain (OO c.W) A} (under : B.Under 𝔜) (wit : ∀ a n, MC.HasWitness (B.pt a n) ∧ MC.HasSum A (B.pt a n))

noncomputable def world : ParallelLociChoices c.W A :=
  have m a := Companions₂.m0 ⟨ord⟩ under c.𝔱 c.j c.𝔷 (fun s => ⟨_, c.side s⟩) a (wit a _)
  { ord, fin := ⟨_, RingHom.finite_algebraMap.2 c.fin⟩, 𝔱 := c.𝔱, 𝔷 := c.𝔷, B, 𝔜, under, wit, m0_any := m
    m0_all a _ := (m a).mono fun _ h 𝔮 N => h 𝔮 N.prime N.ge
    m0 a d := by
      obtain ⟨_, _, -, -, -, h⟩ := footed_P under (⟨d, dvd_rfl, dvd_zero _, by omega⟩ : IsSeg D a (2 * D.b) 0)
      filter_upwards [h, m a] with S ⟨𝔮, _, N, l, _⟩ k using ⟨𝔮, N, l, k 𝔮 N.prime N.ge l⟩ }

theorem ratio {𝒱} (j s) : let X := (c.world ord under wit).ctx 𝒱; let 𝔷 := Companions₂.zetaOfOperator (c.𝔷.𝔬 j) s; let k := (c.𝔷.𝔬 j).kind c.W s
    X.Ok → X.Bounded 𝔷 k ∧ X.Faces 𝔷 k :=
  ThetaMeasures.CriticalRatio.ratio (c.world ord under wit) 𝒱 j s

theorem real {𝒱} (ok : ((c.world ord under wit).ctx 𝒱).Ok) (s) :
    TrivialZeros₂.Real c.C ((c.world ord under wit).ctx 𝒱) (c.𝔷.𝔬 (c.κ s)) ((c.𝔷.𝔬 (c.κ s)).kind c.W s) where
  fixed w m := (((c.𝔷.𝔬 _).mem_X w).1 m).imp fun _ => And.right
  wi v := ⟨(MC.const c.W _).comp (c.big.j v), RingHom.ext fun a => congrArg (MC.const c.W (OO c.W))
    (c.ints.inj ((c.big.e_j _ _).trans (c.ints.6 a).symm)), fun a => (c.const _).trans (congrArg _ (c.big.e_j _ _))⟩
  le := c.le
  gauss := c.gauss
  ctx := ok
  inp := ⟨ord⟩
  bd := (c.ratio ord under wit _ s ok).1
  tame := by
    obtain ⟨v, e⟩ := ArtinSoluble.QPlace.exists_char_eq (c.𝔷.𝔨 (c.κ s)).prime.1
    have h : (ArtinSoluble.Place.ofSeq p fun _ => v).char = Germ.const (c.𝔷.𝔨 (c.κ s)).j := by rw [← e]; exact open ArtinSoluble ArtinSoluble.Place in char_ofSeq _
    refine ⟨_, ((c.𝔷.𝔬 (c.κ s)).mem_X _).2 ⟨_, by simp, h⟩, fun k => ?_⟩
    have ne := (c.𝔷.𝔨 (c.κ s)).ne
    rw [Germ.const_inj.1 (h.symm.trans k)] at ne
    simp at ne
  dual := (c.side s).symm
  t := rfl
  X_eq := rfl
  const := c.const
  j := c.j
  big := ⟨c.big⟩

include c ord in
theorem critAt (s : Seeds D) : ∃ A : D.Cls, ∀ᶠ S in high A, ∀ (Y) (𝒦 : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] 𝒦], EveryFieldAutomorphy.Pins D Y 𝒦 →
    ∃ (E₀ : ArtinSoluble.L.PField p) (U : EveryFieldAutomorphy.Pins D Y 𝒦) (z : _), FiniteDimensional ℚ_[p] E₀ ∧ EveryFieldAutomorphy.CritAt D S E₀ (V.Φ S) U z := by
  obtain ⟨A, lv, h⟩ := s.exists_cls
  obtain ⟨r, wit⟩ := s.roots (O := OO c.W) lv h
  obtain ⟨B, e⟩ := r.exists_bases
  obtain ⟨𝔜, under⟩ := B.exists_chain
  let X := c.world ord under (wit B e)
  obtain ⟨γ, g, hg⟩ := exists_slice D
  obtain ⟨𝒱, loc, sl, into⟩ := X.segmentFamilies.ladder_slice (γ := fun v => g v.1) X.reached fun v => (hg v.1).2
  have ok := X.ok loc fun s => into s
  have ov : CriticalPoints₂.Over c.C c.𝔱 := ⟨c.le, fun u a => (c.const (c.𝔱.j u a)).trans (by rw [c.j]; exact (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] c.C _).symm)⟩
  obtain ⟨χ, hχ, det⟩ := CriticalPoints₂.hasDet ov loc into
  obtain ⟨f, hf⟩ := Filter.skolem.1 ok.eventually_exists_picks
  have R := c.real ord under (wit B e) ok
  have H : LocalAtP.Input B 𝒱 (fun s => (X.ctx 𝒱).zeta (Companions₂.zetaOfOperator (c.𝔷.𝔬 (c.κ s)) s) ((c.𝔷.𝔬 (c.κ s)).kind c.W s) f) (CriticalPoints₂.Gen (OO c.W) D c.C) :=
    { under, dual _ := rfl, gen _ h := h.1
      isFun s := have r := c.ratio ord under (wit B e) (c.κ s) s ok; ok.isFun r.1 (ok.main ⟨ord⟩ (wit B e 0) (c.𝔷.𝔬 (c.κ s)) s r.1) r.2 hf
      isProd s := (R s).isProd f
      dense g h := CriticalPoints₂.Mostly.exists ov.le ⟨g, h, fun _ _ => id⟩
      existsTestSequence s := (R s).eventually_mostly_tests_operator f hf }
  exact ⟨A, c.Φ_eq ▸ CriticalPoints₂.critAt ov under loc into hχ (H.contains ⟨loc, det, γ, fun v => ⟨g v.1, (hg _).1, (hg _).2.1, (hg _).2.2, fun m => sl m v⟩⟩ ov.le)⟩

end ArtinAllFields.EF.ParallelLoci.Choice
