import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.KummerClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.KummerData

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.CyclicTowerValuations AbsoluteGrothendieck.GaussFieldAbelConverse Filter Topology

theorem exists_isKummerData {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
    [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) :
    ∃ (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]), isKummerData S ε r κ := by
  obtain ⟨-, hr, hk, -⟩ := kummerDataExists_thm p CC S
  choose r hr using fun i : Fin S.g => hr (S.y i)
  choose κ hκ using fun i : Fin S.g =>
    hk ε hε (S.y i) (gaussVariable_mem_FF S i) (gaussVariable_ne_zero S i) (r i) (hr i)
  exact ⟨r, κ, hε, fun i => ⟨hr i, hκ i⟩⟩

theorem et_k (hS : GaussFieldStable) (hK : KummerStatement) (hEta : EtaFormProperties) : HiggsFieldZeroKillsInertia := by
  intro p _ CC _ _ _ _ _ S ε D P hε hD hP h0 γ hγ
  obtain ⟨r, κ, hKd⟩ := exists_isKummerData S hε
  obtain ⟨f, rf, κf, hf⟩ := hK p CC S ε P hε hP
  have ht := ((hEta p CC S ε r κ D hKd hD).1 P hP).2.1 f ⟨rf, κf, hf⟩
  refine kummerClassLemmaOfStable_thm p CC S (hS p CC S) ε r κ D P f rf κf hKd hD
    (fun k => ⟨(hf k).1, (hf k).2.1, (hf k).2.2.1, (hf k).2.2.2.1⟩)
    (fun k σ => (hf k).2.2.2.2 σ) (fun j => ?_) γ hγ
  have := ht j
  rwa [h0 j] at this

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end
