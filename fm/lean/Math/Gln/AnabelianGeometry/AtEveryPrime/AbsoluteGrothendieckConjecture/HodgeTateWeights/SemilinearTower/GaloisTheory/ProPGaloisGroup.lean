import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.ProPGaloisGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.TowerGaloisGroup

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem ga_proPGroup_atEveryPrime : ProP p X.F := X.proP

theorem proP_towerGaloisGroup_atEveryPrime (hV : IsOpen (V : Set X.F)) : ProP p (T.KK ≃ₐ[T.M V] T.KK) := by
  intro N hN _
  have hU : IsOpen ((N.comap (toTowerGaloisGroupAtEveryPrime T V) : Subgroup ↥(T.D ⊓ V)) : Set ↥(T.D ⊓ V)) :=
    hN.preimage (continuous_toTowerGaloisGroup_atEveryPrime T V)
  rw [← Subgroup.index_comap_of_surjective N (toTowerGaloisGroup_surjective_atEveryPrime T V hV)]
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hU
  have h1 : (1 : X.F) ∈ W := by
    have : (1 : ↥(T.D ⊓ V)) ∈ Subtype.val ⁻¹' W := by
      rw [hWU]; exact (N.comap (toTowerGaloisGroupAtEveryPrime T V)).one_mem
    exact this
  obtain ⟨N', hN'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  have hle : N'.toSubgroup.subgroupOf (T.D ⊓ V) ≤ N.comap (toTowerGaloisGroupAtEveryPrime T V) := by
    intro x hx
    have : x ∈ Subtype.val ⁻¹' W := hN' (Subgroup.mem_subgroupOf.mp hx)
    rw [hWU] at this; exact this
  obtain ⟨n, hn⟩ := (ga_proPGroup_atEveryPrime (p := p) (X := X)) N'.toSubgroup N'.isOpen' (inferInstance : (N'.toSubgroup).Normal)
  have hd : (N.comap (toTowerGaloisGroupAtEveryPrime T V)).index ∣ p ^ n := by
    refine (Subgroup.index_dvd_of_le hle).trans ?_
    rw [← hn]
    exact Subgroup.relIndex_dvd_index_of_normal (H := N'.toSubgroup) (K := T.D ⊓ V)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  exact ⟨m, hm⟩

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
