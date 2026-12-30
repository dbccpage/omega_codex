import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.BranchPlaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.PlaceExtension

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def hasTrivialPlaceStabiliser₃AtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) : Prop := ∀ d, d ∈ V → T.MapsPlaceTo₄ d O O → d = 1

theorem coe_cyc_one_atEveryPrime : (Cyc (1 : X.F) : Set X.F) = {1} := by
  unfold Cyc
  rw [Subgroup.topologicalClosure_coe]
  have : ((Subgroup.zpowers (1 : X.F)) : Set X.F) = {1} := by
    rw [Subgroup.zpowers_one_eq_bot]; rfl
  rw [this, closure_singleton]

theorem gen_eq_one_iff_hasTrivialPlaceStabiliser_atEveryPrime {T : Pre0AtEveryPrime A} {V : Subgroup X.F} {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) :
    ν = 1 ↔ hasTrivialPlaceStabiliser₃AtEveryPrime T V O := by
  constructor
  · rintro rfl d hd hM
    have := (h.1 d).2 ⟨hd, hM⟩
    have h2 : d ∈ (Cyc (1 : X.F) : Set X.F) := this
    rw [coe_cyc_one_atEveryPrime] at h2
    exact h2
  · intro hS
    have hν : ν ∈ Cyc ν := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)
    obtain ⟨h1, h2⟩ := (h.1 ν).1 hν
    exact hS ν h1 h2

theorem hasTrivialPlaceStabiliser_of_mv_atEveryPrime {T : Pre0AtEveryPrime A} {V : Subgroup X.F} {O O' : Place (Qb p) T.KK} {d0 : X.F} (hd0 : d0 ∈ V)
    (hM : T.MapsPlaceTo₄ d0 O O') (hS : hasTrivialPlaceStabiliser₃AtEveryPrime T V O) : hasTrivialPlaceStabiliser₃AtEveryPrime T V O' := by
  intro d hd hMd
  have hD0 : d0 ∈ T.D := hM.1
  have hD : d ∈ T.D := hMd.1
  have hD0i : d0⁻¹ ∈ T.D := T.D.inv_mem hD0
  have he : d0⁻¹ * d * d0 = 1 := by
    refine hS _ (V.mul_mem (V.mul_mem (V.inv_mem hd0) hd) hd0) ⟨T.D.mul_mem (T.D.mul_mem hD0i hD) hD0, fun z => ?_⟩
    rw [towerAction_mul₃_atEveryPrime (T.D.mul_mem hD0i hD) hD0, towerAction_mul₃_atEveryPrime hD0i hD]
    have k1 := hM.2 z
    have k2 := hMd.2 (T.a d0 z)
    have k3 := hM.2 (T.a d0⁻¹ (T.a d (T.a d0 z)))
    rw [towerAction_apply_inv_apply₂_atEveryPrime hD0] at k3
    rw [k1, k2, k3]
  have : d = d0 * (d0⁻¹ * d * d0) * d0⁻¹ := by group
  rw [this, he]; group

theorem exists_mem_mv_of_comap_eq₂_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) {T : Pre0AtEveryPrime A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {O O' : Place (Qb p) T.KK} (h : O.1.comap (algebraMap (T.M V) T.KK) = O'.1.comap (algebraMap (T.M V) T.KK)) :
    ∃ d ∈ V, T.MapsPlaceTo₄ d O O' := by
  refine ((hGal X A T V hV).2.2.2.2.2.2.1 O O').1 fun z hz => ?_
  have := congrArg (fun S : ValuationSubring (T.M V) => (⟨z, hz⟩ : T.M V) ∈ S) h
  simpa using this

def deBAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Set (Place (Qb p) (T.M V)) :=
  {b | ∃ (O : Place (Qb p) T.KK) (ν : X.F), O.1.comap (algebraMap (T.M V) T.KK) = b.1 ∧ T.Gen V O ν ∧ ν ≠ 1}

theorem gen_ne_one_of_mem_branch_places₂_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) {T : Pre0AtEveryPrime A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {b : Place (Qb p) (T.M V)} (hb : b ∈ deBAtEveryPrime T V) {O : Place (Qb p) T.KK} {ν : X.F}
    (hO : O.1.comap (algebraMap (T.M V) T.KK) = b.1) (hν : T.Gen V O ν) : ν ≠ 1 := by
  obtain ⟨O', ν', hO', hν', hne⟩ := hb
  intro h1
  have hS := (gen_eq_one_iff_hasTrivialPlaceStabiliser_atEveryPrime hν).1 h1
  obtain ⟨d, hd, hM⟩ := exists_mem_mv_of_comap_eq₂_atEveryPrime hGal hV (hO.trans hO'.symm)
  exact hne ((gen_eq_one_iff_hasTrivialPlaceStabiliser_atEveryPrime hν').2 (hasTrivialPlaceStabiliser_of_mv_atEveryPrime hd hM hS))

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
