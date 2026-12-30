import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.OrbitPointsEqual
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.CommonFixingAutomorphism

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mem_subgroup_of_eqv_in_orbit_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) (hF : T.Full) {M M' : ModAtEveryPrime X} {k : ℕ} (hW : M.IsModPowerKernel k M'.V)
    (z : PtAtEveryPrime M') {g : Fin (M'.d + 1) → T.KK} {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)}
    (hD : DatAtEveryPrime T.toPre0AtEveryPrime z g B U) {io io' : T.KK →+* z.G.CC} (hZ : IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io)
    {x x' : z.G.CC} {q q' : z.G.De → X.F} (hx : IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q) (hx' : IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io' x' q')
    (hE : Eqv z.β x x') {m : X.F} (hm : m ∈ M.V) (hio : ∀ a, io' a = io (T.a m a)) : m ∈ M'.V := by
  classical
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  have hle : M'.V ≤ M.V := fun v hv => ((hW v).1 hv).1
  have hVo : IsOpen (M'.V : Set X.F) := M'.ex.1
  haveI := (h.gal X A T.toPre0AtEveryPrime M'.V hVo).1
  obtain ⟨b0, hb0⟩ := hE
  obtain ⟨v0, hv0, rfl⟩ := CU.exists_mem_ab_eq₅_atEveryPrime M' b0
  obtain ⟨hf, hz, hg, hg0, hB, hU⟩ := hD
  have hgM : ∀ l, g l ∈ T.M M'.V := fun l =>
    characterDifferential_mem_atEveryPrime h.gal h.om T hVo ((algebraicFormsSpan_holds₉_atEveryPrime p h X A M' z hz).1 l) (hg l)
  obtain ⟨B2, U2, hB02, hB2⟩ := generatorsOpenStabiliser_holds₄_atEveryPrime p h X A T.toPre0AtEveryPrime M'.V (B ∪ B.image (T.a m) ∪ Finset.univ.image g)
    hVo fun b hb => by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hb
      rcases hb with (hb | ⟨b', hb', rfl⟩) | ⟨l, rfl⟩
      · exact hB.2.1 b hb
      · exact action_mem_fixedField_modPowerKernel_atEveryPrime T hF hW hm (hB.2.1 b' hb')
      · exact hgM l
  obtain ⟨z0⟩ := ((h.ex.2.2.2 X).2.2 M).2.1
  obtain ⟨pr, hpr⟩ := ((h.ex.2.2.2 X).2.2 M).2.2.2.1 M' hle hf
  obtain ⟨U0, hU0, -⟩ := (h.cl X M z0).2.2.2.2.2.2.2.1
  have hU3o : IsOpen ((U2 ⊓ (U ⊓ U0) : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB2.1.inter (hU.1.inter hU0.1)
  have hB3 := gens_of_le_of_isOpen_atEveryPrime T.toPre0AtEveryPrime hB2 hU3o inf_le_left
  obtain ⟨dd, hdd⟩ := exists_ne_automorphisms_agree_on_generators₂_atEveryPrime T z.G (orbitCountBound_holds₅ _ _) (fun l => ⟨g l, hgM l⟩)
    (fun h1 => hg0 (funext fun l => congrArg Subtype.val (congrFun h1 l))) Set.univ B2 _ hB3
    fun l => hB02 (by simp)
  have hsum : ∑ l, z.G.θ l * io (algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.univ : Set (Fin (M'.d + 1))) 0 l) *
      ((⟨g l, hgM l⟩ : T.M M'.V) : T.KK)) = 0 := by simpa [scaledLatticeFactor] using hZ.2
  have hmv : m * v0 ∈ M.V := M.V.mul_mem hm (hle hv0)
  have hy0 : ∀ j0, form (z0.c j0) (M.ab (m * v0)) = 0 := by
    intro j0
    have key := (twistedConjugationAction_holds₆_atEveryPrime p h) hp _ z.G _ (z.G.io (form (z0.c j0) (M.ab (m * v0)))) dd hU3o fun σ u hσ => ?_
    · exact z.G.io.injective (key.trans (map_zero _).symm)
    obtain ⟨i, j, hij, hag⟩ := hdd 0 io hZ.1 hsum σ u hσ
    refine ⟨i, j, hij, ?_⟩
    have hu : (u j)⁻¹ * u i ∈ U2 ⊓ (U ⊓ U0) := Subgroup.mul_mem _ (Subgroup.inv_mem _ (hσ j).1) (hσ i).1
    have hov : z.G.IsIsometricAutomorphismOver ((σ j)⁻¹ * σ i) (((u j)⁻¹ * u i : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := ov_inv_mul z.G (hσ i).2 (hσ j).2
    have hi : ∀ a, σ j (((σ j)⁻¹ * σ i) a) = σ i a := fun a => by rw [← RingAut.mul_apply, mul_inv_cancel_left]
    generalize (σ j)⁻¹ * σ i = τ at hov hi
    have huw : u i = u j * ((u j)⁻¹ * u i) := by group
    generalize (u j)⁻¹ * u i = w at hu hov huw
    have hτ : ∀ b ∈ B2, τ (io b) = io b := fun b hb => (σ j).injective (by rw [hi]; exact hag b hb)
    have hfix : ∀ b ∈ B, τ (io b) = io b ∧ τ (io' b) = io' b := fun b hb =>
      ⟨hτ b (hB02 (Finset.mem_union_left _ (Finset.mem_union_left _ hb))), by rw [hio]; exact hτ _ (hB02 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))))⟩
    obtain ⟨c0, hc0, c1, hc1, hrel, hab⟩ := exists_cocycle_pair_ab_sub_eq_zero_atEveryPrime h T hF z hU hx hx' hio hv0 hb0 τ w hu.2.1 hov hfix
    have hρv : X.ρ ⟨w, hU.2.1 hu.2.1⟩ v0 ∈ M'.V := (hU.2.2.1 ⟨w, hU.2.1 hu.2.1⟩ hu.2.1 v0).mpr hv0
    have hρm : X.ρ ⟨w, hU.2.1 hu.2.1⟩ m ∈ M.V := (hU0.2.2.1 ⟨w, hU0.2.1 hu.2.2⟩ hu.2.2 m).mpr hm
    have h5 := congrArg pr hab
    rw [map_sub, map_add, map_add, map_zero, ← hpr _ hc1, ← hpr _ hρv, ← hpr _ hc0, ← hpr _ hv0] at h5
    have h6 := congrArg M.ab hrel
    rw [CU.ab_mul₃_atEveryPrime M (hle hc1) hm, CU.ab_mul₃_atEveryPrime M hρm (hle hc0)] at h6
    have hfx : M.ab (X.ρ ⟨w, hU.2.1 hu.2.1⟩ (m * v0)) = M.ab (m * v0) := by
      rw [map_mul, CU.ab_mul₃_atEveryPrime M hρm (hle hρv), CU.ab_mul₃_atEveryPrime M hm (hle hv0)]
      linear_combination h5 - h6
    have h2 := hU0.2.2.2 ⟨w, hU0.2.1 hu.2.2⟩ hu.2.2 _ hmv j0
    rw [hfx] at h2
    have b5 : z.G.io (chi p (w : padicAbsGaloisGroup p)) * τ (z.G.io (form (z0.c j0) (M.ab (m * v0)))) =
        z.G.io (form (z0.c j0) (M.ab (m * v0))) := by
      rw [hov.2.1, ← map_mul]; exact congrArg z.G.io h2.symm
    have b6 := congrArg (σ j) b5
    rw [map_mul, hi, (hσ j).2.2.1, smul_chi] at b6
    rw [← b6, huw, Subgroup.coe_mul, chi_mul₂, map_mul, mul_assoc]
  have h0 : M.ab (m * v0) = 0 := eq_zero_of_forall_form_eq_zero_atEveryPrime h z0 _ hy0
  have h1 : m * v0 ∈ M'.V := (hW _).mpr ⟨hmv, fun i => by rw [h0]; exact dvd_zero _⟩
  simpa using M'.V.mul_mem h1 (M'.V.inv_mem hv0)

end

end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
