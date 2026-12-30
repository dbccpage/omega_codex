import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Faithfulness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.OpenStabilizers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Action


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower)
include H hT

open Classical in
def enlargedHomOrIdAtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : T.KK →+* T.KK := if h : f ∈ curveStabiliserAtEveryPrime H T hT then enlargedHomAtEveryPrime H T hT ⟨f, h⟩ else RingHom.id _

theorem mem_fixS_enlargedHomOrId_atEveryPrime (z : T.KK) : z ∈ openStabilizerSubfieldAtEveryPrime (enlargedHomOrIdAtEveryPrime H T hT) := by
  obtain ⟨V, hV, hz⟩ := hT z
  rw [KY_eq_adjoin_atEveryPrime H.gal H.om T hV] at hz
  let S := openStabilizerSubfieldAtEveryPrime (enlargedHomOrIdAtEveryPrime H T hT)
  have halg : ∀ s : Qb p, algebraMap (Qb p) T.KK s ∈ S := by
    intro s
    refine ⟨⊤, MulAction.stabilizer (padicAbsGaloisGroup p) s, isOpen_univ, stabilizer_isOpen_of_isIntegral s,
      fun f _ hf => ?_⟩
    unfold enlargedHomOrIdAtEveryPrime; split_ifs with h
    · rw [(enlargedHom_good_atEveryPrime H T hT ⟨f, h⟩).1]; congr 1
    · rfl
  have hle : IntermediateField.adjoin (Qb p) (e3_S_atEveryPrime T.toPre0AtEveryPrime V) ≤ S.toIntermediateField halg := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, w', hw', rfl⟩
    obtain ⟨U1, hU1, h1⟩ := exists_open_conjugateSubgroup_eq_and_eqOn_atEveryPrime hw
    obtain ⟨U2, hU2, h2⟩ := exists_open_conjugateSubgroup_eq_and_eqOn_atEveryPrime hw'
    refine ⟨V, U1 ⊓ U2, hV, hU1.inter hU2, fun f hf hσ => ?_⟩
    unfold enlargedHomOrIdAtEveryPrime; split_ifs with h
    · rw [(enlargedHom_good_atEveryPrime H T hT ⟨f, h⟩).2 V hV w hw w' hw', (h1 f hf hσ.1).1, formRatio₂AtEveryPrime, formRatio₂AtEveryPrime,
        formOfWeightFunction_congr₂_atEveryPrime T.toPre0AtEveryPrime (h1 f hf hσ.1).2, formOfWeightFunction_congr₂_atEveryPrime T.toPre0AtEveryPrime (h2 f hf hσ.2).2]
    · rfl
  exact hle hz

theorem exists_open_enlargedAction_fix_atEveryPrime (z : T.KK) : ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : curveStabiliserAtEveryPrime H T hT, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ N → galoisComponent₂AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) ∈ U →
      enlargedActionAtEveryPrime H T hT e z = z := by
  obtain ⟨N, U, hN, hU, h⟩ := mem_fixS_enlargedHomOrId_atEveryPrime H T hT z
  refine ⟨N, U, hN, hU, fun e he hσ => ?_⟩
  have k := h e he hσ
  unfold enlargedHomOrIdAtEveryPrime at k
  rw [dif_pos e.2] at k
  exact k

theorem exists_open_subset_image_curveStabiliser_atEveryPrime (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) : ∃ U : Subgroup (padicAbsGaloisGroup p),
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ e : curveStabiliserAtEveryPrime H T hT, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ N ∧ galoisComponent₂AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) = σ := by
  obtain ⟨U, hU, h⟩ := T.img N hN
  refine ⟨U, hU, fun σ hσ => ?_⟩
  obtain ⟨e, he, hs⟩ := h σ hσ
  exact ⟨⟨e, le_curveStabiliser_atEveryPrime H T hT e.2⟩, he, hs⟩
variable {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hMx : MxAtEveryPrime T.toPre0AtEveryPrime V)
include hV hMx

theorem exists_pow_mem_D_of_mem_curveStabiliser_atEveryPrime {d : X.F} (hd : SemidirectProduct.inl d ∈ curveStabiliserAtEveryPrime H T hT) : ∃ n : ℕ, 0 < n ∧ d ^ n ∈ T.D := by
  obtain ⟨n, hn, hdn⟩ := e3_pow_mem hV d
  have hmem : SemidirectProduct.inl (d ^ n) ∈ curveStabiliserAtEveryPrime H T hT := by
    rw [map_pow]; exact Subgroup.pow_mem _ hd n
  obtain ⟨ψ, hψ⟩ := hmem
  exact ⟨n, hn, hMx _ hdn ψ ((branchPoint_good_iff_good₂_atEveryPrime H T _ ψ).2 hψ)⟩

theorem mem_D_of_mem_curveStabiliser_of_mem_atEveryPrime {d : X.F} (hd : SemidirectProduct.inl d ∈ curveStabiliserAtEveryPrime H T hT) (hdV : d ∈ V) : d ∈ T.D := by
  obtain ⟨ψ, hψ⟩ := hd
  exact hMx _ hdV ψ ((branchPoint_good_iff_good₂_atEveryPrime H T _ ψ).2 hψ)

theorem isClosed_inl_mem_curveStabiliser_atEveryPrime : IsClosed {d : X.F | SemidirectProduct.inl d ∈ curveStabiliserAtEveryPrime H T hT} := by
  let K : Subgroup X.F := (curveStabiliserAtEveryPrime H T hT).comap SemidirectProduct.inl
  have hVc : IsClosed (V : Set X.F) := Subgroup.isClosed_of_isOpen V hV
  have e : (V : Set X.F) ∩ K = (V : Set X.F) ∩ {d | SemidirectProduct.inl d ∈ T.E} := by
    ext d
    exact ⟨fun h => ⟨h.1, mem_D_of_mem_curveStabiliser_of_mem_atEveryPrime H T hT hV hMx h.2 h.1⟩, fun h => ⟨h.1, le_curveStabiliser_atEveryPrime H T hT h.2⟩⟩
  have := isClosed_subgroup_of_isClosed_inter_open (K := K) hV (by rw [e]; exact hVc.inter T.D_closed)
  exact this

end

end

end AbsoluteGrothendieck.W82.En
