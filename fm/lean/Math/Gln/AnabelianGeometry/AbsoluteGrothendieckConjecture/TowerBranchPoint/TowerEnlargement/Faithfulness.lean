import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Action

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem isClosed_subgroup_of_isClosed_inter_open {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K V : Subgroup G}
    (hV : IsOpen (V : Set G)) (hK : IsClosed ((V : Set G) ∩ K)) : IsClosed (K : Set G) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have ho : IsOpen {y : G | x⁻¹ * y ∈ V} := hV.preimage (by fun_prop)
  obtain ⟨h, hh1, hh2⟩ := mem_closure_iff.1 hx _ ho (by simp [V.one_mem])
  have hc : h⁻¹ * x ∈ closure (K : Set G) := by
    rw [← Subgroup.topologicalClosure_coe]
    exact K.topologicalClosure.mul_mem (K.le_topologicalClosure (K.inv_mem hh2))
      (show x ∈ (K.topologicalClosure : Set G) by rwa [Subgroup.topologicalClosure_coe])
  have hv : h⁻¹ * x ∈ V := by
    have := V.inv_mem (show x⁻¹ * h ∈ V from hh1)
    simpa [mul_inv_rev] using this
  have k := hV.inter_closure ⟨hv, hc⟩
  rw [hK.closure_eq] at k
  simpa using K.mul_mem hh2 k.2

section
variable (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower)
include H hT

open Classical in
def enlargedHomOrId (f : ArithSemidirectProduct₂ A) : T.KK →+* T.KK := if h : f ∈ curveStabiliser H T hT then enlargedHom H T hT ⟨f, h⟩ else RingHom.id _

theorem mem_fixS_enlargedHomOrId (z : T.KK) : z ∈ openStabilizerSubfield (enlargedHomOrId H T hT) := by
  obtain ⟨V, hV, hz⟩ := hT z
  rw [KY_eq_adjoin H.gal H.om T hV] at hz
  let S := openStabilizerSubfield (enlargedHomOrId H T hT)
  have halg : ∀ s : Qb p, algebraMap (Qb p) T.KK s ∈ S := by
    intro s
    refine ⟨⊤, MulAction.stabilizer (padicAbsGaloisGroup p) s, isOpen_univ, stabilizer_isOpen_of_isIntegral s,
      fun f _ hf => ?_⟩
    unfold enlargedHomOrId; split_ifs with h
    · rw [(enlargedHom_good H T hT ⟨f, h⟩).1]; congr 1
    · rfl
  have hle : IntermediateField.adjoin (Qb p) (e3_S T.toPre0 V) ≤ S.toIntermediateField halg := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, w', hw', rfl⟩
    obtain ⟨U1, hU1, h1⟩ := exists_open_conjugateSubgroup_eq_and_eqOn hw
    obtain ⟨U2, hU2, h2⟩ := exists_open_conjugateSubgroup_eq_and_eqOn hw'
    refine ⟨V, U1 ⊓ U2, hV, hU1.inter hU2, fun f hf hσ => ?_⟩
    unfold enlargedHomOrId; split_ifs with h
    · rw [(enlargedHom_good H T hT ⟨f, h⟩).2 V hV w hw w' hw', (h1 f hf hσ.1).1, formRatio₂, formRatio₂,
        formOfWeightFunction_congr₂ T.toPre0 (h1 f hf hσ.1).2, formOfWeightFunction_congr₂ T.toPre0 (h2 f hf hσ.2).2]
    · rfl
  exact hle hz

theorem exists_open_enlargedAction_fix (z : T.KK) : ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : curveStabiliser H T hT, (e : ArithSemidirectProduct₂ A).left ∈ N → galoisComponent₂ (e : ArithSemidirectProduct₂ A) ∈ U →
      enlargedAction H T hT e z = z := by
  obtain ⟨N, U, hN, hU, h⟩ := mem_fixS_enlargedHomOrId H T hT z
  refine ⟨N, U, hN, hU, fun e he hσ => ?_⟩
  have k := h e he hσ
  unfold enlargedHomOrId at k
  rw [dif_pos e.2] at k
  exact k

theorem exists_open_subset_image_curveStabiliser (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) : ∃ U : Subgroup (padicAbsGaloisGroup p),
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ e : curveStabiliser H T hT, (e : ArithSemidirectProduct₂ A).left ∈ N ∧ galoisComponent₂ (e : ArithSemidirectProduct₂ A) = σ := by
  obtain ⟨U, hU, h⟩ := T.img N hN
  refine ⟨U, hU, fun σ hσ => ?_⟩
  obtain ⟨e, he, hs⟩ := h σ hσ
  exact ⟨⟨e, le_curveStabiliser H T hT e.2⟩, he, hs⟩

variable {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hMx : Mx T.toPre0 V)
include hV hMx

theorem exists_pow_mem_D_of_mem_curveStabiliser {d : X.F} (hd : SemidirectProduct.inl d ∈ curveStabiliser H T hT) : ∃ n : ℕ, 0 < n ∧ d ^ n ∈ T.D := by
  obtain ⟨n, hn, hdn⟩ := e3_pow_mem hV d
  have hmem : SemidirectProduct.inl (d ^ n) ∈ curveStabiliser H T hT := by
    rw [map_pow]; exact Subgroup.pow_mem _ hd n
  obtain ⟨ψ, hψ⟩ := hmem
  exact ⟨n, hn, hMx _ hdn ψ ((branchPoint_good_iff_good₂ H T _ ψ).2 hψ)⟩

theorem mem_D_of_mem_curveStabiliser_of_mem {d : X.F} (hd : SemidirectProduct.inl d ∈ curveStabiliser H T hT) (hdV : d ∈ V) : d ∈ T.D := by
  obtain ⟨ψ, hψ⟩ := hd
  exact hMx _ hdV ψ ((branchPoint_good_iff_good₂ H T _ ψ).2 hψ)

theorem isClosed_inl_mem_curveStabiliser : IsClosed {d : X.F | SemidirectProduct.inl d ∈ curveStabiliser H T hT} := by
  let K : Subgroup X.F := (curveStabiliser H T hT).comap SemidirectProduct.inl
  have hVc : IsClosed (V : Set X.F) := Subgroup.isClosed_of_isOpen V hV
  have e : (V : Set X.F) ∩ K = (V : Set X.F) ∩ {d | SemidirectProduct.inl d ∈ T.E} := by
    ext d
    exact ⟨fun h => ⟨h.1, mem_D_of_mem_curveStabiliser_of_mem H T hT hV hMx h.2 h.1⟩, fun h => ⟨h.1, le_curveStabiliser H T hT h.2⟩⟩
  have := isClosed_subgroup_of_isClosed_inter_open (K := K) hV (by rw [e]; exact hVc.inter T.D_closed)
  exact this

end
end
end AbsoluteGrothendieck.W82.En
