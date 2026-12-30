import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.ConjugateFrameContinuity
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂

variable {n : ℕ} {R : Type} [CommRing R]

theorem isUnit_of_sub_one_mem_maximalIdeal_entries [IsLocalRing R] (t : Fin n → R) {y : Mat n R}
    (h : ∀ i k, (y - 1) i k ∈ maximalIdeal R) : IsUnit (Ot.of t y) := by
  let L : Ot t →ₗ[R] Ot t := LinearMap.mulLeft R (Ot.of t y)
  have surj : Function.Surjective L := by
    refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) Module.Finite.fg_top
      (maximalIdeal_le_jacobson ⊥) fun x _ => ?_
    have hm : Ot.of t (y - 1) * x ∈ maximalIdeal R • (⊤ : Submodule R (Ot t)) := by
      rw [Matrix.matrix_eq_sum_single (y - 1)]
      simp only [map_sum, Finset.sum_mul]
      refine sum_mem fun i _ => sum_mem fun k _ => ?_
      rw [show Matrix.single i k ((y - 1) i k) = (y - 1) i k • Matrix.single i k (1 : R) from by
        simp [Matrix.smul_single], map_smul, smul_mul_assoc]
      exact Submodule.smul_mem_smul (h i k) Submodule.mem_top
    have e : x = L x + -(Ot.of t (y - 1) * x) := by
      simp [L, map_sub, sub_mul]
    rw [e]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self L x) (neg_mem hm)
  obtain ⟨z, hz⟩ := surj 1
  replace hz : Ot.of t y * z = 1 := hz
  refine ⟨⟨Ot.of t y, z, hz, ?_⟩, rfl⟩
  refine OrzechProperty.injective_of_surjective_endomorphism L surj ?_
  show Ot.of t y * (z * Ot.of t y) = Ot.of t y * 1
  rw [← mul_assoc, hz, one_mul, mul_one]

theorem exists_groupMul_inverse [IsLocalRing R] (t : Fin n → R) {g : El n R}
    (h : ∀ c : ElementCoordinate n, c.val g ∈ maximalIdeal R) : ∃ k : El n R, groupLaw₂ t k g = 1 ∧ groupLaw₂ t g k = 1 := by
  obtain ⟨u, hu⟩ := isUnit_of_sub_one_mem_maximalIdeal_entries t (y := g.y) fun i k => h (.y i k)
  have ha : ∀ j, IsUnit (g.a t j) := fun j => by
    refine isUnit_of_map_unit (IsLocalRing.residue R) _ ?_
    have hy : g.y.map (IsLocalRing.residue R) = 1 := by
      ext i k
      have h' := (IsLocalRing.residue_eq_zero_iff _).2 (h (.y i k))
      simp only [ElementCoordinate.val, Matrix.sub_apply, map_sub, sub_eq_zero] at h'
      rw [Matrix.map_apply, h']
      rcases eq_or_ne i k with rfl | ne <;> simp [*]
    have he : IsLocalRing.residue R (g.e j) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 (h (.e j))
    simp [El.a, map_minor, hy, he]
  choose a ha using ha
  let w : Mat n R := (Ot.of t).symm ↑u⁻¹
  have hw₁ : triangularAlgebraMul t w g.y = 1 := by
    apply (Ot.of t).injective
    simp [w, ← hu]
  have hw₂ : triangularAlgebraMul t g.y w = 1 := by
    apply (Ot.of t).injective
    simp [w, ← hu]
  let l : El n R := ⟨w, fun j => -(defect t j w g.y + minor t j w * g.e j) * ↑(a j)⁻¹⟩
  let r : El n R := ⟨w, fun j => -(defect t j g.y w + g.e j * minor t j w) * ↑(a j)⁻¹⟩
  have hl : groupLaw₂ t l g = 1 := El.ext hw₁ <| funext fun j => by
    have e : ↑(a j)⁻¹ * g.a t j = 1 := by rw [← ha j]; exact (a j).inv_mul
    simp only [El.a] at e
    simp only [groupLaw₂, l, El.one_e, Pi.zero_apply]
    linear_combination -(defect t j w g.y + minor t j w * g.e j) * e
  have hr : groupLaw₂ t g r = 1 := El.ext hw₂ <| funext fun j => by
    have e : ↑(a j)⁻¹ * g.a t j = 1 := by rw [← ha j]; exact (a j).inv_mul
    simp only [El.a] at e
    simp only [groupLaw₂, r, El.one_e, Pi.zero_apply]
    linear_combination -(defect t j g.y w + g.e j * minor t j w) * e
  have e : l = r := by rw [← groupMul_one t l, ← hr, ← groupMul_assoc, hl, one_groupMul]
  exact ⟨l, hl, e ▸ hr⟩

variable (T R : Type) [CommRing R] [TopologicalSpace T] in
def contRing : Subring (T → R) where
  carrier := {f | IsCont R f}
  one_mem' := IsCont.const 1
  mul_mem' ha hb := ha.mul hb
  zero_mem' := IsCont.const 0
  add_mem' ha hb := ha.add hb
  neg_mem' ha := ha.neg

theorem isCont_conj {G : Type} [TopologicalSpace G] (t : Fin n → R) (k j : El n R)
    {x : G → El n R} (hx : ∀ c : ElementCoordinate n, IsCont R fun g => c.val (x g)) (c : ElementCoordinate n) :
    IsCont R fun g => c.val (groupLaw₂ t (groupLaw₂ t k (x g)) j) := by
  let S := contRing G R
  let cS : R → S := fun r => ⟨fun _ => r, IsCont.const r⟩
  let ev : G → S →+* R := fun g => (Pi.evalRingHom (fun _ : G => R) g).comp S.subtype
  have hy : ∀ i k, IsCont R fun g => (x g).y i k := fun i k =>
    ((hx (.y i k)).add (IsCont.const ((1 : Mat n R) i k))).congr fun g => by simp [ElementCoordinate.val]
  let X : El n S := ⟨Matrix.of fun i k => ⟨fun g => (x g).y i k, hy i k⟩, fun j => ⟨fun g => (x g).e j, hx (.e j)⟩⟩
  let C : El n S := groupLaw₂ (cS ∘ t) (groupLaw₂ (cS ∘ t) (k.map cS) X) (j.map cS)
  have e : ∀ g, C.map (ev g) = groupLaw₂ t (groupLaw₂ t k (x g)) j := fun g => by
    simp only [C, map_groupMul]
    rfl
  cases c with
  | y a b =>
    have h : IsCont R (fun g => ev g (C.y a b) - (1 : Mat n R) a b) :=
      IsCont.sub (C.y a b).2 (IsCont.const _)
    refine h.congr fun g => ?_
    rw [← e g]; rfl
  | e a =>
    refine IsCont.congr (h := fun g => ev g (C.e a)) (C.e a).2 fun g => ?_
    rw [← e g]; rfl

theorem isHom_conj {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {t : Fin n → R} {x : G → El n R} (hx : IsHom t x) (f : G' →* G) (hf : Continuous f) {k j : El n R}
    (kj : groupLaw₂ t k j = 1) (jk : groupLaw₂ t j k = 1) : IsHom t fun g => groupLaw₂ t (groupLaw₂ t k (x (f g))) j where
  one := by simp only [map_one, hx.one, groupMul_one, kj]
  mul g h := by
    simp only [map_mul, hx.mul, groupMul_assoc]
    rw [← groupMul_assoc t j k, jk, one_groupMul]
  cont := isCont_conj t k j fun c => (hx.cont c).comp hf


end ArtinAllFieldsProofs.ConjugateFrameContinuity
