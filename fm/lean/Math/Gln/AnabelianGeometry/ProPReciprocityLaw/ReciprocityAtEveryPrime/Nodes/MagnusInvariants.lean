import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.MagnusInvariants.MagnusFixedSpaces
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Cotangent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Function Module Density.Measures
open Tower (Iwasawa Layer IsFree)
open Tower.Iwasawa (augmentation barycentre barycentre_mul_of_augmentation)

variable {p : ℕ} [Fact p.Prime]

namespace Invariants
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {U : OpenNormalSubgroup D}

variable (U) in
def deck (γ : D) : Layer U.toSubgroup →ₜ* Layer U.toSubgroup := Layer.conjugate γ fun _ h => U.isNormal'.conj_mem _ h γ

theorem deck_mk (γ : D) (u : U.toSubgroup) : deck U γ (Layer.mk _ u) = Layer.mk _ (MulAut.conjNormal γ u) := rfl

theorem map_deck_coe (u : U.toSubgroup) (a : Iwasawa p (Layer U.toSubgroup)) : Iwasawa.map p (deck U u) a = a :=
  Iwasawa.map_eq_self ((Layer.mk_surjective _).forall.2 fun v => by rw [deck_mk, MulAut.conjNormal_val]; simp) a

def translate (γ : D) (c : U.toSubgroup → Iwasawa p (Layer U.toSubgroup)) (u : U.toSubgroup) :
    Iwasawa p (Layer U.toSubgroup) := Iwasawa.map p (deck U γ) (c ((MulAut.conjNormal γ)⁻¹ u))

theorem translate_mem [CompactSpace U.toSubgroup] (γ : D) {c} (hc : c ∈ cocycles p (Layer.mk U.toSubgroup)) :
    translate γ c ∈ cocycles p (Layer.mk U.toSubgroup) :=
  ⟨(Iwasawa.continuous_map _).comp <| hc.1.comp <| continuous_induced_rng.2 <| by
      simp only [comp_def, MulAut.conjNormal_inv_apply]
      fun_prop,
    fun u v => by simp [translate, hc.2, deck_mk]⟩

variable [CompactSpace D]

theorem index_dvd_rank_cocycle_cycle_pairing [TotallyDisconnectedSpace D] [IsFree p (Layer U.toSubgroup)] {k : ℕ} {x : Fin k → D}
    (h : IsFreeBasis p x) {C S} (hC : C ⊆ cocycles p (Layer.mk U.toSubgroup)) (hS : S ⊆ {w | Layer.mk U.toSubgroup w = 1})
    (stableC : ∀ γ, ∀ c ∈ C, translate γ c ∈ C) (stableS : ∀ γ : D, ∀ w ∈ S, MulAut.conjNormal γ w ∈ S) (a : ℕ)
    (le : HasMinor (fun (c : C) (w : S) => c.1 w) a) (lt : ¬HasMinor (fun (c : C) (w : S) => c.1 w) (a + 1)) :
    U.toSubgroup.index ∣ a := by
  let _ : MulSemiringAction D (Iwasawa p (Layer U.toSubgroup)) := .compHom _ (M := _ →+* _)
    { toFun γ := (Iwasawa.map p (deck U γ)).toRingHom
      map_one' := RingHom.ext (map_deck_coe 1)
      map_mul' γ δ := RingHom.ext fun a =>
        ((Iwasawa.map_map ..).trans (congrArg (Iwasawa.map p · a) (Layer.conjugate_comp ..))).symm }
  let _ : MulAction D S :=
    { smul γ w := ⟨_, stableS γ w w.2⟩
      one_smul w := Subtype.ext (DFunLike.congr_fun MulAut.conjNormal.map_one w.1)
      mul_smul γ δ w := Subtype.ext (DFunLike.congr_fun (MulAut.conjNormal.map_mul γ δ) w.1) }
  obtain ⟨c, mul, scalar⟩ := exists_determinant (G := D) (A := fun (c : C) (w : S) => c.1 w)
    (fun γ c => ⟨⟨_, stableC γ c c.2⟩, fun w => congrArg (γ • c.1 ·) (MulAut.inv_apply_self _ _ w.1)⟩) le lt
  replace mul (γ δ) : c (γ * δ) = c γ * Iwasawa.map p (deck U γ) (c δ) := mul γ δ
  replace scalar (u : U.toSubgroup) : c u = Iwasawa.of p (Layer.mk _ u ^ a)⁻¹ :=
    left_inv_eq_right_inv (scalar u _ (map_deck_coe u) fun c w => cocycle_conj (hC c.2) u (hS w.2))
      (by rw [← map_pow, ← map_mul, mul_inv_cancel, map_one])
  let c' (γ) := augmentation p _ (c γ⁻¹) • c γ
  have mass (γ) : augmentation p _ (c' γ) = 1 := by
    simpa [c', show c 1 = 1 by simpa using scalar 1] using congrArg (augmentation p _) (mul γ⁻¹ γ).symm
  choose b hb using fun γ => Layer.mk_surjective _ (barycentre (c' γ))⁻¹
  refine index_dvd h U (isHomology_layer _) b (fun γ δ => ?_) fun u => ?_
  · have : c' (γ * δ) = c' γ * Iwasawa.map p (deck U γ) (c' δ) := by simp [c', mul, mul_smul]
    rw [map_mul, ← deck_mk, hb, hb, hb, this, barycentre_mul_of_augmentation (mass γ) (by simp [mass]),
      Iwasawa.barycentre_map, mul_inv, map_inv]
  · simp [hb, c', ← Subgroup.coe_inv, -InvMemClass.coe_inv, scalar]

theorem eventually_corank_eq_zero {T I J : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T] {π : D →ₜ* T}
    (hπ : IsHomology π) {A : I → J → Iwasawa p T} {k m : ℕ} (n : Character p D → ℕ)
    (dvd : ∀ a, HasMinor A a → ¬HasMinor A (a + 1) → m ∣ a)
    (rank : ∀ (χ : T →* PadicAlgCl p) hχ, inflate π χ ≠ 1 → ∀ a,
      HasMinor (fun i j => Iwasawa.eval p χ hχ (A i j)) a ↔ a + n (inflate π χ) ≤ k * m)
    {θ : Character p D} (hθ : IsOpen (θ.ker : Set D)) (ne : θ ≠ 1) (small : n θ < m) :
    ∀ᶠ t in generic p D, t ≠ 1 → n t = 0 := by
  have := IsFree.t2Space p T
  have grow (j a) (e : a + j = k * m) (lt : j < m) (h : HasMinor A a) : HasMinor A (k * m) := by
    induction j generalizing a with
    | zero => exact e ▸ h
    | succ j ih => exact ih (a + 1) (by omega) (by omega) <| by_contra fun h' =>
        Nat.not_dvd_of_pos_of_lt j.succ_pos lt ((Nat.dvd_add_right (dvd a h h')).1 (e ▸ dvd_mul_left m k))
  obtain ⟨χ, hχ, rfl⟩ := hπ.exists_inflate_eq hθ
  have := (rank χ hχ ne 0).1 (hasMinor_zero _)
  obtain ⟨i, j, h⟩ := grow _ (k * m - n (inflate π χ)) (by omega) small (.of_map _ ((rank χ hχ ne _).2 (by omega)))
  obtain ⟨S, hS, monsky⟩ := Iwasawa.exists_finset_eval_ne_zero h
  choose y hy using hπ.surjective
  have : ∀ x ∈ S, ∀ᶠ t in generic p D, t (y x) ≠ 1 := fun x hx => eventually_apply_ne_one <| by
    by_contra! all
    exact hS ((IsFree.ext_dual p fun φ => by simpa [hy] using all (φ.comp π) : x = 1) ▸ hx)
  filter_upwards [eventually_isOpen_ker, S.eventually_all.2 this] with t ht out ne
  obtain ⟨ψ, hψ, rfl⟩ := hπ.exists_inflate_eq ht
  have := monsky ψ hψ (by simpa only [Ne, inflate_apply_eq_one, hy] using out)
  rw [map_minor] at this
  simpa using (rank ψ hψ ne _).1 ⟨i, j, this⟩

end Invariants

open Invariants in
theorem smallMagnusInvariantsVanishGenerically : SmallMagnusInvariantsVanishGenerically₂ p := by
  intro D _ _ _ _ _ k x U M θ h torelli normal hθ ne few few'
  have : CompactSpace U.toSubgroup := compactSpace_of_isOpen U.isOpen
  obtain ⟨y, hy⟩ := h.nielsen_schreier_index_formula (U := U.toSubgroup) U.isOpen
  have := isFree_layer hy
  have hπ := isHomology_layer U.toSubgroup
  simp only [hπ.fixesClass_iff] at torelli
  have cycles (γ : D) (w) (hw : Layer.mk U.toSubgroup w = 1) : Layer.mk _ (MulAut.conjNormal γ w) = 1 := by
    rw [← deck_mk, hw, map_one]
  have dvd := index_dvd_rank_cocycle_cycle_pairing h (movedCocycles_subset torelli) subset_rfl (fun γ => Set.forall_mem_image2.2 fun α hα c hc =>
    ⟨_, normal γ α hα, _, translate_mem γ hc, funext fun u => by simp [Invariants.translate]⟩) cycles
  have dvd' := index_dvd_rank_cocycle_cycle_pairing h subset_rfl (movedCycles_subset torelli) (fun γ _ => translate_mem γ) fun γ =>
    Set.forall_mem_image2.2 fun α hα w hw => ⟨_, normal γ α hα, _, cycles γ w hw, by simp⟩
  filter_upwards [eventually_isOpen_ker, hy.eventually_ne_one,
    eventually_corank_eq_zero hπ (fun t => finrank (PadicAlgCl p) (fixedSpace (memberAction t '' M))) dvd
      (fun _ hχ ne => hasMinor_movedCocycles hχ hy ne torelli) hθ ne few,
    eventually_corank_eq_zero hπ (fun t => finrank (PadicAlgCl p) (fixedSpace (pullback t t '' M))) dvd'
      (fun _ hχ ne => hasMinor_movedCycles hχ hy ne torelli) hθ ne few'] with t ht ne zero zero'
  have := hy.finiteDimensional_cohomology ht
  exact ⟨Submodule.finrank_eq_zero.1 (zero ne), Submodule.finrank_eq_zero.1 (zero' ne)⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
