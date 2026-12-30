import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FoxMatrixStatements

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (Fr)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E}
theorem coe_image_map_kappa_eq_ka (G : Subgroup X.E) : ((↑) '' (G.map X.κ : Set (MulAut X.Q)) : Set (X.Q → X.Q)) = ka G := by
  rw [Subgroup.coe_map, Set.image_image]
theorem conj_range_le_map_kappa (hj : X.j.range ≤ G) : (MulAut.conj : X.Q →* _).range ≤ G.map X.κ := by
  rintro _ ⟨q, rfl⟩
  exact ⟨X.j q, hj ⟨q, rfl⟩, (X.inn 1 q).2.1⟩
theorem continuous_frame_action (e : X.E) : Continuous (X.κ e) := X.con.2.2.comp (Continuous.prodMk_right e)
theorem frame_j_range_le_G (X : Fr p) : X.j.range ≤ X.G := by
  rintro _ ⟨q, rfl⟩
  exact (X.inn 1 q).2.2
theorem frame_j_range_le_chi_ker (X : Fr p) : X.j.range ≤ X.χ.ker := (frame_j_range_le_G X).trans X.geo.2.2.1
theorem St_of_Cr {O : Subgroup X.Q} (h : IsOpenCharacteristicSubgroup O) : SurfaceGroupOuterActions.C.IsOpenActionStableSubgroup O := ⟨h.1, fun e => h.2 _ (continuous_frame_action e)⟩
theorem automorphism_property_on_frame {T} (h : ForallSurfaceGroupAutomorphisms T) (hj : X.j.range ≤ G) (hk : G ≤ X.χ.ker) : T p X.Q (G.map X.κ) := by
  refine h p X.Q X.g X.a X.b _ X.odd X.pro X.sf (conj_range_le_map_kappa hj) ?_
  rintro _ ⟨e, he, rfl⟩
  refine ⟨continuous_frame_action e, fun l m hl hm => ?_⟩
  rw [X.h2 e l m hl hm, show X.χ e = 1 from hk he, Units.val_one, one_mul]
theorem as_a0 {T} (h : ForallSurfaceGroupAutomorphisms T) : A0 fun p _ X G => T p X.Q (G.map X.κ) := fun _ _ _ _ _ hj hk => automorphism_property_on_frame h hj hk
theorem layer_statement_on_frame {T} (h : ForallSurfaceLayer T) (hj : X.j.range ≤ G) (hk : G ≤ X.χ.ker) {O : Subgroup X.Q} {n : ℕ} {x : Fin n ⊕ Fin n → O} {χ : O →* SurfacePowerSeriesRing p n}
    (hO : IsOpenCharacteristicSubgroup O) (hx : IsUniversalSurfaceCharacter x χ) : T p X.Q (ka G) O n x χ := coe_image_map_kappa_eq_ka G ▸ automorphism_property_on_frame h hj hk O n x χ hO hx
theorem A0_of_AL {T} (h : ForallSurfaceLayer T) : A0 fun p _ X G => ∀ O n x χ, IsOpenCharacteristicSubgroup O → IsUniversalSurfaceCharacter x χ → T p X.Q (ka G) O n x χ :=
  fun _ _ _ _ _ hj hk _ _ _ _ => layer_statement_on_frame h hj hk
theorem layer_statement_at_inner_group {T} (h : ForallSurfaceLayer T) {O : Subgroup X.Q} {n : ℕ} {x : Fin n ⊕ Fin n → O} {χ : O →* SurfacePowerSeriesRing p n}
    (hO : IsOpenCharacteristicSubgroup O) (hx : IsUniversalSurfaceCharacter x χ) : T p X.Q (ka X.j.range) O n x χ := layer_statement_on_frame h le_rfl (frame_j_range_le_chi_ker X) hO hx
theorem exists_Uv_of_UV_of_isOpen (h : UV) (O : Subgroup X.Q) (hO : IsOpen (O : Set X.Q)) : ∃ (n : ℕ) (x : _ → O) (χ : O →* SurfacePowerSeriesRing p n), IsUniversalSurfaceCharacter x χ :=
  automorphism_property_on_frame h le_rfl (frame_j_range_le_chi_ker X) O hO
theorem as_tt (h : TT) (hj : X.j.range ≤ G) (hk : G ≤ X.χ.ker) (O U : Subgroup X.Q) (l : X.F) : IsOpenCharacteristicSubgroup O → ActsIrreduciblyOnLayer p (ka G) O → O ≤ U →
    (∀ f : X.Q → ZMod p, IsZeroExtendedHom U f → ∀ y ∈ O, f y = 0) → IsZeroExtendedHom U l → IsTraceRatioConstantAlong p (ka G) O (fun _ => True) l → l = 0 :=
  coe_image_map_kappa_eq_ka G ▸ automorphism_property_on_frame h hj hk O U l
theorem exists_Du_finsum_conj_eq_mul (h : LayerProjectionFormula) {O U : Subgroup X.Q} {n n' : ℕ} {x : Fin n ⊕ Fin n → O} {x' : Fin n' ⊕ Fin n' → U} {χ : O →* SurfacePowerSeriesRing p n} {χ' : U →* SurfacePowerSeriesRing p n'}
    (hx : IsUniversalSurfaceCharacter x χ) (hx' : IsUniversalSurfaceCharacter x' χ') (hOU : O ≤ U) (hO : O.Normal) : ∃ u : ℂ_[p], ‖u‖ = 1 ∧
    ∀ y ∈ O, (∃ l, IsIntersectionNumberWith p x y l ∧ ∀ v, ‖l v‖ ≤ 1) ∧ ∀ l l', IsIntersectionNumberWith p x y l → IsIntersectionNumberWith p x' y l' → ∀ v ∈ O, ∑ᶠ g : U ⧸ O.subgroupOf U, l (g.out * v * g.out⁻¹) = u * l' v :=
  automorphism_property_on_frame h le_rfl (frame_j_range_le_chi_ker X) O U n n' x x' χ χ' hx hx' hOU hO
theorem Gl_ka_of_relIndex_ne_zero (h : IrreducibleLayersFiniteIndex) {G' : Subgroup X.E} (hj : X.j.range ≤ G') (hG : G' ≤ G) (hk : G ≤ X.χ.ker) (hi : G'.relIndex G ≠ 0) :
    IrreducibleOnCofinalLayers p (ka G) → IrreducibleOnCofinalLayers p (ka G') := by
  rw [← coe_image_map_kappa_eq_ka, ← coe_image_map_kappa_eq_ka]
  refine automorphism_property_on_frame h (hj.trans hG) hk _ (Subgroup.map_mono hG) (conj_range_le_map_kappa hj) fun h0 => hi ?_
  rw [← Subgroup.relIndex_comap] at h0
  exact Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) h0
theorem as_to {O : Subgroup X.Q} {k : O → O} : k ∈ HomologyTrivialStabilizer₂ p (ka G) O ↔ (∃ e ∈ G, ∀ y, (k y : X.Q) = X.κ e y) ∧
    ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y :=
  and_congr_left' ⟨by rintro ⟨_, ⟨e, he, rfl⟩, h⟩; exact ⟨e, he, h⟩, fun ⟨e, he, h⟩ => ⟨_, ⟨e, he, rfl⟩, h⟩⟩
theorem exists_irreducible_layer_le {Q : Type} [Group Q] [TopologicalSpace Q] {S : Set (Q → Q)} (h : IrreducibleOnCofinalLayers p S) (U : Subgroup Q) (hU : IsOpen (U : Set Q)) : ∃ O ≤ U, IsOpenCharacteristicSubgroup O ∧ ActsIrreduciblyOnLayer p S O := by
  obtain ⟨O, h1, h2, h3⟩ := h ⟨U, hU⟩
  exact ⟨O, h1, ⟨O.isOpen, h2⟩, h3⟩
end ProPGrothendieck.IR
