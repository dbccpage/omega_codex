import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CharacterSeparation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CharactersAndSystems

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin)
open Automorphic (IsChar)
open Automorphic.Curve (extend)

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GaussianFoundations.Ideles (pos)
open scoped Classical

namespace ArtinMaps
variable {E : Type} [Field E] [NumberField E] {M : Model} {P : RealPlace M}

theorem closed {S : Set (M.H E × IC E)} (h : IsClosed S) : IsClosed {u : M.H E | ∃ c, pos c = M.Z.pos u ∧ (u, c) ∈ S} := by
  convert ((isProperMap_id.prodMap CharacterSeparation₂.proper_pos).isClosedMap S h).preimage (continuous_id.prodMk CharacterSeparation₂.isProperMap_positivePart.continuous)
  ext u
  exact ⟨fun ⟨c, a, b⟩ => ⟨_, b, Prod.ext rfl a⟩, fun ⟨⟨u', c⟩, b, a⟩ => ⟨c, congrArg Prod.snd a, (show u' = u from congrArg Prod.fst a) ▸ b⟩⟩

theorem isChar (η : M.H E →ₜ* Circle) : IsChar 1 fun u => (η u : ℂ) := Automorphic.isChar_one_iff.2 ⟨by fun_prop, by simp, by simp⟩

structure IsArtinMap₃ (a : M.H E →ₜ* IC E) : Prop where
  pos : ∀ u, pos (a u) = M.Z.pos u
  char : ∀ (χ : IC E →ₜ* Circle) ξ, M.Tr ξ (heckeCharacterSystem χ) → ∀ u, (χ (a u) : ℂ) = ξ u
  onto : Function.Surjective a
  ker : a.toMonoidHom.ker = (commutator _).topologicalClosure

theorem core (h2 : St_hecke) (x : Cuspidal.Extra M P) (D : Cuspidal.CharacterSystemCorrespondence E M) : ∃ a : M.H E →ₜ* IC E, IsArtinMap₃ a := by
  have T := ((liftingCondition M).rules E).2.2.1
  choose ξ t ch using fun χ : IC E →ₜ* Circle => D.line.2 _ (((h2.2 E).1 _).2 ⟨χ, .rfl⟩)
  have one (χ) : ξ χ 1 = 1 := by simpa using (ch χ).map_one
  have cl (Ξ : Set (IC E →ₜ* Circle)) : IsClosed {z : M.H E × IC E | ∀ χ ∈ Ξ, (χ z.2 : ℂ) = ξ χ z.1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun χ _ => isClosed_eq (by fun_prop) (by fun_prop)
  have fin (Ξ : Finset (IC E →ₜ* Circle)) (u : M.H E) : ∃ c, pos c = M.Z.pos u ∧ ∀ χ ∈ Ξ, (χ c : ℂ) = ξ χ u := by
    let B : Subgroup (M.H E) :=
      { carrier := {u | ∃ c, pos c = M.Z.pos u ∧ ∀ χ ∈ Ξ, (χ c : ℂ) = ξ χ u}
        one_mem' := ⟨1, by simp [GaussianFoundations.Ideles.pos_one, M.Z.pos_one], by simp [one]⟩
        mul_mem' := fun ⟨c, a, b⟩ ⟨c', a', b'⟩ => ⟨c * c', by simp [GaussianFoundations.Ideles.pos_mul, M.Z.pos_mul, a, a'], fun χ h => by simp [(ch χ).map_mul, b χ h, b' χ h]⟩
        inv_mem' := fun {u} ⟨c, a, b⟩ => ⟨c⁻¹, by simp [GaussianFoundations.Ideles.pos_inv, M.Z.pos_inv, a], fun χ h => by
          rw [map_inv, Circle.coe_inv, b χ h]
          exact inv_eq_of_mul_eq_one_right (by rw [← (ch χ).map_mul, mul_inv_cancel, one])⟩ }
    refine CharacterSeparation₂.mem_of_forall_character_eq_one₂ h2 (B := B) (closed (cl Ξ)) (Subgroup.commutator_le.2 fun a _ b _ => ⟨1, by simp [commutatorElement_def, GaussianFoundations.Ideles.pos_one, M.Z.pos_mul, M.Z.pos_inv], fun χ _ => ?_⟩) fun η h => ?_
    · rw [commutatorElement_def, (ch χ).map_mul, (ch χ).map_conj, ← (ch χ).map_mul, mul_inv_cancel, one]
      simp
    · refine Circle.ext (congrFun (x.dense E _ _ _ _ (isChar η) Automorphic.isChar_one ?_) u)
      filter_upwards [x.pos E, (eventually_all_finset Ξ).2 fun χ _ => (t χ).2] with v a b w f
      rw [h w ⟨primeClass v, (GaussianFoundations.Ideles.pos_primeClass v).trans (a w f).symm, fun χ m => by simpa [FunctorialLifts₂.ps, SatakeSystemBackground.ch] using (b χ m w f 1).symm⟩]
      rfl
  have ex (u : M.H E) : ∃ c, pos c = M.Z.pos u ∧ ∀ χ : IC E →ₜ* Circle, (χ c : ℂ) = ξ χ u := by
    simpa [Set.Nonempty] using (CharacterSeparation₂.proper_pos.isCompact_preimage (isCompact_singleton (x := M.Z.pos u))).inter_iInter_nonempty (fun χ : IC E →ₜ* Circle => {c | (χ c : ℂ) = ξ χ u})
      (fun χ => isClosed_eq (by fun_prop) continuous_const) fun Ξ => by simpa [Set.Nonempty] using fin Ξ u
  choose a ps ha using ex
  have ct : Continuous a := continuous_iff_isClosed.2 fun S hS => by
    convert closed ((cl .univ).inter (hS.preimage continuous_snd))
    ext u
    exact ⟨fun h => ⟨_, ps u, fun χ _ => ha u χ, h⟩, fun ⟨c, _, h, h'⟩ => Set.mem_of_eq_of_mem (s := S) (CharacterSeparation₂.ext' h2 fun χ => (ha u χ).trans (h χ trivial).symm : a u = c) h'⟩
  let A : M.H E →ₜ* IC E := ⟨MonoidHom.mk' a fun u w => CharacterSeparation₂.ext' h2 fun χ => by simp [ha, (ch χ).map_mul], ct⟩
  have ca (χ : IC E →ₜ* Circle) (φ) (h : M.Tr φ (heckeCharacterSystem χ)) (u) : (χ (a u) : ℂ) = φ u := by rw [ha, (D.eq _ _ _ _ h (t χ)).1.2 .rfl]
  refine ⟨A, ps, ca, fun c => CharacterSeparation₂.mem h2 (B := A.toMonoidHom.range) ?_ fun χ h => ?_, le_antisymm (fun u hu => ?_) ?_⟩
  · exact (isProperMap_of_comp_of_t2 ct GaussianFoundations.Ideles.continuous_pos ((funext ps : pos ∘ a = _) ▸ CharacterSeparation₂.isProperMap_positivePart)).isClosedMap.isClosed_range
  · rw [((h2.2 E).2 χ).1 1 ((D.eq _ _ _ _ (t χ) (t 1)).1.1 (ContinuousMap.ext fun u => by rw [← ha, ← ha, h (a u) ⟨u, rfl⟩]; rfl))]
    rfl
  · refine CharacterSeparation₂.mem_of_forall_character_eq_one₂ h2 (Subgroup.isClosed_topologicalClosure _) (Subgroup.le_topologicalClosure _) fun η _ => ?_
    obtain ⟨e, te, ce⟩ := D.line.1 ⟨_, (isChar η).continuous⟩ (isChar η)
    obtain ⟨χ, h⟩ := ((h2.2 E).1 e).1 ce
    exact Circle.ext ((ca χ _ ((T.congr _ _ _ te).2 h) u).symm.trans (by rw [show a u = 1 from hu, map_one]))
  · exact Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _) (isClosed_singleton.preimage ct)

variable (a : ∀ (E : Type) [Field E] [NumberField E], M.H E →ₜ* IC E)
abbrev pre : Pre where
  W := M.Z
  gal := M.gal
  a i w := if h : (CharacterSeparation₂.exists_y M i).choose⁻¹ * w * (CharacterSeparation₂.exists_y M i).choose ∈ M.H _ then a _ ⟨_, h⟩ else 1

variable {a} {i : E →+* Qbar} {y : M.Z} (hy : ∀ c, M.gal y (M.ε E c) = i c)
include hy
theorem mem {w : M.Z} : w ∈ (pre a).H i ↔ y⁻¹ * w * y ∈ M.H E := by
  rw [Pre.mem_H, M.mem]
  exact forall_congr' fun c => by rw [← (M.gal y).injective.eq_iff (b := M.ε E c)]; simp [hy]
theorem val {w : M.Z} (h : w ∈ (pre a).H i) : (pre a).a i w = a E ⟨_, (mem hy).1 h⟩ := by
  have s := (CharacterSeparation₂.exists_y M i).choose_spec
  have k : (CharacterSeparation₂.exists_y M i).choose⁻¹ * y ∈ M.H E := (M.mem ..).2 fun c => by simp [hy, ← s c]
  refine (dite_eq_left ((mem s).1 h)).trans ((congrArg _ (Subtype.ext ?_ : _ = ⟨_, k⟩ * ⟨_, (mem hy).1 h⟩ * (⟨_, k⟩ : M.H E)⁻¹)).trans (by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]))
  simp [mul_assoc]

theorem ab (h : IsArtinMap₃ (a E)) : (pre a).Ab i := by
  let κ : M.H E →* M.Z := (MulAut.conj y).toMonoidHom.comp (M.H E).subtype
  have m (u) : κ u ∈ (pre a).H i := (mem hy).2 (by simp [κ, mul_assoc])
  have v (u) : (pre a).a i (κ u) = a E u := (val hy (m u)).trans (congrArg _ (Subtype.ext (by simp [κ, mul_assoc])))
  have r {w} (h : w ∈ (pre a).H i) : ∃ u, κ u = w := ⟨⟨_, (mem hy).1 h⟩, by simp [κ, mul_assoc]⟩
  have e : IsClosedEmbedding κ := ((Homeomorph.mulLeft y).trans (.mulRight y⁻¹)).isClosedEmbedding.comp (Subgroup.isClosed_of_isOpen _ (M.isOpen E)).isClosedEmbedding_subtypeVal
  refine ⟨fun w hw w' hw' => ?_, ?_, fun c => ?_, fun w => ?_, fun z w hw => ?_⟩
  · obtain ⟨u, rfl⟩ := r hw
    obtain ⟨u', rfl⟩ := r hw'
    rw [← map_mul, v, v, v, map_mul]
  · rw [funext fun w : (pre a).H i => val hy w.2]
    refine isProperMap_of_comp_of_t2 (by fun_prop) GaussianFoundations.Ideles.continuous_pos ?_
    convert M.Z.isProperMap_pos.comp (Pre.isClosed_H (F := pre a) (i := i)).isProperMap_subtypeVal using 1
    ext w
    simp [h.pos, M.Z.pos_mul, M.Z.pos_inv]
  · obtain ⟨u, rfl⟩ := h.onto c
    exact ⟨_, m u, v u⟩
  · have : (pre a).H i = Subgroup.map κ ⊤ := le_antisymm (fun w h => (r h).imp fun _ e => ⟨trivial, e⟩) fun _ ⟨u, _, e⟩ => e ▸ m u
    rw [this, ← Subgroup.map_commutator, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe, Subgroup.coe_map, e.closure_image_eq, ← Subgroup.topologicalClosure_coe, ← commutator_def, ← h.ker]
    exact ⟨fun ⟨b, c⟩ => have ⟨u, e⟩ := r b; ⟨u, (v u).symm.trans (e ▸ c), e⟩, fun ⟨u, b, e⟩ => e ▸ ⟨m u, (v u).trans b⟩⟩
  · rw [val hy hw, val (y := z * y) (fun c => by simp [hy]) ((Pre.conj_mem_H z).2 hw)]
    exact congrArg _ (Subtype.ext (by simp [mul_assoc]))
end ArtinMaps

theorem s_artin (c : Cuspidal.St_char) (m : Cuspidal.St_mem) (h2 : St_hecke) : St_artin := fun M P x => by
  choose a h using fun (E : Type) [Field E] [NumberField E] => ArtinMaps.core h2 x (Cuspidal.characterSystemCorrespondenceAllFields_holds c (m M) M P x E)
  have v (E : Type) [Field E] [NumberField E] (u : M.H E) : (ArtinMaps.pre a).a (M.ε E) u = a E u :=
    (ArtinMaps.val (y := 1) (by simp) ((ArtinMaps.mem (y := 1) (by simp)).2 (by simp))).trans (congrArg _ (Subtype.ext (by simp)))
  refine ⟨ArtinMaps.pre a, .id _, ⟨Function.surjective_id, fun _ => rfl, fun z => ?_, fun E _ _ χ ξ t u => ?_⟩, M.onto, fun E _ _ i => ArtinMaps.ab (CharacterSeparation₂.exists_y M i).choose_spec (h E)⟩
  · rw [Pre.pos, Subsingleton.elim (algebraMap ℚ Qbar) (M.ε ℚ)]
    exact (congrArg pos (v ℚ ⟨z, (M.mem ..).2 fun c => by simp⟩)).trans ((h ℚ).pos _)
  · exact (congrArg (fun c => (χ c : ℂ)) (v E u)).trans ((h E).char χ ξ t u)

end GeneralLinearForms.WeilForms
