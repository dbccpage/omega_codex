import Gln.AnabelianGeometry.CoveringTowers.Profinite.Large
import Gln.AnabelianGeometry.CoveringTowers.Surface.Layers
import Gln.AnabelianGeometry.CoveringTowers.Traces.Centralizer
import Gln.AnabelianGeometry.CoveringTowers.Traces.Pseudocharacter
import Gln.AnabelianGeometry.CoveringTowers.Traces.Reidemeister

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V : Family p X.group} {n : X.group}

theorem Traces.nontrivial_layer (h : Standing ρ X) (U : Cover X) : Nontrivial (Layer U.subgroup) :=
  let ⟨_, hx⟩ := U.exists_isBasis (one_le_two.trans h.genus) h.depth
  ⟨_, _, hx.ne_one 0⟩

theorem layerCentralizer_mem_large (_ : Standing ρ X) (U : Cover X) :
    (layerCentralizer U.subgroup : Set X.group) ∈ large p X.group :=
  Large.eventually_act_eq_id U.subgroup U.isOpen_normalizer

theorem Family.Interpolates.interpolant_eq {U : Cover X} {a : Iwasawa p (Layer U.subgroup)}
    (ha : V.Interpolates U.subgroup n a) (h : Standing ρ X) (hn : n ∈ layerCentralizer U.subgroup) :
    V.interpolant U.subgroup n = a := by
  have := Traces.nontrivial_layer h U
  refine Iwasawa.ext_eval_ne_one fun χ hχ hχ₁ => ?_
  have hs := layerCentralizer_le_characterStabilizer χ hn
  exact (Classical.epsilon_spec ⟨a, ha⟩ χ hχ hχ₁ hs).trans (ha χ hχ hχ₁ hs).symm

namespace IsIntegralFamily

variable (hV : IsIntegralFamily ρ X V)
include hV

theorem interpolates {U : Subgroup X.group} (hU : IsOpenIn U X.kernel) (e : X.group) :
    V.Interpolates U e (V.interpolant U e) := fun χ hχ hχ₁ he =>
  let ⟨a, ha, _⟩ := hV.exists_interpolates hU (characterStabilizer_le_normalizer _ he)
  Classical.epsilon_spec ⟨a, ha⟩ χ hχ hχ₁ he

theorem eval_interpolant (U : Cover X) (hn : n ∈ layerCentralizer U.subgroup)
    (χ : Layer U.subgroup →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set (Layer U.subgroup))) (hχ₁ : χ ≠ 1) :
    Iwasawa.eval p χ hχ (V.interpolant U.subgroup n) = V.member (χ.comp (Layer.mk _).toMonoidHom) n :=
  hV.interpolates U.isOpenIn n χ hχ hχ₁ (layerCentralizer_le_characterStabilizer χ hn)

variable (h : Standing ρ X)
include h

theorem member_one_eq_augmentation (U : Cover X) (hn : n ∈ layerCentralizer U.subgroup) :
    V.member (1 : U.subgroup →* PadicAlgCl p) n = algebraMap ℤ_[p] _
      (1 + ρ.multiplier (X.proj n) + Iwasawa.augmentation p _ (V.interpolant U.subgroup n)) := by
  obtain ⟨a, ha, h₁⟩ := hV.exists_interpolates U.isOpenIn hn.1
  rw [ha.interpolant_eq h hn, h₁]

theorem continuousOn_interpolant (U : Cover X) :
    ContinuousOn (V.interpolant U.subgroup) (layerCentralizer U.subgroup) := by
  have := Traces.nontrivial_layer h U
  have hc : Continuous fun a (χ : {χ : Layer U.subgroup →* PadicAlgCl p //
      IsOpen (χ.ker : Set (Layer U.subgroup)) ∧ χ ≠ 1}) => Iwasawa.eval p χ.1 χ.2.1 a :=
    continuous_pi fun χ => Iwasawa.continuous_eval_character χ.2.1
  have he := hc.isClosedEmbedding fun a b hab =>
    Iwasawa.ext_eval_ne_one fun χ hχ hχ₁ => congrFun hab ⟨χ, hχ, hχ₁⟩
  refine he.isEmbedding.continuousOn_iff.2 (continuousOn_pi.2 fun ⟨χ, hχ, hχ₁⟩ => ?_)
  exact (hV.continuous_member U.isOpenIn (Layer.isOpen_ker_comp_mk_iff.2 hχ)).continuousOn.congr
    fun n hn => hV.eval_interpolant U hn χ hχ hχ₁

theorem interpolant_mul_left (U : Cover X) (x : U.subgroup) (hn : n ∈ layerCentralizer U.subgroup) :
    V.interpolant U.subgroup (x * n) = Iwasawa.of p (Layer.mk _ x) * V.interpolant U.subgroup n := by
  refine Family.Interpolates.interpolant_eq (fun χ hχ hχ₁ _ => ?_) h
    (mul_mem (le_layerCentralizer _ x.2) hn)
  rw [map_mul, Iwasawa.eval_of, hV.eval_interpolant U hn χ hχ hχ₁,
    hV.member_mul_left U.isOpenIn (Layer.isOpen_ker_comp_mk_iff.2 hχ)]
  rfl

theorem interpolant_conjugate (U U₀ : Cover X) (e : X.group)
    (he : ∀ x, x ∈ U.subgroup ↔ e * x * e⁻¹ ∈ U₀.subgroup) (hn : n ∈ layerCentralizer U.subgroup) :
    V.interpolant U₀.subgroup (e * n * e⁻¹) =
      Iwasawa.map p (Layer.conjugate e fun x => (he x).1) (V.interpolant U.subgroup n) := by
  refine Family.Interpolates.interpolant_eq (fun χ hχ hχ₁ _ => ?_) h (conj_mem_layerCentralizer e he hn)
  rw [Iwasawa.eval_map, hV.eval_interpolant U hn]
  · exact (hV.member_conj U.isOpenIn (Layer.isOpen_ker_comp_mk_iff.2 (Iwasawa.isOpen_ker_comp hχ _))
      e he (fun _ => by rfl) n).symm
  · exact fun h₁ => hχ₁ (MonoidHom.ext
      ((Layer.conjugateEquiv e he).surjective.forall.2 (DFunLike.congr_fun h₁)))

theorem interpolant_conj (U : Cover X) (e : U.normalizer) (hn : n ∈ layerCentralizer U.subgroup) :
    V.interpolant U.subgroup (e * n * (e : X.group)⁻¹) =
      Iwasawa.map p (Layer.act U.subgroup e) (V.interpolant U.subgroup n) :=
  hV.interpolant_conjugate h U U e e.2 hn

theorem isPseudocharacter_interpolant (U : Cover X) {C : Subgroup X.group}
    (hC : C ≤ layerCentralizer U.subgroup) :
    IsPseudocharacter ((2 * g - 2) * U.subgroup.relIndex X.kernel)
      fun n : C => V.interpolant U.subgroup n := by
  have := Traces.nontrivial_layer h U
  refine .of_forall (fun χ : {χ : Layer U.subgroup →* PadicAlgCl p //
      IsOpen (χ.ker : Set (Layer U.subgroup)) ∧ χ ≠ 1} => (Iwasawa.eval p χ.1 χ.2.1).toRingHom)
    (fun a ha => Iwasawa.ext_eval_ne_one fun χ hχ hχ₁ => (ha ⟨χ, hχ, hχ₁⟩).trans (map_zero _).symm)
    fun ⟨χ, hχ, hχ₁⟩ => ?_
  obtain ⟨r, -, hr⟩ := hV.exists_representation U.isOpenIn (Layer.isOpen_ker_comp_mk_iff.2 hχ)
    (mt Layer.comp_mk_eq_one_iff.1 hχ₁) rfl
  exact ⟨r.toMonoidHom.comp (Subgroup.inclusion (hC.trans (layerCentralizer_le_characterStabilizer χ))),
    fun n => (hr _).symm.trans (hV.eval_interpolant U (hC n.2) χ hχ hχ₁).symm⟩

end IsIntegralFamily

end MainClauses.AnabelianReciprocity.Tower
