import Gln.AnabelianGeometry.CoveringTowers.Crowell.Realization
import Gln.AnabelianGeometry.CoveringTowers.Generic.Twist
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Monsky
import Gln.AnabelianGeometry.CoveringTowers.Surface.Main
import Gln.AnabelianGeometry.CoveringTowers.Traces.Interpolant

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Generic

open Filter

variable {p : ℕ} [Fact p.Prime]

theorem generically_iff {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {U : Subgroup E} {P : (U →* PadicAlgCl p) → Prop} :
    Generically U P ↔ ∃ S : Finset (Layer U), 1 ∉ S ∧ ∀ χ : Layer U →* PadicAlgCl p,
      IsOpen (χ.ker : Set (Layer U)) → (∀ x ∈ S, χ x ≠ 1) → P (χ.comp (Layer.mk U).toMonoidHom) := by
  classical
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S.image (Layer.mk U), fun hone => ?_, fun χ hχ hχS =>
      h _ (Layer.isOpen_ker_comp_mk_iff.2 hχ) fun x hx => hχS _ (Finset.mem_image_of_mem _ hx)⟩
    obtain ⟨x, hx, hx₁⟩ := Finset.mem_image.1 hone
    exact hS x hx (Layer.mk_eq_one_iff.1 hx₁)
  · rintro ⟨S, hS, h⟩
    obtain ⟨S, -, rfl⟩ := (Finset.subset_set_image_iff (s := .univ) (t := S) (f := Layer.mk U)).1
      (by simp [(Layer.mk_surjective U).range_eq])
    refine ⟨S, fun x hx hx₁ => hS (Finset.mem_image.2 ⟨x, hx, Layer.mk_eq_one_iff.2 hx₁⟩),
      fun χ hχ hχS => ?_⟩
    obtain ⟨χ, hχ', rfl⟩ := Layer.exists_character χ hχ
    exact h χ hχ' (Finset.forall_mem_image.2 hχS)

variable {g k : ℕ} {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {X : Level p g k G}
  {V W : Family p X.group} {U : Cover X} (h : Standing ρ X)

include h

theorem exists_finset_ne_one {S : Finset (Layer U.subgroup)} (hS : 1 ∉ S) :
    ∃ S' : Finset (Layer U.subgroup), 1 ∉ S' ∧ ∀ χ : Layer U.subgroup →* PadicAlgCl p,
      (∀ x ∈ S', χ x ≠ 1) → χ ≠ 1 ∧ ∀ x ∈ S, χ x ≠ 1 := by
  classical
  obtain ⟨x, e, he⟩ := (layerStep h).1 U
  have hx : 1 ≠ x 0 := fun hx => by simpa [← hx] using (he 0).symm
  refine ⟨insert (x 0) S, by simp [hS, hx], fun χ hχ => ?_⟩
  rw [Finset.forall_mem_insert] at hχ
  exact ⟨fun hχ₁ => hχ.1 (hχ₁ ▸ rfl), hχ.2⟩

variable (hV : IsIntegralFamily ρ X V)

include hV

theorem exists_finset_span_eq_top (R : Realization (V.interpolant U.subgroup)) {s : Set X.group}
    (hs : s ∈ large p X.group) {n : ℕ} (hn : n = (2 * g - 2) * U.subgroup.relIndex X.kernel) :
    ∃ S : Finset (Layer U.subgroup), 1 ∉ S ∧ ∀ χ : Layer U.subgroup →* PadicAlgCl p,
      IsOpen (χ.ker : Set (Layer U.subgroup)) → (∀ x ∈ S, χ x ≠ 1) → χ ≠ 1 ∧
        ∃ r : characterStabilizer (χ.comp (Layer.mk _).toMonoidHom) →ₜ*
            Matrix (Fin n) (Fin n) (PadicAlgCl p),
          Submodule.span (PadicAlgCl p) (r '' (Subtype.val ⁻¹' s)) = ⊤ ∧
            ∀ e, (r e).trace = V.member (χ.comp (Layer.mk _).toMonoidHom) e := by
  have := R.complex.isFree
  obtain rfl : n = R.complex.rank - 2 := by
    obtain ⟨b, hb⟩ := (layerStep h).1 U
    rw [R.complex.rank_eq_card hb, Fintype.card_fin, hn, Nat.add_sub_cancel]
  obtain ⟨f, hf, hdet⟩ := (R.good _ (inter_mem hs (layerCentralizer_mem_large h U))).exists_det_ne_zero
  choose x hx hxf using hf
  simp only [← hxf, ← map_mul, R.trace_rep] at hdet
  obtain ⟨S, hS, hmonsky⟩ := Iwasawa.exists_finset_eval_ne_zero hdet
  obtain ⟨S', hS', hSS'⟩ := exists_finset_ne_one h hS
  refine ⟨S', hS', fun χ hχ hχS' => ?_⟩
  obtain ⟨hχ₁, hχS⟩ := hSS' χ hχS'
  obtain ⟨r, -, hr⟩ := hV.exists_representation U.isOpenIn (Layer.isOpen_ker_comp_mk_iff.2 hχ)
    (mt Layer.comp_mk_eq_one_iff.1 hχ₁) hn
  refine ⟨hχ₁, r, ?_, fun e => (hr e).symm⟩
  rw [Set.image_eq_range, Burnside.span_eq_top_iff_discriminant_ne_zero]
  refine ⟨fun i => ⟨⟨x i, layerCentralizer_le_characterStabilizer χ (hx i).2⟩, (hx i).1⟩,
    ne_of_eq_of_ne ?_ (hmonsky χ hχ hχS)⟩
  rw [AlgHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  rw [Matrix.of_apply, ← map_mul, ← hr]
  exact (hV.eval_interpolant U (mul_mem (hx i).2 (hx j).2) χ hχ hχ₁).symm

theorem generically_isIrreducibleCharacter (R : Realization (V.interpolant U.subgroup)) :
    Generically U.subgroup fun χ => IsIrreducibleCharacter (characterStabilizer χ)
      ((2 * g - 2) * U.subgroup.relIndex X.kernel) (V.member χ) := by
  obtain ⟨S, hS, hspan⟩ := exists_finset_span_eq_top h hV R univ_mem rfl
  refine generically_iff.2 ⟨S, hS, fun χ hχ hχS => ?_⟩
  obtain ⟨-, r, hr, htrace⟩ := hspan χ hχ hχS
  exact ⟨r, by rwa [Set.preimage_univ, Set.image_univ] at hr, fun e => (htrace e).symm⟩

variable (hW : IsIntegralFamily ρ X W)

include hW

theorem generically_twist (R : Realization (W.interpolant U.subgroup))
    (heq : V.interpolant U.subgroup =ᶠ[large p X.group] W.interpolant U.subgroup) :
    Generically U.subgroup fun χ => ∃ ψ : characterStabilizer χ →ₜ* PadicAlgCl p,
      ∀ e : characterStabilizer χ, V.member χ e = ψ e * W.member χ e := by
  obtain ⟨C, _, -, hC, hle⟩ := Large.exists_subgroup (inter_mem heq (layerCentralizer_mem_large h U))
  obtain ⟨S, hS, hspan⟩ := exists_finset_span_eq_top h hW R hC rfl
  refine generically_iff.2 ⟨S, hS, fun χ hχ hχS => ?_⟩
  obtain ⟨hχ₁, r, hr, htrace⟩ := hspan χ hχ hχS
  obtain ⟨r', -, htrace'⟩ := hV.exists_representation U.isOpenIn (Layer.isOpen_ker_comp_mk_iff.2 hχ)
    (mt Layer.comp_mk_eq_one_iff.1 hχ₁) rfl
  obtain ⟨ψ, hψ⟩ := exists_twist_of_trace_eq r r' (C.subgroupOf _) hr fun c hc => by
    obtain ⟨hVW, hc⟩ := hle (Subgroup.mem_subgroupOf.1 hc)
    rw [htrace, ← htrace', ← hV.eval_interpolant U hc χ hχ hχ₁, ← hW.eval_interpolant U hc χ hχ hχ₁]
    exact congrArg _ hVW
  exact ⟨ψ, fun e => by rw [htrace', hψ, htrace]⟩

theorem eventuallyEq_of_isGenericTwist (htwist : IsGenericTwist X V W) (U : Cover X) :
    V.interpolant U.subgroup =ᶠ[large p X.group] W.interpolant U.subgroup := by
  have : IsFree p (Layer U.subgroup) := ⟨_, (layerStep h).1 U⟩
  obtain ⟨S, hS, hψ⟩ := generically_iff.1 (htwist U)
  obtain ⟨S', hS', hSS'⟩ := exists_finset_ne_one h hS
  have hlarge := layerCentralizer_mem_large h U
  filter_upwards [hlarge, Large.derived_mem hlarge 1] with n hn hn'
  refine Iwasawa.ext_eval_generic S' hS' fun χ hχ hχS' => ?_
  obtain ⟨hχ₁, hχS⟩ := hSS' χ hχS'
  obtain ⟨ψ, hψ⟩ := hψ χ hχ hχS
  have hle := layerCentralizer_le_characterStabilizer χ
  rw [hV.eval_interpolant U hn χ hχ hχ₁, hW.eval_interpolant U hn χ hχ hχ₁, hψ ⟨n, hle hn⟩,
    Layer.apply_eq_one ψ (derived_mono hle 1 hn'), one_mul]

end MainClauses.AnabelianReciprocity.Tower.Generic
