import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Family
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Fibre
import Gln.AnabelianGeometry.CoveringTowers.Surface.Alexander
import Gln.AnabelianGeometry.CoveringTowers.Traces.Interpolant

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

namespace Lefschetz

theorem isOpenIn_normalCore_ker {U : Subgroup X.group} (hU : IsOpenIn U X.kernel)
    {χ : Layer U →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set (Layer U))) :
    IsOpenIn ((χ.comp (Layer.mk U).toMonoidHom).ker.map U.subtype).normalCore X.kernel :=
  ((IsOpenIn.map_subtype (Layer.isOpen_ker_comp_mk_iff.2 hχ)).trans hU).normalCore

theorem hasTrace_interpolant (h : Standing ρ X) {V : Family p X.group} (U : Cover X) {n : X.group}
    (hn : n ∈ layerCentralizer U.subgroup) {K : Crowell p (Layer U.subgroup)}
    (f : Module.End (Iwasawa p (Layer U.subgroup)) K.module)
    (hf : ∀ χ hχ, χ ≠ 1 → n ∈ characterStabilizer (χ.comp (Layer.mk _).toMonoidHom) →
      K.HasFibreTrace f χ hχ (V.member (χ.comp (Layer.mk _).toMonoidHom) n)) :
    HasTrace f (V.interpolant U.subgroup n) := by
  have : V.Interpolates U.subgroup n (K.trace f) := fun χ hχ hne he =>
    (Crowell.hasFibreTrace_trace f hχ hne).unique (hf χ hχ hne he) hne
  exact this.interpolant_eq h hn ▸ K.hasTrace_trace f

end Lefschetz

namespace System.IsAlexander

variable {L : Lift X} {S : System X}

theorem hasFibreTrace (hS : S.IsAlexander L) (hk : 1 ≤ k) (U : Cover X)
    (χ : Layer U.subgroup →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set (Layer U.subgroup)))
    (e : U.normalizer) (hne : χ ≠ 1) (he : e.1 ∈ characterStabilizer (χ.comp (Layer.mk _).toMonoidHom)) :
    (S.complex U).HasFibreTrace ((S.action U).rep e) χ hχ
      (L.family.member (χ.comp (Layer.mk _).toMonoidHom) e) := by
  obtain ⟨e, hy⟩ := e
  obtain ⟨y, rfl⟩ := L.down.surjective e
  obtain ⟨q, hq, hker, hconj⟩ := hS U
  let τ : U.subgroup.comap L.down.hom.toMonoidHom →ₜ* Layer U.subgroup :=
    (Layer.mk _).comp (Profinite.restrict L.down.hom fun _ => id)
  have hτ : (S.complex U).IsAlexanderMap τ q :=
    { scalar_surjective := (Layer.mk_surjective _).comp
        (L.down.hom.toMonoidHom.subgroupComap_surjective _ L.down.surjective)
      scalar_eq_one_iff w :=
        Layer.mk_eq_one_iff.trans (SetLike.ext_iff.1 (L.down.comap_derived_one hk U) w.1)
      surjective := hq
      eq_one_iff := hker
      conj w x x' hx := (hconj w _ x x' hx).trans (S.inner U ⟨_, w.2⟩ _) }
  have hN := Lefschetz.isOpenIn_normalCore_ker U.isOpenIn hχ
  have := (L.down.isOpenIn_comap hN).isTopologicallyFG L.level.isClosed_kernel
  have hcore := ((χ.comp (Layer.mk _).toMonoidHom).ker.map U.subgroup.subtype).normalCore_le
  have hle := hcore.trans (Subgroup.map_subtype_le _)
  have hone (u : U.subgroup) (hu) : χ.comp (Layer.mk _).toMonoidHom u = 1 :=
    (Subgroup.mem_map_iff_mem (x := u) U.subgroup.subtype_injective).1 (hcore hu)
  obtain ⟨_, hfix⟩ := mem_characterStabilizer_layer_iff.1 he
  rw [Family.member, L.eigenspaceTrace_family _ hone]
  refine hτ.hasFibreTrace hχ (U.isClosed.preimage L.down.hom.continuous)
    ((hN.of_le hle U.le_kernel).comap L.down.hom) hne
    (fun x hx => ⟨⟨x, hle hx⟩, hone ⟨_, hle hx⟩ hx, rfl⟩)
    (mem_characterStabilizer_iff.2 ⟨(L.down.mem_normalizer_comap U).2 hy, fun x => ?_⟩) hfix
    ((S.action U).isSemilinear _) (hconj y hy)
  refine .trans (congrArg (fun u => χ (Layer.mk _ u)) (Subtype.ext ?_)) (hfix (τ x))
  change L.down.hom (y * x * y⁻¹) = L.down.hom y * L.down.hom x * (L.down.hom y)⁻¹
  simp

theorem hasTraces (hS : S.IsAlexander L) (h : Standing ρ X) : S.HasTraces L.family.interpolant := fun U => by
  filter_upwards [layerCentralizer_mem_large h U] with n ⟨hn, hid⟩
  obtain ⟨f, hf⟩ := ((S.action U).isSemilinear ⟨n, hn⟩).exists_linearMap (DFunLike.congr_fun hid)
  exact ⟨hn, f, congrFun hf, Lefschetz.hasTrace_interpolant h U ⟨hn, hid⟩ f fun χ hχ =>
    hf ▸ hS.hasFibreTrace h.depth U χ hχ ⟨n, hn⟩⟩

end System.IsAlexander

theorem exists_action_kernel (h : Standing ρ X) (hk : 2 ≤ k) :
    ∃ (K : Crowell p (Layer X.kernel)) (A : K.Action fun e : X.group =>
        Layer.conjugate e fun x hx => Subgroup.Normal.conj_mem inferInstance x hx e),
      (∀ (x : X.kernel) v, A.rep x v = Iwasawa.of p (Layer.mk X.kernel x) • v) ∧
      ∀ V, IsIntegralFamily ρ X V →
        (∀ (χ : Layer X.kernel →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set (Layer X.kernel))),
          χ ≠ 1 → ∀ e ∈ characterStabilizer (χ.comp (Layer.mk _).toMonoidHom),
            K.HasFibreTrace (A.rep e) χ hχ (V.member (χ.comp (Layer.mk _).toMonoidHom) e)) ∧
        ∀ e : X.group, (∀ x : X.kernel, Layer.mk _ (MulAut.conjNormal e x) = Layer.mk _ x) →
          ∃ f : Module.End (Iwasawa p (Layer X.kernel)) K.module,
            (∀ v, f v = A.rep e v) ∧ HasTrace f (V.interpolant X.kernel e) := by
  obtain ⟨K, A, q, -, hq, hinner, hconj⟩ := X.exists_alexander_kernel h.genus hk
  refine ⟨K, A, hinner, fun V hV => (and_iff_left_of_imp fun H e he => ?_).2 fun χ hχ hne e he => ?_⟩
  · obtain ⟨f, hf⟩ := (A.isSemilinear e).exists_linearMap ((Layer.mk_surjective _).forall.2 he)
    exact ⟨f, congrFun hf, Lefschetz.hasTrace_interpolant h (.top X)
      ⟨(Subgroup.normalizer_eq_top X.kernel).ge trivial, Layer.hom_ext he⟩ f fun χ hχ hne he =>
        (congrArg (K.HasFibreTrace · χ hχ _) hf).mpr (H χ hχ hne e he)⟩
  · have hN := Lefschetz.isOpenIn_normalCore_ker (.refl X.kernel) hχ
    have := hN.isTopologicallyFG X.isClosed_kernel
    obtain ⟨_, hfix⟩ := mem_characterStabilizer_layer_iff.1 he
    rw [Family.member, hV.abelian hk _ hN (Subgroup.normal_le_normalCore.2 fun x hx =>
      ⟨⟨x, derived_le X.isClosed_kernel 1 hx⟩,
        (congrArg χ (Layer.mk_eq_one_iff.2 hx)).trans χ.map_one, rfl⟩)]
    exact hq.hasFibreTrace hχ X.isClosed_kernel hN hne (Subgroup.normalCore_le _) he hfix
      (A.isSemilinear e) (hconj e)

end MainClauses.AnabelianReciprocity.Tower
