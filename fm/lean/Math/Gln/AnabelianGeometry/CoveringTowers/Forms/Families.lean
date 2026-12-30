import Gln.AnabelianGeometry.CoveringTowers.Forms.TypeSteps
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Homology
import Gln.AnabelianGeometry.CoveringTowers.Traces.Member

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms

open Function Topology

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {Φ : Extension (SurfaceGroup p g) G}

section Agree

variable {V W W' : Family p X.group}

theorem agree_symm (h : Agree X V W) : Agree X W V := fun N _ hN => (h N hN).symm

theorem isGenericTwist_refl (V : Family p X.group) : IsGenericTwist X V V :=
  fun _ => ⟨∅, by simp, fun _ _ _ => ⟨1, fun _ => (one_mul _).symm⟩⟩

theorem isGenericTwist_congr {V' : Family p X.group} (h : IsGenericTwist X V W) (hV : Agree X V V')
    (hW : Agree X W W') : IsGenericTwist X V' W' := fun U => by
  obtain ⟨S, hS, h⟩ := h U
  refine ⟨S, hS, fun χ hχ hx => ?_⟩
  simpa only [hV.member_eq U.isOpenIn hχ, hW.member_eq U.isOpenIn hχ] using h χ hχ hx

theorem isUnimodular_congr {X : Level p g 1 G} {V W : Family p X.group} (h : IsUnimodular ρ X V)
    (hV : Agree X V W) : IsUnimodular ρ X W := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun χ hχ => hV.member_eq (.refl _) hχ ▸ h χ hχ⟩

theorem continuous_of_character {t : X.group → PadicAlgCl p} {N : Subgroup X.group}
    (h : ∃ (n : ℕ) (r : X.group →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      (∀ x ∈ N, r x = 1) ∧ ∀ e, t e = (r e).trace) : Continuous t := by
  obtain ⟨_, r, -, h⟩ := h
  exact r.continuous.matrix_trace.congr fun e => (h e).symm

end Agree

abbrev centralizerOrder (N : Subgroup X.group) [N.Normal] (e : X.group) : ℕ :=
  Nat.card ↥(X.kernel.map (QuotientGroup.mk' N) ⊓ .centralizer {(e : X.group ⧸ N)})

omit [Fact p.Prime] in
theorem centralizerOrder_ne_zero {N : Subgroup X.group} [N.Normal] (hN : IsOpenIn N X.kernel)
    (e : X.group) : centralizerOrder N e ≠ 0 := by
  refine ne_zero_of_dvd_ne_zero ?_ (Subgroup.card_dvd_of_le inf_le_left)
  rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  exact hN.relIndex_ne_zero X.isClosed_kernel

omit [Fact p.Prime] in
theorem isLocallyConstant_centralizerOrder {N : Subgroup X.group} [N.Normal]
    (hN : IsOpenIn N X.kernel) : IsLocallyConstant (centralizerOrder N) := by
  obtain ⟨M, hM⟩ := hN.exists_openNormal_commutator_le
  refine (IsLocallyConstant.iff_exists_open _).2 fun e =>
    ⟨(e⁻¹ * ·) ⁻¹' M.toSubgroup, M.isOpen.preimage (by fun_prop), by simp, fun e' he => ?_⟩
  refine congrArg (fun H : Subgroup _ => Nat.card H) (Subgroup.ext fun y => and_congr_right ?_)
  rintro ⟨x, hx, rfl⟩
  have h : Commute ((e : X.group ⧸ N)⁻¹ * e') x := commutatorElement_eq_one_iff_commute.1
    ((QuotientGroup.eq_one_iff _).2 (hM (Subgroup.commutator_mem_commutator he hx)))
  refine Subgroup.mem_centralizer_singleton_iff.trans
    (Iff.trans ⟨fun h' => ?_, fun h' => ?_⟩ Subgroup.mem_centralizer_singleton_iff.symm)
  · simpa using (Commute.mul_right h' h.symm.inv_right).eq
  · simpa using (Commute.mul_right h' h.symm).eq

theorem family_apply {Δ : Type} [Group Δ] [TopologicalSpace Δ] {Y : Extension Δ G} (f : Y.Surjection X)
    (N : Subgroup X.group) [N.Normal] (y : Y.group) :
    f.family p N (f.hom y) = homologyTrace p (N.comap f.hom.toMonoidHom) y := by
  have h : surjInv f.surjective (f.hom y) * y⁻¹ ∈ N.comap f.hom.toMonoidHom := by
    simp [surjInv_eq f.surjective]
  simpa [Extension.Surjection.family] using homologyTrace_mul_of_mem (p := p) h y

omit [Fact p.Prime] in
theorem exists_chain_from {P : ∀ X : Level p g 1 G, Φ.Surjection X → Prop} (h : ∃ X f, P X f) :
    ∃ (C : Chain p g G) (c : C.Cone Φ), P (C.level 0) (c.toLevel 0) := by
  obtain ⟨X, f, h⟩ := h
  choose Y a using Φ.exists_level
  let Z : ∀ k, Σ X : Level p g (k + 1) G, Φ.Surjection X
    | 0 => ⟨X, f⟩
    | k + 1 => ⟨Y (k + 2), (a _).some⟩
  have (k : ℕ) := (Z (k + 1)).2.exists_factor (Z k).2 <| by
    simp only [Extension.Surjection.ker_eq_derived_of_surface]
    exact derived_antitone Φ.isClosed_kernel (Nat.le_succ _)
  choose d hd using this
  exact ⟨⟨fun k => (Z k).1, d⟩, ⟨fun k => (Z k).2, hd⟩, h⟩

variable {C : Chain p g G} (c : C.Cone Φ)

theorem agree_cone (k : ℕ) : Agree (C.level k) ((C.down k).family p) ((c.toLevel k).family p) := by
  intro N _ hN
  funext e
  obtain ⟨y, rfl⟩ := (c.toLevel k).surjective e
  have h : (N.comap (C.down k).hom.toMonoidHom).comap (c.toLevel (k + 1)).hom.toMonoidHom =
      N.comap (c.toLevel k).hom.toMonoidHom := by
    ext
    simp [c.compatible]
  rw [family_apply, ← c.compatible, family_apply, ← h]
  refine (homologyTrace_comap _ (c.toLevel (k + 1)).surjective
    (((C.down k).isOpenIn_comap hN).isClosed (C.level (k + 1)).isClosed_kernel) ?_ y).symm
  rw [h, Extension.Surjection.ker_eq_derived_of_surface, ← derived_derived _ (k + 1) 1,
    ← (c.toLevel k).ker_eq_derived_of_surface]
  exact derived_mono (Subgroup.ker_le_comap _ _) 1

theorem exists_eq_comap {N : Subgroup Φ.group} [N.Normal] (hN : IsOpenIn N Φ.kernel) :
    ∃ (k : ℕ) (M : Subgroup (C.level k).group), M.Normal ∧ IsOpenIn M (C.level k).kernel ∧
      M.comap (c.toLevel k).hom.toMonoidHom = N := by
  obtain ⟨e⟩ := Φ.nonempty_equiv
  have : IsProP p Φ.kernel := .of_surjective p (e.symm : SurfaceGroup p g →ₜ* Φ.kernel) e.symm.surjective
  obtain ⟨U, hU⟩ := hN.exists_openNormal
  obtain ⟨k, hk⟩ := IsProP.exists_derived_le p Φ.isClosed_kernel U.isOpen
  refine ⟨k, _, Subgroup.Normal.map ‹_› _ (c.toLevel k).surjective, (c.toLevel k).isOpenIn_map hN,
    Subgroup.comap_map_eq_self ?_⟩
  rw [Extension.Surjection.ker_eq_derived_of_surface]
  exact (derived_antitone Φ.isClosed_kernel k.le_succ).trans
    ((le_inf hk (derived_le Φ.isClosed_kernel k)).trans hU)

end MainClauses.AnabelianReciprocity.Tower.Forms
