import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Johnson

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Characters

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}
  {W : Subgroup Φ.group} {A : Type} [AddCommGroup A]

theorem exists_addMonoidHom_eq_one {N : AddSubgroup A} (hN : ∀ a, p • a ∈ N) {a : A} (ha : a ∉ N) :
    ∃ ℓ : A →+ ZMod p, (∀ x ∈ N, ℓ x = 0) ∧ ℓ a = 1 := by
  have exists_dual (V : Type) [AddCommGroup V] [Module (ZMod p) V] {v : V} (hv : v ≠ 0) :=
    Module.Projective.exists_dual_eq_one (ZMod p) hv
  let := QuotientAddGroup.zmodModule hN
  obtain ⟨f, hf⟩ := exists_dual (A ⧸ N) (mt (QuotientAddGroup.eq_zero_iff a).1 ha)
  exact ⟨f.toAddMonoidHom.comp (QuotientAddGroup.mk' N),
    fun x hx => (congrArg f.toAddMonoidHom ((QuotientAddGroup.eq_zero_iff x).2 hx)).trans (map_zero _), hf⟩

structure HasDefect (τ : A →+ A) (y : W → A) (b : W → W → A) : Prop where
  injective : Function.Injective τ
  sq_dvd : ∀ a, ∃ a', p • a = τ (τ a')
  continuous : ∀ ℓ : A →+ ZMod p, Continuous fun u => ℓ (y u)
  map_mul : ∀ u v, y (u * v) = y u + y v + τ (b u v)

variable [W.Normal] {τ : A →+ A} {y : W → A} {b : W → W → A}

private theorem apply_eq_zero (hW : IsOpenIn W (derived Φ.kernel 1)) {w : W}
    (hw : w.1 ∈ normalFrattini p W) (f : W → ZMod p) (hf : Continuous f)
    (h : ∀ u v, f (u * v) = f u + f v) : f w = 0 :=
  (mk f hf h).mem_ker.1 <| (mk f hf h).proPFrattini_le_ker (hW.isClosed (isClosed_derived_kernel Φ 1))
    ((normalFrattini_eq p W).le hw)

theorem HasDefect.exists_eq (hy : HasDefect τ y b) (hW : IsOpenIn W (derived Φ.kernel 1)) {w : W}
    (hw : w.1 ∈ normalFrattini p W) : ∃ a, y w = τ a := by
  by_contra h
  obtain ⟨ℓ, h0, h1⟩ := exists_addMonoidHom_eq_one (p := p) (N := τ.range) (a := y w)
    (fun a => (hy.sq_dvd a).elim fun _ h => ⟨_, h.symm⟩) fun ⟨a, ha⟩ => h ⟨a, ha.symm⟩
  refine one_ne_zero (h1.symm.trans (apply_eq_zero hW hw _ (hy.continuous ℓ) fun u v => ?_))
  rw [hy.map_mul, map_add, map_add, h0 (τ _) ⟨_, rfl⟩, add_zero]

theorem HasDefect.apply_eq_johnson (hy : HasDefect τ y b)
    (hW : IsOpenIn W (derived Φ.kernel 1)) {c : Φ.group} (hc : c ∈ magnusKernel Φ W) (ℓ : A →+ ZMod p)
    (hℓ : ∀ a, ℓ (τ a) = 0) (s t s' t' : DualModule Φ)
    (hb : ∀ u v, ℓ (b u v) = restrict hW.le s u * restrict hW.le t v +
      restrict hW.le s' u * restrict hW.le t' v)
    {u : derived Φ.kernel 1} {w : W} (hw : w.1 = c * u * c⁻¹ * u.1⁻¹) {a : A} (ha : y w = τ a) :
    ℓ a = johnson c s t u + johnson c s' t' u := by
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : A →+ ZMod p, ∀ a, ℓ' (τ a) = ℓ a := by
    by_cases! h0 : ∀ a, ℓ a = 0
    · exact ⟨0, fun a => (h0 a).symm⟩
    obtain ⟨a₁, ha₁⟩ : ∃ a, ℓ a = 1 := h0.elim fun a h => ⟨(ℓ a)⁻¹.val • a, by simp [h]⟩
    obtain ⟨ℓ', h0, h1⟩ := exists_addMonoidHom_eq_one (p := p) (N := ℓ.ker.map τ) (a := τ a₁)
      (fun a => (hy.sq_dvd a).elim fun a' h => ⟨_, hℓ a', h.symm⟩)
      (by rw [AddSubgroup.mem_map_iff_mem hy.injective]; simp [ha₁])
    exact ⟨ℓ', fun a => by simpa [h1, sub_eq_zero] using h0 _ ⟨a - (ℓ a).val • a₁, by simp [ha₁], rfl⟩⟩
  obtain ⟨h, hh⟩ := exists_isCupPrimitive s t
  obtain ⟨h', hh'⟩ := exists_isCupPrimitive s' t'
  have hc' := magnusKernel_mono hW.le hc
  have hw' : MulAut.conjNormal c u * u⁻¹ = Subgroup.inclusion hW.le w := Subtype.ext hw.symm
  rw [johnson_apply_eq hc' hh, johnson_apply_eq hc' hh', hw', ← hℓ', ← ha, ← sub_eq_zero]
  refine apply_eq_zero hW (hw ▸ mem_centralizerModulo.1 hc u (derived_kernel_le Φ 1 u.2))
    (fun w => ℓ' (y w) - (h (Subgroup.inclusion hW.le w) + h' (Subgroup.inclusion hW.le w)))
    ((hy.continuous ℓ').sub ((hh.1.add hh'.1).comp (continuous_inclusion hW.le))) fun u v => ?_
  have e (s : DualModule Φ) (u : W) : restrict hW.le s u = s (Subgroup.inclusion hW.le u) := rfl
  simp only [hy.map_mul, map_add, hℓ', hb, _root_.map_mul, hh.2, hh'.2, e]
  ring

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
