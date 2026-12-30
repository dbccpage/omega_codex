import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Coordinates
import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Nilpotent

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Span

open scoped commutatorElement

section Cocycles

variable (p : ℕ) [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] (Q N W : Subgroup E)

def inducedCocycles : Submodule (ZMod p) (Q → ZMod p) where
  carrier := {f | Continuous f ∧ ∀ x w : Q, w.1 ∈ W → f (x * w) = f x + f w}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x w hw => by simp only [Pi.add_apply, h.2 x w hw, h'.2 x w hw]; ring⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun x w hw => by simp [h.2 x w hw, mul_add]⟩

def inflatedCocycles : Submodule (ZMod p) (inducedCocycles p Q W) where
  carrier := {f | ∀ x w : Q, w.1 ∈ N → f.1 (x * w) = f.1 x}
  zero_mem' _ _ _ := rfl
  add_mem' h h' x w hw := congrArg₂ (· + ·) (h x w hw) (h' x w hw)
  smul_mem' c _ h x w hw := congrArg (c * ·) (h x w hw)

variable [IsTopologicalGroup E]

variable {p W} in
theorem exists_inducedCocycle [CompactSpace E] [TotallyDisconnectedSpace E] (s : Characters p W) :
    ∃ f : inducedCocycles p Q W, ∀ (x w : Q) (hw : w.1 ∈ W), f.1 (x * w) = f.1 x + s ⟨w, hw⟩ := by
  obtain ⟨U, hU⟩ := s.isOpenIn_ker.exists_openNormal
  let φ := (QuotientGroup.mk' U.toSubgroup).comp W.subtype
  have (a : E ⧸ U.toSubgroup) : ∃ w, φ w = (a : _ ⧸ φ.range).out⁻¹ * a :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (a : _ ⧸ φ.range))
  choose v hv using this
  have key (x w : E) (hw : w ∈ W) : s (v (x * w : E)) = s (v x) + s ⟨w, hw⟩ := by
    have : φ (v (x * φ ⟨w, hw⟩)) = φ (v x * ⟨w, hw⟩) := by
      rw [map_mul, hv, hv, QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.2 ⟨_, rfl⟩), mul_assoc]
    rw [← s.map_mul, ← neg_add_eq_zero, ← s.map_inv, ← s.map_mul, ← s.mem_ker]
    exact hU ⟨QuotientGroup.eq.1 this, SetLike.coe_mem _⟩
  refine ⟨⟨fun x => s (v x.1) - s (v (1 : E)), ?_, fun x w hw => ?_⟩, fun x w hw => ?_⟩
  · exact (continuous_of_discreteTopology (f := fun a => s (v a) - s (v (1 : E)))).comp
      (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  · have := key 1 w hw
    rw [one_mul] at this
    simp only [Subgroup.coe_mul, key x w hw, this]
    ring
  · simp only [Subgroup.coe_mul, key x w hw]
    ring

variable [W.Normal]

def deckAction : Representation (ZMod p) Q (inducedCocycles p Q W) where
  toFun y :=
    { toFun f := ⟨fun x => f.1 (x * y) - f.1 y, by have := f.2.1; fun_prop, fun x w hw => by
        have h z := f.2.2 z (y⁻¹ * w * y) (‹W.Normal›.conj_mem' _ hw _)
        have h₁ := h (x * y)
        have h₂ := h y
        simp only [mul_assoc, mul_inv_cancel_left] at h₁ h₂ ⊢
        linear_combination h₁ - h₂⟩
      map_add' _ _ := Subtype.ext (funext fun _ => add_sub_add_comm ..)
      map_smul' _ _ := Subtype.ext (funext fun _ => (mul_sub ..).symm) }
  map_one' := by ext f x; simpa using f.2.2 1 1 W.one_mem
  map_mul' _ _ := by ext; simp [mul_assoc]

theorem deckAction_apply (y x : Q) (f : inducedCocycles p Q W) :
    (deckAction p Q W y f).1 x = f.1 (x * y) - f.1 y := rfl

variable [Q.Normal]

def cocycleAction : Representation (ZMod p) E (inducedCocycles p Q W) where
  toFun e :=
    { toFun f := ⟨fun x => f.1 (MulAut.conjNormal e⁻¹ x),
        f.2.1.comp (Continuous.subtype_mk (by fun_prop : Continuous fun x : Q => e⁻¹ * x * e⁻¹⁻¹) _),
        fun x w hw => (congrArg f.1 (map_mul ..)).trans (f.2.2 _ _ (‹W.Normal›.conj_mem _ hw _))⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

theorem cocycleAction_apply (e : E) (x : Q) (f : inducedCocycles p Q W) :
    (cocycleAction p Q W e f).1 x = f.1 (MulAut.conjNormal e⁻¹ x) := rfl

variable {p Q N W} {c : E}

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem exists_conjNormal_eq_mul (hc : c ∈ centralizerModulo Q W) (x : Q) :
    ∃ w : Q, w.1 ∈ W ∧ MulAut.conjNormal c x = x * w :=
  ⟨_, ‹W.Normal›.mem_comm (mem_centralizerModulo.1 hc x x.2), (mul_inv_cancel_left x _).symm⟩

theorem cocycleAction_of_mem_inflated (hW : W ≤ N) (hc : c ∈ centralizerModulo Q W) {f : inducedCocycles p Q W}
    (hf : f ∈ inflatedCocycles p Q N W) : cocycleAction p Q W c f = f := by
  ext x
  obtain ⟨w, hw, e⟩ := exists_conjNormal_eq_mul (inv_mem hc) x
  rw [cocycleAction_apply, e, hf x w (hW hw)]

variable (p) (hN : N ≤ Q) (hW : W ≤ N)

def flagAction : centralizerModulo Q W →*
    flagRing ((deckAction p Q W).comp (Subgroup.inclusion hN)) (inflatedCocycles p Q N W) :=
  ((cocycleAction p Q W).comp (Subgroup.subtype _)).codRestrict _ fun c => ⟨fun y f => by
    ext x
    obtain ⟨w, hw, e⟩ := exists_conjNormal_eq_mul (inv_mem c.2) (Subgroup.inclusion hN y)
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, deckAction_apply, cocycleAction_apply, map_mul, e,
      ← mul_assoc, f.2.2 _ w hw, add_sub_add_right_eq_sub],
    fun f hf => Set.mem_of_eq_of_mem (cocycleAction_of_mem_inflated hW c.2 hf) hf⟩

variable {p}

theorem flagAction_sub_one_pow_mem [N.Normal] (c : centralizerModulo Q W) {k : ℕ} (hk : k ≠ 0)
    (h : (Characters.act c.1 - 1 : Module.End (ZMod p) (Characters p N)) ^ k = 0) :
    (flagAction p hN hW c - 1) ^ k ∈ flagIdeal _ _ := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · have add (x : Q) (w : N) : f.1 (x * Subgroup.inclusion hN w) = f.1 x + f.1 (Subgroup.inclusion hN w) :=
      sub_eq_iff_eq_add.1 (congrArg (·.1 x) (hf w))
    let s : Characters p N := .mk (fun w => f.1 (Subgroup.inclusion hN w))
      (f.2.1.comp (continuous_inclusion hN)) fun x => add (Subgroup.inclusion hN x)
    have key (n : ℕ) (x w : Q) (hw : w.1 ∈ N) : (((cocycleAction p Q W c - 1) ^ n) f).1 (x * w) =
        (((cocycleAction p Q W c - 1) ^ n) f).1 x +
          ((Characters.act c.1 - 1 : Module.End (ZMod p) (Characters p N)) ^ n) s ⟨w, hw⟩ := by
      induction n generalizing x w with
      | zero => exact add x ⟨w, hw⟩
      | succ n ih =>
        simp only [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
          Submodule.coe_sub, Pi.sub_apply, cocycleAction_apply, map_mul, Characters.sub_apply]
        rw [ih x w hw, ih _ (MulAut.conjNormal c.1⁻¹ w) (‹N.Normal›.conj_mem _ hw _)]
        exact add_sub_add_comm ..
    exact fun x w hw => (key k x w hw).trans (by rw [h]; exact add_zero _)
  · change ((cocycleAction p Q W c - 1) ^ k) f = 0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [pow_succ, cocycleAction_of_mem_inflated hW c.2 hf]

omit [Q.Normal] in
theorem isOpen_ker_deckAction (hW : IsOpenIn W N) :
    IsOpen (((deckAction p Q W).comp (Subgroup.inclusion hN)).ker : Set N) := by
  refine Subgroup.isOpen_mono (fun w hw => MonoidHom.mem_ker.2 ?_) hW.isOpen
  ext f x
  exact sub_eq_iff_eq_add.2 (f.2.2 x (Subgroup.inclusion hN w) hw)

include hN in
theorem exists_cocycleAction_eq_one [N.Normal] [CompactSpace N] [IsProP p N] (hW : IsOpenIn W N) (P : E → Prop)
    (start : ∃ c ∈ centralizerModulo Q W, P c ∧ (Characters.act c : Module.End (ZMod p) (Characters p N)) = 1)
    (step : ∀ c, P c → ∃ γ ∈ centralizerModulo Q W, P ⁅γ, ⁅γ, ⁅γ, c⁆⁆⁆ ∧
      (Characters.act γ - 1 : Module.End (ZMod p) (Characters p N)) ^ 2 = 0) :
    ∃ c ∈ centralizerModulo Q W, P c ∧ cocycleAction p Q W c = 1 := by
  have key := exists_val_eq_one (V := inducedCocycles p Q W) (flagAction p hN hW.le) (isOpen_ker_deckAction hN hW)
    (P ·.1)
  obtain ⟨c, hc, hP, h₁⟩ := start
  have h₁ := flagAction_sub_one_pow_mem (p := p) hN hW.le ⟨c, hc⟩ one_ne_zero (by rw [h₁, sub_self, pow_one])
  obtain ⟨c, hP, h⟩ := key ⟨⟨c, hc⟩, hP, h₁⟩ fun c hP => by
    obtain ⟨γ, hγ, hP, h₂⟩ := step c hP
    have h₂ := flagAction_sub_one_pow_mem hN hW.le ⟨γ, hγ⟩ two_ne_zero h₂
    exact ⟨⟨γ, hγ⟩, hP, h₂⟩
  exact ⟨c, c.2, hP, h⟩

theorem commutator_mem_of_cocycleAction [CompactSpace E] [TotallyDisconnectedSpace E]
    (hW : IsClosed (W : Set E)) (hc : c ∈ centralizerModulo Q W) (h : cocycleAction p Q W c = 1) (x : Q) :
    c * x * c⁻¹ * x.1⁻¹ ∈ proPFrattini p W := by
  have hw := mem_centralizerModulo.1 hc x x.2
  refine (Characters.mem_proPFrattini_iff (x := ⟨_, hw⟩) hW).2 fun s => ?_
  obtain ⟨f, hf⟩ := exists_inducedCocycle Q s
  have e : f.1 (MulAut.conjNormal c x)⁻¹ = f.1 x⁻¹ := by
    simpa [h] using cocycleAction_apply p Q W c (MulAut.conjNormal c x)⁻¹ f
  have := hf (MulAut.conjNormal c x)⁻¹ (MulAut.conjNormal c x * x⁻¹) hw
  rw [inv_mul_cancel_left, e] at this
  exact left_eq_add.1 this

end Cocycles

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

theorem exists_mem_magnusKernel (h : Setting ρ Φ) (W : Subgroup Φ.group) [W.Normal]
    (hW : IsOpenIn W (derived Φ.kernel 1)) (P : Φ.group → Prop)
    (start : ∀ O : OpenSubgroup Φ.group, ∃ c ∈ magnusKernel Φ (derived Φ.kernel 1) ⊓ O.toSubgroup, P c)
    (step : ∀ O : OpenSubgroup Φ.group, ∀ c ∈ magnusKernel Φ (derived Φ.kernel 1), P c →
      ∃ γ ∈ O, ρ.hom (Φ.proj γ) = 1 ∧ (Characters.act γ - 1 : Module.End (ZMod p) (DualModule Φ)) ^ 2 = 0 ∧
        P ⁅γ, ⁅γ, ⁅γ, c⁆⁆⁆) :
    ∃ c ∈ magnusKernel Φ W, P c := by
  obtain ⟨U, hU⟩ := hW.exists_openNormal
  have mem {e : Φ.group} (hu : e ∈ U) (he : e ∈ torelli Φ) : e ∈ centralizerModulo Φ.kernel W :=
    mem_centralizerModulo.2 fun x hx => hU
      ⟨mem_centralizerModulo.1 (le_centralizerModulo Φ.kernel U.toSubgroup hu) x hx, mem_centralizerModulo.1 he x hx⟩
  refine (exists_cocycleAction_eq_one (p := p) (derived_kernel_le Φ 1) hW
    (fun c => c ∈ magnusKernel Φ (derived Φ.kernel 1) ∧ P c) ?_ ?_).elim fun c hc =>
      ⟨c, mem_magnusKernel.2 fun x hx => commutator_mem_of_cocycleAction
        (hW.isClosed (isClosed_derived_kernel Φ 1)) hc.1 hc.2.2 ⟨x, hx⟩, hc.2.1.2⟩
  · obtain ⟨c, ⟨hc, hu⟩, hP⟩ := start U.toOpenSubgroup
    exact ⟨c, mem hu (magnusKernel_le_torelli Φ hc), ⟨hc, hP⟩, LinearMap.ext (act_of_mem_magnusKernel hc)⟩
  · rintro c ⟨hc, hP⟩
    obtain ⟨γ, hu, hγ, h₂, hP⟩ := step U.toOpenSubgroup c hc hP
    have comm {x : Φ.group} (hx : x ∈ magnusKernel Φ (derived Φ.kernel 1)) :
        ⁅γ, x⁆ ∈ magnusKernel Φ (derived Φ.kernel 1) :=
      mul_mem (Subgroup.Normal.conj_mem inferInstance x hx γ) (inv_mem hx)
    exact ⟨γ, mem hu ((mem_torelli_iff_hom_eq_one h.liesOver).2 hγ), ⟨comm (comm (comm hc)), hP⟩, h₂⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Span
