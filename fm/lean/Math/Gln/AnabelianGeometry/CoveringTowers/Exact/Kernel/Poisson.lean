import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Kernel

open Characters
open scoped commutatorElement

theorem commutator_add_inv {Γ B : Type*} [Group Γ] [Ring B] (π : Γ →* B) {x y : Γ}
    (hx : Commute (π ⁅x, y⁆) (π x)) (hy : Commute (π ⁅x, y⁆) (π y)) :
    (π x + π x⁻¹) * (π y + π y⁻¹) - (π y + π y⁻¹) * (π x + π x⁻¹) =
      (π ⁅x, y⁆ - 1) * (π y * π x - π x⁻¹ * π y + π y⁻¹ * π x⁻¹ - π x * π y⁻¹) := by
  have h₁ : π x * π y = π ⁅x, y⁆ * (π y * π x) := by
    simp [← map_mul, commutatorElement_def, mul_assoc]
  generalize π ⁅x, y⁆ = z at *
  have inv {a : Γ} (h : Commute z (π a)) : Commute z (π a⁻¹) := h.units_inv_right (u := π.toHomUnits a)
  have turn {a b : Γ} (ha : Commute z (π a)) (h : π a * π b = z * (π b * π a)) :
      π b * π a⁻¹ = z * (π a⁻¹ * π b) := by
    have := congrArg (π a⁻¹ * · * π a⁻¹) h
    simp only [(inv ha).symm.left_comm] at this
    simpa [mul_assoc, ← map_mul] using this
  have h₂ := turn hx h₁
  have h₃ := turn hy h₂
  have h₄ := turn (inv hx) h₃
  rw [inv_inv] at h₄
  linear_combination (norm := noncomm_ring) h₁ - h₂ + h₃ - h₄

variable {p : ℕ} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {U : Subgroup E}
  [U.Normal] {Γ : Subgroup E} {s : Characters p U}

def FixesPrimitives (s : Characters p U) (e : E) : Prop :=
  ∀ t h, IsCupPrimitive s t h → ∀ v, s v = 0 → h (MulAut.conjNormal e v) = h v

omit [IsTopologicalGroup E] in
theorem primitive_conj {t : Characters p U} {h : U → ZMod p} (hh : IsCupPrimitive s t h) (m v : U) :
    h (MulAut.conjNormal m.1 v) = h v + s m * t v - s v * t m := by
  have e : MulAut.conjNormal m.1 v * m = m * v := by ext; simp
  have hs : s (MulAut.conjNormal m.1 v) + s m = s m + s v := (s.2.2 _ _).symm.trans (e ▸ s.2.2 m v)
  have := congrArg h e
  rw [hh.2, hh.2] at this
  linear_combination this - t m * hs

omit [IsTopologicalGroup E] in
theorem fixesPrimitives_of_apply_eq_zero {m : U} (hm : s m = 0) : FixesPrimitives s m :=
  fun _ _ hh v hv => by rw [primitive_conj hh, hm, hv]; ring

variable (p U Γ) in
def onFunctions : MonoidAlgebra (ZMod p) Γ →ₐ[ZMod p] Module.End (ZMod p) (U → ZMod p) :=
  MonoidAlgebra.lift _ _ _
    { toFun e := LinearMap.funLeft _ _ (MulAut.conjNormal e.1⁻¹)
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp }

variable (p U Γ) in
def onCharacters : MonoidAlgebra (ZMod p) Γ →ₐ[ZMod p] Module.End (ZMod p) (Characters p U) :=
  MonoidAlgebra.lift _ _ _ (act.comp Γ.subtype)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem onFunctions_of (e : Γ) (h : U → ZMod p) :
    onFunctions p U Γ (.of _ _ e) h = fun v => h (MulAut.conjNormal e.1⁻¹ v) := by
  rw [onFunctions, MonoidAlgebra.lift_of]
  rfl

theorem onCharacters_of (e : Γ) : onCharacters p U Γ (.of _ _ e) = act e.1 := MonoidAlgebra.lift_of ..

theorem onFunctions_coe (a : MonoidAlgebra (ZMod p) Γ) (t : Characters p U) :
    onFunctions p U Γ a t = onCharacters p U Γ a t := by
  induction a using MonoidAlgebra.induction_on with
  | of e => rw [onFunctions_of, onCharacters_of]; rfl
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; rfl
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]; rfl

variable (hΓ : ∀ e ∈ Γ, act e s = s)
include hΓ

theorem isCupPrimitive_onFunctions {t : Characters p U} {h : U → ZMod p} (hh : IsCupPrimitive s t h)
    (a : MonoidAlgebra (ZMod p) Γ) :
    IsCupPrimitive s (onCharacters p U Γ a t) (onFunctions p U Γ a h) := by
  induction a using MonoidAlgebra.induction_on with
  | of e =>
    rw [onFunctions_of, onCharacters_of, ← hΓ e e.2]
    exact ⟨hh.1.comp (.subtype_mk (by fun_prop : Continuous fun x : U => e.1⁻¹ * x * e.1⁻¹⁻¹) _),
      fun x y => by simp only [map_mul, hh.2, act_apply]⟩
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply]
    refine ⟨ha.1.add hb.1, fun x y => ?_⟩
    change _ = _ + _ * (onCharacters p U Γ a t y + onCharacters p U Γ b t y)
    simp only [Pi.add_apply, ha.2, hb.2]
    ring
  | smul r a ha =>
    simp only [map_smul, LinearMap.smul_apply]
    refine ⟨ha.1.const_smul r, fun x y => ?_⟩
    change _ = _ + _ * (r * onCharacters p U Γ a t y)
    simp only [Pi.smul_apply, ha.2, smul_eq_mul]
    ring

theorem exists_quotient : ∃ (B : Type) (_ : Ring B) (_ : Algebra (ZMod p) B)
    (π : MonoidAlgebra (ZMod p) Γ →ₐ[ZMod p] B), ∀ a, π a = 0 ↔
      ∀ t h, IsCupPrimitive s t h → ∀ v, s v = 0 → onFunctions p U Γ a h v = 0 := by
  let I : Ideal (MonoidAlgebra (ZMod p) Γ) :=
    { carrier := {a | ∀ t h, IsCupPrimitive s t h → ∀ v, s v = 0 → onFunctions p U Γ a h v = 0}
      zero_mem' := by simp
      add_mem' ha hb t h hh v hv := by simp [ha t h hh v hv, hb t h hh v hv]
      smul_mem' b a ha t h hh v hv := by
        rw [smul_eq_mul, map_mul, Module.End.mul_apply]
        induction b using MonoidAlgebra.induction_on with
        | of e => rw [onFunctions_of]; exact ha t h hh _ (by rwa [← act_apply, hΓ e e.2])
        | add b c hb hc => simp [hb, hc]
        | smul r b hb => simp [hb] }
  have : I.IsTwoSided := ⟨fun b ha t h hh => by
    rw [map_mul]
    exact ha _ _ (isCupPrimitive_onFunctions hΓ hh b)⟩
  exact ⟨_, _, _, Ideal.Quotient.mkₐ _ I, fun a => Ideal.Quotient.eq_zero_iff_mem⟩

theorem bracket_apply_eq_zero {S : Set Γ} {x y : Γ} {m : U} (hm : m.1 = ⁅y.1, x.1⁆) (hs : s m ≠ 0)
    [Fact p.Prime] (hS : ∀ a ∈ S, ∀ b ∈ S, FixesPrimitives s ⁅a.1, b.1⁆)
    (hq : ∀ a ∈ insert ⁅x, y⁆ S, ∀ q ∈ ({x, y} : Set Γ), FixesPrimitives s ⁅a.1, q.1⁆)
    {N : Module.End (ZMod p) (Characters p U)}
    (hN : {N, N * (act x.1 + act x.1⁻¹), N * (act y.1 + act y.1⁻¹)} ⊆
      (Submodule.span (ZMod p) ((fun e : Γ => act (p := p) (U := U) e.1) '' S) :
        Set (Module.End (ZMod p) (Characters p U))))
    {t : Characters p U} {h : U → ZMod p} (hh : IsCupPrimitive s t h) {v : U} (hv : s v = 0) :
    (act y.1 * act x.1 - act x.1⁻¹ * act y.1 + act y.1⁻¹ * act x.1⁻¹ - act x.1 * act y.1⁻¹ :
      Module.End (ZMod p) (Characters p U)) (N (N t)) v = 0 := by
  obtain ⟨B, _, _, π, hπ⟩ := exists_quotient hΓ
  let ι := MonoidAlgebra.of (ZMod p) Γ
  let r : Γ →* B := π.toMonoidHom.comp ι
  have comm {a b : Γ} (H : FixesPrimitives s ⁅a.1, b.1⁆) : Commute (r a) (r b) := by
    have : r ⁅a, b⁆⁻¹ = 1 := by
      rw [← sub_eq_zero, ← map_one π]
      refine (map_sub π (ι _) 1).symm.trans ((hπ _).2 fun t h hh v hv => ?_)
      rw [map_sub, LinearMap.sub_apply, onFunctions_of, map_one, Subgroup.coe_inv, inv_inv]
      exact sub_eq_zero.2 (H t h hh v hv)
    rw [commute_iff_eq, ← one_mul (r a * r b), ← this]
    simp [← map_mul, commutatorElement_def, mul_assoc]
  have square {a b} (ha : onCharacters p U Γ a = 0) (hb : onCharacters p U Γ b = 0) : π a * π b = 0 := by
    refine (map_mul ..).symm.trans ((hπ _).2 fun t h hh v _ => ?_)
    have H := hb ▸ isCupPrimitive_onFunctions hΓ hh b
    have := onFunctions_coe a (⟨_, H.1, fun u w => (H.2 u w).trans (add_eq_left.2 (mul_zero _))⟩ :
      Characters p U)
    rw [ha] at this
    rw [map_mul]
    exact congrFun this v
  let A := Submodule.span (ZMod p) (ι '' S)
  have span {z : B} (H : ∀ e ∈ S, Commute (r e) z) {a} (ha : a ∈ A) : Commute (π a) z :=
    Commute.span_left (R := ZMod p) (s := π '' (ι '' S)) (by simpa only [Set.forall_mem_image] using! H) _
      (Submodule.apply_mem_span_image_of_mem_span π.toLinearMap ha)
  have hA {a b} (ha : a ∈ A) (hb : b ∈ A) : Commute (π a) (π b) :=
    span (fun e he => (span (fun f hf => comm (hS f hf e he)) hb).symm) ha
  have hX {a} (ha : a ∈ A) {q} (H : q ∈ ({x, y} : Set Γ)) : Commute (π a) (π (ι q + ι q⁻¹)) := by
    have := span (fun e he => comm (hq e (.inr he) q H)) ha
    rw [map_add]
    exact this.add_right (this.units_inv_right (u := r.toHomUnits q))
  have image : Submodule.span (ZMod p) ((fun e : Γ => act e.1) '' S) =
      A.map (onCharacters p U Γ).toLinearMap := by
    simp only [A, Submodule.map_span, Set.image_image, AlgHom.toLinearMap_apply, ι, onCharacters_of]
  simp only [image, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_map,
    AlgHom.toLinearMap_apply] at hN
  obtain ⟨⟨n, hn, rfl⟩, ⟨a, ha, ea⟩, b, hb, eb⟩ := hN
  have fa : onCharacters p U Γ (a - n * (ι x + ι x⁻¹)) = 0 := by
    simp only [map_sub, map_mul, map_add, ι, onCharacters_of, ea, Subgroup.coe_inv, sub_self]
  have fb : onCharacters p U Γ (b - n * (ι y + ι y⁻¹)) = 0 := by
    simp only [map_sub, map_mul, map_add, ι, onCharacters_of, eb, Subgroup.coe_inv, sub_self]
  have key : (π (ι x + ι x⁻¹) * π (ι y + ι y⁻¹) - π (ι y + ι y⁻¹) * π (ι x + ι x⁻¹)) * (π n * π n) = 0 := by
    have h₁ := square fa fb
    have h₂ := square fb fa
    have nx := hX hn (.inl rfl)
    have ny := hX hn (.inr rfl)
    simp only [map_sub, map_mul, nx.eq, ny.eq] at h₁ h₂
    linear_combination (norm := noncomm_ring) h₁ - h₂ - (hA ha hb).eq +
      ((hX ha (.inr rfl)).mul_right (hA ha hn)).eq - ((hX hb (.inl rfl)).mul_right (hA hb hn)).eq -
      ny.mul_mul_mul_comm (π (ι x + ι x⁻¹)) (π n) + nx.mul_mul_mul_comm (π (ι y + ι y⁻¹)) (π n)
  have bracket := commutator_add_inv r (comm (hq _ (.inl rfl) x (.inl rfl)))
    (comm (hq _ (.inl rfl) y (.inr rfl)))
  have := (hπ ((ι ⁅x, y⁆ - 1) * ((ι y * ι x - ι x⁻¹ * ι y + ι y⁻¹ * ι x⁻¹ - ι x * ι y⁻¹) * (n * n)))).1
    (by
      rw [← key, ← mul_assoc]
      simp only [map_mul, map_sub, map_add, map_one]
      exact congrArg (· * _) bracket.symm) t h hh v hv
  have e : (⁅x, y⁆ : Γ).1⁻¹ = m := (commutatorElement_inv x.1 y.1).trans hm.symm
  rw [map_mul, Module.End.mul_apply, map_sub, LinearMap.sub_apply, onFunctions_of, map_one, e, Pi.sub_apply,
    primitive_conj (isCupPrimitive_onFunctions hΓ hh _), hv, zero_mul, sub_zero, Module.End.one_apply,
    add_sub_cancel_left, mul_eq_zero_iff_left hs] at this
  simp only [map_mul, map_sub, map_add, ι, onCharacters_of] at this
  exact this

end MainClauses.AnabelianReciprocity.Tower.Exact.Kernel
