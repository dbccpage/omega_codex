import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Steps

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers.ClassesOfForms

section
open Filter GaussianVarieties GaussianVarieties.Weil Setting Ground Arakelov Arakelov.Arch Arakelov.Hodge ComplexConjugate
open Arakelov.Places (Over)
open Arakelov.Current (ω_eq_zero)
open Arakelov.Statement (IsWeil IsInfinite)
variable [Ground] [Plain]

theorem turn_conj {v : L.Place} {o : Over none v} {E : Type} [QuaternionForms.VField E] [Algebra Qbar ℂ] {𝔏 : Local o E} {g : General o} {𝔓 : Current.Infinite τ germs E}
    (real : 𝔓.real = 𝔏.real g) {h : ℂˣ →ₜ* Z} {j : Z} (w : IsWeil v h j) [𝔓.modelCurrents.Supports] (k : KeepsSizes o) (a) :
    algebraMap Qbar ℂ (gal j a) = conj (algebraMap Qbar ℂ a) := by
  have fix := (w.fixes j).2 ⟨1, by simp⟩
  obtain e | e := (NumberField.InfinitePlace.mk_eq_iff (φ := algebraMap Qbar ℂ) (ψ := (algebraMap Qbar ℂ).comp (gal j))).1 (DFunLike.ext _ _ fun c => (k.norm_eq real fix (modulus_turn w) c).symm); swap
  · exact congr($e a).symm
  exfalso
  have m := moves real (q := 1) fix (by simp [modulus_turn w]) (b := .id ℂ) e (.inl ⟨rfl, rfl, rfl⟩)
  have s := Classical.arbitrary (Arakelov.Hodge.Classes 𝔓.modelCurrents)
  obtain ⟨u, ne, eigen⟩ := s.exists_circle acts (z := j) one_ne_zero fun W _ p a k => by
    simpa using Arakelov.Hodge.Classes.act_cls acts (z := j) (u := 1) (ψ := fun _ => id) (by simpa [modulus_turn w] using! m) k
  obtain ⟨X, inj⟩ := Places.faithful Count.theorem2 w
  let i : ℂˣ := .mk0 .I (by simp)
  obtain ⟨χ, -, act⟩ := exists_character s w (moves_circle real w) i
  refine absurd (inj (a₁ := i) (a₂ := star i) (AlgHom.toLinearMap_injective (LinearMap.ext_on (s.span X) ?_))) (by norm_num [i, Units.ext_iff, Complex.ext_iff])
  rintro _ ⟨a, p, q, k, rfl⟩
  have := congr(acts.act $(w.comm i) (s.on _ p q a))
  rw [← Hodge.act_mul, ← Hodge.act_mul, act k, map_smul, eigen k, map_smul, smul_comm, ← act k] at this
  exact smul_right_injective _ (by simp [zpow_ne_zero, ne]) this


theorem exists_modelCurrents : ∃ v, IsInfinite v ∧ ∃ (_ : Algebra Qbar ℂ) (C : Currents germs), C.Supports ∧ ∀ h j, IsWeil v h j →
    (∀ a, algebraMap Qbar ℂ (gal j a) = conj (algebraMap Qbar ℂ a)) ∧
    (∀ z, ∀ t : ℚ, modulus (h z) = t → C.Moves (fun _ => move (acts.symm (h z))) t t fun _ => id) ∧
      C.Moves (fun _ => move (acts.symm j)) 1 (-1) fun _ a => Hodge.flip a := by
  obtain ⟨v, p, a, b, c, d, k, i⟩ := (Places.frequently_infty.and_eventually
    (Places.ae_over.and (ae_general.and ((Places.ae_measures none).and (Places.ae_periods.and (ae_keepsSizes.and Places.ae_infinite)))))).exists
  have o := (a none).2 p
  obtain ⟨E, _, _, ⟨𝔏⟩⟩ := exists_local o
  obtain ⟨_, 𝔓, real⟩ := 𝔏.exists_infinite ⟨b o, c o, d.1 none o⟩
  have s : (𝔓.modelCurrents Current.ω_eq_zero).Supports := ⟨fun V _ I _ a => by
    simpa only [show (𝔓.modelCurrents Current.ω_eq_zero).has V = _ from 𝔓.on_eq V] using 𝔓.supports (Z := V.var) (I := I) a⟩
  exact ⟨v, i p, _, _, s, fun _ _ w => ⟨turn_conj real w (k o), moves_circle real w, moves_turn real w (k o)⟩⟩
end

open Arakelov Arakelov.Hodge GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil ComplexConjugate Super Arakelov.Statement Setting Ground Function
open Complex (I)

set_option maxHeartbeats 1600000 in
theorem exists_classes [Ground] {v : L.Place} {h : ℂˣ →ₜ* Z} {j : Z} [Algebra Qbar ℂ] {C : Currents germs} [C.Supports] (w : IsWeil v h j)
    (circle : ∀ z, ∀ t : ℚ, modulus (h z) = t → C.Moves (fun _ => move (acts.symm (h z))) t t fun _ => id)
    (turn : C.Moves (fun _ => move (acts.symm j)) 1 (-1) fun _ a => Hodge.flip a)
    (faithful : ∃ X, Injective fun z => acts.theorem1.act (X := X) (h z)) :
    ∃ Φ, BettiHodgeNumbers.Classes h Φ ∨ BettiHodgeNumbers.Classes (fun z => h (star z)) Φ := by
  have s := Classical.arbitrary (Arakelov.Hodge.Classes C)
  choose χ norm act using exists_character s w circle
  obtain ⟨u, nu, rules⟩ := exists_rescale s w turn
  choose Φ exact val using fun X => s.exists_sum (obj X) u
  have neutral {X p} {a : Form (obj X).S} (k : Pure p p a) : Φ X a = C.cls (obj X) a := by rw [val X k, sub_self, zpow_zero, one_smul, s.on_self k]
  have eigen (z) {X p q} {a : Form (obj X).S} (k : Pure p q a) : acts.act (h z) (Φ X a) = (χ z ^ p * conj (χ z) ^ q) • Φ X a := by rw [val X k, map_smul, act z k, smul_comm]
  replace rules {X p q} {a : Form (obj X).S} (k : Pure p q a) : acts.act j (Φ X a) = I ^ (p + q) • Φ X (Hodge.flip a) ∧ (Even (p + q) → (Φ X a).par.conj = I ^ (p - q : ℤ) • Φ X a.bar) := by
    rw [val X k, val X k.flip, val X k.bar]; exact rules k
  have real : Realises acts.theorem1 Φ :=
    { mem k := mem_deg _ (z := h (.mk0 2 two_ne_zero)) (by norm_num [w.modulus_eq]) (eigen _ k) (by simp [w.modulus_eq, norm, ← pow_add, pow_right_comm _ 2])
      span X := top_unique ((s.span X).ge.trans (Submodule.span_le.2 fun _ ⟨a, p, q, k, e⟩ =>
        (Submodule.smul_mem_iff _ (zpow_ne_zero (p - q) nu)).1 (Submodule.subset_span ⟨a, p, q, k, e ▸ val X k⟩)))
      exact := exact _
      mul {X p q p' q' a b} k l := by
        refine (val X ⟨mul_mem k.1 l.1, type_mul k.2 l.2⟩).trans (.trans ?_ (congrArg₂ (· * ·) (val X k) (val X l)).symm)
        rw [Arakelov.Hodge.Classes.on, show ((p + p' : ℕ) - (q + q' : ℕ) : ℤ) = p - q + (p' - q') by omega, s.mul (W := obj X) (mem_cycles k.1 k.2) (mem_cycles l.1 l.2), zpow_add₀ nu, ← smul_mul_smul_comm]; rfl
      pull {X Y p q a g} c k := by
        refine (val X (p := p) (q := q) ⟨c.induced.closed k.1, mem_type.2 fun z => by rw [c.scale_pull, mem_type.1 k.2, map_smul]⟩).trans (.trans ?_ (congrArg (Weil.pull germs g) (val Y k)).symm)
        rw [map_smul, Arakelov.Hodge.Classes.on, s.morphism c (mem_cycles k.1 k.2)]; rfl
      fubini X := (neutral (pure_fubini (S := X.blocks) ())).trans C.cls_fubini }
  have point {X} (x) {α : DiffForm X 0} {a : Form (obj X).S} (r : Agrees α a) (k : Pure 0 0 a) := (neutral k).symm ▸ C.point x r (recast (mem_cycles k.1 k.2))
  have pull {P : Factor} {p q} {a : Form (obj P).S} (f : Arrow (obj P) (obj P)) (k : Pure p q a) : Φ P (f.pull a) = H.pull f.hom (Φ P a) := by
    rw [val P (p := p) (q := q) (a := f.pull a) ⟨f.isMap.pull_closed k.1, f.isMap.pull_type k.2⟩, val P k, map_smul, Arakelov.Hodge.Classes.on, s.pull f (mem_cycles k.1 k.2)]
  have pt {P : Factor} {a : Form (obj P).S} {α : DiffForm P 0} (k : Pure 0 0 a) (r : Agrees α a) (z : Φ P a = 0) (x : P.points Qbar) : α (algebraMap Qbar ℂ ∘ x.1.rep) ![] = 0 := by
    have := point x r k
    rw [z] at this
    simpa using this.symm
  obtain ⟨X, g, c, t, ne : s.on _ 1 0 g ≠ 0, -⟩ := s.exists_odd
  have k : Pure 1 0 g := ⟨c, t⟩
  have odd (z) : acts.act (h z) (s.on _ 1 0 g) = χ z • s.on _ 1 0 g := by simpa using act z k
  have comm {W} (z) (x : (super germs).H W) : acts.act (h z) (acts.act j x) = acts.act j (acts.act (h (star z)) x) := by rw [act_mul, act_mul, w.comm, star_star]
  obtain e | e := character_eq ⟨⟨χ, smul_left_injective ℂ ne (by simp [← odd])⟩, fun a b => smul_left_injective ℂ ne (by
      beta_reduce; rw [← odd, map_mul h, ← act_mul, odd, map_smul, odd, smul_smul, mul_comm])⟩
    ((exists_chi_ne ne).elim fun y n => (((acts.continuous (s.on _ 1 0 g) (H.chi ∘ₗ .mulLeft ℂ y)).comp h.continuous).div_const (y * s.on _ 1 0 g).chi).congr fun z => by
      change (y * acts.act (h z) _).chi / _ = χ z; rw [odd, mul_smul_comm, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ n])
    (fun a b (e : χ a = χ b) => faithful.elim fun X i => i (AlgHom.toLinearMap_injective (LinearMap.ext_on (s.span X) fun _ ⟨_, _, _, k, r⟩ => r ▸ (act a k).trans (e ▸ (act b k).symm))))
    norm fun z => smul_left_injective ℂ (act_ne j (smul_ne_zero (zpow_ne_zero ((1 : ℕ) - (0 : ℕ)) nu) ne)) (by
      beta_reduce; rw [← val X k]
      have := comm z (Φ X g)
      rw [eigen _ k, map_smul] at this
      conv_lhs at this => rw [(rules k).1, map_smul, eigen _ k.flip, smul_comm, ← (rules k).1]
      simpa using this.symm)
  all_goals replace e (z) : χ z = _ := e z
  · exact ⟨Φ, .inl ⟨real, fun k z => e z ▸ eigen z k, pull, pt⟩⟩
  refine ⟨Φ, .inr ⟨real, fun k z => (eigen (star z) k).trans ?_, pull, pt⟩⟩
  rw [e, Units.coe_star, RCLike.star_def, Complex.conj_conj]

end GeneralLinearForms.Link.BettiHodgeNumbers.ClassesOfForms

namespace GeneralLinearForms.Link.BettiHodgeNumbers
open GaussianVarieties GaussianVarieties.Weil

theorem s_cls [Ground] : St_cls := fun b =>
  have : Arakelov.Plain := ⟨b⟩
  have ⟨v, i, A, _, _, m⟩ := ClassesOfForms.exists_modelCurrents
  ⟨v, i, A, fun h j w => ⟨(m h j w).1, ClassesOfForms.exists_classes w (m h j w).2.1 (m h j w).2.2 (Arakelov.Places.faithful Count.theorem2 w)⟩⟩

end GeneralLinearForms.Link.BettiHodgeNumbers
