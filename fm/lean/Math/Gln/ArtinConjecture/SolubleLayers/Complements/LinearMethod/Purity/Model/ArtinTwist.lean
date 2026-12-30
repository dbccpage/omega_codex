import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.ArtinTwist
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Theta
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Point V 𝔏 ι) {N L : Subgroup (𝔾 p)} {S : Set (Place p)} {χ : 𝔾 p → Cˣ}

namespace ModelArtinFormalism
open Fam (br Ch)
variable {L N : LimitField p} {a : 𝔾 p} {I : Type} [Fintype I] {ψ : Chars (Cl L.toSubgroup S) C}

end ModelArtinFormalism
open ModelArtinFormalism

theorem artin (hχ : P.Twist L S χ) (hN : P.Ok N) (wide : P.Wide N S) (u : UnramOutside L N S) (pr : (N.relIndex L).Prime)
    (κ : Type) [Fintype κ] (η : κ → 𝔾 p → Cˣ) (li : Lists N L η) : ∃ a b : C, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ l ∈ L,
      ∀ ψ : 𝔾 p → Cˣ, Toral L S (pPlaces p) ψ → ∀ x, Inv L x → a * P.z N S (χ * ψ) x = b * ψ l * ∏ i, P.z L S (χ * ψ * η i) x := by
  have h := hχ.ok
  obtain ⟨L, rfl⟩ := P.exists_field h
  obtain ⟨N, rfl⟩ := P.exists_field hN
  have le : N ≤ L := li.le
  have := P.isOver h
  have := P.isOver hN
  have := Fact.mk hχ.level
  have := Fact.mk (hχ.level.mono li.le)
  obtain ⟨b, χ₀, i⟩ := P.exists_is hχ
  choose c ξ j pw using exists_is_char P hχ hN u pr li
  have mul {χ χ₀} (i : IsTwistOnBranch D χ b χ₀) (k) : IsTwistOnBranch D (χ * η k) (b ^^ c k) (χ₀ * ξ k) := ⟨fun l => by rw [i.branch l, (j k).branch l]; rfl, fun g => by
    rw [Pi.mul_apply, Units.val_mul, i.eq, (j k).eq, sign_xor, mul_mul_mul_comm]; rfl⟩
  obtain ⟨b₁, br, sg⟩ : ∃ b₁, (N ≤ D.Kω → b₁ = false) ∧ ∀ g : N.toSubgroup, cond b₁ (D.ω g) 1 = cond b (D.ω g) 1 := by
    by_cases k : N ≤ D.Kω
    exacts [⟨false, fun _ => rfl, fun g => by simp [(D.mem_Kω.1 (k g.2)).2]⟩, ⟨b, fun l => (k l).elim, fun _ => rfl⟩]
  have res {χ} {χ₀ : Chars (Cl L.toSubgroup S) C} (i : IsTwistOnBranch D χ b χ₀) : IsTwistOnBranch D (L := N) χ b₁ (χ₀.comp (Cl.map li.le (subset_refl S))) := ⟨br, fun g => by
    rw [sg]
    exact (i.eq ⟨g, le g.2⟩).trans (congrArg (fun x => (((cond b (D.ω g) 1 : ℤˣ) : ℤ) : C) * χ₀ (toCl _ S x)) (Subtype.ext (by simp)))⟩
  have wh (k g) : Multivectors.whole (Fam.Ch.res (Fam.br D (b ^^ c k)) (P.le h)) (ξ k) g = (((cond b (D.ω g) 1 : ℤˣ) : ℤ) : C) * η k g := by
    rw [Multivectors.whole, algebraMap_res_branchCharacter, sign_xor, (j k).eq, mul_assoc]
  obtain ⟨T, _, _, sub, prim⟩ := P.exists_primitive h (S := S) (P.S₀_eq ▸ hχ.sub)
  have tN : P.Twist N.toSubgroup S χ := ⟨hN, Fact.out, hχ.sub, wide, hχ.isChar.mono li.le, hχ.cont.mono li.le, fun g m => hχ.small g (le m),
    fun w n g i m => hχ.unr w n g i (le m)⟩
  have e := Tr.extends_lists li χ
  have m := Multivectors.Multivector.artin (fun k => P.mv h (b ^^ c k)) (P.mv hN b₁) (ξ := ξ) P.laws.isU le (.id _) rfl (P.forms_rel h hN (P.bc h hN le))
    (fun _ => P.mv_wide hχ _) (P.mv_wide tN _) sub (fun k t => (prim _ t).1) (above P h hN (one_mem _) e.mem)
    (fun k l z => li.inj k l fun g m => Units.ext (((Units.isUnit _).map (Int.castRingHom C)).mul_left_cancel
      ((wh k ⟨g, m⟩).symm.trans ((congrFun z _).trans (wh l ⟨g, m⟩))))) li.card
    (fun k g => by rw [wh, algebraMap_res_branchCharacter, sg, (li.char k).triv g g.2]; exact mul_one _) fun k g z hz => by
      obtain ⟨ζ, hζ⟩ := P.mu
      have : z ^ p = 1 := (algebraMap ℂ_[p] C).injective (by rw [map_pow, hz, pw, map_one])
      obtain ⟨n, -, e⟩ := (hζ.map_of_injective O.WW.subtype_injective).eq_pow_of_pow_eq_one (ξ := algebraMap ℂ_[p] _ z) (by rw [← map_pow, this, map_one])
      exact ⟨ζ ^ n, P.ι_eq _ _ e, fun x (k : x = _) => k ▸ e⟩
  have prod {ψ : 𝔾 p → Cˣ} {ψ₀ : Chars (Cl L.toSubgroup S) C} (q : ∀ g : L.toSubgroup, ψ g.1 = ψ₀ (toCl _ S g)) (k) := P.z_eq h (mul (i.mul q) k)
  obtain z | ⟨r, z⟩ := dep P h hN (one_mem _) e (fun w => by simp) (mul i) (res i) m
  · refine ⟨0, 1, .inr one_ne_zero, 1, one_mem _, fun ψ t x ix => ?_⟩
    obtain ⟨ψ₀, t, q⟩ := exists_tame t
    simp only [prod q, z ψ₀ x t ix, zero_mul, mul_zero]
  · refine ⟨1, r, .inl one_ne_zero, 1, one_mem _, fun ψ t x ix => ?_⟩
    obtain ⟨ψ₀, t, q⟩ := exists_tame t
    simp only [prod q, show ψ 1 = 1 by simpa using q 1, Units.val_one, one_mul, mul_one]
    rw [← z ψ₀ x t ix, P.z_eq hN (res (i.mul q))]
    exact congrArg _ (funext fun r => by simp [tr])

theorem conj (hχ : P.Twist L S χ) (g) (hg : g ∈ P.K) (hS : ∀ w ∈ S, g • w ∈ S) (n : ∀ m ∈ L, g * m * g⁻¹ ∈ L ∧ χ (g * m * g⁻¹) = χ m) :
    ∃ c : C, ∃ l ∈ L, ∀ ψ : 𝔾 p → Cˣ, Toral L S (pPlaces p) ψ → ∀ x, Inv L x →
      P.z L S (χ * fun m => ψ (g⁻¹ * m * g)) (tr g x) = c * ψ l * P.z L S (χ * ψ) x := by
  have h := hχ.ok
  obtain ⟨L, rfl⟩ := P.exists_field h
  have := P.isOver h
  have := Fact.mk hχ.level
  have s' := inv_of (L := L) (a := g) (Q := fun a => ∀ w ∈ S, a • w ∈ S) hχ.level.stable fun a k w m => by rw [mul_smul]; exact hS _ (k w m)
  have l' := inv_of (L := L) (a := g) (Q := fun a => ∀ m ∈ L.toSubgroup, a * m * a⁻¹ ∈ L.toSubgroup)
    (fun l h m k => mul_mem (mul_mem h k) (inv_mem h)) fun a k m i => by simpa [mul_assoc] using (n _ (k m i)).1
  obtain ⟨a, rfl⟩ := inv_surjective g
  rw [inv_inv] at s' l' ⊢
  have ha : a ∈ D.K := P.K_eq ▸ inv_mem_iff.1 hg
  have hL (m) : a * m * a⁻¹ ∈ L.toSubgroup ↔ m ∈ L.toSubgroup := ⟨fun k => by simpa [mul_assoc] using (n _ k).1, l' m⟩
  have st (w) (k : a • w ∈ S) : w ∈ S := by simpa using hS _ k
  have e := Tr.extends_conj (χ := χ) (χ₁ := χ) hL fun m k => by simpa [mul_assoc] using (n _ (l' m k)).2.symm
  obtain ⟨b, χ₀, i⟩ := P.exists_is hχ
  have om (m) : D.ω (a * m * a⁻¹) = D.ω m := by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have i₁ : IsTwistOnBranch D χ b (χ₀.comp (Cl.conj a e.mem st)) := ⟨i.branch, fun m => by rw [← e.res () m m.2, ← om]; exact i.eq ⟨_, l' m m.2⟩⟩
  obtain ⟨T, lv, _, sub, prim⟩ := P.exists_primitive h (S := S) (P.S₀_eq ▸ hχ.sub)
  obtain ⟨a', m, r⟩ := P.exists_isConj h ha hL
  have m := Multivectors.Multivector.conj (P.mv h b) (P.mv h b) (S₁ := S) (T₁ := T) P.laws.isU ((P.isOver P.admissible_K).le_E ha) ((P.isOver P.admissible_K).le_E₀ ha) hL
    (fun w => ⟨st w, s' w⟩) (fun _ => lv.out.stable.smul_mem_iff ha) (.id _) rfl m (P.forms_rel h h r) (P.mv_wide hχ _) (P.mv_wide hχ _) sub
    (fun t => (prim b t).1) (above P h h ha l') (ContinuousMonoidHom.ext fun m => Units.ext ((algebraMap ℂ_[p] C).injective
      ((algebraMap_res_branchCharacter b _ m).trans (by rw [← om]; exact (algebraMap_res_branchCharacter b (P.le h) ⟨_, l' m m.2⟩).symm))))
  obtain ⟨c, z⟩ : ∃ c, ∀ ψ x, Tame ψ → Inv L.toSubgroup x →
      P.form h b (χ₀.comp (Cl.conj a e.mem st) * ψ.comp (Cl.conj a e.mem st)) (tr a⁻¹ x) = c * P.form h b (χ₀ * ψ) x := by
    have z := dep P h h ha e st (b := fun _ => b) (χ₀ := χ₀) (ξ := 1) (fun _ => by simpa using i) i₁ m
    simp only [Pi.one_apply, mul_one, Fintype.prod_unique, ModelArtinFormalism.mul_comp] at z
    refine z.elim (fun z => ⟨0, fun ψ x t ix => ?_⟩) id
    have : χ₀.comp (Cl.conj a e.mem st) = χ₀ := ContinuousMonoidHom.ext <| Quot.ind fun m =>
      Units.ext (((Units.isUnit _).map (Int.castRingHom C)).mul_left_cancel ((i₁.eq m).symm.trans (i.eq m)))
    rw [this, zero_mul]
    exact z _ _ (t.conj _ _) fun l k r => by simpa [tr, mul_assoc] using ix _ (l' l k) (a • r)
  refine ⟨c, 1, one_mem _, fun ψ t x ix => ?_⟩
  obtain ⟨ψ₀, t, q⟩ := exists_tame t
  rw [P.z_eq h (i.mul q), P.z_eq h (i₁.mul (ψ := fun m => ψ (a * m * a⁻¹)) (ψ₀ := ψ₀.comp (Cl.conj a e.mem st)) fun m => q ⟨_, l' m m.2⟩),
    z ψ₀ x t ix, show ψ 1 = 1 by simpa using q 1, Units.val_one, mul_one]

end ArtinSoluble.L.Purity₂.Mod.Point
