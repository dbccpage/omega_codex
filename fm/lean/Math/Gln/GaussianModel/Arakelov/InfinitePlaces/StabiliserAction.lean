import Gln.GaussianModel.Arakelov.InfinitePlaces.MeanVolumeComparison
import Gln.GaussianModel.Arakelov.InfinitePlaces.ConjugateVolumes
import Gln.GaussianModel.Arakelov.InfinitePlaces.AbsoluteValues
import Gln.GaussianModel.Arakelov.Eigenspaces.ProductsOfPowers
import Gln.GaussianModel.Arakelov.Hodge.WeilGroupAction
import Gln.GaussianModel.Arakelov.ThetaMultipliers.HereditaryMultipliers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter GaussianVarieties GaussianVarieties.Weil Setting Ground Hodge
open Arakelov.Places (Over)
open Arakelov.Current (ω_eq_zero)
open Arakelov.Statement (IsWeil IsInfinite)
variable [Ground] [Plain] {v : L.Place} {o : Over none v} {E : Type} [QuaternionForms.VField E] {z : Z} {q : ℕ+}

instance : Current.Divisible τ := ⟨fun n p => dvd ⟨n, p⟩⟩

theorem carries_move [Algebra Qbar ℂ] {S : Blocks} {X : RamanujanBound.Variety Qbar} [e : Embedded X S] (moving : ∀ i, S.moving i) (σ : Qbar ≃+* Qbar) (q : ℕ) (m) : Carries (X := X) σ q m (m.move σ q) := fun n p => by
  have mem (m p n) : e.reduce p ∈ Transfer.mark X m n ↔ p ∈ m.ideal (S.units n) ⊔ S.ideal Qbar :=
    SetLike.ext_iff.1 ((Ideal.comap_map_of_surjective _ e.surjective _).trans (congrArg _ (Ideal.ext fun _ => e.reduce_eq_zero))) p
  have k (k) : (m.move σ q k).ideal (S.units n k) = ((m k).ideal (S.units (q * n) k)).map (MvPolynomial.map (σ : Qbar →+* Qbar)) :=
    (Ideal.map_comap_of_surjective _ (MvPolynomial.map_surjective (σ : Qbar →+* Qbar) σ.surjective) _).symm.trans
      (congrArg _ (Ideal.ext fun f => by simpa [Eigen.onBlock, moving] using Eigen.ideal_move (m := m) σ q n k f))
  rw [mem, mem, ← Ideal.comap_map_of_bijective (MvPolynomial.map (σ : Qbar →+* Qbar)) (MvPolynomial.mapEquiv _ σ).bijective (I := m.ideal _ ⊔ _), Ideal.map_sup, map_ideal, Ideal.mem_comap]
  simp only [Blocks.Mark.ideal, k, Ideal.map_iSup]; congr! 4
  exact (Ideal.map_map _ (MvPolynomial.rename _).toRingHom).trans (.trans (congrArg (Ideal.map · _) (RingHom.ext fun _ => (MvPolynomial.map_rename ..).symm)) (Ideal.map_map (MvPolynomial.rename _).toRingHom _).symm)

section
variable [Algebra Qbar ℂ] {𝔏 : Local o E} {g : General o} {𝔓 : Current.Infinite τ germs E} (real : 𝔓.real = 𝔏.real g)
include real

set_option maxHeartbeats 400000 in
theorem moves (fix : Fixes z v) (mod : modulus z = q) {b : ℂ →+* ℂ} {s : ℝ} {ψ : ∀ S, Form S →ₐ[ℂ] Form S} (eq : b.comp (algebraMap Qbar ℂ) = (algebraMap Qbar ℂ).comp (gal z))
    (two : b = .id ℂ ∧ s = 1 ∧ ψ = (fun _ => .id ..) ∨ b = starRingEnd ℂ ∧ s = -1 ∧ ψ = fun _ => Hodge.flip) : 𝔓.modelCurrents.Moves (fun _ => move (acts.symm z)) q (s * q) (ψ ·) := by
  intro W _ x c c' h h' n a closed type
  replace h := (𝔓.on_eq W).le h; replace h' := (𝔓.on_eq W).le h'
  obtain _ | _ := subsingleton_or_nontrivial W.var.A
  · obtain ⟨a, rfl⟩ := res_surjective a
    rw [show res a = res 0 from res_eq.2 fun x m => by simpa using m.2 1 (Ideal.Quotient.eq_zero_iff_mem.1 ((Current.toComplex W.var).codomain_trivial.elim ..))]; simp
  have fixes : ∀ j, Fixes (cond j z 1) v := Bool.forall_bool.2 ⟨fun _ _ _ m => congrArg _ (act_one m), fix⟩
  obtain ⟨𝕊, hq, hg, ha⟩ := 𝔏.exists_placeSymmetryFamily g real (q := (cond · q 1)) fixes (by simpa)
  have bars (j) : (cond j b (.id ℂ) = .id ℂ ∨ cond j b (.id ℂ) = starRingEnd ℂ) ∧ (cond j b (.id ℂ)).comp (algebraMap Qbar ℂ) = 𝕊.num j := by
    cases j; exacts [⟨.inl rfl, by ext; simp [hg]⟩, ⟨two.imp (·.1) (·.1), by simpa [PlaceSymmetryFamily.num, hg]⟩]
  have : 𝕊.Even := ⟨fun j _ => by obtain e | e := (bars j).1 <;> rw [← (bars j).2, e] <;> simp⟩
  have sq : (s : ℂ) ^ n * s ^ n = 1 := by obtain ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ := two <;> simp [← mul_pow]
  refine sub_eq_zero.1 <| Current.eq_zero_of_closed_type_of_volumes (fun j x => ⇑(cond j b (RingHom.id ℂ)) ∘ x) (cond · (ψ _) (.id ..)) (cond · s 1) (cond · 1 q) (Bool.forall_bool.2 ⟨id, ?_⟩) (Bool.forall_bool.2 ⟨fun _ => id, ?_⟩)
    (Bool.forall_bool.2 ⟨by simp [Function.comp_def], ?_⟩) (((s * q : ℝ) : ℂ) ^ n • c' ∘ₗ (ψ _).toLinearMap - ((q : ℝ) : ℂ) ^ W.dim • c) (fun a p P zero ball sums val => ?_) closed type
  · obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := two; exacts [id, (isMap_star _).smooth_comp]
  · obtain ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ := two; exacts [fun _ => id, fun _ => (isMap_star _).pull_closed]
  · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := two
    exacts [by simp [Function.comp_def], fun t => (Current.flip_gen (t.smul _)).trans (congrArg _ (by ext; simp; rfl))]
  have read (x) : 𝔓.reading W.var (move (acts.symm z) x) (.inl (P true)) = q ^ (W.dim + 1) * 𝔓.reading W.var x (.inl (P false)) := by
    classical
    induction x using cycle_induction with
    | cl α V k =>
      have := reading_eq_of_twins 𝕊 (Current.grid τ W.S) (X := W.var) (q := q) (by simp [hq]) bars p ball (fun m j => carries_move Obj.Moving.out (𝕊.gal j) (𝕊.q j) m) (by funext _ _; simp [Blocks.Mark.move])
        (W := V) (V := fun j => V.move (gal (cond j z 1)) (modulus (cond j z 1)) (actOp (cond j z 1))) (fun j => (Set.image_eq_range ..).trans (by cases j <;> simp [hq, hg, ha, mod] <;> rfl))
        (fun _ => (acts.symm _).isCycle k) sums zero true false
      simp only [← move_cl (acts.symm _) k] at this
      rw [show move (acts.symm (cond false z 1)) (germs.cl W.var V) = _ from acts.move_one _] at this
      simpa [hq, div_eq_iff, mul_comm, Obj.dim, Obj.Moving.out, Blocks.dim, Current.Grid.Fits.card] using this
    | add _ _ a b => simp only [map_add, Pi.add_apply, a, b, mul_add]
    | smul _ _ a => simp only [map_smul, Pi.smul_apply, a, mul_smul_comm]
    | _ => simp
  have one {x c} (h : (x, c) ∈ 𝔓.has W.var) (j) := 𝔓.has_eq h _ (Algebra.linearMap ℝ ℂ ∘ₗ .proj (.inl (P j))) (val j)
  have x := one h false; have y := one h' true
  have ne : (q : ℂ) ≠ 0 := by simp
  simp [read] at x y ⊢; rw [← x] at y; rw [mul_pow, mul_right_comm, y]; field_simp; ring

variable {h : ℂˣ →ₜ* Z} {j : Z} (w : IsWeil v h j)
include w

theorem moves_circle (z) (t : ℚ) (e : modulus (h z) = t) : 𝔓.modelCurrents.Moves (fun _ => move (acts.symm (h z))) t t fun _ => id := by
  have one (z) {q : ℕ+} (e : modulus (h z) = q) := moves real ((w.fixes _).2 ⟨z, .inl rfl⟩) e (RingHom.ext fun c => congrArg (algebraMap Qbar ℂ)
    (by simpa using ((acts.points c).comp_continuous h.continuous).apply_eq_of_preconnectedSpace 1 z)) (.inl ⟨rfl, rfl, rfl⟩)
  have pos : 0 < t := by simpa [e] using (acts.symm (h z)).pos
  lift t to ℚ≥0 using pos.le
  let y : ℂˣ := .mk0 √t.den (by simp)
  have den : modulus (h y) = t.den := by simp [w.modulus_eq, y]
  have num : (t.num : ℝ) = t.den * t := by rw [NNRat.cast_def, mul_div_cancel₀ _ (by simp)]
  intro W _ x c c' k k' n a closed type
  obtain ⟨d, m⟩ := 𝔓.modelCurrents.onto W (move (acts.symm (h y)) (move (acts.symm (h z)) x))
  have x := one y (q := ⟨_, t.den_pos⟩) den W k' m n a closed type
  rw [acts.move_mul, ← map_mul h] at m
  have y := one (y * z) (q := ⟨t.num, by simpa using pos⟩) (by simp [den, e, num]) W k m n a closed type
  simp only [PNat.mk_coe, num] at x y; push_cast at x y ⊢
  exact mul_left_cancel₀ (a := (t.den : ℂ) ^ W.dim) (by simp) (by linear_combination (norm := (simp; ring)) y - t ^ n * x)

theorem moves_turn [𝔓.modelCurrents.Supports] (k : KeepsSizes o) : 𝔓.modelCurrents.Moves (fun _ => move (acts.symm j)) 1 (-1) fun _ a => Hodge.flip a := by
  have fix := (w.fixes j).2 ⟨1, by simp⟩
  obtain e | e := (NumberField.InfinitePlace.mk_eq_iff (φ := algebraMap Qbar ℂ) (ψ := (algebraMap Qbar ℂ).comp (gal j))).1 (DFunLike.ext _ _ fun c => (k.norm_eq real fix (modulus_turn w) c).symm); swap
  · simpa using moves real (q := 1) fix (by simp [modulus_turn w]) e (.inr ⟨rfl, rfl, rfl⟩)
  have m := moves real (q := 1) fix (by simp [modulus_turn w]) (b := .id ℂ) e (.inl ⟨rfl, rfl, rfl⟩)
  have s := Classical.arbitrary (Classes 𝔓.modelCurrents)
  obtain ⟨u, ne, eigen⟩ := s.exists_circle acts (z := j) one_ne_zero fun W _ p a k => by
    simpa using Classes.act_cls acts (z := j) (u := 1) (ψ := fun _ => id) (by simpa [modulus_turn w] using! m) k
  obtain ⟨X, inj⟩ := Places.faithful Count.theorem2 w
  let i : ℂˣ := .mk0 .I (by simp)
  obtain ⟨χ, -, act⟩ := exists_character s w (moves_circle real w) i
  refine absurd (inj (a₁ := i) (a₂ := star i) (AlgHom.toLinearMap_injective (LinearMap.ext_on (s.span X) ?_))) (by norm_num [i, Units.ext_iff, Complex.ext_iff])
  rintro _ ⟨a, p, q, k, rfl⟩
  have := congr(acts.act $(w.comm i) (s.on _ p q a))
  rw [← Hodge.act_mul, ← Hodge.act_mul, act k, map_smul, eigen k, map_smul, smul_comm, ← act k] at this
  exact smul_right_injective _ (by simp [zpow_ne_zero, ne]) this

end

theorem exists_place : ∃ v, IsInfinite v ∧ ∃ (E : Type) (_ : QuaternionForms.VField E) (_ : Algebra Qbar ℂ) (𝔓 : Current.Infinite τ germs E), 𝔓.modelCurrents.Supports → ∀ h j, IsWeil v h j →
    (∀ z, ∀ t : ℚ, modulus (h z) = t → 𝔓.modelCurrents.Moves (fun _ => move (acts.symm (h z))) t t fun _ => id) ∧
      𝔓.modelCurrents.Moves (fun _ => move (acts.symm j)) 1 (-1) fun _ a => Hodge.flip a := by
  obtain ⟨v, p, a, b, c, d, k, i⟩ := (Places.frequently_infty.and_eventually
    (Places.ae_over.and (ae_general.and ((Places.ae_measures none).and (Places.ae_periods.and (ae_keepsSizes.and Places.ae_infinite)))))).exists
  have o := (a none).2 p
  obtain ⟨E, _, _, ⟨𝔏⟩⟩ := exists_local o
  obtain ⟨_, 𝔓, real⟩ := 𝔏.exists_infinite ⟨b o, c o, d.1 none o⟩
  exact ⟨v, i p, E, _, _, 𝔓, fun _ _ _ w => ⟨moves_circle real w, moves_turn real w (k o)⟩⟩

end Arakelov.Arch
