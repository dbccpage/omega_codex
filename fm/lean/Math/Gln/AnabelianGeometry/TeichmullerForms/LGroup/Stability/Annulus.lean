import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Stability.Words
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Stability.FreeFactor

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Stability
open Function SurfaceGroup

open Push (Letter gen block proPush constant)

variable {g n : ℕ} {E G : Type} [Group E] [Finite E] [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {x y : Letter g n} {z L R : ProSurface g (n + 1 + 1)}

variable (x) in
def frame : Fin 3 → ProSurface g (n + 1 + 1) := ![incl (loop x), incl (loop x) * incl cusp, cusp]

variable (x) in
abbrev spin : Aut (ProSurface g (n + 1 + 1)) := widen (proPush (loop x))

@[simp] theorem spin_frame : spin x ∘ frame x = frame x := by simp [frame]

theorem pow_apply {t : Aut (ProSurface g (n + 1 + 1))} (hL : t L = L) (hR : t R = R) (h : t z = L * z * R⁻¹)
    (k : ℕ) : (t ^ k) z = L ^ k * z * (R ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Aut.mul_apply, ih]; simp [hL, hR, h, pow_succ, mul_assoc]

@[simp] theorem spin_pow_cusp (k : ℕ) : (spin x ^ k) cusp = cusp := by rw [← map_pow, widen_cusp]

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem rim_pow_eq {u t m : G} {k : ℕ} (h : u ^ k = m) (h' : (u * t) ^ k = m) (i) : rim i u t ^ k = m := by
  fin_cases i
  exacts [h, h', mul_left_cancel (a := u) (by
    rw [← show m * u = u * m by rw [← h]; group, ← h']; exact (mul_pow_mul ..).symm)]

omit [DiscreteTopology G] in
theorem map_spin_pow (f : ProSurface g (n + 1 + 1) →ₜ* G) {k : ℕ} {m}
    (h : ∀ i, rim i (f (incl (loop x))) (f (incl cusp)) ^ k = m) (y) :
    f ((spin x ^ k) (incl (loop y))) = m * f (incl (loop y)) * m⁻¹ := by
  rw [pow_apply (L := incl (rim (leaving x y) (loop x) cusp)) (R := incl (rim (entering x y) (loop x) cusp))
    (by simp) (by simp) (by simp [proPush_loop])]
  simp [h]

theorem exists_wreath (π : E →* G) (q : ProSurface g (n + 1 + 1) →ₜ* G) (v : Letter g n → E) (t s : E)
    (hv : ∀ y, π (v y) = q (incl (loop y))) (ht : π t = q (incl cusp)) (hs : π s = q cusp) (x : Letter g n) :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (_ : TopologicalSpace (E ≀ᵣ C)) (_ : DiscreteTopology (E ≀ᵣ C))
      (f : ProSurface g (n + 1 + 1) →ₜ* E ≀ᵣ C), f cusp = constant s ∧ f (incl cusp) = constant t ∧
      (∀ y, block y ≠ block x → f (incl (loop y)) = constant (v y)) ∧
      (∀ y ≠ x, ∀ c, (f (incl (loop y))).1 c = v y) ∧ ∀ w c, π ((f w).1 c) = q w := by
  obtain ⟨C, _, hC, φ, h₁, h₂, h₃, h₄⟩ := Push.exists_lift π (.mk' (fun w => q (incl (η w))) (by simp))
    (fun | .inr (.inl i) => (v (.inr (.inl i)))⁻¹ | y => v y) t (by simp [hv, loop]) ht x
  let : TopologicalSpace (E ≀ᵣ C) := ⊥
  have : DiscreteTopology (E ≀ᵣ C) := ⟨rfl⟩
  refine ⟨C, _, hC, _, this, adjoin (Completion.lift φ) (constant s), by simp, by simpa [cusp], ?_, ?_,
    mem_of_incl ((Push.liesOver π).comap ((adjoin (Completion.lift φ) (constant s)).prod q).1)
      ((isClosed_discrete (Push.liesOver (C := C) π).carrier).preimage (map_continuous (ContinuousMonoidHom.prod _ q)))
      (fun y c => ?_) fun c => ?_⟩
  · rintro (i | i | i) h <;> simp [loop, h₂ _ h]
  · rintro (i | i | i) h <;> simp [loop, h₃ _ h]
  · rcases y with i | i | i <;> simp [loop, h₄]
  · simpa

variable (hyp : 2 < 2 * g + n)
include hyp

theorem free_injective (h : y ≠ x) : Injective (eval ![incl (loop x), incl (loop y), incl cusp, cusp]) := by
  refine fun w w' e => eq_of_finite_quotients fun Q _ _ _ _ q _ => ?_
  obtain ⟨z, hx, hy⟩ := Push.exists_letter hyp x y
  obtain ⟨C, _, _, _, _, f, hs, ht, -, hv, -⟩ := exists_wreath (1 : Q →* Q) 1
    (fun l => q (basis (if l = x then 0 else 1))) (q (basis 2)) (q (basis 3)) (fun _ => rfl) rfl rfl z
  have : ∀ w c, (f (eval ![incl (loop x), incl (loop y), incl cusp, cusp] w)).1 c = q w :=
    mem_of_basis ((f.comp (eval _)).prod q) (Push.liesOver (.id Q)) (isClosed_discrete _) fun i c => by
      fin_cases i <;> simp [hs, ht, hv x hx.symm, hv y hy.symm, h]
  rw [← this w 1, e, this]

theorem loop_ne_one (x : Letter g n) : loop x ≠ 1 ∧ loop x * cusp ≠ 1 := by
  obtain ⟨y, h, -⟩ := Push.exists_letter hyp x x
  have key (w) (e : eval ![incl (loop x), incl (loop y), incl cusp, cusp] w = 1) :
      eval ![(.ofAdd 1 : Parity), 1, 1, 1] w = 1 := by
    rw [(map_eq_one_iff _ (free_injective hyp h)).1 e, map_one]
  exact ⟨fun e => absurd (key (basis 0) (by simp [e])) (by simp),
    fun e => absurd (key (basis 0 * basis 2) (by simpa using congr(incl $e))) (by simp)⟩

variable (x) in
theorem exists_extension [TopologicalSpace E] [DiscreteTopology E] (π : E →* G) (hπ : Surjective π)
    (q : ProSurface g (n + 1 + 1) →ₜ* G) (v : Fin 3 → E) (hv : ∀ i, π (v i) = q (frame x i)) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : TopologicalSpace Q) (_ : DiscreteTopology Q)
      (f : ProSurface g (n + 1 + 1) →ₜ* Q) (ι : E →ₜ* Q), Injective ι ∧ f ∘ frame x = ι ∘ v ∧
      ∀ z, ∃ D : Set E, D.Nonempty ∧ (∀ d ∈ D, π d = q z) ∧
        ∀ e e', ι e * f z = f z * ι e' ↔ ∀ d ∈ D, e * d = d * e' := by
  obtain ⟨y, hy⟩ := Push.exists_block hyp x
  choose s hs using hπ
  obtain ⟨C, _, _, _, _, f, h₁, h₂, h₃, -, h₄⟩ := exists_wreath π q
    (fun l => if l = x then v 0 else s (q (incl (loop l)))) ((v 0)⁻¹ * v 1) (v 2)
    (fun l => by split_ifs with h <;> simp [h, hv, hs, frame]) (by simp [hv, frame]) (hv 2) y
  refine ⟨_, _, inferInstance, _, inferInstance, f, ⟨constant, continuous_of_discreteTopology⟩,
    fun _ _ e => congrArg (·.1 1) e, funext fun i => show _ = constant (v i) from ?_, fun z =>
    ⟨_, Set.range_nonempty (f z).1, by simpa using h₄ z, fun e e' => show constant e * _ = _ * constant e' ↔ _ from ?_⟩⟩
  · fin_cases i <;> simp [frame, h₁, h₂, h₃ x hy.symm]
  · simp [RegularWreathProduct.ext_iff, funext_iff]

theorem frame_injective : Injective (eval (frame x)) := by
  refine fun w w' e => eq_of_finite_quotients fun Q _ _ _ _ q _ => ?_
  obtain ⟨_, _, _, _, _, f, ι, hι, h, -⟩ := exists_extension x hyp (1 : Q →* Unit) (fun _ => ⟨1, rfl⟩) 1
    (q ∘ basis) fun _ => rfl
  simp only [ext_basis q (eval (q ∘ basis)) (by simp)]
  exact hι (by simpa [h] using congr(f $e))

theorem exists_centraliser [Finite G] (q : ProSurface g (n + 1 + 1) →ₜ* G) (H : Subgroup G)
    (h₀ : q (frame x 0) ∈ H) (h₁ : q (frame x 1) ∈ H) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : TopologicalSpace Q) (_ : DiscreteTopology Q)
      (f : ProSurface g (n + 1 + 1) →ₜ* Q) (k : ℕ) (m : Q), (∀ z, m * f z * m⁻¹ = f z ↔ q z ∈ H) ∧
      (∀ i, rim i (f (incl (loop x))) (f (incl cusp)) ^ k = m) ∧ f cusp ^ k = 1 := by
  obtain ⟨E, _, _, π, s, m, hs, hm, hk, hH⟩ := Push.exists_centraliser H
  let : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  obtain ⟨Q, _, hQ, _, hd, f, ι, -, h, hD⟩ := exists_extension x hyp π (fun _ => ⟨_, hs _⟩) q
    ![m * s (q (frame x 0)), m * s (q (frame x 1)), s (q (frame x 2))] fun i => by fin_cases i <;> simp [hs, hm]
  have pow {u} (hu : u ∈ H) : ι (m * s u) ^ Nat.card G = ι m⁻¹ := by
    rw [← map_pow, ((hH _).2 (by rwa [hs])).mul_pow, ← map_pow, pow_card_eq_one', map_one, mul_one, hk]
  refine ⟨Q, _, hQ, _, hd, f, Nat.card G, ι m⁻¹, fun z => ?_, rim_pow_eq ?_ ?_, ?_⟩
  · obtain ⟨D, ⟨d, hd⟩, hπ, e⟩ := hD z
    simp only [mul_inv_eq_iff_eq_mul, e]
    simp only [← commute_iff_eq, Commute.inv_left_iff, hH]
    exact ⟨fun h => hπ d hd ▸ h d hd, fun h d hd => hπ d hd ▸ h⟩
  · exact (congrArg (· ^ _) (congrFun h 0)).trans (pow h₀)
  · exact map_mul f .. ▸ (congrArg (· ^ _) (congrFun h 1)).trans (pow h₁)
  · exact (congrArg (· ^ _) (congrFun h 2)).trans (by simp [← map_pow])

theorem mem_annulus_of_conj {l} (h : spin x z = power cusp l * z * (power cusp l)⁻¹) :
    z ∈ Set.range (eval (frame x)) := by
  refine mem_of_finite_quotients (isCompact_range (eval _).2).isClosed fun G _ _ _ _ q _ => ?_
  have mem (i) : q (frame x i) ∈ (eval (frame x)).1.range.map q.1 := ⟨_, ⟨_, eval_basis _ i⟩, rfl⟩
  obtain ⟨Q, _, _, _, _, f, k, m, hm, hr, hc⟩ := exists_centraliser hyp q _ (mem 0) (mem 1)
  have : ∀ z, f ((spin x ^ k) z) = inn m (f z) :=
    ext_incl (map_spin_pow f hr) (by rw [spin_pow_cusp]; exact ((hm _).2 (mem 2)).symm)
  refine (hm z).1 ((this z).symm.trans ?_)
  rw [pow_apply (by simp) (by simp) h]
  simp [power_pow_eq_one hc]

theorem mem_annulus : z ∈ Set.range (eval (frame x)) ↔ spin x z = z :=
  ⟨fun ⟨_, h⟩ => by simp [← h], fun h => mem_annulus_of_conj hyp (l := 1) (by simpa)⟩

theorem spin_loop_ne (h : y ≠ x) : proPush (loop x) (loop y) ≠ loop y := fun e => by
  obtain ⟨w, hw⟩ := (mem_annulus (x := x) (z := incl (loop y)) hyp).2 (by simp [e])
  have : eval ![basis 0, basis 0 * basis 2, basis 3] w = basis 1 := free_injective hyp h (by simpa [frame] using hw)
  have := congr(eval ![1, (.ofAdd 1 : Parity), 1, 1] $this.symm)
  rw [map_eval, eval_one (v := _ ∘ _) fun i => by fin_cases i <;> simp] at this
  simp at this

theorem mem_range_incl {i} (h : spin x z = incl (rim i (loop x) cusp) * z * (incl (rim i (loop x) cusp))⁻¹) :
    z ∈ Set.range incl := by
  refine mem_of_finite_quotients (isCompact_range incl.2).isClosed fun G _ _ _ _ q _ => ?_
  have mem (w) : q (incl w) ∈ incl.1.range.map q.1 := ⟨_, ⟨w, rfl⟩, rfl⟩
  obtain ⟨Q, _, _, _, _, f, k, m, hm, hr, -⟩ := exists_centraliser (x := x) hyp q _ (mem (loop x))
    (map_mul incl (loop x) cusp ▸ mem (loop x * cusp) :)
  have : ∀ z, f ((spin x ^ k) z) = f z :=
    ext_incl (fun y => (map_spin_pow f hr y).trans ((hm _).2 (mem _))) (by simp)
  refine (hm z).1 (.trans ?_ (this z))
  rw [pow_apply (by simp) (by simp) h]
  simp [hr]

theorem exists_keepsOrder {Z Z'} (hz : spin x z ≠ z)
    (h : spin x z = eval (frame x) Z * z * (eval (frame x) Z')⁻¹) (i) : ∃ k₀ ≠ 0, KeepsOrder i Z k₀ := by
  classical
  by_contra hk
  refine hz ((mem_annulus hyp).1 (mem_of_finite_quotients (isCompact_range (eval _).2).isClosed
    fun G _ _ _ _ q _ => by_contra fun hq => hk ⟨Nat.card G, Nat.card_pos.ne', fun Q _ _ _ _ v m k hv => ?_⟩))
  obtain ⟨H, hH, hq⟩ : ∃ H : Subgroup G, (∀ w, eval (q ∘ frame x) w ∈ H) ∧ q z ∉ H :=
    ⟨(eval (frame x)).1.range.map q.1, fun w => ⟨_, ⟨w, rfl⟩, map_eval q ..⟩, hq⟩
  replace hv (j) : update v i (m * v i * m⁻¹) j ^ k = 1 := by
    obtain rfl | e := eq_or_ne j i
    · simpa using hv (basis j)
    · simpa [e] using hv (basis j)
  generalize update v i (m * v i * m⁻¹) = v at hv ⊢
  let : TopologicalSpace (Q ≀ᵣ G) := ⊥
  have : DiscreteTopology (Q ≀ᵣ G) := ⟨rfl⟩
  let j (p : Q × G) : Q ≀ᵣ G := ⟨fun a => if a ∈ H then p.1 else 1, p.2⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Free 3 →ₜ* Q ≀ᵣ G, ∀ w, θ w = j (eval v w, eval (q ∘ frame x) w) := by
    refine ⟨⟨.mk' (fun w => j (eval v w, eval (q ∘ frame x) w)) fun w w' => ?_,
      (continuous_of_discreteTopology (f := j)).comp (by fun_prop)⟩, fun _ => rfl⟩
    ext a
    · by_cases ha : a ∈ H <;> simp [j, ha, H.mul_mem_cancel_left (inv_mem (hH w))]
    · simp [j]
  obtain ⟨_, _, _, _, _, f, ι, -, hf, hD⟩ := exists_extension x hyp (RegularWreathProduct.rightHom (D := Q))
    (fun a => ⟨⟨1, a⟩, rfl⟩) q (θ ∘ basis) (by simp [hθ, j])
  have pow (w) : f (eval (frame x) w) ^ (k * Nat.card G) = ι (j (eval v w ^ (k * Nat.card G), 1)) := by
    rw [map_eval, hf, ext_basis (eval _) (ι.comp θ) (by simp), ← map_pow]
    exact congrArg ι ((hθ _).trans (by simp [pow_mul]))
  have one : j (1, 1) = 1 := by ext <;> simp [j]
  have rims := rim_pow_eq (u := f (incl (loop x))) (t := f (incl cusp)) (m := 1) (k := k * Nat.card G)
    (by simpa [pow_mul, hv, one, frame] using pow (basis 0)) (by simpa [pow_mul, hv, one, frame] using pow (basis 1))
  have e : ∀ z, f ((spin x ^ (k * Nat.card G)) z) = f z := ext_incl (by simp [map_spin_pow f rims]) (by simp)
  obtain ⟨D, ⟨d, hd⟩, hπ, hD⟩ := hD z
  specialize e z
  rw [pow_apply (by simp) (by simp) h] at e
  simp only [map_mul, map_inv, map_pow, pow, mul_inv_eq_iff_eq_mul, hD] at e
  simpa [j, show d.2 = q z from hπ d hd, hq] using congr($(e d hd).1 1)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Stability
