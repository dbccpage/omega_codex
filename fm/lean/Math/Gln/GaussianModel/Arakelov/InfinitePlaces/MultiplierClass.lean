import Gln.GaussianModel.Arakelov.InfinitePlaces.MeanVolumeFormula

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Current.Infinite.Sheaf
open Filter Topology Function MulOpposite GaussianFoundations.Laurent Locus Finset
open QuaternionForms hiding mix
open GaussianVarieties (Qbar Germs)
open GaussianVarieties.Jets (kos kos_apply)
open Fintype (card)
variable {σ ι A F R E : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E]
  [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {τ : Maass.Scale} [Divisible τ] {𝔓 : Infinite τ γ E} {H : 𝔓.Host Y} {z : Fin (card σ + 1) → Y.tame τ} {u a : ι → ℚ} {ε : ℝ}

variable (H) in
structure Loose {r} (z : Fin (r + 1) → Y.tame τ) (u : ι → ℚ) : Prop where
  nonneg : 0 ≤ u
  le : u ≤ 1
  mem (j) : (z j).1 ∈ (Y.singles τ).deg (u, 0)
  null {S : Sheaf H} {a : ι → ℚ} : S.Good a → ∀ b ≥ a, koszulHomologySize Rk (H.space.form <| z ·) S.obj (u, 0) (b, 0) = 0

theorem Divides.loose {t : ℚ} (h : Divides z (t • .unit) ε) (pos : 0 ≤ ε) (p : 0 ≤ t) (l : t ≤ 1) : Loose H z (t • 1) := by
  have mem := ray_eq (σ := σ) (ι := ι) t ▸ h.mem
  refine ⟨fun _ => by simpa, fun _ => by simpa, mem, fun {S a} good b le => ?_⟩
  have small (t) := (small_varpi (Y := Y) (τ := τ) t).mem const_mem
  have deep (j) : _ * _ ∈ (Y.singles τ).deg (.const (-ε) + .unit) := Graded.mul_mem (small ε) ((Y.frame τ).mem j)
  refine bot_unique ((koszulHomologySize_le Rk (L := S.obj) (ρ := H.space.form) (u := .unit) (y := fun j => ⟨_, (deep j).1⟩) (c := card σ + 2) (by simp)
    (fun j => S.stable.mem (weaken (deep j) (by simp) (by simp [pos]))) (S.stable.mem <| mem ·) (fun j => ?_) fun m _ n _ => ?_).trans (mul_zero _).le)
  · obtain ⟨g, k, e⟩ := h.out (B := (card σ + 2) • .unit - t • .unit + .const (-ε)) (((Y.cone.nsmul_mem (Positive.unit.smul (sub_nonneg.2 l)) (card σ + 2) : Y.Positive _).add (.const (-ε))).cast (by module))
      (add_mem (sub_mem (nsmul_mem unit_mem _) ray_mem) const_mem) (weaken (Graded.pow_mem (deep j) (card σ + 2)) (by ext; simp) fun _ => by simp; nlinarith [(card σ).cast_nonneg (α := ℝ)])
    exact ⟨fun i => ⟨_, (k i).1⟩, fun i => S.stable.mem (Graded.cast (k i) (by ext <;> simp)), Subtype.ext (by simpa [mul_comm (g _)] using e)⟩
  have eq (c) : kos (fun j => H.space.form ⟨_, (deep j).1⟩) c = (H.space.form ⟨_, (small ε).1⟩ <| kos H.space.axis c ·) := by ext; simp [kos_apply, ← Module.End.mul_apply, ← map_mul]; rfl
  rw [show (b, 0) + m • (t • 1, 0) + n • MetrisedLineBundle.unit = ((b + m • t • 1 + n, 0) : MetrisedLineBundle σ ι) by ext <;> simp]
  refine (Rk.mono_left fun c i => ?_).trans (Rk.closure_self _).le
  refine Rk.closed_closure _ (bot_unique ((Rk.anti_right (Arch.le_closure (t := ε) fun _ i => ?_)).trans (good _ (le.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (b := m • t • 1) fun _ => by
    simp; positivity) n.cast_nonneg'))).le)) ⟨i.1, funext fun V => ?_⟩
  · obtain ⟨_, ⟨c, k, rfl⟩, rfl⟩ := ((𝔓.tensorScalarPowerAction Y).within pos).mem_mulϖ.1 i; exact ⟨c, k, (eq c).trans (funext fun _ => H.space.varpi _ _ pos)⟩
  · simpa [form_varpi] using congr(H.space.form ⟨_, (small (-ε)).1⟩ ($((eq c).symm.trans i.2) V))

theorem Loose.dense (h : Loose H z u) {S : Sheaf H} (w : ℕ) (good : S.Good (a - card σ • w • u)) : Rk (S.obj (a + w • u, 0)) (⨆ j, (S.obj (a, 0)).map (H.space.form (z j ^ w))) = 0 := by
  have mem (j) := S.stable.mem (h.mem j)
  refine bot_unique (le_trans (by simp [-nsmul_eq_mul]) ((top_le_koszulInexactness Rk (H.space.form <| z · ^ w) S.obj (w • (u, 0)) (a, 0)).trans ((koszulHomologySize_le Rk (c := w + 1) w.succ_pos mem (fun j => Graded.pow_mem (mem j) w)
    (fun j => ⟨Pi.single j (z j), fun k => ?_, by simp [Pi.single_apply, pow_succ]⟩) fun m _ n _ => ?_).trans (mul_zero _).le)))
  · obtain rfl | n := eq_or_ne k j; simpa [-nsmul_eq_mul, add_smul] using mem k; simp [n]
  simpa [-nsmul_eq_mul] using h.null good _ (le_add_of_le_of_nonneg (le_add_of_nonneg_right (nsmul_nonneg (nsmul_nonneg h.1 w) m)) (nsmul_nonneg h.1 n))

theorem eventually_loose {r} {K : GaussianVarieties.Heart.Bundle R r} (𝔓 : Infinite τ γ E) (Y : Locus σ ι A) (lin : Theta.IsLinear K) : ∀ᶠ N : ℕ in atTop, ∀ {H : 𝔓.Host Y} {S : Sheaf H} {e} (k : 𝔓.Fixed e S.obj) (off) {z u}
    (m : Loose H z u) {φ n a}, Adds (𝔓 := 𝔓) φ n → S.Good (a - n - N) → (theta k off m.mem K).Good (a - n) ∧ φ (theta k off m.mem K) a = mix K u (φ S) a := by
  filter_upwards [(eventually_all_finset (range (r + 3))).2 fun p _ => Space.eventually_exact (Y := Y) (G := MetrisedLineBundle σ ι) 𝔓 K p, eventually_ge_atTop (r + 3)]
    with N exact big H S e k off z u m φ n a h good
  have le {b} (l : a - n ≤ b) (k : ℤ) (i : -N ≤ k) : a - n - N ≤ b + k • u := fun j => by
    have p := l j; have q := m.1 j; have s := m.2 j; qify at i; simp at p q s ⊢; nlinarith [Nat.cast_nonneg (α := ℚ) N]
  have fine p : (S.shift (K.tw (p + 2) • u)).Good (a - n) := .shift (good.mono (le le_rfl _ (by rw [lin.tw]; omega)))
  have := lin.finite _ le_rfl
  refine (h.chain (H := fun p => H.pi (K.cx.V p)) (K := fun p => pi fun _ : K.cx.V p => S.shift (K.tw p • u)) (diff k off m.mem K) (N := r + 3) (fun p D v i => ?_) (fun _ => Subsingleton.elim ..) fun p l => ⟨.pi fun _ => fine p, fun b i => ?_⟩).imp_right (·.trans ?_)
  · obtain ⟨_, h⟩ := (Space.eventually_exact (Y := Y) (G := MetrisedLineBundle σ ι) 𝔓 K p).exists
    exact ((h (z := z) (u := (u, 0)) k (fun j => S.stable.mem (m.mem j)) D).1 ⟨v, rows_eq (S := S) K _ ▸ i, rfl⟩).2
  · rw [Hom.ker_obj, rows_eq, rows_eq]
    refine (exact p (mem_range.2 l) (z := z) (u := (u, 0)) k (fun j => S.stable.mem (m.mem j)) _).2 fun k l => ?_
    rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]; exact m.null good _ (le i k (abs_le.1 l).1)
  simp [h.pi fun _ => fine _, h.shift, mix, sum_range_succ _ (r + 2), mul_assoc, -zsmul_eq_mul]

end Arakelov.Current.Infinite.Sheaf
