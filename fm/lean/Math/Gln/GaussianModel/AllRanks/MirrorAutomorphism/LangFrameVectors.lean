import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameKernel
import Gln.GaussianModel.AllRanks.ShtukaField.FrameComparison

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset Lin.Sub Function

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {Q Q' : Width (deepScale τ p)} [Q.Linear] [Q'.Linear] {𝕜 : Residue W p}
  {θ κ : ℝ} {Λ I : Type} {m : ℕ}

theorem sum_fibre_cases {S : Finset I} {a : I → ZMod p} (i : Set.InjOn a S) {f : I → ℝ} {j} {P : ℝ → Prop} (z : P 0) (h : ∀ t ∈ S, a t = j → P (f t)) :
    P (∑ t ∈ S with a t = j, f t) := by
  obtain e | ⟨t, m⟩ := eq_empty_or_nonempty {t ∈ S | a t = j}
  · rwa [e]
  have n := mem_filter.1 m
  rw [sum_eq_single_of_mem t m fun s o e => (e (i (mem_filter.1 o).1 n.1 ((mem_filter.1 o).2.trans n.2.symm))).elim]
  exact h t n.1 n.2

theorem exists_lang_vectors (F' : 𝕜.ordinary.Frame Q') (F : 𝕜.ordinary.Frame Q) (pos : 0 < Q.scale) (two : 2 ≤ m) (k0 : 0 ≤ κ)
    (wide : 2 * p * κ * Q.scale < Q'.scale) (t0 : 0 ≤ θ) (v : Λ → ℝ) (a : I → ZMod p) {O : Λ → ZMod p → I → ℝ} (le : ∀ l k t, O l k t ≤ κ) (M : ℕ) :
    ∃ R : Λ → 𝕜.k.Sub (Fin (m * M) ⊕ Unit), (∀ l, On F'.sitesᶜ ((R l).comap .inl)) ∧
      ∀ (γ : ZMod p → ℝ) (S : Finset I) (ψ : Λ → I → ℝ) δ, 0 ≤ γ → |(m : ℝ) * ∑ c, γ c - 1| < 1 → (∀ c, γ c * Q'.scale < θ * Q.scale) →
      0 ≤ δ → Set.InjOn a S → (∀ l t, ψ l t ∈ Set.Icc 0 1) → (∀ l, ∑ t ∈ S, ψ l t + δ * #S ≤ M) →
      (∀ k, ∃ (σ : I ≃ I) (b : _), (∀ t ∈ S, a (σ t) = a t + b ∧ ∀ l c, 0 < γ c → |O l (k + c * a (σ t)) (σ t) - ψ l t| ≤ δ) ∧
        ∀ t l c, 0 < γ c → 0 < O l (k + c * a (σ t)) (σ t) → t ∈ S) →
      Akin (θ + 3 * (δ * #S) + (2 + M) * |(m : ℝ) * ∑ c, γ c - 1|) (fun l => (R l).relImage ((F'.residueOrderPolys 1 γ).pow _))
        fun l => F.model (v l) S (fun t => (a t).val) (ψ l) := by
  let o l (b : ZMod p × ZMod p) := ⨆ t : {t // a t = b.1}, max (O l b.2 t) 0
  have o0 l b : 0 ≤ o l b := Real.iSup_nonneg (by simp)
  have o1 l b : o l b ≤ κ := Real.iSup_le (fun _ => max_le (le ..) k0) k0
  obtain ⟨R, off, -, h⟩ := exists_lang_off (n := m * M) F' F pos two wide t0 v (o := fun l => if lineMass (o l) ≤ M then o l else 0)
    (fun l b => by dsimp; split <;> simp [o0]) (fun l b => by split <;> simp [o1, k0]) fun l => by
      push_cast; gcongr; split; exacts [‹_›, by simp [lineMass]]
  refine ⟨R, off, fun γ S ψ δ z one thin d0 inj icc many near => ?_⟩
  choose σ b near out using near
  have m2 : (2 : ℝ) ≤ m := mod_cast two
  obtain ⟨u, bu, h⟩ := h γ b z (by nlinarith [(abs_lt.1 one).2]) thin
  obtain ⟨c, -, g⟩ := exists_lt_of_sum_lt (s := univ) (f := 0) (g := γ) (by simp; nlinarith [(abs_lt.1 one).1])
  refine (Alike.image bu _).symm.trans_akin (.of_dist fun l => ?_)
  have up t : 0 ≤ ψ l t + δ := add_nonneg (icc l t).1 d0
  have mass : lineMass (o l) ≤ ∑ t ∈ S, ψ l t + δ * #S := (div_le_iff₀' (mod_cast p.2.pos)).2 <| calc
    _ = ∑ k, ∑ j, o l (j, k + c * j) := by
      rw [Fintype.sum_prod_type, eq_comm, sum_comm]; exact sum_congr rfl fun j _ => Equiv.sum_comp (.addRight _) fun k => o l (j, k)
    _ = ∑ k, ∑ j, o l (j + b k, k + c * (j + b k)) := sum_congr rfl fun k _ => (Equiv.sum_comp (.addRight _) fun j => o l (j, k + c * j)).symm
    _ ≤ ∑ _ : ZMod p, ∑ j, ∑ t ∈ S with a t = j, (ψ l t + δ) := by
      gcongr with k _ j
      have n := sum_nonneg fun t (_ : t ∈ {t ∈ S | a t = j}) => up t
      refine Real.iSup_le (fun ⟨t, e⟩ => max_le ((le_or_gt _ 0).elim (·.trans n) fun q => ?_) n) n
      obtain ⟨t, rfl⟩ := (σ k).surjective t
      dsimp at e q ⊢
      rw [← e] at q ⊢
      have m := out k t l c g q
      exact (sub_le_iff_le_add'.1 (abs_le.1 ((near k t m).2 l c g)).2).trans
        (single_le_sum (fun t _ => up t) (mem_filter.2 ⟨m, add_right_cancel ((near k t m).1.symm.trans e)⟩))
    _ = _ := by rw [sum_fiberwise, sum_add_distrib]; simp [mul_comm]; ring
  have h := h l (fun j => ∑ t ∈ S with a t = j, max (ψ l t - δ) 0) (fun _ => sum_nonneg (by simp))
    (fun _ => sum_fibre_cases (P := (· ≤ 1)) inj zero_le_one fun t _ _ => max_le (by linarith [(icc l t).2]) zero_le_one)
  simp only [mass.trans (many l), ite_true] at h
  have h := h fun k j c g => sum_fibre_cases (P := (· ≤ _)) inj (o0 ..) fun t m e => by
    rw [← e, ← (near k t m).1]
    exact le_ciSup_of_le ⟨κ, Set.forall_mem_range.2 fun _ => max_le (le ..) k0⟩ ⟨σ k t, rfl⟩
      (max_le_max_right _ (by linarith [(abs_le.1 ((near k t m).2 l c g)).1]))
  rw [← F.model_eq_residueOrderPolys pos (s := fun t => (a t).val) (by simp [Residue.Has]), sum_fiberwise] at h
  have d := F.dist_model_le (S := S) (s := fun t => (a t).val) (fun _ _ => .nat _) (v l) (v l) (ψ l · - δ) (ψ l)
  have s := sum_le_sum fun t (_ : t ∈ S) => le_max_left (ψ l t - δ) 0
  simp only [sub_self, abs_zero, sub_sub_cancel_left, abs_neg, abs_of_nonneg d0, sum_sub_distrib, sum_const, nsmul_eq_mul] at d s
  have n : 0 ≤ lineMass (o l) := div_nonneg (sum_nonneg fun _ _ => o0 ..) (by simp)
  have e : (m * ∑ c, γ c - 1) * lineMass (o l) ≤ |(m : ℝ) * ∑ c, γ c - 1| * M := by gcongr; exacts [le_abs_self _, mass.trans (many l)]
  refine (dist_triangle ..).trans ((add_le_add h d).trans ?_)
  linarith [max_le (a := m * lineMass (o l) * ∑ c, γ c - ∑ t ∈ S, max (ψ l t - δ) 0) (b := 0) (c := |(m : ℝ) * ∑ c, γ c - 1| * M + 2 * (δ * #S))
    (by linarith) (by positivity)]

end Grand.Mirror
