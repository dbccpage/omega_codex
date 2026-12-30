import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.ChevalleyEilenbergDifferential
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeRhamDifferentialSquare

variable {L W : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W]

theorem removeNth_cons_succ {n : ℕ} (x : L) (v : Fin (n + 1) → L) (i : Fin (n + 1)) :
    Fin.removeNth i.succ (Fin.cons x v : Fin (n + 2) → L) = Fin.cons x (Fin.removeNth i v) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.removeNth_apply]
  · simp [Fin.removeNth_apply, Fin.succ_succAbove_succ]

theorem removeNth_cons_ne {n : ℕ} (x : L) (v : Fin (n + 1) → L) (m : Fin (n + 2)) (hm : m ≠ 0)
    (h : (m : ℕ) - 1 < n + 1) :
    Fin.removeNth m (Fin.cons x v : Fin (n + 2) → L) = Fin.cons x (Fin.removeNth ⟨(m : ℕ) - 1, h⟩ v) := by
  obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.2 hm
  rw [removeNth_cons_succ, fix_idx]

theorem swap01 {n : ℕ} (ω : L [⋀^Fin (n + 2)]→ₗ[ℂ] W) (u v : L) (Z : Fin n → L) :
    ω (Fin.cons u (Fin.cons v Z)) = -ω (Fin.cons v (Fin.cons u Z)) := by
  have := ω.map_swap (Fin.cons u (Fin.cons v Z)) (i := 0) (j := 1) (by simp [Fin.ext_iff])
  have h2 : (Fin.cons u (Fin.cons v Z) : Fin (n + 2) → L) ∘ ⇑(Equiv.swap (0 : Fin (n + 2)) 1) =
      Fin.cons v (Fin.cons u Z) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · have h3 : (i.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
        have h4 : (i.succ.succ : Fin (n + 2)) ≠ 1 := by simp [Fin.ext_iff]
        simp [Equiv.swap_apply_of_ne_of_ne h3 h4]
  rw [h2] at this
  rw [this, neg_neg]

theorem ext_curry {n : ℕ} (φ ψ : L [⋀^Fin (n + 1)]→ₗ[ℂ] W) (h : ∀ Y, φ.curryLeft Y = ψ.curryLeft Y) :
    φ = ψ := by
  ext X
  have := congrArg (fun f => f (Fin.tail X)) (h (X 0))
  simpa [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons, Fin.cons_self_tail] using this

variable (b : L →ₗ[ℂ] L →ₗ[ℂ] L) (a : L →ₗ[ℂ] W →ₗ[ℂ] W)

def LL (Y : L) : (n : ℕ) → (L [⋀^Fin n]→ₗ[ℂ] W) → L [⋀^Fin n]→ₗ[ℂ] W
  | 0, ω => AlternatingMap.constOfIsEmpty ℂ L (Fin 0) (a Y (ω ![]))
  | n + 1, ω => (dd b a (n + 1) ω).curryLeft Y + dd b a n (ω.curryLeft Y)

theorem alt_sub {n : ℕ} (f g : L →ₗ[ℂ] L [⋀^Fin n]→ₗ[ℂ] W) :
    AlternatingMap.alternatizeUncurryFin (f - g) =
      AlternatingMap.alternatizeUncurryFin f - AlternatingMap.alternatizeUncurryFin g := by
  simpa using (AlternatingMap.alternatizeUncurryFinLM (R := ℂ) (M := L) (N := W) (n := n)).map_sub f g

theorem differential_sub₂ (n : ℕ) (ω₁ ω₂ : L [⋀^Fin n]→ₗ[ℂ] W) :
    dd b a n (ω₁ - ω₂) = dd b a n ω₁ - dd b a n ω₂ := by
  have h1 : actF a (ω₁ - ω₂) = actF a ω₁ - actF a ω₂ := by ext; simp [actF]
  cases n with
  | zero => simp only [dd]; rw [h1, alt_sub]
  | succ n =>
    have h2 : brF b (ω₁ - ω₂) = brF b ω₁ - brF b ω₂ := by ext; simp [brF]
    simp only [dd]; rw [h1, h2, alt_sub, LinearMap.comp_sub, alt_sub, smul_sub]; abel

theorem lieDerivative_sub (Y : L) (n : ℕ) (ω₁ ω₂ : L [⋀^Fin n]→ₗ[ℂ] W) :
    LL b a Y n (ω₁ - ω₂) = LL b a Y n ω₁ - LL b a Y n ω₂ := by
  cases n with
  | zero => ext X; simp [LL]
  | succ n =>
    have hc : (ω₁ - ω₂).curryLeft Y = ω₁.curryLeft Y - ω₂.curryLeft Y := by
      ext; simp [AlternatingMap.curryLeft_apply_apply]
    simp only [LL]
    rw [differential_sub₂, hc, differential_sub₂]
    ext X; simp [AlternatingMap.curryLeft_apply_apply]; abel

theorem hA (n : ℕ) (ω : L [⋀^Fin (n + 1)]→ₗ[ℂ] W) (Y : L) (X : Fin (n + 1) → L) :
    (∑ i : Fin (n + 2), ((-1 : ℂ) ^ (i : ℕ)) • a ((Fin.cons Y X : Fin (n + 2) → L) i)
        (ω (Fin.removeNth i (Fin.cons Y X : Fin (n + 2) → L)))) =
      a Y (ω X) - ∑ i : Fin (n + 1), ((-1 : ℂ) ^ (i : ℕ)) • a (X i) (ω (Fin.cons Y (Fin.removeNth i X))) := by
  rw [Fin.sum_univ_succ]
  simp [removeNth_cons_succ, pow_succ, sub_eq_add_neg]

theorem bracket_term_cons (k : ℕ) (ω : L [⋀^Fin (k + 1)]→ₗ[ℂ] W) (Y : L) (X : Fin (k + 1) → L) :
    pr (fun X Y => b X Y) (k + 1) ω (Fin.cons Y X) =
      -(∑ m : Fin (k + 1), ((-1 : ℂ) ^ (m : ℕ)) • ω (Fin.cons (b Y (X m)) (Fin.removeNth m X))) +
      ∑ i : Fin (k + 1), ∑ m : Fin (k + 1), if i < m then ((-1 : ℂ) ^ ((i : ℕ) + (m : ℕ))) •
        ω (Fin.cons (b (X i) (X m)) (Fin.removeNth m (Fin.cons Y (Fin.removeNth i X) : Fin (k + 1) → L))) else 0 := by
  simp only [pr]
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp [pow_succ, Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp [removeNth_cons_succ]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [show (i : ℕ) + 1 + ((m : ℕ) + 1) = (i : ℕ) + (m : ℕ) + 2 by ring, pow_add]; simp
    · rfl

theorem hP (n : ℕ) (ω : L [⋀^Fin (n + 1)]→ₗ[ℂ] W) (Y : L) (X : Fin (n + 1) → L) :
    pr (fun X Y => b X Y) (n + 1) ω (Fin.cons Y X) + pr (fun X Y => b X Y) n (ω.curryLeft Y) X =
      -∑ m : Fin (n + 1), ((-1 : ℂ) ^ (m : ℕ)) • ω (Fin.cons (b Y (X m)) (Fin.removeNth m X)) := by
  rw [bracket_term_cons, add_assoc, add_eq_left]
  cases n with
  | zero => simp [pr]
  | succ n =>
    simp only [pr]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with h
    · have hm : m ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) h).ne'
      rw [removeNth_cons_ne _ _ m hm (by have := m.isLt; omega), swap01, AlternatingMap.curryLeft_apply_apply]
      simp [Matrix.vecCons]
    · simp

theorem LL_succ_eq_sub_alternating_sum (hb : ∀ X Y, b X Y = -b Y X) (Y : L) (n : ℕ) (ω : L [⋀^Fin (n + 1)]→ₗ[ℂ] W)
    (X : Fin (n + 1) → L) :
    LL b a Y (n + 1) ω X =
      a Y (ω X) - ∑ m : Fin (n + 1), ((-1 : ℂ) ^ (m : ℕ)) • ω (Fin.cons (b Y (X m)) (Fin.removeNth m X)) := by
  simp only [LL, AlternatingMap.add_apply, AlternatingMap.curryLeft_apply_apply]
  rw [dd_apply_eq_chevalleyEilenberg b a hb, dd_apply_eq_chevalleyEilenberg b a hb]
  simp only [ce, Matrix.vecCons]
  rw [add_add_add_comm, hP, hA]
  simp [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]
  abel

end ArtinGaloisProofs.DeRhamDifferentialSquare
