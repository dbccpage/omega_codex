import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Order

open Function Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X]
  [EntropyCone X] {Γ Δ σ τ : Type} [Finite Γ] [Finite Δ] [Fintype σ] [Fintype τ]
  [Nonempty Γ] {x y : σ → CenteredFamily X Γ} {E : SampleSpace → σ → Γ}

omit [Fintype σ] in
theorem coneSum_apply (s : Finset σ) (D : SampleSpace → Γ) : coneSum s x D = coneSum s (x · D) :=
  map_coneSum (f := fun z : CenteredFamily X Γ => z D) (zero_apply D) (add_apply · · D) s x

noncomputable def pi (y : σ → CenteredFamily X Γ) : CenteredFamily X (σ → Γ) :=
  coneSum .univ fun s => (y s).comap _ (isBalanced_eval s)

theorem pi_apply (y : σ → CenteredFamily X Γ) (hE : Uniform E) :
    pi y E = coneSum .univ fun s => y s (E · s) :=
  (coneSum_apply ..).trans (coneSum_congr fun _ _ => comap_apply _ _ _ hE)

theorem pi_one : pi (fun _ : σ => (1 : CenteredFamily X Γ)) = 1 := ext fun E hE => by
  rw [pi_apply _ hE, one_apply hE, coneSum_congr fun s _ => one_apply (hE.apply s)]
  exact (info_tuple hE).symm

theorem inner_pi : ⟪pi x, pi y⟫ = ∑ s, ⟪x s, y s⟫ := by
  have hE := uniform_uniformVariable (σ → Γ)
  simpa only [← pi_apply _ hE, inner_apply] using
    inner_coneSum_of_independent hE (fun s => (x s).dependsOnVar (hE.apply s))
      (fun s => (y s).dependsOnVar (hE.apply s)) .univ

theorem pi_single [DecidableEq σ] (s : σ) (z : CenteredFamily X Γ) :
    pi (Pi.single s z) = z.comap _ (isBalanced_eval s) :=
  (coneSum_eq_single (Finset.mem_univ s) fun t ht => by simp [ht]).trans (by simp)

section Order

variable [AddCommGroup Δ] {x : τ → CenteredFamily X Δ} {z : CenteredFamily X Δ}
    {w : CenteredFamily X Γ}

theorem LeAlong.sum {f : σ → Γ → Δ} (h : ∀ s, LeAlong (f s) z w) : LeAlong (∑ s, f s) z w :=
  Finset.sum_induction f (LeAlong · z w) (fun _ _ => .add) .zero fun s _ => h s

omit [Fintype σ] in
theorem LeAlong.coneSum_coneSum {f : Γ → Δ} {x : σ → CenteredFamily X Δ} (s : Finset σ)
    (h : ∀ i, LeAlong f (x i) (y i)) : LeAlong f (coneSum s x) (coneSum s y) :=
  coneSum_induction_on₂ (P := fun _ => (LeAlong f · ·)) s zero_left fun i _ _ _ _ _ =>
    (h i).leAlong_coneAdd

theorem LeAlong.pi_right {s : σ} {f : Γ → Δ} (h : LeAlong f z (y s)) :
    LeAlong (fun v => f (v s)) z (pi y) := by
  classical
  rw [← coneSum_single s z]
  refine coneSum_coneSum _ fun r => ?_
  obtain rfl | ne := eq_or_ne r s
  · simpa using! h.comap_right (isBalanced_eval r)
  · simpa [ne] using zero_left

theorem LeAlong.pi_left {f : Γ → τ → Δ} (h : ∀ t, LeAlong (f · t) (x t) w) :
    LeAlong f (pi x) w := by
  classical
  let e (t : τ) (v : Γ) : τ → Δ := Pi.single t (f v t)
  suffices single : ∀ t, LeAlong (e t) (pi x) w from
    .congr (.sum single) (by simp [e, Finset.univ_sum_single])
  intro t
  rw [← coneSum_single t w]
  refine coneSum_coneSum _ fun r => .comap_left ?_ (Pi.evalAddMonoidHom (fun _ => Δ) r) _ rfl
  obtain rfl | ne := eq_or_ne r t
  · simpa [e, comp_def] using h r
  · exact zero.congr (by simp [e, ne])

theorem pi_le_pi {x' : τ → CenteredFamily X Δ} (h : ∀ t, x t ≤ x' t) : pi x ≤ pi x' :=
  .pi_left fun t => .pi_right (f := id) (h t)

end Order

theorem pi_leAlong_pi_of_entries {q : ℕ} [NeZero q] {x : τ → CenteredFamily X (ZMod q)}
    {y : σ → CenteredFamily X (ZMod q)}
    {M : Matrix τ σ (ZMod q)} (h : ∀ t s, M t s ≠ 0 → LeAlong (M t s * ·) (x t) (y s)) :
    LeAlong M.mulVecLin (pi x) (pi y) := by
  refine .pi_left fun t => .congr (.sum (f := fun s v => M t s * v s) fun s => ?_)
    (by simp [Matrix.mulVec, dotProduct])
  by_cases zero : M t s = 0
  · simpa [zero] using! LeAlong.zero
  · exact (h t s zero).pi_right

end ModP.CenteredFamily
