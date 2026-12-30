import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.DegreesLemmas
set_option autoImplicit false
noncomputable section
open MvPolynomial SiegelZilberPink SiegelEffective
open AbelianUniformBounds.P.MarkedBlockSum (ee)

theorem AndrePinkZannierTheory.P.degreeScaling_holds₂ (a2 : SiegelZilberPink.A2) : AndrePinkZannierTheory.DegreeScaling := by
  intro g h N _ lv s hs W sub w ω ω1
  obtain ⟨st, -, -, nz, -⟩ := a2 (g + h) N _ lv.1
  have sg : ∀ τ ∈ W, AndrePinkZannierTheory.blk τ s ∈ siegel (g + h) := fun τ m => AbelianUniformBounds.P.MarkedBlockSum.sg finSumFinEquiv (sub m) hs
  have nb : ∀ τ ∈ W, ∀ c, thetaNull₂ N (AndrePinkZannierTheory.blk τ s) c =
      thetaNull₂ N τ (c ∘ ee finSumFinEquiv ∘ Sum.inl) * thetaNull₂ N s (c ∘ ee finSumFinEquiv ∘ Sum.inr) :=
    fun τ m c => AbelianUniformBounds.P.MarkedBlockSum.theta_blockSum finSumFinEquiv (sub m) hs _
  have io : ∀ (c : Fin (w + 2) → LevelCharacteristic (g + h) N) e (P : MvPolynomial (Fin (w + 2)) ℂ), P.IsHomogeneous e →
      ((∀ x ∈ AndrePinkZannierTheory.io N s W, eval (thetaNull₂ N x ∘ c) P = 0) ↔ ∀ τ ∈ W, eval (thetaNull₂ N (AndrePinkZannierTheory.blk τ s) ∘ c) P = 0) := fun c e P hP => by
    have k : ∀ γ ∈ stab (g + h) N, ∀ τ ∈ W, (eval (thetaNull₂ N (act γ.1 (AndrePinkZannierTheory.blk τ s)) ∘ c) P = 0 ↔ eval (thetaNull₂ N (AndrePinkZannierTheory.blk τ s) ∘ c) P = 0) :=
      fun γ hγ τ m => by
        obtain ⟨r, r0, q⟩ := (st γ).1 hγ _ (sg τ m)
        rw [q]
        exact AndrePinkZannierTheory.P.DegreeScalingLemmas.sm hP r0 (thetaNull₂ N (AndrePinkZannierTheory.blk τ s) ∘ c)
    refine ⟨fun q τ m => (k 1 (one_mem _) τ m).1 (q _ ⟨1, one_mem _, _, ⟨τ, m, rfl⟩, rfl⟩), ?_⟩
    rintro q _ ⟨γ, hγ, _, ⟨τ, m, rfl⟩, rfl⟩
    exact (k γ hγ τ m).2 (q τ m)
  have ω' : ((1 : ℕ) : ℝ) ≤ ω := Nat.cast_one.trans_le ω1
  constructor
  · intro q c
    by_cases ne : W.Nonempty
    · obtain ⟨τ₀, m₀⟩ := ne
      obtain ⟨c₀, h₀⟩ : ∃ c₀, thetaNull₂ N (AndrePinkZannierTheory.blk τ₀ s) c₀ ≠ 0 := Function.ne_iff.1 (nz _ (sg τ₀ m₀))
      rw [nb τ₀ m₀] at h₀
      choose f f1 f2 using fun i => AndrePinkZannierTheory.P.DegreeScalingLemmas.glue (ee finSumFinEquiv) (c i) (c₀ ∘ ee finSumFinEquiv ∘ Sum.inr)
      obtain ⟨e, P, h1, h2, h3, h4⟩ := q f
      obtain ⟨d, -, h5⟩ := h3.1
      refine ⟨e, P, h1, h2, h3, fun τ m => (AndrePinkZannierTheory.P.DegreeScalingLemmas.sm h5 (right_ne_zero_of_mul h₀) _).1 ?_⟩
      refine (congrArg (eval · P) (_root_.funext fun i => ?_)).trans ((io f d P h5).1 h4 τ m)
      refine (mul_comm _ _).trans (Eq.symm ((nb τ m (f i)).trans ?_))
      rw [f1, f2]
      rfl
    · exact ⟨1, X 0, ω', X_ne_zero _, ⟨⟨1, le_rfl, isHomogeneous_X ℂ 0⟩, fun _ => trivial⟩, fun τ m => absurd ⟨τ, m⟩ ne⟩
  · intro q c
    by_cases z : ∃ i, thetaNull₂ N s (c i ∘ ee finSumFinEquiv ∘ Sum.inr) = 0
    · obtain ⟨i, hi⟩ := z
      refine ⟨1, X i, ω', X_ne_zero _, ⟨⟨1, le_rfl, isHomogeneous_X ℂ i⟩, fun _ => trivial⟩, (io c 1 _ (isHomogeneous_X ℂ i)).2 fun τ m => ?_⟩
      rw [eval_X, Function.comp_apply, nb τ m, hi, mul_zero]
    · obtain ⟨e, P, h1, h2, ⟨⟨d, h3, h5⟩, -⟩, h4⟩ := q fun i => c i ∘ ee finSumFinEquiv ∘ Sum.inl
      obtain ⟨Q, q1, q2, q3⟩ := AndrePinkZannierTheory.P.DegreeScalingLemmas.scale h5 h2 fun i o => z ⟨i, o⟩
      refine ⟨e, Q, h1, q1, ⟨⟨d, h3, q2⟩, fun _ => trivial⟩, (io c d Q q2).2 fun τ m => ?_⟩
      exact (congrArg (eval · Q) (_root_.funext fun i => nb τ m (c i))).trans ((q3 _).trans (h4 τ m))
