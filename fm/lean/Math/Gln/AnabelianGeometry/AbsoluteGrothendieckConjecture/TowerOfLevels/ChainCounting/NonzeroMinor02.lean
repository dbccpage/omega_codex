import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.FreenessReduction

namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem fix_io {g : ℕ} (G : GaussField₂ p g) (σ : G.De) (c : ℂ_[p]) : σ.1 (G.io c) = G.io c := by
  refine σ.2.2 _ ?_
  show G.io c ∈ (G.FF : Set G.CC)
  rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).mpr ⟨c, rfl⟩)))

theorem fix_θ {g : ℕ} (G : GaussField₂ p g) (σ : G.De) (j : Fin g) : σ.1 (G.θ j) = G.θ j := by
  refine σ.2.2 _ ?_
  show G.θ j ∈ (G.FF : Set G.CC)
  rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))

variable {X : Ctx p} {M : L0.Mod X} (z : Pt M)

theorem aut_fixes_beta₂ (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := by
  simp only [Pt.β, map_sum, map_mul, fix_io, fix_θ]

theorem point_beta_injective₄ (hI : In p) (a b : M.B) (h : z.β a = z.β b) : a = b := by
  have h0 : z.β (a - b) = 0 := by
    have := top_beta_add z (a - b) b
    rw [sub_add_cancel, h] at this
    exact right_eq_add.mp this
  obtain ⟨c, hc, hb⟩ := (hI.cl X M z).2.1
  have h1 := hb (a - b)
  rw [h0, norm_zero] at h1
  have h2 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

theorem torsor_cocycle_eq_of_apply_eq (hI : In p) (x : z.G.CC) (σ : z.G.De) (a : M.B) (h : σ.1 x = x + z.β a) : z.P x σ = a := by
  have ha : z.β a = σ.1 x - x := by rw [h]; ring
  have hs : z.β (z.P x σ) = σ.1 x - x := by
    unfold Pt.P GaussField₂.PP
    exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, ha⟩
  exact point_beta_injective₄ z hI _ _ (hs.trans ha.symm)

theorem aut_pow_apply_eq_add_beta_nsmul (x : z.G.CC) (σ : z.G.De) (a : M.B) (h : σ.1 x = x + z.β a) (d : ℕ) :
    (σ ^ d).1 x = x + z.β (d • a) := by
  induction d with
  | zero => rw [pow_zero, zero_smul, point_beta_zero₆, add_zero]; rfl
  | succ d ih =>
    have e : (σ ^ (d + 1)).1 x = σ.1 ((σ ^ d).1 x) := by rw [pow_succ']; rfl
    rw [e, ih, map_add, h, aut_fixes_beta₂, succ_nsmul, top_beta_add]; ring

def hasNonzeroMinorPair (c k : ℕ) (x : z.G.CC) : Prop := ∃ (σ τ : z.G.De) (a b : M.B),
  σ.1 x = x + z.β a ∧ τ.1 x = x + z.β b ∧ ∃ i j, ¬ (p : ℤ_[p]) ^ k ∣ (c : ℤ_[p]) * (a i * b j - a j * b i)

theorem exists_hasNonzeroMinorPair (hI : In p) (hM : M.IsFull) (hz : z.Level) (c : ℕ) (hc : c ≠ 0) (x : z.G.CC) (hx : z.Cl x) :
    ∃ k, hasNonzeroMinorPair z c k x := by
  obtain ⟨L, x0, F, hL, -, hE, -⟩ := ((hI.cl X M z).2.2.2.2.2.2.2.2 x hx).2.2.2.2
  have hev : z.G.HoldsOnOpenGaussSubgroup fun σ => Eqv z.β x (σ.1 x) := by
    refine ⟨{x0}, fun s hs => ?_, fun σ hσ => (hE σ).mp fun a ha => ?_⟩
    · rw [Finset.mem_singleton.mp hs]
      exact ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩
    · rw [hL.2.2.2.2] at ha
      have hle : Subfield.closure ((z.G.FF : Set z.G.CC) ∪ {x0}) ≤
          RingHom.eqLocusField (σ.1 : z.G.CC →+* z.G.CC) (RingHom.id _) := by
        rw [Subfield.closure_le]
        rintro s (hs | hs)
        · exact σ.2.2 s hs
        · rw [Set.mem_singleton_iff.mp hs]; exact hσ x0 (Finset.mem_singleton_self _)
      exact hle ha
  obtain ⟨σ, τ, ⟨a, ha⟩, ⟨b, hb⟩, hli⟩ := (hI.r1 X M z hM hz x hx).2 _ hev
  rw [torsor_cocycle_eq_of_apply_eq z hI x σ a ha, torsor_cocycle_eq_of_apply_eq z hI x τ b hb, LinearIndependent.pair_iff] at hli
  obtain ⟨i, j, hij⟩ : ∃ i j, a i * b j - a j * b i ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : a = 0 := funext fun i => by
      have := (hli (b i) (- a i) (funext fun j => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination - h i j)).2
      simpa using this
    exact one_ne_zero (hli 1 0 (by simp [h1])).1
  obtain ⟨k, hk⟩ := FiniteMultiplicity.of_prime_left (PadicInt.prime_p (p := p))
    (mul_ne_zero (Nat.cast_ne_zero.mpr hc : (c : ℤ_[p]) ≠ 0) hij)
  exact ⟨k + 1, σ, τ, a, b, ha, hb, i, j, hk⟩

theorem exists_uniform_hasNonzeroMinorPair (hI : In p) (hM : M.IsFull) (hz : z.Level) (c : ℕ) (hc : c ≠ 0) :
    ∃ k, ∀ k', k ≤ k' → ∀ x, z.Cl x → hasNonzeroMinorPair z c k' x := by
  obtain ⟨XX, hX⟩ := (hI.cl X M z).2.2.2.1
  choose! k hk using fun x hx => exists_hasNonzeroMinorPair z hI hM hz c hc x hx
  refine ⟨XX.sup k, fun k' hk' x hx => ?_⟩
  obtain ⟨x0, hx0, e, rfl⟩ := hX.2.2 x hx
  obtain ⟨σ, τ, a, b, ha, hb, i, j, hn⟩ := hk x0 (hX.1 x0 hx0)
  refine ⟨σ, τ, a, b, ?_, ?_, i, j, fun h => hn ((pow_dvd_pow _ ((Finset.le_sup hx0).trans hk')).trans h)⟩
  · rw [map_add, ha, aut_fixes_beta₂]; ring
  · rw [map_add, hb, aut_fixes_beta₂]; ring

end
end AbsoluteGrothendieck.LevelTower.Cn
