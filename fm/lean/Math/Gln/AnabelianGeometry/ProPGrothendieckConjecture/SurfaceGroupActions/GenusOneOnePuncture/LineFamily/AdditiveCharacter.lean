import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Weights.TwoFrames
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceGroupOuterActions.K
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
def characterOfAdditive (l : Q → ℤ_[p]) (h : IsHom p ⊤ l) : ContinuousPadicCharacter p Q := ⟨MonoidHom.mk' (fun q => .ofAdd (l q)) fun a b => h.2 a trivial b trivial, continuous_ofAdd.comp (continuousOn_univ.1 h.1)⟩
theorem isHom_toAdd (l : ContinuousPadicCharacter p Q) : IsHom p ⊤ fun q => (l.1 q).toAdd := ⟨(continuous_toAdd.comp l.2).continuousOn, fun a _ b _ => by simp⟩
theorem exists_dual_basis_isHom [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {x : Ix 1 → Q} (hP : ProP p Q) (f : IsFreeProPOn₄ p x) : ∃ π : Ix 1 → Q → ℤ_[p], (∀ j, IsHom p ⊤ (π j)) ∧
    (∀ i j, π j (x i) = (1 : Matrix _ _ ℤ_[p]) i j) ∧ (∀ v : Ix 1 → ℤ_[p], IsHom p ⊤ fun q => ∑ j, π j q * v j) ∧ ∀ l, IsHom p ⊤ l → ∀ q, l q = ∑ j, π j q * l (x j) := by
  obtain ⟨F, c, he⟩ := exists_continuous_family_lift_of_isFreeProPOn f (CuspedSurfaceGroupWeights.ActionOnDouble.proP_multiplicative_padicInt p)
  obtain ⟨π, hπ, h1⟩ : ∃ π : Ix 1 → Q → ℤ_[p], (∀ j, IsHom p ⊤ (π j)) ∧ ∀ i j, π j (x i) = (1 : Matrix _ _ ℤ_[p]) i j :=
    ⟨_, fun j => isHom_toAdd ⟨F fun i => .ofAdd ((1 : Matrix _ _ ℤ_[p]) i j), c.comp (Continuous.prodMk_right _)⟩, fun i j => he _ i⟩
  have h2 : ∀ v : Ix 1 → ℤ_[p], IsHom p ⊤ fun q => ∑ j, π j q * v j := fun v =>
    ⟨continuousOn_finsetSum _ fun j _ => (hπ j).1.mul continuousOn_const, fun a ha b hb => by simp only [(hπ _).2 a ha b hb, add_mul, Finset.sum_add_distrib]⟩
  refine ⟨π, hπ, h1, h2, fun l hl => continuous_hom_ext_free_generators₂ hP f (characterOfAdditive l hl).2 (characterOfAdditive _ (h2 _)).2 fun i => ?_⟩
  change l _ = ∑ j, π j _ * _
  simp [h1, Matrix.one_apply, -Fintype.sum_sum_type]
theorem freeRankTwoCompactGroupProperty_holds : FreeRankTwoCompactGroupProperty := by
  intro p _ Q _ _ _ _ _ _ a₀ b₀ _ h2 hP f _ _ G _ _ _ _ κ e ε ck hH hε he hD
  obtain ⟨π, p1, p2, p3, p4⟩ := exists_dual_basis_isHom hP (E.fz_sum_elim_of_f2 f)
  set x := Sum.elim a₀ b₀ with hx
  have hk : ∀ a l, IsHom p ⊤ l → IsHom p ⊤ fun q => l (κ a q) := fun a l hl =>
    ⟨((continuousOn_univ.1 hl.1).comp (ck.comp (Continuous.prodMk_right a))).continuousOn, fun a _ b _ => by simp only [map_mul]; exact hl.2 _ trivial _ trivial⟩
  have p5 : ∀ (v : Ix 1 → ℤ_[p]) i, ∑ j, π j (x i) * v j = v i := fun v i => by simp [p2, Matrix.one_apply, -Fintype.sum_sum_type]
  let ρ : G →* Matrix (Ix 1) (Ix 1) ℤ_[p] := ⟨⟨fun a => .of fun i j => π j (κ a⁻¹ (x i)), Matrix.ext fun i j => by simp [p2]⟩,
    fun a b => Matrix.ext fun i j => by simpa [Matrix.mul_apply, -Fintype.sum_sum_type] using p4 _ (hk b⁻¹ _ (p1 j)) (κ a⁻¹ (x i))⟩
  have hρ : ∀ a i j, ρ a i j = π j (κ a⁻¹ (x i)) := fun _ _ _ => rfl
  have hs : ∀ a v w, sy (ρ a *ᵥ v) (ρ a *ᵥ w) = sy v w := fun a v w => by
    refine (hH a⁻¹ (characterOfAdditive _ (p3 v)) (characterOfAdditive _ (p3 w))).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← p5 v (.inl i), ← p5 v (.inr i), ← p5 w (.inl i), ← p5 w (.inr i)]; rfl
  have hc : Continuous ρ := continuous_pi fun i => continuous_pi fun j => (continuousOn_univ.1 (p1 j).1).comp
    (ck.comp (continuous_inv.prodMk continuous_const))
  obtain ⟨n, hn⟩ := openImage_op_holds p 1 (MonoidHom.mrange ρ) h2 (isCompact_range hc).isClosed (by rintro _ ⟨a, rfl⟩; exact hs a)
    (mem_span_square_zero_of_symplectic_lie placeModelReduction_holds openImageFamilySecond_holds ρ hs e ε hε (Matrix.ext fun i j => by
      rw [hρ, ← p2]
      refine (he (characterOfAdditive _ (p1 j)) _).symm.trans ?_
      simp only [map_inv, MulAut.apply_inv_self]; rfl) fun n j k => by
    obtain ⟨D, d1, d2⟩ := hD n
    have q1 : ∀ j, IsHom p ⊤ fun q => (ε n : ℤ) • π j (κ (e n)⁻¹ q) - π j q := fun j =>
      ⟨((hk _ _ (p1 j)).1.zsmul _).sub (p1 j).1, fun a ha b hb => by
        simp only [map_mul, (p1 j).2 _ trivial _ trivial, smul_add]; ring⟩
    have q2 : ∀ j, ∀ d ∈ D, (characterOfAdditive _ (q1 j)).1 d = 1 := fun j d hd => by
      have : π j (κ (e n)⁻¹ (κ (e n) d)) = (ε n : ℤ) • π j (κ (e n)⁻¹ d) := d2 (characterOfAdditive _ (hk (e n)⁻¹ _ (p1 j))) d hd
      change _ - _ = (0 : ℤ_[p])
      rw [← this]; simp
    obtain ⟨u, v, a1, a2⟩ := d1 _ _ fun d hd => ⟨q2 j d hd, q2 k d hd⟩
    refine ⟨u, v, a1, fun i => ?_⟩
    rw [Matrix.sub_apply, Matrix.sub_apply, ← p2, ← p2]
    exact a2 (x i))
  refine ⟨n, fun u v b1 b2 => ?_⟩
  obtain ⟨a, ha⟩ := hn (.of fun i j => π j (Sum.elim u v i)) (fun v w => by
    refine (b1 _ _ (characterOfAdditive _ (p3 v)).2 (characterOfAdditive _ (p3 w)).2).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← p5 v (.inl i), ← p5 v (.inr i), ← p5 w (.inl i), ← p5 w (.inr i)]; rfl) fun i j => by
    rw [Matrix.sub_apply, ← p2]
    have := b2 _ (characterOfAdditive _ (p1 j)).2
    simp only [map_div, toAdd_div] at this
    rcases i with i | i
    exacts [(this i).1, (this i).2]
  have k : ∀ (l : ContinuousPadicCharacter p Q) i, l.1 (κ a⁻¹ (x i)) = l.1 (Sum.elim u v i) := fun l i =>
    (p4 _ (isHom_toAdd l) _).trans ((Finset.sum_congr rfl fun j _ => by rw [← hρ, ha]; rfl).trans (p4 _ (isHom_toAdd l) _).symm)
  exact ⟨_, ⟨a⁻¹, rfl⟩, fun l c i => ⟨k ⟨l, c⟩ (.inl i), k ⟨l, c⟩ (.inr i)⟩⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
