import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.BidegreeInduction
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {G A : Type} [Group G] [AddCommGroup A]
theorem top_dif_sub (l : List G) : ∀ g g' : G → A, dif l (fun z => g z - g' z) = dif l g - dif l g' := by
  induction l with
  | nil => intro g g'; rfl
  | cons a l ih =>
    intro g g'
    simp only [dif]
    rw [← ih]; congr 1; funext z; abel

theorem top_dif_snoc (y : G) (l : List G) : ∀ g : G → A,
    dif l (fun z => g (z * y)) = dif (l ++ [y]) g + dif l g := by
  induction l with
  | nil => intro g; simp [dif]
  | cons a l ih =>
    intro g
    simp only [dif, List.cons_append]
    rw [← ih]; simp only [mul_assoc]

theorem top_dif_two (a b : G) (l : List G) (g : G → A) :
    dif (a :: b :: l) g = dif (a * b :: l) g - dif (a :: l) g - dif (b :: l) g := by
  simp only [dif]
  rw [← top_dif_sub, ← top_dif_sub]; congr 1; funext z; simp only [mul_assoc]; abel

theorem top_dif_tr (n : ℕ) (g : G → A) (h : ∀ l : List G, l.length = n + 1 → dif l g = 0)
    (l : List G) (hl : l.length = n + 1) (y : G) : dif l (fun z => g (z * y)) = 0 := by
  rw [top_dif_snoc, h l hl, add_zero]
  have h2 : (l ++ [y]).length = n + 2 := by simp [hl]
  match l ++ [y], h2 with
  | a :: b :: l', h2 =>
    have : l'.length = n := by simpa using h2
    rw [top_dif_two, h _ (by simp [this]), h _ (by simp [this]), h _ (by simp [this])]; simp

theorem top_dif_map (V : Subgroup G) (l : List V) : ∀ g : G → A,
    dif l (fun v : V => g v) = dif (l.map Subtype.val) g := by
  induction l with
  | nil => intro g; rfl
  | cons a l ih => intro g; simp only [dif, List.map_cons]; rw [← ih]; rfl
end

theorem map_fallingFactorial_of_intertwines {K N M : Type} [Field K] [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]
    (T : Module.End K N) (T' : Module.End K M) (D : N →ₗ[K] M) (S : Submodule K N) (hS : ∀ f ∈ S, T f ∈ S)
    (h : ∀ f ∈ S, D (T f) = T' (D f)) (m : ℕ) : ∀ f ∈ S, D (PP T m f) = PP T' m (D f) := by
  intro f hf
  induction m with
  | zero => rfl
  | succ m ih => rw [fallingFactorial_succ, fallingFactorial_succ, map_sub, map_smul, h _ (fallingFactorial_mem T S hS m f hf), ih]

section
variable {F : Type} [Group F] (V : Subgroup F)
def extendByZeroLinearMap (q : F) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) where
  toFun := xt p V q
  map_add' m m' := by funext y; simp only [xt, Pi.add_apply]; split_ifs <;> simp
  map_smul' c m := by funext y; simp only [xt, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem eq_sum_extendByZero_difference [V.Normal] [Fintype (F ⧸ V)] (g : F → ℂ_[p]) (hg : ∀ v : V, g v = 0) :
    g = ∑ q : F ⧸ V, xt p V q.out (dy p V g q.out) := by
  funext y
  rw [Finset.sum_apply, Finset.sum_eq_single (y : F ⧸ V)]
  · have h : y * ((y : F ⧸ V).out)⁻¹ ∈ V := by
      rw [‹V.Normal›.mem_comm_iff, ← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [xt, dif_pos h, dy, hg]; simp
  · intro q _ hq
    rw [xt, dif_neg]
    intro h
    rw [‹V.Normal›.mem_comm_iff, ← QuotientGroup.eq, QuotientGroup.out_eq'] at h
    exact hq h
  · simp
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
