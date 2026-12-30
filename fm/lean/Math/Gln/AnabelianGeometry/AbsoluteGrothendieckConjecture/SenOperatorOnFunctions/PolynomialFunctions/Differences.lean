import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem poly_dif_sub {A : Type} [AddCommGroup A] (l : List F) (g h : F → A) :
    dif l (g - h) = dif l g - dif l h := by
  induction l generalizing g h with
  | nil => rfl
  | cons v l ih =>
    show dif l _ = dif l _ - dif l _
    rw [← ih]; congr 1; funext y; simp only [Pi.sub_apply]; abel

theorem poly_dif_zero {A : Type} [AddCommGroup A] (l : List F) : dif l (fun _ : F => (0 : A)) = 0 := by
  induction l with
  | nil => rfl
  | cons v l ih => show dif l _ = 0; simpa using ih

theorem poly_dif_congr {A : Type} [AddCommGroup A] (V : Subgroup F) (l : List V) (g : F → A) (g' : V → A)
    (h : ∀ w : V, g w = g' w) : dif (l.map Subtype.val) g = dif l g' := by
  induction l generalizing g g' with
  | nil => simpa [dif] using h 1
  | cons v l ih =>
    show dif (l.map Subtype.val) _ = dif l _
    exact ih _ _ (fun w => by rw [← h, ← h]; rfl)

theorem poly_dif_concat {A : Type} [AddCommGroup A] (l : List F) (v : F) (g : F → A) :
    dif (l ++ [v]) g = dif l (fun z => g (z * v)) - dif l g := by
  induction l generalizing g with
  | nil => simp [dif]
  | cons u l ih =>
    show dif (l ++ [v]) _ = dif l _ - dif l _
    rw [ih]; simp only [mul_assoc]

theorem poly_lift (V : Subgroup F) : ∀ l : List F, (∀ v ∈ l, v ∈ V) → ∃ l' : List V, l'.map Subtype.val = l
  | [], _ => ⟨[], rfl⟩
  | v :: l, h => by
    obtain ⟨l', hl'⟩ := poly_lift V l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    exact ⟨⟨v, h v (by simp)⟩ :: l', by simp [hl']⟩

end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
