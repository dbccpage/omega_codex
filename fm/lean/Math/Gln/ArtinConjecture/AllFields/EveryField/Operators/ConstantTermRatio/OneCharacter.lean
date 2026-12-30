import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.TestFunction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalConstantTermIntegral
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ArtinAllFields.EF.Op.Weak
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ConstantTermRatio
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

variable (a b) {S} in
theorem exists_ratio [Algebra (Witt p) Λ] {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (hS : S.IsUniv) {ι : Λ →+* ℂ_[p]} (hι : IsEmb ι)
    (hw : ∀ z : Witt p, ι (algebraMap _ Λ z) = z) {ϰ ϰ' : (Z2 p)ˣ →* Λˣ} (h : IsLocallyConstant ϰ) (h' : IsLocallyConstant ϰ') :
    ∃ c, IsUnit c ∧ IsRatio F s a b S ϰ ϰ' c := by
  have sm : IsLocallyConstant (ϰ * ϰ') := h.mul h'
  choose l ul gv using exists_gives F (a + b) S 0 hι sm
  choose l₁ ul₁ gv₁ using exists_gives F a S 0 hι h
  choose l₂ ul₂ gv₂ using exists_gives F b S a hι h'
  let U s (x : Pt K) := ((parallelVectors F (a + b) 0).u s (chr ι (ϰ * ϰ')) x.n x.χ)⁻¹
  let U' s (x : Pt K) := ((parallelVectors F a 0).u s (chr ι ϰ) x.n x.χ)⁻¹ * ((parallelVectors F b a).u s (chr ι ϰ') x.n x.χ)⁻¹
  have key s (w : Emb p K → ℤ) (pos : ∀ i, (a + b : ℤ) ≤ w (F.emb (s, i))) β D (r : IsRow F s β D) (f : GL (Fin (a + b)) K → Λ) (I : Type) [Fintype I]
      (f₁ : I → GL (Fin a) K → Λ) (f₂ : I → GL (Fin b) K → Λ) (n : HasNebentypus₃ F (ϰ * ϰ') f) (inv : RadInv f) (n₁ : ∀ i, HasNebentypus₃ F ϰ (f₁ i)) (n₂ : ∀ i, HasNebentypus₃ F ϰ' (f₂ i))
      (e : ∀ l, parabolicConstantTerm f l = ∑ i, f₁ i l.1 * f₂ i l.2)
      (c : (∀ i, w (F.emb (!s, i)) ≤ 0) ∨ (∀ g, f g ≠ 0 → ‖g.det.val‖ = 1) ∧ ∀ i, support (f₁ i) ⊆ cpt K a ∧ support (f₂ i) ⊆ cpt K b) :
      ∃ (x : _) (τ : _ → ℂ_[p]), HasSum (fun α => algebraMap (Witt p) Λ (D α) • (l s * mv F s S 0 f α)) x ∧ HasOverconvergentValues 𝔈 S ι w x (fun y => U s y.1 * τ y) ∧
        HasOverconvergentValues 𝔈 S ι w (l₁ s * l₂ s * ∑ i, mv F s S 0 (f₁ i) β.1 * mv F s S a (f₂ i) β.2) fun y => U' s y.1 * τ y := by
    obtain ⟨x, su, ev⟩ := FarValueEvaluation.row hι (gv s w (fun i => by have := pos i; omega) f n) fun α => algebraMap (Witt p) Λ (D α)
    simp only [hw, mul_left_comm (D _).val, tsum_mul_left] at ev
    refine ⟨x, _, su, ev, ?_⟩
    simp only [Finset.mul_sum, mul_mul_mul_comm (l₁ s) (l₂ s)]
    refine (HasOverconvergentValues.sum hι fun i => (FarValueEvaluation.apply (gv₁ s w (fun i => by have := pos i; omega) _ (n₁ i)) β.1).mul hι
      (FarValueEvaluation.apply (gv₂ s w (fun i => by have := pos i; omega) _ (n₂ i)) β.2)).congr ?_
    have H : Splits (fun g => ι (f g)) (fun i g => ι (f₁ i g)) fun i g => ι (f₂ i g) := ⟨cc_comp n.1 ι ι.map_zero, fun m i g => congrArg ι (inv m i g),
      fun i => cc_comp (n₁ i).1 ι ι.map_zero, fun i => cc_comp (n₂ i).1 ι ι.map_zero, fun l => by
        simp only [← map_mul, ← map_sum, ← e]; exact (ι.toAddMonoidHom.map_finsum_of_injective hι.inj _).symm⟩
    filter_upwards [farTwistsOfWeight_spec 𝔈 S w] with y ⟨_, al, wt⟩
    subst wt
    have ps : F.PosOn s (triv (a + b)) y.1.χ := (posOn_iff F s).2 ⟨al, pos⟩
    rw [lower_zero, c.elim (fun c => r _ _ (H.isTerm ps c (y.1.n / 2))) fun c => H.row ps (fun g n => c.1 g (ne_zero_of_map n)) (fun i g n => ((c.2 i).1 (ne_zero_of_map n)).2)
      (fun i g n => ((c.2 i).2 (ne_zero_of_map n)).2) r _, Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun i => mul_mul_mul_comm _ _ _ _
  obtain ⟨φ₁, n₁, s₁, u₁⟩ := exists_hasNebentypus_isUnit F a S h
  obtain ⟨φ₂, n₂, s₂, u₂⟩ := exists_hasNebentypus_isUnit F b S h'
  obtain ⟨φ, n, inv, e, s₀⟩ := exists_big n₁ n₂ s₁ s₂
  choose β₁ u₁ using u₁ 0
  choose β₂ u₂ using u₂ a
  choose γ row _ using fun s => exists_gamma F s a b Q
  have k₀ s w pos := key s w pos (β₁ s, β₂ s) _ (row s _) φ Unit (fun _ => φ₁) (fun _ => φ₂) n inv (fun _ => n₁) (fun _ => n₂) (fun l => (e l).trans (by simp))
    (.inr ⟨s₀, fun _ => ⟨s₁, s₂⟩⟩)
  simp only [Fintype.sum_unique] at k₀
  have uy s := ((ul₁ s).mul (ul₂ s)).mul ((u₁ s).mul (u₂ s))
  choose x τ su ex ey using fun s => k₀ s (fun _ => a + b) fun _ => le_rfl
  have ux : IsUnit (x true * x false) := by
    refine (congrArg IsUnit (((ex true).mul hι (ex false)).unique hι hS ((ey true).mul hι (ey false)) ?_)).mpr ((uy _).mul (uy _))
    have pr (N j : ℕ) [NeZero N] (le : N + j ≤ a + b) {ϰ : (Z2 p)ˣ →* Λˣ} (h : IsLocallyConstant ϰ) :=
      (eventually_all.2 fun s => far_pos (F := F) (s := s) (𝒱 := par N j) (w := fun _ => a + b) S rfl fun _ => Int.ofNat_le.2 le).mp
        (of_far ((parallelVectors F N j).isScalars.product _ (finOrder ι h)))
    filter_upwards [pr (a + b) 0 le_rfl sm, pr a 0 (by omega) h, pr b a (by omega) h'] with y p₀ p₁ p₂
    suffices U true y.1 * U false y.1 = U' true y.1 * U' false y.1 by rw [mul_mul_mul_comm, this, mul_mul_mul_comm]
    dsimp only [U, U']
    rw [mul_mul_mul_comm, ← mul_inv, ← mul_inv, ← mul_inv]
    rw [mul_assoc] at p₀ p₁ p₂
    rw [inv_eq_of_mul_eq_one_right p₀, inv_eq_of_mul_eq_one_right p₁, inv_eq_of_mul_eq_one_right p₂, size_add F, mul_add, zpow_add₀ (NeZero.ne _), pow_add,
      show (chr ι (ϰ * ϰ') y.1.η₂).val = chr ι ϰ y.1.η₂ * chr ι ϰ' y.1.η₂ from map_mul ι _ _]
    ring
  replace ux : IsUnit (x s) := by cases s; exacts [isUnit_of_mul_isUnit_right ux, isUnit_of_mul_isUnit_left ux]
  obtain ⟨v, hv⟩ := (uy s).exists_left_inv
  obtain ⟨m, hm⟩ := (ul s).exists_left_inv
  refine ⟨m * v * x s * (l₁ s * l₂ s), (((IsUnit.of_mul_eq_one _ hm).mul (.of_mul_eq_one _ hv)).mul ux).mul ((ul₁ s).mul (ul₂ s)), fun β D r f I _ f₁ f₂ n inv n₁ n₂ e => ?_⟩
  obtain ⟨_, τ₀, su₀, ex₀, ey₀⟩ := k₀ s (fun σ => if side σ = s then a + b else 0) (by simp)
  obtain rfl := (su s).unique su₀
  obtain ⟨z, τ, su, ex, ey⟩ := key s (fun σ => if side σ = s then a + b else 0) (by simp) β D r f I f₁ f₂ n inv n₁ n₂ e (.inl (by simp))
  have eq := (ex.mul hι ey₀).unique hι hS (ex₀.mul hι ey) (.of_forall fun y => by ring)
  have su := su.mul_left m
  simp only [mul_smul_comm, ← mul_assoc m, hm, one_mul] at su
  refine wSum_iff_hasSum.2 ((congrArg (HasSum _ ·) ?_).mp su)
  linear_combination m * v * eq - m * z * hv

end ArtinAllFields.EF.Op.ConstantTermRatio
