import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.DescendedObstruction
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwistedSolution.TwistedRing
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwistedSolution.PowersAndCharts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroCorrection
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual ArtinAllFieldsProofs.BasePointObstruction ArtinAllFieldsProofs.LiftOfKilledObstruction TensorProduct

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {C R₀ : Type} [CommRing C] [CommRing R₀] (N : Ideal C) [Module R₀ N]
variable (N₀ : Submodule R₀ N) (l : C)

def κ : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀ →+ el (n := n) N := (ι₀ N N₀).codRestrict _ fun _ => ιN_mem N _

theorem coe_κ (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) : ((κ N N₀ m : el (n := n) N) : El n C) = ι₀ N N₀ m := rfl

theorem ι₀_smul (r : R₀) (c : C) (h : ∀ z : N, ((r • z : N) : C) = c * z) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) :
    (∀ i k, (ι₀ N N₀ (r • m)).y i k = c * (ι₀ N N₀ m).y i k) ∧ ∀ j, (ι₀ N N₀ (r • m)).e j = c * (ι₀ N N₀ m).e j := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a z => constructor <;> intros <;> simp [← tmul_smul, ι₀, ιN, ιpair, smul_comm _ r, h]
  | add x y hx hy => simp [smul_add, map_add, hx.1, hx.2, hy.1, hy.2, mul_add]

def OnePlusKernelElement (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) : El n (TwistedSquareZeroRing N l) := E N l (κ N N₀ m)

variable (hN : N * N = ⊥) (t : Fin n → C)
include hN

theorem gmul_Em_eq_Em_add (m m' : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) : groupLaw₂ (ιT N l ∘ t) (OnePlusKernelElement N N₀ l m) (OnePlusKernelElement N N₀ l m') = OnePlusKernelElement N N₀ l (m + m') := by
  rw [OnePlusKernelElement, OnePlusKernelElement, gmul_kernelElement N l hN, OnePlusKernelElement, map_add]

omit hN in
theorem Em_zero : OnePlusKernelElement N N₀ l (0 : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) = 1 := by rw [OnePlusKernelElement, map_zero, E_zero]

theorem Em_neg (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) : groupLaw₂ (ιT N l ∘ t) (OnePlusKernelElement N N₀ l (-m)) (OnePlusKernelElement N N₀ l m) = 1 := by
  rw [gmul_Em_eq_Em_add N N₀ l hN, neg_add_cancel, Em_zero]

theorem mul_Em_neg (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) : groupLaw₂ (ιT N l ∘ t) (OnePlusKernelElement N N₀ l m) (OnePlusKernelElement N N₀ l (-m)) = 1 := by
  rw [gmul_Em_eq_Em_add N N₀ l hN, add_neg_cancel, Em_zero]

omit hN in
theorem lift_Em (r : R₀) (h : ∀ z : N, ((r • z : N) : C) = l * z) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) :
    (1 + ι₀ N N₀ m).map (ιT N l) = OnePlusKernelElement N N₀ l (r • m) :=
  map_one_add N l (κ N N₀ m) (κ N N₀ (r • m)) (ι₀_smul N N₀ r l h m).1 (ι₀_smul N N₀ r l h m).2

theorem conj_Em (ht : ∀ j, ∀ z ∈ N, t j * z = 0) (X : D.K.G →* MatrixVectorAlgebra n R₀) (a : D.K.G) (G : El n C) (hG : Resid N G (X a))
    (hu : ∀ j, IsUnit (tail j G.y)) (hXu : ∀ j, IsUnit (tail j (X a).y)) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) :
    groupLaw₂ (ιT N l ∘ t) (OnePlusKernelElement N N₀ l (obstructionRep X N₀ a m)) (G.map (ιT N l)) =
      groupLaw₂ (ιT N l ∘ t) (G.map (ιT N l)) (OnePlusKernelElement N N₀ l m) := by
  refine E_conj N l hN t G _ _ ?_
  refine one_add_gmul_eq_gmul_one_add N hN t ht G (X a) hG hu hXu _ _ ?_
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul b z => simp [obstructionRep, adX, mul_assoc, ← map_mul]
  | add x y hx hy => simp only [map_add, LinearMap.map_add, LinearMap.toAddMonoidHom_coe] at hx hy ⊢; rw [hx, hy]

omit [Module R₀ N] in
theorem mul_mem_zero {a z : C} (ha : a ∈ N) (hz : z ∈ N) : a * z = 0 := by
  have := Ideal.mul_mem_mul ha hz; rwa [hN, Ideal.mem_bot] at this

theorem resid_congr (G G' : El n C) (X : MatrixVectorAlgebra n R₀) (h : G.map (Ideal.Quotient.mk N) = G'.map (Ideal.Quotient.mk N))
    (hG : Resid N G' X) : Resid N G X := fun z =>
  ⟨fun i k => by
      rw [← (hG z).1 i k, ← sub_eq_zero, ← sub_mul]
      exact mul_mem_zero N hN (Ideal.Quotient.eq.1 (congrFun₂ (congrArg El.y h) i k)) z.2,
    fun j => by
      rw [← (hG z).2 j, ← sub_eq_zero, ← sub_mul]
      exact mul_mem_zero N hN (Ideal.Quotient.eq.1 (congrFun (congrArg El.e h) j)) z.2⟩

omit hN in
theorem span_chart [Nontrivial (TwistedSquareZeroRing N l)] (ht : ∀ j, ∀ z ∈ N, t j * z = 0) (hsm : ∀ r : R₀, ∃ c, ∀ z : N, ((r • z : N) : C) = c * z)
    (X : MatrixVectorAlgebra n R₀) (G : El n C) (hG : Resid N G X) (Y : Mat n (TwistedSquareZeroRing N l))
    (hY : ∀ i k, ιT N l (G.y i k) - Y i k ∈ twKer N l) (x : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)
    (hx : x ∈ Submodule.span R₀ ((Set.range fun jm : Fin n × N₀ => MatrixVectorAlgebra.z jm.1 ⊗ₜ[R₀] jm.2) ∪
      Set.range fun am : ℕ × N₀ => ((X - 1) ^ am.1) ⊗ₜ[R₀] am.2)) :
    ∃ δ : Fin (n + 1) → TwistedSquareZeroRing N l, (∀ i, δ i ∈ twKer N l) ∧
      (kε N l (κ N N₀ x)).y = orderPolyShift (ιT N l ∘ t) δ Y := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, fun _ => zero_mem _, by simp [orderPolyShift]⟩
  | add x y _ _ hx hy =>
    obtain ⟨δ, h, e⟩ := hx; obtain ⟨δ', h', e'⟩ := hy
    exact ⟨δ + δ', fun i => add_mem (h i) (h' i), by simp [map_add, e, e', orderPolyShift, add_smul, Finset.sum_add_distrib]⟩
  | smul r x _ hx =>
    obtain ⟨δ, h, e⟩ := hx; obtain ⟨c, hc⟩ := hsm r
    refine ⟨fun i => ιT N l c * δ i, fun i => Ideal.mul_mem_left _ _ (h i), Matrix.ext fun i k => ?_⟩
    have e1 : (kε N l (κ N N₀ (r • x))).y i k = ιT N l c * (kε N l (κ N N₀ x)).y i k :=
      (congrArg (εT N l) (Subtype.ext ((ι₀_smul N N₀ r c hc x).1 i k))).trans (ιT_mul_εT N l c _).symm
    rw [e1, e]; simp [orderPolyShift, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
  | mem x hx =>
    obtain ⟨⟨j, m⟩, rfl⟩ | ⟨⟨a, m⟩, rfl⟩ := hx
    · refine ⟨0, fun _ => zero_mem _, Matrix.ext fun i k => ?_⟩
      simp only [orderPolyShift, Pi.zero_apply, zero_smul, Finset.sum_const_zero, Matrix.zero_apply]
      refine (congrArg (εT N l) (Subtype.ext ?_ : _ = (0 : N))).trans (map_zero _)
      simp [κ, ι₀, ιN, ιpair]
    · obtain ⟨δ, hδ⟩ := opow_reduce (t := ιT N l ∘ t) (Y - 1) a
      refine ⟨fun i => δ i * εT N l m, fun i => Ideal.mul_mem_left _ _ (εT_mem N l _), Matrix.ext fun i k => ?_⟩
      have base (z : N) (i k : Fin (n + 1)) : (((X - 1).y i k • z : N) : C) = (G.y - 1) i k * z := by
        rw [MatrixVectorAlgebra.sub_y, MatrixVectorAlgebra.one_y, Matrix.sub_apply, Matrix.sub_apply, sub_smul, Submodule.coe_sub, sub_mul, (hG z).1 i k]
        by_cases e : i = k <;> simp [Matrix.one_apply, e]
      have e1 : (kε N l (κ N N₀ (((X - 1) ^ a) ⊗ₜ[R₀] m))).y i k = ιT N l (opow t (G.y - 1) a i k) * εT N l m := by
        rw [ιT_mul_εT]
        exact congrArg (εT N l) (Subtype.ext ((by simp [κ, ι₀, ιN, ιpair] : _ = _).trans
          (pow_smul_eq N t ht (X - 1) (G.y - 1) base a m i k)))
      have e2 : ιT N l (opow t (G.y - 1) a i k) - opow (ιT N l ∘ t) (Y - 1) a i k ∈ twKer N l := by
        have q : ((G.y - 1).map (ιT N l)).map (Ideal.Quotient.mk (twKer N l)) = (Y - 1).map (Ideal.Quotient.mk (twKer N l)) :=
          Matrix.ext fun i k => Ideal.Quotient.eq.2 (by
            have : ιT N l ((1 : Mat n C) i k) = (1 : Mat n (TwistedSquareZeroRing N l)) i k := by by_cases e : i = k <;> simp [Matrix.one_apply, e]
            simpa [this] using hY i k)
        refine Ideal.Quotient.eq.1 ?_
        have q' : ((opow t (G.y - 1) a).map (ιT N l)).map (Ideal.Quotient.mk (twKer N l)) =
            (opow (ιT N l ∘ t) (Y - 1) a).map (Ideal.Quotient.mk (twKer N l)) := by
          have gen : ∀ (C' : Type) [CommRing C'] (K : Ideal C') (φ : C →+* C') (y₁ : Mat n C) (y₂ : Mat n C'),
              (y₁.map φ).map (Ideal.Quotient.mk K) = y₂.map (Ideal.Quotient.mk K) →
              ((opow t y₁ a).map φ).map (Ideal.Quotient.mk K) = (opow (φ ∘ t) y₂ a).map (Ideal.Quotient.mk K) := by
            intro C' _ K φ y₁ y₂ h
            rw [map_opow, map_opow, map_opow, h]
          exact gen (TwistedSquareZeroRing N l) (twKer N l) (ιT N l) _ _ q
        exact congrFun₂ q' i k
      have e3 := twKer_mul N l e2 (εT_mem N l m)
      rw [sub_mul, sub_eq_zero] at e3
      rw [e1, e3, hδ]
      simp only [orderPolyShift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

end ArtinAllFieldsProofs.SquareZeroCorrection
