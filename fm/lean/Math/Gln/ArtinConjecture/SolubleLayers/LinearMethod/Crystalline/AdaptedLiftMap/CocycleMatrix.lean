import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.Cramer
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.RegularFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.ProPCompletion
open Filter Topology
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {X Y J R n κ : Type} [NormedCommRing R] [Fintype n] [DecidableEq n] [Fintype κ]

theorem det_mem (O : Subring (X → R)) {M : X → Matrix n n R} (h : ∀ i j, (M · i j) ∈ O) :
    (fun x => (M x).det) ∈ O ∧ ∀ i j, (fun x => (M x).adjugate i j) ∈ O := by
  let N : Matrix n n O := .of fun i j => ⟨_, h i j⟩
  let f (x : X) : O →+* R := (Pi.evalRingHom _ x).comp O.subtype
  exact ⟨Set.mem_of_eq_of_mem (s := (O : Set _)) (funext fun x => ((f x).map_det N).symm) N.det.2,
    fun i j => Set.mem_of_eq_of_mem (s := (O : Set _)) (funext fun x => (congrFun₂ ((f x).map_adjugate N) i j).symm) (N.adjugate i j).2⟩

def cramerLinearForm {M : Type} [AddCommGroup M] [Module R M] (x : Y → M →ₗ[R] R) (E : Matrix n Y R) (g : n → Y) (y : Y) : M →ₗ[R] R :=
  (E.submatrix id g).det ^ 2 • x y + ∑ k, -((E.submatrix id g).det * ∑ z, (E.submatrix id g).adjugate k z * E z y) • x (g k)

theorem cramerLinearForm_apply {M : Type} [AddCommGroup M] [Module R M] (x : Y → M →ₗ[R] R) (E : Matrix n Y R) (g y w) :
    cramerLinearForm x E g y w = cramerResidual E g (x · w) y := by rw [cramerEquation_apply, cramerLinearForm, LinearMap.add_apply, LinearMap.sum_apply]; rfl

theorem isForm_cramerLinearForm {M : Type} [AddCommGroup M] [Module R M] (x : J → M →ₗ[R] R) (f : Y → J) (O : Subring (X → R)) {E : X → Matrix n Y R} {g : n → Y} {y}
    (a : ∀ i j, (E · i (g j)) ∈ O) (b : ∀ i, (E · i y) ∈ O) : IsForm (· ∈ O) x fun χ => cramerLinearForm (x ∘ f) (E χ) g y := by
  obtain ⟨d, adj⟩ := det_mem O (M := fun χ => (E χ).submatrix id g) a
  refine .add (.coord (pow_mem d 2) (f y)) (.sum _ fun k _ => .coord (O.neg_mem (O.mul_mem d ?_)) (f (g k)))
  rw [← Finset.sum_fn]; exact sum_mem fun z _ => O.mul_mem (adj k z) (b z)

variable (K) in
theorem exists_sep (C : Type) [NormedField C] [IsUltrametricDist C] (lt : ‖(p : C)‖ < 1) : ∃ (s : Type) (_ : Fintype s) (w : s → weil K),
    ∀ ψ k : K.fixingSubgroup → C, (∀ g, ‖ψ g - 1‖ < 1) → Continuous k → (∀ g h, k (g * h) = k g + ψ g * k h) → (∀ i, k (weilToGalois (w i)) = 0) → ∀ g, k g = 0 := by
  obtain ⟨s, hs⟩ := ArtinSoluble.C.Rec.ClassFieldTheory₂.exists_gens K
  choose w hw using recip_surjective (K := K)
  refine ⟨s, inferInstance, (w ·), fun ψ k one c mul z g => by_contra fun ne => ?_⟩
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
  obtain ⟨m, -, max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  replace max (g) : ‖k g‖ ≤ ‖k m‖ := max (Set.mem_univ g)
  have pos := (norm_pos_iff.2 ne).trans_le (max g)
  let B := IsUltrametricDist.ball_openAddSubgroup C pos
  have := QuotientAddGroup.discreteTopology B.isOpen
  have zero (x : C) : (x : C ⧸ B.toAddSubgroup) = 0 ↔ ‖x‖ < ‖k m‖ := (QuotientAddGroup.eq_zero_iff x).trans mem_ball_zero_iff
  have small {a : C} (h : ‖a‖ < 1) (g) : ((a * k g : C) : C ⧸ B.toAddSubgroup) = 0 :=
    (zero _).2 ((norm_mul_le_of_le le_rfl (max g)).trans_lt (mul_lt_of_lt_one_left pos h))
  let φ : K.fixingSubgroup →ₜ* Multiplicative (C ⧸ B.toAddSubgroup) := ⟨.mk' (fun g => .ofAdd (k g : C ⧸ B.toAddSubgroup)) fun g h => by
    rw [show k (g * h) = k g + k h + (ψ g - 1) * k h by rw [mul]; ring, QuotientAddGroup.mk_add, small (one g), add_zero]; rfl,
    continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp c)⟩
  refine lt_irrefl _ ((zero (k m)).1 (DFunLike.congr_fun (onUnits_injective (a₁ := φ) (a₂ := 1)
    (ContinuousMonoidHom.ext (hs (onUnits φ).toMonoidHom.ker (fun a m => ?_) fun a => ?_))) m))
  · rw [← hw a]; exact (onUnits_recip φ _).trans (congrArg (QuotientAddGroup.mk (s := B.toAddSubgroup)) (z ⟨a, m⟩))
  · rw [MonoidHom.mem_ker, map_pow]
    have := small lt (art K a)
    rwa [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul] at this

variable (r : K.fixingSubgroup →ₜ* Matrix n n R) (z : κ → K.fixingSubgroup → n → R)

def rows : Matrix (κ ⊕ n) (K.fixingSubgroup × n) R := .of (Sum.elim (fun k y => z k y.1 y.2) fun j y => (r y.1 - 1) y.2 j)

theorem vecMul_rows (c) : (c ᵥ* rows r z).curry = ∑ k, c (.inl k) • z k + bd r (c ∘ .inr) := by
  ext; simp [rows, Matrix.vecMul, dotProduct, bd_apply, Matrix.mulVec, mul_comm (c (.inr _))]

variable {r z} [Algebra (Unr p) R] [Coef p R] {ρ : ContinuousWeilRep K R n}

theorem mem_rows (h : ∀ w, r (weilToGalois w) = ρ w) (hz : ∀ k, z k ∈ cocycles r) {w : K.fixingSubgroup × n → R} :
    w ∈ Submodule.span R (.range (rows r z)) ↔ w.curry ∈ cocycles r ∧ ofGal ρ w.curry ∈ Submodule.span R (.range fun k => ofGal ρ (z k)) := by
  have m (c : κ → R) : ∑ k, c k • z k ∈ cocycles r := sum_mem fun k _ => Submodule.smul_mem _ _ (hz k)
  have e (c : κ → R) : ofGal ρ (∑ k, c k • z k) = ∑ k, c k • ofGal ρ (z k) := by
    have := map_sum (ofGalL h) (fun k => c k • ⟨z k, hz k⟩) .univ
    simp only [map_smul] at this
    exact Eq.trans (congrArg (ofGal ρ) (by simp)) this
  refine Iff.trans (b := ∃ c, c ᵥ* rows r z = w) (SetLike.ext_iff.1 (range_vecMulLinear (rows r z)) w).symm ?_
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    rw [vecMul_rows, ofGal_add h (m _) (bd_mem _ _), ofGal_bd h, add_zero, e]
    exact ⟨add_mem (m _) (bd_mem _ _), _, rfl⟩
  rintro ⟨a, c, k⟩
  obtain ⟨v, k⟩ := exists_bd h a (m c) ((e c).trans k).symm
  exact ⟨Sum.elim c v, Function.curry_injective ((vecMul_rows r z _).trans k.symm)⟩

end ArtinSoluble.L.Crys.CrystallineNaturality
