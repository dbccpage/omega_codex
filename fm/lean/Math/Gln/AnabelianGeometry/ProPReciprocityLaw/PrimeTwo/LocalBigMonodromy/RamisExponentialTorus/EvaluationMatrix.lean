import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.RamisExponentialTorus.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Torus
open Filter Topology PowerSeries Laplace Descent Density
open scoped PowerSeries.WithPiTopology Matrix
open Forms.Rigidity.MochizukiProPIsomorphism (IsCharacter)

theorem apply_sum_add {R M N ι : Type} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Fintype ι]
    (Z : Submodule R M) {D : M → N} (add : ∀ x ∈ Z, ∀ y ∈ Z, D (x + y) = D x + D y)
    (smul : ∀ a : R, ∀ x ∈ Z, D (a • x) = a • D x) {c : ι → M} {d : M} (hc : ∀ k, c k ∈ Z) (hd : d ∈ Z) (zero : D d = 0)
    (a : ι → R) (b : R) : D (∑ k, a k • c k + b • d) = ∑ k, a k • D (c k) := by
  obtain ⟨f, hf⟩ : ∃ f : Z →ₗ[R] N, ∀ x, f x = D x :=
    ⟨⟨⟨(D ·), fun x y => add _ x.2 _ y.2⟩, fun a x => smul a _ x.2⟩, fun _ => rfl⟩
  have := hf (∑ k, a k • ⟨c k, hc k⟩ + b • ⟨d, hd⟩)
  simp only [map_add, map_sum, map_smul] at this
  simpa [hf, zero] using this.symm

variable {p r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {Y : Curve p (PadicAlgCl p) P}
  (L : Leaf Y r) (ψ : Character p P)

def cocycles : Submodule L.K⟦X⟧ (P → L.K⟦X⟧) where
  carrier := {c | L.IsCocycle ψ c}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x y => by simp only [Pi.add_apply, h.2, h'.2]; ring⟩
  smul_mem' a _ h := ⟨continuous_const.mul h.1, fun x y => by simp only [Pi.smul_apply, smul_eq_mul, h.2]; ring⟩

def rationalCocycles : Submodule (L.rational ψ) (P → L.K⟦X⟧) where
  carrier := {c | L.IsRationalCocycle ψ c}
  zero_mem' := ⟨(cocycles L ψ).zero_mem, fun _ => zero_mem _⟩
  add_mem' h h' := ⟨(cocycles L ψ).add_mem h.1 h'.1, fun y => add_mem (h.2 y) (h'.2 y)⟩
  smul_mem' a _ h := ⟨(cocycles L ψ).smul_mem a.1 h.1, fun y => mul_mem a.2 (h.2 y)⟩

structure HodgeTateEvaluationFrame extends L.Frame ψ where
  isOpen : IsOpen (ψ.ker : Set P)
  facts : L.IwasawaImageIsCompactMeasureRing₂ ψ
  classesExtend : L.ClassesExtend ψ
  hodgeTate : HasHodgeTateDecomposition₂ Y
  ρ : Fin r → (P → L.K⟦X⟧) → L.K⟦X⟧
  isRow (i : Fin r) : L.IsHodgeTateEvaluationForm ψ i (ρ i)

variable {L ψ} {θ : Character p P} {f f' : P → L.K⟦X⟧}

theorem character_commutator {x : P} (hx : x ∈ commutator P) : L.character ψ x = 1 :=
  congrArg Units.val (Abelianization.commutator_subset_ker (universalCharacterHom L ψ).toHomUnits hx)

namespace HodgeTateEvaluationFrame
variable (B : HodgeTateEvaluationFrame L ψ)

def denominator : L.rational ψ := (⟨_, character_mem L B.y⟩ - 1) ^ 2

theorem coe_denominator : B.denominator.1 = (L.character ψ B.y - 1) ^ 2 := rfl

theorem constantCoeff_denominator : constantCoeff B.denominator.1 = L.const ((ψ B.y - 1) ^ 2) := by
  simp [coe_denominator, constantCoeff_character]

theorem inv_mul_denominator : B.denominator.1⁻¹ * B.denominator.1 = 1 := PowerSeries.inv_mul_cancel _ <| by
  rw [constantCoeff_denominator, map_ne_zero]
  exact pow_ne_zero _ (sub_ne_zero.2 (mt Units.val_eq_one.1 B.ne_one))

theorem denominator_ne_zero : B.denominator.1 ≠ 0 := right_ne_zero_of_mul_eq_one B.inv_mul_denominator

def coord (f : P → L.K⟦X⟧) (k : Fin r) : L.K⟦X⟧ := B.denominator.1⁻¹ * f (B.z k)

def matrix (D : (P → L.K⟦X⟧) → P → L.K⟦X⟧) : Matrix (Fin r) (Fin r) L.K⟦X⟧ := .of fun k l => B.coord (D (B.c l)) k

def R : Matrix (Fin r) (Fin r) L.K⟦X⟧ := .of fun i k => B.ρ i (B.c k)

include B in
theorem rational_le : L.rational ψ ≤ analytic L := fun _ h _ hε => ⟨1, B.facts.hasBound h hε⟩

theorem evaluationMatrix_mem_analytic (i k : Fin r) : B.R i k ∈ analytic L := (B.isRow i).isAnalytic (B.isRational k)

theorem matrix_id : B.matrix id = 1 := Matrix.ext fun k l => by
  simp only [matrix, coord, Matrix.of_apply, id, B.apply_eq, ← coe_denominator, mul_ite, inv_mul_denominator, mul_zero, Matrix.one_apply]

theorem cohomologous_sum (hf : L.IsCocycle ψ f) : L.Cohomologous ψ f fun x => ∑ k, B.coord f k * B.c k x := by
  refine ⟨B.denominator.1⁻¹ * (L.character ψ B.y - 1) * f B.y, fun x => ?_⟩
  have := B.expand hf x
  rw [← coe_denominator] at this
  simp only [coord, mul_assoc, ← Finset.mul_sum]
  linear_combination B.denominator.1⁻¹ * this - f x * B.inv_mul_denominator

theorem coord_congr (h : L.Cohomologous ψ f f') : B.coord f = B.coord f' :=
  h.elim fun _ h => funext fun k => by simp [coord, h, character_commutator (B.mem_commutator k)]

theorem coord_comp (s : L.K⟦X⟧ →+* L.K⟦X⟧) (n : MulAut P) (hf : L.IsCocycle ψ f) :
    B.coord (s ∘ f ∘ n) = B.matrix (s ∘ · ∘ n) *ᵥ (s ∘ B.coord f) := by
  obtain ⟨b, hb⟩ := B.cohomologous_sum hf
  funext k
  have : n (B.z k) ∈ commutator P := Subgroup.characteristic_iff_le_comap.1 inferInstance n (B.mem_commutator k)
  rw [coord, Function.comp_apply, Function.comp_apply, hb, character_commutator this, sub_self, mul_zero, add_zero, map_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_comm (s _), ← mul_assoc]; rfl

theorem coord_conj (g : L.G) (hf : L.IsCocycle ψ f) :
    B.coord (L.conj g f) = B.matrix (L.conj g) *ᵥ (L.series g ∘ B.coord f) := B.coord_comp _ _ hf

variable [IsTopologicalGroup P]

include B in
theorem isRational_coboundary : L.IsRationalCocycle ψ fun y => L.character ψ y - 1 :=
  ⟨⟨(continuous_character L B.isOpen).sub continuous_const, fun x y => by
    have : L.character ψ _ = L.character ψ x * L.character ψ y := (universalCharacterHom L ψ).map_mul x y
    linear_combination this⟩,
    fun y => sub_mem (character_mem L y) (one_mem _)⟩

theorem coord_operator {D} (hD : L.IsOperator ψ D) (hf : L.IsCocycle ψ f) : B.coord (D f) = B.matrix D *ᵥ B.coord f := by
  obtain ⟨b, hb⟩ := B.cohomologous_sum hf
  have := apply_sum_add (cocycles L ψ) (D := D) (fun _ h _ => hD.map_add h) (fun a _ => hD.map_mul a)
    (fun k => (B.isRational k).1) B.isRational_coboundary.1 hD.map_coboundary (B.coord f) b
  funext k
  rw [(congrArg D (funext fun x => (hb x).trans (by simp))).trans this, coord, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm (B.coord f l), ← mul_assoc]; rfl

theorem evaluationForm_sum (i : Fin r) (v : Fin r → L.rational ψ) (b : L.rational ψ) :
    B.ρ i (∑ k, v k • B.c k + b • fun y => L.character ψ y - 1) = (B.R *ᵥ fun k => (v k).1) i :=
  (apply_sum_add (rationalCocycles L ψ) (D := B.ρ i) (fun _ h _ => (B.isRow i).map_add h) (fun a _ => (B.isRow i).map_mul a.2)
    B.isRational B.isRational_coboundary (B.isRow i).map_coboundary v b).trans
      (Finset.sum_congr rfl fun k _ => mul_comm (v k).1 _)

theorem evaluationForm_eq_mulVec_coord (i : Fin r) (hf : L.IsRationalCocycle ψ f) : B.ρ i f = (B.R *ᵥ B.coord f) i := by
  have : B.denominator * B.ρ i f = (B.R *ᵥ fun k => f (B.z k)) i := by
    rw [← (B.isRow i).map_mul B.denominator.2 hf]
    refine .trans (congrArg _ (funext fun x => (B.expand hf.1 x).trans ?_))
      (B.evaluationForm_sum i (fun k => ⟨_, hf.2 (B.z k)⟩) ⟨_, mul_mem (B.isRational_coboundary.2 B.y) (hf.2 B.y)⟩)
    rw [Pi.add_apply, Finset.sum_apply]
    rfl
  rw [show B.coord f = B.denominator.1⁻¹ • fun k => f (B.z k) from rfl, Matrix.mulVec_smul, Pi.smul_apply, ← this, smul_eq_mul,
    ← mul_assoc, inv_mul_denominator, one_mul]

theorem eventually_diagonal_mul : ∀ᶠ g in 𝓝 1, ∃ u : L.K⟦X⟧,
    .diagonal (fun i => expSeries (L.ω (L.κ i g))) * B.R.map (L.series g) = B.R * u • B.matrix (L.conj g) := by
  filter_upwards [B.facts.conj, eventually_all.2 fun i => eventually_all.2 fun k => (B.isRow i).map_conj (B.isRational k)]
    with g conj h
  refine ⟨algebraMap _ _ (cyclotomicValue (L.res g)), Matrix.ext fun i k => ?_⟩
  rw [Matrix.diagonal_mul, Matrix.mul_smul, Matrix.smul_apply, algebraMap_smul]
  exact (h i k).symm.trans (congrArg _ (B.evaluationForm_eq_mulVec_coord i ((conj _).2 (B.isRational k))))

theorem mulVec_eq_zero (i : Fin r) (v : Fin r → L.rational ψ)
    (h : ∀ θ, L.Contains θ → L.value θ ((B.R *ᵥ fun k => (v k).1) i) = 0) : (B.R *ᵥ fun k => (v k).1) i = 0 := by
  rw [← B.evaluationForm_sum i v 0, zero_smul, add_zero] at h ⊢
  exact (B.isRow i).eq_zero ((rationalCocycles L ψ).sum_smul_mem v fun k _ => B.isRational k) h

theorem exists_classes (hθ : L.Contains θ) : ∃ β : Fin r → P → ℂ_[p], (∀ k x, algebraMap _ L.K (β k x) = L.value θ (B.c k x)) ∧
    ∀ (v : Fin r → ℂ_[p]) i, (B.R.map (L.value θ) *ᵥ (algebraMap _ L.K ∘ v)) i = 0 ↔
      ∑ k, v k • β k ∈ weightZero (localAut Y) (ψ * θ).ker := by
  obtain ⟨e, continuous, he⟩ := B.facts.exists_value hθ
  let c (k x) : L.rational ψ := ⟨_, (B.isRational k).2 x⟩
  obtain ⟨β, hβ, eq⟩ : ∃ β : Fin r → P → ℂ_[p], (∀ k, IsCharacter (ψ * θ).ker (β k)) ∧
      ∀ k x, algebraMap _ L.K (β k x) = L.value θ (B.c k x) := by
    refine ⟨fun k x => algebraMap _ _ (e (c k x)), fun k => ⟨((continuous_algebraMap _ _).comp
      (continuous.comp ((B.isRational k).1.1.subtype_mk _))).continuousOn, fun x hx y _ => ?_⟩, fun _ _ => he _⟩
    have one : e ⟨_, character_mem L x⟩ = 1 := L.const.injective <| by
      rw [he, B.facts.value_character x hθ, MonoidHom.mem_ker.1 hx, Units.val_one]
    dsimp only
    rw [show c k (x * y) = c k x + ⟨_, character_mem L x⟩ * c k y from Subtype.ext ((B.isRational k).1.2 x y), map_add, map_mul,
      one, one_mul, map_add]
  refine ⟨β, eq, fun v i => ?_⟩
  obtain ⟨w, hw, iff⟩ := L.exists_image i ⟨⟨_, isOpen_ker_mul L B.isOpen hθ⟩, (ψ * θ).normal_ker⟩ _ (IsCharacter.sum hβ v)
  have := GaussPointField.HasImage.sum (s := .univ) fun k _ => ((B.isRow i).hasImage (B.isRational k) hθ).smul (v k)
  rw [hw.unique (this.congr (.of_forall fun g => by simp [eq, Algebra.smul_def]))] at iff
  simp only [Algebra.smul_def (A := L.K), Algebra.commutes] at iff
  exact iff

theorem common_kernel (hθ : L.Contains θ) (v : Fin r → ℂ_[p]) (i j : Fin r)
    (h : (B.R.map (L.value θ) *ᵥ (algebraMap _ L.K ∘ v)) i = 0) : (B.R.map (L.value θ) *ᵥ (algebraMap _ L.K ∘ v)) j = 0 :=
  (B.exists_classes hθ).elim fun _ iff => (iff.2 v j).2 ((iff.2 v i).1 h)

variable [CompactSpace P]

theorem mem_weightZero_iff (hf : L.IsCocycle ψ f) {β : P → ℂ_[p]}
    (hβ : ∀ y ∈ ψ.ker, constantCoeff (f y) = algebraMap _ L.K (β y)) :
    (β ∉ weightZero (localAut Y) ψ.ker → Nonempty (Fin r)) ∧
      ∀ i, β ∈ weightZero (localAut Y) ψ.ker ↔ constantCoeff ((B.R *ᵥ B.coord f) i) = 0 := by
  obtain ⟨b, hb, iff⟩ := B.exists_classes (contains_one L)
  have (k : Fin r) : ∃ v : ℂ_[p], constantCoeff (B.coord f k) = algebraMap _ _ v := ⟨_, by
    rw [coord, map_mul, constantCoeff_inv, constantCoeff_denominator, ← map_inv₀,
      hβ _ (Abelianization.commutator_subset_ker ψ (B.mem_commutator k))]
    exact (map_mul (algebraMap ℂ_[p] L.K) _ _).symm⟩
  choose v hv using this
  have eq (x) (hx : x ∈ ψ.ker) : (∑ k, v k • b k) x = β x := (algebraMap _ L.K).injective <| by
    obtain ⟨_, h⟩ := B.cohomologous_sum hf
    rw [← hβ x hx, h]
    simp [hv, hb, constantCoeff_character, MonoidHom.mem_ker.1 hx, value_one (B.rational_le ((B.isRational _).2 x))]
  have small : ∀ᶠ σ in 𝓝 1, ∀ γ, γ⁻¹ * localAut Y σ γ ∈ ψ.ker :=
    localGalois_le_globalGalois (Y.eventually_inv_mul_aut_mem ⟨ψ.ker, B.isOpen⟩)
  refine ⟨fun h => not_isEmpty_iff.1 fun _ => h (mem_weightZero_congr small (by simp) eq), fun i => ?_⟩
  refine Iff.trans ⟨(mem_weightZero_congr small · fun x hx => (eq x hx).symm), (mem_weightZero_congr small · eq)⟩ ?_
  simpa [Matrix.mulVec, dotProduct, hv, value_one (B.evaluationMatrix_mem_analytic _ _)] using (iff v i).symm

theorem exists_constantCoeff_ne_zero : Nonempty (Fin r) ∧ ∀ i, ∃ k, constantCoeff (B.R i k) ≠ 0 := by
  obtain ⟨β, out, hβ, eigen⟩ := B.hodgeTate.exists_notMem B.isOpen fun h => B.ne_one (DFunLike.congr_fun h _)
  obtain ⟨f, hf, eq⟩ := B.classesExtend β hβ eigen
  obtain ⟨nonempty, iff⟩ := B.mem_weightZero_iff hf eq
  refine ⟨nonempty out, fun i => ?_⟩
  contrapose! out
  simp [iff i, Matrix.mulVec, dotProduct, out]

end HodgeTateEvaluationFrame
end MainClauses.AnabelianReciprocity.ProP.Two.Torus
