import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.CocycleAlgebra.CosetValues
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.SahLemma
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
namespace ArtinSoluble.D
open Matrix Polar
variable {G ν R R' : Type} [Group G] [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R']

structure Frame (G : Type) [Group G] where
  H : Subgroup G
  [normal : H.Normal]
  θ : G →* G
  σ : G
  θ_mem : ∀ h ∈ H, θ h ∈ H
  θ_surj : Set.SurjOn θ H H
  central : ∀ g, σ * g * σ⁻¹ * g⁻¹ ∈ H
attribute [instance] Frame.normal

def Z1 (ρ : MatRep G ν R) (M : Type) [AddCommGroup M] [Module R M] : Submodule R (G → ν → M) where
  carrier := {a | ∀ g h, a (g * h) = a g + ρ.tensor M g (a h)}
  zero_mem' _ _ := by simp [-MatRep.tensor_apply]
  add_mem' a b g h := by simp only [Pi.add_apply, a g h, b g h, map_add]; abel
  smul_mem' r _ a g h := by simp [a g h, -MatRep.tensor_apply]

def comp (ℓ : ν → R) {M : Type} [AddCommGroup M] [Module R M] : (ν → M) →ₗ[R] M where
  toFun x := ∑ i, ℓ i • x i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' r _ := by simp [Finset.smul_sum, smul_comm r]

omit [DecidableEq ν] in
theorem comp_self (ℓ x : ν → R) : comp ℓ x = ℓ ⬝ᵥ x := rfl

omit [DecidableEq ν] in
theorem comp_matrixVec (ℓ : ν → R) {M : Type} [AddCommGroup M] [Module R M] (T : Matrix ν ν R) (x : ν → M) :
    comp ℓ (mvec T x) = comp (ℓ ᵥ* T) x := by
  simp only [comp, mvec, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, vecMul, dotProduct, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

theorem span_map_eq_top {ι : Type} {ρ : ι → Matrix ν ν R} (h : Submodule.span R (Set.range ρ) = ⊤) (f : R →+* R') :
    Submodule.span R' (Set.range fun g => (ρ g).map f) = ⊤ := by
  have key : ∀ T ∈ Submodule.span R (Set.range ρ), T.map f ∈ Submodule.span R' (Set.range fun g => (ρ g).map f) := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact Submodule.subset_span ⟨g, rfl⟩
    | zero => simp
    | add _ _ _ _ a b => rw [Matrix.map_add _ f.map_add]; exact add_mem a b
    | smul r T _ a => rw [show (r • T).map f = f r • T.map f by ext; simp]; exact Submodule.smul_mem _ _ a
  refine eq_top_iff.2 fun T _ => ?_
  rw [matrix_eq_sum_single T]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  simpa using Submodule.smul_mem _ (T i j) (key (single i j 1) (h ▸ trivial))

namespace Frame
variable (Φ : Frame G)

structure Scalar (ρ : MatRep G ν R) (ζ ζ' : R) : Prop where
  triv : ∀ h ∈ Φ.H, ρ h = 1
  σ : ρ Φ.σ = ζ • 1
  θσ : ρ (Φ.θ Φ.σ) = ζ' • 1
  mul : ζ * ζ' = 1
  unit : IsUnit (ζ - ζ')
  span : Submodule.span R (Set.range ρ) = ⊤

namespace Scalar
variable {Φ} {ρ ρ' : MatRep G ν R} {ζ ζ' : R} (s : Φ.Scalar ρ ζ ζ') {ℓ e : ν → R}
include s

theorem map (f : R →+* R') : Φ.Scalar (ρ.map f) (f ζ) (f ζ') where
  triv h hh := by simp [s.triv h hh]
  σ := by simp [s.σ, smul_one_eq_diagonal]
  θσ := by simp [s.θσ, smul_one_eq_diagonal]
  mul := by simpa using congrArg f s.mul
  unit := by simpa using s.unit.map f
  span := span_map_eq_top s.span f

theorem twist {χ : G →* Rˣ} (hH : ∀ h ∈ Φ.H, χ h = 1) (h1 : χ Φ.σ = 1) (h2 : χ (Φ.θ Φ.σ) = 1) :
    Φ.Scalar (ρ.twist χ) ζ ζ' where
  triv h hh := by simp [s.triv h hh, hH h hh]
  σ := by simp [s.σ, h1]
  θσ := by simp [s.θσ, h2]
  mul := s.mul
  unit := s.unit
  span := by
    rw [eq_top_iff, ← s.span, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact (Submodule.smul_mem_iff' _ (χ g)).1 (Submodule.subset_span ⟨g, rfl⟩)

theorem dual : Φ.Scalar ρ.dual ζ' ζ := by
  have key : ∀ g (a b : R), a * b = 1 → ρ g = a • 1 → ρ.dual g = b • 1 := fun g a b hab h => by
    have : b • (ρ g⁻¹ * ρ g) = b • 1 := by rw [← map_mul]; simp
    rw [h, mul_smul_comm, smul_smul, mul_comm b, hab, one_smul, mul_one] at this
    simp [this]
  refine ⟨fun h hh => by simp [s.triv _ (inv_mem hh)], key _ _ _ s.mul s.σ,
    key _ _ _ (mul_comm ζ _ ▸ s.mul) s.θσ, mul_comm ζ _ ▸ s.mul, by simpa using s.unit.neg, eq_top_iff.2 fun T _ => ?_⟩
  have : Submodule.span R (Set.range ρ) ≤ (Submodule.span R (Set.range ρ.dual)).comap
      (transposeLinearEquiv ν ν R R).toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨g⁻¹, by simp⟩)
  exact this (x := Tᵀ) (s.span ▸ trivial)

section module
variable {M : Type} [AddCommGroup M] [Module R M] {a : G → ν → M}

theorem cocycle_mul (ha : a ∈ Z1 ρ M) {h : G} (hh : h ∈ Φ.H) (g : G) : a (h * g) = a h + a g := by
  rw [ha h g]; simp [s.triv h hh]

theorem tensor_eq_one {h : G} (hh : h ∈ Φ.H) : ρ.tensor M h = 1 := LinearMap.ext fun x => by simp [s.triv h hh]

theorem cocycle_conj (ha : a ∈ Z1 ρ M) {h : G} (hh : h ∈ Φ.H) (g : G) : a (g * h * g⁻¹) = mvec (ρ g) (a h) :=
  Density.cocycle_conj ha (s.tensor_eq_one hh) g

omit s in
theorem matrixVec_scalar (r : R) (x : ν → M) : mvec (r • (1 : Matrix ν ν R)) x = r • x := by
  ext i; simp [mvec, one_apply]

theorem exists_cobd (ha : a ∈ Z1 ρ M) (hℓ : ℓ ⬝ᵥ e = 1) (h0 : ∀ h ∈ Φ.H, comp ℓ (a h) = 0) :
    ∃ v, ∀ g, a g = ρ.tensor M g v - v := by
  refine Density.sah_cocycle_eq_coboundary (fun h hh => s.tensor_eq_one hh) Φ.central ?_ ha fun h hh => ?_
  · have : IsUnit ((ζ - 1) * (1 + ζ')) := by convert s.unit using 1; linear_combination s.mul
    rw [show ρ.tensor M Φ.σ - 1 = algebraMap R _ (ζ - 1) from LinearMap.ext fun x => by simp [s.σ, matrixVec_scalar]]
    exact (isUnit_of_mul_isUnit_left this).map _
  · have key : ∀ T ∈ Submodule.span R (Set.range ρ), Fintype.linearCombination R (a h) (ℓ ᵥ* T) = 0 := by
      intro T hT
      induction hT using Submodule.span_induction with
      | mem _ k =>
        obtain ⟨g, rfl⟩ := k
        have := h0 _ (Φ.normal.conj_mem h hh g)
        rwa [s.cocycle_conj ha hh, comp_matrixVec] at this
      | zero => simp
      | add _ _ _ _ a b => simp [vecMul_add, a, b]
      | smul r T _ a => simp [vecMul_smul, a]
    ext i
    simpa [vecMul_vecMulVec, hℓ] using key (vecMulVec e (Pi.single i 1)) (s.span ▸ trivial)

theorem exists_coboundary_of_probe (ha : a ∈ Z1 ρ M) (hℓ : ℓ ⬝ᵥ e = 1)
    (h0 : ∀ h ∈ Φ.H, comp ℓ (a h) + comp ℓ (a (Φ.θ h)) = 0) : ∃ v, ∀ g, a g = ρ.tensor M g v - v := by
  refine s.exists_cobd ha hℓ fun h hh => s.unit.smul_eq_zero.1 ?_
  have := h0 _ (Φ.normal.conj_mem h hh Φ.σ)
  simp only [map_mul, map_inv, s.cocycle_conj ha hh, s.cocycle_conj ha (Φ.θ_mem h hh), s.σ, s.θσ, matrixVec_scalar,
    map_smul] at this
  linear_combination (norm := module) this - ζ' • h0 h hh

theorem comp_eq_zero (ha : a ∈ Z1 ρ M) (hℓ : ℓ ⬝ᵥ e = 1) (h0 : ∀ h ∈ Φ.H, comp ℓ (a h) = 0) {g : G} {ℓ' : ν → R}
    (hg : ℓ' ᵥ* ρ g = ℓ') : comp ℓ' (a g) = 0 := by
  obtain ⟨v, hv⟩ := s.exists_cobd ha hℓ h0
  simp [hv, comp_matrixVec, hg]
end module

variable {a : G → ν → R}

theorem eig (ha : a ∈ Z1 ρ R) (ℓ : ν → R) (φ : G) : Eig Φ.H Φ.σ ζ fun h => ℓ ⬝ᵥ a (h * φ) where
  mul x hx y hy := by simp only [mul_assoc, s.cocycle_mul ha hx, s.cocycle_mul ha hy, one_mul, dotProduct_add]; ring
  conj x hx := by
    rw [s.cocycle_mul ha (Φ.normal.conj_mem x hx _), s.cocycle_conj ha hx, s.σ, matrixVec_scalar, s.cocycle_mul ha hx]
    simp [add_comm]

theorem eig_bar (ha : a ∈ Z1 ρ R) (ℓ : ν → R) (φ : G) : Eig Φ.H Φ.σ ζ' fun h => ℓ ⬝ᵥ a (Φ.θ h * φ) where
  mul x hx y hy := by simpa using (s.eig ha ℓ φ).mul _ (Φ.θ_mem x hx) _ (Φ.θ_mem y hy)
  conj x hx := by
    have hx := Φ.θ_mem x hx
    rw [map_mul, map_mul, map_inv, s.cocycle_mul ha (Φ.normal.conj_mem _ hx _), s.cocycle_conj ha hx, s.θσ, matrixVec_scalar,
      s.cocycle_mul ha hx]
    simp [add_comm]

theorem mul_eq_zero_of_symm (s' : Φ.Scalar ρ' ζ' ζ) (hℓ : ℓ ⬝ᵥ e = 1) {δ : R}
    (hδ : (δ • 1, 0) ∈ Submodule.span R (Set.range fun g => (ρ g, ρ' (Φ.θ g))))
    {ι : Type} [Fintype ι] {a b : ι → G → ν → R} (ha : ∀ i, a i ∈ Z1 ρ R) (hb : ∀ i, b i ∈ Z1 ρ' R) {φ : G}
    (hs : ∀ h ∈ Φ.H, ∑ i, ℓ ⬝ᵥ a i (h * φ) * e ⬝ᵥ b i (h * φ) = ∑ i, ℓ ⬝ᵥ a i (Φ.θ h * φ) * e ⬝ᵥ b i (Φ.θ h * φ))
    {x : G} (hx : ℓ ᵥ* ρ x = ℓ) (hx' : e ᵥ* ρ' x = e) : δ * ∑ i, ℓ ⬝ᵥ a i x * e ⬝ᵥ b i x = 0 := by
  have mem : ∀ {ρ : MatRep G ν R} {a : ι → G → ν → R}, (∀ i, a i ∈ Z1 ρ R) → ∀ c : ι → R, ∑ i, c i • a i ∈ Z1 ρ R :=
    fun h c => sum_mem fun i _ => Submodule.smul_mem _ _ (h i)
  have := s'.comp_eq_zero (Submodule.smul_mem _ δ (mem hb fun i => ℓ ⬝ᵥ a i x)) (dotProduct_comm ℓ e ▸ hℓ)
    (fun k hk => ?_) hx'
  · simpa [comp_self, dotProduct_sum] using this
  have hA := mem ha fun i => e ⬝ᵥ b i k
  have hB := mem hb fun i => ℓ ⬝ᵥ a i (Φ.θ k)
  have := s.comp_eq_zero (Submodule.smul_mem _ δ hA) hℓ (fun h hh => ?_) hx
  · simpa [comp_self, dotProduct_sum, mul_comm (e ⬝ᵥ _)] using this
  have rel : ∀ h ∈ Φ.H, ℓ ⬝ᵥ (∑ i, (e ⬝ᵥ b i k) • a i) h = e ⬝ᵥ (∑ i, (ℓ ⬝ᵥ a i (Φ.θ k)) • b i) (Φ.θ h) := by
    intro h hh
    have := polar (H := Φ.H) (σ := Φ.σ) s.unit
      (X := Sum.elim (fun i h => ℓ ⬝ᵥ a i (h * φ)) fun i h => (-e) ⬝ᵥ b i (Φ.θ h * φ))
      (Y := Sum.elim (fun i h => e ⬝ᵥ b i (h * φ)) fun i h => ℓ ⬝ᵥ a i (Φ.θ h * φ))
      (by rintro (i | i); exacts [s.eig (ha i) _ _, s'.eig_bar (hb i) _ _])
      (by rintro (i | i); exacts [s'.eig (hb i) _ _, s.eig_bar (ha i) _ _])
      (fun h hh => by simp [hs h hh, mul_comm (e ⬝ᵥ _)]) hh hk
    simpa [fun i => s.cocycle_mul (ha i) hh, fun i => s.cocycle_mul (ha i) (Φ.θ_mem k hk),
      fun i => s'.cocycle_mul (hb i) hk, fun i => s'.cocycle_mul (hb i) (Φ.θ_mem h hh), dotProduct_sum,
      mul_comm (e ⬝ᵥ _), add_neg_eq_zero] using this
  generalize ∑ i, (e ⬝ᵥ b i k) • a i = A at *
  generalize ∑ i, (ℓ ⬝ᵥ a i (Φ.θ k)) • b i = B at *
  have key : ∀ T ∈ Submodule.span R (Set.range fun g => (ρ g, ρ' (Φ.θ g))), ℓ ⬝ᵥ T.1 *ᵥ A h = e ⬝ᵥ T.2 *ᵥ B (Φ.θ h) := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem _ k =>
      obtain ⟨g, rfl⟩ := k
      simpa [s.cocycle_conj hA hh, s'.cocycle_conj hB (Φ.θ_mem h hh)] using rel _ (Φ.normal.conj_mem h hh g)
    | zero => simp
    | add _ _ _ _ a b => simp [add_mulVec, a, b]
    | smul r T _ a => simp [smul_mulVec, a]
  simpa [smul_mulVec, comp_self] using key _ hδ

theorem exists_dotProduct_cocycle_ne_zero (ha : a ∈ Z1 ρ R) (hℓ : ℓ ⬝ᵥ e = 1) (h0 : a ∉ LinearMap.range (cobd ρ.lin)) (φ : G) :
    ∃ h ∈ Φ.H, ℓ ⬝ᵥ a (h * Φ.θ h * φ) ≠ 0 := by
  contrapose! h0
  have h1 : ℓ ⬝ᵥ a φ = 0 := by simpa using h0 1 (one_mem _)
  obtain ⟨v, hv⟩ := s.exists_coboundary_of_probe ha hℓ fun h hh => by
    simpa [mul_assoc, s.cocycle_mul ha hh, s.cocycle_mul ha (Φ.θ_mem h hh), h1, comp_self] using h0 h hh
  exact ⟨v, funext fun g => (hv g).symm⟩

theorem exists_pair [Nontrivial R] {b : G → ν → R} (ha : a ∈ Z1 ρ R) (hb : b ∈ Z1 ρ R) (hℓ : ℓ ⬝ᵥ e = 1)
    (h0 : ∀ x y : R, x • a + y • b ∈ LinearMap.range (cobd ρ.lin) → x = 0 ∧ y = 0) (φ : G) :
    ∃ h ∈ Φ.H, ℓ ⬝ᵥ a (h * φ) * ℓ ⬝ᵥ b (Φ.θ h * φ) - ℓ ⬝ᵥ b (h * φ) * ℓ ⬝ᵥ a (Φ.θ h * φ) ≠ 0 := by
  by_contra! hs
  have h1 : ∀ x y : R, (∀ h ∈ Φ.H, x * ℓ ⬝ᵥ a h + y * ℓ ⬝ᵥ b h = 0) → x = 0 ∧ y = 0 := fun x y h => by
    obtain ⟨v, hv⟩ := s.exists_cobd (add_mem (Submodule.smul_mem _ x ha) (Submodule.smul_mem _ y hb)) hℓ
      (by simpa [comp_self] using h)
    exact h0 x y ⟨v, funext fun g => (hv g).symm⟩
  refine one_ne_zero (h1 0 1 fun k hk' => ?_).2
  obtain ⟨k, hk, rfl⟩ := Φ.θ_surj hk'
  rw [zero_mul, zero_add, one_mul]
  refine (h1 _ (-(ℓ ⬝ᵥ a (Φ.θ k))) fun h hh => ?_).1
  have := polar (H := Φ.H) (σ := Φ.σ) s.unit (X := ![fun h => ℓ ⬝ᵥ a (h * φ), fun h => (-ℓ) ⬝ᵥ b (h * φ)])
    (Y := ![fun h => ℓ ⬝ᵥ b (Φ.θ h * φ), fun h => ℓ ⬝ᵥ a (Φ.θ h * φ)])
    (Fin.forall_fin_two.2 ⟨s.eig ha _ _, s.eig hb _ _⟩) (Fin.forall_fin_two.2 ⟨s.eig_bar hb _ _, s.eig_bar ha _ _⟩)
    (fun h hh => by simpa [sub_eq_add_neg] using hs h hh) hh hk
  simpa [s.cocycle_mul ha hh, s.cocycle_mul hb hh, s.cocycle_mul ha (Φ.θ_mem k hk), s.cocycle_mul hb (Φ.θ_mem k hk),
    mul_comm] using this

omit s in
theorem cocycle_sum_mem_poly {κ : Type} [Field κ] {ρ : MatRep G ν κ} {z z' : κ} (s : Φ.Scalar ρ z z') {a : G → ν → κ}
    (ha : a ∈ Z1 ρ κ) (ℓ : ν → κ) (φ : G) : (fun h => ℓ ⬝ᵥ a (h * φ) + ℓ ⬝ᵥ a (Φ.θ h * 1)) ∈ Poly Φ.H Φ.σ z :=
  add_mem (s.eig ha ℓ φ).mem_poly (inv_eq_of_mul_eq_one_right s.mul ▸ s.eig_bar ha ℓ 1 : Eig _ _ z⁻¹ _).mem_poly'

theorem dotProduct_cocycle_mul_eq_add (ha : a ∈ Z1 ρ R) (ℓ : ν → R) (φ : G) {h : G} (hh : h ∈ Φ.H) :
    ℓ ⬝ᵥ a (h * Φ.θ h * φ) = ℓ ⬝ᵥ a (h * φ) + ℓ ⬝ᵥ a (Φ.θ h * 1) := by
  simp only [mul_assoc, mul_one, s.cocycle_mul ha hh, s.cocycle_mul ha (Φ.θ_mem h hh) φ, dotProduct_add]; ring

end Scalar
end Frame
end ArtinSoluble.D
