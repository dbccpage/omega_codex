import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.Free

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianCohomology.Angles.Sheaf

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Pairing FormsAsCovers.Hall.Angles.Free MvPolynomial TensorProduct Matrix

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem exists_pow_smul {P T : Type} [CommRing P] [AddCommGroup T] [Module P T] [Module.Free P T] {d : Matrix ι κ P} {e : Matrix κ μ P} {x : P}
    (h : ∀ u, u ᵥ* e = 0 → ∃ (m : ℕ) (w : _), w ᵥ* d = x ^ m • u) (u : κ → T) (z : ∀ c, ∑ b, e b c • u b = 0) :
    ∃ (m : ℕ) (w : ι → T), ∀ b, ∑ a, d a b • w a = x ^ m • u b := by
  classical
  let B := Module.Free.chooseBasis P T
  choose m w k using fun j => h (fun b => B.repr (u b) j) (funext fun c => by simpa [vecMul, dotProduct, mul_comm] using congr(B.repr $(z c) j))
  let S := Finset.univ.biUnion fun b => (B.repr (u b)).support
  refine ⟨S.sup m, fun a => ∑ j ∈ S, (x ^ (S.sup m - m j) * w j a) • B j, fun b => B.ext_elem fun j => ?_⟩
  by_cases l : j ∈ S
  · have := congr(x ^ (S.sup m - m j) * $(k j) b)
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, pow_sub_mul_pow x (Finset.le_sup l)] at this
    rw [vecMul, dotProduct, Finset.mul_sum] at this
    simpa [Finsupp.single_apply, l, mul_comm, mul_left_comm, mul_assoc] using this
  · simp [Finsupp.single_apply, l, show B.repr (u b) j = 0 by simp [S] at l; exact l b]

variable {V G k R : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] {ω : V → G} [GradedRing (Deg ω)] [Field k] [Ring R] [Algebra k R] {a b : G}

variable (ω R a) in
abbrev line := (Fr ω a).obj (ModuleCat.of R R)

variable (ω a) in
def term (m : V →₀ ℕ) : R →ₗ[R] Tot (line R ω a) := (monomial m 1 : MvPolynomial V ℤ) • Tot.of (line R ω a) a ∘ₗ (gen ω a (ModuleCat.of R R)).hom

theorem term_apply (m) (w : R) : term ω a m w = (monomial m 1 : MvPolynomial V ℤ) • Tot.of (line R ω a) a (gen ω a (ModuleCat.of R R) w) := rfl

theorem bijective_term : Function.Bijective (Finsupp.lsum ℕ (term (R := R) ω a)) := by
  have e {m b} (h : wt ω (expo m) + a = b) (w : R) : term ω a m w = Tot.of (line R ω a) b ((Signs.poly ω a).ι (ModuleCat.of R R) b (expo m) w) := by
    rw [term_apply, Tot.smul_of _ (isWeightedHomogeneous_monomial _ m 1 (weight_exponent m)) h, ← gen_act]; rfl
  let f b := (Signs.poly ω a).desc (W := ModuleCat.of R R) b fun d => ModuleCat.ofHom (Finsupp.lsingle (R := R) (M := R) (Function.invFun expo d))
  have k (m) (w : R) : Tot.desc (line R ω a) (fun b => (f b).hom) (term ω a m w) = .single m w := by
    rw [e rfl, Tot.desc_of]
    refine congr($(Signs.ι_desc (W := ModuleCat.of R R) (Signs.has_poly.2 ⟨m, rfl, rfl⟩) _) w).trans ?_
    rw [Function.leftInverse_invFun (f := expo) fun _ _ h => Finsupp.ext fun s => by simpa using congr_fun h s]; rfl
  have l : Tot.desc (line R ω a) (fun b => (f b).hom) ∘ₗ Finsupp.lsum ℕ (term ω a) = .id := Finsupp.lhom_ext fun m w => by
    rw [LinearMap.comp_apply, Finsupp.lsum_single, k]; rfl
  refine ⟨LinearMap.injective_of_comp_eq_id _ _ l, LinearMap.surjective_of_comp_eq_id (Tot.desc (line R ω a) fun b => (f b).hom) _ (Tot.hom_ext fun b t => ?_)⟩
  have : ModuleCat.ofHom (Finsupp.lsum ℕ (term ω a) ∘ₗ Tot.desc (line R ω a) (fun b => (f b).hom) ∘ₗ Tot.of _ b) = ModuleCat.ofHom (Tot.of (line R ω a) b) :=
    Signs.hom_ext (U := Signs.poly ω a) (W := ModuleCat.of R R) fun d h => by
      obtain ⟨m, rfl, n⟩ := Signs.has_poly.1 h
      refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
      have := (congrArg _ (k m w)).trans (Finsupp.lsum_single ℕ (term ω a) m w)
      rwa [e n] at this
  exact congr($this t)

variable (k ω a) in
def elements : MvPolynomial V k ⊗[k] R ≃+ Tot (line R ω a) :=
  (equivFinsuppOfBasisLeft (basisMonomials V k)).toAddEquiv.trans (LinearEquiv.ofBijective _ bijective_term).toAddEquiv

theorem elements_tmul (m) (c : k) (w : R) : elements k ω a (monomial m c ⊗ₜ w) = term ω a m (c • w) := by
  have : equivFinsuppOfBasisLeft (basisMonomials V k) (monomial m c ⊗ₜ w) = .single m (c • w) := by
    rw [← LinearEquiv.eq_symm_apply, equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_single_index (by simp), ← smul_tmul]; simp [smul_monomial]
  exact (congrArg _ this).trans (Finsupp.lsum_single ℕ ..)

theorem tensor_induction {Q : MvPolynomial V k ⊗[k] R → Prop} (add : ∀ u v, Q u → Q v → Q (u + v)) (pure : ∀ m c w, Q (monomial m c ⊗ₜ w)) (u) : Q u := by
  refine u.inductionOn (fun y w => ?_) add
  induction y using MvPolynomial.induction_on' with
  | monomial m c => exact pure ..
  | add _ _ p q => rw [add_tmul]; exact add _ _ p q

theorem elements_smul (n) (u : MvPolynomial V k ⊗[k] R) :
    elements k ω a ((monomial n 1 : MvPolynomial V k) • u) = (monomial n 1 : MvPolynomial V ℤ) • elements k ω a u := by
  induction u using tensor_induction with
  | add _ _ p q => simp only [smul_add, _root_.map_add, p, q]
  | pure m c w => simp only [smul_tmul', smul_eq_mul, monomial_mul_monomial, _root_.one_mul, elements_tmul, term_apply, smul_smul]

def Multiplies (y : MvPolynomial V k) (f : line R ω a ⟶ line R ω b) : Prop := ∀ u, Tot.map f (elements k ω a u) = elements k ω b (y • u)

theorem Multiplies.add {y z : MvPolynomial V k} {f g : line R ω a ⟶ line R ω b} (p : Multiplies y f) (q : Multiplies z g) : Multiplies (y + z) (f + g) :=
  fun u => by rw [Tot.map_add', LinearMap.add_apply, p, q, add_smul, _root_.map_add]

theorem tot_sum {M N : GrMod (Deg ω) (ModuleCat.{0} R)} (f : ι → (M ⟶ N)) (t) : Tot.map (∑ i, f i) t = ∑ i, Tot.map (f i) t :=
  map_sum (AddMonoidHom.mk' (fun f : M ⟶ N => Tot.map f t) (by simp)) ..

theorem tot_zero {M N : GrMod (Deg ω) (ModuleCat.{0} R)} (t) : Tot.map (0 : M ⟶ N) t = 0 := tot_sum Empty.elim t

theorem Multiplies.zero : Multiplies (0 : MvPolynomial V k) (0 : line R ω a ⟶ line R ω b) := fun u => by rw [tot_zero, zero_smul, _root_.map_zero]

theorem Multiplies.monomial {n} (h : Finsupp.weight ω n = a - b) (c : k) : Multiplies (monomial n c)
    ((Fr ω a).map (ModuleCat.ofHom (.toSpanSingleton R R (algebraMap k R c))) ≫ (timesFr ω (monomial n 1) b a).app (ModuleCat.of R R)) := fun u => by
  induction u using tensor_induction with
  | add _ _ p q => simp only [smul_add, _root_.map_add, p, q]
  | pure m e w =>
    rw [smul_tmul', smul_eq_mul, mul_comm, monomial_mul_monomial, elements_tmul, elements_tmul, term_apply, term_apply, Tot.map_smul, Tot.map_of]
    conv_rhs => rw [← _root_.mul_one (1 : ℤ), ← monomial_mul_monomial, SemigroupAction.mul_smul, ← Tot.of_act _ (isWeightedHomogeneous_monomial _ n 1 h),
      mul_comm, SemigroupAction.mul_smul, Algebra.smul_def c, Algebra.commutes]
    congr 2
    have z (f : ModuleCat.of R R ⟶ ModuleCat.of R R) (v : _ ⟶ (line R ω b).obj a) := (gen ω a _ ≫= GrMod.congr_app (map_lift f v) a).trans (gen_lift _)
    exact congr($(z (ModuleCat.ofHom (.toSpanSingleton R R (algebraMap k R c))) (gen ω b _ ≫ (line R ω b).act b a (MvPolynomial.monomial n 1))) (e • w))

scoped instance instHasFiniteBiproductsGrModMvPolynomialIntSubmoduleDegModuleCat : HasFiniteBiproducts (GrMod (Deg ω) (ModuleCat.{0} R)) := Abelian.hasFiniteBiproducts

variable {α : ι → G} {β : κ → G} {γ : μ → G}

variable (k) in
def coords (t : Tot (⨁ fun a => line R ω (α a))) (a : ι) := (elements k ω _).symm (Tot.map (biproduct.π _ a) t)

theorem bijective_coords : Function.Bijective (coords k (R := R) (ω := ω) (α := α)) := by
  refine ⟨fun s t h => ?_, fun u => ⟨∑ a, Tot.map (biproduct.ι (fun a => line R ω (α a)) a) (elements k ω _ (u a)), funext fun a => ?_⟩⟩
  · have e (t : Tot (⨁ fun a => line R ω (α a))) := (tot_sum ..).symm.trans congr(Tot.map $biproduct.total t)
    simp only [Tot.map_comp, Tot.map_id, LinearMap.comp_apply, LinearMap.id_apply] at e
    rw [← e s, ← e t]
    exact Finset.sum_congr rfl fun a _ => congrArg _ ((elements k ω _).symm.injective (congr_fun h a))
  · rw [coords, map_sum, Fintype.sum_eq_single a fun b n => ?_] <;> rw [← LinearMap.comp_apply, ← Tot.map_comp]
    exacts [by rw [biproduct.ι_π_self, Tot.map_id]; exact AddEquiv.symm_apply_apply .., by rw [biproduct.ι_π_ne _ n, tot_zero]]

theorem coords_zero (a) : coords k (0 : Tot (⨁ fun a => line R ω (α a))) a = 0 := by simp [coords]

variable {d : Matrix ι κ (MvPolynomial V k)} {e : Matrix κ μ (MvPolynomial V k)} {f : ∀ a b, line R ω (α a) ⟶ line R ω (β b)}
  {g : ∀ a b, line R ω (β a) ⟶ line R ω (γ b)} (p : ∀ a b, Multiplies (d a b) (f a b)) (q : ∀ a b, Multiplies (e a b) (g a b))

include p

theorem coords_map (t b) : coords k (Tot.map (biproduct.matrix f) t) b = ∑ a, d a b • coords k t a := by
  rw [coords, ← LinearMap.comp_apply, ← Tot.map_comp, biproduct.matrix_π, biproduct.desc_eq, tot_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [AddEquiv.symm_apply_eq, ← p, coords, AddEquiv.apply_symm_apply, Tot.map_comp]; rfl

include q

theorem matrix_comp (h : d * e = 0) : biproduct.matrix f ≫ biproduct.matrix g = 0 := by
  have z (t) : Tot.map (biproduct.matrix g) (Tot.map (biproduct.matrix f) t) = 0 := (bijective_coords (k := k)).1 <| funext fun c => by
    simp only [coords_map q, coords_map p, coords_zero, Finset.smul_sum, smul_smul, mul_comm (e _ _)]
    rw [Finset.sum_comm]; simp [← Finset.sum_smul, ← mul_apply, h]
  exact GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext fun m => by simpa only [Tot.map_of, Tot.of_eq_zero] using! z (Tot.of _ a m))

theorem matrix_exact {i} (h : ∀ u, u ᵥ* e = 0 → ∃ (m : ℕ) (w : _), w ᵥ* d = (X i ^ m : MvPolynomial V k) • u) (t) (z : Tot.map (biproduct.matrix g) t = 0) :
    ∃ (m : ℕ) (s : _), Tot.map (biproduct.matrix f) s = (X i ^ m : MvPolynomial V ℤ) • t := by
  obtain ⟨m, w, l⟩ := exists_pow_smul h (coords k t) fun c => by rw [← coords_map q, z, coords_zero]
  obtain ⟨s, rfl⟩ := (bijective_coords (ω := ω) (α := α)).2 w
  refine ⟨m, s, (bijective_coords (k := k)).1 (funext fun b => ?_)⟩
  rw [coords_map p, l, coords, coords, AddEquiv.eq_symm_apply, X_pow_eq_monomial, X_pow_eq_monomial, elements_smul, AddEquiv.apply_symm_apply, Tot.map_smul]

end GaussianCohomology.Angles.Sheaf
