import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilCohomology
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} {R S : Type} [NormedCommRing R] [NormedCommRing S]

def ofChar (δ : Kˣ →ₜ* Rˣ) : ContinuousWeilRep K R Unit where
  toFun w := .of fun _ _ => δ (recip w)
  map_one' := by ext; simp
  map_mul' v w := by ext; simp [Matrix.mul_apply]
  continuous_toFun := continuous_matrix fun _ _ => Units.continuous_val.comp (δ.continuous.comp recip.continuous)

@[simp] theorem ofChar_apply (δ : Kˣ →ₜ* Rˣ) (w i j) : ofChar δ w i j = δ (recip w) := rfl

def push (f : R →+* S) (hf : Continuous f) (δ : Kˣ →ₜ* Rˣ) : Kˣ →ₜ* Sˣ :=
  .comp ⟨Units.map f.toMonoidHom, Continuous.units_map _ hf⟩ δ

@[simp] theorem push_apply (f : R →+* S) (hf) (δ : Kˣ →ₜ* Rˣ) (u) : (push f hf δ u : S) = f (δ u) := rfl

section
variable [Algebra (Unr p) R] [Algebra (Unr p) S]

abbrev H [Coef p R] (δ : Kˣ →ₜ* Rˣ) : Type := Coh (ofChar δ)

structure Spec (f : R →+* S) (δ : Kˣ →ₜ* Rˣ) (δ' : Kˣ →ₜ* Sˣ) : Prop where
  hom : IsHom p f
  eq : ∀ u, f (δ u) = δ' u

variable {f : R →+* S} {δ : Kˣ →ₜ* Rˣ} {δ' : Kˣ →ₜ* Sˣ}
theorem IsHom.spec (h : IsHom p f) (δ : Kˣ →ₜ* Rˣ) : Spec f δ (push f h.cont δ) := ⟨h, fun _ => rfl⟩
theorem Spec.over (h : Spec f δ δ') : Over f (ofChar δ) (ofChar δ') := ⟨h.hom, fun _ _ _ => h.eq _⟩
def Spec.map [Coef p R] [Coef p S] (h : Spec f δ δ') : H δ →ₛₗ[f] H δ' := h.over.map
end

variable [FiniteDimensional ℚ_[p] K] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra (PadicAlgCl p) S]

variable (p) in
def IsLin (f : R →+* S) : Prop := ∀ a, f (algebraMap (PadicAlgCl p) R a) = algebraMap _ _ a

theorem IsLin.isHom {f : R →+* S} (h : IsLin p f) (hf : Continuous f) : IsHom p f := ⟨hf, fun u => h u.1⟩

variable (R) in
def emb (σ : Emb p K) : Kˣ →ₜ* Rˣ :=
  ⟨Units.map ((algebraMap _ R).comp σ.toRingHom).toMonoidHom,
    Continuous.units_map _ ((continuous_algebraMap _ R).comp σ.toLinearMap.continuous_of_finiteDimensional)⟩

@[simp] theorem emb_apply (σ : Emb p K) (u) : (emb R σ u : R) = algebraMap _ R (σ u) := rfl

def mono (m : Emb p K → ℤ) (u : Kˣ) : PadicAlgCl p := ∏ σ : Emb p K, σ u ^ m σ

def absK (u : Kˣ) : PadicAlgCl p := (p : PadicAlgCl p) ^ (-(Algebra.norm ℚ_[p] (u : K)).valuation)

def Avoids (δ : Kˣ →ₜ* Rˣ) (κ : Kˣ → PadicAlgCl p) : Prop :=
  Ideal.span (Set.range fun u => (δ u : R) - algebraMap _ R (κ u)) = ⊤

def AvoidsH0Collisions (δ : Kˣ →ₜ* Rˣ) : Prop := ∀ m : Emb p K → ℤ, (∀ σ, m σ ≤ 0) → Avoids δ (mono m)

def AvoidsH2Collisions (δ : Kˣ →ₜ* Rˣ) : Prop := ∀ m : Emb p K → ℤ, (∀ σ, 0 < m σ) → Avoids δ (mono m * absK)

def Off (δ : Kˣ →ₜ* Rˣ) : Prop := AvoidsH0Collisions δ ∧ AvoidsH2Collisions δ

def Pos (δ : Kˣ →ₜ* Rˣ) (σ : Emb p K) : Prop := ∃ k : ℕ, 0 < k ∧ wt δ σ = k

def Shift (k : Emb p K → ℕ) (δ' δ : Kˣ →ₜ* Rˣ) : Prop := ∀ u, (δ' u : R) = δ u * algebraMap _ R (∏ σ : Emb p K, σ u ^ k σ)

variable [CompleteSpace R]

variable (p R) in
def cp : ℂ_[p] →+* R := UniformSpace.Completion.extensionHom (algebraMap (PadicAlgCl p) R) (continuous_algebraMap _ R)

@[simp] theorem cp_coe_eq_algebraMap (a : PadicAlgCl p) : cp p R a = algebraMap _ R a := UniformSpace.Completion.extensionHom_coe ..

variable (p R) in
theorem isHom_scalarMap : IsHom p (cp p R) := ⟨UniformSpace.Completion.continuous_extension, fun u => cp_coe_eq_algebraMap u.1⟩

variable [NormOneClass R] [IsUltrametricDist R]

def fontaineMap : Per p R →L[R] R :=
  Classical.epsilon fun e => (∀ x y, e (x * y) = e x * e y) ∧ ∀ a, e (Per.inf R a) = cp p R (θ p a)

variable (K) in
structure Frame where
  pt : Emb p K → Weil p
  gal_pt : ∀ σ (x : K), gal (pt σ) x = σ x
  l : Emb p K → Per p ℂ_[p]
  l_ne : ∀ σ, l σ ≠ 0
  smul_l : ∀ σ (w : weil K), w.1 • l σ = ((σ (recip w) : PadicAlgCl p) : ℂ_[p]) • l σ

namespace Frame
variable (F : Frame K)

variable (R) in
def ell (σ : Emb p K) : Per p R := Per.map (isHom_scalarMap p R) (F.l σ)

omit [FiniteDimensional ℚ_[p] K] in
theorem smul_ell (σ) (w : weil K) : w.1 • F.ell R σ = algebraMap _ R (σ (recip w)) • F.ell R σ := by
  rw [ell, ← Per.map_act, F.smul_l, Per.map_smul, cp_coe_eq_algebraMap]

def per (σ τ : Emb p K) : ℂ_[p] := fontaineMap (F.pt σ • F.l τ)

variable {k : Emb p K → ℕ} {δ δ' : Kˣ →ₜ* Rˣ}

theorem isPeriod (h : Shift k δ' δ) : IsPeriod (.of fun _ _ => ∏ σ, F.ell R σ ^ k σ) (ofChar δ') (ofChar δ) := fun w _ _ => by
  simp only [Fintype.sum_unique, ofChar_apply, Matrix.of_apply, h _, Finset.smul_prod', smul_pow', smul_ell, smul_pow,
    Finset.prod_smul, mul_smul, map_prod, map_pow]

def shift (h : Shift k δ' δ) : H δ' →ₗ[R] H δ := (F.isPeriod h).mul

variable (δ) in
def IsPolar (σ : Emb p K) (k : ℕ) (s : Per p R) (c : weil K → Unit → Per p R) : Prop :=
  ∀ w, F.ell R σ ^ k * c w () = (δ (recip w) * algebraMap _ R (σ (recip w) ^ k)⁻¹) • w.1 • s - s

variable (δ) in
def exp (σ : Emb p K) : H δ :=
  cls _ (Classical.epsilon fun c => ∃ (k : ℕ) (s : Per p R), wt δ σ = k ∧ fontaineMap (F.pt σ • s) = 1 ∧ F.IsPolar δ σ k s c)

end Frame
end ArtinSoluble.L.Blk
