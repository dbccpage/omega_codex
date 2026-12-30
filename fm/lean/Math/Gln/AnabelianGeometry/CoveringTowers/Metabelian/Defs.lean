import Gln.AnabelianGeometry.CoveringTowers.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

def IsTrace (ι : Type) [Fintype ι] [DecidableEq ι] {O R : Type} [Monoid O] [CommRing R] (τ : O → R) :
    Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (i : R →+* Ω) (r : O →* Matrix ι ι Ω),
    Function.Injective i ∧ ∀ z, (r z).trace = i (τ z)

abbrev Index (n : ℕ) := Fin n ⊕ Fin n

def splitIndex (n : ℕ) : Index (n + 1) ≃ Fin 2 ⊕ Index n where
  toFun := Sum.elim (Fin.cons (.inl 0) fun i => .inr (.inl i)) (Fin.cons (.inl 1) fun i => .inr (.inr i))
  invFun := Sum.elim ![.inl 0, .inr 0] (Sum.map Fin.succ Fin.succ)
  left_inv := by rintro (i | i) <;> cases i using Fin.cases <;> simp
  right_inv := by
    rintro (i | i | i)
    · fin_cases i <;> simp
    all_goals simp

def block {n : ℕ} {R : Type*} [Zero R] (B : Matrix (Fin 2) (Fin 2) R) (A : Matrix (Index n) (Index n) R) :
    Matrix (Index (n + 1)) (Index (n + 1)) R :=
  (fromBlocks B 0 0 A).submatrix (splitIndex n) (splitIndex n)

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

abbrev PlaneGroup := Multiplicative (Fin 2 → ℤ_[p])

section Families

variable {p n} {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p (n + 1) G) (T : Type) [CommGroup T]
  [TopologicalSpace T]

def planeMap (B : Matrix (Fin 2) (Fin 2) ℤ_[p]) : PlaneGroup p →ₜ* PlaneGroup p where
  toFun x := .ofAdd (B *ᵥ x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp only [toAdd_mul, mulVec_add, ofAdd_add]
  continuous_toFun := continuous_ofAdd.comp (continuous_const.matrix_mulVec continuous_toAdd)

structure TraceFamily where
  genus : 1 ≤ n
  prime : 4 * n + 3 ≤ p
  equiv : T ≃ₜ* Multiplicative (Index (n + 1) → ℤ_[p])
  act : G → T →ₜ* T
  equiv_act : ∀ γ x, (equiv (act γ x)).toAdd = ρ.hom γ *ᵥ (equiv x).toAdd
  trace : G → Iwasawa p T
  augmentation_trace : ∀ γ, Iwasawa.augmentation p T (trace γ) = (ρ.hom γ).trace - 1 - ρ.multiplier γ
  member : ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)) (H : Subgroup G), χ ≠ 1 →
    (∀ γ ∈ H, ∀ x, χ (act γ x) = χ x) → ∃ r : H →ₜ* Matrix (Index n) (Index n) (PadicAlgCl p),
      ∀ γ : H, (r γ).trace = Iwasawa.eval p χ hχ (trace γ) ∧
        (r γ).det = algebraMap ℤ_[p] _ (ρ.multiplier γ) ^ n
  eval_conj : ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)) (γ h : G),
    (∀ x, χ (act (γ * h * γ⁻¹) x) = χ x) → Iwasawa.eval p χ hχ (trace (γ * h * γ⁻¹)) =
      Iwasawa.eval p χ hχ (Iwasawa.map p (act γ) (trace h))

abbrev kernel : Subgroup G := ρ.hom.toMonoidHom.ker

variable {ρ T}

namespace TraceFamily

variable (F : TraceFamily ρ T)

def toPlane : T →ₜ* PlaneGroup p where
  toFun x := .ofAdd fun i => (F.equiv x).toAdd ((splitIndex n).symm (.inl i))
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl
  continuous_toFun := continuous_ofAdd.comp <| continuous_pi fun _ =>
    (continuous_apply _).comp (continuous_toAdd.comp F.equiv.continuous)

def IsIrreducible : Prop :=
  ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)), χ ≠ 1 →
    ∀ r : kernel ρ →* Matrix (Index n) (Index n) (PadicAlgCl p),
      (∀ ν, (r ν).trace = Iwasawa.eval p χ hχ (F.trace ν)) →
        Submodule.span (PadicAlgCl p) (Set.range r) = ⊤

structure PlaneRepresentation where
  domain : Subgroup G
  mem_domain : ∀ γ, γ ∈ domain ↔ ∃ A ∈ symplecticGroup (Fin n) ℤ_[p], ρ.hom γ = block 1 A
  rep : domain →* Matrix (Index n) (Index n) (Iwasawa p (PlaneGroup p))
  continuous : Continuous rep
  trace_rep : ∀ γ, (rep γ).trace = Iwasawa.map p F.toPlane (F.trace γ)
  block_augmentation : ∀ γ : domain, block 1 ((rep γ).map (Iwasawa.augmentation p _)) = ρ.hom γ

structure Order (O : Type) [Monoid O] where
  of : kernel ρ →* O
  act : G →* MulAut O
  act_of : ∀ γ ν, act γ (of ν) = of (MulAut.conjNormal γ ν)
  trace : O → Iwasawa p T
  isTrace : IsTrace (Index n) trace
  trace_of : ∀ ν, trace (of ν) = F.trace ν
  trace_act : ∀ γ z, trace (act γ z) = Iwasawa.map p (F.act γ) (trace z)
  discriminant : Iwasawa.augmentationIdeal p T ≤ (Ideal.span (Set.range
    fun z : Index n × Index n → O => (Matrix.of fun i j => trace (z i * z j)).det)).radical
  rep : O →* Matrix (Index n) (Index n) (Iwasawa p (PlaneGroup p))
  trace_rep : ∀ z, (rep z).trace = Iwasawa.map p F.toPlane (trace z)
  symmetry : ∀ γ B A, B.det = 1 → A ∈ symplecticGroup (Fin n) ℤ_[p] → ρ.hom γ = block B A →
    ∃ u : Matrix (Index n) (Index n) (Iwasawa p (PlaneGroup p)), u.map (Iwasawa.augmentation p _) = A ∧
      ∀ z, rep (act γ z) * u = u * (rep z).map (Iwasawa.map p (planeMap B))
  involution : ∃ γ, ρ.hom γ = block (-1) 1 ∧ ∀ z z', trace (act γ (act γ z) * z') = trace (z * z')

def HasModule : Prop :=
  ∃ (K : Crowell p T) (r : kernel ρ →* Module.End (Iwasawa p T) K.module),
    (∀ ν, HasTrace (r ν) (F.trace ν)) ∧ ∀ γ, ∃ φ : K.module ≃+ K.module,
      (∀ (a : Iwasawa p T) v, φ (a • v) = Iwasawa.map p (F.act γ) a • φ v) ∧
        ∀ ν v, φ (r ν v) = r (MulAut.conjNormal γ ν) (φ v)

end TraceFamily

end Families

open MvPowerSeries

abbrev Plane := MvPowerSeries (Fin 2) ℤ_[p]

abbrev Transverse := MvPowerSeries (Index n) ℤ_[p]

abbrev Total := MvPowerSeries (Index n) (Plane p)

abbrev Ambient := MvPowerSeries (Index n) (FractionRing (Plane p))

variable {p n}

theorem planeVariable_ne_zero (k : Fin 2) : (X k : Plane p) ≠ 0 :=
  nonZeroDivisors.ne_zero X_mem_nonzeroDivisors

theorem algebraMap_X_ne_zero (k : Fin 2) : algebraMap (Plane p) (FractionRing (Plane p)) (X k) ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors X_mem_nonzeroDivisors

def InChart (f : Plane p) (F : Ambient p n) : Prop :=
  ∀ d, ∃ (k : ℕ) (a : Plane p), algebraMap _ _ (f ^ k) * coeff d F = algebraMap _ _ a

def HasLinearPart {ι : Type} (s : ι → MvPowerSeries ι ℤ_[p]) (A : Matrix ι ι ℤ_[p]) : Prop :=
  ∀ j, constantCoeff (s j) = 0 ∧ ∀ i, coeff (.single i 1) (s j) = A i j

section Datum

variable {O : Type} [Monoid O] (τ : O → Total p n) (σ : O →* Matrix (Index n) (Index n) (Plane p))

def IsSymmetry (θ : O ≃* O) (α : Total p n → Total p n) (α₀ : Plane p → Plane p)
    (A : Matrix (Index n) (Index n) ℤ_[p]) : Prop :=
  (∀ z, τ (θ z) = α (τ z)) ∧ ∃ u : Matrix (Index n) (Index n) (Plane p), u.map constantCoeff = A ∧
    ∀ z, σ (θ z) * u = u * (σ z).map α₀

structure IsDatum : Prop where
  genus : 1 ≤ n
  prime : 4 * n + 3 ≤ p
  isTrace : IsTrace (Index n) τ
  trace_eq : ∀ z, (σ z).trace = constantCoeff (τ z)
  spans : ∀ f : Plane p, constantCoeff f = 0 → ∃ k : ℕ, ∀ B : Matrix (Index n) (Index n) (Plane p),
    f ^ k • B ∈ Submodule.span (Plane p) (Set.range σ)
  transverse : ∀ A ∈ symplecticGroup (Fin n) ℤ_[p], ∃ (θ : O ≃* O) (s : Index n → Transverse p n),
    HasLinearPart s A ∧
      IsSymmetry τ σ θ (subst fun j => (map (algebraMap ℤ_[p] (Plane p)) (s j) : Total p n)) id A
  plane : ∀ B : Matrix (Fin 2) (Fin 2) ℤ_[p], B.det = 1 → ∃ (θ : O ≃* O) (α : Plane p ≃ₐ[ℤ_[p]] Plane p),
    HasLinearPart (fun j => α (X j)) B ∧ (∀ j, (∀ i ≠ j, B i j = 0) → Associated (X j) (α (X j))) ∧
      IsSymmetry τ σ θ (map (α : Plane p →+* Plane p)) α 1
  involution : ∃ θ : O ≃* O, (∀ z z', τ (θ (θ z) * z') = τ (z * z')) ∧
    IsSymmetry τ σ θ (map (rescale (-1))) (rescale (-1)) 1

def transition (a b : Index n → Transverse p n) : Matrix (Index n) (Index n) (Ambient p n) :=
  1 + (C (algebraMap (Plane p) (FractionRing (Plane p)) (X 0 * X 1))⁻¹ : Ambient p n) •
    (vecMulVec a b).map (map (algebraMap ℤ_[p] (FractionRing (Plane p))))

def HasNormalForm : Prop :=
  ∃ (a b : Index n → Transverse p n) (r : Fin 2 → O →* Matrix (Index n) (Index n) (Ambient p n)),
    b ⬝ᵥ a = 0 ∧ (∀ i, constantCoeff (a i) = 0 ∧ constantCoeff (b i) = 0) ∧
    (a ≠ 0 → ∀ d, (∀ i, d ∣ b i) → IsUnit d) ∧ (∀ k z i j, InChart (X k) (r k z i j)) ∧
    (∀ k z, (r k z).trace = (τ z).map (algebraMap (Plane p) (FractionRing (Plane p)))) ∧
    ∀ z, r 1 z * transition a b = transition a b * r 0 z

end Datum

section Monads

variable {O R ι : Type} [Monoid O] [CommRing R] [Fintype ι]

abbrev Homology (a b : ι → R) (h : ∑ i, a i * b i = 0) : Type :=
  LinearMap.ker (Fintype.linearCombination R b) ⧸
    Submodule.span R {(⟨a, h⟩ : LinearMap.ker (Fintype.linearCombination R b))}

variable (n) in
def HasMonad (I : Ideal R) (x : Fin 2 → R) (τ : O → R) : Prop :=
  (∃ r : O →* Matrix (Index n) (Index n) R, ∀ z, (r z).trace = τ z) ∨
  ∃ (a b : Fin 2 ⊕ Index n → R) (h : ∑ i, a i * b i = 0) (r : O →* Module.End R (Homology a b h)),
    (∀ z, HasTrace (r z) (τ z)) ∧ (∀ i, a i ∈ I ∧ b i ∈ I) ∧
    (∀ k, x k ∈ Ideal.span (Set.range a) ∧ x k ∈ Ideal.span (Set.range b)) ∧
    3 ≤ (Ideal.span (Set.range a)).height ∧ 4 ≤ (Ideal.span (Set.range b)).height

end Monads

def TraceFamily.coordinate {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
    [CommGroup T] [TopologicalSpace T] (F : TraceFamily ρ T) (k : Fin 2) : Iwasawa p T :=
  Iwasawa.of p (F.equiv.symm (.ofAdd (Pi.single ((splitIndex n).symm (.inl k)) 1))) -
    Iwasawa.of p (F.equiv.symm (.ofAdd (Pi.single ((splitIndex n).symm (.inl k)) 1)))⁻¹

structure TraceFamily.Represents {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G}
    {Y : Level p (n + 1) 1 G} (F : TraceFamily ρ (Layer Y.kernel)) (V : Family p Y.group)
    (s : G →ₜ* Y.group) : Prop where
  proj_apply : ∀ γ, Y.proj (s γ) = γ
  act_mk : ∀ e x, F.act (Y.proj e) (Layer.mk _ x) = Layer.mk _ (MulAut.conjNormal e x)
  interpolates : ∀ γ, V.Interpolates Y.kernel (s γ) (F.trace γ)

end MainClauses.AnabelianReciprocity.Tower.Metabelian
