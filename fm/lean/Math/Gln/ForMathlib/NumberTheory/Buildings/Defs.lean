import Gln.ForMathlib.Complements
import Gln.ForMathlib.AlgebraicTopology.SimpleHomotopy.Isomorphism.Defs

open Module
open scoped Pointwise

namespace Science.Buildings

section Abstract

variable {ι κ B W : Type*}

def IsThick (X : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ C, Maximal (· ∈ X) C → ∀ v ∈ C,
    3 ≤ Set.encard {D : Finset ι | Maximal (· ∈ X) D ∧ (C : Set ι) \ {v} ⊆ D}

variable [Group W] {M : CoxeterMatrix B}

def maxParabolic (cs : CoxeterSystem M W) (i : B) : Subgroup W :=
  Subgroup.closure (cs.simple '' {i}ᶜ)

def coxeterComplex (cs : CoxeterSystem M W) :
    PreAbstractSimplicialComplex ((i : B) × (W ⧸ maxParabolic cs i)) where
  faces := {s | s.Nonempty ∧ ∃ w : W, ∀ v ∈ s, v.2 = QuotientGroup.mk w}
  isRelLowerSet_faces := fun _ ⟨hs, w, hw⟩ =>
    ⟨hs, fun _ hts ht => ⟨ht, w, fun v hv => hw v (hts hv)⟩⟩

structure IsBuilding (cs : CoxeterSystem M W) (Δ : PreAbstractSimplicialComplex ι)
    (𝒜 : Set (PreAbstractSimplicialComplex ι)) : Prop where
  nonempty : 𝒜.Nonempty
  le : ∀ A ∈ 𝒜, A ≤ Δ
  coxeter : ∀ A ∈ 𝒜, ∃ φ, IsSimplicialIso (coxeterComplex cs) A φ
  exists_apartment : ∀ s ∈ Δ, ∀ t ∈ Δ, ∃ A ∈ 𝒜, s ∈ A ∧ t ∈ A
  exists_iso : ∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, ∀ s t, s ∈ A → t ∈ A → s ∈ A' → t ∈ A' →
    ∃ φ, IsSimplicialIso A A' φ ∧ (∀ v ∈ s, φ v = v) ∧ ∀ v ∈ t, φ v = v

def affineA (n : ℕ) : CoxeterMatrix (ZMod (n + 1)) where
  M := Matrix.of fun i j =>
    if i = j then 1 else if n = 1 then 0 else if j = i + 1 ∨ i = j + 1 then 3 else 2
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := j) (b := i), or_comm]
  diagonal := by simp
  off_diagonal i j h := by
    simp only [Matrix.of_apply, h, if_false]
    split_ifs <;> simp

end Abstract

section Lattices

variable (R K V : Type*) [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]

def Lattice : Type _ := {L : Submodule R V // L.IsLattice K}

instance : MulAction Kˣ (Lattice R K V) where
  smul a L := ⟨a • L.1, have := L.2; inferInstance⟩
  one_smul L := Subtype.ext (one_smul Kˣ L.1)
  mul_smul a b L := Subtype.ext (mul_smul a b L.1)

instance : MulAction (V ≃ₗ[K] V) (Lattice R K V) where
  smul g L := ⟨L.1.map (g.toLinearMap.restrictScalars R), L.2.fg.map _, by
    rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span, L.2.span_eq_top,
      Submodule.map_top, LinearEquiv.range]⟩
  one_smul L := Subtype.ext (Submodule.map_id L.1)
  mul_smul g h L := Subtype.ext (Submodule.map_comp (h.toLinearMap.restrictScalars R)
    (g.toLinearMap.restrictScalars R) L.1)

instance : SMulCommClass (V ≃ₗ[K] V) Kˣ (Lattice R K V) where
  smul_comm g a L := Subtype.ext <| by
    change Submodule.map _ (Submodule.map _ L.1) = Submodule.map _ (Submodule.map _ L.1)
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext v
    simp

def LatticeClass : Type _ := MulAction.orbitRel.Quotient Kˣ (Lattice R K V)

variable {R K V}

def Lattice.toClass (L : Lattice R K V) : LatticeClass R K V := Quotient.mk'' L

instance : MulAction (V ≃ₗ[K] V) (LatticeClass R K V) where
  smul g := Quotient.map' (g • ·) fun _ L ⟨a, ha⟩ => ⟨a, ha ▸ (smul_comm g a L).symm⟩
  one_smul Λ := Quotient.inductionOn' Λ fun L => congrArg Lattice.toClass (one_smul _ L)
  mul_smul g h Λ := Quotient.inductionOn' Λ fun L => congrArg Lattice.toClass (mul_smul g h L)

variable (R) in
def Lattice.ofBasis {ι : Type*} [Finite ι] (b : Basis ι K V) : Lattice R K V :=
  ⟨Submodule.span R (Set.range b), Submodule.fg_span (Set.finite_range b), by
    rw [Submodule.span_span_of_tower, b.span_eq]⟩

variable [IsLocalRing R]

def Incident (Λ Λ' : LatticeClass R K V) : Prop :=
  ∃ L L' : Lattice R K V, L.toClass = Λ ∧ L'.toClass = Λ' ∧
    IsLocalRing.maximalIdeal R • L.1 ≤ L'.1 ∧ L'.1 ≤ L.1

variable (R K V) in
def building : PreAbstractSimplicialComplex (LatticeClass R K V) where
  faces := {s | s.Nonempty ∧ (s : Set (LatticeClass R K V)).Pairwise Incident}
  isRelLowerSet_faces := fun _ ⟨hs, h⟩ => ⟨hs, fun _ hts ht => ⟨ht, h.mono hts⟩⟩

variable (R) in
def apartment {ι : Type*} [Finite ι] (b : Basis ι K V) :
    PreAbstractSimplicialComplex (LatticeClass R K V) where
  faces := {s | s ∈ building R K V ∧
    ∀ Λ ∈ s, ∃ c : ι → Kˣ, (Lattice.ofBasis R (b.unitsSMul c)).toClass = Λ}
  isRelLowerSet_faces := fun _ ⟨hs, h⟩ => ⟨hs.1, fun _ hts ht =>
    ⟨((building R K V).isRelLowerSet_faces hs).2 hts ht, fun Λ hΛ => h Λ (hts hΛ)⟩⟩

variable (R) in
def iwahori (n : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {k | ((k : Matrix (Fin n) (Fin n) R).map (IsLocalRing.residue R)).BlockTriangular id}
  one_mem' := by
    simpa [Matrix.map_one] using Matrix.blockTriangular_one
  mul_mem' {k k'} hk hk' := by
    simpa [Matrix.map_mul] using Matrix.BlockTriangular.mul hk hk'
  inv_mem' {k} hk := by
    let u := Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) k
    let _ : Invertible (u : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField R)) := u.invertible
    have := Matrix.blockTriangular_inv_of_blockTriangular
      (M := (u : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField R))) hk
    rw [← Matrix.coe_units_inv, ← map_inv] at this
    exact this

end Lattices

section Norms

structure UltraNorm (K V : Type*) [NormedField K] [AddCommGroup V] [Module K V]
    extends Seminorm K V where
  eq_zero_of_map_eq_zero' : ∀ v, toFun v = 0 → v = 0
  isNonarchimedean' : IsNonarchimedean toFun

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]

namespace UltraNorm

instance : FunLike (UltraNorm K V) V ℝ where
  coe x := x.toFun
  coe_injective x y h := by
    obtain ⟨x, _, _⟩ := x
    obtain ⟨y, _, _⟩ := y
    congr
    exact DFunLike.coe_injective h

instance : SeminormClass (UltraNorm K V) K V where
  map_zero x := x.map_zero'
  map_add_le_add x := x.add_le'
  map_neg_eq_map x := x.neg'
  map_smul_eq_mul x := x.smul'

instance : AddGroupNormClass (UltraNorm K V) V ℝ where
  eq_zero_of_map_eq_zero x := x.eq_zero_of_map_eq_zero' _

@[ext] theorem ext {x y : UltraNorm K V} (h : ∀ v, x v = y v) : x = y := DFunLike.ext x y h

theorem map_add_le_max (x : UltraNorm K V) (v w : V) : x (v + w) ≤ max (x v) (x w) :=
  x.isNonarchimedean' v w

instance : MulAction (V ≃ₗ[K] V) (UltraNorm K V) where
  smul g x :=
    { x.toSeminorm.comp g.symm.toLinearMap with
      eq_zero_of_map_eq_zero' v hv := g.symm.map_eq_zero_iff.1 (x.eq_zero_of_map_eq_zero' _ hv)
      isNonarchimedean' v w := by
        change x (g.symm (v + w)) ≤ _
        rw [map_add]
        exact x.map_add_le_max _ _ }
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_apply (g : V ≃ₗ[K] V) (x : UltraNorm K V) (v : V) :
    (g • x) v = x (g.symm v) := rfl

def IsOrthogonal {ι : Type*} (x : UltraNorm K V) (b : Basis ι K V) : Prop :=
  ∀ v, x v = ⨆ i, ‖b.repr v i‖ * x (b i)

end UltraNorm

def moyPrasadLie (x : UltraNorm K V) (ϖ : K) (r : ℝ) : AddSubgroup (End K V) where
  carrier := {X | ∀ v, x (X v) ≤ ‖ϖ‖ ^ r * x v}
  zero_mem' v := by simp only [LinearMap.zero_apply, map_zero]; positivity
  add_mem' hX hY v := (x.map_add_le_max _ _).trans (max_le (hX v) (hY v))
  neg_mem' hX v := (map_neg_eq_map x _).trans_le (hX v)

def moyPrasad (x : UltraNorm K V) (ϖ : K) (r : ℝ) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | g • x = x ∧ g.toLinearMap - 1 ∈ moyPrasadLie x ϖ r}
  one_mem' := ⟨one_smul _ x, (sub_self (1 : End K V)).symm ▸ zero_mem _⟩
  mul_mem' {g h} hg hh := ⟨by rw [mul_smul, hh.1, hg.1], fun v => by
    have h₁ : ((g * h).toLinearMap - 1) v = (g.toLinearMap - 1) (h v) + (h.toLinearMap - 1) v := by
      simp
    have h₂ : x (h v) = x v := by conv_lhs => rw [← hh.1]; simp
    rw [h₁]
    exact (x.map_add_le_max _ _).trans (max_le (h₂ ▸ hg.2 _) (hh.2 v))⟩
  inv_mem' {g} hg := ⟨inv_smul_eq_iff.2 hg.1.symm, fun v => by
    have h₁ : (g⁻¹.toLinearMap - 1) v = -(g.toLinearMap - 1) (g.symm v) := by simp
    have h₂ : x (g.symm v) = x v := by conv_rhs => rw [← hg.1]; simp
    rw [h₁, map_neg_eq_map, ← h₂]
    exact hg.2 _⟩

instance (x : UltraNorm K V) (ϖ : K) (r s : ℝ) :
    ((moyPrasad x ϖ s).subgroupOf (moyPrasad x ϖ r)).Normal where
  conj_mem h hh g := ⟨(mul_mem (mul_mem g.2 h.2) (inv_mem g.2)).1, fun v => by
    have h₁ : ((g.1 * h.1 * g.1⁻¹).toLinearMap - 1) v =
        g.1 ((h.1.toLinearMap - 1) (g.1.symm v)) := by simp
    have h₂ (w) : x (g.1.symm w) = x w := by conv_rhs => rw [← g.2.1]; simp
    change x (((g.1 * h.1 * g.1⁻¹).toLinearMap - 1) v) ≤ _
    rw [h₁, ← h₂, g.1.symm_apply_apply, ← h₂ v]
    exact hh.2 _⟩

end Norms

end Science.Buildings
