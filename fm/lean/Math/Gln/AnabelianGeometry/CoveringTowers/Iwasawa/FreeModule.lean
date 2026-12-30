import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Free

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open IsFree Module

def PadicModule (_p : ℕ) (T : Type) : Type := Additive T

variable {p : ℕ} {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] {ι : Type} [DecidableEq ι] [Finite ι] {x : ι → T}

namespace PadicModule

instance instAddCommGroup : AddCommGroup (PadicModule p T) := inferInstanceAs (AddCommGroup (Additive T))

instance instTopologicalSpace : TopologicalSpace (PadicModule p T) := inferInstanceAs (TopologicalSpace T)

variable (p) in
def of : T ≃ₜ PadicModule p T := .refl T

@[simp] theorem of_one : of p (1 : T) = 0 := rfl

@[simp] theorem of_mul (s t : T) : of p (s * t) = of p s + of p t := rfl

@[simp] theorem of_inv (t : T) : of p t⁻¹ = -of p t := rfl

@[simp] theorem of_div (s t : T) : of p (s / t) = of p s - of p t := rfl

@[simp] theorem of_pow (t : T) (n : ℕ) : of p (t ^ n) = n • of p t := rfl

@[simp] theorem of_zpow (t : T) (n : ℤ) : of p (t ^ n) = n • of p t := rfl

@[simp] theorem of_eq_zero {t : T} : of p t = 0 ↔ t = 1 := Iff.rfl

@[simp] theorem of_symm_zero : (of p).symm 0 = (1 : T) := rfl

@[simp]
theorem of_symm_add (v w : PadicModule p T) : (of p).symm (v + w) = (of p).symm v * (of p).symm w := rfl

variable [Fact p.Prime] [IsFree p T] [IsFree p T']

instance instModulePadicInt : Module ℤ_[p] (PadicModule p T) where
  smul m v := of p (powerMap m ((of p).symm v))
  one_smul v := powerMap_one (p := p) (T := T) v
  mul_smul m n v := powerMap_mul (T := T) m n v
  smul_zero m := map_one (powerMap m : T →ₜ* T)
  smul_add m := map_mul (powerMap m : T →ₜ* T)
  add_smul m n v := powerMap_add (T := T) m n v
  zero_smul v := powerMap_zero (p := p) (T := T) v

@[simp] theorem of_powerMap (m : ℤ_[p]) (t : T) : of p (powerMap m t) = m • of p t := rfl

@[simp]
theorem of_symm_smul (m : ℤ_[p]) (v : PadicModule p T) :
    (of p).symm (m • v) = powerMap m ((of p).symm v) := rfl

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (PadicModule p T) :=
  have := isTopologicalGroup p T
  inferInstanceAs (IsTopologicalAddGroup (Additive T))

instance instContinuousSMulPadicInt : ContinuousSMul ℤ_[p] (PadicModule p T) :=
  ⟨continuous_powerMap (T := T) continuous_fst continuous_snd⟩

instance instCompactSpace : CompactSpace (PadicModule p T) := compactSpace p T

instance instT2Space : T2Space (PadicModule p T) := t2Space p T

instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (PadicModule p T) := totallyDisconnectedSpace p T

variable (p) in
def map (f : T →ₜ* T') : PadicModule p T →ₗ[ℤ_[p]] PadicModule p T' where
  toFun v := of p (f ((of p).symm v))
  map_add' := map_mul f
  map_smul' := map_powerMap f

@[simp] theorem map_of (f : T →ₜ* T') (t : T) : map p f (of p t) = of p (f t) := rfl

@[simp] theorem map_id : map p (.id T) = .id := rfl

end PadicModule

variable [Fact p.Prime]

namespace IsBasis

variable [IsFree p T]

def moduleBasis (hx : IsBasis p x) : Basis ι ℤ_[p] (PadicModule p T) :=
  .ofEquivFun { hx.equiv.toEquiv with
    map_add' := map_mul hx.equiv
    map_smul' := toAdd_map_powerMap (hx.equiv : T →ₜ* Multiplicative (ι → ℤ_[p])) }

@[simp]
theorem moduleBasis_repr (hx : IsBasis p x) (t : T) (i : ι) :
    hx.moduleBasis.repr (PadicModule.of p t) i = (hx.coord i t).toAdd := rfl

@[simp]
theorem moduleBasis_apply (hx : IsBasis p x) (i : ι) : hx.moduleBasis i = PadicModule.of p (x i) :=
  hx.moduleBasis.ext_elem fun j => by simp [Finsupp.single_apply, eq_comm]

end IsBasis

namespace PadicModule

variable [IsFree p T] [IsFree p T']

instance instFreePadicInt : Module.Free ℤ_[p] (PadicModule p T) := .of_basis (isBasis p T).moduleBasis

instance instFinitePadicInt : Module.Finite ℤ_[p] (PadicModule p T) := .of_basis (isBasis p T).moduleBasis

instance instIsModuleTopologyPadicInt : IsModuleTopology ℤ_[p] (PadicModule p T) :=
  .iso ⟨(isBasis p T).moduleBasis.equivFun.symm, LinearMap.continuous_on_pi _,
    (homeomorph p T).continuous⟩

end PadicModule

end MainClauses.AnabelianReciprocity.Tower
