import Gln.AnabelianGeometry.CoveringTowers.Statement

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Lefschetz

open Function MonoidAlgebra

variable (p : ℕ) [Fact p.Prime] {Δ : Type} [Group Δ]

section Cocycles

variable {H : Type} [Group H] [TopologicalSpace H] {φ : H →* Δ}

variable (φ) in
def cocycles : Submodule (PadicAlgCl p) (H → (PadicAlgCl p)[Δ]) where
  carrier := {c | (∀ δ, Continuous fun x => (c x).coeff δ) ∧
    ∀ x y, c (x * y) = c x + single (φ x) 1 * c y}
  zero_mem' := ⟨fun _ => continuous_const (y := 0), by simp⟩
  add_mem' h h' := ⟨fun δ => (h.1 δ).add (h'.1 δ), fun x y => by
    simp only [Pi.add_apply, h.2, h'.2, mul_add]; abel⟩
  smul_mem' a _ h := ⟨fun δ => (h.1 δ).const_smul a, fun x y => by simp [h.2]⟩

variable {p} in
theorem coeff_cocycle_mul (c : cocycles p φ) (x y : H) (δ : Δ) :
    (c.1 (x * y)).coeff δ = (c.1 x).coeff δ + (c.1 y).coeff ((φ x)⁻¹ * δ) := by
  simp [c.2.2]

variable {p} in
theorem coeff_cocycle_conj (c : cocycles p φ) (x : H) {n : H} (hn : φ n = 1) :
    (c.1 (x * n * x⁻¹)).coeff 1 = (c.1 n).coeff (φ x)⁻¹ := by
  have := coeff_cocycle_mul c (x * n * x⁻¹) x 1
  rw [inv_mul_cancel_right, coeff_cocycle_mul c x, add_comm] at this
  simpa [hn] using this.symm

def coboundary (hφ : IsLocallyConstant φ) : (PadicAlgCl p)[Δ] →ₗ[PadicAlgCl p] cocycles p φ where
  toFun m := ⟨fun x => single (φ x) 1 * m - m,
    fun δ => (hφ.comp fun γ => (single γ 1 * m - m : (PadicAlgCl p)[Δ]).coeff δ).continuous,
    fun x y => by simp [mul_sub, ← mul_assoc]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => by simp [mul_add, add_sub_add_comm])
  map_smul' _ _ := Subtype.ext (funext fun _ => by simp [smul_sub])

@[simp]
theorem coboundary_apply (hφ : IsLocallyConstant φ) (m : (PadicAlgCl p)[Δ]) (x : H) :
    (coboundary p hφ m).1 x = single (φ x) 1 * m - m := rfl

variable (Δ) in
def constants [Finite Δ] : PadicAlgCl p →ₗ[PadicAlgCl p] (PadicAlgCl p)[Δ] :=
  .toSpanSingleton _ _ (.ofCoeff (Finsupp.equivFunOnFinite.symm 1))

omit [Group Δ] in
@[simp]
theorem coeff_constants [Finite Δ] (a : PadicAlgCl p) (δ : Δ) : (constants p Δ a).coeff δ = a := by
  simp [constants]

theorem constants_injective [Finite Δ] : Injective (constants p Δ) := fun a b h => by
  simpa using congr(($h).coeff 1)

theorem exact_constants_coboundary [Finite Δ] (hφ : IsLocallyConstant φ) (hs : Surjective φ) :
    Exact (constants p Δ) (coboundary p hφ) := fun m => by
  refine ⟨fun h => ⟨m.coeff 1, ?_⟩, ?_⟩
  · ext δ
    obtain ⟨x, rfl⟩ := hs δ
    simpa [sub_eq_zero] using congr((($h).1 x).coeff (φ x))
  · rintro ⟨a, rfl⟩
    ext
    simp

end Cocycles

variable {E : Type} [Group E] [TopologicalSpace E] {P N : Subgroup E} {φ : P →* Δ}

variable (N φ) in
structure IsDeckGroup : Prop where
  isOpenIn : IsOpenIn N P
  surjective : Surjective φ
  eq_one_iff : ∀ x, φ x = 1 ↔ x.1 ∈ N

namespace IsDeckGroup

variable (h : IsDeckGroup N φ)
include h

theorem map_inclusion (n : N) : φ (Subgroup.inclusion h.isOpenIn.le n) = 1 := (h.eq_one_iff _).2 n.2

theorem isOpen_ker : IsOpen (φ.ker : Set P) :=
  (Subgroup.ext h.eq_one_iff : φ.ker = N.subgroupOf P) ▸ h.isOpenIn.isOpen

def shapiro : cocycles p φ →ₗ[PadicAlgCl p] firstCohomology p N where
  toFun c := ⟨fun n => (c.1 (Subgroup.inclusion h.isOpenIn.le n)).coeff 1,
    (c.2.1 1).comp (continuous_inclusion h.isOpenIn.le), fun x y => by
      simp [coeff_cocycle_mul, h.map_inclusion]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shapiro_apply (c : cocycles p φ) (n : N) :
    (h.shapiro p c).1 n = (c.1 (Subgroup.inclusion h.isOpenIn.le n)).coeff 1 := rfl

variable [IsTopologicalGroup E]

theorem isLocallyConstant : IsLocallyConstant φ :=
  (IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨_, h.isOpen_ker.preimage (f := (· * x⁻¹)) (by fun_prop), by simp, by simp [mul_inv_eq_one]⟩

variable [Finite Δ]

theorem exact_coboundary_shapiro : Exact (coboundary p h.isLocallyConstant) (h.shapiro p) := fun c => by
  refine ⟨fun hc => ?_, ?_⟩
  · choose t ht using h.surjective
    have key (x : P) : (c.1 (t (φ x))).coeff 1 = (c.1 x).coeff 1 := by
      have hn : φ (t (φ x) * x⁻¹) = 1 := by simp [ht]
      have h₀ : (c.1 (t (φ x) * x⁻¹)).coeff 1 = 0 := congr(($hc).1 ⟨_, (h.eq_one_iff _).1 hn⟩)
      simpa [h₀, hn] using coeff_cocycle_mul c (t (φ x) * x⁻¹) x 1
    refine ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm fun δ => (c.1 (t δ⁻¹)).coeff 1), ?_⟩
    ext x δ
    simpa [ht, coeff_cocycle_mul, sub_eq_iff_eq_add'] using key (t δ⁻¹ * x)
  · rintro ⟨m, rfl⟩
    ext n
    simp [shapiro_apply, h.map_inclusion]

theorem shapiro_surjective : Surjective (h.shapiro p) := fun f => by
  choose t ht using h.surjective
  let n (x : P) (δ : Δ) : N :=
    ⟨((t δ)⁻¹ * x * t ((φ x)⁻¹ * δ) : P), (h.eq_one_iff _).1 (by simp [ht, mul_assoc])⟩
  refine ⟨⟨fun x => .ofCoeff (Finsupp.equivFunOnFinite.symm fun δ => f.1 (n x δ)), fun δ => ?_,
    fun x y => ?_⟩, ?_⟩
  · exact f.2.1.comp (((continuous_const.mul continuous_id).mul
      (h.isLocallyConstant.comp fun γ => t (γ⁻¹ * δ)).continuous).subtype_val.subtype_mk _)
  · ext δ
    have : n (x * y) δ = n x δ * n y ((φ x)⁻¹ * δ) := Subtype.ext (by simp [n, mul_assoc])
    simp [this, f.2.2]
  · ext x
    let a : N := ⟨t 1, (h.eq_one_iff _).1 (ht 1)⟩
    have : a * n (Subgroup.inclusion h.isOpenIn.le x) 1 = x * a :=
      Subtype.ext (by simp [n, a, mul_assoc, h.map_inclusion])
    have := congrArg f.1 this
    rw [f.2.2, f.2.2, add_comm] at this
    exact add_right_cancel this

end IsDeckGroup

end MainClauses.AnabelianReciprocity.Tower.Lefschetz
