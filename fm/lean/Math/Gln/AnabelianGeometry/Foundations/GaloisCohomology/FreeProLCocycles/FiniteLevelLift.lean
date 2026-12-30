import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.ApproximateCocycles
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G
namespace FiniteLevelCocycleLift

open ApproximateCocycles

variable {D : Type} [Group D]
  {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]

def modPowerRep (σ : Representation O D M) (l c : ℕ) : Representation O D (M ⧸ J O M l c) where
  toFun g := Submodule.mapQ _ _ (σ g) (Submodule.smul_top_le_comap_smul_top _ (σ g))
  map_one' := by
    apply Submodule.linearMap_qext
    ext m
    simp
  map_mul' g h := by
    apply Submodule.linearMap_qext
    ext m
    simp [Module.End.mul_apply]

theorem modPowerRep_mk (σ : Representation O D M) (l c : ℕ) (g : D) (m : M) :
    modPowerRep σ l c g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (σ g m) := rfl

def act (Gr : Type) [Group Gr] (A : Type) [AddCommGroup A] [Module O A]
    (ψ : Gr →* (Module.End O A)ˣ) : Gr →* MulAut (Multiplicative A) where
  toFun g :=
    { toFun := fun a => Multiplicative.ofAdd ((ψ g : Module.End O A) (Multiplicative.toAdd a))
      invFun := fun a =>
        Multiplicative.ofAdd ((((ψ g)⁻¹ : (Module.End O A)ˣ) : Module.End O A)
          (Multiplicative.toAdd a))
      left_inv := fun a => by
        show Multiplicative.ofAdd ((((ψ g)⁻¹ : (Module.End O A)ˣ) : Module.End O A)
          ((ψ g : Module.End O A) (Multiplicative.toAdd a))) = a
        rw [← Module.End.mul_apply, Units.inv_mul]
        rfl
      right_inv := fun a => by
        show Multiplicative.ofAdd (((ψ g : (Module.End O A)ˣ) : Module.End O A)
          ((((ψ g)⁻¹ : (Module.End O A)ˣ) : Module.End O A) (Multiplicative.toAdd a))) = a
        rw [← Module.End.mul_apply, Units.mul_inv]
        rfl
      map_mul' := fun a b => by
        simp only [toAdd_mul, map_add, ofAdd_add] }
  map_one' := by
    ext a
    simp
  map_mul' g h := by
    ext a
    simp [Module.End.mul_apply]

theorem act_apply (Gr : Type) [Group Gr] (A : Type) [AddCommGroup A] [Module O A]
    (ψ : Gr →* (Module.End O A)ˣ) (g : Gr) (a : Multiplicative A) :
    Multiplicative.toAdd (act Gr A ψ g a) = (ψ g : Module.End O A) (Multiplicative.toAdd a) := rfl

variable [TopologicalSpace D] [IsTopologicalGroup D]

theorem level (l : ℕ) [Fact l.Prime] (hPL : CgProL l D) {d : ℕ} {x : Fin d → D}
    (hx : CgFreeOn l x) (σ : Representation O D M) (c : ℕ) [Finite (M ⧸ J O M l c)]
    (hσ : ∃ U : Subgroup D, IsOpen (U : Set D) ∧ ∀ u ∈ U, ∀ v, σ u v - v ∈ J O M l c)
    (f : Fin d → M) :
    ∃ y : D → M, (∀ g h, y (g * h) - y g - σ g (y h) ∈ J O M l c) ∧
      (∃ U : Subgroup D, IsOpen (U : Set D) ∧ ∀ u ∈ U, y u ∈ J O M l c) ∧
      ∀ i, y (x i) - f i ∈ J O M l c := by
  classical
  let A := M ⧸ J O M l c
  let ψ : D →* (Module.End O A)ˣ := (modPowerRep σ l c).asGroupHom
  obtain ⟨U, hU, hUσ⟩ := hσ
  have hker : U ≤ ψ.ker := by
    intro u hu
    rw [MonoidHom.mem_ker]
    apply Units.ext
    show modPowerRep σ l c u = 1
    apply Submodule.linearMap_qext
    ext m
    show Submodule.Quotient.mk (σ u m) = Submodule.Quotient.mk m
    exact (Submodule.Quotient.eq _).mpr (hUσ u hu m)
  have hKo : IsOpen (ψ.ker : Set D) := Subgroup.isOpen_mono hker hU
  obtain ⟨a, ha⟩ := hPL ψ.ker inferInstance hKo
  have hcard : Nat.card ψ.range = l ^ a := by
    rw [← ha, Subgroup.index]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv).symm
  have : Finite ψ.range := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  have hGp : IsPGroup l ψ.range := IsPGroup.of_card hcard
  let P := Multiplicative A ⋊[act ψ.range A ψ.range.subtype] ψ.range
  have : Finite P := Finite.of_injective (fun p : P => (p.left, p.right))
    (fun p q h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hN : ∀ n : Multiplicative A, n ^ (l ^ c) = 1 := by
    intro n
    induction n using Multiplicative.rec with
    | ofAdd b =>
      rw [← ofAdd_nsmul]
      induction b using Submodule.Quotient.induction_on with
      | H m =>
        rw [← Submodule.Quotient.mk_smul, ← Nat.cast_smul_eq_nsmul O, Nat.cast_pow]
        rw [(Submodule.Quotient.mk_eq_zero _).mpr (pow_smul_mem l c m)]
        rfl
  have hPp : IsPGroup l P := by
    intro p
    obtain ⟨k, hk⟩ := hGp p.right
    refine ⟨k + c, ?_⟩
    have hr : (p ^ (l ^ k)).right = 1 := by
      rw [← SemidirectProduct.rightHom_eq_right, map_pow, SemidirectProduct.rightHom_eq_right, hk]
    have hq : p ^ (l ^ k) = SemidirectProduct.inl (p ^ (l ^ k)).left :=
      SemidirectProduct.ext rfl (by rw [hr]; rfl)
    rw [pow_add, pow_mul, hq, ← map_pow, hN, map_one]
  let f' : Fin d → P := fun i =>
    ⟨Multiplicative.ofAdd (Submodule.Quotient.mk (f i)), ψ.rangeRestrict (x i)⟩
  obtain ⟨φ, hφo, hφx⟩ := hx.2 P hPp f'
  have hE : ∀ g, (φ g).right = ψ.rangeRestrict g := by
    intro g
    let E : Subgroup D := (SemidirectProduct.rightHom.comp φ).eqLocus ψ.rangeRestrict
    have hle : φ.ker ⊓ ψ.ker ≤ E := by
      intro u hu
      show SemidirectProduct.rightHom (φ u) = ψ.rangeRestrict u
      rw [(MonoidHom.mem_ker).mp hu.1, map_one]
      have : u ∈ ψ.rangeRestrict.ker := by rw [MonoidHom.ker_rangeRestrict]; exact hu.2
      exact ((MonoidHom.mem_ker).mp this).symm
    exact top_of_open hx.1 E (Subgroup.isOpen_mono hle (hφo.inter hKo))
      (fun i => by
        show SemidirectProduct.rightHom (φ (x i)) = ψ.rangeRestrict (x i)
        rw [hφx]; rfl) g
  choose y hy using fun g => Submodule.Quotient.mk_surjective (J O M l c)
    (Multiplicative.toAdd (φ g).left)
  refine ⟨y, ?_, ⟨φ.ker, hφo, ?_⟩, ?_⟩
  · intro g h
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub,
      ← modPowerRep_mk, hy, hy, hy, map_mul, SemidirectProduct.mul_left, toAdd_mul, act_apply, hE g]
    show _ + (ψ g : Module.End O A) _ - _ - _ = 0
    rw [Representation.asGroupHom_apply]
    abel
  · intro u hu
    rw [← Submodule.Quotient.mk_eq_zero, hy, (MonoidHom.mem_ker).mp hu]
    rfl
  · intro i
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hy, hφx, sub_eq_zero]
    rfl

end FiniteLevelCocycleLift
end G
end PadicSections
