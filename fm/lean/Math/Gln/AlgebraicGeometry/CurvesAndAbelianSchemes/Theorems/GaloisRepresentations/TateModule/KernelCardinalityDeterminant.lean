import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Determinant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.EllipticCurve.TateModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.LinearAlgebra.Determinants.PadicCokernelCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.BasisOfTorsionCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_TateModule_natCard_primaryComponent_ker_eq_pow_valuation_det
set_option autoImplicit false

namespace TateModuleKernelCard

open TateModule Submodule

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] {r : ℕ}
variable (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
variable (α : M →+ M)

include hcard in

theorem finite_torsionBy_of_card (n : ℕ) : Finite (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) :=
  Nat.finite_of_card_ne_zero (by
    rw [hcard n]; exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

omit [Fact p.Prime] in

theorem α_mem_torsionBy {n : ℕ} {m : M} (hm : m ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) :
    α m ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ) := by
  rw [mem_torsionBy_iff] at hm ⊢
  rw [← α.map_zsmul, hm, map_zero]

def αRes (n : ℕ) : torsionBy ℤ M ((p ^ n : ℕ) : ℤ) →+ torsionBy ℤ M ((p ^ n : ℕ) : ℤ) where
  toFun x := ⟨α (x : M), α_mem_torsionBy α x.2⟩
  map_zero' := Subtype.ext (by show α (0 : M) = 0; exact map_zero α)
  map_add' x y := Subtype.ext (by show α ((x : M) + (y : M)) = α (x : M) + α (y : M)
                                  exact map_add α (x : M) (y : M))

theorem proj_rep_apply (n : ℕ) (x : TateModule p M) :
    proj p M n (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap x) = α (proj p M n x) := by
  rfl

theorem natCard_ker_eq_natCard_coker {G : Type*} [AddCommGroup G] [Finite G] (β : G →+ G) :
    Nat.card β.ker = Nat.card (G ⧸ β.range) := by
  have h1 : Nat.card β.ker * Nat.card β.range = Nat.card G := by
    rw [mul_comm, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange β).toEquiv,
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup β.ker]
  have h2 : Nat.card (G ⧸ β.range) * Nat.card β.range = Nat.card G :=
    (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup β.range).symm
  have hr : Nat.card (β.range : AddSubgroup G) ≠ 0 := Nat.card_pos.ne'
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr) (h1.trans h2.symm)

noncomputable def primePowEnd (n : ℕ) : Module.End ℤ_[p] (TateModule p M) :=
  ((p : ℤ_[p]) ^ n) • (1 : Module.End ℤ_[p] (TateModule p M))

theorem range_primePowEnd_eq (n : ℕ) :
    LinearMap.range (primePowEnd (p := p) (M := M) n) =
      (IsLocalRing.maximalIdeal ℤ_[p] ^ n) • (⊤ : Submodule ℤ_[p] (TateModule p M)) := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul]
  ext x
  simp only [primePowEnd, LinearMap.mem_range, LinearMap.smul_apply, Module.End.one_apply,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]

theorem det_primePowEnd_eq (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M)) (n : ℕ) :
    LinearMap.det (primePowEnd (p := p) (M := M) n) = (p : ℤ_[p]) ^ (n * r) := by
  haveI : Module.Free ℤ_[p] (TateModule p M) := Module.Free.of_basis b
  haveI : Module.Finite ℤ_[p] (TateModule p M) := Module.Finite.of_basis b
  rw [primePowEnd, LinearMap.det_smul, show (1 : Module.End ℤ_[p] (TateModule p M)) = LinearMap.id from rfl,
    LinearMap.det_id, mul_one, Module.finrank_eq_card_basis b, Fintype.card_fin, ← pow_mul]

theorem det_primePowEnd_ne_zero (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M)) (n : ℕ) :
    LinearMap.det (primePowEnd (p := p) (M := M) n) ≠ 0 := by
  rw [det_primePowEnd_eq b]
  exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem natCard_tateModule_quotient_maximalIdeal_pow (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M)) (n : ℕ) :
    Nat.card (TateModule p M ⧸
      ((IsLocalRing.maximalIdeal ℤ_[p] ^ n) • (⊤ : Submodule ℤ_[p] (TateModule p M))))
      = (p ^ n) ^ r := by
  haveI : Module.Free ℤ_[p] (TateModule p M) := Module.Free.of_basis b
  haveI : Module.Finite ℤ_[p] (TateModule p M) := Module.Finite.of_basis b
  rw [← range_primePowEnd_eq,
    PadicInt.natCard_quotient_range_eq_pow_valuation_det p _ (det_primePowEnd_ne_zero b n),
    det_primePowEnd_eq b, PadicInt.valuation_pow, PadicInt.valuation_p, mul_one, ← pow_mul,
    mul_comm n r, pow_mul]

include hcard in

theorem range_proj_eq_torsionBy (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M)) (n : ℕ) :
    (proj p M n).range = (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)).toAddSubgroup := by

  haveI hFinLev := finite_torsionBy_of_card hcard (p := p) (M := M) n
  have hker : (proj p M n).ker =
      ((IsLocalRing.maximalIdeal ℤ_[p] ^ n) •
        (⊤ : Submodule ℤ_[p] (TateModule p M))).toAddSubgroup := by
    ext x; rw [AddMonoidHom.mem_ker, proj_eq_zero_iff]; rfl
  have hcard_range : Nat.card (proj p M n).range = (p ^ n) ^ r := by
    have e := (QuotientAddGroup.quotientKerEquivRange (proj p M n)).toEquiv
    rw [← Nat.card_congr e, hker]
    have e2 : (TateModule p M ⧸ ((IsLocalRing.maximalIdeal ℤ_[p] ^ n) •
          (⊤ : Submodule ℤ_[p] (TateModule p M))).toAddSubgroup) ≃
        (TateModule p M ⧸ ((IsLocalRing.maximalIdeal ℤ_[p] ^ n) •
          (⊤ : Submodule ℤ_[p] (TateModule p M)))) :=
      (QuotientAddGroup.quotientAddEquivOfEq rfl).toEquiv
    rw [Nat.card_congr e2]
    exact natCard_tateModule_quotient_maximalIdeal_pow b n

  haveI hFinRange : Finite ((proj p M n).range) :=
    Nat.finite_of_card_ne_zero
      (hcard_range ▸ pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  refine (SetLike.coe_set_eq (p := (proj p M n).range)
    (q := (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)).toAddSubgroup)).mp ?_
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro x ⟨y, rfl⟩; exact proj_mem_torsionBy n y
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      show Nat.card ↑(((torsionBy ℤ M ((p ^ n : ℕ) : ℤ)).toAddSubgroup : AddSubgroup M) : Set M) =
        Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) from rfl,
      hcard n,
      show Nat.card ↑(((proj p M n).range : AddSubgroup M) : Set M) =
        Nat.card (proj p M n).range from rfl, hcard_range]

theorem pow_smul_mem_range
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M))
    (f : Module.End ℤ_[p] (TateModule p M)) (hf : LinearMap.det f ≠ 0) (x : TateModule p M) :
    ((p : ℤ_[p]) ^ (LinearMap.det f).valuation) • x ∈ LinearMap.range f := by
  haveI : Module.Free ℤ_[p] (TateModule p M) := Module.Free.of_basis b
  haveI : Module.Finite ℤ_[p] (TateModule p M) := Module.Finite.of_basis b
  have hK2 : Nat.card (TateModule p M ⧸ LinearMap.range f) = p ^ (LinearMap.det f).valuation :=
    PadicInt.natCard_quotient_range_eq_pow_valuation_det p f hf
  haveI hFin : Finite (TateModule p M ⧸ LinearMap.range f) :=
    Nat.finite_of_card_ne_zero (by rw [hK2]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  haveI := Fintype.ofFinite (TateModule p M ⧸ LinearMap.range f)
  have hLag : Nat.card (TateModule p M ⧸ LinearMap.range f) •
      ((LinearMap.range f).mkQ x : TateModule p M ⧸ LinearMap.range f) = 0 := by
    rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
  rw [hK2, ← map_nsmul] at hLag
  have hmem : (p ^ (LinearMap.det f).valuation : ℕ) • x ∈ LinearMap.range f :=
    (Submodule.Quotient.mk_eq_zero _).mp hLag
  have hcast : ((p : ℤ_[p]) ^ (LinearMap.det f).valuation) • x =
      ((p ^ (LinearMap.det f).valuation : ℕ) : ℤ_[p]) • x := by push_cast; ring_nf
  rw [hcast, Nat.cast_smul_eq_nsmul]
  exact hmem

def projTors (n : ℕ) : TateModule p M →+ torsionBy ℤ M ((p ^ n : ℕ) : ℤ) where
  toFun x := ⟨proj p M n x, proj_mem_torsionBy n x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

omit [Fact p.Prime] in
theorem projTors_coe (n : ℕ) (x : TateModule p M) : (projTors n x : M) = proj p M n x := rfl

include hcard in
theorem projTors_surjective (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M)) (n : ℕ) :
    Function.Surjective (projTors (p := p) (M := M) n) := by
  intro ⟨m, hm⟩
  have := (range_proj_eq_torsionBy hcard b n).ge hm
  obtain ⟨x, hx⟩ := this
  exact ⟨x, Subtype.ext hx⟩

theorem αRes_projTors (n : ℕ) (x : TateModule p M) :
    αRes α n (projTors n x) =
      projTors n (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap x) :=
  Subtype.ext (proj_rep_apply α n x).symm

theorem prime_pow_smul_mem_range
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M))
    (f : Module.End ℤ_[p] (TateModule p M)) (hf : LinearMap.det f ≠ 0) (n : ℕ)
    (hn : (LinearMap.det f).valuation ≤ n) (x : TateModule p M) :
    ((p : ℤ_[p]) ^ n) • x ∈ LinearMap.range f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, mul_smul]
  exact pow_smul_mem_range b f hf _

include hcard in

theorem natCard_quotient_αRes_range_eq
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M))
    (hdet : LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap) ≠ 0)
    (n : ℕ)
    (hn : (LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).valuation ≤ n) :
    Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ) ⧸ (αRes α n).range) =
      p ^ (LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).valuation := by
  haveI : Module.Free ℤ_[p] (TateModule p M) := Module.Free.of_basis b
  haveI : Module.Finite ℤ_[p] (TateModule p M) := Module.Finite.of_basis b
  have key : ∀ {T A : Type} [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup A]
      (g : T →ₗ[ℤ_[p]] T) (q : T →+ A) (a : A →+ A), Function.Surjective q →
      (∀ z, a (q z) = q (g z)) → (∀ x, q x = 0 → x ∈ LinearMap.range g) →
      Nat.card (A ⧸ a.range) = Nat.card (T ⧸ LinearMap.range g) := by
    intro T A _ _ _ g q a hq hc hk
    have hs : Function.Surjective ((QuotientAddGroup.mk' a.range).comp q) :=
      (QuotientAddGroup.mk'_surjective _).comp hq
    have hker : ((QuotientAddGroup.mk' a.range).comp q).ker =
        (LinearMap.range g).toAddSubgroup := by
      ext x
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨z, rfl⟩ := hq y
        have h0 : x - g z ∈ LinearMap.range g := hk _ (by rw [map_sub, ← hc, hy, sub_self])
        have h1 := (LinearMap.range g).add_mem h0 (LinearMap.mem_range_self g z)
        rwa [sub_add_cancel] at h1
      · rintro ⟨z, rfl⟩
        exact ⟨q z, hc z⟩
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hs).toEquiv, hker]
    rfl
  have key2 : ∀ {T : Type} [AddCommGroup T] [Module ℤ_[p] T] (x : T),
      x ∈ (IsLocalRing.maximalIdeal ℤ_[p] ^ n • ⊤ : Submodule ℤ_[p] T) →
      ∃ w : T, (p : ℤ_[p]) ^ n • w = x := by
    intro T _ _ x hx
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul] at hx
    obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact ⟨w, hw⟩
  have main : ∀ f : Module.End ℤ_[p] (TateModule p M),
      (∀ z, αRes (p := p) α n (projTors n z) = projTors n (f z)) → LinearMap.det f ≠ 0 →
      (LinearMap.det f).valuation ≤ n →
      Nat.card (torsionBy ℤ M ((p ^ n : ℕ) : ℤ) ⧸ (αRes α n).range) =
        p ^ (LinearMap.det f).valuation := by
    intro f hc hd hv
    have hk : ∀ x : TateModule p M, projTors (p := p) (M := M) n x = 0 →
        x ∈ LinearMap.range f := by
      intro x hx
      have h0 := congrArg Subtype.val hx
      have hx' : proj p M n x = 0 := h0
      rw [proj_eq_zero_iff] at hx'
      obtain ⟨w, hw⟩ := key2 x hx'
      rw [← hw]
      exact prime_pow_smul_mem_range b f hd n hv w
    have h1 := key (T := TateModule p M) f (projTors (p := p) (M := M) n) (αRes (p := p) α n)
      (projTors_surjective hcard b n) hc hk
    exact h1.trans (PadicInt.natCard_quotient_range_eq_pow_valuation_det p f hd)
  exact main _ (αRes_projTors α n) hdet hn

omit [Fact p.Prime] in

theorem mem_primaryComponent_ker_iff (x : α.ker) :
    x ∈ AddCommGroup.primaryComponent α.ker p ↔
      ∃ n : ℕ, (x : M) ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ) := by
  rw [AddCommGroup.mem_primaryComponent]
  refine ⟨fun ⟨k, hk⟩ => ⟨k, ?_⟩, fun ⟨n, hn⟩ => ⟨n, ?_⟩⟩
  · rw [mem_torsionBy_iff]
    have : ((p ^ k : ℕ) • x : α.ker) = 0 := hk
    calc ((p ^ k : ℕ) : ℤ) • (x : M) = ((p ^ k : ℕ) • x : α.ker) := by
          rw [natCast_zsmul]; rfl
      _ = 0 := by rw [this]; rfl
  · rw [mem_torsionBy_iff] at hn
    ext
    show (p ^ n : ℕ) • (x : M) = 0
    rw [← natCast_zsmul]
    exact_mod_cast hn

omit [Fact p.Prime] in

theorem torsionBy_mono {m n : ℕ} (hmn : m ≤ n) :
    torsionBy ℤ M ((p ^ m : ℕ) : ℤ) ≤ torsionBy ℤ M ((p ^ n : ℕ) : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  intro x hx
  rw [mem_torsionBy_iff] at hx ⊢
  rw [pow_add, Nat.cast_mul, mul_comm, mul_smul, hx, smul_zero]

def kerResLift {m n : ℕ} (hmn : m ≤ n) :
    (αRes (p := p) α m).ker → (αRes (p := p) α n).ker :=
  fun x => ⟨⟨(x : M), torsionBy_mono (p := p) hmn (x : torsionBy ℤ M ((p ^ m : ℕ) : ℤ)).2⟩,
    by
      rw [AddMonoidHom.mem_ker]
      ext
      have hx0 : α (x : M) = 0 := congrArg Subtype.val x.2
      exact hx0⟩

omit [Fact p.Prime] in
theorem kerResLift_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (kerResLift (p := p) α hmn) := fun x y h => by
  rcases x with ⟨⟨xv, _⟩, _⟩; rcases y with ⟨⟨yv, _⟩, _⟩
  simpa [kerResLift, Subtype.ext_iff] using h

include hcard in

theorem natCard_ker_αRes_eq
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M))
    (hdet : LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap) ≠ 0)
    (n : ℕ)
    (hn : (LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).valuation ≤ n) :
    Nat.card (αRes (p := p) α n).ker =
      p ^ (LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).valuation := by
  haveI := finite_torsionBy_of_card hcard (p := p) (M := M) n
  rw [natCard_ker_eq_natCard_coker (αRes (p := p) α n)]
  exact natCard_quotient_αRes_range_eq hcard α b hdet n hn

include hcard in

theorem primComp_mem_torsionBy_v
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M))
    (hdet : LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap) ≠ 0)
    (x : α.ker) (hx : x ∈ AddCommGroup.primaryComponent α.ker p) :
    (x : M) ∈ torsionBy ℤ M
      ((p ^ (LinearMap.det (TateModule.rep p M (Module.End ℤ M)
        α.toIntLinearMap)).valuation : ℕ) : ℤ) := by
  set v := (LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).valuation
  obtain ⟨k, hk⟩ := (mem_primaryComponent_ker_iff α x).mp hx
  let n := max k v
  have hxn : (x : M) ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ) :=
    torsionBy_mono (p := p) (le_max_left k v) hk

  let xn : (αRes (p := p) α n).ker := ⟨⟨(x : M), hxn⟩, by
    rw [AddMonoidHom.mem_ker]; ext
    exact (AddMonoidHom.mem_ker.mp x.2 : α (x : M) = 0)⟩
  haveI hFinN := finite_torsionBy_of_card hcard (p := p) (M := M) n
  haveI hFinV := finite_torsionBy_of_card hcard (p := p) (M := M) v
  haveI : Finite (αRes (p := p) α n).ker := Subtype.finite
  haveI : Finite (αRes (p := p) α v).ker := Subtype.finite

  have hcardV := natCard_ker_αRes_eq hcard α b hdet v le_rfl
  have hcardN := natCard_ker_αRes_eq hcard α b hdet n (le_max_right _ _)
  have hbij : Function.Bijective (kerResLift (p := p) α (le_max_right k v : v ≤ n)) :=
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨kerResLift_injective α _, by rw [hcardV, hcardN]⟩
  obtain ⟨y, hy⟩ := hbij.surjective xn
  have hyM : (y : M) = (x : M) := Subtype.ext_iff.mp (Subtype.ext_iff.mp hy)
  rw [← hyM]
  exact (y : torsionBy ℤ M ((p ^ v : ℕ) : ℤ)).2

include hcard in

theorem natCard_primaryComponent_eq
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M))
    (hdet : LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap) ≠ 0) :
    Nat.card (AddCommGroup.primaryComponent α.ker p) =
      p ^ (LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).valuation := by
  set v := (LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).valuation
    with hvdef
  haveI hFinV := finite_torsionBy_of_card hcard (p := p) (M := M) v
  haveI : Finite (αRes (p := p) α v).ker := Subtype.finite

  let toKer : AddCommGroup.primaryComponent α.ker p → (αRes (p := p) α v).ker := fun x =>
    ⟨⟨((x : α.ker) : M), primComp_mem_torsionBy_v hcard α b hdet x x.2⟩,
      by rw [AddMonoidHom.mem_ker]; ext
         exact (AddMonoidHom.mem_ker.mp (x : α.ker).2 : α ((x : α.ker) : M) = 0)⟩
  let fromKer : (αRes (p := p) α v).ker → AddCommGroup.primaryComponent α.ker p := fun y =>
    ⟨⟨(y : M), by
        rw [AddMonoidHom.mem_ker]
        have hy0 : αRes (p := p) α v (y : torsionBy ℤ M ((p ^ v : ℕ) : ℤ)) = 0 := y.2
        exact congrArg Subtype.val hy0⟩,
      (mem_primaryComponent_ker_iff α _).mpr
        ⟨v, (y : torsionBy ℤ M ((p ^ v : ℕ) : ℤ)).2⟩⟩
  have hLI : Function.LeftInverse fromKer toKer := fun x => by
    rcases x with ⟨⟨xv, _⟩, _⟩; rfl
  have hRI : Function.RightInverse fromKer toKer := fun y => by
    rcases y with ⟨⟨yv, _⟩, _⟩; rfl
  rw [Nat.card_eq_of_bijective toKer ⟨hLI.injective, hRI.surjective⟩]
  exact natCard_ker_αRes_eq hcard α b hdet v le_rfl

end TateModuleKernelCard

open TateModuleKernelCard in
theorem solution (p : ℕ) [Fact p.Prime] {M : Type}
    [AddCommGroup M] (r : ℕ) (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    (α : M →+ M) (hdet : LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap) ≠ 0) :
    Nat.card (AddCommGroup.primaryComponent α.ker p) =
      p ^ (LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).valuation := by
  obtain ⟨b⟩ := TateModule.nonempty_basis_of_card_torsionBy p r hcard
  exact natCard_primaryComponent_eq hcard α b hdet

end S_TateModule_natCard_primaryComponent_ker_eq_pow_valuation_det
end FermatProofs
end
section
set_option autoImplicit false

theorem TateModule.natCard_primaryComponent_ker_eq_pow_valuation_det (p : ℕ) [Fact p.Prime] {M : Type}
    [AddCommGroup M] (r : ℕ) (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    (α : M →+ M) (hdet : LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap) ≠ 0) :
    Nat.card (AddCommGroup.primaryComponent α.ker p) =
      p ^ (LinearMap.det (TateModule.rep p M (Module.End ℤ M) α.toIntLinearMap)).valuation := by p2m_exact_reverting @_root_.FermatProofs.S_TateModule_natCard_primaryComponent_ker_eq_pow_valuation_det.solution
end
