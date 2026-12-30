import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.Precomplete
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.ApproximateCocycles

namespace PadicSections
namespace G
namespace AdicFiniteModuleBasics

open ApproximateCocycles

variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra ℤ_[l] O]
  [Module.Finite ℤ_[l] O]

omit [IsDomain O] [Module.Finite ℤ_[l] O] in
theorem algebraMap_p : algebraMap ℤ_[l] O (l : ℤ_[l]) = (l : O) := map_natCast _ _

theorem not_isUnit : ¬ IsUnit (l : O) := by
  intro hu
  have hle : (⊤ : Submodule ℤ_[l] O) ≤ (IsLocalRing.maximalIdeal ℤ_[l]) • ⊤ := by
    intro o _
    obtain ⟨u, hu'⟩ := hu
    have e : o = (l : ℤ_[l]) • ((↑u⁻¹ : O) * o) := by
      rw [Algebra.smul_def, algebraMap_p, ← hu', ← mul_assoc, Units.mul_inv, one_mul]
    rw [e]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal ℤ_[l])
    (⊤ : Submodule ℤ_[l] O) (Module.Finite.fg_top) hle
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  have : (1 : O) ∈ (⊥ : Submodule ℤ_[l] O) := hbot ▸ Submodule.mem_top
  exact one_ne_zero ((Submodule.mem_bot ℤ_[l]).mp this)

theorem span_ne_top : Ideal.span {(l : O)} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  exact not_isUnit l O

variable (M : Type) [AddCommGroup M] [Module O M]

theorem hausdorff [IsNoetherianRing O] [Module.Finite O M] [Module.Free O M] :
    IsHausdorff (Ideal.span {(l : O)}) M :=
  IsHausdorff.of_isTorsionFree _ M (span_ne_top l O)

theorem precomplete [Module.Finite O M] : IsPrecomplete (Ideal.span {(l : O)}) M := by
  let _ : Module ℤ_[l] M := Module.compHom M (algebraMap ℤ_[l] O)
  have : IsScalarTower ℤ_[l] O M := ⟨fun a b m => by
    show (a • b) • m = algebraMap ℤ_[l] O a • (b • m)
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite ℤ_[l] M := Module.Finite.trans O M
  have h := isPrecomplete_of_finite₂ (IsLocalRing.maximalIdeal ℤ_[l]) M
  rw [← IsPrecomplete.map_algebraMap_iff (S := O)] at h
  rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, algebraMap_p] at h

theorem finite_quot [Module.Finite O M] (c : ℕ) : Finite (M ⧸ J O M l c) := by
  let _ : Module ℤ_[l] M := Module.compHom M (algebraMap ℤ_[l] O)
  have : IsScalarTower ℤ_[l] O M := ⟨fun a b m => by
    show (a • b) • m = algebraMap ℤ_[l] O a • (b • m)
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite ℤ_[l] M := Module.Finite.trans O M
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[l]) (M := M)
  refine Finite.of_surjective (fun t : Fin n → ZMod (l ^ c) =>
    Submodule.Quotient.mk (p := J O M l c) (∑ i, (t i).val • s i)) ?_
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    have hm : m ∈ Submodule.span ℤ_[l] (Set.range s) := hs ▸ Submodule.mem_top
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).mp hm
    refine ⟨fun i => PadicInt.toZModPow c (a i), ?_⟩
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hk : ((PadicInt.toZModPow c (a i)).val : ℤ_[l]) - a i ∈
        RingHom.ker (PadicInt.toZModPow (p := l) c) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
    obtain ⟨b, hb⟩ := hk
    have e : (PadicInt.toZModPow c (a i)).val • s i - a i • s i =
        (((PadicInt.toZModPow c (a i)).val : ℤ_[l]) - a i) • s i := by
      rw [sub_smul, Nat.cast_smul_eq_nsmul]
    rw [e, hb]
    show (algebraMap ℤ_[l] O ((l : ℤ_[l]) ^ c * b)) • s i ∈ _
    rw [map_mul, map_pow, algebraMap_p, mul_smul]
    exact pow_smul_mem l c _

omit [Fact l.Prime] [IsDomain O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] in
theorem mem_J (c : ℕ) (m : M) : m ∈ J O M l c ↔ ∃ y : M, (l : O) ^ c • y = m := by
  rw [J, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

omit [Fact l.Prime] [IsDomain O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] in
theorem dual_small [Module.Free O M] (c : ℕ) (g : M →ₗ[O] M) (hg : ∀ v, g v - v ∈ J O M l c)
    (f : Module.Dual O M) : f.comp g - f ∈ J O (Module.Dual O M) l c := by
  let b := Module.Free.chooseBasis O M
  choose w hw using fun j => (mem_J l O M c _).mp (hg (b j))
  refine (mem_J l O _ c _).mpr ⟨b.constr O (fun j => f (w j)), b.ext fun j => ?_⟩
  simp only [LinearMap.smul_apply, Module.Basis.constr_basis, LinearMap.sub_apply,
    LinearMap.comp_apply, smul_eq_mul]
  rw [← map_sub, ← hw j, map_smul, smul_eq_mul]

end AdicFiniteModuleBasics
end G
end PadicSections
