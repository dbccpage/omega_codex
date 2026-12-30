import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.SmoothRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.ParabolicSubgroups

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ}

namespace Level
variable (e : Level v)
theorem mem_sub {g : GLv v n} : g ∈ e.sub n ↔ g ∈ e.grp n := Iff.rfl
theorem level_le_maximalCompact : e.sub n ≤ RamanujanSelberg.KO v n := fun _ h => h.1
theorem compact (n : ℕ) : IsCompact (e.sub n : Set (GLv v n)) := e.isCompact n
theorem compact_inf {A : Subgroup (GLv v n)} (h : IsClosed (A : Set (GLv v n))) : IsCompact ((e.sub n ⊓ A : Subgroup (GLv v n)) : Set (GLv v n)) := (e.isCompact n).inter_right h
theorem mem_nhds (n : ℕ) : e.grp n ∈ 𝓝 (1 : GLv v n) := (e.isOpen n).mem_nhds e.one_mem
variable {e} in
theorem conj_iff {o κ : GLv v n} (ho : o ∈ RamanujanSelberg.KO v n) : κ ∈ e.grp n ↔ o * κ * o⁻¹ ∈ e.grp n :=
  ⟨Pairs.Kl_conj ho, fun h => by simpa [mul_assoc, grp] using Pairs.Kl_conj ((RamanujanSelberg.KO v n).inv_mem ho) h⟩
variable {e} in
theorem norm_det {κ : GLv v n} (h : κ ∈ e.grp n) : ‖κ.val.det‖ = 1 := (Pairs.mem_integralGL_iff_norm_det_eq_one.1 h.1).2
variable (v) in
theorem nonempty : Nonempty (Level v) := (exists_lt one_pos).nonempty
theorem exists_le_finite {S : Set (Level v)} (h : S.Finite) : ∃ d : Level v, ∀ e ∈ S, ‖d.1‖ ≤ ‖e.1‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact (nonempty v).elim fun d => ⟨d, by simp⟩
  · exact (S.exists_min_image (‖·.1‖) h hS).imp fun _ a => a.2
theorem exists_grp_subset {U : Set (GLv v n)} (h : U ∈ 𝓝 1) : ∃ e : Level v, e.grp n ⊆ U := have ⟨_, a, b⟩ := exists_subset h; (exists_lt a).imp b
theorem exists_le_subset {U : Set (GLv v n)} (h : U ∈ 𝓝 1) : ∃ d : Level v, ‖d.1‖ ≤ ‖e.1‖ ∧ d.grp n ⊆ U :=
  have ⟨e', a⟩ := exists_grp_subset h; have ⟨d, b, c⟩ := e.exists_le e'; ⟨d, b, (mono c).trans a⟩
theorem exists_conj (y : GLv v n) : ∃ d : Level v, ‖d.1‖ ≤ ‖e.1‖ ∧ ∀ κ ∈ d.grp n, y⁻¹ * κ * y ∈ e.grp n :=
  e.exists_le_subset ((by fun_prop : Continuous fun κ : GLv v n => y⁻¹ * κ * y).tendsto' 1 1 (by simp) (e.mem_nhds n))
end Level

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GLv v n) V} {σ : Representation ℂ (GLv v n) W}
theorem smoothVector_iff {x : V} : SmoothVector ρ x ↔ ∃ e : Level v, Fixed ρ (e.grp n) x :=
  ⟨fun h => Level.exists_grp_subset (U := {g | ρ g x = x}) (IsOpen.mem_nhds h (by simp)), fun ⟨e, h⟩ => isOpen_stab (mem_of_superset (e.mem_nhds n) h)⟩
theorem smooth_iff_level : Smooth ρ ↔ ∀ x, ∃ e : Level v, Fixed ρ (e.grp n) x := forall_congr' fun _ => smoothVector_iff
theorem smooth_dual_iff {l : Module.Dual ℂ V} : SmoothVector ρ.dual l ↔ ∃ e : Level v, ∀ κ ∈ e.grp n, ∀ x, l (ρ κ x) = l x :=
  smoothVector_iff.trans (exists_congr fun e => fixed_dual (C := e.sub n))
theorem isAdmissible_iff : IsAdmissible ρ ↔ Smooth ρ ∧ ∀ e : Level v, FiniteDimensional ℂ (fixedBy ρ (e.grp n)) := and_congr_right fun _ =>
  ⟨fun h e => (fixedBy ρ (e.grp n)).span_eq ▸ h (e.opn n), fun h U => have ⟨e, a⟩ := Level.exists_grp_subset U.mem_nhds_one; have := h e
    Submodule.finiteDimensional_of_le (S₂ := fixedBy ρ (e.grp n)) (Submodule.span_le.2 fun _ hx g hg => hx g (a hg))⟩
theorem admissible_of_injective (h : IsAdmissible σ) (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (hi : Function.Injective f) : IsAdmissible ρ :=
  isAdmissible_iff.2 ⟨Smooth.of_injective h.1 f hf hi, fun e => have := (isAdmissible_iff.1 h).2 e
    .of_injective (f.restrict (q := fixedBy σ (e.grp n)) fun _ hx => Fixed.map hx f hf) fun _ _ c => Subtype.ext (hi (congrArg Subtype.val c))⟩
theorem admissible_of_surjective (h : IsAdmissible ρ) (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (hs : Function.Surjective f) : IsAdmissible σ :=
  isAdmissible_iff.2 ⟨Smooth.of_surjective h.1 f hf hs, fun e => by
    have := (isAdmissible_iff.1 h).2 e
    rw [← e.coe_sub, ← map_fixedBy h.1 (e.compact n) f hf hs, e.coe_sub]; infer_instance⟩
end

namespace Adm
variable (π : Adm v n) {σ : Adm v n} (e : Level v) {x : π.V}
theorem smooth : Smooth π.ρ := π.adm.1
theorem exists_level (x : π.V) : ∃ e : Level v, Fixed π.ρ (e.grp n) x := smooth_iff_level.1 π.smooth x
theorem exists_level_le {S : Set π.V} (h : S.Finite) : ∃ d : Level v, ‖d.1‖ ≤ ‖e.1‖ ∧ ∀ x ∈ S, Fixed π.ρ (d.grp n) x :=
  have ⟨U, a⟩ := π.smooth.exists_open h; have ⟨d, b, c⟩ := e.exists_le_subset U.mem_nhds_one; ⟨d, b, fun x hx => (a x hx).mono c⟩
theorem exists_level_finite {S : Set π.V} (h : S.Finite) : ∃ d : Level v, ∀ x ∈ S, Fixed π.ρ (d.grp n) x := (Level.nonempty v).elim fun e => (π.exists_level_le e h).imp fun _ a => a.2
def fixed : Submodule ℂ π.V := fixedBy π.ρ (e.grp n)
@[simp] theorem mem_fixed : x ∈ π.fixed e ↔ Fixed π.ρ (e.grp n) x := Iff.rfl
instance finite_fixed : FiniteDimensional ℂ (π.fixed e) := (isAdmissible_iff.1 π.adm).2 e
variable {e} in
theorem fixed_mono {e' : Level v} (h : ‖e'.1‖ ≤ ‖e.1‖) : π.fixed e ≤ π.fixed e' := fun _ a => Fixed.mono a (Level.mono h)
variable {π e} in
theorem move_mem_fixed {o : GLv v n} (ho : o ∈ KO v n) (h : Fixed π.ρ (e.grp n) x) : Fixed π.ρ (e.grp n) (π.ρ o x) := h.move fun _ a => by simpa [Level.grp] using Pairs.Kl_conj ((KO v n).inv_mem ho) a
abbrev mean (C : Subgroup (GLv v n)) : Module.End ℂ π.V := LocalBijection.mean π.ρ C
abbrev avg : Module.End ℂ π.V := LocalBijection.mean π.ρ (e.sub n)
theorem avg_apply (x : π.V) : π.avg e x = orbitMean π.ρ (e.grp n) x := mean_apply π.smooth (e.compact n) x
theorem avg_fixed (x : π.V) : Fixed π.ρ (e.grp n) (π.avg e x) := mean_fixed π.smooth (e.compact n) x
theorem avg_of_fixed (h : Fixed π.ρ (e.grp n) x) : π.avg e x = x := mean_of_fixed π.smooth (e.compact n) h
theorem avg_avg (x : π.V) : π.avg e (π.avg e x) = π.avg e x := mean_mean π.smooth (e.compact n) x
theorem avg_move {κ : GLv v n} (h : κ ∈ e.grp n) (x : π.V) : π.avg e (π.ρ κ x) = π.avg e x := mean_move π.smooth (e.compact n) h x
theorem range_avg : LinearMap.range (π.avg e) = π.fixed e := range_mean π.smooth (e.compact n)
theorem apply_avg {J : Type} [AddCommGroup J] [Module ℂ J] (ℓ : π.V →ₗ[ℂ] J) (h : ∀ κ ∈ e.grp n, ℓ (π.ρ κ x) = ℓ x) : ℓ (π.avg e x) = ℓ x := apply_mean π.smooth (e.compact n) ℓ h
theorem avg_mem {S : Subrepresentation π.ρ} (h : x ∈ S.toSubmodule) : π.avg e x ∈ S.toSubmodule := mean_mem_sub π.smooth (e.compact n) h
theorem map_avg (f : π.V →ₗ[ℂ] σ.V) (h : ∀ κ ∈ e.grp n, ∀ x, f (π.ρ κ x) = σ.ρ κ (f x)) (x : π.V) : f (π.avg e x) = σ.avg e (f x) := map_mean π.smooth (e.compact n) σ.smooth f h x
theorem move_avg {o : GLv v n} (ho : o ∈ KO v n) (x : π.V) : π.ρ o (π.avg e x) = π.avg e (π.ρ o x) := mean_conj π.smooth (e.compact n) (e.compact n) (fun _ => Level.conj_iff ho) x
theorem map_fixed (f : π.V →ₗ[ℂ] σ.V) (hf : ∀ g x, f (π.ρ g x) = σ.ρ g (f x)) (hs : Function.Surjective f) : (π.fixed e).map f = σ.fixed e := map_fixedBy π.smooth (e.compact n) f hf hs
def toFixed : π.V →ₗ[ℂ] π.fixed e := (π.avg e).codRestrict _ (π.avg_fixed e)
@[simp] theorem coe_toFixed (x : π.V) : (π.toFixed e x : π.V) = π.avg e x := rfl
theorem toFixed_coe (x : π.fixed e) : π.toFixed e x = x := Subtype.ext (π.avg_of_fixed e x.2)
theorem toFixed_move {κ : GLv v n} (h : κ ∈ e.grp n) (x : π.V) : π.toFixed e (π.ρ κ x) = π.toFixed e x := Subtype.ext (π.avg_move e h x)

theorem smooth_comp_avg (l : Module.Dual ℂ π.V) : SmoothVector π.ρ.dual (l ∘ₗ π.avg e) := smooth_dual_iff.2 ⟨e, fun _ h x => congrArg l (π.avg_move e h x)⟩
theorem exists_functional (h : Fixed π.ρ (e.grp n) x) (hx : x ≠ 0) : ∃ l : Module.Dual ℂ π.V, l x = 1 ∧ ∀ κ ∈ e.grp n, ∀ y, l (π.ρ κ y) = l y :=
  LocalBijection.exists_functional π.smooth (e.compact n) h hx
theorem exists_smooth_functional (hx : x ≠ 0) : ∃ l : Module.Dual ℂ π.V, SmoothVector π.ρ.dual l ∧ l x = 1 :=
  have ⟨e, h⟩ := π.exists_level x; have ⟨l, a, b⟩ := π.exists_functional e h hx; ⟨l, smooth_dual_iff.2 ⟨e, b⟩, a⟩
theorem mem_coeffs {c : GLv v n → ℂ} : c ∈ coeffs π.ρ ↔ ∃ (e : Level v) (x : π.V) (l : Module.Dual ℂ π.V), Fixed π.ρ (e.grp n) x ∧ (∀ κ ∈ e.grp n, ∀ y, l (π.ρ κ y) = l y) ∧ c = π.coef l x :=
  ⟨fun ⟨x, l, a, b⟩ => have ⟨e, h⟩ := smooth_dual_iff.1 a; have ⟨d, i, j⟩ := π.exists_level_le e (Set.finite_singleton x); ⟨d, x, l, j x rfl, fun κ c => h κ (Level.mono i c), b⟩,
    fun ⟨e, x, l, _, a, b⟩ => ⟨x, l, smooth_dual_iff.2 ⟨e, a⟩, b⟩⟩
theorem coef_comb (l : Module.Dual ℂ π.V) (ν : GLv v n →₀ ℂ) (x : π.V) : π.coef l (comb π.ρ ν x) = WhittakerRays.act ν (π.coef l x) := LocalBijection.coef_comb l ν x
theorem coef_move (l : Module.Dual ℂ π.V) (y : GLv v n) (x : π.V) : π.coef l (π.ρ y x) = fun g => π.coef l x (g * y) := funext fun g => congrArg l (rep_mul g y x).symm
def matrixCoefficientLinearMap (l : Module.Dual ℂ π.V) : π.V →ₗ[ℂ] (GLv v n → ℂ) := LinearMap.pi fun g => l ∘ₗ π.ρ g
@[simp] theorem matrixCoefficientLinearMap_apply (l : Module.Dual ℂ π.V) (x : π.V) : π.matrixCoefficientLinearMap l x = π.coef l x := rfl

section
variable (L : Place v) (k : ℕ)
def HeckeLinearMap₂ : Module.End ℂ π.V := half v n k • (π.avg e * π.ρ (blockScalarDiagonal k L.ϖ))
theorem T_eq (x : π.V) : π.T L k e x = half v n k • π.avg e (π.ρ (blockScalarDiagonal k L.ϖ) x) := by rw [T, avg_apply]
@[simp] theorem heckeLinearMap_apply₂ (x : π.V) : π.HeckeLinearMap₂ e L k x = π.T L k e x := (π.T_eq e L k x).symm
theorem T_fixed (x : π.V) : Fixed π.ρ (e.grp n) (π.T L k e x) := π.T_eq e L k x ▸ (π.fixed e).smul_mem _ (π.avg_fixed e _)
theorem T_mem {S : Subrepresentation π.ρ} (h : x ∈ S.toSubmodule) : π.T L k e x ∈ S.toSubmodule := π.T_eq e L k x ▸ S.toSubmodule.smul_mem _ (π.avg_mem e (S.apply_mem_toSubmodule _ h))
theorem map_T (f : π.V →ₗ[ℂ] σ.V) (h : ∀ g x, f (π.ρ g x) = σ.ρ g (f x)) (x : π.V) : f (π.T L k e x) = σ.T L k e (f x) := by rw [T_eq, T_eq, map_smul, π.map_avg e f fun κ _ => h κ, h]
def HeckeOnFixed : Module.End ℂ (π.fixed e) := (π.HeckeLinearMap₂ e L k).restrict fun x _ => π.heckeLinearMap_apply₂ e L k x ▸ π.T_fixed e L k x
@[simp] theorem coe_heckeOnFixed (x : π.fixed e) : (π.HeckeOnFixed e L k x : π.V) = π.T L k e x := π.heckeLinearMap_apply₂ e L k x
variable {π e L k} {c : ℂ}
theorem Eigenvector.fixed (h : π.Eigenvector L k c e x) : Fixed π.ρ (e.grp n) x := ((π.fixed e).smul_mem_iff h.1).1 (h.2.2 ▸ π.T_fixed e L k x)
theorem Eigenvector.map (h : π.Eigenvector L k c e x) (f : π.V →ₗ[ℂ] σ.V) (hf : ∀ g x, f (π.ρ g x) = σ.ρ g (f x)) (hx : f x ≠ 0) : σ.Eigenvector L k c e (f x) :=
  ⟨h.1, hx, by rw [← π.map_T e L k f hf, h.2.2, map_smul]⟩
theorem Exponent.of_injective (h : π.Exponent L k c) (f : π.V →ₗ[ℂ] σ.V) (hf : ∀ g x, f (π.ρ g x) = σ.ρ g (f x)) (hi : Function.Injective f) : σ.Exponent L k c :=
  have ⟨a, e, x, b⟩ := h; ⟨a, e, f x, b.map f hf ((map_ne_zero_iff f hi).2 b.2.1)⟩
theorem exists_eigenvector_iff : (∃ x, π.Eigenvector L k c e x) ↔ c ≠ 0 ∧ (π.HeckeOnFixed e L k).HasEigenvalue c :=
  ⟨fun ⟨x, h⟩ => ⟨h.1, Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨x, h.fixed⟩) ⟨Module.End.mem_eigenspace_iff.2 (Subtype.ext ((coe_heckeOnFixed ..).trans h.2.2)), fun c => h.2.1 (congrArg Subtype.val c)⟩⟩,
    fun ⟨a, b⟩ => have ⟨x, h⟩ := b.exists_hasEigenvector; ⟨x, a, fun c => h.2 (Subtype.ext c), (coe_heckeOnFixed ..).symm.trans (congrArg Subtype.val h.apply_eq_smul)⟩⟩
end
end Adm

end GeneralLinearForms.LocalBijection
