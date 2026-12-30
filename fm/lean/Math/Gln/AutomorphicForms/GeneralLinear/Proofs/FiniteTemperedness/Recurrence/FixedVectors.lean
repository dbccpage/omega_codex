import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Recurrence.AveragingOperator
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem burnside {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (R : Subalgebra ℂ (Module.End ℂ E)) (h : ∀ x : E, x ≠ 0 → ∀ y, ∃ r ∈ R, r x = y) (f : Module.End ℂ E) : f ∈ R := by
  rcases subsingleton_or_nontrivial E with h0 | h0
  · rw [Subsingleton.elim f 0]; exact zero_mem _
  have : IsSimpleModule R E := isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨h0, fun x hx y => by
    obtain ⟨r, hr, e⟩ := h x hx y
    exact ⟨⟨r, hr⟩, e⟩⟩
  let F : Module.End (Module.End R E) E :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun g x => by
        obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ (A := R) (V := E)).2 g
        simp }
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := E)
  obtain ⟨r, hr⟩ := jacobson_density F s
  have : f = r.1 := LinearMap.ext_on hs fun x hx => hr x hx
  rw [this]; exact r.2

theorem exists_monic_natDegree_eq_aeval_eq_zero₂ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (f : Module.End ℂ E) {D : ℕ} (h : Module.finrank ℂ E ≤ D) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = D ∧ aeval f p = 0 := by
  refine ⟨X ^ (D - Module.finrank ℂ E) * f.charpoly, (monic_X_pow _).mul f.charpoly_monic, ?_, by rw [map_mul, f.aeval_self_charpoly, mul_zero]⟩
  rw [(monic_X_pow _).natDegree_mul f.charpoly_monic, natDegree_X_pow, f.charpoly_natDegree]; omega

section
variable {L : Type} [Group L] (K : Subgroup L)
def FixedVectorSubmodule {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : L →* Module.End ℂ V) : Submodule ℂ V where
  carrier := {x | ∀ y ∈ K, ρ y x = x}
  add_mem' := fun h h' y hy => by rw [map_add, h y hy, h' y hy]
  zero_mem' := fun y _ => map_zero _
  smul_mem' := fun c x h y hy => by rw [map_smul, h y hy]

structure Pts where
  ι : L → Type
  fin : ∀ g, Fintype (ι g)
  ne : ∀ g, Nonempty (ι g)
  pt : ∀ g, ι g → L
  mem : ∀ g c, pt g c ∈ K

def Pts.mean {K : Subgroup L} (P : Pts K) {V : Type} [AddCommGroup V] [Module ℂ V] (g : L) (f : L → V) : V :=
  (@Fintype.card _ (P.fin g) : ℂ)⁻¹ • ∑ c ∈ @Finset.univ _ (P.fin g), f (P.pt g c * g)

theorem Pts.mean_const {K : Subgroup L} (P : Pts K) {V : Type} [AddCommGroup V] [Module ℂ V] (g : L) (f : L → V) (x : V) (h : ∀ y ∈ K, f (y * g) = x) : P.mean g f = x := by
  let := P.fin g
  have := P.ne g
  unfold Pts.mean
  rw [Finset.sum_congr rfl fun c _ => h _ (P.mem g c)]
  exact FiniteTemperedness_rec.mean_const x

structure IsFixedVectorProjection₂ {K : Subgroup L} (P : Pts K) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : L →* Module.End ℂ V) (e : Module.End ℂ V) : Prop where
  eq : ∀ g, ∀ x ∈ FixedVectorSubmodule K ρ, e (ρ g x) = P.mean g fun y => ρ y x
  fx : ∀ g, ∀ x ∈ FixedVectorSubmodule K ρ, e (ρ g x) ∈ FixedVectorSubmodule K ρ
  lf : ∀ y ∈ K, ∀ g, ∀ x ∈ FixedVectorSubmodule K ρ, e (ρ (y * g) x) = e (ρ g x)
  id : ∀ x ∈ FixedVectorSubmodule K ρ, e x = x

theorem hecke (hK : ∀ g : L, ∃ N : Subgroup K, N.FiniteIndex ∧ ∀ y ∈ N, g⁻¹ * y * g ∈ K) :
    ∃ P : Pts K, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : L →* Module.End ℂ V), ∃ e, IsFixedVectorProjection₂ P ρ e := by
  choose N hN hN' using hK
  let P : Pts K := ⟨fun g => K ⧸ (N g).normalCore, fun g => have := hN g; Fintype.ofFinite _, fun g => inferInstance, fun g c => (c.out : K), fun g c => c.out.2⟩
  refine ⟨P, fun V _ _ ρ => ?_⟩
  obtain ⟨e, he⟩ := exists_e (ρ.comp K.subtype)
  have fx : ∀ g, ∀ x ∈ FixedVectorSubmodule K ρ, ∀ y ∈ (N g).normalCore, (ρ.comp K.subtype) y (ρ g x) = ρ g x := fun g x hx y hy => by
    have := hx _ (hN' g y ((N g).normalCore_le hy))
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul]
    simp [mul_assoc]
  let F : ∀ g, Fintype (K ⧸ (N g).normalCore) := P.fin
  refine ⟨e, fun g x hx => ?_, fun g x hx y hy => ?_, fun y hy g x hx => ?_, fun x hx => ?_⟩
  · rw [he _ _ (fx g x hx), quotientAverage_apply]
    simp [Pts.mean, P]
  · rw [he _ _ (fx g x hx)]
    exact apply_quotientAverage (ρ.comp K.subtype) (fx g x hx) ⟨y, hy⟩
  · rw [he _ _ (fx g x hx), ← quotientAverage_apply_rep (ρ.comp K.subtype) (fx g x hx) ⟨y, hy⟩, map_mul, Module.End.mul_apply]
    refine he _ _ fun z hz => ?_
    have := fx g x hx _ (Subgroup.Normal.conj_mem' inferInstance z hz ⟨y, hy⟩)
    conv_rhs => rw [← this]
    simp [← Module.End.mul_apply, ← map_mul, mul_assoc]
  · rw [he (N 1).normalCore x fun y _ => hx y y.2]
    exact quotientAverage_eq_self_of_fixed _ _ fun y => hx y y.2

variable {K} {P : Pts K} {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : L →* Module.End ℂ V} {e : Module.End ℂ V}

theorem IsFixedVectorProjection₂.lr (H : IsFixedVectorProjection₂ P ρ e) {y y' : L} (hy : y ∈ K) (hy' : y' ∈ K) (g : L) {x : V} (hx : x ∈ FixedVectorSubmodule K ρ) : e (ρ (y * g * y') x) = e (ρ g x) := by
  rw [map_mul, Module.End.mul_apply, hx y' hy', H.lf y hy g x hx]

theorem IsFixedVectorProjection₂.mul (H : IsFixedVectorProjection₂ P ρ e) (g g' : L) {x : V} (hx : x ∈ FixedVectorSubmodule K ρ) : e (ρ g (e (ρ g' x))) = P.mean g' fun y => e (ρ (g * y) x) := by
  rw [H.eq g' x hx]
  simp only [Pts.mean, map_smul, map_sum, map_mul, Module.End.mul_apply]

theorem IsFixedVectorProjection₂.mul' (H : IsFixedVectorProjection₂ P ρ e) {g g' : L} (h : ∀ y ∈ K, ∃ a ∈ K, ∃ b ∈ K, g * y * g' = a * (g * g') * b) {x : V} (hx : x ∈ FixedVectorSubmodule K ρ) : e (ρ g (e (ρ g' x))) = e (ρ (g * g') x) := by
  rw [H.mul g g' hx]
  refine P.mean_const _ _ _ fun y hy => ?_
  obtain ⟨a, ha, b, hb, e'⟩ := h y hy
  rw [← mul_assoc, e', H.lr ha hb _ hx]
end

end GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
