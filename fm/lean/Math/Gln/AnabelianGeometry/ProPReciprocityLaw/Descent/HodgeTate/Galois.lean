import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.HodgeTate.Theory
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.HodgeTate.Generic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.HodgeTate.Eigenforms
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.HodgeTate.Weights
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Specialization

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Filter Topology Submodule Module Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism

variable {p : ℕ} [Fact p.Prime] {F E B : Type} {P : ProfiniteGrp.{0}} [Field F] [Field E] [Algebra F E]
  [MulSemiringAction P E] [NormedCommRing B] [MulSemiringAction P B]

namespace EquivariantTheory
variable {k C : Type} [NormedField k] [IsAlgClosed k] [CharZero k] [NontriviallyNormedField C] [NormedAlgebra k C]
  [NormedAlgebra ℚ_[p] C] [Algebra k F] [IsFunctionField k F] [Algebra k E] [IsScalarTower k F E] [NormedAlgebra C B]
  [Algebra k B] [IsScalarTower k C B] {X : Cover p k F E P} (T : EquivariantTheory C B X)

theorem map_mem_span {ι : Type} {b : ι → E} {y : E} (h : y ∈ span k (Set.range b)) : T.j y ∈ span C (Set.range (T.j ∘ b)) :=
  span_le_restrictScalars k C _ (Set.range_comp T.j b ▸ apply_mem_span_image_of_mem_span T.j.toLinearMap h)

variable [SMulCommClass P C B]

theorem exists_basis (M : OpenNormalSubgroup P) : ∃ b : Fin (genus k (X.level M)) → E, LinearIndependent C (T.j ∘ b) ∧
    ratios T.toTower M.toSubgroup = span C (Set.range (T.j ∘ b)) := by
  have := IsParameter.of_transcendental (X.pencil_level M).transcendental
  have : FiniteDimensional k (polar k (algebraMap F (X.level M) X.t)) := by rw [polar_eq_sections]; infer_instance
  let b := finBasisOfFinrankEq k _ (X.pencil_level M).finrank_polar
  let φ := ((X.level M).val.restrictScalars k).toLinearMap ∘ₗ (polar k (algebraMap F (X.level M) X.t)).subtype
  refine ⟨φ ∘ b, T.linearIndependent (b.linearIndependent.map_injOn φ (Subtype.val_injective.comp Subtype.val_injective).injOn),
    le_antisymm (fun w ⟨β, h⟩ => span_le.2 ?_ (T.mem_forms h))
      (span_le.2 (Set.range_subset_iff.2 fun i => T.surjective M _ ⟨_, (b i).2, rfl⟩))⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact T.map_mem_span (Set.range_comp φ b ▸ apply_mem_span_image_of_mem_span φ (b.mem_span ⟨y, hy⟩))

theorem exists_period {M : OpenNormalSubgroup P} {β : P → C} {w : B} (h : HasRatio T.α₀ M.toSubgroup β w) (w0 : w ≠ 0) :
    ∃ x : C, x ≠ 0 ∧ ∃ s : Finset E, ∀ {σ : k ≃+* k} {α τ} {a : ℤ_[p]} {c : C}, Lifts σ α s → IsExtension σ τ a →
      (∀ γ ∈ M, τ (β γ) = c * β (α γ)) → τ x = padic C a * c * x := by
  classical
  obtain ⟨b, independent, eq⟩ := T.exists_basis M
  obtain ⟨x, rfl⟩ := (mem_span_range_iff_exists_fun C).1 (eq.le ⟨β, h⟩)
  obtain ⟨i, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero w0
  refine ⟨x i, left_ne_zero_of_smul ne, {algebraMap F E X.t, algebraMap F E (X.t / X.r)} ∪ .image b .univ,
    fun {σ α τ a c} lifts ext hβ => Fintype.linearIndependent_iffₛ.1 independent (τ ∘ x) (padic C a * c * x ·) ?_ i⟩
  simpa [Finset.smul_sum, mul_smul] using
    T.equivariant (y := b) h (h.smul c) lifts (by simp) (by simp) ext fun γ hγ _ => (hβ γ hγ).symm

variable [SMulCommClass P k E]

theorem hasManyForms [IsReduced B] (hg : 2 < genus k (X.level (whole P))) : HasManyForms T.toTower where
  finite M := (T.exists_basis M).elim fun _ h => h.2 ▸ .span_of_finite C (Set.finite_range _)
  two_lt := by
    obtain ⟨b, independent, eq⟩ := T.exists_basis (whole P)
    rwa [show ratios T.toTower ⊤ = _ from eq, finrank_span_eq_card independent, Fintype.card_fin]
  eq_zero := by
    rintro M a b ⟨_, ha⟩ ⟨_, hb⟩ b0 h
    by_cases! e : ∃ c : C, c • b = a
    · obtain ⟨c, hc⟩ := e
      exact eq_zero_of_pow_eq_zero (n := 2) (by rw [sq]; nth_rw 2 [← hc]; rw [mul_smul_comm, h, smul_zero])
    obtain ⟨G, y, hG, mem, y0, y1⟩ := exists_specialization (P := P) T.j_smul T.linearIndependent (b := ![b, a])
      (Fin.forall_fin_two.2 ⟨T.mem_span hb, T.mem_span ha⟩) (i₀ := 0) (i₁ := 1) ((LinearIndependent.pair_iff' b0).2 e)
    exact (mul_ne_zero (by simpa using y1 0) y0 (hG.1 (y := y 1 * y 0) (by simpa [h] using mul_mem (mem 1) (mem 0)))).elim

theorem exists_kernel [IsGalois F E] {ψ : P →* kˣ} (hψ : IsOpen (ψ.ker : Set P)) {n : ℕ} (hn : genus k F < n)
    {β : Fin n → P → C} (hβ : ∀ i, IsCharacter ψ.ker (β i))
    (eigen : ∀ i g, ∀ γ ∈ ψ.ker, β i (g * γ * g⁻¹) = (ψ g : k) • β i γ) :
    ∃ c : Fin n → C, (∃ i, c i ≠ 0) ∧ HasRatio T.α₀ ψ.ker (∑ i, c i • β i) (0 : B) := by
  let M : OpenNormalSubgroup P := ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩
  have := ψ.ker.quotient_finite_of_isOpen hψ
  have := Fintype.ofFinite (P ⧸ ψ.ker)
  have := charZero_of_injective_algebraMap (algebraMap k C).injective
  obtain ⟨m, hm, b, hb⟩ := exists_eigenforms_le X.pencil (fun γ : Gal(E/F) => ψ (X.galois γ)⁻¹)
    (Nat.pos_of_ne_zero ψ.ker.index_ne_zero_of_finite) fun γ => by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, MonoidHom.mem_ker.1 (ψ.ker.pow_index_mem _), Units.val_one]
  choose w _ _ hw using fun i => T.exists_ratio M _ (hβ i)
  let π : End C B := ∑ a : P ⧸ ψ.ker, algebraMap k C (ψ a.out) • DistribSMul.toLinearMap C B a.out
  have mem i : w i ∈ span C (Set.range (T.j ∘ b)) := by
    have act (g : P) : g • w i = algebraMap k C (ψ g⁻¹) • w i := HasRatio.unique (M := M)
      (((hw i).conj T.isCharacter g).congr fun γ hγ => by simpa [Algebra.smul_def] using eigen i g⁻¹ γ hγ) (T.tate M) ((hw i).smul _)
    rw [← smul_mem_iff _ (Nat.cast_ne_zero (R := C).2 (Fintype.card_ne_zero (α := P ⧸ ψ.ker))),
      show (Fintype.card (P ⧸ ψ.ker) : C) • w i = π (w i) by simp [π, act, Nat.cast_smul_eq_nsmul, -algebraMap_smul]]
    refine span_le.2 ?_ (apply_mem_span_image_of_mem_span π (T.mem_forms (hw i)))
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [show π (T.j y) = T.j (∑ a : P ⧸ ψ.ker, (ψ a.out : k) • a.out • y) by simp [π, T.j_smul]]
    refine T.map_mem_span (hb _ (sum_mem fun a _ => smul_mem _ _ ?_) fun γ => ?_)
    · simpa [X.smul_algebraMap] using (map_mem_polar_iff (MulSemiringAction.toAlgHom k E a.out)).2 (X.forms_subset M hy)
    obtain ⟨y, -, rfl⟩ := hy
    rw [← sum_twist ψ (· • y.1) fun a γ hγ => by rw [mul_smul, X.mem_level.1 y.2 γ hγ], ← X.galois_smul, Finset.smul_sum]
    simp only [inv_inv, mul_smul, smul_comm (X.galois γ) (_ : k)]
  have := FiniteDimensional.span_of_finite C (Set.finite_range (T.j ∘ b))
  obtain ⟨c, zero, ne⟩ := (Fintype.not_linearIndependent_iff (R := C) (v := w)).1 fun h => by
    have := (finrank_span_eq_card h).ge.trans <|
      (finrank_mono (span_le.2 (Set.range_subset_iff.2 mem))).trans (finrank_range_le_card (T.j ∘ b))
    simp only [Fintype.card_fin] at this
    omega
  exact ⟨c, ne, zero ▸ .sum _ hw c⟩

end EquivariantTheory

open AnabelianReciprocityLaw.DeRham

theorem isExtension_act (g : LocalGroup p) : IsExtension g.toRingEquiv ⟨act g, act_algebraMap g⟩
    (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv : ℤ_[p]) :=
  ⟨AddMonoidHomClass.isometry_of_norm (act g) (norm_act g), act_coe g, fun _ ζ h => cyclotomicCharacter.spec p g.toRingEquiv ζ h⟩

variable [Algebra (PadicAlgCl p) F] [IsFunctionField (PadicAlgCl p) F] [Algebra (PadicAlgCl p) E]
  [IsScalarTower (PadicAlgCl p) F E]

variable (E) in
structure IsLocalAction (Φ : LocalGroup p → MulAut P) : Prop where
  small (M : OpenNormalSubgroup P) : ∀ᶠ g in 𝓝 1, ∀ γ, γ⁻¹ * Φ g γ ∈ M.toSubgroup
  lifts (s : Finset E) : ∀ᶠ g : LocalGroup p in 𝓝 1, ∃ α : P ≃ₜ* P, ⇑α = Φ g ∧ Lifts g.toRingEquiv α s

namespace EquivariantTheory
variable [NormedAlgebra ℂ_[p] B] [Algebra (PadicAlgCl p) B] [IsScalarTower (PadicAlgCl p) ℂ_[p] B] [SMulCommClass P ℂ_[p] B]
  {X : Cover p (PadicAlgCl p) F E P} (T : EquivariantTheory ℂ_[p] B X) {Φ : LocalGroup p → MulAut P}
  (hΦ : IsLocalAction E Φ) (M : OpenNormalSubgroup P) {β : P → ℂ_[p]}
include hΦ

theorem hasPeriod {c} (h : IsSemiInvariant Φ M.toSubgroup c β) (ne : ¬ HasRatio T.α₀ M.toSubgroup β (0 : B)) :
    HasPeriod fun g => cyclotomicValue g * c g := by
  obtain ⟨w, -, -, hw⟩ := T.exists_ratio M β h.1
  obtain ⟨x, x0, s, hx⟩ := T.exists_period hw fun e => ne (e ▸ hw)
  exact ⟨x, x0, ((hΦ.2 s).and h.2).mono fun g ⟨⟨α, e, lifts⟩, h⟩ => hx lifts (isExtension_act g) (e ▸ h)⟩

theorem hasRatio_zero_iff : HasRatio T.α₀ M.toSubgroup β (0 : B) ↔ β ∈ weightZero Φ M.toSubgroup := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, mem, eq⟩ := T.kernel_le h
    refine mem_weightZero_congr (hΦ.1 M) (span_mono ?_ mem) eq
    rintro b ⟨hb, s, hs⟩
    refine ⟨hb, ((hΦ.2 s).and (eventually_mem_iff (hΦ.1 M))).mono fun g ⟨⟨α, e, lifts⟩, iff⟩ γ hγ => ?_⟩
    rw [Pi.one_apply, one_mul, ← e]
    exact (hs _ α lifts _ (isExtension_act g).1 (isExtension_act g).2 γ hγ (e ▸ (iff γ).1 hγ)).symm
  induction h using span_induction with
  | mem b hb => exact by_contra fun ne => not_hasPeriod (by simpa using T.hasPeriod hΦ M hb ne)
  | zero => exact .zero
  | add _ _ _ _ a b => simpa using a.add b
  | smul c _ _ a => simpa using a.smul c

include T in
theorem hasWeights : HasWeights Φ M.toSubgroup :=
  ⟨hΦ.1 M, fun h ne => T.hasPeriod hΦ M h (mt (T.hasRatio_zero_iff hΦ M).1 ne)⟩

end EquivariantTheory
end MainClauses.AnabelianReciprocity.ProP.Descent
