import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part13

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {O N : Subgroup Q}

variable (p) in
def valuesSpanFinite (N : Subgroup Q) : Prop := ∀ v : Q → ℂ_[p], IsZeroExtendedHom N v →
  ∃ W : Submodule ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] W ∧ ∀ y, v y ∈ W

theorem additive_form_comp_linearForm (fd : valuesSpanFinite p N) (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) {v : Q → ℂ_[p]} (h : IsZeroExtendedHom N v) :
    IsZeroExtendedHom N fun x => φ (v x) := by
  obtain ⟨W, _, hW⟩ := fd v h
  refine ⟨?_, fun x m => (congrArg φ (h.2.1 x m)).trans (map_zero φ),
    fun x m y o => (congrArg φ (h.2.2 x m y o)).trans (map_add φ _ _)⟩
  exact (φ ∘ₗ W.subtype).continuous_of_finiteDimensional.comp (h.1.subtype_mk hW)

theorem exists_eq_sum_linearForm_smul (fd : valuesSpanFinite p N) {v : Q → ℂ_[p]} (h : IsZeroExtendedHom N v) : ∃ (r : ℕ) (b : Fin r → ℂ_[p])
    (φ : Fin r → ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), ∀ x, v x = ∑ a, φ a (v x) • b a := by
  obtain ⟨W, _, hW⟩ := fd v h
  let bs := finBasis ℚ_[p] W
  choose φ hφ using fun a => LinearMap.exists_extend (bs.coord a)
  refine ⟨_, fun a => (bs a).1, φ, fun x => ?_⟩
  have := congrArg W.subtype (bs.sum_repr ⟨v x, hW x⟩)
  rw [map_sum] at this
  refine this.symm.trans (Finset.sum_congr rfl fun a _ => ?_)
  have e : φ a (v x) = bs.repr ⟨v x, hW x⟩ a := LinearMap.congr_fun (hφ a) ⟨v x, hW x⟩
  rw [map_smul, e]
  rfl

theorem j2_sep {w : ℂ_[p]} (h : ∀ φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], φ w = 0) : w = 0 :=
  (Module.forall_dual_apply_eq_zero_iff ℚ_[p] w).1 h

theorem j2_nf (fd : valuesSpanFinite p N) {δ : Q} {θ : ℂ_[p]} {a : ℕ} (hz : IsPrimitiveRoot (θ ^ a) p)
    (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) {f : Q → ℂ_[p]} (hf : f ∈ formEigenspace N δ θ) :
    IsNewForm N (δ ^ a) fun x => φ (f x) := by
  have h := additive_form_comp_linearForm fd φ hf.1
  refine ⟨h.1.continuousOn, h.2.1, h.2.2, fun x => ?_⟩
  rw [← map_sum]
  have : ∑ i ∈ Finset.range p, f ((δ ^ a) ^ i * x * ((δ ^ a) ^ i)⁻¹) =
      (∑ i ∈ Finset.range p, (θ ^ a) ^ i) * f x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, formEigenspace_apply_conj_pow hf]
  rw [this, hz.geom_sum_eq_zero (Fact.out : p.Prime).one_lt, zero_mul, map_zero]

def thetaPartOfRationalForm (δ : Q) (θ : ℂ_[p]) (n : ℕ) (g : Q → ℚ_[p]) : Q → ℂ_[p] := fun x =>
  (n : ℂ_[p])⁻¹ * ∑ i ∈ Finset.range n, θ⁻¹ ^ i * algebraMap ℚ_[p] ℂ_[p] (g (δ ^ i * x * (δ ^ i)⁻¹))

variable {ψ : O →* ℂ_[p]} {d : O} {θ : ℂ_[p]} {n : ℕ} (S : j2S O N ψ d θ n)
include S

theorem j2S.t0 : θ ≠ 0 := S.pr.ne_zero (by have := S.n1; omega)

theorem j2S.dn : (d : Q) ^ n ∈ N := (S.ke (d ^ n)).2 (by rw [map_pow, S.dd, S.pr.pow_eq_one])

theorem thetaPartOfRationalForm_mem_formEigenspace {z : Q} {g : Q → ℚ_[p]} (hg : IsNewForm N z g) : thetaPartOfRationalForm (d : Q) θ n g ∈ formEigenspace N (d : Q) θ := by
  have ho := hg.ho S.op
  refine ⟨⟨continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp (ho.1.comp
      ((continuous_const.mul continuous_id).mul continuous_const)))), fun x m => ?_,
    fun x m y o => ?_⟩, fun x => ?_⟩
  · simp only [thetaPartOfRationalForm]
    rw [Finset.sum_eq_zero fun i _ => by
      rw [ho.2.1 _ (mt (S.nm' (pow_mem d.2 i)).1 m), map_zero, mul_zero], mul_zero]
  · simp only [thetaPartOfRationalForm]
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [show (d : Q) ^ i * (x * y) * ((d : Q) ^ i)⁻¹ =
      ((d : Q) ^ i * x * ((d : Q) ^ i)⁻¹) * ((d : Q) ^ i * y * ((d : Q) ^ i)⁻¹) by group,
      ho.2.2 _ (S.nm (pow_mem d.2 i) m) _ (S.nm (pow_mem d.2 i) o), map_add, mul_add]
  · let H : ℕ → ℂ_[p] := fun i =>
      θ * (θ⁻¹ ^ i * algebraMap ℚ_[p] ℂ_[p] (g ((d : Q) ^ i * x * ((d : Q) ^ i)⁻¹)))
    have h1 : ∑ i ∈ Finset.range n, H (i + 1) = ∑ i ∈ Finset.range n, H i := by
      have a1 := Finset.sum_range_succ' H n
      have a2 := Finset.sum_range_succ H n
      have a3 : H n = H 0 := by
        simp only [H]
        rw [hg.cj S.dn, inv_pow, S.pr.pow_eq_one]
        simp
      rw [a2, a3] at a1
      exact (add_right_cancel a1).symm
    have l : ∑ i ∈ Finset.range n, θ⁻¹ ^ i * algebraMap ℚ_[p] ℂ_[p]
        (g ((d : Q) ^ i * ((d : Q) * x * (d : Q)⁻¹) * ((d : Q) ^ i)⁻¹)) =
        ∑ i ∈ Finset.range n, H (i + 1) := Finset.sum_congr rfl fun i _ => by
      have e : θ * θ⁻¹ ^ (i + 1) = θ⁻¹ ^ i := by
        rw [pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ S.t0, mul_one]
      simp only [H]
      rw [show (d : Q) ^ (i + 1) * x * ((d : Q) ^ (i + 1))⁻¹ =
        (d : Q) ^ i * ((d : Q) * x * (d : Q)⁻¹) * ((d : Q) ^ i)⁻¹ by rw [pow_succ]; group,
        ← e, mul_assoc]
    have r : θ * ∑ i ∈ Finset.range n, θ⁻¹ ^ i * algebraMap ℚ_[p] ℂ_[p]
        (g ((d : Q) ^ i * x * ((d : Q) ^ i)⁻¹)) = ∑ i ∈ Finset.range n, H i := Finset.mul_sum _ _ _
    simp only [thetaPartOfRationalForm]
    rw [l, h1, mul_left_comm, r]

theorem sum_mul_thetaPartOfRationalForm {f : Q → ℂ_[p]} (hf : f ∈ formEigenspace N (d : Q) θ) {r : ℕ} (b : Fin r → ℂ_[p])
    (φ : Fin r → ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (hx : ∀ x, f x = ∑ a, φ a (f x) • b a) (x : Q) :
    ∑ a, b a * thetaPartOfRationalForm (d : Q) θ n (fun y => φ a (f y)) x = f x := by
  have hn : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by have := S.n1; omega)
  calc ∑ a, b a * thetaPartOfRationalForm (d : Q) θ n (fun y => φ a (f y)) x
      = (n : ℂ_[p])⁻¹ * ∑ i ∈ Finset.range n, θ⁻¹ ^ i *
          ∑ a, φ a (f ((d : Q) ^ i * x * ((d : Q) ^ i)⁻¹)) • b a := by
        simp only [thetaPartOfRationalForm, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
          rw [Algebra.smul_def]; ring
    _ = (n : ℂ_[p])⁻¹ * ∑ i ∈ Finset.range n, f x := by
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [← hx, formEigenspace_apply_conj_pow hf, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ S.t0, one_pow, one_mul]
    _ = f x := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn,
          one_mul]

theorem exists_mul_eq_of_le_sup {A : Subgroup Q} (hA : A ≤ O) (sup : O ≤ A ⊔ N) {q : Q} (hq : q ∈ O) :
    ∃ ν ∈ N, ∃ a ∈ A, q = ν * a := by
  let T : Subgroup Q :=
    { carrier := {q | ∃ ν ∈ N, ∃ a ∈ A, q = ν * a}
      one_mem' := ⟨1, N.one_mem, 1, A.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨ν, hν, a, ha, rfl⟩ ⟨ν', hν', a', ha', rfl⟩
        exact ⟨ν * (a * ν' * a⁻¹), N.mul_mem hν (S.nm (hA ha) hν'), a * a', A.mul_mem ha ha',
          by group⟩
      inv_mem' := by
        rintro _ ⟨ν, hν, a, ha, rfl⟩
        exact ⟨a⁻¹ * ν⁻¹ * a⁻¹⁻¹, S.nm (hA (A.inv_mem ha)) (N.inv_mem hν), a⁻¹, A.inv_mem ha,
          by group⟩ }
  exact (sup_le (fun a ha => ⟨1, N.one_mem, a, ha, by simp⟩)
    (fun ν hν => ⟨ν, hν, 1, A.one_mem, by simp⟩) : A ⊔ N ≤ T) (sup hq)

theorem j2_cl {T : Type} {h h' : Q → T} (i : ∀ ν ∈ N, ∀ y, h (ν * y * ν⁻¹) = h y)
    (i' : ∀ ν ∈ N, ∀ y, h' (ν * y * ν⁻¹) = h' y) {A : Subgroup Q} (hA : A ≤ O) (sup : O ≤ A ⊔ N)
    (e : ∀ x ∈ A, h x = h' x) {q : Q} (hq : q ∈ O) {x : Q} (hx : x ∈ A) :
    h (q * x * q⁻¹) = h' (q * x * q⁻¹) := by
  obtain ⟨ν, hν, a, ha, rfl⟩ := exists_mul_eq_of_le_sup S hA sup hq
  have : ν * a * x * (ν * a)⁻¹ = ν * (a * x * a⁻¹) * ν⁻¹ := by group
  rw [this, i ν hν, i' ν hν, e _ (A.mul_mem (A.mul_mem ha hx) (A.inv_mem ha))]

theorem j2_ex {A : Subgroup Q} (hA : A ≤ O) (sup : O ≤ A ⊔ N) : ∃ z : O, z.1 ∈ A ∧ ψ z ≠ 1 := by
  obtain ⟨ν, hν, a, ha, e⟩ := exists_mul_eq_of_le_sup S hA sup d.2
  refine ⟨⟨a, hA ha⟩, ha, ?_⟩
  have h2 := congrArg ψ (show d = ⟨ν, S.le hν⟩ * ⟨a, hA ha⟩ from Subtype.ext e)
  rw [map_mul, S.dd, (S.ke ⟨ν, S.le hν⟩).1 hν, one_mul] at h2
  rw [← h2]
  exact S.pr.ne_one S.n1
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
