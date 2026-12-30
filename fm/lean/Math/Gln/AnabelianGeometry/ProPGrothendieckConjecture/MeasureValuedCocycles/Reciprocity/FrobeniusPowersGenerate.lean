import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
variable {K Ω A : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [CommGroup A]

def actsAsFrobeniusPow (g : Ω ≃ₐ[K] Ω) (q : Ideal (𝓞 Ω)) (k : ℕ) : Prop :=
  ∀ z : 𝓞 Ω, g • z - z ^ (Ideal.absNorm (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) ^ k) ∈ q

theorem actsAsFrobeniusPow_one_iff {g : Ω ≃ₐ[K] Ω} {q : Ideal (𝓞 Ω)} : actsAsFrobeniusPow g q 1 ↔ IsFrobeniusElementAt g q := by simp only [actsAsFrobeniusPow, IsFrobeniusElementAt, pow_one]

theorem actsAsFrobeniusPow_mul {g h : Ω ≃ₐ[K] Ω} {q : Ideal (𝓞 Ω)} {k l : ℕ} (hg : actsAsFrobeniusPow g q k) (hh : actsAsFrobeniusPow h q l) : actsAsFrobeniusPow (g * h) q (l + k) := by
  intro z
  have h1 := hg (h • z)
  have h2 := hh z
  rw [← Ideal.Quotient.eq] at h1 h2 ⊢
  rw [mul_smul, h1, map_pow, h2, ← map_pow, ← pow_mul, ← pow_add]

theorem actsAsFrobeniusPow_pow {g : Ω ≃ₐ[K] Ω} {q : Ideal (𝓞 Ω)} {k : ℕ} (hg : actsAsFrobeniusPow g q k) (i : ℕ) : actsAsFrobeniusPow (g ^ i) q (k * i) := by
  induction i with
  | zero => intro z; simp
  | succ i ih => rw [pow_succ', mul_add, mul_one]; exact actsAsFrobeniusPow_mul hg ih

theorem actsAsFrobeniusPow_mul_inv {g h : Ω ≃ₐ[K] Ω} {q : Ideal (𝓞 Ω)} {k : ℕ} (hg : actsAsFrobeniusPow g q k) (hh : actsAsFrobeniusPow h q k) : actsAsFrobeniusPow (g * h⁻¹) q 0 := by
  intro z
  have h1 := hg (h⁻¹ • z)
  have h2 := hh (h⁻¹ • z)
  rw [← Ideal.Quotient.eq] at h1 h2 ⊢
  rw [mul_smul, h1, ← h2]; simp

theorem dvd_of_forall_pow_pow_eq_of_card_eq {N f k : ℕ} (hN : 1 < N) {F : Type} [Field F] [Finite F] (hF : Nat.card F = N ^ f) (h : ∀ x : F, x ^ N ^ k = x) : f ∣ k := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_units, hF] at hu
  have h1 : N ^ f - 1 ∣ N ^ k - 1 := by
    rw [← hu, orderOf_dvd_iff_pow_eq_one]
    have e : N ^ k = N ^ k - 1 + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))).symm
    have := h u
    rw [e, pow_succ] at this
    ext
    simpa using this
  have h2 := Nat.pow_sub_one_gcd_pow_sub_one N f k
  rw [Nat.gcd_eq_left h1] at h2
  have a1 := Nat.one_le_pow f N (by omega)
  have a2 := Nat.one_le_pow (f.gcd k) N (by omega)
  have h3 : N ^ f = N ^ (f.gcd k) := by omega
  rw [Nat.pow_right_injective hN h3]
  exact Nat.gcd_dvd_right _ _

variable [IsAlgClosure K Ω]

theorem exists_residueDegree_actsAsFrobeniusPow (E : IntermediateField K Ω) [NumberField E] (q : Ideal (𝓞 Ω)) (hq : q.IsMaximal) : ∃ f : ℕ,
    Ideal.relNorm (𝓞 K) (q.comap (algebraMap (𝓞 E) (𝓞 Ω))) = (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) ^ f ∧
    (∀ g : Ω ≃ₐ[E] Ω, IsFrobeniusElementAt g q ↔ actsAsFrobeniusPow (rs E g) q f) ∧ ∀ g ∈ E.fixingSubgroup, ∀ k, actsAsFrobeniusPow g q k → f ∣ k := by
  set Q := q.comap (algebraMap (𝓞 E) (𝓞 Ω)) with hQ
  set P := q.comap (algebraMap (𝓞 K) (𝓞 Ω)) with hP
  haveI : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  haveI hPm : P.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  haveI : Q.LiesOver P := ⟨by
    rw [hQ, hP, Ideal.under, Ideal.comap_comap]; rfl⟩
  have e1 := Ideal.relNorm_eq_pow_of_isMaximal Q P
  have e2 := CompatibilityTheory.Ideal.absNorm_pow_inertiaDeg P Q
  refine ⟨_, e1, fun g => ?_, fun g hg k h => ?_⟩
  · simp only [IsFrobeniusElementAt, actsAsFrobeniusPow, ← hQ, ← hP, e2, galoisRestrictScalars_smul]
  · letI := Ideal.Quotient.field Q
    have hN : 1 < Ideal.absNorm P := by
      have h0 : Ideal.absNorm P ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact ringOfIntegers_ne_bot_of_isMaximal hPm
      have h1 : Ideal.absNorm P ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hPm.ne_top
      omega
    have hc : Nat.card (𝓞 E ⧸ Q) = Ideal.absNorm P ^ Q.inertiaDeg (𝓞 K) := by rw [e2]; rfl
    haveI : Finite (𝓞 E ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
    refine dvd_of_forall_pow_pow_eq_of_card_eq hN hc fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, hQ, Ideal.mem_comap, map_sub, map_pow]
    have := h (algebraMap (𝓞 E) (𝓞 Ω) x)
    have e : g • algebraMap (𝓞 E) (𝓞 Ω) x = algebraMap (𝓞 E) (𝓞 Ω) x := RingOfIntegers.ext (hg (x : E))
    rwa [e] at this

theorem isOpen_comap_galoisRestrictScalars (E : IntermediateField K Ω) (V : Subgroup (Ω ≃ₐ[K] Ω)) (hV : IsOpen (V : Set (Ω ≃ₐ[K] Ω))) :
    IsOpen (V.comap (rs E) : Set (Ω ≃ₐ[E] Ω)) := by
  obtain ⟨F, hF, hle⟩ := (krullTopology_mem_nhds_one_iff K Ω V).1 (hV.mem_nhds V.one_mem)
  let b := Module.finBasis K F
  have ho : IsOpen (⋂ i, (MulAction.stabilizer (Ω ≃ₐ[E] Ω) (b i : Ω) : Set (Ω ≃ₐ[E] Ω))) :=
    isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (K := E) (b i : Ω)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (ho.mem_nhds (by simp)) fun g hg => hle ?_)
  have : (rs E g).toLinearMap ∘ₗ F.val.toLinearMap = F.val.toLinearMap := b.ext fun i => Set.mem_iInter.1 hg i
  intro x
  exact LinearMap.congr_fun this x

theorem exists_finiteDimensional_fixingSubgroup_eq (U : Subgroup (Ω ≃ₐ[K] Ω)) (hU : IsOpen (U : Set (Ω ≃ₐ[K] Ω))) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧ E.fixingSubgroup = U := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨U, U.isClosed_of_isOpen hU⟩ : ClosedSubgroup (Ω ≃ₐ[K] Ω))
  exact ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact hU), e⟩

theorem le_of_actsAsFrobeniusPow_mem (hON : FrobeniusGeneration) (U V : Subgroup (Ω ≃ₐ[K] Ω)) (hU : IsOpen (U : Set (Ω ≃ₐ[K] Ω))) (hV : IsOpen (V : Set (Ω ≃ₐ[K] Ω)))
    (m : ℕ) (hm : m ≠ 0) (h : ∀ g ∈ U, ∀ q k, q.IsMaximal → (m : 𝓞 Ω) ∉ q → actsAsFrobeniusPow g q k → g ∈ V) : U ≤ V := by
  obtain ⟨E, hE, rfl⟩ := exists_finiteDimensional_fixingSubgroup_eq U hU
  haveI : NumberField E := NumberField.of_module_finite K E
  haveI : IsAlgClosure E Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  have := hON E Ω (V.comap (rs E)) m hm (isOpen_comap_galoisRestrictScalars E V hV) fun g q hq hmq hg => by
    obtain ⟨f, -, h2, -⟩ := exists_residueDegree_actsAsFrobeniusPow E q hq
    exact h _ (range_galoisRestrictScalars E ▸ ⟨g, rfl⟩) q f hq hmq ((h2 g).1 hg)
  rw [← range_galoisRestrictScalars]
  rintro _ ⟨g, rfl⟩
  exact (this ▸ Subgroup.mem_top g : g ∈ V.comap (rs E))
end ProPGrothendieck.MeasureValuedCocycles
