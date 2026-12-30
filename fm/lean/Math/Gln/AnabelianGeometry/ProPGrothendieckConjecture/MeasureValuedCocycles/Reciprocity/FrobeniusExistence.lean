import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
section
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]

theorem frobenius_mul_inv_mem_inertia {g g' : Ω ≃ₐ[K] Ω} {q : Ideal (𝓞 Ω)} (h : IsFrobeniusElementAt g q) (h' : IsFrobeniusElementAt g' q) : g' * g⁻¹ ∈ q.inertia (Ω ≃ₐ[K] Ω) := fun z => by
  have := q.sub_mem (h' (g⁻¹ • z)) (h (g⁻¹ • z))
  rw [sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at this
  exact this

theorem frobenius_inertia_mul {g t : Ω ≃ₐ[K] Ω} {q : Ideal (𝓞 Ω)} (h : IsFrobeniusElementAt g q) (ht : t ∈ q.inertia (Ω ≃ₐ[K] Ω)) : IsFrobeniusElementAt (t * g) q := fun z => by
  have := q.add_mem (ht (g • z)) (h z)
  rw [sub_add_sub_cancel, ← mul_smul] at this
  exact this

omit [NumberField K] in
theorem comap_smul_ideal_ringOfIntegers (t : Ω ≃ₐ[K] Ω) (q : Ideal (𝓞 Ω)) : (t • q).comap (algebraMap (𝓞 K) (𝓞 Ω)) = q.comap (algebraMap (𝓞 K) (𝓞 Ω)) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : t⁻¹ • algebraMap (𝓞 K) (𝓞 Ω) a = algebraMap (𝓞 K) (𝓞 Ω) a := RingOfIntegers.ext (t⁻¹.commutes (a : K))
  rw [this]

theorem frobenius_conj_smul {g : Ω ≃ₐ[K] Ω} {q : Ideal (𝓞 Ω)} (h : IsFrobeniusElementAt g q) (t : Ω ≃ₐ[K] Ω) : IsFrobeniusElementAt (t * g * t⁻¹) (t • q) := fun z => by
  rw [comap_smul_ideal_ringOfIntegers, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', mul_smul, mul_smul, inv_smul_smul]
  exact h _

theorem exists_frobenius_of_isMaximal [IsAlgClosure K Ω] (q : Ideal (𝓞 Ω)) (hq : q.IsMaximal) : ∃ g : Ω ≃ₐ[K] Ω, IsFrobeniusElementAt g q := by
  haveI := gal_comm K Ω
  haveI := gal_inv K Ω
  haveI := isProfiniteGroup_galoisGroup K Ω
  letI : TopologicalSpace (𝓞 Ω) := ⊥
  haveI : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  haveI := gal_cont K Ω
  set v := q.comap (algebraMap (𝓞 K) (𝓞 Ω)) with hv
  haveI : v.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  haveI : q.LiesOver v := ⟨rfl⟩
  letI := Ideal.Quotient.field v
  letI := Ideal.Quotient.field q
  have h0 : v ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField K)
  haveI : Finite (𝓞 K ⧸ v) := Ideal.finiteQuotientOfFreeOfNeBot v h0
  letI := Fintype.ofFinite (𝓞 K ⧸ v)
  haveI : Algebra.IsAlgebraic (𝓞 K ⧸ v) (𝓞 Ω ⧸ q) := inferInstance
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Ω ≃ₐ[K] Ω) v q
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ v) (𝓞 Ω ⧸ q))
  refine ⟨g, fun z => ?_⟩
  rw [← Ideal.Quotient.eq, map_pow, ← hv, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have := DFunLike.congr_fun hg (Ideal.Quotient.mk q z)
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at this
  exact this
end

theorem frobeniusExistence_holds : FrobeniusElementProperties := by
  intro K Ω _ _ _ _ _
  refine ⟨exists_frobenius_of_isMaximal, fun A _ m ψ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨d, hd⟩ q hq hm t ht
    obtain ⟨g, hg⟩ := exists_frobenius_of_isMaximal (K := K) q hq
    have := (hd _ q hq hm (frobenius_inertia_mul hg ht)).symm.trans (hd g q hq hm hg)
    rw [map_mul] at this
    exact mul_eq_right.1 this
  · classical
    refine ⟨fun v => if e : ∃ x : (Ω ≃ₐ[K] Ω) × Ideal (𝓞 Ω), x.2.IsMaximal ∧ IsFrobeniusElementAt x.1 x.2 ∧ x.2.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v then ψ e.choose.1 else 1,
      fun g q hq hm hg => ?_⟩
    have e : ∃ x : (Ω ≃ₐ[K] Ω) × Ideal (𝓞 Ω), x.2.IsMaximal ∧ IsFrobeniusElementAt x.1 x.2 ∧ x.2.comap (algebraMap (𝓞 K) (𝓞 Ω)) = q.comap (algebraMap (𝓞 K) (𝓞 Ω)) :=
      ⟨(g, q), hq, hg, rfl⟩
    simp only [dif_pos e]
    obtain ⟨h1, h2, h3⟩ := e.choose_spec
    generalize e.choose = x at h1 h2 h3
    obtain ⟨t, rfl⟩ : ∃ t : Ω ≃ₐ[K] Ω, q = t • x.2 := gal_trans K Ω _ _ h3
    have := h _ hq hm (frobenius_mul_inv_mem_inertia hg (frobenius_conj_smul h2 t))
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this
    exact this
end ProPGrothendieck.MeasureValuedCocycles
