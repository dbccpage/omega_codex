import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.FixedTraces

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql)
noncomputable section
namespace ArtinGaloisProofs.DescentRationality
open ArtinGalois.Fam

section sat
variable {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {v : RamanujanSelberg.Pl K}

theorem eq_of_esymm {a b : Multiset ℂ} (hc : a.card = b.card) (h : ∀ j ≤ a.card, a.esymm j = b.esymm j) : a = b := by
  have e : (a.map fun t => X - C t).prod = (b.map fun t => X - C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j (by simpa [Nat.lt_succ_iff] using hj)]
  have := congrArg Polynomial.roots e
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

theorem sat_card {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a) : a.card = n := h.1

theorem sat_unique {a b : Multiset ℂ} (hne : φ ≠ 0) (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) : a = b := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hv : Valued.v (algebraMap K (v.adicCompletion K) π) = WithZero.exp (-1 : ℤ) := by
    rw [← hπ]; exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π
  have h0 : algebraMap K (v.adicCompletion K) π ≠ 0 := fun h => by
    rw [h, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  refine eq_of_esymm (by rw [sat_card ha, sat_card hb]) fun j hj => ?_
  rw [sat_card ha] at hj
  have h1 := ha.2.2 (Units.mk0 _ h0) hv j hj g
  rw [hb.2.2 (Units.mk0 _ h0) hv j hj g] at h1
  have hq : (Real.sqrt (RamanujanSelberg.q v) : ℂ) ≠ 0 := by
    have : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have : (0 : ℝ) < RamanujanSelberg.q v := by unfold RamanujanSelberg.q; exact_mod_cast this
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  exact mul_left_cancel₀ (pow_ne_zero _ hq) (mul_right_cancel₀ hg h1).symm

theorem self_mem_span_of_cuspidal (h : IsAlmostSphericalCuspForm φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨h.2, h.1, Eventually.of_forall fun _ _ h => h⟩

theorem satAt_of_sat (h : IsAlmostSphericalCuspForm φ) {a : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a) : SatAt v φ a :=
  ⟨φ, self_mem_span_of_cuspidal h, h.1.ne, ha⟩

end sat

theorem esymm_map (τ : ℂ ≃+* ℂ) (a : Multiset ℂ) (j : ℕ) : (a.map τ).esymm j = τ (a.esymm j) := by
  simp [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum, map_multiset_prod]

theorem hp_map (B : Base) (σ : Ql B.p ≃+* Ql B.p) (a : Multiset ℂ) :
    hp B (a.map ((B.iC.symm.trans σ).trans B.iC)) = (hp B a).map σ.toRingHom := by
  simp [hp, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def]

theorem exists_place (B : Base) (K : Fld) [NumberField K] : ∃ w : RamanujanSelberg.Pl K, (B.p : 𝓞 K) ∉ w.asIdeal := by
  have h2 : ¬ IsUnit (2 : 𝓞 K) := fun h => by
    have := h.map (Algebra.norm ℤ)
    rw [show (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 by simp, Algebra.norm_algebraMap, Int.isUnit_iff_natAbs_eq,
      Int.natAbs_pow] at this
    have hr : 0 < Module.finrank ℤ (𝓞 K) := by rw [NumberField.RingOfIntegers.rank]; exact Module.finrank_pos
    have := Nat.one_lt_pow hr.ne' (show 1 < (2 : ℤ).natAbs by decide)
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 K)})
    fun h => h2 (Ideal.span_singleton_eq_top.1 h)
  have m2 : (2 : 𝓞 K) ∈ M := hle (Ideal.mem_span_singleton_self _)
  have hne : M ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at m2
    exact two_ne_zero m2
  refine ⟨⟨M, hM.isPrime, hne⟩, fun h => hM.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
  have h' : ((2 * B.b + 1 : ℕ) : 𝓞 K) ∈ M := B.hp ▸ h
  push_cast at h'
  have := M.sub_mem h' (M.mul_mem_right (B.b : 𝓞 K) m2)
  simpa using this

theorem above_or {B : Base} {D : Datum B} (e : D.K →+* ℂ) :
    (∃ τ, D.Above (pe e) τ) ∨ ∃ τ, D.Above (pe (ComplexEmbedding.conjugate e)) τ := by
  by_contra hh
  push Not at hh
  set j := B.jp.comp (algebraMap B.E Qb)
  have h1 : rs D.hEK (pe e) ≠ j := fun h => hh.1 _ ⟨rfl, h⟩
  have h2 : rs D.hEK (pe (ComplexEmbedding.conjugate e)) ≠ j := fun h => hh.2 _ ⟨rfl, h⟩
  have h3 : rs D.hEK (pe e) ≠ rs D.hEK (pe (ComplexEmbedding.conjugate e)) := fun h => by
    let e0 := e.comp (IntermediateField.inclusion D.hEK).toRingHom
    have hc : ComplexEmbedding.IsReal e0 := RingHom.ext fun x => by
      have := congrArg B.iC (RingHom.congr_fun h x)
      simp [rs, pe] at this
      simpa [e0] using this.symm
    exact InfinitePlace.not_isReal_of_mk_isComplex (IsTotallyComplex.isComplex _) hc
  have hc : Fintype.card (B.E →+* Ql B.p) = 2 := by rw [Embeddings.card, B.dE]
  have h4 : ({j, rs D.hEK (pe e), rs D.hEK (pe (ComplexEmbedding.conjugate e))} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]), Finset.card_insert_of_notMem (by simpa using h3),
      Finset.card_singleton]
  have := Finset.card_le_univ ({j, rs D.hEK (pe e), rs D.hEK (pe (ComplexEmbedding.conjugate e))} : Finset _)
  omega

theorem exists_regular_parameter_of_weight {B : Base} {D : Datum B} {lam : RegularWeightTuple D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : HasWt lam φ)
    (e : D.K →+* ℂ) : ∃ a : Multiset ℤ, a.Nodup ∧ HasEmbeddingParameter e φ (a.map fun x => (2 * x, 0)) := by
  have inj : ∀ τ, Function.Injective (lam.a τ) := fun τ => by
    have : StrictAnti (lam.a τ) := fun i j hij => by
      have h1 := lam.mono τ hij
      have h2 : (i.val : ℤ) < j.val := by exact_mod_cast hij
      simp only [RegularWeightTuple.a]
      omega
    exact this.injective
  have neg : ∀ P : Multiset ℤ, ((P.map fun x => ((2 * x, 0) : ℤ × ℂ)).map fun x => (-x.1, x.2)) =
      (P.map fun x => -x).map fun x => ((2 * x, 0) : ℤ × ℂ) := fun P => by
    simp [Multiset.map_map]
  have par : ∀ τ, parOf lam τ = (Finset.univ.val.map (lam.a τ)).map fun x => ((2 * x, 0) : ℤ × ℂ) := fun τ => by
    simp [parOf, Function.comp_def]
  rcases above_or e with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
  · refine ⟨Finset.univ.val.map (lam.a τ), Finset.univ.nodup.map (inj τ), fun w hw => ⟨fun he => ?_, fun he => ?_⟩⟩
    · rw [← par]; subst he; exact (h w hw τ).1 hτ
    · rw [← par]; subst he; exact (h w hw τ).2 hτ
  · refine ⟨(Finset.univ.val.map (lam.a τ)).map fun x => -x,
      (Finset.univ.nodup.map (inj τ)).map neg_injective, fun w hw => ⟨fun he => ?_, fun he => ?_⟩⟩
    · rw [← neg, ← par]; subst he; exact (h w hw τ).2 hτ
    · rw [← neg, ← par, Multiset.map_map]
      simp only [Function.comp_def, neg_neg, Prod.mk.eta, Multiset.map_id']
      subst he
      have : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate w.embedding) = w.embedding :=
        RingHom.ext fun x => by simp
      rw [this] at hτ
      exact (h w hw τ).1 hτ

end ArtinGaloisProofs.DescentRationality
