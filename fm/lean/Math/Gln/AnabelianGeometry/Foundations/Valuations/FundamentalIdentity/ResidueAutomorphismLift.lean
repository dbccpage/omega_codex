import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlacesOfBoundedDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Congruence
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.QuotientOfIntegral

noncomputable section

namespace PadicSections.G.StabilizerRealization

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem stab_lt (s : ValuationSubring E) {g : E ≃ₐ[K] E} (hg : ∀ a, g a ∈ s ↔ a ∈ s) (x : E) :
    s.valuation (g x) < 1 ↔ s.valuation x < 1 := by
  rw [PadicSections.G.valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, PadicSections.G.valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, map_eq_zero_iff _ g.injective, ← map_inv₀, hg]

variable [Algebra.IsIntegral K E] [CompactSpace (E ≃ₐ[K] E)]

theorem realize (s : ValuationSubring E) (U : Subgroup (E ≃ₐ[K] E)) (hU : IsOpen (U : Set (E ≃ₐ[K] E)))
    (σ : E ≃ₐ[K] E) (hσs : ∀ a, σ a ∈ s ↔ a ∈ s)
    (hσA : ∀ b ∈ s, (∀ u ∈ U, u b = b) → s.valuation (σ b - b) < 1) :
    ∃ u ∈ U, (∀ a, u a ∈ s ↔ a ∈ s) ∧ ∀ a ∈ s, s.valuation ((u⁻¹ * σ) a - a) < 1 := by
  classical
  set A := s.comap (algebraMap K E)
  letI : Algebra A E := ((algebraMap K E).comp A.subtype).toAlgebra
  haveI : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hw : s.comap (algebraMap K E) = A := rfl
  let B := integralClosure A E
  letI actG : MulSemiringAction (E ≃ₐ[K] E) B := PadicSections.G.integralClosureGaloisAction (K := K) (E := E) A
  have hsm : ∀ (g : E ≃ₐ[K] E) (b : B), ((g • b : B) : E) = g b := fun _ _ => rfl
  letI actU : MulSemiringAction U B := MulSemiringAction.compHom B U.subtype
  have hsmU : ∀ (u : U) (b : B), ((u • b : B) : E) = (u : E ≃ₐ[K] E) b := fun _ _ => rfl
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : @ContinuousSMul U B actU.toSMul _ _ := by
    refine (continuousSMul_iff_stabilizer_isOpen (X := B)).2 (fun b => ?_)
    have ho := stabilizer_isOpen_of_isIntegral (K := K) (L := E) (b : E)
    have : (MulAction.stabilizer U b : Set U) =
        Subtype.val ⁻¹' (MulAction.stabilizer (E ≃ₐ[K] E) (b : E) : Set (E ≃ₐ[K] E)) := by
      ext u
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_preimage, Subtype.ext_iff,
        hsmU, AlgEquiv.smul_def]
    rw [this]
    exact ho.preimage continuous_subtype_val
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  let A' := FixedPoints.subring B U
  haveI : Algebra.IsInvariant A' B U := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have hBs : ∀ b : B, (b : E) ∈ s := fun b => PadicSections.G.mem_valuationSubring_of_isIntegral_comap A s hw b.2
  let ψ : B →+* s := (algebraMap B E).codRestrict s hBs
  let Q : Ideal B := (IsLocalRing.maximalIdeal s).comap ψ
  have hQ : ∀ b : B, b ∈ Q ↔ s.valuation (b : E) < 1 :=
    fun b => s.valuation_lt_one_iff (ψ b)
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  let P : Ideal A' := Q.comap (algebraMap A' B)
  haveI : Q.LiesOver P := ⟨rfl⟩
  have hsurj := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := U) (A := A') (B := B) P Q
  let σB : B ≃+* B := MulSemiringAction.toRingEquiv (E ≃ₐ[K] E) B σ
  have hσB : ∀ b : B, ((σB b : B) : E) = σ b := fun b => rfl
  have hQσ : Q = Q.map (σB : B →+* B) := by
    ext b
    obtain ⟨c, rfl⟩ := σB.surjective b
    rw [Ideal.map_comap_of_equiv]
    change σB c ∈ Q ↔ σB.symm (σB c) ∈ Q
    rw [RingEquiv.symm_apply_apply, hQ, hQ, hσB, stab_lt s hσs]
  let σR : (B ⧸ Q) ≃+* (B ⧸ Q) := Ideal.quotientEquiv Q Q σB hQσ
  have hσR : ∀ b : B, σR (Ideal.Quotient.mk Q b) = Ideal.Quotient.mk Q (σB b) := fun b => rfl
  let σ' : (B ⧸ Q) ≃ₐ[A' ⧸ P] (B ⧸ Q) := AlgEquiv.ofRingEquiv (f := σR) (by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change σR (Ideal.Quotient.mk Q (a : B)) = Ideal.Quotient.mk Q (a : B)
    rw [hσR, Ideal.Quotient.eq, hQ]
    push_cast [hσB]
    refine hσA _ (hBs a) fun u hu => ?_
    have := congrArg Subtype.val (a.2 ⟨u, hu⟩)
    exact (hsmU ⟨u, hu⟩ _).symm.trans this)
  obtain ⟨⟨u, hus⟩, huq⟩ := hsurj σ'
  have key : ∀ b : B, s.valuation ((u : E ≃ₐ[K] E) b - σ b) < 1 := by
    intro b
    have h1 := congrArg (fun f => f (Ideal.Quotient.mk Q b)) huq
    simp only [Ideal.Quotient.stabilizerHom_apply] at h1
    change Ideal.Quotient.mk Q (u • b) = σR (Ideal.Quotient.mk Q b) at h1
    rw [hσR, Ideal.Quotient.eq, hQ] at h1
    push_cast [hsmU, hσB] at h1
    exact h1
  set g : E ≃ₐ[K] E := (u : E ≃ₐ[K] E) with hg
  have hgB : ∀ b : B, (g (b : E)) ∈ s := fun b => by
    have := hBs (u • b); rwa [hsmU] at this
  have F1 : ∀ b : B, s.valuation (g b) < 1 ↔ s.valuation (b : E) < 1 := by
    intro b
    rw [← stab_lt s hσs (b : E)]
    have hk := key b
    constructor
    · intro h
      have : σ b = g b - (g b - σ b) := by ring
      rw [this]; exact Valuation.map_sub_lt _ h hk
    · intro h
      have : g b = σ b + (g b - σ b) := by ring
      rw [this]; exact Valuation.map_add_lt _ h hk
  have F3 : ∀ b : B, s.valuation (b : E) = 1 → s.valuation (g b) = 1 := by
    intro b hb
    refine le_antisymm ((s.valuation_le_one_iff _).2 (hgB b)) ?_
    by_contra h
    have := (F1 b).1 (lt_of_not_ge h)
    rw [hb] at this; exact lt_irrefl _ this
  have ht : ∀ a ∈ s, ∃ t : B, ∃ ta : B, (ta : E) = t * a ∧ s.valuation (t : E) = 1 := by
    intro a ha
    obtain ⟨t, h1, h2, h3⟩ := PadicSections.G.exists_integral_unit_denominator A s hw a (Algebra.IsIntegral.isIntegral (R := K) a).isAlgebraic ha
    exact ⟨⟨t, h1⟩, ⟨t * a, h2⟩, rfl, h3⟩
  have hmem : ∀ a ∈ s, g a ∈ s := by
    intro a ha
    obtain ⟨t, ta, hta, ht1⟩ := ht a ha
    have h1 := hgB ta
    rw [hta, map_mul] at h1
    rw [← s.valuation_le_one_iff] at h1 ⊢
    rw [map_mul, F3 t ht1, one_mul] at h1
    exact h1
  have hlt : ∀ a ∈ s, s.valuation a < 1 → s.valuation (g a) < 1 := by
    intro a ha hv
    obtain ⟨t, ta, hta, ht1⟩ := ht a ha
    have h1 : s.valuation (ta : E) < 1 := by rw [hta, map_mul, ht1, one_mul]; exact hv
    have h2 := (F1 ta).2 h1
    rw [hta, map_mul, map_mul, F3 t ht1, one_mul] at h2
    exact h2
  have hstab : ∀ a, g a ∈ s ↔ a ∈ s := by
    intro a
    refine ⟨fun h => ?_, hmem a⟩
    by_contra ha
    have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ s.zero_mem)
    have hv : 1 < s.valuation a := by
      rw [← s.valuation_le_one_iff] at ha; exact lt_of_not_ge ha
    have hinv : a⁻¹ ∈ s := (s.mem_or_inv_mem a).resolve_left ha
    have hvi : s.valuation a⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
    have h2 := hlt _ hinv hvi
    rw [map_inv₀, map_inv₀] at h2
    have h3 : s.valuation (g a) ≤ 1 := (s.valuation_le_one_iff _).2 h
    have h4 : g a ≠ 0 := by simpa using ha0
    have hpos : 0 < s.valuation (g a) := (Valuation.pos_iff _).2 h4
    have h6 : 1 ≤ (s.valuation (g a))⁻¹ := (one_le_inv₀ hpos).2 h3
    exact absurd h2 (not_lt.2 h6)
  refine ⟨u, u.2, hstab, fun a ha => ?_⟩
  obtain ⟨t, ta, hta, ht1⟩ := ht a ha
  have hσa : s.valuation (σ a) ≤ 1 := (s.valuation_le_one_iff _).2 ((hσs a).2 ha)
  have e : g t * (σ a - g a) = (g t - σ t) * σ a - (g ta - σ ta) := by
    rw [hta, map_mul, map_mul]; ring
  have h1 : s.valuation (g t * (σ a - g a)) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt _ ?_ (key ta)
    rw [map_mul]
    exact (mul_le_of_le_one_right' hσa).trans_lt (key t)
  rw [map_mul, F3 t ht1, one_mul] at h1
  rw [AlgEquiv.mul_apply]
  have e2 : g⁻¹ (σ a) - a = g⁻¹ (σ a - g a) := by
    rw [map_sub, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [e2, ← stab_lt s hstab, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  exact h1

end PadicSections.G.StabilizerRealization
