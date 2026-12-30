import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.DiscreteValuationExtension.ResidueClosure.IntermediateField
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.TraitExistence.AlgClosedResidueField
open IsLocalRing Polynomial

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω)

lemma sameValues_bot : SameValues O (⊥ : IntermediateField K Ω) := by
  intro y hy
  obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.1 hy
  exact ⟨x, rfl⟩

lemma exists_maximal : ∃ F : IntermediateField K Ω, SameValues O F ∧
    ∀ F' : IntermediateField K Ω, SameValues O F' → F ≤ F' → F' ≤ F := by
  have hchain : ∀ c ⊆ {F : IntermediateField K Ω | SameValues O F}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ {F : IntermediateField K Ω | SameValues O F}, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have hd : Directed (· ≤ ·) (Subtype.val : c → IntermediateField K Ω) :=
      directedOn_iff_directed.1 hc.directedOn
    refine ⟨⨆ i : c, (i : IntermediateField K Ω), ?_,
      fun z hz => le_iSup (fun i : c => (i : IntermediateField K Ω)) ⟨z, hz⟩⟩
    intro w hw
    have hw' : w ∈ ((⨆ i : c, (i : IntermediateField K Ω) : IntermediateField K Ω) : Set Ω) := hw
    rw [IntermediateField.coe_iSup_of_directed hd, Set.mem_iUnion] at hw'
    obtain ⟨i, hi⟩ := hw'
    exact hcs i.2 w hi
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ {F : IntermediateField K Ω | SameValues O F} hchain ⊥
    (sameValues_bot O)
  exact ⟨m, hm.1, fun F' h1 h2 => hm.2 h1 h2⟩

variable {O}

lemma mem_of_root {F : IntermediateField K Ω} (p : (tr O F)[X]) (hpm : p.Monic) (α : Ω)
    (hα : eval₂ ((algebraMap F Ω).comp (wF O F)) α p = 0) : α ∈ O := by
  have e : (algebraMap O Ω).comp (incl O F) = (algebraMap F Ω).comp (wF O F) :=
    RingHom.ext fun _ => rfl
  have hint : IsIntegral O α := ⟨p.map (incl O F), hpm.map _, by rw [eval₂_map, e]; exact hα⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy]; exact y.2

theorem isAlgClosed_residue [IsAlgClosed Ω] {F : IntermediateField K Ω} (hF : SameValues O F)
    (hmax : ∀ F' : IntermediateField K Ω, SameValues O F' → F ≤ F' → F' ≤ F) :
    IsAlgClosed (ResidueField (tr O F)) := by
  refine IsAlgClosed.of_exists_root _ fun pbar hmon hirr => ?_
  have hlift : pbar ∈ Polynomial.lifts (residue (tr O F)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact residue_surjective _
  obtain ⟨p, hpmap, hpdeg, hpm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmon
  set f : tr O F →+* Ω := (algebraMap F Ω).comp (wF O F) with hf_def
  have hfinj : Function.Injective f := (algebraMap F Ω).injective.comp (wF_injective O F)
  have hdeg : (p.map f).degree ≠ 0 := by
    rw [hpm.degree_map, hpdeg]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (p.map f) hdeg
  have hα' : eval₂ f α p = 0 := by rwa [IsRoot, eval_map] at hα
  have hαO : α ∈ O := mem_of_root p hpm α hα'
  have hαi : eval₂ (incl O F) ⟨α, hαO⟩ p = 0 := by
    apply Subtype.val_injective
    have h1 := coe_eval₂_incl (O := O) (F := F) ⟨α, hαO⟩ p
    rw [aeval_def, eval₂_map] at h1
    exact h1.trans hα'
  have hadj := sameValues_adjoin hF p (hpmap ▸ hirr) hpm ⟨α, hαO⟩ hαi
  have hle : F ≤ (IntermediateField.adjoin F {α}).restrictScalars K := by
    intro x hx
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : F)
  have hαF : α ∈ F := hmax _ hadj hle (by
    rw [IntermediateField.mem_restrictScalars]; exact IntermediateField.mem_adjoin_simple_self F α)
  refine ⟨residue _ ⟨⟨α, hαF⟩, hαO⟩, ?_⟩
  rw [← hpmap, eval_map, eval₂_at_apply]
  have h2 : eval (⟨⟨α, hαF⟩, hαO⟩ : tr O F) p = 0 := by
    apply hfinj
    rw [map_zero, ← eval₂_at_apply]
    exact hα'
  rw [h2, map_zero]

end

theorem exists_algClosed_aux (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (g : V →+* W),
      Function.Injective g ∧ IsLocalHom g ∧ IsAlgClosed (ResidueField W) := by
  classical
  let K := FractionRing V
  let Ω := AlgebraicClosure K
  let f : V →+* Ω := (algebraMap K Ω).comp (algebraMap V K)
  have hf : Function.Injective f :=
    (algebraMap K Ω).injective.comp (IsFractionRing.injective V K)
  obtain ⟨O, hO⟩ := (LocalSubring.range f).exists_le_valuationSubring
  obtain ⟨hsub, hloc⟩ := LocalSubring.le_def.1 hO
  have hfO : ∀ a : V, f a ∈ O := fun a => hsub (show f a ∈ (LocalSubring.range f).toSubring from ⟨a, rfl⟩)
  set v := O.valuation with hv_def
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hunitV : ∀ u : Vˣ, v (f u) = 1 := by
    intro u
    have hu : IsUnit (⟨f u, hfO u⟩ : O) :=
      IsUnit.of_mul_eq_one (⟨f ↑u⁻¹, hfO _⟩ : O)
        (Subtype.ext (by show f u * f ↑u⁻¹ = 1; rw [← map_mul, Units.mul_inv, map_one]))
    exact (O.valuation_eq_one_iff _).1 hu
  have hback : ∀ a : V, IsUnit (⟨f a, hfO a⟩ : O) → IsUnit a := by
    intro a ha
    have h1 : IsUnit (Subring.inclusion hsub ⟨f a, ⟨a, rfl⟩⟩) := ha
    obtain ⟨u, hu⟩ := hloc.map_nonunit _ h1
    obtain ⟨c, hc⟩ := (↑(u⁻¹) : (LocalSubring.range f).toSubring).2
    refine IsUnit.of_mul_eq_one c (hf ?_)
    rw [map_mul, map_one, hc]
    have h2 := congrArg (fun z : (LocalSubring.range f).toSubring => (z : Ω)) u.mul_inv
    simp only [hu] at h2
    exact h2
  have hvπ1 : v (f π) < 1 := by
    rcases lt_or_eq_of_le ((O.valuation_le_one_iff _).2 (hfO π)) with h | h
    · exact h
    · exact absurd (hback π ((O.valuation_eq_one_iff _).2 h)) hπ.not_isUnit
  have hvπ0 : 0 < v (f π) := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff, map_eq_zero_iff f hf]; exact hπ.ne_zero
  have hvpow : ∀ a : V, a ≠ 0 → ∃ i : ℕ, v (f a) = v (f π) ^ i := by
    intro a ha
    obtain ⟨i, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    exact ⟨i, by rw [map_mul, map_mul, hunitV, one_mul, map_pow, map_pow]⟩
  have hK : ∀ x : K, x ≠ 0 → ∃ i k : ℕ,
      v (algebraMap K Ω x) * v (f π) ^ k = v (f π) ^ i := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := V) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl; simp at hx
    obtain ⟨i, hi⟩ := hvpow a ha0
    obtain ⟨k, hk⟩ := hvpow b hb0
    refine ⟨i, k, ?_⟩
    have hfb : v (f b) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero_iff f hf]; exact hb0
    rw [← hi, ← hk, map_div₀, map_div₀]
    exact div_mul_cancel₀ _ hfb
  obtain ⟨F, hF, hmax⟩ := exists_maximal (K := K) O
  let πF : F := ⟨f π, F.algebraMap_mem (algebraMap V K π)⟩
  let πW : tr O F := ⟨πF, hfO π⟩
  have hanti := pow_right_strictAnti₀ hvπ0 hvπ1
  have hval : ∀ w : tr O F, w ≠ 0 → ∃ m : ℕ, v (((w : F) : Ω)) = v (f π) ^ m := by
    intro w hw
    have hw0 : ((w : F) : Ω) ≠ 0 := by
      intro h; apply hw; exact Subtype.ext (Subtype.ext h)
    obtain ⟨x, hx⟩ := hF _ (w : F).2
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hx; exact hw0 hx
    obtain ⟨i, k, hik⟩ := hK x hx0
    rw [← hx] at hik
    have hle : v (((w : F) : Ω)) ≤ 1 := (O.valuation_le_one_iff _).2 w.2
    have hki : k ≤ i := by
      by_contra hlt
      rw [not_le] at hlt
      have h3 : v (f π) ^ i ≤ v (f π) ^ k := by
        rw [← hik]; exact mul_le_of_le_one_left' hle
      exact absurd h3 (not_le.2 (hanti hlt))
    refine ⟨i - k, ?_⟩
    have hpk : v (f π) ^ k ≠ 0 := pow_ne_zero _ hvπ0.ne'
    apply mul_right_cancel₀ hpk
    rw [hik, ← pow_add, Nat.sub_add_cancel hki]
  have hunitW : ∀ w : tr O F, v (((w : F) : Ω)) = 1 → IsUnit w := by
    intro w hw
    exact isUnit_of_map_unit (incl O F) w ((O.valuation_eq_one_iff _).2 hw)
  have hne1 : v (f π) ≠ 1 := hvπ1.ne
  have hirrW : Irreducible πW := by
    rw [irreducible_iff]
    refine ⟨fun h => hne1 ((O.valuation_eq_one_iff _).1 (h.map (incl O F))), ?_⟩
    intro a b hab
    have ha : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hπ.ne_zero (hf ((congrArg (fun z : tr O F => ((z : F) : Ω)) hab).trans (map_zero f).symm))
    have hb : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hπ.ne_zero (hf ((congrArg (fun z : tr O F => ((z : F) : Ω)) hab).trans (map_zero f).symm))
    obtain ⟨i, hi⟩ := hval a ha
    obtain ⟨j, hj⟩ := hval b hb
    have h4 : v (f π) ^ 1 = v (f π) ^ (i + j) := by
      rw [pow_one, pow_add, ← hi, ← hj, ← map_mul]
      exact congrArg (fun z : tr O F => v ((z : F) : Ω)) hab
    have h5 : 1 = i + j := hanti.injective h4
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · left; apply hunitW; rw [hi, hi0, pow_zero]
    · right; apply hunitW; rw [hj, show j = 0 by omega, pow_zero]
  have hfact : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization (tr O F) := by
    refine ⟨πW, hirrW, fun {w} hw => ?_⟩
    obtain ⟨m, hm⟩ := hval w hw
    have hπm : ((πF : F) ^ m) ≠ 0 := pow_ne_zero _ (fun h => hπ.ne_zero (hf ((congrArg Subtype.val h).trans (map_zero f).symm)))
    have hmem : (w : F) / (πF : F) ^ m ∈ tr O F := by
      show algebraMap F Ω ((w : F) / (πF : F) ^ m) ∈ O
      rw [← O.valuation_le_one_iff, map_div₀, map_div₀, map_pow, map_pow]
      show v (((w : F) : Ω)) / v (f π) ^ m ≤ 1
      rw [hm, div_self (pow_ne_zero _ hvπ0.ne')]
    have hu : IsUnit (⟨_, hmem⟩ : tr O F) := by
      apply hunitW
      show v (algebraMap F Ω ((w : F) / (πF : F) ^ m)) = 1
      rw [map_div₀, map_div₀, map_pow, map_pow]
      show v (((w : F) : Ω)) / v (f π) ^ m = 1
      rw [hm, div_self (pow_ne_zero _ hvπ0.ne')]
    refine ⟨m, hu.unit, ?_⟩
    apply Subtype.ext
    show (πF : F) ^ m * ((w : F) / (πF : F) ^ m) = w
    rw [mul_div_cancel₀ _ hπm]
  have hdvr : IsDiscreteValuationRing (tr O F) :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization hfact
  let g : V →+* tr O F :=
    { toFun := fun a => ⟨⟨f a, F.algebraMap_mem (algebraMap V K a)⟩, hfO a⟩
      map_one' := Subtype.ext (Subtype.ext (map_one f))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul f a b))
      map_zero' := Subtype.ext (Subtype.ext (map_zero f))
      map_add' := fun a b => Subtype.ext (Subtype.ext (map_add f a b)) }
  have hginj : Function.Injective g := by
    intro a b hab
    exact hf (congrArg (fun z : tr O F => ((z : F) : Ω)) hab)
  have hgloc : IsLocalHom g := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have hmaxa : a ∈ maximalIdeal V := hna
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hmaxa
    obtain ⟨c, rfl⟩ := hmaxa
    have h6 : v (f (c * π)) = 1 := (O.valuation_eq_one_iff _).1 (ha.map (incl O F))
    rw [map_mul, map_mul] at h6
    have h7 : v (f c) ≤ 1 := (O.valuation_le_one_iff _).2 (hfO c)
    have h8 : v (f c) * v (f π) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h7) hvπ1
    rw [h6] at h8
    exact lt_irrefl _ h8
  exact ⟨tr O F, inferInstance, inferInstance, hdvr, g, hginj, hgloc, isAlgClosed_residue hF hmax⟩

end ArtinAllFieldsProofs.TraitExistence.AlgClosedResidueField
