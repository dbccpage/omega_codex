import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.FourierIntegrality.CharacterMeans
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.GroupEigenspaces

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem isConjugationEndomorphism_mul (N : Subgroup F) (d e : F) (_hd : d ∈ Subgroup.normalizer (N : Set F))
    (he : e ∈ Subgroup.normalizer (N : Set F)) (c c' : Module.End ℚ_[p] (ContinuousPadicHoms p N))
    (hc : IsConjugationEndomorphism p N d c) (hc' : IsConjugationEndomorphism p N e c') : IsConjugationEndomorphism p N (d * e) (c' * c) := by
  intro lam x y hxy
  have hz : e * x * e⁻¹ ∈ N := (Subgroup.mem_normalizer_iff.mp he x).mp x.2
  rw [Module.End.mul_apply, hc' (c lam) x ⟨_, hz⟩ rfl]
  apply hc lam ⟨_, hz⟩ y
  rw [hxy]
  group

theorem isConjugationEndomorphism_one_of_mem (N : Subgroup F) (n : F) (hn : n ∈ N) : IsConjugationEndomorphism p N n 1 := by
  intro lam x y hxy
  rw [Module.End.one_apply]
  have : y = ⟨n, hn⟩ * x * (⟨n, hn⟩ : N)⁻¹ := Subtype.ext hxy
  rw [this, continuousPadicHoms_apply_mul, continuousPadicHoms_apply_mul, continuousPadicHoms_apply_inv]
  ring

theorem isConjugationEndomorphism_mul_mem (N : Subgroup F) (d : F) (hd : d ∈ Subgroup.normalizer (N : Set F)) (n : F)
    (hn : n ∈ N) (c : Module.End ℚ_[p] (ContinuousPadicHoms p N)) (hc : IsConjugationEndomorphism p N d c) : IsConjugationEndomorphism p N (d * n) c := by
  have := isConjugationEndomorphism_mul p N d n hd (Subgroup.le_normalizer hn) c 1 hc (isConjugationEndomorphism_one_of_mem p N n hn)
  rwa [one_mul] at this

end Group

theorem traceDistribution_fourier_integral_of_operators (hD1 : D1_Cut p) (hC1 : C1_Cut p) (hHQ1 : PadicHomsFiniteDimensional p) : T2_Cut p := by
  intro F _ _ _ _ _ _ φ E m Q hCA hPin V hV ψ hψ0 hψ1 hψm
  classical
  let K : Subgroup F :=
    { carrier := {x | x ∈ V ∧ ψ x = 1}
      one_mem' := ⟨V.one_mem, hψ1⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨V.mul_mem ha.1 hb.1, by rw [hψm a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, by
        have := hψm a⁻¹ (V.inv_mem ha.1) a ha.1
        rw [inv_mul_cancel, hψ1, ha.2, mul_one] at this
        exact this.symm⟩ }
  have hKo : IsOpen (K : Set F) := hV.inter (ψ.isLocallyConstant.isOpen_fiber 1)
  obtain ⟨hNo, hNn, hNK⟩ := normalCore_isOpen_normal_le K hKo
  set N := K.normalCore with hNdef
  haveI := hNn
  have hNV : N ≤ V := fun x hx => (hNK hx).1
  have hNψ : ∀ x ∈ N, ψ x = 1 := fun x hx => (hNK hx).2
  obtain ⟨j, W, D, hK, hT, hDs, hDu⟩ := existsAdmissibleLevel_of_weightEndomorphism p hD1 F φ E hCA N hNo
  haveI := hHQ1 F N hNo (hCA.2 N hNo)
  have hnorm : ∀ d : F, d ∈ Subgroup.normalizer (N : Set F) := fun d => by
    rw [Subgroup.normalizer_eq_top]
    trivial
  choose cf hcf hcu using fun d : F => hC1 F N hNo d (hnorm d)
  have hVf : V.FiniteIndex := by
    haveI := Subgroup.quotient_finite_of_isOpen V hV
    exact Subgroup.finiteIndex_of_finite_quotient
  have hNf : N.FiniteIndex := by
    haveI := Subgroup.quotient_finite_of_isOpen N hNo
    exact Subgroup.finiteIndex_of_finite_quotient
  have hrel : N.relIndex V * V.index = N.index := Subgroup.relIndex_mul_index hNV
  have hrel0 : N.relIndex V ≠ 0 := by
    intro h
    rw [h, zero_mul] at hrel
    exact Subgroup.finiteIndex_iff.mp hNf hrel.symm
  haveI : (N.subgroupOf V).FiniteIndex := Subgroup.finiteIndex_iff.mpr hrel0
  letI : Fintype (V ⧸ N.subgroupOf V) := Fintype.ofFinite _
  have hcard : Fintype.card (V ⧸ N.subgroupOf V) = N.relIndex V := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let r : V ⧸ N.subgroupOf V → F := fun g => ((Quotient.out g : V) : F)
  have hrV : ∀ g, r g ∈ V := fun g => (Quotient.out g).2
  have hmk : ∀ g, (QuotientGroup.mk (Quotient.out g) : V ⧸ N.subgroupOf V) = g :=
    fun g => QuotientGroup.out_eq' g
  have hrmul : ∀ g h, ∃ n ∈ N, r (g * h) = r g * r h * n := by
    intro g h
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf V) (Quotient.out g * Quotient.out h)
    refine ⟨((n : V) : F), Subgroup.mem_subgroupOf.mp n.2, ?_⟩
    have h1 : (QuotientGroup.mk (Quotient.out g * Quotient.out h) : V ⧸ N.subgroupOf V) = g * h := by
      rw [QuotientGroup.mk_mul, hmk, hmk]
    rw [h1] at hn
    show ((Quotient.out (g * h) : V) : F) = _
    rw [hn]
    rfl
  let χ : V ⧸ N.subgroupOf V → Module.End ℚ_[p] (ContinuousPadicHoms p N) := fun g => cf (r g)
  let ψb : V ⧸ N.subgroupOf V → ℂ_[p] := fun g => ψ (r g)
  have hχ : ∀ g h, χ (g * h) = χ h * χ g := by
    intro g h
    obtain ⟨n, hn, he⟩ := hrmul g h
    have := isConjugationEndomorphism_mul_mem p N _ (hnorm _) n hn _
      (isConjugationEndomorphism_mul p N (r g) (r h) (hnorm _) (hnorm _) _ _ (hcf (r g)) (hcf (r h)))
    rw [← he] at this
    exact (hcu _ _ this).symm
  have hψb : ∀ g h, ψb (g * h) = ψb g * ψb h := by
    intro g h
    obtain ⟨n, hn, he⟩ := hrmul g h
    show ψ (r (g * h)) = ψ (r g) * ψ (r h)
    rw [he, hψm _ (V.mul_mem (hrV g) (hrV h)) _ (hNV hn), hNψ n hn, mul_one,
      hψm _ (hrV g) _ (hrV h)]
  have hcomm : ∀ g, Commute D (χ g) := fun g =>
    commute_weight_conjugation p φ E N j D hT hDs hDu (r g) (hnorm _) _ (hcf _)
  have hint := characterTraceMeanIntegral_holds p (ContinuousPadicHoms p N) D m (V ⧸ N.subgroupOf V) χ ψb
    (weightEndomorphismDiagonalizable_holds p F φ E N j D hDs hDu) hcomm hχ hψb
  have hNc : IsClopen (N : Set F) := ⟨Subgroup.isClosed_of_isOpen N hNo, hNo⟩
  have hS : ∀ g, IsClopen {x | (r g)⁻¹ * x ∈ N} := fun g =>
    hNc.preimage (continuous_const.mul continuous_id)
  let f : V ⧸ N.subgroupOf V → LocallyConstant F ℂ_[p] := fun g =>
    LocallyConstant.charFn ℂ_[p] (hS g)
  have hfx : ∀ g x, f g x = if (r g)⁻¹ * x ∈ N then 1 else 0 := by
    intro g x
    simp only [f, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hInd : ∀ g, IsInd p (f g) {x | (r g)⁻¹ * x ∈ N} := by
    intro g x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [hfx]
      exact if_pos hx
    · rw [hfx]
      exact if_neg hx
  have hdec : ψ = ∑ g, ψb g • f g := by
    ext x
    have hev : (∑ g, ψb g • f g) x = ∑ g, ψb g * f g x := by
      have := map_sum (LocallyConstant.evalₗ ℂ_[p] x) (fun g => ψb g • f g) Finset.univ
      simp only [LocallyConstant.evalₗ_apply, LocallyConstant.smul_apply, smul_eq_mul] at this
      exact this
    rw [hev]
    by_cases hx : x ∈ V
    · set g0 : V ⧸ N.subgroupOf V := QuotientGroup.mk ⟨x, hx⟩ with hg0
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf V) (⟨x, hx⟩ : V)
      have hnN : ((n : V) : F) ∈ N := Subgroup.mem_subgroupOf.mp n.2
      have hr0 : r g0 = x * ((n : V) : F) := by
        show ((Quotient.out g0 : V) : F) = _
        rw [hg0, hn]
        rfl
      rw [Finset.sum_eq_single g0]
      · rw [hfx, if_pos (by rw [hr0, mul_inv_rev, inv_mul_cancel_right]; exact N.inv_mem hnN),
          mul_one]
        show ψ x = ψ (r g0)
        rw [hr0, hψm _ hx _ (hNV hnN), hNψ _ hnN, mul_one]
      · intro g _ hg
        rw [hfx, if_neg, mul_zero]
        intro hmem
        apply hg
        rw [← hmk g, hg0]
        apply QuotientGroup.eq.mpr
        rw [Subgroup.mem_subgroupOf]
        exact hmem
      · intro h
        exact absurd (Finset.mem_univ g0) h
    · rw [hψ0 x hx]
      refine (Finset.sum_eq_zero fun g _ => ?_).symm
      rw [hfx, if_neg, mul_zero]
      intro hmem
      apply hx
      have := V.mul_mem (hrV g) (hNV hmem)
      rwa [mul_inv_cancel_left] at this
  have hQ : ∀ g, Q (f g) = algebraMap ℚ_[p] ℂ_[p]
      (LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * χ g) / (N.index : ℚ_[p])) :=
    fun g => hPin N hNo (r g) (hnorm _) j W D (cf (r g)) hK hDs (hcf _) (f g) (hInd g)
  have hVi : (V.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Subgroup.finiteIndex_iff.mp hVf)
  have hGi : (Fintype.card (V ⧸ N.subgroupOf V) : ℂ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNi : (N.index : ℂ_[p]) = (Fintype.card (V ⧸ N.subgroupOf V) : ℂ_[p]) * V.index := by
    rw [hcard, ← hrel, Nat.cast_mul]
  have heq : (V.index : ℂ_[p]) * Q ψ = ((Fintype.card (V ⧸ N.subgroupOf V) : ℂ_[p]))⁻¹ *
      ∑ g, ψb g * algebraMap ℚ_[p] ℂ_[p]
        (LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * χ g)) := by
    conv_lhs => rw [hdec]
    simp only [map_sum, map_smul, smul_eq_mul, hQ, map_div₀, map_natCast, hNi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    field_simp
  rw [heq]
  exact hint

end
end AbsoluteGrothendieck.SecondMomentModules
