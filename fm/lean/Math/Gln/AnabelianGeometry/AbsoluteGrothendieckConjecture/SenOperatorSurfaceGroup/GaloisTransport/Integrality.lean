import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.GroupEigenspaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.GaloisTransport.IdempotentTraces

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

theorem conjOp_spec_of_exists₂ {N : Subgroup F} {d : F} (h : ∃ c, CSpecC p N d c) :
    CSpecC p N d (ConjOp p N d) := by
  rw [ConjOp, dif_pos h]; exact h.choose_spec

theorem senOp_spec_of_exists₂ {ρ : H0 →* MulAut F} {N : Subgroup F} (h : ∃ Th, ThSpec p ρ N Th) :
    ThSpec p ρ N (SenOp p ρ N) := by
  rw [SenOp, dif_pos h]; exact h.choose_spec

theorem continuousHom_apply_conj {N : Subgroup F} (φ : ContinuousPadicComplexHoms p N) (m y : N) :
    (φ : N → ℂ_[p]) (m * y * m⁻¹) = (φ : N → ℂ_[p]) y := by
  have h := φ.2.2
  have h1 : (φ : N → ℂ_[p]) 1 = 0 := by
    have := h 1 1
    rw [mul_one] at this
    linear_combination -this
  have hinv : (φ : N → ℂ_[p]) m⁻¹ = -(φ : N → ℂ_[p]) m := by
    have := h m m⁻¹
    rw [mul_inv_cancel, h1] at this
    linear_combination -this
  rw [h, h, hinv]
  ring

theorem conjOp_mul_of_mem₂ {N : Subgroup F} (hN : N.Normal) (hex : ∀ d : F, ∃ c, CSpecC p N d c)
    (hun : ∀ d c c', CSpecC p N d c → CSpecC p N d c' → c = c') (d n : F) (hn : n ∈ N) :
    ConjOp p N (d * n) = ConjOp p N d := by
  refine hun (d * n) _ _ (conjOp_spec_of_exists₂ p (hex _)) ?_
  intro φ x y hy
  rw [conjOp_spec_of_exists₂ p (hex d) φ x ⟨d * x * d⁻¹, hN.conj_mem _ x.2 d⟩ rfl]
  have hm : d * n * d⁻¹ ∈ N := hN.conj_mem n hn d
  have : y = (⟨d * n * d⁻¹, hm⟩ : N) * ⟨d * x * d⁻¹, hN.conj_mem _ x.2 d⟩ *
      (⟨d * n * d⁻¹, hm⟩ : N)⁻¹ := by
    apply Subtype.ext
    rw [hy]
    show d * n * (x : F) * (d * n)⁻¹ = d * n * d⁻¹ * (d * x * d⁻¹) * (d * n * d⁻¹)⁻¹
    group
  rw [this, continuousHom_apply_conj]

theorem conjOp_mul_conjOp₂ {N : Subgroup F} (hN : N.Normal) (hex : ∀ d : F, ∃ c, CSpecC p N d c)
    (hun : ∀ d c c', CSpecC p N d c → CSpecC p N d c' → c = c') (a b : F) :
    ConjOp p N a * ConjOp p N b = ConjOp p N (b * a) := by
  refine hun (b * a) _ _ ?_ (conjOp_spec_of_exists₂ p (hex _))
  intro φ x y hy
  rw [Module.End.mul_apply, conjOp_spec_of_exists₂ p (hex a) _ x ⟨a * x * a⁻¹, hN.conj_mem _ x.2 a⟩ rfl]
  refine conjOp_spec_of_exists₂ p (hex b) φ _ y ?_
  rw [hy]
  show b * a * (x : F) * (b * a)⁻¹ = b * (a * x * a⁻¹) * b⁻¹
  group

theorem character_eq_of_inv_mul_mem₂ {V N : Subgroup F} {ψ : LocallyConstant F ℂ_[p]} (hψ : IsChr p V ψ)
    (hNV : N ≤ V) (hN1 : ∀ n ∈ N, ψ n = 1) {a b : F} (hab : a⁻¹ * b ∈ N) : ψ b = ψ a := by
  have hb : b = a * (a⁻¹ * b) := by group
  by_cases ha : a ∈ V
  · rw [hb, hψ.2.2 a ha _ (hNV hab), hN1 _ hab, mul_one]
  · have hb' : b ∉ V := fun h => ha (by
      have := V.mul_mem h (V.inv_mem (hNV hab))
      simpa using this)
    rw [hψ.1 a ha, hψ.1 b hb']

def characterKernelSubgroup₂ (V : Subgroup F) (ψ : LocallyConstant F ℂ_[p]) (hψ : IsChr p V ψ) : Subgroup F where
  carrier := {x | x ∈ V ∧ ψ x = 1}
  mul_mem' := by
    rintro x y ⟨hx, hx1⟩ ⟨hy, hy1⟩
    exact ⟨V.mul_mem hx hy, by rw [hψ.2.2 x hx y hy, hx1, hy1, mul_one]⟩
  one_mem' := ⟨V.one_mem, hψ.2.1⟩
  inv_mem' := by
    rintro x ⟨hx, hx1⟩
    refine ⟨V.inv_mem hx, ?_⟩
    have := hψ.2.2 x hx x⁻¹ (V.inv_mem hx)
    rw [mul_inv_cancel, hψ.2.1, hx1, one_mul] at this
    exact this.symm

end

theorem inPadicInt_index_mul_distribution_char {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] (ρ : H0 →* MulAut F) (j : ℕ) (Q : Dist p F)
    (hQ : IsMomentDistribution p ρ j Q) (V : Subgroup F) (ψ : LocallyConstant F ℂ_[p]) (hψ : IsChr p V ψ)
    (N : Subgroup F) (hNn : N.Normal) (hNo : IsOpen (N : Set F)) (hNV : N ≤ V)
    (hN1 : ∀ n ∈ N, ψ n = 1) (hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hTh : ∃ Th, ThSpec p ρ N Th)
    (hSx : ∃ S : Finset ℤ, ∀ Th, ThSpec p ρ N Th → aeval Th (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0)
    (hc : ∀ d : F, (∃ c, CSpecC p N d c) ∧ (∀ c c', CSpecC p N d c → CSpecC p N d c' → c = c') ∧
        ∀ Th c, ThSpec p ρ N Th → CSpecC p N d c → Th * c = c * Th) :
    InPadicInt p ((V.index : ℂ_[p]) * Q ψ) := by
  classical
  haveI := hfd
  have hex : ∀ d : F, ∃ c, CSpecC p N d c := fun d => (hc d).1
  have hun : ∀ d c c', CSpecC p N d c → CSpecC p N d c' → c = c' := fun d => (hc d).2.1
  have hThs : ThSpec p ρ N (SenOp p ρ N) := senOp_spec_of_exists₂ p hTh
  have hThc : ∀ d, SenOp p ρ N * ConjOp p N d = ConjOp p N d * SenOp p ρ N :=
    fun d => (hc d).2.2 _ _ hThs (conjOp_spec_of_exists₂ p (hex d))
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  obtain ⟨r, hmk⟩ : ∃ r : F ⧸ N → F, ∀ g, ((r g : F) : F ⧸ N) = g :=
    ⟨fun g => Quotient.out g, fun g => QuotientGroup.out_eq' g⟩
  have hNc : IsClopen (N : Set F) := ⟨Subgroup.isClosed_of_isOpen N hNo, hNo⟩
  have hS' : ∀ a : F, IsClopen {x | a⁻¹ * x ∈ N} := fun a =>
    hNc.preimage (continuous_const.mul continuous_id)
  let f : F → LocallyConstant F ℂ_[p] := fun a => LocallyConstant.charFn ℂ_[p] (hS' a)
  have hfx : ∀ a x, f a x = if a⁻¹ * x ∈ N then 1 else 0 := by
    intro a x
    simp only [f, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hInd : ∀ a, IsInd p (f a) {x | a⁻¹ * x ∈ N} := by
    intro a x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [hfx]; exact if_pos hx
    · rw [hfx]; exact if_neg hx
  have hdec : ψ = ∑ g, ψ (r g) • f (r g) := by
    ext x
    have hev : (∑ g, ψ (r g) • f (r g)) x = ∑ g, ψ (r g) * f (r g) x := by
      have := map_sum (LocallyConstant.evalₗ ℂ_[p] x) (fun g => ψ (r g) • f (r g)) Finset.univ
      simp only [LocallyConstant.evalₗ_apply, LocallyConstant.smul_apply, smul_eq_mul] at this
      exact this
    rw [hev, Finset.sum_eq_single ((x : F ⧸ N))]
    · have hmem : (r (x : F ⧸ N))⁻¹ * x ∈ N := QuotientGroup.eq.mp (hmk _)
      rw [hfx, if_pos hmem, mul_one]
      exact character_eq_of_inv_mul_mem₂ p hψ hNV hN1 hmem
    · intro g _ hg
      rw [hfx, if_neg, mul_zero]
      intro hmem
      exact hg ((hmk g).symm.trans (QuotientGroup.eq.mpr hmem))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQψ : Q ψ = ∑ g, ψ (r g) * cosetMoment p ρ j N (r g) := by
    conv_lhs => rw [hdec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, smul_eq_mul, hQ N hNn hNo (r g) (f (r g)) (hInd _)]
  have htr : ∑ g, ψ (r g) * cosetMoment p ρ j N (r g) = (N.index : ℂ_[p])⁻¹ *
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (SenOp p ρ N ^ j * ∑ g, ψ (r g) • ConjOp p N (r g)) := by
    simp only [cosetMoment, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  have hT : ∀ a b : F, a⁻¹ * b ∈ N → ψ b • ConjOp p N b = ψ a • ConjOp p N a := by
    intro a b hab
    have hb : b = a * (a⁻¹ * b) := by group
    rw [character_eq_of_inv_mul_mem₂ p hψ hNV hN1 hab, hb, conjOp_mul_of_mem₂ p hNn hex hun a _ hab]
  have hterm : ∀ a b : F ⧸ N, (ψ (r a) • ConjOp p N (r a)) * (ψ (r b) • ConjOp p N (r b)) =
      if r b ∈ V then ψ (r (b * a)) • ConjOp p N (r (b * a)) else 0 := by
    intro a b
    rw [smul_mul_smul_comm, conjOp_mul_conjOp₂ p hNn hex hun]
    split_ifs with hb
    · have hpsi : ψ (r a) * ψ (r b) = ψ (r b * r a) := by
        by_cases ha : r a ∈ V
        · rw [hψ.2.2 _ hb _ ha, mul_comm]
        · have hba : r b * r a ∉ V := fun h => ha (by
            have := V.mul_mem (V.inv_mem hb) h
            simpa using this)
          rw [hψ.1 _ ha, hψ.1 _ hba, zero_mul]
      rw [hpsi]
      have hmem : (r (b * a))⁻¹ * (r b * r a) ∈ N :=
        QuotientGroup.eq.mp (by rw [QuotientGroup.mk_mul, hmk, hmk, hmk])
      exact hT _ _ hmem
    · rw [hψ.1 _ hb, mul_zero, zero_smul]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (Finset.univ.filter fun g : F ⧸ N => r g ∈ V).card := ⟨_, rfl⟩
  have hEE : (∑ g, ψ (r g) • ConjOp p N (r g)) * (∑ g, ψ (r g) • ConjOp p N (r g)) =
      (n : ℂ_[p]) • ∑ g, ψ (r g) • ConjOp p N (r g) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    simp_rw [hterm]
    have hinner : ∀ b : F ⧸ N, (∑ a : F ⧸ N, if r b ∈ V then
        ψ (r (b * a)) • ConjOp p N (r (b * a)) else 0) =
        if r b ∈ V then ∑ g, ψ (r g) • ConjOp p N (r g) else 0 := by
      intro b
      split_ifs
      · exact Equiv.sum_comp (Equiv.mulLeft b) (fun g => ψ (r g) • ConjOp p N (r g))
      · simp
    rw [Finset.sum_congr rfl fun b _ => hinner b, ← Finset.sum_filter, Finset.sum_const, hn,
      Nat.cast_smul_eq_nsmul]
  have hcard : n * V.index = N.index := by
    have hmem : ∀ g, g ∈ V.map (QuotientGroup.mk' N) ↔ r g ∈ V := by
      intro g
      constructor
      · rintro ⟨v, hv, hvg⟩
        have h1 : v⁻¹ * r g ∈ N := QuotientGroup.eq.mp (by rw [hmk]; exact hvg)
        have := V.mul_mem hv (hNV h1)
        simpa using this
      · intro h
        exact ⟨r g, h, hmk g⟩
    have h1 := Subgroup.card_mul_index (V.map (QuotientGroup.mk' N))
    rw [Subgroup.index_map_eq V (QuotientGroup.mk'_surjective N)
      (by rw [QuotientGroup.ker_mk']; exact hNV)] at h1
    have h3 : Nat.card (V.map (QuotientGroup.mk' N)) = n := by
      rw [hn]
      calc Nat.card (V.map (QuotientGroup.mk' N)) = Nat.card {g // r g ∈ V} :=
            Nat.card_congr (Equiv.subtypeEquivRight hmem)
        _ = Fintype.card {g // r g ∈ V} := Nat.card_eq_fintype_card
        _ = _ := Fintype.card_subtype _
    rw [← h3, h1]
    rfl
  have hNi : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hn0 : (n : ℂ_[p]) ≠ 0 := by
    intro h0
    have : n = 0 := by exact_mod_cast h0
    rw [this, zero_mul] at hcard
    exact hNi hcard.symm
  have hV0 : (V.index : ℂ_[p]) ≠ 0 := by
    intro h0
    have : V.index = 0 := by exact_mod_cast h0
    rw [this, mul_zero] at hcard
    exact hNi hcard.symm
  set E := ∑ g, ψ (r g) • ConjOp p N (r g) with hEdef
  have he : ((n : ℂ_[p])⁻¹ • E) * ((n : ℂ_[p])⁻¹ • E) = (n : ℂ_[p])⁻¹ • E := by
    rw [smul_mul_smul_comm, hEE, smul_smul]
    congr 1
    field_simp
  have hAe : SenOp p ρ N * ((n : ℂ_[p])⁻¹ • E) = ((n : ℂ_[p])⁻¹ • E) * SenOp p ρ N := by
    rw [mul_smul_comm, smul_mul_assoc, hEdef, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, hThc]
  obtain ⟨S, hS⟩ := hSx
  obtain ⟨m, hm⟩ := exists_trace_pow_mul_idempotent_eq_intCast₂ (SenOp p ρ N) ((n : ℂ_[p])⁻¹ • E) S (hS _ hThs) he hAe j
  have key : (V.index : ℂ_[p]) * Q ψ =
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (SenOp p ρ N ^ j * ((n : ℂ_[p])⁻¹ • E)) := by
    rw [hQψ, htr, mul_smul_comm, map_smul, smul_eq_mul, ← hcard]
    push_cast
    field_simp
  refine ⟨(m : ℤ_[p]), ?_⟩
  rw [key, hm]
  simp

theorem link_main (hTH : SurfaceSenOperatorExists p) : SurfaceCharacterTransformIntegral p := by
  intro H0 F _ _ _ _ _ _ ρ hG j Q hQ V hV ψ hψ
  have hKo : IsOpen ((characterKernelSubgroup₂ p V ψ hψ : Subgroup F) : Set F) :=
    hV.inter (ψ.isLocallyConstant.isOpen_fiber 1)
  obtain ⟨hNo, hNn, hNK⟩ := normalCore_isOpen_normal_le (characterKernelSubgroup₂ p V ψ hψ) hKo
  obtain ⟨hfd, hTh, -, hSx, hc⟩ := hTH H0 F ρ hG _ hNn hNo
  exact inPadicInt_index_mul_distribution_char p ρ j Q hQ V ψ hψ _ hNn hNo (fun x hx => (hNK hx).1) (fun x hx => (hNK hx).2)
    hfd hTh hSx hc

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
