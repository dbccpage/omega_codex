import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.IsotypicHoms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.Integrality

namespace AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem id_E_apply {N : Subgroup F} (hN : N.Normal) (hex : ∀ d : F, ∃ c, CSpecC p N d c)
    {ι : Type} [Fintype ι] (a : ι → F) (c : ι → ℂ_[p]) (φ : ContinuousPadicComplexHoms p N) (x : N) :
    (((∑ i, c i • ConjOp p N (a i)) φ : ContinuousPadicComplexHoms p N) : N → ℂ_[p]) x =
      ∑ i, c i * (φ : N → ℂ_[p]) ⟨a i * x * (a i)⁻¹, hN.conj_mem _ x.2 _⟩ := by
  rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    conjOp_spec_of_exists p (hex (a i)) φ x ⟨a i * x * (a i)⁻¹, hN.conj_mem _ x.2 _⟩ rfl]

theorem id_conj_mul {N : Subgroup F} (hN : N.Normal) (φ : ContinuousPadicComplexHoms p N) (a m : F) (hm : m ∈ N)
    (x : N) :
    (φ : N → ℂ_[p]) ⟨a * m * x * (a * m)⁻¹, hN.conj_mem _ x.2 _⟩ =
      (φ : N → ℂ_[p]) ⟨a * x * a⁻¹, hN.conj_mem _ x.2 _⟩ := by
  have hm' : a * m * a⁻¹ ∈ N := hN.conj_mem m hm a
  have : (⟨a * m * x * (a * m)⁻¹, hN.conj_mem _ x.2 _⟩ : N) =
      (⟨a * m * a⁻¹, hm'⟩ : N) * ⟨a * x * a⁻¹, hN.conj_mem _ x.2 _⟩ *
        (⟨a * m * a⁻¹, hm'⟩ : N)⁻¹ := by
    apply Subtype.ext
    show a * m * (x : F) * (a * m)⁻¹ = a * m * a⁻¹ * (a * x * a⁻¹) * (a * m * a⁻¹)⁻¹
    group
  rw [this, continuousPadicComplexHoms_apply_conj]

theorem id_sum_shift {N : Subgroup F} [N.Normal] [Fintype (F ⧸ N)] (r : F ⧸ N → F)
    (hmk : ∀ g, ((r g : F) : F ⧸ N) = g) (T : F → ℂ_[p])
    (hT : ∀ a m, m ∈ N → T (a * m) = T a) (w : F) :
    ∑ g, T (r g * w) = ∑ g, T (r g) := by
  have h1 : ∀ g, T (r g * w) = T (r (g * (w : F ⧸ N))) := by
    intro g
    have hmem : (r (g * (w : F ⧸ N)))⁻¹ * (r g * w) ∈ N :=
      QuotientGroup.eq.mp (by rw [QuotientGroup.mk_mul, hmk, hmk])
    have := hT (r (g * (w : F ⧸ N))) _ hmem
    rw [mul_inv_cancel_left] at this
    exact this
  simp_rw [h1]
  exact Equiv.sum_comp (Equiv.mulRight (w : F ⧸ N)) (fun g => T (r g))

end

theorem id_key {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] (ρ : H0 →* MulAut F) (j : ℕ) (Q : Dist p F)
    (hQ : IsMomentDistribution p ρ j Q) (V : Subgroup F) (ψ : LocallyConstant F ℂ_[p]) (hψ : IsChr p V ψ)
    (N : Subgroup F) (hNn : N.Normal) (hNo : IsOpen (N : Set F)) (hNV : N ≤ V)
    (hN1 : ∀ n ∈ N, ψ n = 1)
    (hc : ∀ d : F, (∃ c, CSpecC p N d c) ∧ (∀ c c', CSpecC p N d c → CSpecC p N d c' → c = c')) :
    ∃ e : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N),
      (V.index : ℂ_[p]) * Q ψ = LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (SenOp p ρ N ^ j * e) ∧
      (∀ φ, idW p V N ψ (e φ)) ∧ (∀ φ, idW p V N ψ φ → e φ = φ) := by
  classical
  have hex : ∀ d : F, ∃ c, CSpecC p N d c := fun d => (hc d).1
  haveI := hNn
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
      exact isChr_apply_eq_of_inv_mul_mem p hψ hNV hN1 hmem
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
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (Finset.univ.filter fun g : F ⧸ N => r g ∈ V).card := ⟨_, rfl⟩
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
  have key : (V.index : ℂ_[p]) * Q ψ =
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (SenOp p ρ N ^ j * ((n : ℂ_[p])⁻¹ • E)) := by
    rw [hQψ, htr, mul_smul_comm, map_smul, smul_eq_mul, ← hcard]
    push_cast
    field_simp
  have happ : ∀ (φ : ContinuousPadicComplexHoms p N) (x : N), ((((n : ℂ_[p])⁻¹ • E) φ : ContinuousPadicComplexHoms p N) : N → ℂ_[p]) x =
      (n : ℂ_[p])⁻¹ * ∑ g, ψ (r g) * (φ : N → ℂ_[p]) ⟨r g * x * (r g)⁻¹, hNn.conj_mem _ x.2 _⟩ := by
    intro φ x
    rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hEdef,
      id_E_apply p hNn hex]
  refine ⟨(n : ℂ_[p])⁻¹ • E, key, ?_, ?_⟩
  · intro φ v hv x y hy
    rw [happ, happ, mul_left_comm]
    congr 1
    set T : F → ℂ_[p] := fun a => ψ a * (φ : N → ℂ_[p]) ⟨a * x * a⁻¹, hNn.conj_mem _ x.2 _⟩
      with hTdef
    have hT : ∀ a m, m ∈ N → T (a * m) = T a := by
      intro a m hm
      simp only [hTdef]
      rw [id_conj_mul p hNn φ a m hm x]
      congr 1
      exact isChr_apply_eq_of_inv_mul_mem p hψ hNV hN1 (by rw [inv_mul_cancel_left]; exact hm)
    rw [Finset.mul_sum, ← id_sum_shift p r hmk T hT v]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [hTdef]
    have hψm : ψ v * ψ (r g) = ψ (r g * v) := by
      by_cases hg : r g ∈ V
      · rw [hψ.2.2 _ hg _ hv, mul_comm]
      · have hgv : r g * v ∉ V := fun h => hg (by
          have := V.mul_mem h (V.inv_mem hv)
          simpa using this)
        rw [hψ.1 _ hg, hψ.1 _ hgv, mul_zero]
    have hy' : (⟨r g * y * (r g)⁻¹, hNn.conj_mem _ y.2 _⟩ : N) =
        ⟨r g * v * x * (r g * v)⁻¹, hNn.conj_mem _ x.2 _⟩ := by
      apply Subtype.ext
      show r g * (y : F) * (r g)⁻¹ = r g * v * x * (r g * v)⁻¹
      rw [hy]
      group
    rw [← mul_assoc, hψm, hy']
  · intro φ hφ
    apply Subtype.ext
    funext x
    rw [happ]
    have hterm : ∀ g, ψ (r g) * (φ : N → ℂ_[p]) ⟨r g * x * (r g)⁻¹, hNn.conj_mem _ x.2 _⟩ =
        if r g ∈ V then (φ : N → ℂ_[p]) x else 0 := by
      intro g
      split_ifs with hg
      · exact hφ (r g) hg x _ rfl
      · rw [hψ.1 _ hg, zero_mul]
    rw [Finset.sum_congr rfl fun g _ => hterm g, ← Finset.sum_filter, Finset.sum_const, ← hn,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

end
end AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity
