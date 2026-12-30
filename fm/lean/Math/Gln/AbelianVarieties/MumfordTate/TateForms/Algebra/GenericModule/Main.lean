import Mathlib
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.GenericModule.RegularRepresentation
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.GenericModule.NonvanishingPoint
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.GenericModule.VandermondeUnit

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

theorem genMod {K V S S₀ Ω β : Type} [Field K] [CharZero K] [Fintype V] [DecidableEq V] [CommRing S] [IsDomain S] [CommRing S₀] [Field Ω]
    [Fintype β] [DecidableEq β] [Nonempty β] (y : MvPolynomial V K →+* S) (hy : y.FiniteType) (fr : β → S)
    (ind : ∀ p : β → MvPolynomial V K, ∑ i, y (p i) * fr i = 0 → p = 0)
    (sp : ∀ f, ∃ q ≠ 0, ∃ p : β → MvPolynomial V K, y q * f = ∑ i, y (p i) * fr i)
    (C : S₀ →+* S) (hC : Function.Injective C) (ev : S₀ →+* Ω) (hev : Function.Injective ev) (T : Set Ω) (hT : T.Finite)
    (hT' : T ⊆ Subfield.closure (Set.range ev)) (e : V → ℕ) :
    ∃ (ψ : S →+* Matrix (β × ∀ v, Fin (e v)) (β × ∀ v, Fin (e v)) K) (w : (β × ∀ v, Fin (e v)) → K) (B : Subring Ω) (h : ∀ f, ev f ∈ B)
      (Λ : B →+* Matrix (β × ∀ v, Fin (e v)) (β × ∀ v, Fin (e v)) K), T ⊆ B ∧ (∀ r, ψ (y (.C r)) = r • 1) ∧ (∀ f, Λ ⟨ev f, h f⟩ = ψ (C f)) ∧
      IsUnit (Matrix.of fun z x : β × ∀ v, Fin (e v) =>
        (ψ (fr x.1 * y (.monomial (Finsupp.equivFunOnFinite.symm fun v => (x.2 v : ℕ)) 1)) *ᵥ w) z) := by
  classical
  haveI : IsDomain S₀ := hev.isDomain ev
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨ρ, Φ, c, hρy, hΦ, hρc⟩ := exists_regular_representation_fractionRing y fr ind sp C hC
  letI : Algebra (MvPolynomial V K) S := y.toAlgebra
  obtain ⟨G, hG⟩ := (hy : Algebra.FiniteType (MvPolynomial V K) S).out
  let j : FractionRing S₀ →+* Ω := IsFractionRing.lift hev
  have hTj : ∀ t ∈ T, ∃ u, j u = t := by
    intro t ht
    have hle : Subfield.closure (Set.range ev) ≤ j.fieldRange := by
      rw [Subfield.closure_le]
      rintro _ ⟨f, rfl⟩
      exact ⟨algebraMap S₀ _ f, IsFractionRing.lift_algebraMap hev f⟩
    exact hle (hT' ht)
  choose! u hu using hTj
  let fam : (↥G × β × β) ⊕ (↥hT.toFinset × β × β) ⊕ β → FractionRing (MvPolynomial V K) :=
    fun z => match z with
    | .inl ⟨g, i, i'⟩ => ρ g i i'
    | .inr (.inl ⟨t, i, i'⟩) => Φ (u t) i i'
    | .inr (.inr i) => c i
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (MvPolynomial V K))
    Finset.univ fam
  have hD0 : (D : MvPolynomial V K) ≠ 0 := nonZeroDivisors.coe_ne_zero D
  obtain ⟨a, ha⟩ := exists_point_eval_translates_ne_zero (D : MvPolynomial V K) hD0
    (fun (s : ∀ v, Fin (e v)) v => ((s v : ℕ) : K))
  let pt : (∀ v, Fin (e v)) → V → K := fun s v => a v + ((s v : ℕ) : K)
  have hDu : IsUnit (algebraMap (MvPolynomial V K) (FractionRing (MvPolynomial V K)) D) :=
    IsUnit.mk0 _ (fun h => hD0 (IsFractionRing.to_map_eq_zero_iff.mp h))
  let ιD : Localization.Away (D : MvPolynomial V K) →+* FractionRing (MvPolynomial V K) :=
    IsLocalization.Away.lift (S := Localization.Away (D : MvPolynomial V K)) (D : MvPolynomial V K) hDu
  have hιDa : ∀ p, ιD (algebraMap _ _ p) = algebraMap _ (FractionRing (MvPolynomial V K)) p :=
    fun p => IsLocalization.lift_eq _ _
  have hιD : Function.Injective ιD := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (D : MvPolynomial V K))]
    intro p q
    rw [hιDa, hιDa, (IsLocalization.injective (Localization.Away (D : MvPolynomial V K))
        (powers_le_nonZeroDivisors_of_noZeroDivisors hD0)).eq_iff,
      (IsFractionRing.injective (MvPolynomial V K) (FractionRing (MvPolynomial V K))).eq_iff]
  have hmemD : ∀ z, fam z ∈ ιD.range := by
    intro z
    obtain ⟨p, hp⟩ := hD z (Finset.mem_univ z)
    refine ⟨IsLocalization.mk' (Localization.Away (D : MvPolynomial V K)) p
      (⟨D, Submonoid.mem_powers _⟩ : Submonoid.powers (D : MvPolynomial V K)), ?_⟩
    exact (IsLocalization.lift_mk'_spec _ _ _ _).mpr (by rw [hp, Algebra.smul_def])
  have hevu : ∀ s, IsUnit (MvPolynomial.eval (pt s) (D : MvPolynomial V K)) := fun s => IsUnit.mk0 _ (ha s)
  let evs : (∀ v, Fin (e v)) → Localization.Away (D : MvPolynomial V K) →+* K := fun s =>
    IsLocalization.Away.lift (S := Localization.Away (D : MvPolynomial V K)) (D : MvPolynomial V K) (hevu s)
  have hevs : ∀ s p, evs s (algebraMap _ _ p) = MvPolynomial.eval (pt s) p :=
    fun s p => IsLocalization.lift_eq _ _
  let Rm : Subring (Matrix β β (FractionRing (MvPolynomial V K))) := (ιD.mapMatrix).range
  have hRm : ∀ M : Matrix β β (FractionRing (MvPolynomial V K)), (∀ i j, M i j ∈ ιD.range) → M ∈ Rm := by
    intro M hM
    choose N hN using hM
    exact ⟨Matrix.of N, by ext i j; simp [RingHom.mapMatrix_apply, hN]⟩
  let eqv : Matrix β β (Localization.Away (D : MvPolynomial V K)) ≃+* Rm :=
    RingEquiv.ofBijective (ιD.mapMatrix).rangeRestrict
      ⟨fun x x' h => Matrix.map_injective hιD (congrArg Subtype.val h),
        RingHom.rangeRestrict_surjective _⟩
  have heqv : ∀ M : Rm, (eqv.symm M).map ιD = M := by
    intro M
    have := congrArg Subtype.val (eqv.apply_symm_apply M)
    exact this
  let Λk : Rm →+* Matrix (β × ∀ v, Fin (e v)) (β × ∀ v, Fin (e v)) K :=
    (Matrix.blockDiagonalRingHom β (∀ v, Fin (e v)) K).comp
      ((Pi.ringHom fun s => (evs s).mapMatrix).comp eqv.symm.toRingHom)
  have hΛk : ∀ M, Λk M = Matrix.blockDiagonal fun s => (eqv.symm M).map (evs s) := fun M => rfl
  have hSR : ∀ f, ρ f ∈ Rm := by
    intro f
    have hf : f ∈ (Algebra.adjoin (MvPolynomial V K) (G : Set S)).toSubring := by
      rw [hG]; exact Algebra.mem_top (R := MvPolynomial V K)
    rw [Algebra.adjoin_eq_ring_closure (R := MvPolynomial V K)] at hf
    refine (Subring.closure_le (t := Rm.comap ρ)).mpr ?_ hf
    rintro _ (⟨p, rfl⟩ | hg)
    · show ρ (y p) ∈ Rm
      rw [hρy]
      exact ⟨Matrix.diagonal fun _ => algebraMap _ _ p, by
        simp [RingHom.mapMatrix_apply, Matrix.diagonal_map, hιDa]⟩
    · exact hRm _ fun i i' => hmemD (.inl ⟨⟨_, hg⟩, i, i'⟩)
  let ψ : S →+* Matrix (β × ∀ v, Fin (e v)) (β × ∀ v, Fin (e v)) K := Λk.comp (ρ.codRestrict Rm hSR)
  have hψ : ∀ f, ψ f = Λk ⟨ρ f, hSR f⟩ := fun f => rfl
  let B' : Subring (FractionRing S₀) := Rm.comap Φ
  let eqB := B'.equivMapOfInjective j j.injective
  let Λ : B'.map j →+* Matrix (β × ∀ v, Fin (e v)) (β × ∀ v, Fin (e v)) K :=
    (Λk.comp (Φ.restrict B' Rm fun x hx => hx)).comp eqB.symm.toRingHom
  have hB' : ∀ f, algebraMap S₀ (FractionRing S₀) f ∈ B' := by
    intro f
    show Φ _ ∈ Rm
    rw [hΦ]; exact hSR _
  have hmem : ∀ f, ev f ∈ B'.map j := fun f => ⟨_, hB' f, IsFractionRing.lift_algebraMap hev f⟩
  choose cA hcA using fun i => hmemD (.inr (.inr i))
  refine ⟨ψ, fun z => evs z.2 (cA z.1), B'.map j, hmem, Λ, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨u t, hRm _ fun i i' => hmemD (.inr (.inl ⟨⟨t, hT.mem_toFinset.mpr ht⟩, i, i'⟩)), hu t ht⟩
  · intro r
    have h1 : eqv.symm ⟨ρ (y (MvPolynomial.C r)), hSR _⟩
        = Matrix.diagonal fun _ => algebraMap (MvPolynomial V K) (Localization.Away (D : MvPolynomial V K))
          (MvPolynomial.C r) := by
      apply Matrix.map_injective hιD
      simp only
      rw [heqv]
      simp [hρy, Matrix.diagonal_map, hιDa]
    rw [hψ, hΛk, h1]
    ext ⟨i, s⟩ ⟨i', s'⟩
    by_cases hs : s = s'
    · subst hs
      by_cases hi : i = i'
      · subst hi; simp [Matrix.blockDiagonal_apply, hevs]
      · simp [Matrix.blockDiagonal_apply, hi]
    · simp [Matrix.blockDiagonal_apply, hs]
  · intro f
    have h2 : eqB.symm ⟨ev f, hmem f⟩ = ⟨algebraMap S₀ _ f, hB' f⟩ := by
      rw [RingEquiv.symm_apply_eq]
      apply Subtype.ext
      simp [eqB, Subring.coe_equivMapOfInjective_apply, j, IsFractionRing.lift_algebraMap]
    show Λk (Φ.restrict B' Rm _ (eqB.symm ⟨ev f, hmem f⟩)) = ψ (C f)
    rw [h2, hψ]
    congr 1
    apply Subtype.ext
    exact hΦ f
  · apply isUnit_block_vandermonde e a
    intro i s x m
    simp only [Matrix.of_apply]
    generalize (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun v => (m v : ℕ)) 1 : MvPolynomial V K) = p
    have hc' : (ιD ∘ cA) = c := funext hcA
    have hXc : (eqv.symm ⟨ρ (fr x * y p), hSR _⟩) *ᵥ cA
        = Pi.single x (algebraMap (MvPolynomial V K) (Localization.Away (D : MvPolynomial V K)) p) := by
      funext i'
      apply hιD
      rw [RingHom.map_mulVec, heqv, hc', hρc x p]
      by_cases hix : i' = x
      · subst hix; simp [hιDa]
      · simp [Pi.single_eq_of_ne hix]
    rw [hψ, hΛk, blockDiagonal_mulVec_apply₂]
    have h4 := RingHom.map_mulVec (evs s) (eqv.symm ⟨ρ (fr x * y p), hSR _⟩) cA i
    rw [hXc] at h4
    refine Eq.trans h4.symm ?_
    by_cases hix : i = x
    · subst hix; simp [hevs, pt]
    · simp [Pi.single_eq_of_ne hix, hix]

end MumfordTateTateForms.LU
