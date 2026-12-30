import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Valuation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.InertiaPGroup

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.AlmostPurity₂ Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

theorem exists_finite_normal_containing [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC)
    (T : Finset CC) (hT : finsetAlgebraicOver S.FF T) :
    ∃ L : IntermediateField (baseAdjoinAllRoots S r) CC, FiniteDimensional (baseAdjoinAllRoots S r) L ∧
      Normal (baseAdjoinAllRoots S r) L ∧ S.x ∈ L ∧ ∀ t ∈ T, t ∈ L := by
  classical
  have hint : ∀ u ∈ insert S.x T, IsIntegral (baseAdjoinAllRoots S r) u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact isIntegral_generator_baseAdjoinAllRoots S r
    · exact (isAlgebraic_baseAdjoinAllRoots_of_gaussField S r u (hT u hu)).isIntegral
  set f : (baseAdjoinAllRoots S r)[X] := ∏ u ∈ insert S.x T, minpoly (baseAdjoinAllRoots S r) u with hfdef
  have hf0 : f ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun u hu => minpoly.ne_zero (hint u hu))
  have hsp : (f.map (algebraMap (baseAdjoinAllRoots S r) CC)).Splits := IsAlgClosed.splits _
  have hspf := IntermediateField.adjoin_rootSet_isSplittingField hsp
  set L := IntermediateField.adjoin (baseAdjoinAllRoots S r) (f.rootSet CC)
  have hfin : FiniteDimensional (baseAdjoinAllRoots S r) L := Polynomial.IsSplittingField.finiteDimensional L f
  have hnorm : Normal (baseAdjoinAllRoots S r) L := Normal.of_isSplittingField f
  have hmem : ∀ u ∈ insert S.x T, u ∈ L := by
    intro u hu
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨hf0, ?_⟩
    rw [hfdef, map_prod]
    exact Finset.prod_eq_zero hu (minpoly.aeval _ u)
  exact ⟨L, hfin, hnorm, hmem _ (Finset.mem_insert_self _ _),
    fun t ht => hmem t (Finset.mem_insert_of_mem ht)⟩

theorem use_of_trace_lemma [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (S : gaussFieldSetting p CC) (hAP : almostPurityLemma) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (r : Fin S.g → ℕ → CC)
    (hP : hasConstValuesAndPthPowersMod p (negLogNormValuation p CC) (S.C' : Set CC) (baseAdjoinAllRoots S r : Set CC))
    (hI : ∀ (L : IntermediateField (baseAdjoinAllRoots S r) CC), FiniteDimensional (baseAdjoinAllRoots S r) L →
      ∀ (ρ : L ≃ₐ[baseAdjoinAllRoots S r] L) (z : L), ‖((ρ z : L) : CC)‖ = ‖(z : CC)‖)
    (hConst : isRootClosedConstantSet p (negLogNormValuation p CC) (S.C' : Set CC))
    (hGoo : ∀ σ : isometricAutFixing S.FF, σ ∈ kummerKernel S κ ↔ ∀ i n, σ.1 (r i n) = r i n)
    (hExt : ∀ (L : IntermediateField (baseAdjoinAllRoots S r) CC), FiniteDimensional (baseAdjoinAllRoots S r) L →
      ∀ (hx : S.x ∈ L) (ρ : L ≃ₐ[baseAdjoinAllRoots S r] L), ρ ⟨S.x, hx⟩ = ⟨S.x, hx⟩ →
      (∀ z : L, ‖((ρ z : L) : CC)‖ = ‖(z : CC)‖) →
      ∃ σ : isometricAutFixing S.FF, σ ∈ kummerKernel S κ ∧ ∀ z : L, σ.1 (z : CC) = ((ρ z : L) : CC)) :
    hasAlmostSurjectiveTrace S κ := by
  classical
  intro T hT
  obtain ⟨L, hfin, hnorm, hxL, hTL⟩ := exists_finite_normal_containing S r T hT
  have hKL : ∀ a ∈ baseAdjoinAllRoots S r, a ∈ L := fun a ha => L.algebraMap_mem (⟨a, ha⟩ : baseAdjoinAllRoots S r)
  have hC'L : ∀ a ∈ S.C', a ∈ L := fun a ha => hKL a (FF0_le_K S r (gaussFieldSetting_constants_le_baseField S ha))
  let K' : Subfield L := (⊥ : IntermediateField (baseAdjoinAllRoots S r) L).toSubfield
  have : IsGalois (baseAdjoinAllRoots S r) L := isGalois_iff.mpr ⟨inferInstance, hnorm⟩
  have : IsGalois K' L := (isGalois_iff_isGalois_bot).mpr inferInstance
  have : FiniteDimensional K' L :=
    FiniteDimensional.right (baseAdjoinAllRoots S r) (⊥ : IntermediateField (baseAdjoinAllRoots S r) L) L
  let toK : (L ≃ₐ[K'] L) → (L ≃ₐ[baseAdjoinAllRoots S r] L) := fun σ =>
    { σ.toRingEquiv with
      commutes' := fun k => σ.commutes
        (⟨algebraMap (baseAdjoinAllRoots S r) L k, (IntermediateField.mem_bot).mpr ⟨k, rfl⟩⟩ : K') }
  let fromK : (L ≃ₐ[baseAdjoinAllRoots S r] L) → (L ≃ₐ[K'] L) := fun ρ =>
    { ρ.toRingEquiv with
      commutes' := fun k => by
        obtain ⟨k0, hk0⟩ := (IntermediateField.mem_bot).mp k.2
        change ρ (k : L) = (k : L)
        rw [← hk0]; exact ρ.commutes k0 }
  let v' : AddValuation L (WithTop ℝ) := (negLogNormValuation p CC).comap (algebraMap L CC)
  let C : Subfield L := S.C'.comap (algebraMap L CC)
  have hConst' : isRootClosedConstantSet p v' (C : Set L) := by
    obtain ⟨h1, ⟨ζ, hζC, hζ⟩, h3, h4⟩ := hConst
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc n hn
      obtain ⟨d, hdC, hd⟩ := h1 (c : CC) hc n hn
      refine ⟨⟨d, hC'L d hdC⟩, hdC, ?_⟩
      apply Subtype.ext
      rw [IntermediateField.coe_pow]
      exact hd
    · refine ⟨⟨ζ, hC'L ζ hζC⟩, hζC, ?_⟩
      exact IsPrimitiveRoot.of_map_of_injective (f := algebraMap L CC) hζ
        (algebraMap L CC).injective
    · intro q
      obtain ⟨c, hcC, hc⟩ := h3 q
      exact ⟨⟨c, hC'L c hcC⟩, hcC, hc⟩
    · change negLogNormValuation p CC ((algebraMap L CC) (p : L)) = _
      rw [map_natCast]; exact h4
  have hCK : C ≤ K' := by
    intro c hc
    exact (IntermediateField.mem_bot).mpr
      ⟨⟨(c : CC), FF0_le_K S r (gaussFieldSetting_constants_le_baseField S hc)⟩, Subtype.ext rfl⟩
  have hIso : ∀ σ : L ≃ₐ[K'] L, ∀ z, v' (σ z) = v' z := fun σ z =>
    negLogNormValuation_congr (hI L hfin (toK σ) z)
  have hPK' : hasConstValuesAndPthPowersMod p v' (C : Set L) (K' : Set L) := by
    obtain ⟨hval, δ, hδ, hpow⟩ := hP
    refine ⟨?_, δ, hδ, ?_⟩
    · intro z hz hz0
      obtain ⟨k, rfl⟩ := (IntermediateField.mem_bot).mp hz
      have hk0 : (k : CC) ≠ 0 := fun h => hz0 (Subtype.ext h)
      obtain ⟨c, hcC, hc⟩ := hval (k : CC) k.2 hk0
      exact ⟨⟨c, hC'L c hcC⟩, hcC, hc⟩
    · intro a ha hva
      obtain ⟨k, rfl⟩ := (IntermediateField.mem_bot).mp ha
      obtain ⟨y, hyK, hy0, hy⟩ := hpow (k : CC) k.2 hva
      refine ⟨algebraMap (baseAdjoinAllRoots S r) L ⟨y, hyK⟩, (IntermediateField.mem_bot).mpr ⟨_, rfl⟩, hy0, ?_⟩
      change _ ≤ negLogNormValuation p CC (algebraMap L CC
        (algebraMap (baseAdjoinAllRoots S r) L k - (algebraMap (baseAdjoinAllRoots S r) L ⟨y, hyK⟩) ^ p))
      rw [map_sub, map_pow]
      exact hy
  obtain ⟨-, hAPe⟩ := hAP L p v' C K' hConst' hCK hIso hPK'
  obtain ⟨c, hcC, hcv, n, a, b, hab, hid⟩ := hAPe 1 one_pos
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hcv
    exact absurd hcv (not_lt.mpr le_top)
  let xL : L := ⟨S.x, hxL⟩
  let H0 : Finset (L ≃ₐ[K'] L) := Finset.univ.filter (fun σ => σ xL = xL)
  obtain ⟨i0, hi0⟩ := af4_Use_thm K' L v' n a b c hc0 (fun i => (hab i).1)
    (fun σ => hid σ trivial) H0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hlift : ∀ σ : L ≃ₐ[K'] L, ∃ τ : isometricAutFixing S.FF, σ xL = xL →
      (τ ∈ kummerKernel S κ ∧ ∀ z : L, τ.1 (z : CC) = ((σ z : L) : CC)) := by
    intro σ
    by_cases hσ : σ xL = xL
    · obtain ⟨τ, h1, h2⟩ := hExt L hfin hxL (toK σ) hσ (hI L hfin (toK σ))
      exact ⟨τ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun h => absurd h hσ⟩
  choose lift hlift using hlift
  have hinj : ∀ σ ∈ H0, ∀ σ' ∈ H0, lift σ = lift σ' → σ = σ' := by
    intro σ hσ σ' hσ' he
    have h1 := (hlift σ (Finset.mem_filter.mp hσ).2).2
    have h2 := (hlift σ' (Finset.mem_filter.mp hσ').2).2
    refine AlgEquiv.ext fun z => Subtype.ext ?_
    rw [← h1 z, ← h2 z, he]
  have hmap : ∀ σ : CC ≃+* CC, (∀ a ∈ baseAdjoinAllRoots S r, σ a = a) → ∀ z ∈ L, σ z ∈ L := by
    intro σ hσ z hz
    let σK : CC ≃ₐ[baseAdjoinAllRoots S r] CC := { σ with commutes' := fun k => hσ k k.2 }
    have h' : σ z = ((σK.restrictNormal L ⟨z, hz⟩ : L) : CC) :=
      (AlgEquiv.restrictNormal_commutes σK L ⟨z, hz⟩).symm
    rw [h']; exact (σK.restrictNormal L ⟨z, hz⟩).2
  have hfixg : ∀ g ∈ kummerKernel S κ, ∀ a ∈ baseAdjoinAllRoots S r, g.1 a = a := fun g hg =>
    fixes_baseAdjoinAllRoots_of_fixes_roots S r g.1 (fun a ha => g.2.2 a (gaussFieldSetting_FF0_le_FF S ha)) ((hGoo g).mp hg)
  let H : Subgroup (isometricAutFixing S.FF) :=
    { carrier := {h | ∀ z ∈ L, h.1 z = z}
      mul_mem' := fun {h h'} hh hh' z hz => by
        change h.1 (h'.1 z) = z
        rw [hh' z hz, hh z hz]
      one_mem' := fun z _ => rfl
      inv_mem' := fun {h} hh z hz => by
        change h.1.symm z = z
        conv_lhs => rw [← hh z hz]
        exact h.1.symm_apply_apply z }
  refine ⟨H, H0.image lift, ((b i0 : L) : CC), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    exact (hGoo h).mpr (fun i n => hh _ (hKL _ (r_mem_K S r i n)))
  · intro h hh g hg z hz
    have hgK := hfixg g hg
    have hz' : g.1.symm z ∈ L := hmap g.1.symm (fun a ha => by
      conv_lhs => rw [← hgK a ha]
      exact g.1.symm_apply_apply a) z hz
    change g.1 (h.1 (g.1.symm z)) = z
    rw [hh _ hz', g.1.apply_symm_apply]
  · intro h hh t ht; exact hh t (hTL t ht)
  · intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
    exact (hlift σ (Finset.mem_filter.mp hσ).2).1
  · intro g hg
    have hgK := hfixg g hg
    let gK : CC ≃ₐ[baseAdjoinAllRoots S r] CC := { g.1 with commutes' := fun k => hgK k k.2 }
    let σg : L ≃ₐ[K'] L := fromK (gK.restrictNormal L)
    have hσg : ∀ z : L, ((σg z : L) : CC) = g.1 z := fun z =>
      AlgEquiv.restrictNormal_commutes gK L z
    have hσgH : σg ∈ H0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
      rw [hσg]; exact g.2.2 _ (gaussFieldSetting_x_mem_FF S)
    refine ⟨lift σg, ⟨Finset.mem_image_of_mem _ hσgH, ?_⟩, ?_⟩
    · intro z hz
      change (lift σg).1.symm (g.1 z) = z
      have h3 := (hlift σg (Finset.mem_filter.mp hσgH).2).2 ⟨z, hz⟩
      rw [← hσg ⟨z, hz⟩, ← h3]
      exact (lift σg).1.symm_apply_apply z
    · rintro τ ⟨hτ, hτH⟩
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
      have hσ2 := (hlift σ (Finset.mem_filter.mp hσ).2).2
      have he : σ = σg := by
        refine AlgEquiv.ext fun z => Subtype.ext ?_
        have h1 : (lift σ).1.symm (g.1 z) = z := hτH z z.2
        rw [← hσ2 z, hσg z]
        calc (lift σ).1 (z : CC) = (lift σ).1 ((lift σ).1.symm (g.1 z)) := by rw [h1]
          _ = g.1 z := RingEquiv.apply_symm_apply _ _
      rw [he]
  · intro h hh; exact hh _ (b i0).2
  · exact (negLogNormValuation_nonneg_iff _).mp (hab i0).2
  · have hsum : ∑ τ ∈ H0.image lift, τ.1 ((b i0 : L) : CC) =
        algebraMap L CC (∑ σ ∈ H0, σ (b i0)) := by
      rw [Finset.sum_image (fun σ hσ σ' hσ' he => hinj σ hσ σ' hσ' he), map_sum]
      exact Finset.sum_congr rfl fun σ hσ => (hlift σ (Finset.mem_filter.mp hσ).2).2 _
    rw [hsum]
    exact le_of_lt (negLogNormValuation_lt_one (lt_of_le_of_lt hi0 hcv))

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
