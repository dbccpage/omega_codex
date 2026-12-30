import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CoheightDrop
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompleteNakayama
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.KillingVariables
set_option autoImplicit false
set_option maxHeartbeats 800000
open IsLocalRing MvPowerSeries
noncomputable section
namespace ArtinGaloisProofs.CoheightDimension

theorem main : ArtinGalois.ReciprocityTheoremAssembly.NoetherNormalisationAtPrime := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.NoetherNormalisationAtPrime
  intro p _ O _ _ m R _ _ _ _ f hf 𝔭 _ hp𝔭
  have hOc : ArtinSoluble.CA.IsCNL O := isCompleteNoetherianLocal_coefficientRing p O
  have hRc : ArtinSoluble.CA.IsCNL R := ArtinSoluble.CA.isCNL_of_finite_of_isLocalRing f hf
  have hpp : p.Prime := Fact.out
  have hu0 : (p : R) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have hum : (p : R) ∈ maximalIdeal R := le_maximalIdeal Ideal.IsPrime.ne_top' hp𝔭
  have h𝔭m : 𝔭 ≤ maximalIdeal R := le_maximalIdeal Ideal.IsPrime.ne_top'
  obtain ⟨d, -, hd, -, -⟩ := ArtinSoluble.CA.exists_system_of_parameters (R := R) (I := ⊥) bot_le
  have hdR : ringKrullDim R = d := (RingEquiv.quotientBot R).ringKrullDim.symm.trans hd
  have hdu : ringKrullDim (R ⧸ Ideal.span {(p : R)}) + 1 = d := by
    rw [← hdR]
    refine ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson
      (fun a b h => mul_left_cancel₀ hu0 h) ?_
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hum
  have hu𝔭 : Ideal.span {(p : R)} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).2 hp𝔭
  obtain ⟨k, hk, -⟩ := nat_of_le (k := d) (dim_ne_bot hu𝔭) (by
    rw [← hdu]; exact le_add_of_nonneg_right zero_le_one)
  have hkd : k + 1 = d := by
    rw [hk] at hdu; exact_mod_cast hdu
  obtain ⟨a, x, hx𝔭, hx1, hx2⟩ := iter 𝔭 k _ hu𝔭 hk
  set I2 := Ideal.span {(p : R)} ⊔ Ideal.span (Set.range x) with hI2
  have hI2𝔭 : I2 ≤ 𝔭 := sup_le hu𝔭 (ArtinSoluble.CA.span_range_le.2 hx𝔭)
  obtain ⟨b, y, hb, hym, hrad⟩ := ArtinSoluble.CA.exists_system_of_parameters (R := R) (hI2𝔭.trans h𝔭m)
  have hb𝔭 : (b : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ 𝔭) := hb ▸ hx1
  have hab : a + b ≤ k := by
    rw [hb] at hx2
    have : ((b + a : ℕ) : WithBot ℕ∞) ≤ k := by exact_mod_cast hx2
    have := (WithBot.coe_le_coe.1 (by exact_mod_cast this) : ((b + a : ℕ) : ℕ∞) ≤ k)
    have := (ENat.natCast_le_natCast.1 this)
    omega
  let z : Fin (a + b) → R := Fin.append x y
  have hz : ∀ i, z i ∈ maximalIdeal R := fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [z, Fin.append_left]; exact h𝔭m (hx𝔭 i)
    · simp only [z, Fin.append_right]; exact hym j
  letI : Algebra O R := (f.comp C).toAlgebra
  obtain ⟨g, hgX⟩ := ArtinSoluble.CA.exists_eval (R := O) (S := R) (maximalIdeal R) z hz
  let G : MvPowerSeries (Fin (a + b)) O →+* R := g.toRingHom
  have hGX : ∀ i, G (X i) = z i := hgX
  have hGC : ∀ o, G (C o) = f (C o) := fun o => by
    have := g.commutes o
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.algebraMap_toAlgebra, RingHom.comp_apply] at this
    exact this
  have hfm : ∀ F : MvPowerSeries (Fin m) O, constantCoeff F ∈ maximalIdeal O → f F ∈ maximalIdeal R := by
    intro F hF
    have h1 := ArtinSoluble.CA.radical_map_maximalIdeal (R := MvPowerSeries (Fin m) O) (S := R) hf.to_isIntegral
    rw [← h1]
    refine Ideal.le_radical (Ideal.mem_map_of_mem f ?_)
    rw [ArtinSoluble.CA.maximalIdeal_mvPowerSeries]; exact hF
  have hmA : maximalIdeal (MvPowerSeries (Fin (a + b)) O) =
      (maximalIdeal O).map C ⊔ Ideal.span (Set.range X) :=
    ArtinSoluble.CA.maximalIdeal_mvPowerSeries.trans (ArtinSoluble.CA.comap_constantCoeff _)
  have hpA : ((p : MvPowerSeries (Fin (a + b)) O)) ∈ maximalIdeal _ := by
    refine (mem_maximalIdeal _).2 fun hunit => (mem_maximalIdeal _).1 hum ?_
    simpa using hunit.map G
  have hrad : ((maximalIdeal (MvPowerSeries (Fin (a + b)) O)).map G).radical = maximalIdeal R := by
    apply le_antisymm
    · refine (Ideal.IsPrime.radical_le_iff inferInstance).2 ?_
      rw [hmA, Ideal.map_sup, Ideal.map_span, Ideal.map_map]
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro o ho
        simp only [Ideal.mem_comap, RingHom.coe_comp, Function.comp_apply, hGC]
        exact hfm _ (by simpa using ho)
      · rw [Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, hGX]; exact hz i
    · refine hrad.trans (Ideal.radical_le_radical_iff.2 ?_)
      refine (sup_le (sup_le ?_ ?_) ?_).trans Ideal.le_radical
      · rw [Ideal.span_singleton_le_iff_mem]
        have := Ideal.mem_map_of_mem G hpA
        simpa using this
      · rw [ArtinSoluble.CA.span_range_le]; intro i
        have := Ideal.mem_map_of_mem G (hmA ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨Fin.castAdd b i, rfl⟩) :
          (X (Fin.castAdd b i) : MvPowerSeries (Fin (a + b)) O) ∈ maximalIdeal _)
        rwa [hGX, show z (Fin.castAdd b i) = x i by simp [z]] at this
      · rw [ArtinSoluble.CA.span_range_le]; intro j
        have := Ideal.mem_map_of_mem G (hmA ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨Fin.natAdd a j, rfl⟩) :
          (X (Fin.natAdd a j) : MvPowerSeries (Fin (a + b)) O) ∈ maximalIdeal _)
        rwa [hGX, show z (Fin.natAdd a j) = y j by simp [z]] at this
  have hfin : G.Finite := by
    letI := f.toAlgebra
    have hMF : Module.Finite (MvPowerSeries (Fin m) O) R := hf
    obtain ⟨r, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hMF.fg_top
    refine finite_of_radical' (maximalIdeal _) G hrad w fun s => ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPowerSeries (Fin m) O)).1
      (hw ▸ Submodule.mem_top : s ∈ Submodule.span _ (Set.range w))
    refine ⟨fun i => C (constantCoeff (c i)), ?_⟩
    rw [← hc, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hGC, ← sub_mul, ← map_sub]
    exact Ideal.mul_mem_right _ _ (hfm _ (by simp))
  have hdimA : ringKrullDim (MvPowerSeries (Fin (a + b)) O) = ((1 + (a + b) : ℕ) : WithBot ℕ∞) := by
    rw [ArtinSoluble.CA.ringKrullDim_mvPowerSeries, IsPrincipalIdealRing.ringKrullDim_eq_one O
      (IsDiscreteValuationRing.not_isField O), Fintype.card_fin]
    push_cast; rfl
  have hinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun F hF => by_contra fun hne => ?_
    have h1 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker G)) Ideal.Quotient.mk_surjective
      (mem_nonZeroDivisors_of_ne_zero hne) (Ideal.Quotient.eq_zero_iff_mem.2 hF)
    have h2 := ArtinSoluble.CA.ringKrullDim_le_of_isIntegral G.kerLift
      (.tower_top (Ideal.Quotient.mk _) _ hfin.to_isIntegral)
    have h3 : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ((1 + (a + b) : ℕ) : WithBot ℕ∞) := by
      rw [← hdimA]
      have h5 := (add_le_add h2 (le_refl 1)).trans h1
      rw [hdR] at h5
      exact_mod_cast h5
    have h4 : d + 1 ≤ 1 + (a + b) := by exact_mod_cast h3
    omega
  let e : Fin b ↪ Fin (a + b) := ⟨Fin.natAdd a, fun i j h => by simpa using h⟩
  obtain ⟨hSp, hSd⟩ := specialization_isPrime_and_ringKrullDim O e
  set Q := 𝔭.comap G with hQ
  have hO𝔭 : (𝔭.comap (G.comp C)) = maximalIdeal O := by
    have hne : 𝔭.comap (G.comp C) ≠ ⊥ := by
      intro h0
      have : ((p : O)) ∈ 𝔭.comap (G.comp C) := by
        rw [Ideal.mem_comap, map_natCast]; exact hp𝔭
      rw [h0, Ideal.mem_bot] at this
      exact (Nat.cast_ne_zero.2 hpp.ne_zero) this
    exact IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance hne)
  have hSQ : ArtinGalois.ReciprocityTheoremAssembly.Spc O (Set.range e)ᶜ ≤ Q := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, hQ, Ideal.comap_comap, hO𝔭]
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      revert hi
      refine Fin.addCases (fun i hi => ?_) (fun j hj => ?_) i
      · rw [SetLike.mem_coe, hQ, Ideal.mem_comap, hGX, show z (Fin.castAdd b i) = x i by simp [z]]
        exact hx𝔭 i
      · exact absurd ⟨j, rfl⟩ hj
  have hQd : ringKrullDim (MvPowerSeries (Fin (a + b)) O ⧸ Q) = ringKrullDim (R ⧸ 𝔭) := by
    refine (ArtinSoluble.CA.ringKrullDim_eq_of_isIntegral (Ideal.quotientMap 𝔭 G le_rfl) ?_
      (Ideal.quotientMap_injective)).symm
    refine .tower_top (Ideal.Quotient.mk Q) _ ?_
    rw [Ideal.quotientMap_comp_mk]
    exact RingHom.IsIntegral.trans G (Ideal.Quotient.mk 𝔭) hfin.to_isIntegral
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  have hcomap : Q = ArtinGalois.ReciprocityTheoremAssembly.Spc O (Set.range e)ᶜ := by
    by_contra hne
    obtain ⟨q, hqQ, hqS⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hSQ (Ne.symm hne))
    have : IsDomain (MvPowerSeries (Fin (a + b)) O ⧸ ArtinGalois.ReciprocityTheoremAssembly.Spc O (Set.range e)ᶜ) :=
      Ideal.Quotient.isDomain _
    have hq0 : Ideal.Quotient.mk (ArtinGalois.ReciprocityTheoremAssembly.Spc O (Set.range e)ᶜ) q ≠ 0 := fun h =>
      hqS (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have h1 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hSQ) (Ideal.Quotient.factor_surjective hSQ)
      (mem_nonZeroDivisors_of_ne_zero hq0) (by
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hqQ)
    rw [hQd, hSd] at h1
    have h2 := (add_le_add hb𝔭 (le_refl 1)).trans h1
    have h3 : b + 1 ≤ b := by exact_mod_cast h2
    omega
  exact ⟨a + b, G, (Set.range e)ᶜ, hfin, hinj, hcomap⟩

end ArtinGaloisProofs.CoheightDimension
