import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.Height
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem residueField_charP : CharP (ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ((residue_eq_zero_iff _).2 IsScal.p_mem)

theorem isCNL_RY (n : ℕ) (T : Finset D.K.Prime) : IsCNL (FirstStepSeriesRing O n T) := {}

theorem charP_residueField_firstStepSeriesRing (n : ℕ) (T : Finset D.K.Prime) : CharP (ResidueField (FirstStepSeriesRing O n T)) p := by
  have := residueField_charP (O := O) (p := p)
  exact charP_of_injective_ringHom (algebraMap (ResidueField O) (ResidueField (FirstStepSeriesRing O n T))).injective p

theorem perfectField_residueField_firstStepSeriesRing (n : ℕ) (T : Finset D.K.Prime) : PerfectField (ResidueField (FirstStepSeriesRing O n T)) := by
  have := residueField_charP (O := O) (p := p)
  have := charP_residueField_firstStepSeriesRing (O := O) (p := p) n T
  have hs : Function.Surjective (algebraMap (ResidueField O) (ResidueField (FirstStepSeriesRing O n T))) := by
    intro y
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective y
    refine ⟨MvPowerSeries.constantCoeff (R := ResidueField O) (MvPowerSeries.constantCoeff (R := R0 O n) f), ?_⟩
    rw [IsScalarTower.algebraMap_apply (ResidueField O) (FirstStepSeriesRing O n T) (ResidueField (FirstStepSeriesRing O n T))]
    refine (Ideal.Quotient.eq).2 ?_
    rw [maximalIdeal_mvPowerSeries, Ideal.mem_comap, maximalIdeal_mvPowerSeries, Ideal.mem_comap]
    simp [MvPowerSeries.algebraMap_apply]
  have hf : Function.Surjective (frobenius (ResidueField (FirstStepSeriesRing O n T)) p) := by
    intro y
    obtain ⟨c, rfl⟩ := hs y
    obtain ⟨x, rfl⟩ := surjective_frobenius (ResidueField O) p c
    exact ⟨algebraMap _ _ x, by simp [frobenius_def]⟩
  have : PerfectRing (ResidueField (FirstStepSeriesRing O n T)) p := PerfectRing.ofSurjective _ p hf
  exact PerfectRing.toPerfectField _ p

theorem ker_constantCoeff_isPrime (n : ℕ) (T : Finset D.K.Prime) :
    (RingHom.ker (MvPowerSeries.constantCoeff (R := R0 O n) (σ := Option (Fin (n + 1) × T)))).IsPrime :=
  RingHom.ker_isPrime _

theorem ker_residueSubstHom_isPrime (n : ℕ) (T : Finset D.K.Prime) : (RingHom.ker (residueSubstHom O n T)).IsPrime := RingHom.ker_isPrime _

theorem card_option_le_height_ker_constantCoeff (n : ℕ) (T : Finset D.K.Prime) :
    (Fintype.card (Option (Fin (n + 1) × T)) : ℕ∞) ≤
      (RingHom.ker (MvPowerSeries.constantCoeff (R := R0 O n) (σ := Option (Fin (n + 1) × T)))).height :=
  card_le_height_ker_constantCoeff

theorem ringKrullDim_quotient_ker_constantCoeff (n : ℕ) (T : Finset D.K.Prime) :
    ringKrullDim (FirstStepSeriesRing O n T ⧸ RingHom.ker (MvPowerSeries.constantCoeff (R := R0 O n) (σ := Option (Fin (n + 1) × T)))) =
      ((n + 1 : ℕ) : WithBot ℕ∞) := by
  rw [(RingHom.quotientKerEquivOfSurjective (constantCoeff_surj (R := R0 O n) (σ := Option (Fin (n + 1) × T)))).ringKrullDim,
    ringKrullDim_mvPowerSeries, ringKrullDim_eq_zero_of_field, Fintype.card_fin]
  simp

theorem residueSubstHom_surjective (n : ℕ) (T : Finset D.K.Prime) : Function.Surjective (residueSubstHom O n T) := by
  intro h
  have hX : PowerSeries.HasSubst (MvPowerSeries.X none : MvPowerSeries (Option (Fin (n + 1) × T)) (ResidueField O)) :=
    PowerSeries.HasSubst.X _
  refine ⟨MvPowerSeries.map (MvPowerSeries.C (σ := Fin (n + 1)) (R := ResidueField O))
    (PowerSeries.subst (MvPowerSeries.X none : MvPowerSeries (Option (Fin (n + 1) × T)) (ResidueField O)) h), ?_⟩
  have h1 : MvPowerSeries.map (MvPowerSeries.constantCoeff (R := ResidueField O) (σ := Fin (n + 1)))
      (MvPowerSeries.map (MvPowerSeries.C (σ := Fin (n + 1)) (R := ResidueField O))
        (PowerSeries.subst (MvPowerSeries.X none : MvPowerSeries (Option (Fin (n + 1) × T)) (ResidueField O)) h)) =
      PowerSeries.subst (MvPowerSeries.X none : MvPowerSeries (Option (Fin (n + 1) × T)) (ResidueField O)) h := by
    ext d; simp
  simp only [residueSubstHom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1,
    MvPowerSeries.coe_substAlgHom]
  rw [PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply hX.const (residueSubstValue_hasSubst n T)]
  simp [MvPowerSeries.subst_X (residueSubstValue_hasSubst n T), residueSubstValue]
  first
    | exact PowerSeries.subst_self h
    | exact MvPowerSeries.subst_self h
    | (have := MvPowerSeries.subst_self (R := ResidueField O) (σ := Unit); exact congrFun this h)

theorem residueSubstHom_X_none (n : ℕ) (T : Finset D.K.Prime) : residueSubstHom O n T (MvPowerSeries.X none) = PowerSeries.X := by
  simp [residueSubstHom, MvPowerSeries.map_X, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X (residueSubstValue_hasSubst n T), residueSubstValue]

theorem residueSubstHom_X_some (n : ℕ) (T : Finset D.K.Prime) (xv : Fin (n + 1) × T) : residueSubstHom O n T (MvPowerSeries.X (some xv)) = 0 := by
  simp [residueSubstHom, MvPowerSeries.map_X, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X (residueSubstValue_hasSubst n T), residueSubstValue]

theorem residueSubstHom_C (n : ℕ) (T : Finset D.K.Prime) (z : R0 O n) :
    residueSubstHom O n T (MvPowerSeries.C z) = PowerSeries.C (MvPowerSeries.constantCoeff z) := by
  have h := (MvPowerSeries.substAlgHom (residueSubstValue_hasSubst (O := O) n T)).commutes (MvPowerSeries.constantCoeff z)
  simp only [residueSubstHom, RingHom.coe_comp, Function.comp_apply, MvPowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact h

theorem eq_ker_residueSubstHom_or_eq_maximalIdeal (n : ℕ) (T : Finset D.K.Prime) (Q : Ideal (FirstStepSeriesRing O n T)) (hQ : Q.IsPrime) (h : RingHom.ker (residueSubstHom O n T) ≤ Q) :
    Q = RingHom.ker (residueSubstHom O n T) ∨ Q = maximalIdeal (FirstStepSeriesRing O n T) := by
  have hs := residueSubstHom_surjective (O := O) n T
  have hmap : (Q.map (residueSubstHom O n T)).IsPrime := Ideal.map_isPrime_of_surjective hs h
  have hcm : (Q.map (residueSubstHom O n T)).comap (residueSubstHom O n T) = Q := by
    rw [Ideal.comap_map_of_surjective' _ hs, sup_eq_left.2 h]
  by_cases hb : Q.map (residueSubstHom O n T) = ⊥
  · left
    rw [← hcm, hb]
    rfl
  · right
    have hmax : (Q.map (residueSubstHom O n T)).IsMaximal := hmap.isMaximal hb
    have : Q.IsMaximal := hcm ▸ Ideal.comap_isMaximal_of_surjective _ hs
    exact IsLocalRing.eq_maximalIdeal this

theorem constantCoeff_chr₂ {τ : Type} (c : ℤ_[p]) (g : MvPowerSeries τ (ResidueField O)) (hg : MvPowerSeries.constantCoeff g = 0) :
    MvPowerSeries.constantCoeff (chr O c g) = 1 := by
  have ha : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg
  set F := (PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)) with hFdef
  have hF : PowerSeries.constantCoeff F = 1 := by
    rw [hFdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.binomialSeries_constantCoeff, map_one]
  have hsplit : F = 1 + (F - 1) := by ring
  have h0 : PowerSeries.constantCoeff (F - 1) = 0 := by simp [hF]
  have hsub : chr O c g = PowerSeries.substAlgHom ha F := by
    simp [chr, hFdef, PowerSeries.coe_substAlgHom]
  have h1 : MvPowerSeries.constantCoeff (PowerSeries.substAlgHom ha (F - 1)) = 0 := by
    rw [PowerSeries.coe_substAlgHom]
    exact PowerSeries.constantCoeff_subst_eq_zero hg _ h0
  rw [hsub, hsplit, map_add, map_one, map_add, map_one, h1, add_zero]

theorem coeff_residueSubstHom (n : ℕ) (T : Finset D.K.Prime) (f : FirstStepSeriesRing O n T) (k : ℕ) :
    PowerSeries.coeff k (residueSubstHom O n T f) =
      MvPowerSeries.constantCoeff (MvPowerSeries.coeff (Finsupp.single none k) f) := by
  classical
  have hs := residueSubstValue_hasSubst (O := O) n T
  simp only [residueSubstHom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPowerSeries.coe_substAlgHom]
  show MvPowerSeries.coeff (Finsupp.single () k) _ = _
  rw [MvPowerSeries.coeff_subst hs, finsum_eq_single _ (Finsupp.single none k)]
  · simp [Finsupp.prod_single_index, residueSubstValue, MvPowerSeries.coeff_map]
  · intro d hd
    by_cases hU : ∃ xv, d (some xv) ≠ 0
    · obtain ⟨xv, hxv⟩ := hU
      have h0 : (d.prod fun s e => (residueSubstValue O n T s) ^ e) = 0 := by
        refine Finset.prod_eq_zero (i := some xv) (Finsupp.mem_support_iff.2 hxv) ?_
        simp [residueSubstValue, zero_pow hxv]
      rw [h0]
      simp
    · push Not at hU
      have hd' : d = Finsupp.single none (d none) := by
        ext i
        cases i with
        | none => simp
        | some xv => simp [hU xv]
      have hne : d none ≠ k := fun h => hd (hd'.trans (by rw [h]))
      rw [hd']
      have h3 : MvPowerSeries.coeff (Finsupp.single () k) ((PowerSeries.X : PowerSeries (ResidueField O)) ^ d none) = 0 := by
        have := PowerSeries.coeff_X_pow (R := ResidueField O) k (d none)
        rw [if_neg (Ne.symm hne)] at this
        exact this
      simp [Finsupp.prod_single_index, residueSubstValue, h3]

theorem mem_span_of_mem_ker_residueSubstHom (n : ℕ) (T : Finset D.K.Prime) :
    RingHom.ker (residueSubstHom O n T) ≤
      Ideal.span ((Finset.univ.image fun i : Fin (n + 1) => (MvPowerSeries.C (MvPowerSeries.X i) : FirstStepSeriesRing O n T)) : Set (FirstStepSeriesRing O n T)) ⊔
        Ideal.span (Set.range fun xv : Fin (n + 1) × T => (MvPowerSeries.X (some xv) : FirstStepSeriesRing O n T)) := by
  classical
  intro f hf
  rw [RingHom.mem_ker] at hf
  have hc : ∀ k, MvPowerSeries.constantCoeff (MvPowerSeries.coeff (Finsupp.single none k) f) = 0 := fun k => by
    rw [← coeff_residueSubstHom, hf, map_zero]
  let fY : FirstStepSeriesRing O n T := fun d => if ∀ xv, d (some xv) = 0 then MvPowerSeries.coeff d f else 0
  have hfY : ∀ d, MvPowerSeries.coeff d fY = if ∀ xv, d (some xv) = 0 then MvPowerSeries.coeff d f else 0 := fun d => rfl
  have h1 : f - fY ∈ Ideal.span (Set.range fun xv : Fin (n + 1) × T => (MvPowerSeries.X (some xv) : FirstStepSeriesRing O n T)) := by
    have h := (mem_span_X_pow 1 (Finset.univ.image some) (f - fY)).2 (fun d hd => by
      have hd' : ∀ xv, d (some xv) = 0 := fun xv => by
        have := hd (some xv) (by simp)
        omega
      rw [map_sub, hfY, if_pos hd', sub_self])
    refine Ideal.span_mono ?_ h
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hj
    obtain ⟨xv, rfl⟩ := hj
    exact ⟨xv, by simp⟩
  have hcoef : ∀ d, MvPowerSeries.coeff d fY ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin (n + 1) → R0 O n)) := by
    intro d
    rw [← ker_constantCoeff, RingHom.mem_ker, hfY]
    split_ifs with hd
    · have hd2 : d = Finsupp.single none (d none) := by
        ext i
        cases i with
        | none => simp
        | some xv => simp [hd xv]
      rw [hd2]
      exact hc _
    · exact map_zero _
  choose c hc' using fun d => (Ideal.mem_span_range_iff_exists_fun).1 (hcoef d)
  let g : Fin (n + 1) → FirstStepSeriesRing O n T := fun i => fun d => c d i
  have hfY2 : fY = ∑ i, MvPowerSeries.C (MvPowerSeries.X i) * g i := by
    ext d
    rw [← hc' d]
    simp only [map_sum, MvPowerSeries.coeff_C_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  have h2 : fY ∈ Ideal.span ((Finset.univ.image fun i : Fin (n + 1) => (MvPowerSeries.C (MvPowerSeries.X i) : FirstStepSeriesRing O n T)) :
      Set (FirstStepSeriesRing O n T)) := by
    rw [hfY2]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _
      (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have h3 := Ideal.add_mem _ (Ideal.mem_sup_right h1 : f - fY ∈ _ ⊔ _) (Ideal.mem_sup_left h2 : fY ∈ _ ⊔ _)
  simpa using h3


theorem constantCoeff_deformedCharacter (s : Seeds D) (a n : ℕ) (f : Fin (n + 1) → R0 O n) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    (x : Fin (n + 1)) (g : 𝔾 p) :
    MvPowerSeries.constantCoeff (deformedCharacter s a n f T γ x g) = chr O (kindOf s (a + x.1) g) (f x) := by
  simp [deformedCharacter, constantCoeff_oneAddPadicPow_X]

theorem equation_mem_ker_constantCoeff (s : Seeds D) {a n : ℕ} (f : Fin (n + 1) → R0 O n) (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0 ∧ f x ≠ 0)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v)) (det : (Matrix.of fun v w : T => γ v.1 (tau w.1)).det ≠ 0)
    (e : D.K.Prime → Fin (n + 1) → R0 O n) (he0 : ∀ w ∈ T, ∀ i, MvPowerSeries.constantCoeff (e w i) = 0)
    (he : ∀ w ∈ T, ∀ x, chr O (kindOf s (a + x.1) (tau w)) (f x) =
      1 + ∑ i, e w i * (chr O (kindOf s (a + x.1) (frob w)) (f x) - 1) ^ i.1) (xw : Fin (n + 1) × T) :
    inertiaFrobeniusEquation s a n f T γ e xw ∈ RingHom.ker (MvPowerSeries.constantCoeff (R := R0 O n) (σ := Option (Fin (n + 1) × T))) := by
  obtain ⟨x, w, hw⟩ := xw
  rw [RingHom.mem_ker]
  simp only [inertiaFrobeniusEquation, map_sub, map_add, map_one, map_sum, map_mul, map_pow, MvPowerSeries.constantCoeff_C, constantCoeff_deformedCharacter]
  rw [he w hw x, sub_self]

theorem ker_residueSubstHom_le_radical (s : Seeds D) {a n : ℕ} (f : Fin (n + 1) → R0 O n) (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0 ∧ f x ≠ 0)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v)) (det : (Matrix.of fun v w : T => γ v.1 (tau w.1)).det ≠ 0)
    (e : D.K.Prime → Fin (n + 1) → R0 O n) (he0 : ∀ w ∈ T, ∀ i, MvPowerSeries.constantCoeff (e w i) = 0) :
    RingHom.ker (residueSubstHom O n T) ≤ (Ideal.span ((Finset.univ.image (inertiaFrobeniusEquation s a n f T γ e) : Finset (FirstStepSeriesRing O n T)) : Set (FirstStepSeriesRing O n T)) ⊔
      Ideal.span ((Finset.univ.image fun i : Fin (n + 1) => (MvPowerSeries.C (MvPowerSeries.X i) : FirstStepSeriesRing O n T)) : Set (FirstStepSeriesRing O n T))).radical := by
  classical
  set 𝔞 := Ideal.span ((Finset.univ.image (inertiaFrobeniusEquation s a n f T γ e) : Finset (FirstStepSeriesRing O n T)) : Set (FirstStepSeriesRing O n T)) ⊔
      Ideal.span ((Finset.univ.image fun i : Fin (n + 1) => (MvPowerSeries.C (MvPowerSeries.X i) : FirstStepSeriesRing O n T)) : Set (FirstStepSeriesRing O n T))
    with h𝔞
  have hm0 : ∀ r : R0 O n, MvPowerSeries.constantCoeff r = 0 → (MvPowerSeries.C r : FirstStepSeriesRing O n T) ∈ 𝔞 := by
    intro r hr
    have h1 : r ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin (n + 1) → R0 O n)) := by
      rw [← ker_constantCoeff]; exact hr
    have h2 : (MvPowerSeries.C r : FirstStepSeriesRing O n T) ∈
        (Ideal.span (Set.range (MvPowerSeries.X : Fin (n + 1) → R0 O n))).map MvPowerSeries.C := Ideal.mem_map_of_mem _ h1
    rw [Ideal.map_span] at h2
    refine Ideal.mem_sup_right (Ideal.span_mono ?_ h2)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simp
  have hU : ∀ (x : Fin (n + 1)) (v : T), ∃ k : ℕ, (MvPowerSeries.X (some (x, v)) : FirstStepSeriesRing O n T) ^ p ^ k ∈ 𝔞 := by
    intro x v
    refine exists_X_pow_prime_pow_mem (O := O) (S := R0 O n) (fun v : T => some (x, v)) (Matrix.of fun v w : T => γ v.1 (tau w.1)) det 𝔞 ?_ v
    intro w
    have heq : inertiaFrobeniusEquation s a n f T γ e (x, w) ∈ 𝔞 := Ideal.mem_sup_left (Ideal.subset_span (by simp))
    have hA : (MvPowerSeries.C (chr O (kindOf s (a + x.1) (tau w.1)) (f x)) : FirstStepSeriesRing O n T) - 1 ∈ 𝔞 := by
      rw [← map_one (MvPowerSeries.C (σ := Option (Fin (n + 1) × T)) (R := R0 O n)), ← map_sub]
      exact hm0 _ (by rw [map_sub, constantCoeff_chr₂ _ _ (hf x).1, map_one, sub_self])
    have hγ1 : s.γ₁ (tau w.1) = 0 := gamma_one_tau_eq_zero_of_not_wild s w.1 (hT w.1 w.2)
    have hchi : deformedCharacter s a n f T γ x (tau w.1) = MvPowerSeries.C (chr O (kindOf s (a + x.1) (tau w.1)) (f x)) *
        ∏ v : T, oneAddPadicPow O (γ v.1 (tau w.1)) (MvPowerSeries.X (some (x, v)) : FirstStepSeriesRing O n T) := by
      simp [deformedCharacter, hγ1, oneAddPadicPow_X_zero]
    have hsum : (∑ i, MvPowerSeries.C (e w.1 i) * (deformedCharacter s a n f T γ x (frob w.1) - 1) ^ i.1) ∈ 𝔞 :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hm0 _ (he0 w.1 w.2 i))
    have key : (∏ v : T, oneAddPadicPow O (γ v.1 (tau w.1)) (MvPowerSeries.X (some (x, v)) : FirstStepSeriesRing O n T)) - 1 =
        inertiaFrobeniusEquation s a n f T γ e (x, w) + (∑ i, MvPowerSeries.C (e w.1 i) * (deformedCharacter s a n f T γ x (frob w.1) - 1) ^ i.1) -
          ((MvPowerSeries.C (chr O (kindOf s (a + x.1) (tau w.1)) (f x)) : FirstStepSeriesRing O n T) - 1) *
            ∏ v : T, oneAddPadicPow O (γ v.1 (tau w.1)) (MvPowerSeries.X (some (x, v)) : FirstStepSeriesRing O n T) := by
      simp only [inertiaFrobeniusEquation, hchi]
      ring
    simp only [Matrix.of_apply]
    rw [key]
    exact Ideal.sub_mem _ (Ideal.add_mem _ heq hsum) (Ideal.mul_mem_right _ _ hA)
  intro z hz
  have hK := mem_span_of_mem_ker_residueSubstHom (O := O) n T hz
  refine (sup_le ?_ ?_ : _ ≤ 𝔞.radical) hK
  · exact (Ideal.span_le.2 fun y hy => Ideal.mem_sup_right (Ideal.subset_span hy)).trans Ideal.le_radical
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨⟨x, v⟩, rfl⟩
    obtain ⟨k, hk⟩ := hU x v
    exact ⟨p ^ k, hk⟩

theorem ringKrullDim_quotient_equations_le (s : Seeds D) {a n : ℕ} (f : Fin (n + 1) → R0 O n) (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0 ∧ f x ≠ 0)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v)) (det : (Matrix.of fun v w : T => γ v.1 (tau w.1)).det ≠ 0)
    (e : D.K.Prime → Fin (n + 1) → R0 O n) (he0 : ∀ w ∈ T, ∀ i, MvPowerSeries.constantCoeff (e w i) = 0) :
    ringKrullDim (FirstStepSeriesRing O n T ⧸ Ideal.span ((Finset.univ.image (inertiaFrobeniusEquation s a n f T γ e) : Finset (FirstStepSeriesRing O n T)) : Set (FirstStepSeriesRing O n T))) ≤
      ((n + 1 : ℕ) : WithBot ℕ∞) + 1 := by
  have : IsCNL (FirstStepSeriesRing O n T) := isCNL_RY n T
  set y : Option (Fin (n + 1)) → FirstStepSeriesRing O n T := fun i => Option.elim i (MvPowerSeries.X none) (fun i => MvPowerSeries.C (MvPowerSeries.X i))
    with hy
  have hJ := ker_residueSubstHom_le_radical (a := a) s f hf T hT γ hγ det e he0
  have hmax : maximalIdeal (FirstStepSeriesRing O n T) ≤ RingHom.ker (residueSubstHom O n T) ⊔ Ideal.span {MvPowerSeries.X none} := by
    intro z hz
    have hloc : IsLocalHom (residueSubstHom O n T) := IsLocalHom.of_surjective _ (residueSubstHom_surjective n T)
    have h1 : residueSubstHom O n T z ∈ maximalIdeal (PowerSeries (ResidueField O)) :=
      (IsLocalRing.mem_maximalIdeal _).2 fun hu => (IsLocalRing.mem_maximalIdeal _).1 hz (isUnit_of_map_unit _ _ hu)
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at h1
    obtain ⟨h, hh⟩ := h1
    obtain ⟨h', rfl⟩ := residueSubstHom_surjective (O := O) n T h
    have h2 : z - MvPowerSeries.X none * h' ∈ RingHom.ker (residueSubstHom O n T) := by
      rw [RingHom.mem_ker, map_sub, map_mul, residueSubstHom_X_none, hh, sub_self]
    have h3 : MvPowerSeries.X none * h' ∈ Ideal.span {(MvPowerSeries.X none : FirstStepSeriesRing O n T)} :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have h4 := add_mem (Ideal.mem_sup_left h2 : _ ∈ RingHom.ker (residueSubstHom O n T) ⊔ Ideal.span {(MvPowerSeries.X none : FirstStepSeriesRing O n T)})
      (Ideal.mem_sup_right h3 : _ ∈ RingHom.ker (residueSubstHom O n T) ⊔ Ideal.span {(MvPowerSeries.X none : FirstStepSeriesRing O n T)})
    simpa using h4
  have hle : maximalIdeal (FirstStepSeriesRing O n T) ≤
      (Ideal.span ((Finset.univ.image (inertiaFrobeniusEquation s a n f T γ e) : Finset (FirstStepSeriesRing O n T)) : Set (FirstStepSeriesRing O n T)) ⊔
        Ideal.span (Set.range y)).radical := by
    refine hmax.trans (sup_le (hJ.trans (Ideal.radical_mono (sup_le_sup_left ?_ _))) ?_)
    · refine Ideal.span_le.2 fun z hz => ?_
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
      obtain ⟨i, rfl⟩ := hz
      exact Ideal.subset_span ⟨some i, rfl⟩
    · refine (Ideal.span_le.2 fun z hz => ?_).trans Ideal.le_radical
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨none, rfl⟩)
  have hy' : ∀ i, y i ∈ maximalIdeal (FirstStepSeriesRing O n T) := by
    intro i
    rw [maximalIdeal_mvPowerSeries, Ideal.mem_comap]
    cases i with
    | none => simp [hy]
    | some i =>
      simp only [hy, Option.elim_some, MvPowerSeries.constantCoeff_C]
      rw [maximalIdeal_mvPowerSeries, Ideal.mem_comap]
      simp
  have := dim_quot_le_card hy' hle
  refine this.trans (le_of_eq ?_)
  simp only [Fintype.card_option, Fintype.card_fin]
  norm_cast

end ArtinAllFieldsProofs.GrowthAtP
