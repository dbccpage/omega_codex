import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.AlgebraicValues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.SmoothPartTrivialNearOne
open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}
  {S : Set (FinitePlaceType K)} (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ)

theorem exists_nhds_single (hχ : Cont χ) (hk : IsAlg ι χ k) (w : FinitePlaceType K) :
    ∃ M ∈ 𝓝 (1 : w.adicCompletion K), ∀ z : (LocalIntegersAt w)ˣ,
      ((z : LocalIntegersAt w) : w.adicCompletion K) ∈ M → sm ι χ k (single w z) = 1 := by
  have := compactSpace_localIntegers w
  have hcv : Continuous fun g : (LocalIntegersAt w)ˣ => ((g : LocalIntegersAt w) : w.adicCompletion K) :=
    continuous_subtype_val.comp Units.continuous_val
  by_cases hpw : (p : 𝓞 K) ∈ w.asIdeal
  · obtain ⟨n, hn⟩ := hk
    have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hr : 0 < ‖algebraMap K (w.adicCompletion K) ((p : K) ^ n)‖ :=
      norm_pos_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hp0))
    refine ⟨{x | ‖x - 1‖ < ‖algebraMap K (w.adicCompletion K) ((p : K) ^ n)‖},
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds (by simpa using hr),
      fun z hz => ?_⟩
    have hnear : Near (p := p) n (single w z) := by
      intro v
      rcases eq_or_ne v w with rfl | hv
      · refine ⟨fun _ => ?_, fun h => absurd hpw h⟩
        rw [single_self]
        have := ArtinSoluble.Z.K.Ad.v_le.2 (le_of_lt hz)
        rw [← ArtinSoluble.Z.K.Ad.v_alg, map_pow, map_natCast] at this
        exact this
      · refine ⟨fun _ => ?_, fun _ => single_ne w _ hv⟩
        rw [single_ne w _ hv, sub_self, map_zero]
        exact zero_le
    rw [sm, hn _ hnear, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    rw [zpow_neg]
    exact mul_inv_cancel₀ (zpow_ne_zero _ (emb_ne_zero σ _))
  · have hsm : ∀ g, sm ι χ k (single w g) = (χ (cls K S (single w g)) : ℂ_[p]) := by
      intro g
      rw [sm, Finset.prod_eq_one, mul_one]
      intro σ _
      obtain ⟨v, e, hv, he, -, he'⟩ := exists_emb ι σ
      have hvw : v ≠ w := fun h => hpw (h ▸ (ArtinSoluble.Z.K.Ad.exists_induces ι v).1 ⟨σ, hv⟩)
      rw [he, he' _ (single_ne w g hvw), one_zpow]
    let f : (LocalIntegersAt w)ˣ → ℂ_[p] := fun g => (χ (cls K S (single w g)) : ℂ_[p])
    have hf : Continuous f := Continuous.comp (g := fun g : Gal K S => (χ g : ℂ_[p])) hχ
      (continuous_quotient_mk'.comp (continuous_single w))
    have hemb : IsEmbedding fun g : (LocalIntegersAt w)ˣ => ((g : LocalIntegersAt w) : w.adicCompletion K) :=
      (hcv.isClosedEmbedding fun a b h => Units.ext (Subtype.ext h)).isEmbedding
    have hN : {g : (LocalIntegersAt w)ˣ | ‖f g - 1‖ < 1} ∈ 𝓝 (1 : (LocalIntegersAt w)ˣ) :=
      (isOpen_lt (hf.sub continuous_const).norm continuous_const).mem_nhds (by simp [f, cls])
    rw [hemb.nhds_eq_comap, mem_comap] at hN
    obtain ⟨M, hM, hMN⟩ := hN
    refine ⟨M ∩ {x | ‖x - 1‖ < 1},
      inter_mem (by simpa using hM) ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
        (by simp)), fun z hz => ?_⟩
    have hz1 := hz.2
    have hz2 : ‖f z - 1‖ < 1 := hMN hz.1
    rw [hsm]
    obtain ⟨e, r, hr, hq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (n := Ideal.absNorm w.asIdeal) (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot) p
      (Fact.out : p.Prime).ne_one
    have hrw : (r : 𝓞 K) ∈ w.asIdeal := by
      have hN' := Ideal.absNorm_mem w.asIdeal
      rw [hq, Nat.cast_mul, Nat.cast_pow] at hN'
      exact (w.isPrime.mem_or_mem hN').resolve_left fun h => hpw (w.isPrime.mem_of_pow_mem _ h)
    have hrK : ‖(r : w.adicCompletion K)‖ < 1 := by
      rw [← map_natCast (algebraMap K (w.adicCompletion K)), Valued.toNormedField.norm_lt_one_iff,
        ArtinSoluble.Z.K.Ad.v_alg, show (r : K) = algebraMap (𝓞 K) K (r : 𝓞 K) from (map_natCast _ r).symm]
      exact (w.valuation_lt_one_iff_mem _).2 hrw
    have hrC : ‖(r : ℂ_[p])‖ = 1 :=
      le_antisymm (IsUltrametricDist.norm_natCast_le_one _ r) (not_lt.1 (mt ArtinSoluble.Z.K.Ad.norm_nat.1 hr))
    have ht : Tendsto (fun j : ℕ => z ^ r ^ j) atTop (𝓝 1) := by
      rw [hemb.tendsto_nhds_iff]
      simpa [Function.comp_def] using tendsto_pow_pow hz1 hrK
    have ht' : Tendsto (fun j : ℕ => f z ^ r ^ j) atTop (𝓝 1) := by
      have := (hf.tendsto 1).comp ht
      simpa [Function.comp_def, f, cls] using this
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht'
    simp only [norm_pow_sub_one_eq hz2 hrC] at ht'
    exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds ht'))

theorem smoothPart_eq_one_of_near_one (hfin : S.Finite) (hS : ∀ (σ : K →+* ℂ) (w : FinitePlaceType K), ArtinSoluble.Z.K.Induces ι σ w → w ∈ S)
    (M : ∀ w : FinitePlaceType K, Set (w.adicCompletion K)) (h1M : ∀ w, 1 ∈ M w)
    (hM : ∀ w (z : (LocalIntegersAt w)ˣ), ((z : LocalIntegersAt w) : w.adicCompletion K) ∈ M w → sm ι χ k (single w z) = 1)
    (y : (FiniteAdeles₆ K)ˣ) (hy : ∀ v, Valued.v (y.val v) = 1) (hyM : ∀ v ∈ S, y.val v ∈ M v) :
    sm ι χ k y = 1 := by
  suffices h : ∀ (T : Finset (FinitePlaceType K)) (y : (FiniteAdeles₆ K)ˣ), (∀ v, Valued.v (y.val v) = 1) →
      (∀ v ∈ S, v ∉ T → y.val v = 1) → (∀ v ∈ S, y.val v ∈ M v) → sm ι χ k y = 1 from
    h hfin.toFinset y hy (fun v hv hv' => absurd (hfin.mem_toFinset.2 hv) hv') hyM
  intro T
  induction T using Finset.induction with
  | empty =>
    intro y hy h1 _
    exact smoothPart_eq_one_of_unit_away χ k hS y (fun v hv => h1 v hv (Finset.notMem_empty v)) hy
  | @insert w T hw ih =>
    intro y hy h1 hm
    by_cases hwS : w ∈ S
    · obtain ⟨z, hz⟩ := exists_single w y (hy w)
      have e : (y * single w z⁻¹).val w = 1 := by
        rw [val_mul, ← hz, ← single_self w z, ← val_mul, ← map_mul, mul_inv_cancel, map_one]
        rfl
      have e' : ∀ v, v ≠ w → (y * single w z⁻¹).val v = y.val v := fun v hv => by
        rw [val_mul, single_ne w _ hv, mul_one]
      have h := ih (y * single w z⁻¹)
        (fun v => by
          rcases eq_or_ne v w with rfl | hv
          · rw [e, map_one]
          · rw [e' v hv]; exact hy v)
        (fun v hv hT => by
          rcases eq_or_ne v w with rfl | hvw
          · exact e
          · rw [e' v hvw]; exact h1 v hv (by simp [hvw, hT]))
        (fun v hv => by
          rcases eq_or_ne v w with rfl | hvw
          · rw [e]; exact h1M _
          · rw [e' v hvw]; exact hm v hv)
      rw [show y = y * single w z⁻¹ * single w z by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one],
        smoothPart_mul, h, one_mul, hM w z (hz.symm ▸ hm w hwS)]
    · exact ih y hy (fun v hv hT => h1 v hv (by
        simp only [Finset.mem_insert, not_or]; exact ⟨fun hvw => hwS (hvw ▸ hv), hT⟩)) hm

theorem exists_open (hfin : S.Finite) (hp : ∀ w : FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ S) (hχ : Cont χ)
    (hk : IsAlg ι χ k) :
    ∃ U : Subgroup (FiniteAdeles₆ K)ˣ, IsOpen (U : Set (FiniteAdeles₆ K)ˣ) ∧ ∀ y ∈ U, sm ι χ k y = 1 := by
  refine ⟨(smoothPartHom χ k ι).ker, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun y hy => hy⟩
  choose M hM hM' using exists_nhds_single (ι := ι) χ k hχ hk
  have hu : ∀ᶠ y in 𝓝 (1 : (FiniteAdeles₆ K)ˣ), ∀ v, Valued.v (y.val v) = 1 := by
    filter_upwards [(ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage Units.continuous_val).mem_nhds
        (one_mem (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)),
      (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage Units.continuous_coe_inv).mem_nhds
        (show ((1⁻¹ : (FiniteAdeles₆ K)ˣ) : FiniteAdeles₆ K) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K by rw [inv_one]; exact one_mem _)] with y h1 h2
    intro v
    refine le_antisymm (h1 v) ?_
    have e : y.val v * (y⁻¹ : (FiniteAdeles₆ K)ˣ).val v = 1 := by
      rw [← val_mul, mul_inv_cancel]; rfl
    rw [← map_one (Valued.v : Valuation (v.adicCompletion K) _), ← e, map_mul]
    exact mul_le_of_le_one_right' (h2 v)
  have hs : ∀ᶠ y in 𝓝 (1 : (FiniteAdeles₆ K)ˣ), ∀ v ∈ S, y.val v ∈ M v :=
    (Filter.eventually_all_finite hfin).2 fun v _ =>
      (((ArtinSoluble.Z.K.Ad.continuous_ev v).comp Units.continuous_val).tendsto' 1 1 rfl).eventually (hM v)
  filter_upwards [hu, hs] with y h1 h2
  exact smoothPart_eq_one_of_near_one χ k hfin (fun σ w h => hp w ((ArtinSoluble.Z.K.Ad.exists_induces ι w).1 ⟨σ, h⟩)) M
    (fun w => mem_of_mem_nhds (hM w)) hM' y h1 h2

end ArtinAllFieldsLemmas.SmoothPartTrivialNearOne

theorem ArtinAllFieldsProofs.Z.G.smoothPartOpenKernelAllPrimes_holds : ArtinAllFieldsProofs.Z.G.SmoothPartOpenKernelAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.SmoothPartOpenKernelAllPrimes ArtinAllFieldsProofs.Z.G.SmoothPartOpenKernel
  intro p _ ι K _ _ S hfin hp χ k hχ hk
  exact ArtinAllFieldsLemmas.SmoothPartTrivialNearOne.exists_open χ k hfin hp hχ hk
