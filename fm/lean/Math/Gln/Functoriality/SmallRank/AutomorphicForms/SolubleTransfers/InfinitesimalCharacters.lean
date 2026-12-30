import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.GammaFactorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnitaryTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ExactLiftsOfSums
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.ConjugateSelfDuality
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace SolubleTowers.In
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Ar ArchimedeanWhittakerTheory.InfinityTypeSeparation UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter
variable {k : Fld} [NumberField k]
theorem complexParameter_twist₃ (I : T.LocInf) {n : ℕ} (π : Cusp k (Fin n)) (μ : Hecke k) (a : CP k → ℤ) (t : CP k → ℝ)
    (h : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y) (w : CP k) :
    (π.tw μ).parC w = (π.parC w).map fun x => (x.1 + 2 * a w, x.2 + t w * Complex.I) := by
  rw [((I k n π).2 w).2.2.1 μ (2 * a w) _ fun y => by rw [hecke_det_complexInclusion, h]]
theorem bind_twist_eq_shift_complexParameter (I : T.LocInf) (A : Isob k) (μ : Hecke k) (a : CP k → ℤ) (t : CP k → ℝ)
    (h : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y) :
    A.bind (fun π => Xpc (π.f.tw μ) (Hecke.one k).cusp) = shT a t (complexPlaceParameters A) := by
  simp only [Xpc_one I, complexParameter_twist₃ I _ μ a t h, bind_sum, shT, complexPlaceParameters, Multiset.map_bind]
theorem gammaFactor_twist_one_eq_shift (I : T.LocInf) (G : RankinSelbergTheory.GodementJacquetGammaFactor) [IsTotallyComplex k] (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (μ : Hecke k)
    (uμ : μ.cusp.Unitary) (a : CP k → ℤ) (t : CP k → ℝ)
    (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y) {g : ℂ → ℂ}
    (hg : IsIsobaricArchimedeanGamma (twI μ A) (oneI k) g) : ∃ C : ℂ, C ≠ 0 ∧ BaseChangeAndInduction.MeromorphicEq g fun s => C * gR (shT a t (complexPlaceParameters A)) s := by
  obtain ⟨fa, fb, hab, rfl⟩ := hg
  set o : CF k := cf (Hecke.one k).cusp one_pos
  have h1 : ∀ π : CF k, ∃ C : ℂ, π ∈ A → C ≠ 0 ∧ BaseChangeAndInduction.MeromorphicEq (fun s => fa (cf (π.f.tw μ) π.2) o s / fb (cf (π.f.tw μ) π.2) o s)
      (fun s => C * gR (Xpc (π.f.tw μ) (Hecke.one k).cusp) s) := fun π => by
    by_cases hπ : π ∈ A
    · obtain ⟨C, hC, e⟩ := gammaFactor_eq_const_mul_gammaQuotient I G (π.f.tw μ) (Hecke.one k).cusp π.2 ((uA π hπ).tw uμ) one_unitary
        (hab _ (Multiset.mem_map_of_mem _ hπ) o (Multiset.mem_singleton_self _))
      exact ⟨C, fun _ => ⟨hC, e⟩⟩
    · exact ⟨1, fun h => absurd h hπ⟩
  choose C hC using h1
  refine ⟨(A.map C).prod, Multiset.prod_ne_zero fun h => ?_, ?_⟩
  · obtain ⟨π, hπ, e⟩ := Multiset.mem_map.1 h
    exact (hC π hπ).1 e
  · have e1 := BaseChangeAndInduction.MeromorphicEq.mprod A (fun π hπ => (hC π hπ).2)
    refine (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_).trans (e1.trans (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_))
    · simp [twI, oneI, o, Multiset.map_map]
    · rw [Multiset.prod_map_mul, ← bind_twist_eq_shift_complexParameter I A μ a t hμ, gammaQuotient_bind]
theorem bind_lowerBlockParams (I : T.LocInf) (X Z : Isob k) (μ : Hecke k) (a : CP k → ℤ) (t : CP k → ℝ)
    (h : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y) :
    X.bind (fun π => Z.bind fun π' => TensorCharacterMultiset (π.f.tw μ) π'.f) = shT a t (projectionDatum X Z) := by
  simp only [TensorCharacterMultiset, complexParameter_twist₃ I _ μ a t h, bind_sum, shT]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [ArchimedeanWhittakerTheory.InfinityTypeSeparation.projectionDatum, complexPlaceParameters, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp]
  have := bind_swap X Z (fun π => π.f.parC w) (fun π' => π'.f.parC w)
    (fun x y => (x.1 + 2 * a w + y.1, x.2 + t w * Complex.I + y.2))
  refine this.trans ?_
  simp only [Multiset.map_bind]
  refine Multiset.bind_congr fun x _ => Multiset.bind_congr fun π _ => Multiset.map_congr rfl fun y _ => ?_
  ext
  · simp; ring
  · simp; ring
theorem gammaFactor_twist_pair_eq_shift (I : T.LocInf) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) [IsTotallyComplex k] (X Z : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (μ : Hecke k)
    (uμ : μ.cusp.Unitary) (a : CP k → ℤ) (t : CP k → ℝ)
    (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y) {g : ℂ → ℂ}
    (hg : IsIsobaricArchimedeanGamma (twI μ X) Z g) : ∃ C : ℂ, C ≠ 0 ∧ BaseChangeAndInduction.MeromorphicEq g fun s => C * gR (shT a t (projectionDatum X Z)) s := by
  obtain ⟨fa, fb, hab, rfl⟩ := hg
  have h1 : ∀ π π' : CF k, ∃ C : ℂ, π ∈ X → π' ∈ Z → C ≠ 0 ∧
      BaseChangeAndInduction.MeromorphicEq (fun s => fa (cf (π.f.tw μ) π.2) π' s / fb (cf (π.f.tw μ) π.2) π' s)
        (fun s => C * gR (TensorCharacterMultiset (π.f.tw μ) π'.f) s) := fun π π' => by
    by_cases hπ : π ∈ X ∧ π' ∈ Z
    · obtain ⟨C, hC, e⟩ := gamma_eq_gammaRatio_tensorCharacterMultiset I M (π.f.tw μ) π'.f π.2 π'.2 ((uX π hπ.1).tw uμ) (uZ π' hπ.2)
        (hab _ (Multiset.mem_map_of_mem _ hπ.1) π' hπ.2)
      exact ⟨C, fun _ _ => ⟨hC, e⟩⟩
    · exact ⟨1, fun h h' => absurd ⟨h, h'⟩ hπ⟩
  choose C hC using h1
  refine ⟨(X.map fun π => (Z.map (C π)).prod).prod, Multiset.prod_ne_zero fun h => ?_, ?_⟩
  · obtain ⟨π, hπ, e⟩ := Multiset.mem_map.1 h
    have := Multiset.prod_eq_zero_iff.1 e
    obtain ⟨π', hπ', e'⟩ := Multiset.mem_map.1 this
    exact (hC π π' hπ hπ').1 e'
  · have e1 := BaseChangeAndInduction.MeromorphicEq.mprod X (F := fun π s => (Z.map fun π' => fa (cf (π.f.tw μ) π.2) π' s / fb (cf (π.f.tw μ) π.2) π' s).prod)
      (G := fun π s => (Z.map fun π' => C π π' * gR (TensorCharacterMultiset (π.f.tw μ) π'.f) s).prod)
      fun π hπ => BaseChangeAndInduction.MeromorphicEq.mprod Z fun π' hπ' => (hC π π' hπ hπ').2
    refine (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_).trans (e1.trans (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_))
    · simp [twI, Multiset.map_map]
    · simp only [Multiset.prod_map_mul]
      rw [← bind_lowerBlockParams I X Z μ a t hμ, gammaQuotient_bind]
      simp only [gammaQuotient_bind]
theorem ok_shT_of_add_two_le_abs {a : CP k → ℤ} {t : CP k → ℝ} {Y : CP k → Multiset (ℤ × ℂ)} {L : ℕ} (h : ∀ j, (L : ℤ) + 2 ≤ |a j|)
    (hY : ∀ w, ∀ x ∈ Y w, |x.2.re| < 1 ∧ x.1.natAbs ≤ L) : Ok (shT a t Y) := fun x hx => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hw
  refine ⟨by simpa using (hY w y hy).1, ?_⟩
  have h1 := (hY w y hy).2
  have h2 := h w
  rw [Int.abs_eq_natAbs] at h2
  show 1 ≤ (y.1 + 2 * a w).natAbs
  omega
theorem parameters_eq_of_shift_map_eq {ι : Type} [Fintype ι] (X Y : ι → Multiset (ℤ × ℂ)) (hX : ∀ i, ∀ x ∈ X i, |x.2.re| < 1)
    (hY : ∀ i, ∀ x ∈ Y i, |x.2.re| < 1)
    (H : ∀ a : ι → ℤ, (∀ j, ((gammaWeightBound X Y : ℕ) : ℤ) + 2 ≤ |a j|) → ∃ t, (shT a t X).map yv = (shT a t Y).map yv) (i : ι) :
    pz (X i) = pz (Y i) ∧ antiholomorphicExponents (X i) = antiholomorphicExponents (Y i) := by
  set L := gammaWeightBound X Y
  let e := Fintype.equivFin ι
  let c : ι → ℕ := fun j => (L + 2) * ((e j : ℕ) + 1)
  have hLc : ∀ j, L + 2 ≤ c j := fun j => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hL : ∀ j x, x ∈ X j ∨ x ∈ Y j → x.1.natAbs ≤ 2 * c j := fun j x h => by
    have := natAbs_weight_le_bound (i := j) h
    have := hLc j
    omega
  have hz : ∀ j x, x ∈ X j ∨ x ∈ Y j → |x.2.re| < 1 := fun j x h => h.elim (hX j x) (hY j x)
  have hl : ∀ j x, x ∈ X j ∨ x ∈ Y j → |(x.1 : ℝ)| ≤ L := fun j x h => by
    have h1 := natAbs_weight_le_bound (i := j) h
    have : |x.1| ≤ (L : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    exact_mod_cast this
  have hc : ∀ i j, i ≠ j → 2 * (((L : ℝ) + 2) / 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := fun i j hij => by
    have d : ((e i : ℕ) : ℤ) - (e j : ℕ) ≠ 0 := fun h => hij (e.injective (Fin.ext (by omega)))
    have h1 := Int.one_le_abs d
    have h2 : ((L : ℤ) + 2) ≤ |((c i : ℕ) : ℤ) - (c j : ℕ)| := by
      rw [show ((c i : ℕ) : ℤ) - (c j : ℕ) = ((L : ℤ) + 2) * (((e i : ℕ) : ℤ) - (e j : ℕ)) by
        simp only [c]; push_cast; ring, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < L + 2)]
      nlinarith
    have h3 : ((L : ℝ) + 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := by exact_mod_cast h2
    linarith
  obtain ⟨t1, Hp⟩ := H (fun j => (c j : ℤ)) fun j => by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hLc j
  obtain ⟨t2, Hn⟩ := H (fun j => -(c j : ℤ)) fun j => by
    rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hLc j
  refine ⟨helperT (fun j => (c j : ℤ)) t1 (fun j => (c j : ℝ)) (fun x => x.2 + (x.1 : ℂ) / 2) (((L : ℝ) + 2) / 2)
    (fun j x h => by simpa using gammaShift_add_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc Hp i,
    helperT (fun j => -(c j : ℤ)) t2 (fun j => (c j : ℝ)) (fun x => x.2 - (x.1 : ℂ) / 2) (((L : ℝ) + 2) / 2)
    (fun j x h => by simpa using gammaShift_sub_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc Hn i⟩
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
theorem tc (In : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) : SolubleTowers.InfCharTensorTotallyComplex := by
  intro k _ _ X Z A uX uZ uA hW φ
  have I := LocalHarmonicAnalysis.locAll.2.1
  have MS : RankinSelbergTheory.ArchimedeanComponentProperty := RankinSelbergTheory.H.MS_holds
  have hA : ∀ w, ∀ x ∈ complexPlaceParameters A w, |x.2.re| < 1 := fun w x hx => (abs_re_isobaricComplexParam_lt_half I MS uA w x hx).trans (by norm_num)
  have hY := abs_re_lt_one_of_mem_prs I MS uX uZ
  obtain ⟨c, S, c0, -, -, C⟩ := In.lemG k A (oneI k) X Z uA AutomorphicTensorProduct.Ar.unit_one uX uZ (by
    filter_upwards [hW] with v hv
    rw [AutomorphicTensorProduct.Ar.isobaricSatake_one In, AutomorphicTensorProduct.Ar.tens_one, hv])
  have hP : (∏ v ∈ S, c v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => c0 v
  have key : ∀ a : CP k → ℤ, (∀ j, ((gammaWeightBound (complexPlaceParameters A) (projectionDatum X Z) : ℕ) : ℤ) + 2 ≤ |a j|) →
      ∃ t, (shT a t (complexPlaceParameters A)).map yv = (shT a t (projectionDatum X Z)).map yv := by
    intro a ha
    obtain ⟨μ, t, hUH, hμ⟩ := exists_unitary_heckeCharacter_even_weight hd a
    have uμ : μ.cusp.Unitary := (Hecke.unitary_iff _).2 hUH
    refine ⟨t, ?_⟩
    have tw : ∀ X : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit (twI μ X) := fun X uX π hπ => by
      obtain ⟨π0, h0, rfl⟩ := Multiset.mem_map.1 hπ
      exact (uX π0 h0).tw uμ
    obtain ⟨g, hg⟩ := exists_isobaric_gammaFactor₂ In.fe _ _ (tw A uA) AutomorphicTensorProduct.Ar.unit_one
    obtain ⟨g', hg'⟩ := exists_isobaric_gammaFactor₂ In.fe _ _ (tw X uX) uZ
    have e := C μ g g' hUH hg hg'
    obtain ⟨D, hD, eD⟩ := gammaFactor_twist_one_eq_shift I In.gj0 A uA μ uμ a t hμ hg
    obtain ⟨D', hD', eD'⟩ := gammaFactor_twist_pair_eq_shift I M X Z uX uZ μ uμ a t hμ hg'
    have h1 : BaseChangeAndInduction.MeromorphicEq (gR (shT a t (complexPlaceParameters A))) fun s => ((∏ v ∈ S, c v)⁻¹ * D⁻¹ * D') * gR (shT a t (projectionDatum X Z)) s := by
      have h2 := (BaseChangeAndInduction.MeromorphicEq.mul (BaseChangeAndInduction.MeromorphicEq.rfl (f := fun _ => ∏ v ∈ S, c v)) eD).symm.trans (e.trans eD')
      have h3 := BaseChangeAndInduction.MeromorphicEq.mul (BaseChangeAndInduction.MeromorphicEq.rfl (f := fun _ => (∏ v ∈ S, c v)⁻¹ * D⁻¹)) h2
      refine (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_).trans (h3.trans (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_))
      · field_simp
      · ring
    refine core' (ok_shT_of_add_two_le_abs ha fun w x hx => ⟨hA w x hx, natAbs_weight_le_bound (.inl hx)⟩)
      (ok_shT_of_add_two_le_abs ha fun w x hx => ⟨hY w x hx, natAbs_weight_le_bound (.inr hx)⟩)
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hP) (inv_ne_zero hD)) hD') h1
  have hsep := parameters_eq_of_shift_map_eq (complexPlaceParameters A) (projectionDatum X Z) hA hY key
  rw [isobaricInfChar_eq_ite A φ, isobaricInfChar_eq_ite X φ, isobaricInfChar_eq_ite Z φ]
  split_ifs
  · rw [(hsep _).1, pz_prs_eq_bind]
  · rw [(hsep _).2, qz_prs_eq_bind]
end SolubleTowers.In
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.GaloisRepresentationBasics
open Matrix SymmetricPowerDeduction.Loc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem _root_.SolubleTowers.In.embeddingParameter_conj₂ (I : T.LocInf) (π : Cusp K (Fin n)) (σ : K ≃+* K) (τ) :
    (π.cj σ).parameterAtEmbedding (τ.comp σ.toRingHom) = π.parameterAtEmbedding τ := by
  obtain ⟨e, h1, h2⟩ : IsConj _ (π.cj σ) π := Cusp.isConj_cusp_conj π σ
  obtain rfl := h1.eq
  let Θ := (cjE σ : GA K (Fin n) ≃ₜ* GA K (Fin n)).toMulEquiv.toMonoidHom
  have hV : ∀ φ ∈ π.1, φ ∘ Θ ∈ (π.cj σ).1 := fun φ h => h2.ge ⟨φ, h, rfl⟩
  have m : ∀ {𝕜 : Type} [RCLike 𝕜] {j j' : GL (Fin n) 𝕜 →* GA K (Fin n)} {P}, (∀ g, Θ (j' g) = j g) →
      Maps j P π.1 → Maps j' P (π.cj σ).1 := fun h => Loc.maps_aut (MonoidHom.id _) (fun _ => rfl) (fun _ h => h)
    (fun X => ⟨X, fun _ => rfl⟩) Θ (cjE σ).surjective h hV (fun _ h => h) fun _ h => h
  have jc : ∀ w g, Θ (jC (cpE σ w) g) = jC w (GeneralLinearGroup.map (tau σ w) g) := fun w g => BaseChangeAndInduction.Ar.galoisConj_complexPlaceIncl σ w g
  have C : ∀ w, (π.cj σ).parameterAtEmbedding ((coE w).comp σ.toRingHom) = π.parameterAtEmbedding (coE w) := fun w => by
    have p := (((I K n π).2 w).1 _).2 rfl
    have q := ((I K n (π.cj σ)).2 (cpE σ w)).1
    have t := complexEmbedding_transport σ w
    have j := jc w
    rcases tau_or σ w with h | h <;> rw [h] at t j
    · rw [show (coE w).comp σ.toRingHom = coE (cpE σ w) from RingHom.ext fun a => (t a).symm, embeddingParam_complex, embeddingParam_complex]
      obtain ⟨a, a1, a2, a3⟩ := p
      exact ((q _).1 ⟨a, a1, a2, m j a3⟩).symm
    · rw [show (coE w).comp σ.toRingHom = conjugateEmbedding₄ (coE (cpE σ w)) from RingHom.ext fun a => (t a).symm, embeddingParam_conj_complex, embeddingParam_complex,
        ← (q _).1 (Loc.complexParameter_conj Θ (cjE σ).surjective j hV p)]
      simp
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real π h, embeddingParam_real (τ := τ.comp σ.toRingHom) _ (rpE σ ⟨_, h⟩).2]
    obtain ⟨β, a, ε, a1, a2, a3, a4⟩ := (((I K n π).1 ⟨_, h⟩).1 _).2 rfl
    refine congrArg _ ((((I K n (π.cj σ)).1 (rpE σ ⟨_, h⟩)).1 _).1 ⟨β, a, ε, a1, a2, a3, m (fun g => ?_) a4⟩).symm
    refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => map_one (GeneralLinearGroup.map (tau σ w'))))
      (map_one (GeneralLinearGroup.map (afH σ)))
    show Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) (rpE σ ⟨_, h⟩) g (rpE σ w') =
      Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) ⟨_, h⟩ g w'
    simp [Pi.mulSingle_apply]
  · exact C w
  · rw [embeddingParam_conj, ← C w, ← embeddingParam_conj]; rfl
end AutomorphicRepresentationsGL.GaloisRepresentationBasics
namespace SolubleTowers.In
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllUnitaryCuspFormsHaveBaseChange WeakBaseChangeInfinitesimalCharacter)
variable {k k' K : Fld} [NumberField k] [NumberField k'] [NumberField K] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem infChar_conj (A : Isob k) (c : k ≃+* k) (φ : k →+* ℂ) : isobaricInfinitesimalCharacter (cjI c A) φ = isobaricInfinitesimalCharacter A (φ.comp c.symm.toRingHom) := by
  unfold isobaricInfinitesimalCharacter BaseChangeAndInduction.cjI
  rw [Multiset.bind_map]
  refine Multiset.bind_congr fun π _ => ?_
  have := embeddingParameter_conj₂ LocalHarmonicAnalysis.locAll.2.1 π.f c (φ.comp c.symm.toRingHom)
  rw [show (φ.comp c.symm.toRingHom).comp c.toRingHom = φ from RingHom.ext fun x => by simp] at this
  show (π.f.cj c).inf φ = _
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, this]
theorem infChar_orbit_eq_sum (A : Isob k) (c : k ≃+* k) (d : ℕ) (φ : k →+* ℂ) :
    isobaricInfinitesimalCharacter (orb c d A) φ = ∑ j ∈ Finset.range d, isobaricInfinitesimalCharacter A (φ.comp (c ^ j).symm.toRingHom) := by
  simp only [← infChar_conj, orb]
  induction d with
  | zero => simp [isobaricInfinitesimalCharacter]
  | succ d ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; simp only [isobaricInfinitesimalCharacter, Multiset.add_bind]
theorem card_fib (C : CycExt k k' d s σ η) (hd : d.Prime) (φ : k →+* ℂ) :
    (Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = φ)).card = d := by
  let _ := (incl C.le).toAlgebra
  let _ := φ.toAlgebra
  have fr : Module.finrank k k' = d := AutomorphicTensorProduct.finrank_cyc C hd
  have : FiniteDimensional k k' := Module.Finite.of_restrictScalars_finite ℚ k k'
  have e : {ψ : k' →+* ℂ // ψ.comp (incl C.le) = φ} ≃ (k' →ₐ[k] ℂ) :=
    { toFun ψ := { ψ.1 with commutes' := fun a => congrArg (fun f : k →+* ℂ => f a) ψ.2 }
      invFun f := ⟨f.toRingHom, RingHom.ext f.commutes⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine Eq.trans ?_ fr
  rw [← AlgHom.card k k' ℂ, ← Fintype.card_congr e, Fintype.card_subtype]
theorem sum_fib (C : CycExt k k' d s σ η) (hd : d.Prime) (ψ : k' →+* ℂ) (F : (k' →+* ℂ) → Multiset ℂ) :
    ∑ j ∈ Finset.range d, F (ψ.comp (σ ^ j).symm.toRingHom) =
      ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = ψ.comp (incl C.le)), F φ' := by
  have inj : Set.InjOn (fun j => ψ.comp (σ ^ j).symm.toRingHom) (Finset.range d) := by
    have key : ∀ i j, i ≤ j → j < d → ψ.comp (σ ^ i).symm.toRingHom = ψ.comp (σ ^ j).symm.toRingHom → i = j := by
      intro i j hij hj e
      have e0 : (σ ^ i).symm = (σ ^ j).symm := RingEquiv.ext fun x => ψ.injective (RingHom.congr_fun e x)
      have e' : σ ^ i = σ ^ j := by simpa using congrArg RingEquiv.symm e0
      have : σ ^ (j - i) = 1 := by rw [pow_sub σ hij, ← e', mul_inv_cancel]
      have hdvd := dvd_of_pow C _ this
      by_contra hne
      have := Nat.le_of_dvd (by omega : 0 < j - i) hdvd
      omega
    intro i hi j hj e
    rcases le_total i j with h | h
    · exact key i j h (Finset.mem_range.1 hj) e
    · exact (key j i h (Finset.mem_range.1 hi) e.symm).symm
  rw [← Finset.sum_image inj]
  congr 1
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_fib C hd, Finset.card_image_of_injOn inj, Finset.card_range])
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext fun a => ?_⟩
  show ψ ((σ ^ j).symm (incl C.le a)) = ψ (incl C.le a)
  rw [(RingEquiv.symm_apply_eq _).2 (sig_pow_fix C j a).symm]
def BaseChangePreservesInfChar (h : k ≤ K) : Prop := (∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A') ∧
  ∀ (A : Isob k) (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))
theorem BaseChangePreservesInfChar.trans (I : AutomorphicTensorProduct.In) {h : k ≤ k'} {h' : k' ≤ K} (a : BaseChangePreservesInfChar h) (b : BaseChangePreservesInfChar h') : BaseChangePreservesInfChar (h.trans h') := by
  have ex : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A' A'', AutomorphicTensorProduct.Unit A' ∧ AutomorphicTensorProduct.Unit A'' ∧ WBC h A A' ∧ WBC h' A' A'' ∧ WBC (h.trans h') A A'' :=
    fun A u => by
      obtain ⟨A', u', w⟩ := a.1 A u
      obtain ⟨A'', u'', w'⟩ := b.1 A' u'
      exact ⟨A', A'', u', u'', w, w', ((I.wops k k' h A A A' A').2 w).2.2.2.2.2 K h' A'' w'⟩
  refine ⟨fun A u => ?_, fun A B u uB W φ => ?_⟩
  · obtain ⟨_, A'', -, u'', -, -, w⟩ := ex A u
    exact ⟨A'', u'', w⟩
  · obtain ⟨A', A'', u', u'', w, w', w''⟩ := ex A u
    rw [TwistActionPoleCount.weakBaseChange_unique₄ I.smo _ uB u'' W w'', b.2 A' A'' u' u'' w', a.2 A A' u u' w]
    rfl
theorem baseChangePreservesInfChar_of_cyclic (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (h : ComplexCyclicInductionAndBaseChange) (C : CycExt k k' d s σ η) (hd : d.Prime) (ad : Adm k)
    (c : IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k')) : BaseChangePreservesInfChar C.le :=
  ⟨fun A u => by
    obtain ⟨A', u', w, -⟩ := TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp I.wops C.le (h k k' d s σ η C hd ad c).2.1 A u
    exact ⟨A', u', w⟩, fun A A' u u' w => (O k k' d s σ η C hd c A A' u u').1 w⟩
theorem adm_up (T : TwF) (C : CycExt k k' d s σ η) (hd : d.Prime) (ad : Adm k) : Adm k' :=
  (T.1 1 k k' (PrimeCyclicTowerLe.step 0 k k k' d s σ η C (PrimeCyclicTowerLe.refl 0 k) hd)).2.2.2.2.2 inferInstance ad
theorem isTotallyComplex_of_le₄ (h : k ≤ K) [IsTotallyComplex k] : IsTotallyComplex K :=
  let _ := (incl h).toAlgebra
  isTotallyComplex_of_algebra k K
theorem baseChangePreservesInfChar_sup_quadratic (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (h : ComplexCyclicInductionAndBaseChange) (cm : Cmp) (T : TwF) {E : Fld} [NumberField E] [IsCMField E] {s σ χ}
    (CE : CycExt Q0 E 2 s σ χ) (nE : ¬ E ≤ k) (ad : Adm k) (e : K = k ⊔ E) :
    ∃ l : k ≤ K, BaseChangePreservesInfChar l ∧ IsTotallyComplex K ∧ Adm K := by
  obtain ⟨t, τ, -, C⟩ := (cm Q0 E 2 s σ χ CE Nat.prime_two k K (rationals_le k) e).resolve_left nE
  have tc : IsTotallyComplex K := isTotallyComplex_of_le₄ (k := E) (e ▸ le_sup_right)
  exact ⟨C.le, baseChangePreservesInfChar_of_cyclic I O h C Nat.prime_two ad (.inr ⟨rfl, tc⟩), tc, adm_up T C Nat.prime_two ad⟩
theorem top (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (h : ComplexCyclicInductionAndBaseChange) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (ad : Adm k) : ∃ (K : Fld) (_ : NumberField K) (l : k' ≤ K), BaseChangePreservesInfChar l ∧ BaseChangePreservesInfChar (C.le.trans l) := by
  obtain ⟨E, _, s₀, σ₀, χ, _, CE, -, hE⟩ := q k' ∅
  obtain ⟨n1, -⟩ := T.2.2.2.2.2.2 k E
  obtain ⟨n2, -⟩ := T.2.2.2.2.2.2 k' E
  obtain ⟨l1, g1, t1, a1⟩ := baseChangePreservesInfChar_sup_quadratic I O h cm T CE (hE k C.le).1 ad (K := k ⊔ E) rfl
  have e : k' ⊔ E = (k ⊔ E) ⊔ k' := by
    rw [sup_comm (k ⊔ E), ← sup_assoc, sup_eq_left.2 C.le]
  rcases cm k k' d s σ η C hd (k ⊔ E) (k' ⊔ E) l1 e with l | ⟨t, τ, -, C1⟩
  · obtain ⟨l2, g2, -⟩ := baseChangePreservesInfChar_sup_quadratic I O h cm T CE (hE k' le_rfl).1 (adm_up T C hd ad) (K := k ⊔ E)
      (by rw [e, sup_eq_left.2 l])
    exact ⟨_, n1, l2, g2, g1⟩
  · obtain ⟨l2, g2, -⟩ := baseChangePreservesInfChar_sup_quadratic I O h cm T CE (hE k' le_rfl).1 (adm_up T C hd ad) (K := k' ⊔ E) rfl
    exact ⟨_, n2, l2, g2, g1.trans I (baseChangePreservesInfChar_of_cyclic I O h C1 hd a1 (.inl t1))⟩
theorem infChar_of_weakBaseChange (I : AutomorphicTensorProduct.In) (O : WeakBaseChangeInfinitesimalCharacter) (h : ComplexCyclicInductionAndBaseChange) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (ad : Adm k) (A : Isob k) (A' : Isob k') (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (w : WBC C.le A A') (φ : k' →+* ℂ) :
    isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl C.le)) := by
  obtain ⟨K, _, l, g', g⟩ := top I O h q cm T C hd ad
  obtain ⟨B, uB, wB⟩ := g'.1 A' u'
  obtain ⟨ψ, rfl⟩ := InductionSelfDuality.exists_ext l φ
  rw [← g'.2 A' B u' uB wB, g.2 A B u uB (((I.wops k k' C.le A A A' A').2 w).2.2.2.2.2 K l B wB)]
  rfl
end SolubleTowers.In
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction In
theorem infA (I : AutomorphicTensorProduct.In) (O : UnitaryConverseTheorem.SolubleBaseChangeInduction.WeakBaseChangeInfinitesimalCharacter) (h : ComplexCyclicInductionAndBaseChange) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) : CyclicTransferInfinitesimalCharacters := by
  intro k k' _ _ d s σ η C hd ad A A' u u'
  refine ⟨infChar_of_weakBaseChange I O h q cm T C hd ad A A' u u', fun w φ => ?_⟩
  obtain ⟨ψ, rfl⟩ := InductionSelfDuality.exists_ext C.le φ
  rw [← infChar_of_weakBaseChange I O h q cm T C hd ad A _ u (TwistActionPoleCount.unit_orb σ d u') ((I.p1 k k' d s σ η C hd A A A' A' u u u' u').2.1.1 w).1,
    infChar_orbit_eq_sum, sum_fib C hd ψ (isobaricInfinitesimalCharacter A')]
theorem infTc (I : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) : InfCharTensorTotallyComplex := In.tc I M hd
theorem infTa (I : AutomorphicTensorProduct.In) (tc : InfCharTensorTotallyComplex) (O : UnitaryConverseTheorem.SolubleBaseChangeInduction.WeakBaseChangeInfinitesimalCharacter) (h : ComplexCyclicInductionAndBaseChange) (q : SplitImaginaryQuadraticExists₂) (cm : Cmp) (T : TwF) : InfCharTensorAdmissible := by
  intro k _ X Z A ad uX uZ uA W φ
  obtain ⟨E, _, s₀, σ₀, χ, _, CE, -, hE⟩ := q k ∅
  obtain ⟨n1, -⟩ := T.2.2.2.2.2.2 k E
  obtain ⟨l, g, t1, -⟩ := baseChangePreservesInfChar_sup_quadratic I O h cm T CE (hE k le_rfl).1 ad (K := k ⊔ E) rfl
  obtain ⟨X', uX', wX⟩ := g.1 X uX
  obtain ⟨Z', uZ', wZ⟩ := g.1 Z uZ
  obtain ⟨A', uA', wA⟩ := g.1 A uA
  obtain ⟨ψ, rfl⟩ := InductionSelfDuality.exists_ext l φ
  rw [← g.2 X X' uX uX' wX, ← g.2 Z Z' uZ uZ' wZ, ← g.2 A A' uA uA' wA]
  refine tc _ X' Z' A' uX' uZ' uA' ?_ ψ
  filter_upwards [wX, wZ, wA, BaseChangeAndInduction.eventually_placeUnder (h := l) W] with w a b c e
  rw [a, b, c, e]
  simp only [tens, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_pow]
end SolubleTowers
end
end
