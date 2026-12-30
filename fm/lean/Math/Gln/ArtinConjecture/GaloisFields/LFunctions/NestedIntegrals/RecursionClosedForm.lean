import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.Recursion
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Nest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

def SplitRecursionIntegrand (Ψ : List (Grp B) → ℂ) {k : ℕ} (d : Fin (k + 1) → KindTuple B) (θ₀ : ℝ) (θ' : Fin k → ℝ)
    (p : (Fin (d 0).1 → ℝ) × ((j : Fin k) → Fin (d j.succ).1 → ℝ)) : ℂ :=
  w1 W c i M (d 0).2 p.1 * (wD W c i M (Fin.tail d) p.2 *
    Ψ ((vv W i θ₀, l1 W i M (d 0).2 p.1) :: gsD W i M θ' (Fin.tail d) p.2))

theorem meas_pref {k : ℕ} (Ψ : List (Grp B) → ℂ) (d : Fin (k + 1) → KindTuple B)
    (hΨm : Measurable fun q : (Fin (k + 1) → ℝ) × ((j : Fin (k + 1)) → Fin (d j).1 → ℝ) => Ψ (gsD W i M q.1 d q.2)) :
    Measurable fun p : ℝ × (Fin (d 0).1 → ℝ) × (Fin k → ℝ) × ((j : Fin k) → Fin (d j.succ).1 → ℝ) =>
      Ψ ((vv W i p.1, l1 W i M (d 0).2 p.2.1) :: gsD W i M p.2.2.1 (Fin.tail d) p.2.2.2) := by
  have e : (fun p : ℝ × (Fin (d 0).1 → ℝ) × (Fin k → ℝ) × ((j : Fin k) → Fin (d j.succ).1 → ℝ) =>
      Ψ ((vv W i p.1, l1 W i M (d 0).2 p.2.1) :: gsD W i M p.2.2.1 (Fin.tail d) p.2.2.2)) =
      (fun q : (Fin (k + 1) → ℝ) × ((j : Fin (k + 1)) → Fin (d j).1 → ℝ) => Ψ (gsD W i M q.1 d q.2)) ∘
      (fun p : ℝ × (Fin (d 0).1 → ℝ) × (Fin k → ℝ) × ((j : Fin k) → Fin (d j.succ).1 → ℝ) =>
        ((Fin.cons p.1 p.2.2.1 : Fin (k + 1) → ℝ), (Fin.cons p.2.1 p.2.2.2 : (j : Fin (k + 1)) → Fin (d j).1 → ℝ))) := by
    funext p
    simp only [Function.comp_apply]
    rw [nestedGroups_succ]; rfl
  rw [e]
  exact hΨm.comp ((measurable_cons.comp (measurable_fst.prodMk measurable_snd.snd.fst)).prodMk
    (measurable_cons.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)))

theorem bd_pref {k : ℕ} {Ψ : List (Grp B) → ℂ} {K : ℝ} (d : Fin (k + 1) → KindTuple B)
    (hK : ∀ θ t, (∀ j a, t j a ∈ rng W c i ((d j).2 a)) → ‖Ψ (gsD W i M θ d t)‖ ≤ K)
    (θ₀ : ℝ) (θ : Fin k → ℝ) (t₀ : Fin (d 0).1 → ℝ) (t' : (j : Fin k) → Fin (d j.succ).1 → ℝ)
    (h₀ : ∀ a, t₀ a ∈ rng W c i ((d 0).2 a)) (h' : ∀ j a, t' j a ∈ rng W c i ((d j.succ).2 a)) :
    ‖Ψ ((vv W i θ₀, l1 W i M (d 0).2 t₀) :: gsD W i M θ (Fin.tail d) t')‖ ≤ K := by
  have := hK (Fin.cons θ₀ θ) (Fin.cons t₀ t') (box_cons W c i h₀ h')
  rw [nestedGroups_succ] at this
  exact this

theorem recursion_eq_nestedIntegral {P : Finset (Kind B)} (hy : Hy W c i M P) (e₂ : ℝ) (hga : Integrable (ga W i e₂)) :
    ∀ (k : ℕ) (Ψ : List (Grp B) → ℂ), Good W c i M P k Ψ → aux' W c i e₂ M k Ψ = DD W c i M e₂ P k Ψ
  | 0, Ψ, _ => (nestedIntegral_zero W c i M e₂ P Ψ).symm
  | k + 1, Ψ, hΨ => by
    obtain ⟨K, hK⟩ := hΨ.bd
    have hS : ∀ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => LL c P),
        Fin.tail d ∈ Fintype.piFinset (fun _ : Fin k => LL c P) := fun d hd =>
      Fintype.mem_piFinset.2 fun j => Fintype.mem_piFinset.1 hd j.succ
    have hS0 : ∀ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => LL c P), d 0 ∈ LL c P := fun d hd =>
      Fintype.mem_piFinset.1 hd 0
    have step1 : ∀ θ₀ : ℝ, nu' W c i M (fun l => aux' W c i e₂ M k fun gs => Ψ ((vv W i θ₀, l.flatMap kindPointMembers) :: gs)) =
        nuQ W c i M P (fun l => DD W c i M e₂ P k (fun gs => Ψ ((vv W i θ₀, l) :: gs))) := by
      intro θ₀
      refine (nu_eq W c i M hy.mem (fun l => aux' W c i e₂ M k fun gs => Ψ ((vv W i θ₀, l) :: gs)) ?_).trans ?_
      · intro l hl
        have : (fun gs => Ψ ((vv W i θ₀, l) :: gs)) = fun _ => 0 :=
          funext fun gs => hΨ.van _ (by rw [groupRank_cons]; simp only; omega)
        simp only [this, aux_zero]
      · refine levelSum_congr W c i M fun d₀ hd₀ t₀ ht₀ => recursion_eq_nestedIntegral hy e₂ hga k _ ⟨?_, ?_, ?_⟩
        · intro gs hgs; exact hΨ.van _ (by rw [groupRank_cons]; omega)
        · intro d' hd'
          exact (meas_pref W i M Ψ (Fin.cons d₀ d') (hΨ.meas _ (mem_cons c hd₀ hd'))).comp
            (f := fun q : (Fin k → ℝ) × ((j : Fin k) → Fin (d' j).1 → ℝ) => (θ₀, t₀, q.1, q.2))
            (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
        · exact ⟨K, fun d' hd' θ t ht =>
            bd_pref W c i M (Fin.cons d₀ d') (hK _ (mem_cons c hd₀ hd')) θ₀ θ t₀ t ht₀ ht⟩
    have step2 : ∀ θ₀ : ℝ, nuQ W c i M P (fun l => DD W c i M e₂ P k (fun gs => Ψ ((vv W i θ₀, l) :: gs))) =
        ∑ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => LL c P), cm (d 0).1 * cD (Fin.tail d) *
          (((2 * Real.pi : ℂ) ^ k)⁻¹ * ∫ θ' : Fin k → ℝ, gD W i e₂ θ' *
            ∫ p, SplitRecursionIntegrand W c i M Ψ d θ₀ θ' p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d)))) := by
      intro θ₀
      refine core W c i M hy e₂ hga (fun l gs => Ψ ((vv W i θ₀, l) :: gs)) ?_ ?_
      · intro d₀ hd₀ d' hd'
        exact (meas_pref W i M Ψ (Fin.cons d₀ d') (hΨ.meas _ (mem_cons c hd₀ hd'))).comp
          (f := fun p : (Fin d₀.1 → ℝ) × (Fin k → ℝ) × ((j : Fin k) → Fin (d' j).1 → ℝ) => (θ₀, p.1, p.2.1, p.2.2))
          (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)))
      · exact ⟨K, fun d₀ hd₀ d' hd' t₀ θ t' h₀ h' =>
          bd_pref W c i M (Fin.cons d₀ d') (hK _ (mem_cons c hd₀ hd')) θ₀ θ t₀ t' h₀ h'⟩
    obtain ⟨F, hF0, hF⟩ := w1_bd W c i M hy
    obtain ⟨G, hG0, hG⟩ := norm_nestedWeight_le_prod W c i M hy
    have hHm : ∀ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => LL c P),
        Measurable fun x : ℝ × (Fin k → ℝ) × ((Fin (d 0).1 → ℝ) × ((j : Fin k) → Fin (d j.succ).1 → ℝ)) =>
          SplitRecursionIntegrand W c i M Ψ d x.1 x.2.1 x.2.2 := by
      intro d hd
      exact ((w1_meas W c i M hy (d 0).2 (kind_mem_of_mem_levels c (hS0 d hd))).comp measurable_snd.snd.fst).mul
        (((measurable_nestedWeight W c i M hy (Fin.tail d) (Fintype.mem_piFinset.1 (hS d hd))).comp measurable_snd.snd.snd).mul
          ((meas_pref W i M Ψ d (hΨ.meas d hd)).comp
            (f := fun x : ℝ × (Fin k → ℝ) × ((Fin (d 0).1 → ℝ) × ((j : Fin k) → Fin (d j.succ).1 → ℝ)) =>
              (x.1, x.2.2.1, x.2.1, x.2.2.2))
            (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)))))
    have hSz : ∀ d : Fin (k + 1) → KindTuple B, ∀ᵐ p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d))),
        p ∈ {p : (Fin (d 0).1 → ℝ) × ((j : Fin k) → Fin (d j.succ).1 → ℝ) |
          (∀ a, p.1 a ∈ rng W c i ((d 0).2 a)) ∧ ∀ j a, p.2 j a ∈ rng W c i ((d j.succ).2 a)} := by
      intro d
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_range_boxMeasure W c i (d 0).2),
        Measure.quasiMeasurePreserving_snd.ae (ae_mem_range_nestedMeasure W c i (Fin.tail d))] with p h1 h2 using ⟨h1, h2⟩
    have hbd : ∀ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => LL c P), ∀ θ₀ θ',
        ∀ p ∈ {p : (Fin (d 0).1 → ℝ) × ((j : Fin k) → Fin (d j.succ).1 → ℝ) |
          (∀ a, p.1 a ∈ rng W c i ((d 0).2 a)) ∧ ∀ j a, p.2 j a ∈ rng W c i ((d j.succ).2 a)},
        ‖SplitRecursionIntegrand W c i M Ψ d θ₀ θ' p‖ ≤ F (d 0).1 * ((∏ j : Fin k, G (d j.succ).1) * K) := by
      intro d hd θ₀ θ' p hp
      rw [SplitRecursionIntegrand, norm_mul, norm_mul]
      exact mul_le_mul (hF _ (kind_mem_of_mem_levels c (hS0 d hd)) _ hp.1)
        (mul_le_mul (hG _ (Fintype.mem_piFinset.1 (hS d hd)) _ hp.2)
          (bd_pref W c i M d (hK d hd) θ₀ θ' p.1 p.2 hp.1 hp.2) (norm_nonneg _)
          (Finset.prod_nonneg fun j _ => hG0 _)) (by positivity) (hF0 _)
    have hI : ∀ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => LL c P),
        Integrable (fun θ₀ => ga W i e₂ θ₀ * ∫ θ' : Fin k → ℝ, gD W i e₂ θ' *
          ∫ p, SplitRecursionIntegrand W c i M Ψ d θ₀ θ' p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d)))) := fun d hd =>
      int_outer (μ := volume) (ν := volume) (ρ := (bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d))) hga
        (integrable_gD W i e₂ hga k) (hHm d hd) (Sx := Set.univ) (ae_of_all _ fun _ => trivial) (hSz d)
        (fun θ₀ _ θ' p hp => hbd d hd θ₀ θ' p hp)
    have hI2 : ∀ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => LL c P),
        Integrable (fun q : ℝ × (Fin k → ℝ) => ga W i e₂ q.1 * (gD W i e₂ q.2 *
          ∫ p, SplitRecursionIntegrand W c i M Ψ d q.1 q.2 p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d)))))
          ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin k => (volume : Measure ℝ))) := fun d hd =>
      int_two (μ := volume) (ν := Measure.pi fun _ : Fin k => (volume : Measure ℝ))
        (ρ := (bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d))) hga
        (integrable_gD W i e₂ hga k) (hHm d hd) (hSz d) (fun θ₀ θ' p hp => hbd d hd θ₀ θ' p hp)
    rw [aux_succ]
    simp_rw [step1, step2]
    have e1 : ∀ θ₀ : ℝ, ga W i e₂ θ₀ * ∑ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => LL c P),
        cm (d 0).1 * cD (Fin.tail d) * (((2 * Real.pi : ℂ) ^ k)⁻¹ * ∫ θ' : Fin k → ℝ, gD W i e₂ θ' *
            ∫ p, SplitRecursionIntegrand W c i M Ψ d θ₀ θ' p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d)))) =
        ∑ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => LL c P),
          (cm (d 0).1 * cD (Fin.tail d) * ((2 * Real.pi : ℂ) ^ k)⁻¹) * (ga W i e₂ θ₀ * ∫ θ' : Fin k → ℝ, gD W i e₂ θ' *
            ∫ p, SplitRecursionIntegrand W c i M Ψ d θ₀ θ' p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d)))) := by
      intro θ₀
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [integral_congr_ae (Eventually.of_forall e1), integral_finsetSum _ fun d hd => (hI d hd).const_mul _,
      Finset.mul_sum]
    unfold DD
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [integral_const_mul]
    have hin : ∀ θ : Fin (k + 1) → ℝ, ∫ t, wD W c i M d t * Ψ (gsD W i M θ d t) ∂productBoxMeasure W c i d =
        ∫ p, SplitRecursionIntegrand W c i M Ψ d (θ 0) (Fin.tail θ) p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d))) := by
      intro θ
      rw [show productBoxMeasure W c i d = Measure.pi fun j => bm W c i (d j).2 from rfl, int_pi_cons]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [SplitRecursionIntegrand, nestedWeight_succ, nestedGroups_succ, mul_assoc]
      rfl
    have hθ : ∫ θ : Fin (k + 1) → ℝ, gD W i e₂ θ *
          ∫ p, SplitRecursionIntegrand W c i M Ψ d (θ 0) (Fin.tail θ) p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d))) =
        ∫ θ₀, ga W i e₂ θ₀ * ∫ θ' : Fin k → ℝ, gD W i e₂ θ' *
          ∫ p, SplitRecursionIntegrand W c i M Ψ d θ₀ θ' p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d))) := by
      rw [volume_pi, int_pi_cons (fun _ : Fin (k + 1) => (volume : Measure ℝ))]
      have e2 : ∀ q : ℝ × (Fin k → ℝ), gD W i e₂ (Fin.cons q.1 q.2 : Fin (k + 1) → ℝ) *
          ∫ p, SplitRecursionIntegrand W c i M Ψ d ((Fin.cons q.1 q.2 : Fin (k + 1) → ℝ) 0) (Fin.tail (Fin.cons q.1 q.2 : Fin (k + 1) → ℝ)) p
            ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d))) =
          ga W i e₂ q.1 * (gD W i e₂ q.2 *
            ∫ p, SplitRecursionIntegrand W c i M Ψ d q.1 q.2 p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d)))) := by
        intro q
        rw [gD, Fin.prod_univ_succ, mul_assoc]
        rfl
      simp_rw [e2]
      rw [integral_prod _ (hI2 d hd)]
      refine integral_congr_ae (Eventually.of_forall fun θ₀ => ?_)
      exact integral_const_mul (μ := Measure.pi fun _ : Fin k => (volume : Measure ℝ)) (ga W i e₂ θ₀)
        (fun θ' => gD W i e₂ θ' * ∫ p, SplitRecursionIntegrand W c i M Ψ d θ₀ θ' p ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d))))
    simp_rw [hin]
    rw [hθ, show cD d = cm (d 0).1 * cD (Fin.tail d) from by rw [cD, Fin.prod_univ_succ]; rfl, pow_succ, mul_inv]
    ring

end ArtinGaloisProofs.A6Nest
