import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.RemovingCuspPreimages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.Relations

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem openFrequentParallelPair_holds : OpenFrequentParallelPair := fun p _ X hp Q _ _ _ _ _ _ A ok P _ _ _ _ _ _ A₀ t0 u uq nb S hS => by
  obtain ⟨l, m, V, G, G', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := relations_isParallelPair_smaller_curve (A₂ := A₀) (φ := .id P) (mp := A₀.mp) subset_rfl hp ok t0 t0 uq nb hS (fun _ w => w) z5f_ex
  exact ⟨l, m, V, G, G', a1, a2, a3, a4, a5, a6, a7, a8, fun z j b c d => (a9 z j b c d).1⟩
theorem u5_of (la : OpenFrequentParallelPair) : U5 := by
  rintro p _ X hp Q _ _ _ _ _ _ A ok P _ _ _ _ _ _ A₀ t0 u uq nb mt
  obtain ⟨tg, ⟨-, -, nh, -, cu⟩, -⟩ := id ok
  obtain ⟨θ, τ, hθ, hJ, ev⟩ := u5_m hp tg t0 nh uq (frequently_iff.2 fun {T} hT => by
    obtain ⟨z, z', r⟩ := mt _ (la p X hp Q A ok P A₀ t0 u uq nb T hT)
    obtain ⟨j, a, b⟩ := (r 0 1 (by decide)).2
    exact ⟨_, a, _, b⟩)
  have c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, e⟩ => e ▸ (hθ _).trans (θ.commutes a)
  have E : ∀ l, A.HasWeight₂ ⊤ 1 l → ∀ s ∈ A₀.J, u l (A₀.π s) = l (A.π (τ⁻¹ * s * τ)) := by
    obtain ⟨B, h, f, R, _, _, _, _, _, _, A₂, φ, ψ, t2, cm, cφ, cψ, hψ⟩ := u5_c3 hp tg t0 c hJ
    obtain ⟨t, B₀, J, π, mp⟩ := A₀
    obtain ⟨rfl, rfl, rfl, rfl⟩ : t = _ ∧ B = _ ∧ J = _ ∧ π = _ := cm
    have hτ : ∀ s ∈ A₂.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = ψ (A₂.π s) := fun s m => ⟨hJ s m, hψ s m⟩
    have wφ := weight_comp_of_curve_map hp t0 t2 (one_mem _) cφ (k := 1) fun s m => by simpa using m
    have wψ := weight_comp_of_curve_map hp tg t2 c cψ hτ (k := 1)
    obtain ⟨z, z', k⟩ := mt _ (relations_isParallelPair_smaller_curve h hp ok t0 t2 uq nb (ev.and (eventually_places_of_eventually_cofinite (eventually_places_over_mem_compl hp mp.rc.1 mp.rc.1 f))) wφ (e := fun s => A.π (s * (τ⁻¹ * s * τ)⁻¹))
      ⟨cψ, wψ, (eventually_mul_conj_inv_mem (A := A) c).imp fun S o => ⟨o.1, fun s a t b κ k => by
        rw [← (k.2 _ (o.2 t b)).2.2, ← A.mp.mul _ (k.2 _ (o.2 t b)).1 _ (o.2 s a)]
        congr 1; group⟩⟩)
    refine fun l w s m => (hψ s m).symm ▸ sub_eq_zero.1 (congrFun (weight_one_class_eq_zero_of_form hp t2 (weight_sub₂ (wφ _ (weight_map_of_isInjectiveLinearOnHoms hp tg uq w)) (wψ _ w)) (by_contra fun nz => ?_)) (A₂.π s))
    have q : ∀ i j, i ≠ j → IsParallelPair _ A u (z j) (z' i) := fun i j n => by
      obtain ⟨-, a, b⟩ := k i j n
      obtain ⟨⟨⟨W, e, y⟩, o⟩, a⟩ | a := Fin.exists_fin_two.1 a
      · exact b ⟨l, w, nz⟩ o (isClassImageUpToCocycle_of_conjugate c hτ e (conjugate_of_isParallelPair_nonhyperelliptic hp tg nh a y))
      · exact a.2
    exact (k 0 1 (by decide)).1 (conjugate_of_isParallelPair_nonhyperelliptic hp tg nh (q 0 2 (by decide)) (q 1 2 (by decide)))
  obtain ⟨ρ, A₁, cρ, cn, hρ⟩ := exists_groupMap_of_curve_map (u5_pro tg) t0 hJ fun V v s m e o => by
    have e' : (τ⁻¹ * s * τ) • τ⁻¹ • V = τ⁻¹ • V := by rw [mul_smul, smul_inv_smul, mul_smul, e]
    exact cu _ (Pl_smul_valuationSubring v τ⁻¹) _ (hJ s m) e' fun c => u5_ind hp tg (Φ := fun c => c _) (fun _ _ _ _ _ => rfl) (fun l w => f3_res hp (l := l ∘ A.π) (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ w.1) (fun _ o => A.mp.ft o.1) A.mp.ne
      (fun W y => congrFun (form_eq_zero_of_weightZero hp tg w) ⟨W, y⟩) _ (Pl_smul_valuationSubring v τ⁻¹) _ ⟨hJ s m, trivial⟩ e') fun l w => by rw [← E l w s m, o, hom_apply_one_eq_zero (uq.1 l w.1).1]
  have zρ : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 (u c - c ∘ ρ) := fun c z => by
    simpa [neg_add_eq_sub] using d1_lin (-1) (show NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (c ∘ ρ) from ⟨continuousOn_const, z.2.1.comp cρ.continuousOn fun _ _ => trivial, rfl, fun a _ b _ => by simp [trivial_cocycle_map_mul z]⟩) (uq.1 c z).1
  refine ⟨ρ, A₁, θ, cn, fun s o => ⟨_, hJ s (cn.2.2.1 ▸ o), fun a => by rw [← hθ, ← hθ]; exact (τ.apply_symm_apply _).symm, by rw [cn.2.2.2]; exact (hρ s (cn.2.2.1 ▸ o)).symm⟩,
    fun d w => funext fun V => u5_ind hp tg (Φ := fun c => A₀.bz 1 (u c - c ∘ ρ) V) (fun a l m z z' => ?_) (fun l w => ?_) (fun l w => ?_) w⟩
  · rw [show u (a • l + m) - (a • l + m) ∘ ρ = a • (u l - l ∘ ρ) + (u m - m ∘ ρ) from funext fun q => by simp [(uq.1 l z).2.2 a m z']; ring]
    exact congrFun (((co_holds p X hp _ _ _ _ _ A₀.mp ⊤).2 1 _ (zρ l z)).2.1 a _ (zρ m z')) V
  · exact congrFun (form_eq_zero_of_weightZero hp t0 (weight_sub₂ (weight_map_of_isInjectiveLinearOnHoms hp tg uq w) (weight_comp_of_curve_map hp tg t0 c cρ (fun s m => ⟨hJ s m, (hρ s m).symm⟩) l w))) V
  · rw [show u l - l ∘ ρ = 0 from funext fun q => by
      obtain ⟨s, m, rfl⟩ := (galoisActionAndLayers_holds p X hp _ A₀ t0).1 q
      rw [Pi.sub_apply, E l w s m, ← hρ s m]; exact sub_self _]
    simpa using congrFun (cocycle_finset_sum_and_form_sum (A := A₀) hp co_holds ⊤ ∅ (fun _ : Unit => zρ l w.1) 0).2 V
theorem u5_holds : U5 := u5_of openFrequentParallelPair_holds
end ProPGrothendieck.HyperbolicCurves
