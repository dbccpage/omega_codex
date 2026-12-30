import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.CornerAnalytic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g)
theorem mem_fixer_insert_of_mem_fixer_vertexField {v} {s : S.X.Au} (h : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) : s ∈ S.X.PointwiseFixingSubgroup (insert S.t S.X.ConstantField₃) :=
  mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 h _ (S.curveCondition v).1, fun a => mem_Fx_iff_forall_apply_eq.1 h _ ((S.M v).algebraMap_mem a)⟩
theorem not_isProPPuncturedSphereGroup_of_mem_placesOver {v} {W} (h : W ∈ S.X.PP S.t S.Bᶜ) : ¬ S.IsMarkedPlaceAtVertex v W := fun ⟨b, _, _, hs, e⟩ => h.2.2 (e ▸ smul_mem_PP_of_mem_Fx_insert_Cs (mem_fixer_insert_of_mem_fixer_vertexField S hs) (S.marking₂ b).1).2.2
theorem sheet_centre_mem_placesOver_compl {O} (U : S.SheetDatum O) : U.V ∈ S.X.PP S.t S.Bᶜ := ⟨U.ok.2.1.1.1, U.ok.2.1.1.2.1, (U.ok.2.2.2.1 _ U.ok.2.1.1.2.2).1⟩
theorem automorphismCondition_conj_of_eventually [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {v} (f : Q) (h : AutomorphismCondition S.X (· ∈ S.X.PointwiseFixingSubgroup (S.M v))) {P : Q → Prop} (hP : ∀ᶠ b in 𝓝 1, P b) :
    AutomorphismCondition S.X fun s => P (f * S.π v s * f⁻¹) := by
  obtain ⟨A, a, o, m⟩ := mem_nhds_iff.1 hP
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  obtain ⟨T, fT, hT⟩ := S.con v N.toOpenSubgroup
  refine automorphismCondition_mono (automorphismCondition_and h ⟨T, fT, fun s hs => Fx_antitone Set.subset_union_left hs⟩) fun s hs => a (hN (N.isNormal'.conj_mem _ (hT s ?_) f))
  exact mem_Fx_iff_forall_apply_eq.2 fun x hx => hx.elim (mem_Fx_iff_forall_apply_eq.1 hs.2 x) (mem_Fx_iff_forall_apply_eq.1 hs.1 x)
omit [Group Q] in
theorem continuousOn_of_eventually_norm_sub_le {O : Set Q} {f : Q → ℂ_[p]} (h : ∀ a ∈ O, ∀ δ > 0, ∀ᶠ b in 𝓝 a, ‖f b - f a‖ ≤ δ) : ContinuousOn f O := fun a u =>
  ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε e => (h a u (ε / 2) (half_pos e)).mono fun b k => by rw [dist_eq_norm]; exact k.trans_lt (half_lt_self e))
end
theorem towerLevels_of_seriesCocycleProperties : W0 → PowerSeriesValueBounds → HomomorphismsWithGivenValues → SeriesCocycleProperties → LayerRepresentations → FieldNaturality → CornerRules → CornerAnalyticAlongLine → CornerJetsAlongTrivialCharacterLine := by
  intro w mp hm ks sb hf cr an p _ _ hp
  obtain ⟨_, hm⟩ := hm p hp
  obtain ⟨_, ks⟩ := ks p hp
  obtain ⟨_, sb⟩ := sb p hp
  refine ⟨0, fun Q _ _ _ _ _ g h S O x a1 a2 a3 α U ω M hα hω hs => ?_⟩
  obtain ⟨m1, m2, -⟩ := hm Q g h S O x a1 a2 a3
  obtain ⟨k1, -, k3⟩ := ks Q g h S O x a1 a2 a3
  obtain ⟨L, le, eL, -, -, sb⟩ := sb Q g h S O x a1 a2 a3 U.v O le_rfl
  obtain ⟨zl, lx, nl⟩ := m1 α
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r0 := inv_pos.2 p0
  obtain ⟨c, cx, hc⟩ := k1 α _ M ω r0 (by rwa [inv_mul_cancel_right₀ p0.ne']) hω hs
  have n1 : ∀ a ∈ O.toSubgroup, ‖NodalCurveWithGroup.hm O.toSubgroup (fun i => (x i : Q)) α a‖ ≤ 1 := fun a u => (nl a u).1.trans hα
  clear nl m1 k1
  generalize NodalCurveWithGroup.hm O.toSubgroup (fun i => (x i : Q)) α = l at *
  have ad : ∀ a ∈ O.toSubgroup, ∀ b ∈ O.toSubgroup, l (a * b) = l a + l b := fun a u b v => by simpa using (zl.2.2.2 a u b v).2
  have l1 : l 1 = 0 := by simpa using ad 1 (one_mem _) 1 (one_mem _)
  have c1 : c 1 = 0 := by simpa [l1, expSeries_zero₃] using (hc 1 (one_mem _)).2.1 1 (one_mem _)
  obtain ⟨R, un⟩ := sb 2 (fun a => !![1, l a; 0, 1]) U.f (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
    fin_cases i <;> fin_cases j
    exacts [continuousOn_const, zl.2.1, continuousOn_const, continuousOn_const]) (by simp [l1, Matrix.one_fin_two]) fun a u b v => by simp [ad a u b v, add_comm]
  have mJ : ∀ s ∈ S.X.PointwiseFixingSubgroup L, s ∈ S.X.PointwiseFixingSubgroup (S.M U.v) ∧ U.f * S.π U.v s * U.f⁻¹ ∈ O.toSubgroup := fun s u =>
    ⟨(eL.le u).1, O.isNormal'.conj_mem _ (eL.le u).2 _⟩
  have gJ : AutomorphismCondition S.X (· ∈ S.X.PointwiseFixingSubgroup L) := automorphismCondition_mono ((additive_character_small_and_unramified R).2.2.1 1 one_pos) fun _ u => u.1
  have co : ∀ s ∈ S.X.PointwiseFixingSubgroup L, ∀ s' ∈ S.X.PointwiseFixingSubgroup L, c (U.f * S.π U.v (s * s') * U.f⁻¹) = c (U.f * S.π U.v s * U.f⁻¹) + ex (l (U.f * S.π U.v s * U.f⁻¹)) * c (U.f * S.π U.v s' * U.f⁻¹) :=
    fun s u s' v => by rw [← (hc _ (mJ s u).2).2.1 _ (mJ s' v).2, S.mul _ s (mJ s u).1 s' (mJ s' v).1, conj_mul]
  have gc : ∀ δ > 0, AutomorphismCondition S.X fun s => Bd ‖(p : ℂ_[p])‖ δ (c (U.f * S.π U.v s * U.f⁻¹)) := fun δ e =>
    automorphismCondition_conj_of_eventually S U.f (automorphismCondition_mono gJ fun s u => (mJ s u).1) (P := fun b => Bd ‖(p : ℂ_[p])‖ δ (c b)) (by
      have := (hc 1 (one_mem _)).2.2 δ e
      simp only [c1, sub_zero] at this
      rwa [norm_prime_eq_inv₂])
  have ic : ∀ W ∈ S.X.PP S.t S.Bᶜ, ∀ s ∈ S.X.PointwiseFixingSubgroup L, s • W = W → c (U.f * S.π U.v s * U.f⁻¹) = 0 := fun W u s v e => by
    rw [un W u.1 (not_isProPPuncturedSphereGroup_of_mem_placesOver S u) s (mJ s v).1 e, mul_one, mul_inv_cancel, c1]
  have hV := sheet_centre_mem_placesOver_compl S U
  obtain ⟨E, M', b, v, e⟩ := corner_analytic_on_disc R co hf an hp (Fx_antitone (Set.singleton_subset_iff.2 (le (S.curveCondition _).1))) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) gc ic hV
  have R3 := isUnramifiedContinuousRep_unipotent_three R co (norm_prime_eq_inv₂ (p := p) ▸ r0) gc ic
  rw [norm_prime_eq_inv₂] at b v
  obtain ⟨ge, sh⟩ := cr p S.X hp S.t S.B (S.X.PointwiseFixingSubgroup L) _ hV
  refine ⟨(U.ρ : ℂ_[p]) • E, ⟨_, series_bounded_smul _ b⟩, fun z hz ψ c' zc hx => ?_, fun c₀ c₁ z2 hx => ?_⟩
  · have nz : ∀ a ∈ O.toSubgroup, ‖z * l a‖ ≤ (p : ℝ)⁻¹ := fun a u => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (n1 a u)).trans hz.le
    have xp := fun a u b v => ((w.1 p ℂ_[p] hp norm_one.le).1 _ _ (nz a u) (nz b v)).2
    have m := fun f N (k : Bd (p : ℝ)⁻¹ N f) => (mp p f _ N hp k).2 z hz
    have := m2 ψ c' (fun a => exp (z * l a)) (fun a => sv (c a) z) zc ⟨fun a u => ?_, continuousOn_of_eventually_norm_sub_le fun a u δ e => ((hc a u).2.2 δ e).mono fun b k => ?_, by simp [l1], fun a u b v => ⟨?_, ?_⟩⟩
      (funext fun i => (hx i).1.trans (by rw [← lx]; rfl)) (funext fun i => (hx i).2.trans (by rw [← cx]; rfl))
    · rw [show sv ((U.ρ : ℂ_[p]) • E) z = U.ρ * sv E z by simp only [sv, PowerSeries.coeff_smul, smul_eq_mul, mul_assoc, tsum_mul_left], ← v z hz]
      refine congrArg (fun m : Matrix _ _ ℂ_[p] => (U.ρ : ℂ_[p]) * m 0 1) ((ge 2 _ _).1 (automorphismCondition_mono gJ fun s u => ?_))
      simp only [(this _ (mJ s u).2).1, (this _ (mJ s u).2).2]
    · refine tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_iff_norm_sub_tendsto_zero.1 ((zl.2.1 a u).tendsto.const_mul z)).congr' ?_)
      exact eventually_mem_nhdsWithin.mono fun b k => (xp b k a u).1.symm
    · have := ((m _ _ k).2.1 _ _ (hc a u).1).1
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]; exact (m _ _ k).1
    · simp only [ad a u b v, mul_add]; exact (xp a u b v).2 (Commute.all _ _)
    · have q := (m _ _ (hc a u).1).2.2 (l a) (by rw [inv_mul_cancel_right₀ p0.ne']; exact n1 a u)
      simp only [(hc a u).2.1 b v]
      rw [((m _ _ (hc a u).1).2.1 _ _ (bd_one_mul r0.le q.1 (hc b v).1)).1, ((m _ _ q.1).2.1 _ _ (hc b v).1).2, q.2]
  have ct : ∀ k, ContinuousOn (fun a => (c a).coeff k) O.toSubgroup := fun k => continuousOn_of_eventually_norm_sub_le fun a u δ e =>
    ((hc a u).2.2 (δ * (p : ℝ)⁻¹ ^ k) (by positivity)).mono fun b q => by rw [← map_sub]; exact le_of_mul_le_mul_right (q k) (by positivity)
  have := k3 l c₀ c₁ (fun a => (c a).coeff 0) (fun a => (c a).coeff 1) z2 ⟨zl, ⟨continuousOn_const, ct 0, rfl, fun a u b v => ⟨(mul_one _).symm, by
      simp only [(hc a u).2.1 b v, map_add, coeff_zero_expSeries_mul, Pi.one_apply, one_mul]⟩⟩, ct 1, fun a u b v => by simp only [(hc a u).2.1 b v, map_add, coeff_one_expSeries_mul, add_assoc]⟩
    (funext fun i => (hx i).1.trans (by rw [← cx]; rfl)) (funext fun i => (hx i).2.trans (by rw [← cx]; rfl))
  have q := (ge 3 (fun s => (fun a => !![1, 0, c₀ a; l a, 1, c₁ a; 0, 0, 1]) (U.f * S.π U.v s * U.f⁻¹))
    (fun s => (fun a => !![1, 0, (c a).coeff 0; l a, 1, (c a).coeff 1; 0, 0, 1]) (U.f * S.π U.v s * U.f⁻¹))).1 (automorphismCondition_mono gJ fun s u => by
      simp only [(this _ (mJ s u).2).1, (this _ (mJ s u).2).2])
  obtain ⟨β, q'⟩ := (sh _ _ _).2.1 R3
  have v0 := v 0 (by rwa [norm_zero])
  simp only [zero_mul, exp_zero, sv_zero_eq_coeff_zero] at v0
  rw [jb, jb, q, PowerSeries.coeff_smul, PowerSeries.coeff_smul, e, ← v0, q']
  exact ⟨rfl, rfl⟩
end ProPGrothendieck.PadicSimpsonCocycles
