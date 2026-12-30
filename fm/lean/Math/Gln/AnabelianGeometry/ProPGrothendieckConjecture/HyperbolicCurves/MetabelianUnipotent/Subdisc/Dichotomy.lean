import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Subdisc.GaloisConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Subdisc.Domain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.ConjugationDichotomy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.PowerDifferenceDeterminant

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Topology
theorem bd_end (zp : PowersReducibleOfScalarOpenSubgroup) {p r m : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] (r2 : 2 ≤ r) (o : Fin r)
    {ρ : E →* Matrix (Fin r) (Fin r) ℂ_[p]} (b2 : Continuous ρ) (b3 : ∀ g, Tendsto (fun k => ρ g ^ p ^ k) atTop (𝓝 1)) {t : ℂ_[p]} (y2 : t ≠ 0) {b : E → Matrix (Fin r) (Fin r) ℂ_[p]} (b1 : ∀ g, b g = t • ρ g)
    (sp : Submodule.span ℂ_[p] (b '' Subgroup.closure (Set.range fun g : E => g ^ (m * p ^ r))) = ⊤) (K : (∀ x, bracketKroneckerMap ℂ_[p] r x ∈ Submodule.span ℂ_[p] (Set.range fun g => beA (b g))) ∨
      ∀ i j, ∃ c : Matrix _ _ ℂ_[p], (∀ x : Matrix _ _ ℂ_[p], (c * bracketKroneckerMap ℂ_[p] r x).trace = (x - x o o • 1 : Matrix _ _ _) i j) ∧ ∀ g, (c * beA (b g)).trace = 0) : HasMaximalConjugationSpan (Set.range b) := by
  refine K.elim (fun K => ?_) fun K => ?_
  · obtain ⟨-, c1, c2⟩ := span_kroneckerAdjugate_mul_closed ρ y2 b1 rfl
    refine (le_finrank_of_bracketKroneckerMap_mem r2 _ c1 c2 K).trans (Submodule.finrank_mono (Submodule.span_mono ?_))
    rintro _ ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, rfl⟩
  · choose c c1 c2 using K
    simp only [b1, kroneckerAdjugate_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_zero, mul_eq_zero, y2, pow_ne_zero _ y2, false_or] at c2
    obtain ⟨U, u1, u2, u3⟩ := exists_nhds_one_scalar_of_trace_eq_zero o c c1 fun j l => by simpa [kroneckerAdjugate_one] using c2 j l 1
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (u1.preimage b2) (by simpa using u2)
    refine (zp p r E ρ r2 b2 b3 W.toOpenSubgroup r (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (fun g k => ⟨_, u3 _ (hW k) fun j l => c2 j l g⟩) (eq_top_iff.2 (sp.ge.trans (Submodule.span_le.2 ?_)))).elim
    rintro _ ⟨g, k, rfl⟩
    refine b1 g ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, Subgroup.closure_mono ?_ k, rfl⟩)
    rintro _ ⟨v, rfl⟩
    exact ⟨v ^ m, (pow_mul _ _ _).symm⟩
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y₀ Y : ClosedProPSurfaceGroup p} {A₀ : Cu X Y₀.Q} {A : Cu X Y.Q} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h} (H : analyticCocycleFamilyData p ⊤ x i) (en : EnumeratesComplementOfPair₂ i e) [IsDomain (subdiscRing A ⊤)]
  (d0 : ∃ ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1) (o : Fin r) {E : Type} [Group E] {κ : E →* MulAut Y.Q} (tv : ∀ g, IsTrivialOnHoms p ⊤ (κ g) ∧ quotientsConvergeUniformly p ⊤ (κ g))
  {a : E → Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p ⊤)} (ha : ∀ g ψ, (a g).map (·.1 ψ) = my ⊤ x i e (κ g) ψ.1)
include H en d0 o tv ha
theorem bd_sd [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (cκ : Continuous fun z : E × Y.Q => κ z.1 z.2) (tg : A.IsProPGroupOfCurve₂) (h2 : 2 ≤ h) (hT : HoldsNearIdentity₃ X fun s => ∀ k, IsHomTrivialGaloisPair A₀ A s k → ∃ g, κ g = k) {n : ℕ}
    (sd : ∀ g, A.ActsByScalarsOnSubdisc (κ (g ^ (n + 1)))) : ScalarActionNearOne A₀ A := by
  have R := fun ζ => bd_rho H en cκ (ζ := ζ) tv
  let w : AnalyticFunctionAlgebra₂ p ⊤ := ⟨_, H.W (x i)⟩ - 1
  let q := subdiscQuotientMap A ⊤
  have q0 : ∀ φ, q φ = 0 ↔ ∀ ψ, A.KillsWeightOneKernel ψ → φ.1 ψ = 0 := subdiscQuotientMap_eq A ⊤
  have pr : ∀ {f g}, q (f * g) = 0 → q f ≠ 0 → q g = 0 := fun z n => (mul_eq_zero.1 ((map_mul q _ _).symm.trans z)).resolve_left n
  have w0 : q w ≠ 0 := fun z => d0.elim fun ξ k => k.2 (sub_eq_zero.1 ((q0 _).1 z ξ k.1))
  obtain ⟨ξ, dξ, x0⟩ := id d0
  replace x0 := sub_ne_zero.2 x0
  obtain ⟨ρ, a1, a2, -⟩ := R ξ x0
  obtain ⟨N, hN⟩ := bd_near cκ (isClosed_eq ((b1_con (n + 1)).comp (a2.const_smul ((ξ.1 (x i) - 1) ^ 2))) (continuous_const (y := 0))) fun g c z => by
    rw [Set.mem_ofPred_eq, Function.comp_apply, Pi.smul_apply, ← a1, z, actionMatrix_one_eq_smul_one H.U en ξ.2.1] at c
    exact b1_one n (pow_ne_zero _ x0) c
  obtain ⟨-, g1, g2, -⟩ := galoisActionAndLayers_holds p X Y.odd Y.Q A tg
  refine nearOne_mono (nearOne_and (g2 N).1 hT) ?_
  rintro s ⟨⟨k, b, c⟩, f⟩ k' kr
  obtain rfl := g1 s k k' b kr.1
  obtain ⟨g, rfl⟩ := f k kr
  have ev : ∀ ψ, (b1_D (n + 1) (a g)).1 ψ = b1_D (n + 1) (my ⊤ x i e (κ g) ψ.1) := fun ψ => ha g ψ ▸ b1_map (n + 1) ((Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val.toRingHom) (a g)
  have sc : ∀ j l, q (a g j l - (1 : Matrix _ _ ℂ_[p]) j l • a g o o) = 0 := fun j l => by
    refine pr (f := b1_D (n + 1) (a g)) (pr ((q0 _).2 fun ψ dψ => ?_) w0) fun z => hN g c ?_
    · change (ψ.1 (x i) - 1) * ((b1_D (n + 1) (a g)).1 ψ * ((a g).map (·.1 ψ) j l - _ * (a g).map (·.1 ψ) o o)) = 0
      rw [ev, ha, mul_eq_zero, mul_eq_zero, or_iff_not_imp_left, or_iff_not_imp_left]
      intro y z
      obtain ⟨τ, b1, -, -, b2⟩ := R ψ y
      obtain ⟨t, ht⟩ := (b2 _).2 (sd g ψ dψ)
      exact sub_eq_zero.2 (b1_sc (n + 1) (by rw [b1, smul_pow, ← map_pow, ht, smul_smul]) z j l o)
    · rw [Set.mem_ofPred_eq, Function.comp_apply, Pi.smul_apply, ← a1, ← ev]
      exact (q0 _).1 z ξ dξ
  have := Fin.nontrivial_iff_two_le.2 h2
  refine scalar_on_cohomology_across_wall H (toSubdiscFractionField_eq A ⊤) d0 (by rintro (j | j) <;> obtain ⟨k, c⟩ := exists_ne j <;> exact ⟨.inl k, by simp [c]⟩) (tv g).1 fun ψ dψ y => ?_
  obtain ⟨τ, b1, -, -, b2⟩ := R ψ (sub_ne_zero.2 y)
  refine (b2 g).1 ⟨((ψ.1 (x i) - 1) ^ 2)⁻¹ * (a g o o).1 ψ, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ (pow_ne_zero _ (sub_ne_zero.2 y)), ← b1, ← ha]
  ext j l
  exact (sub_eq_zero.1 ((q0 _).1 (sc j l) ψ dψ)).trans (mul_comm _ _)
theorem subdisc_trace_dichotomy (b2 : B2) {σ m} (km : subdiscGaloisCompatible A ⊤ x i e σ m) (ok : (subdiscEvaluationData A ⊤ x i e σ m).Ok) (hT : HoldsNearIdentity₃ X fun s => ∀ k, A.IsCompatibleAutomorphismPair s k → ∃ c : E →* E, ∀ g, κ (c g) = k * κ g * k⁻¹)
    (so : A.HoldsGenericallyOnSubdisc (MatricesSpanTop ⊤ x i e ((Subgroup.closure (Set.range fun g : E => g ^ (r.factorial * p ^ r))).map κ))) : A.HoldsGenericallyOnSubdisc fun ψ => MatricesSpanTop ⊤ x i e ((Subgroup.closure (Set.range fun g : E => g ^ (r.factorial * p ^ r))).map κ) ψ ∧
      ((∀ y, bracketKroneckerMap ℂ_[p] r y ∈ Submodule.span ℂ_[p] (Set.range fun g => beA ((a g).map (·.1 ψ)))) ∨
      ∀ i j, ∃ c : Matrix _ _ ℂ_[p], (∀ y : Matrix _ _ ℂ_[p], (c * bracketKroneckerMap ℂ_[p] r y).trace = (y - y o o • 1 : Matrix _ _ _) i j) ∧ ∀ g, (c * beA ((a g).map (·.1 ψ))).trace = 0) := by
  classical
  have ch := H.ch
  obtain ⟨T, fT, hT⟩ := hT
  obtain ⟨δ, dL, d1, so⟩ := so
  lift δ to AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Y.Q) using dL
  let w : AnalyticFunctionAlgebra₂ p ⊤ := ⟨_, H.W (x i)⟩ - 1
  let q := subdiscQuotientMap A ⊤
  have q0 : ∀ φ, q φ = 0 ↔ ∀ ψ, A.KillsWeightOneKernel ψ → φ.1 ψ = 0 := subdiscQuotientMap_eq A ⊤
  have pr : ∀ {f g}, q (f * g) = 0 → q f ≠ 0 → q g = 0 := fun z n => (mul_eq_zero.1 ((map_mul q _ _).symm.trans z)).resolve_left n
  have w0 : q w ≠ 0 := fun z => d0.elim fun ξ k => k.2 (sub_eq_zero.1 ((q0 _).1 z ξ k.1))
  have d2 : q δ ≠ 0 := fun z => d1.elim fun ξ k => k.2 ((q0 _).1 z ξ k.1)
  have am : ∀ g g', (a g).map q * (a g').map q = q (w ^ 2) • (a (g * g')).map q := fun g g' => by
    refine Matrix.map_mul.symm.trans ?_
    rw [← matrix_map_smul_ringHom, matrix_ext_of_map_apply (a := a g * a g') fun ψ => ?_]
    have := actionMatrix_mul_eq_smul_actionMatrix H.U en ch (tv g).1.1 (tv g').1.1 (dp_sym (tv g').1.1) ψ.2.1
    rw [character_comp_eq_of_tv H (tv g).1, show ψ.1 _ = _ from congrFun (character_comp_eq_of_tv H (tv g).1 ψ) _] at this
    rw [matrix_map_eval_mul, matrix_map_eval_smul, ha, ha, ha, map_mul]; exact this
  have a1 : (a 1).map q = q (w ^ 2) • (1 : Matrix _ _ _) := by
    rw [matrix_ext_of_map_apply (a := a 1) (b := w ^ 2 • 1) fun ψ => ?_, matrix_map_smul_ringHom, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [ha, matrix_map_eval_smul, Matrix.map_one _ rfl rfl, map_one]; exact actionMatrix_one_eq_smul_one H.U en ψ.2.1
  have ev : ∀ g ψ k, ((a g).map q).map (subdiscRingLift A ⊤ ((Pi.evalAlgHom _ _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val) k) = (a g).map (·.1 ψ) := fun g ψ k => Matrix.ext fun _ _ => rfl
  have ep : ∀ g, ((a g).map q).map (algebraMap _ (subdiscFractionField A ⊤)) = (a g).map (toSubdiscFractionField A ⊤) := fun g => Matrix.ext fun _ _ => rfl
  have w2 : q (w ^ 2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ w0
  obtain ⟨a', ea⟩ : ∃ a' : E → _, ∀ g, (a g).map q = a' g := ⟨_, fun _ => rfl⟩
  simp only [ea] at am a1 ev ep
  have st : ∀ y : A.E, y.1.1 ∈ X.PointwiseFixingSubgroup fT.toFinset → ∀ g, ∃ (g' : E) (c : subdiscFractionField A ⊤), (m y).1 * ((a' g).map (algebraMap _ (subdiscFractionField A ⊤))).map (σ y) * (m y)⁻¹.1 = c • (a' g').map (algebraMap _ (subdiscFractionField A ⊤)) := fun y b g => by
    obtain ⟨f, hf⟩ := hT _ (by simpa using b) _ y.2
    simp only [ep]
    exact ⟨f g, bd_st H en (map_character_sub_one_ne_zero H (toSubdiscFractionField_eq A ⊤) d0) y.2.1 (tv g).1 (hf g ▸ (tv _).1) (km y) (ha g) (hf g ▸ ha _)⟩
  obtain ⟨ε, ε0, hε⟩ := conjugation_dichotomy (subdiscEvaluationData A ⊤ x i e σ m) b2 ok o (a := a') (m := r.factorial * p ^ r) w2 am a1
    (fun f g => by rw [pow_mul, show f g ^ r.factorial = 1 by simpa [Fintype.card_perm] using pow_card_eq_one (x := f g), one_pow])
    (mem_iInf_of_mem fT.toFinset (mem_principal.2 st)) d2 fun ζ z => eq_top_iff.2 ((so _ ζ.2.2 z).2.ge.trans (Submodule.span_mono (by
      rintro _ ⟨_, ⟨g, c, rfl⟩, rfl⟩
      exact ⟨⟨g, c⟩, (ev g _ _).trans (ha g _)⟩)))
  obtain ⟨η, eη⟩ := subdiscQuotientMap_on A ⊤ ε
  have η0 : q η ≠ 0 := fun z => ε0 (eη.symm.trans z)
  obtain ⟨ξ, k⟩ := not_forall.1 (mt (q0 (η * δ)).2 (by rw [map_mul]; exact mul_ne_zero η0 d2))
  refine ⟨_, (η * δ).2, ⟨ξ, Classical.not_imp.1 k⟩, fun ψ dψ z => ?_⟩
  rw [Subalgebra.coe_mul, Pi.mul_apply, mul_ne_zero_iff] at z
  obtain ⟨z1, z2⟩ := z
  refine ⟨so ψ dψ z2, ?_⟩
  simp only [← ev _ ψ fun _ a => a _ dψ]
  exact hε (subdiscRingLift A ⊤ ((Pi.evalAlgHom _ _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val) fun _ a => a _ dψ).toRingHom (by rw [← eη]; exact z1)
end
theorem bd_of (zp : PowersReducibleOfScalarOpenSubgroup) (b2 : B2) (kt : NonhyperellipticGenusSixCondition) (cd : SubdiscAnalyticVanishing) (dd2 : SubdiscAutomorphismSubgroup) : NonscalarActionConsequence := by
  rintro p _ Y St₀ _ h x hs ch X A tg cs rfl Y₀ - A₀ u tg₀ - nh h6 uq nb r i e S en fS d0
  classical
  have ky := kt p Y St₀ _ h x hs ch X A tg cs rfl nh h6
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle St₀ characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j => (koszulCocycleRows_holds p Y St₀ _ h x hs ch X A i j).1) i
  have := isDomain_subdiscRing St₀ A cd hs ch tg cs
  obtain ⟨σ, m, km⟩ := exists_subdiscGaloisCompatible St₀ A hs ch en d0
  have ok := subdiscEvaluationData_valid St₀ A hs ch tg cs en km ky d0 fun φ a => (cd p Y St₀ ⊤ h x hs ch X A tg cs rfl φ a).2.1
  have r2 : 2 ≤ r := by
    have a : Finset.univ ⊆ insert i (insert i.swap (Finset.univ.image e)) := fun j _ => by
      have := (en.2 j).2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      tauto
    have b := (Finset.card_le_card a).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))))
    simp at b
    omega
  let o : Fin r := ⟨0, by omega⟩
  obtain ⟨E, _, _, _, _, _, κ, cκ, tv, hT⟩ := bd_grp tg₀ tg uq fS
  have tv' : ∀ g, IsTrivialOnHoms p ⊤ (κ g) ∧ quotientsConvergeUniformly p ⊤ (κ g) := fun g => ⟨(tv g).1, quotientsConvergeUniformly_of_trivialOnFrattini characterDiscOfFreeGroup_holds j_p1 St₀ hs ch ⟨(tv g).1.1, ch _ (tv g).1.1, fun u hu => ⟨1, trivial, fun l z => by
    rw [(tv g).1.2 l z u hu, dp_one z, mul_zero, add_zero]⟩⟩⟩
  choose a ha using fun g => exists_analytic_matrix_eq_actionMatrix (e := e) H (tv g).1
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero r.factorial_ne_zero (pow_ne_zero r (Fact.out : p.Prime).ne_zero))
  let D := Subgroup.closure (Set.range fun g : E => g ^ (r.factorial * p ^ r))
  obtain ⟨δ, dL, d1, so⟩ := subdisc_trace_dichotomy H en d0 o tv' ha b2 km ok (nearOne_mono hT fun s b k g => (b k g).2) ((dd2 p Y St₀ _ h x hs ch X A tg cs rfl ky r i e (D.map κ) en d0
    (by rintro _ ⟨g, -, rfl⟩; exact (tv g).1) (nearOne_mono hT fun s b k g => by
    rintro _ ⟨y, c, rfl⟩
    obtain ⟨f, hf⟩ := (b k g).2
    refine ⟨1, one_mem _, f y, (Subgroup.closure_le (D.comap f)).2 ?_ c, by rw [hf, map_one, one_mul]⟩
    rintro _ ⟨v, rfl⟩
    exact Subgroup.subset_closure ⟨f v, (map_pow f _ _).symm⟩)).resolve_left fun sd => nb (bd_sd H en d0 o tv' ha cκ tg (by omega) (nearOne_mono hT fun s b k g => (b k g.1).1 g)
      fun g => hn ▸ sd _ ⟨_, Subgroup.subset_closure ⟨g, rfl⟩, rfl⟩))
  refine ⟨δ, dL, d1, fun ψ dψ z => ?_⟩
  obtain ⟨⟨y, sp⟩, K⟩ := so ψ dψ z
  obtain ⟨ρ, b1, b2, b3, -⟩ := bd_rho H en cκ tv' (sub_ne_zero.2 y)
  refine ⟨y, hasMaximalConjugationSpan_of_smul ?_ (bd_end zp r2 o b2 b3 (m := r.factorial) (pow_ne_zero 2 (sub_ne_zero.2 y)) (fun g => (ha g ψ).trans (b1 g)) (eq_top_iff.2 (sp.ge.trans (Submodule.span_mono ?_))) K)⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨1, _, ⟨_, ⟨(tv g).2, (tv g).1⟩, rfl⟩, (ha g ψ).trans (one_smul _ _).symm⟩
  · rintro _ ⟨_, ⟨g, k, rfl⟩, rfl⟩
    exact ⟨g, k, ha g ψ⟩
end ProPGrothendieck.HyperbolicCurves
