import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

theorem co_conj (c : k) (p : ℕ) (φ : G k n → ℂ) : co (-c) p (fun g => conj (φ g)) = fun g => conj (co c p φ g) := by
  obtain ⟨ad, ab, -, tr, -⟩ := adelic_analysis_additive_character k
  have ng : ∀ x : Ad k, psi (-x) = conj (psi x) := fun x => by
    have h := ad x (-x)
    rw [add_neg_cancel, ← map_zero (algebraMap k (Ad k)), tr] at h
    rw [← Complex.inv_eq_conj (ab x)]; exact eq_inv_of_mul_eq_one_right h.symm
  unfold co
  induction n - 1 - p with
  | zero => rfl
  | succ j ih =>
    funext g
    simp only [coF, ih, step, avg, ← integral_conj, map_mul, map_neg, neg_mul, ng]

theorem par_eigen {f : Form k} {S : Finset (Pl k)} {α} (h : Par f S α) : Eigen f := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, h v hv⟩

theorem TestVectorModel.univ {S : Set (Pl k)} {N : (Ad k)ˣ} (h : IsModulus₂ S N) : IsModulus₂ Set.univ N := ⟨h.1, h.2.1, fun _ h => (h trivial).elim⟩

theorem exists_pi (co' : St_cond k) (sy : St_sym k) (sp : St_space k) (li : St_lie k) {S : Finset (Pl k)} {D} (hD : IsDif D) (un : IsUnramifiedCharacterOff (1 : k) S) {h φ₀ h₀ γ}
    (hπ : Par ⟨n + 1, h, φ₀, h₀⟩ S γ) : (∀ v ∉ S, ∀ z ∈ γ v, ‖z‖ = 1) ∧ ∃ (η : _) (φ' : AdelicBoundedContinuous k (n + 1)) (M t : _), IsChar η ∧ In η S γ φ' ∧ IsSmoothVector₃ φ' ∧ Lev Set.univ M φ' ∧
      co (-1) 0 φ' 1 = 1 ∧ ∀ v ∈ S, IsFixedByConjugateK1 D t v φ' := by
  have bar := fun v φ => (s_IwahoriForms_St_barS k v (n + 1) φ).1
  have P : Par ⟨n + 1, h, _, s_IwahoriForms_St_barF k _ _ h₀⟩ S fun v => (γ v).map fun z => conj z := fun v hv => bar v _ _ (hπ v hv)
  obtain ⟨a, l, C⟩ := co'.ex _ S (par_eigen P)
  obtain ⟨-, t, ht, -⟩ := sy _ S a l (par_eigen P) C
  obtain ⟨N, -, H⟩ := sp n S D hD un
  obtain ⟨u, η, V, hη, -, mem, ⟨φ, hφ, sm, ne⟩, all⟩ := H _ _ _ _ a l t P C ht
  refine ⟨fun v hv z hz => by simpa using u v hv _ (Multiset.mem_map_of_mem _ hz), ?_⟩
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 k (n + 1) 1).clm 0
  have m1 := V.smul_mem (co 1 0 φ 1)⁻¹ hφ
  have s1 : IsSmoothVector₃ ((co 1 0 φ 1)⁻¹ • φ) := by simpa [sub_smul] using (li.lin _ φ φ ((co 1 0 φ 1)⁻¹ - 1) sm sm).1
  have e1 : co 1 0 ⇑((co 1 0 φ 1)⁻¹ • φ) 1 = 1 := by rw [← hL, map_smul]; simp [hL, ne]
  generalize (co 1 0 φ 1)⁻¹ • φ = ψ at m1 s1 e1
  obtain ⟨⟨cu, ce, sa⟩, -, M, -, lev⟩ := (mem ψ).1 m1
  have e : ⇑(star ψ) = fun g => conj (ψ g) := rfl
  refine ⟨(starRingEnd ℂ).toMonoidHom.comp η, star ψ, M, t, ⟨continuous_conj.comp hη.1, fun z => by simpa using hη.2 z, fun x => (congrArg conj (hη.3 x)).trans (map_one _)⟩,
    ⟨⟨fun γ g h => by simp [cu.1 γ g h], fun i a b g => ?_⟩, fun z g => by simp [ce], fun v hv => ?_⟩, ?_, fun y g hy => by simp [lev y g hy],
    by rw [e, co_conj]; simp [e1], fun v hv κ a b g => congrArg conj ((all ψ m1).2.1 v hv κ a b g)⟩
  · have := cu.2 i a b g
    simp only [e, avg, integral_conj] at this ⊢; rw [this, map_zero]
  · simpa [e] using bar v _ _ (sa v hv)
  · refine ((starL' ℝ : AdelicBoundedContinuous k (n + 1) ≃L[ℝ] _).contDiff.comp_contDiffOn s1).congr fun y hy => ?_
    simp only [orb, Function.comp, dif_pos (show IsUnit y from hy)]; rfl

theorem TestVectorClass.act {η} {S : Finset (Pl k)} {α} {φ ψ : AdelicBoundedContinuous k n} {ν : G k n →₀ ℂ} (h : In η S α φ) (hν : ∀ y ∈ ν.support, IsTrivialOffPlaces S y) (e : ⇑ψ = act ν φ) : In η S α ψ := by
  obtain ⟨⟨V, -, hV⟩, H⟩ := smooth_vectors_aux_two k n η S ∅ α 1 fun v hv => (h.2.2 v hv).1
  have l : ∀ w : AdelicBoundedContinuous k n, Lev ∅ 1 w := fun w y g hy => by
    rw [(adelicAnalysis_aux_three_holds k n).ext y 1 (Units.ext (by simpa [sub_eq_zero] using hy.1)) fun v => by simp [hy.2.1 v], mul_one]
  have : ψ = ∑ y ∈ ν.support, ν y • RightTranslationOperator₂ y φ := by ext g; simp [e, WhittakerRays.act, Finsupp.sum, RightTranslationOperator₂]
  exact ((hV _).1 (this ▸ V.sum_mem fun y hy => V.smul_mem _ ((hV _).2 ⟨(H φ).1 y (hν y hy).2 h, l _⟩))).1

theorem exists_fin (t : (Ad k)ˣ) : ∃ u : (Ad k)ˣ, pinf u.val = 1 ∧ ∀ v, pv v u.val = pv v t.val :=
  ⟨⟨(1, t.val.2), (1, t.inv.2), Prod.ext (one_mul _) (congrArg Prod.snd t.val_inv :), Prod.ext (one_mul _) (congrArg Prod.snd t.inv_val :)⟩,
    map_one (InfiniteAdeleRing.ringEquiv_mixedSpace k), fun _ => rfl⟩

theorem HasAnalyticLevel.lev {N t u : (Ad k)ˣ} {φ : G k (m + 1) → ℂ} (h : HasAnalyticLevel N t φ) (ht : IsIntegralAdele₂ t.val) (hu : ∀ v, ‖pv v u.val‖ ≤ ‖pv v N.val‖ * ‖pv v t.val‖) : Lev Set.univ u φ :=
  fun y g hy => h y g (Units.ext (by simpa [sub_eq_zero] using hy.1)) fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans ((hu v).trans (by
    split_ifs; exacts [le_rfl, mul_le_mul_of_nonneg_left (ht v) (norm_nonneg _)]))⟩

theorem HasAnalyticLevel.ex {N t : (Ad k)ˣ} {φ : G k (m + 1) → ℂ} (h : HasAnalyticLevel N t φ) (hN : IsModulus₂ Set.univ N) (ht : IsIntegralAdele₂ t.val) : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ := by
  obtain ⟨u, u1, u2⟩ := exists_fin t
  exact ⟨N * u, ⟨by simp [hN.1, u1], fun v => by simpa [u2] using mul_le_one₀ (hN.2.1 v) (norm_nonneg _) (ht v), fun _ h => (h trivial).elim⟩,
    h.lev ht fun v => by simp [u2]⟩

theorem one_le_analyticConductor (S : Finset (Pl k)) a l y : 1 ≤ analyticConductor S a l y :=
  one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v _ => one_le_pow₀ (le_trans one_le_two ((numberFieldPlaces_residueCard_holds k).1 v)))
    (Multiset.prod_induction (1 ≤ ·) _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun x hx => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx; simp)

end GeneralLinearForms.Growth
