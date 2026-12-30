import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.NormalVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.ConductorSymmetry

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth.WhittakerTestVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}
open GeneralLinearForms.LocalLevelBound (IsWhittakerNormalForm IsFixedByLastRowCongruence Ord Row)
open GeneralLinearForms.LocalZetaFunction (HasScalarZetaCoefficients)
open GeneralLinearForms.WhittakerRays (spn)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (adelicBlockEmbed_localEmbed comm1)
open GeneralLinearForms.Proofs₂.GammaRecurrenceRelation (localEmbedding_supported_singleton on_mul)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉ HasLevelAlong)
open GeneralLinearForms.GodementJacquet (localMatrixSize)

omit [AdeleTopologyProperties k] in
theorem exists_modulus_with_components (S : Finset (Pl k)) (τ : ∀ v : Pl k, v.adicCompletion k) (h : ∀ v ∈ S, τ v ≠ 0 ∧ ‖τ v‖ ≤ 1) : ∃ M, IsModulus₂ S M ∧ ∀ v ∈ S, pv v M.val = τ v := by
  have B := adelic_analysis_basis_statement k
  choose x x1 x2 using fun e : ℤ => B.ex 1 (fun v => if v ∈ S then τ v ^ e else 1) (S.eventually_cofinite_notMem.mono fun v hv => by simp [hv])
  have iv : x 1 * x (-1) = 1 := B.ext _ _ (by simp [x1]) fun v => by
    rw [map_mul, x2, x2, map_one]; split_ifs with e <;> simp [h v, *]
  refine ⟨⟨x 1, x (-1), iv, mul_comm (x 1) _ ▸ iv⟩, ⟨x1 1, fun v => ?_, fun v hv => by simp [x2, show v ∉ S from hv]⟩, fun v hv => by simp [x2, hv]⟩
  simp only [x2]; split_ifs with e <;> simp [h v, *]

omit [AdeleTopologyProperties k] in
theorem mem_congruence_one_of_mem_maximalCompact {v : Pl k} {x} (h : x ∈ KO v n) : x ∈ PrincipalCongruenceSubgroup₉ v n 1 := ⟨h, fun a b => by
  rw [Matrix.sub_apply, sub_eq_add_neg, norm_one]
  exact (((adelic_analysis_basis_statement k).nrm v _).2.2 _).2.trans (max_le (((adelicAnalysis_aux_three_holds k n).ko v x).1 h a b).1 (by rw [one_apply]; split_ifs <;> simp))⟩

omit [AdeleTopologyProperties k] in
theorem prod_at (C R : ∀ v : Pl k, Set (GL (Fin n) (v.adicCompletion k))) (c : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k) → ℂ) (φ : G k n → ℂ) (T : Finset (Pl k))
    (h : ∀ v ∈ T, ∀ x ∈ C v, ∀ g, gv v g ∈ R v → φ (g * finitePlaceEmbedding v x) = c v x * φ g) :
    ∀ y : G k n, glInfiniteComponent y = 1 → IsTrivialOff T y → (∀ v ∈ T, gv v y ∈ C v) → ∀ g, (∀ v ∈ T, gv v g ∈ R v) → φ (g * y) = (∏ v ∈ T, c v (gv v y)) * φ g := by
  have A := adelicAnalysis_aux_three_holds k n
  induction T using Finset.induction with
  | empty => exact fun y h1 h2 _ g _ => by simp [A.ext y 1 (by simp [h1]) fun v => by simp [h2 v (by simp)]]
  | insert u T hu ih =>
    intro y h1 h2 h3 g h4
    have e : ∀ v ∈ T, gv v (y * (finitePlaceEmbedding u (gv u y))⁻¹) = gv v y := fun v hv => by simp [(A.jF u _).2.2 v fun e => hu (e ▸ hv)]
    rw [Finset.prod_insert hu, mul_assoc, ← Finset.prod_congr rfl fun v hv => congrArg (c v) (e v hv), ← ih (fun v hv => h v (by simp [hv])) _
      (by simp [h1, (A.jF u _).1]) (fun v hv => ?_) (fun v hv => e v hv ▸ h3 v (by simp [hv])) g fun v hv => h4 v (by simp [hv]),
      ← h u (by simp) _ (h3 u (by simp)) _ (by simpa [(A.jF u _).2.1] using h4 u (by simp))]
    · rw [mul_assoc, inv_mul_cancel_right]
    by_cases e : v = u
    · subst e; simp [(A.jF v _).2.1]
    · simp [(A.jF u _).2.2 v e, h2 v (by simpa [e] using hv)]

theorem fix_all {S : Finset (Pl k)} {φ : G k n → ℂ} (c : Continuous φ) (o : ∀ v ∉ S, ∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) {κ : G k n} (h1 : glInfiniteComponent κ = 1)
    (h2 : ∀ v ∉ S, gv v κ ∈ KO v n) (h3 : ∀ v ∈ S, ∀ g, φ (g * finitePlaceEmbedding v (gv v κ)) = φ g) (g) : φ (g * κ) = φ g := by
  have A := adelicAnalysis_aux_three_holds k n
  obtain ⟨y, y1, y2⟩ := A.ex 1 (fun v => if v ∈ S then gv v κ else 1) (S.eventually_cofinite_notMem.mono fun v hv => by simp [hv])
  have := A.lev (S : Set (Pl k))ᶜ 1 φ c (fun v hv => (s_LocalZetaFunction_levelIffLocalLevel k v n 1 φ).2 fun x hx => o v hv x hx.1) (y⁻¹ * κ) (g * y)
    ⟨by simp [y1, h1], fun v hv => by simp [y2, show v ∈ S by simpa using hv], fun v => by
      simpa [PrincipalCongruenceSubgroup₉] using mem_congruence_one_of_mem_maximalCompact (x := gv v (y⁻¹ * κ)) (by by_cases e : v ∈ S <;> simp [y2, e, h2])⟩
  rw [mul_assoc, mul_inv_cancel_left] at this
  simpa [this] using prod_at (fun v => {gv v κ}) (fun _ => .univ) (fun _ _ => 1) φ S (by rintro v hv _ rfl g -; simp [h3 v hv]) y y1
    (fun v hv => by simp [y2, show v ∉ S from hv]) (fun v hv => by simp [y2, hv]) g fun _ _ => trivial

omit [AdeleTopologyProperties k] in
theorem base_one {S : Finset (Pl k)} {D : (Ad k)ˣ} (hD : IsDif D) (un : IsUnramifiedCharacterOff (1 : k) S) : MirabolicExpansion.Base (n := n) (1 : k) D S 1 :=
  fun i => ⟨by simp, by simp, fun _ v hv => by simpa [rt] using un.2 D hD v hv⟩

theorem Tr.sm {S : Finset (Pl k)} {T} (h : T ∈ Tr S n) (y) : T * RightTranslationOperator₂ (jE y) = RightTranslationOperator₂ (jE y) * T := Tr.comm h fun v _ => ((adelicAnalysis_aux_three_holds k n).jE y).2 v

variable (k)
theorem s_space (U : Main.Unramified k) (co' : St_cond k) (sy : St_sym k) : St_space k := by
  intro m S D hD un
  have A := adelicAnalysis_aux_three_holds k (m + 1)
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 k (m + 1) 1).clm 0
  have z1 : ∀ v, 1 ≤ localMatrixSize v (gv v (dd m D)) := fun v => le_max_left ..
  choose τ τ0 τ1 using fun v : Pl k => small v (r := (localMatrixSize v (gv v (dd m D)) ^ 2)⁻¹) (by have := z1 v; positivity)
  have τ2 : ∀ v, ‖τ v‖ < 1 := fun v => (τ1 v).trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ (z1 v)))
  replace τ1 : ∀ v, localMatrixSize v (gv v (dd m D)) ^ 2 * ‖τ v‖ ≤ 1 := fun v => by
    have := z1 v; rw [← le_inv_mul_iff₀ (by positivity), mul_one]; exact (τ1 v).le
  obtain ⟨N, hN, eN⟩ := exists_modulus_with_components S τ fun v _ => ⟨norm_pos_iff.1 (τ0 v), (τ2 v).le⟩
  refine ⟨N, hN, fun h φ₀ h₀ α a l t hf C ht => ⟨fun v hv => U _ v _ (hf v hv), ?_⟩⟩
  have it : IsIntegralAdele₂ t.val := fun v => by
    rw [ht.2]; split_ifs; exacts [inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans ((numberFieldPlaces_residueCard_holds k).1 v))), le_rfl]
  obtain ⟨X, Xι, -⟩ := trivial_extension_datum_exists k
  obtain ⟨η, M, φ, P, ne, -⟩ := s_RankinSelbergIntegrals_existsPreparedData k k X ⟨m + 1, h, φ₀, h₀⟩ S α 1 D 1 one_ne_zero hD
    (fun w hw => hf w fun e => hw ((placesOver_self (S : Set (Pl k))).ge e)) ((placesOver_self (S : Set (Pl k))).symm ▸ base_one hD un)
  have cl : ∀ ψ : AdelicBoundedContinuous k (m + 1), TestSpaceConditions D η S α ψ → ⇑ψ ≠ 0 → InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ ψ := fun ψ H n0 => ⟨(adelicAnalysis_cusp_holds k _ _).2 ψ.continuous H.1.1 (fun z => ⟨_, H.1.2.1 z⟩)
    ⟨_, ψ.norm_coe_le_norm⟩ n0, S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hf v hv, H.1.2.2 v hv⟩, H.3⟩
  have fk : ∀ ψ : AdelicBoundedContinuous k (m + 1), TestSpaceConditions D η S α ψ → ∀ v ∈ S, IsFixedByConjugateK1 D t v ψ := fun ψ H v hv => by
    by_cases n0 : ⇑ψ = 0
    · intro _ _ _ _; simp [n0]
    obtain ⟨μ, _, c, gs, o⟩ := C.fin v hv
    exact (s_new k m v D t μ h φ₀ h₀ c hD (par_eigen hf) gs).2 _ _ o (by simp [ht.2, hv]) (cl ψ H n0) (H.2 v hv)
  have l1 : ∀ ψ : AdelicBoundedContinuous k (m + 1), TestSpaceConditions D η S α ψ → HasAnalyticLevel N t ψ := fun ψ H κ g k1 k2 => by
    refine fix_all ψ.continuous (fun v hv => (H.1.2.2 v hv).2.1) k1 (fun v _ => (k2 v).1) (fun v hv g => ?_) g
    have := fk ψ H v hv _ (conjugation_law (gv v (dd m D)) (t := 1) (t' := τ v) (by simpa using τ1 v) (by simp) ⟨(k2 v).1, fun a b => ((k2 v).2 a b).trans (by
      rw [eN v hv]; refine mul_le_of_le_one_right (norm_nonneg _) ?_; split_ifs; exacts [it v, le_rfl])⟩).1.1 (fun b => ?_) g
    · simpa only [conj_jFin₂, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using this
    have e := (k2 v).2 (Fin.last m) b
    have s : ‖(gv v (dd m D)).val b b‖ ≤ localMatrixSize v (gv v (dd m D)) := le_max_of_le_right (le_max_of_le_left (norm_le_pi_norm (fun p : _ × _ => (gv v (dd m D)).val p.1 p.2) (b, b)))
    rw [eN v hv, if_pos rfl] at e
    refine le_trans (le_of_eq ?_) ((mul_le_mul e s (norm_nonneg _) (by positivity)).trans (by nlinarith [τ1 v, z1 v, norm_nonneg (pv v t.val), mul_nonneg (τ0 v).le (norm_nonneg (pv v t.val))]))
    rw [← norm_mul, gv_dd_eq_dg_pow]
    change ‖(diagonal _ * (gv v κ).val * diagonal _ : Matrix (Fin (m + 1)) (Fin (m + 1)) _) _ _ - _‖ = _
    rcases eq_or_ne b (Fin.last m) with rfl | e <;> simp [dg, one_apply, eq_comm (a := Fin.last m), *]
  obtain ⟨u, u1, u2⟩ := exists_fin t
  obtain ⟨⟨V, cV, hV⟩, tr⟩ := smooth_vectors_aux_two k (m + 1) η S .univ α (N * u) fun v hv => (hf v hv).1
  let ev := fun g : G k (m + 1) => BoundedContinuousFunction.evalCLM ℂ (β := ℂ) g
  let W : Submodule ℂ (AdelicBoundedContinuous k (m + 1)) := ⨅ v ∈ S, (⨅ κ ∈ KO v m, ⨅ g, (ev (g * (dd m D * finitePlaceEmbedding v (up m.le_succ κ) * (dd m D)⁻¹)) - ev g).ker) ⊓
    ⨅ (g) (x) (_ : gv v g = up m.le_succ x) (_ : ¬∃ y, Uni y ∧ ∃ κ ∈ KO v m, up m.le_succ x = up m.le_succ y * gv v (dd m D) * up m.le_succ κ * (gv v (dd m D))⁻¹),
      ((ev g).comp L).ker
  have mem : ∀ ψ, ψ ∈ V ⊓ W ↔ TestSpaceConditions D η S α ψ := fun ψ => by
    have : ψ ∈ W ↔ ∀ v ∈ S, Nor D v ψ := by
      simp only [W, Nor, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker, ← hL, ne_eq, not_imp_comm (a := L ψ _ = 0), ← sub_eq_zero (a := ψ _)]; rfl
    rw [Submodule.mem_inf, this, hV]
    exact ⟨fun H => ⟨H.1.1, H.2, _, ⟨by simp [hN.1, u1], fun v => by simpa [u2] using mul_le_one₀ (hN.2.1 v) (norm_nonneg _) (it v), fun _ h => (h trivial).elim⟩, H.1.2⟩,
      fun H => ⟨⟨H.1, (l1 ψ H).lev it fun v => by simp [u2]⟩, H.2⟩⟩
  refine ⟨η, V ⊓ W, P.ch, ⟨cV.inter ?_, fun w hw => ⟨((mem w).1 hw).1.1.1, fun y => (mem _).2 ?_⟩⟩, mem, ?_, fun ψ hψ => ⟨l1 ψ ((mem ψ).1 hψ), fk ψ ((mem ψ).1 hψ), fun sm σ => ?_⟩⟩
  · simp only [W, Submodule.coe_iInf, Submodule.coe_inf]
    refine isClosed_iInter fun _ => isClosed_iInter fun _ => .inter ?_ ?_ <;> (repeat refine isClosed_iInter fun _ => ?_) <;> exact ContinuousLinearMap.isClosed_ker _
  · obtain ⟨h1, h2, h3⟩ := (mem w).1 hw
    refine ⟨(tr w).1 _ (fun v _ => (A.jE y).2 v) h1, fun v hv => ⟨fun κ hκ g => ?_, fun g x hg ne => (h2 v hv).2 (g * jE y) x (by simp [hg, (A.jE y).2])
      fun e => ne (((s_Rw_St_co1 k _ 1).rt 0 w _ g).trans e)⟩, exists_level_rightTranslate_of_level _ h3⟩
    rw [(smooth_vectors_aux_one k _).app, (smooth_vectors_aux_one k _).app, ← (h2 v hv).1 κ hκ (g * jE y), conj_jFin₂, mul_assoc g, mul_assoc g, comm1 adelicAnalysis_aux_three_holds ((A.jE y).2 v)]
  · obtain ⟨_, _, mk⟩ := make m S hD
    have lv : Lev Set.univ M φ := by have := P.lev; rwa [Ext.ιu, Xι] at this
    have iφ : In η S α φ := placesOver_self (S : Set (Pl k)) ▸ P.mem
    obtain ⟨T, hT, -, no, e⟩ := mk (fun v => pv v M.val * τ v) φ iφ.1.1 fun v _ => ⟨mul_ne_zero (M.isUnit.map (pv v)).ne_zero (norm_pos_iff.1 (τ0 v)),
      by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (P.md.2.1 v) (norm_nonneg _) (τ2 v), fun κ hκ =>
        (s_LocalZetaFunction_levelIffLocalLevel k v _ M φ).1 (fun y g hy => lv y g ⟨hy.1, fun w hw => (hw trivial).elim, hy.2.2⟩) κ
          ⟨hκ.1, fun a b => (hκ.2 a b).trans (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (τ2 v).le)⟩⟩
    refine ⟨T φ, (mem _).2 ⟨Tr.in hT iφ, no, Tr.lev hT ⟨M, TestVectorModel.univ P.md, lv⟩⟩, ((smooth_vectors_aux_one k _).sm T φ (Tr.sm hT) P.sm).1, ?_⟩
    rwa [e 1 fun _ _ => map_one _, ← show dg 1 = 1 from Units.ext (by simp [dg])]
  by_cases n0 : ⇑ψ = 0
  · have : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GL (Fin (m + 1)) 𝕜 →* G k (m + 1)), InfAt j 0 (l σ) := fun 𝕜 _ j => by
      refine ⟨co'.card _ S a l C σ, fun _ => ⟨0, contDiffOn_const, fun _ => rfl⟩, fun u g => (Finset.sum_eq_zero fun s _ => ?_).trans (mul_zero _).symm⟩
      rw [List.foldr_fixed' fun b => funext fun x => by simp [elementaryLieDerivative, lie]]; simp
    exact n0 ▸ ⟨fun _ => this _ _, fun _ _ _ => this _ _⟩
  · exact (sy _ S a l (par_eigen hf) C).1 ψ (cl ψ ((mem ψ).1 hψ) n0) sm σ

end GeneralLinearForms.Growth.WhittakerTestVectors
