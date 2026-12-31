import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.LocalFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth.WhittakerTestVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces IsWhittakerTypeWeight)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass Ofs)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1)
open GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance (eqv rinv)
open GeneralLinearForms.Proofs₂.TestFunctionGauge (uni_inv uni_mul)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (gv_up_comm ginf_up_comm uni_up)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}
variable {S : Finset (Pl k)} {D : (Ad k)ˣ}

theorem part (T : Finset (Pl k)) (f : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k)) : ∃ y : G k n, IsTrivialOffPlaces T y ∧ ∀ v ∈ T, gv v y = f v := by
  obtain ⟨y, y1, y2⟩ := (adelicAnalysis_aux_three_holds k n).ex 1 (fun v => if v ∈ T then f v else 1) (T.eventually_cofinite_notMem.mono fun v hv => by simp [hv])
  exact ⟨y, ⟨y1, fun v hv => by simp [y2, show v ∉ T from hv]⟩, fun v hv => by simp [y2, hv]⟩
theorem uni_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {y : GL (Fin n) R} (h : Uni y) : Uni (GeneralLinearGroup.map f y) :=
  ((((reductionTheory_matrix_holds _ n).map _ f).2.2.2 y).2.2.2 0 (((reductionTheory_matrix_holds _ n).z0 y).2.1.1 h)).1
theorem sup_one {R : Type} [CommRing R] : sup 0 (1 : GL (Fin n) R) = 0 := by
  simpa using (reductionTheory_matrix_holds R n).sup 0 1 1 ((reductionTheory_matrix_holds R n).zs 0).1.1 ((reductionTheory_matrix_holds R n).zs 0).1.1
theorem psi_split {y : G k n} (h : IsTrivialOff S y) : psi (sup 0 y) = psi (infiniteInclusion (sup 0 (glInfiniteComponent y))) * ∏ v ∈ S, psi (ev v (sup 0 (gv v y))) := by
  have B := adelic_analysis_basis_statement k
  have e : ∀ v, pv v (sup 0 y) = sup 0 (gv v y) := fun v => ((((reductionTheory_matrix_holds _ n).map _ (pv v)).2.2.2 y).2.1 0).symm
  rw [← LocalWhittakerTest.psi_sum adelic_analysis_additive_character, ← (adelic_analysis_additive_character k).1]
  congr 1
  refine B.ext _ _ (by simpa [(B.infiniteEmbeddingComponents _).1, (B.ev _ _).1, glInfiniteComponent] using ((((reductionTheory_matrix_holds _ n).map _ pinf).2.2.2 y).2.1 0).symm) fun w => ?_
  rw [map_add, (B.infiniteEmbeddingComponents _).2, zero_add, map_sum, e, Finset.sum_eq_single w (fun v _ d => (B.ev v _).2.2 w d.symm) fun d => by rw [(B.ev w _).2.1, h w d, sup_one], (B.ev w _).2.1]
theorem dec {h : G k m} (e : ∏ v ∈ S, lw D v (gv v h) ≠ 0) : ∃ y κ : G k m, Uni y ∧ IsTrivialOffPlaces S y ∧ IsTrivialOffPlaces S κ ∧ κ ∈ BoundedEntriesSet₂ 1 ∧ ∀ v ∈ S, gv v h = gv v (y * (d0 m D * κ * (d0 m D)⁻¹)) := by
  have C := adelicAnalysis_aux_three_holds k m
  choose! y y1 κ k1 k2 using fun v hv => support_localWhittaker (Finset.prod_ne_zero_iff.1 e v hv)
  obtain ⟨Y, a, b⟩ := part S y
  obtain ⟨K, c, d⟩ := part S κ
  have ko : ∀ v, gv v K ∈ KO v m := fun v => by
    by_cases hv : v ∈ S
    exacts [d v hv ▸ k1 v hv, c.2 v hv ▸ one_mem _]
  have o : ∀ κ : G k m, glInfiniteComponent κ = 1 → (∀ v, gv v κ ∈ KO v m) → ∀ i j, κ.val i j ∈ box 1 := fun κ d1 d2 i j =>
    ⟨by rw [show pinf (κ.val i j) = (glInfiniteComponent κ).val i j from rfl, d1, Units.val_one, one_apply]; split_ifs <;> simp, fun v => ((C.ko v _).1 (d2 v) i j).1⟩
  refine ⟨Y, K, EulerFactorisationIwasawaSplitting.uni_of (adelic_analysis_basis_statement k) Y a.1 fun v => ?_, a, c, fun i j => ⟨o K c.1 ko i j, o K⁻¹ (by simp [c.1]) (fun v => by simpa using ko v) i j⟩,
    fun v hv => by simp only [map_mul, map_inv, b v hv, d v hv]; exact k2 v hv⟩
  by_cases hv : v ∈ S
  exacts [b v hv ▸ y1 v hv, a.2 v hv ▸ EulerFactorisationIwasawaSplitting.uni_one]

theorem weight (hD : IsDif D) {ε ε' : ℝ} {B : GL (Fin m) (EE k) → ℂ} (bm : IsUnipotentBump ε' B) (le : ε' ≤ ε) (om : ∀ σ : GL (Fin m) (EE k), ‖σ.val - 1‖ ≤ ε' → jE σ ∈ BoundedEntriesSet₂ 2) :
    Weight S ε fun h => B (glInfiniteComponent h) * ∏ v ∈ S, lw D v (gv v h) := by
  have C := adelicAnalysis_aux_three_holds k m
  have O := reduction_theory_aux_two k m
  have cK := fun c => (O.cpt c).image (show Continuous fun x => d0 m D * x * (d0 m D)⁻¹ from (continuous_const.mul continuous_id).mul continuous_const)
  have un : ∀ y h : G k m, Uni y → ∏ v ∈ S, lw D v (gv v (y * h)) = (∏ v ∈ S, psi (ev v (sup 0 (gv v y)))) * ∏ v ∈ S, lw D v (gv v h) := fun y h hy => by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun v _ => by rw [map_mul, lw_uni_mul hD (show Uni (gv v y) from uni_map _ hy)]
  refine ⟨(bm.cont.comp C.cont.1).mul (continuous_finsetProd _ fun v _ => (continuous_localWhittaker hD).comp (C.cont.2.2 v)), ?_, fun g h a b => ?_, fun y h a b => ?_, ⟨_, cK (m * 2 * 1), fun h a ne => ?_⟩,
    B, _, ⟨bm.cont, bm.one, bm.eqv, fun h ne => ?_⟩, ⟨fun g h b => Finset.prod_congr rfl fun v hv => by rw [b v hv], fun y g a b => ?_, ?_, _, cK 1, fun g ne => ?_⟩, fun _ => rfl⟩
  · rw [map_one, bm.one, one_mul]
    exact Finset.prod_eq_one fun v _ => by simpa [cj] using lw_cj_eq_one hD (one_mem (KO v m))
  · rw [a, Finset.prod_congr rfl fun v hv => by rw [b v hv]]
  · rw [un y h a, map_mul, bm.eqv _ _ (show Uni (glInfiniteComponent y) from uni_map _ a), psi_split b]; ring
  · obtain ⟨u, σ, r, b1, b2, b3, b4, b5⟩ := bm.supp _ (left_ne_zero_of_mul ne)
    obtain ⟨y, κ, c1, c2, c3, c4, c5⟩ := dec (right_ne_zero_of_mul ne)
    have e1 : glInfiniteComponent (d0 m D * (jE σ * κ) * (d0 m D)⁻¹) = σ := by simp [ginf_d0_eq_one hD, c3.1, (C.jE σ).1]
    have e2 : ∀ v, gv v (d0 m D * (jE σ * κ) * (d0 m D)⁻¹) = cj D v (gv v κ) := fun v => by simp [cj, (C.jE σ).2]
    refine ⟨jE u * y, _, ⟨_, (O.mul 2 1 _ (om σ b2)).2 κ c4, rfl⟩, r, uni_mul reductionTheory_matrix_holds _ _ (IntegralEulerProduct.emb_uni _ u b1) c1,
      fun v hv => by simp [(C.jE u).2, c2.2 v hv], C.ext _ _ (by rw [map_mul, e1]; simp [b3, c2.1, (C.jE u).1]) fun v => ?_, by rw [e1]; exact b2.trans le, fun v => ?_, b4, ?_⟩
    · rw [map_mul, e2]
      by_cases hv : v ∈ S
      · simp [c5 v hv, (C.jE u).2, cj]
      · simp [a v hv, c2.2 v hv, c3.2 v hv, (C.jE u).2, cj]
    · rw [e2, cj, Units.val_mul, Units.val_mul, det_units_conj]
      exact EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ (adelic_analysis_basis_statement k) v _ (O.ko _ _ c4 v)
    · rw [e1, b5, Finset.prod_eq_one fun v _ => by rw [e2, lw_cj_eq_one hD (O.ko _ _ c4 v)], mul_one]
  · obtain ⟨u, σ, r, b1, b2, b3⟩ := bm.supp _ ne
    exact ⟨u, σ, r, b1, b2.trans le, b3⟩
  · rw [un y g a, map_one, one_mul, psi_split b.2, b.1, sup_one, map_zero, ← map_zero (algebraMap k (Ad k)), (adelic_analysis_additive_character k).2.2.2.1, one_mul]
  · obtain ⟨δ, M, δ0, hM, H⟩ := C.nhd _ ((show Continuous fun x => (d0 m D)⁻¹ * x * d0 m D from (continuous_const.mul continuous_id).mul continuous_const).tendsto' 1 1 (by simp) O.nhd) S
    exact ⟨M, hM, fun y g hy => Finset.prod_congr rfl fun v _ => by
      rw [map_mul, lw_mul_of_conj_mem_KO hD (by simpa using O.ko _ _ (H y ⟨hy.1.trans δ0.le, hy.2⟩) v)]⟩
  · obtain ⟨y, κ, c1, -, -, c4, c5⟩ := dec ne
    exact ⟨y, _, ⟨κ, c4, rfl⟩, c1, c5⟩

variable [AdeleTopologyProperties k]
theorem shape (m : ℕ) : ∃ W, ∀ (S : Finset (Pl k)) D η α (B : GL (Fin m) (EE k) → ℂ) (φ : AdelicBoundedContinuous k (m + 1)), IsDif D → IsUnramifiedCharacterOff (1 : k) S → IsChar η → (∀ v ∉ S, ∀ z ∈ α v, ‖z‖ = 1) →
    TestSpaceConditions D η S α φ → IsSmoothVector₃ φ → co 1 0 φ 1 ≠ 0 → (∀ x g, glInfiniteComponent g = 1 → co 1 0 φ (jE (up m.le_succ x) * g) = B x * co 1 0 φ g) →
    Shape S (fun h => B (glInfiniteComponent h) * ∏ v ∈ S, lw D v (gv v h)) W α φ := by
  choose W hW using exists_sph (k := k) (m := m)
  refine ⟨W, fun S D η α B φ hD un hη uα V sm ne bu => ?_⟩
  have C := adelicAnalysis_aux_three_holds k m
  have A := adelicAnalysis_aux_three_holds k (m + 1)
  have i := V.mem.1.1
  replace hW := fun v hv => hW v (α v) S φ un hv (Multiset.prod_ne_zero fun z => by simpa using uα v hv 0 z) i (V.mem.2.2 v hv)
  have on : ∀ h g, IsTrivialOff S h → glInfiniteComponent g = 1 → Ofs S g → co 1 0 φ (up m.le_succ h * g) = B (glInfiniteComponent h) * (∏ v ∈ S, lw D v (gv v h)) * co 1 0 φ g := fun h g a b c => by
    have e : ∀ v, gv v ((jE (glInfiniteComponent h))⁻¹ * h) = gv v h := fun v => by simp [(C.jE _).2]
    have e' : glInfiniteComponent ((jE (glInfiniteComponent h))⁻¹ * h) = 1 := by simp [(C.jE _).1]
    have := prod_at (fun _ => .univ) (fun _ => {1}) (lw D) (fun x => co 1 0 φ (g * up m.le_succ x)) S (fun v hv x _ z hz => by
      rw [map_mul, ← mul_assoc, RankinSelbergPairLocalFactors.up_jFin, co_mul_jFin_eq_lw_mul hD i (V.nor v hv) (by rw [map_mul, c v hv, gv_up_comm reductionTheory_matrix_holds, show gv v z = 1 from hz]; simp)])
      _ e' (fun v hv => (e v).trans (a v hv)) (fun _ _ => trivial) 1 fun _ _ => map_one _
    simp only [e, one_mul, map_one, mul_one] at this
    rw [mul_assoc, ← this, ← bu _ _ (by rw [map_mul, b, ginf_up_comm reductionTheory_matrix_holds, e']; simp)]
    congr 1
    refine A.ext _ _ (by simp only [map_mul glInfiniteComponent, ginf_up_comm reductionTheory_matrix_holds, b, (A.jE _).1]; simp [(C.jE _).1]) fun v => ?_
    simp only [map_mul (gv (n := m + 1) v), gv_up_comm reductionTheory_matrix_holds, e, (A.jE _).2]
    by_cases hv : v ∈ S
    · simp [c v hv]
    · simp [a v hv]
  have off : ∀ g, glInfiniteComponent g = 1 → Ofs S g → co 1 0 φ g = co 1 0 φ 1 * ∏ᶠ v : {v // v ∉ S}, W v (α v) (gv v g) := fun g a b => by
    obtain ⟨T, hT⟩ : ∃ T : Finset (Pl k), ∀ v, v ∈ T ↔ gv v g ∉ KO v (m + 1) := ⟨(eventually_cofinite.1 (A.ae g)).toFinset, by simp⟩
    have d : ∀ v ∈ T, v ∉ S := fun v hv e => (hT v).1 hv (b v e ▸ one_mem _)
    obtain ⟨y, y1, y2⟩ := part T (gv · g)
    have := prod_at (fun _ => .univ) (fun _ => {1}) (fun v => W v (α v)) (co 1 0 φ) T (fun v hv x _ z hz => (hW v (d v hv)).1 x z hz) y y1.1 y1.2 (fun _ _ => trivial) 1
      fun _ _ => map_one _
    rw [finprod_subtype_eq_finprod_cond (f := fun v => W v (α v) (gv v g)) (· ∉ S), finprod_cond_eq_prod_of_cond_iff (t := T) _ fun {v} e =>
      ⟨fun hv => (hT v).2 fun o => e (((hW v hv).2 ne).2 _ o), d v⟩, mul_comm, ← Finset.prod_congr rfl fun v hv => congrArg (W v (α v)) (y2 v hv), ← this, one_mul,
      ← rinv s_converseTheoremPreliminaries_St_base (fix_all (S := S) (κ := y⁻¹ * g) φ.continuous (fun v hv => (V.mem.2.2 v hv).2.1) (by simp [a, y1.1]) (fun v _ => ?_)
        fun v hv => by simp [b v hv, y1.2 v fun e => d v e hv]) y, mul_inv_cancel_left]
    by_cases e : v ∈ T
    · simp [y2 v e]
    · simpa [y1.2 v e, hT] using e
  refine ⟨sm, ⟨η, hη, V.mem⟩, fun v hv => ⟨uα v hv, ((hW v hv).2 ne).1⟩, on, off, fun h => ?_⟩
  obtain ⟨y, y1, y2⟩ := part S (gv · h)
  have a : glInfiniteComponent (up m.le_succ ((jE (glInfiniteComponent h) * y)⁻¹ * h)) = 1 := by rw [ginf_up_comm reductionTheory_matrix_holds]; simp [(C.jE _).1, y1.1]
  have b : Ofs S (up m.le_succ ((jE (glInfiniteComponent h) * y)⁻¹ * h)) := fun v hv => by rw [gv_up_comm reductionTheory_matrix_holds]; simp [(C.jE _).2, y2 v hv]
  have := on (jE (glInfiniteComponent h) * y) _ (fun v hv => by simp [(C.jE _).2, y1.2 v hv]) a b
  rw [← map_mul, mul_inv_cancel_left, off _ a b] at this
  rw [this, mul_left_comm, mul_assoc (co 1 0 φ 1)]
  congr 3
  · simp [(C.jE _).1, y1.1]
  · exact Finset.prod_congr rfl fun v hv => by simp [(C.jE _).2, y2 v hv]
  · funext v; rw [gv_up_comm reductionTheory_matrix_holds]; simp [(C.jE _).2, y1.2 v v.2]

end GeneralLinearForms.Growth.WhittakerTestVectors
