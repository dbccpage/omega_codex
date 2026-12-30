import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LocalLevelBound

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
open GeneralLinearForms.LocalLevelBound (IsWhittakerNormalForm IsFixedByLastRowCongruence Ord Row)
open GeneralLinearForms.LocalZetaFunction (HasScalarZetaCoefficients)
open GeneralLinearForms.WhittakerRays (spn)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (adelicBlockEmbed_localEmbed comm1)
open GeneralLinearForms.Proofs₂.GammaRecurrenceRelation (localEmbedding_supported_singleton on_mul)
open GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector

theorem up_pow {R : Type} [CommRing R] (u : Rˣ) : (dg fun i => u ^ (m - i.val) : GL (Fin (m + 1)) R) = up m.le_succ (dg fun i => u ^ (m - i.val)) := by
  ext a b
  rw [((reductionTheory_matrix_holds R _).up m m.le_succ _).2.2.2.2]
  simp only [dg, diagonal_apply, Fin.ext_iff]
  split_ifs with h1 h2
  · rfl
  · rw [show m - a.val = 0 by omega, pow_zero, Units.val_one]
  · rfl
  · rfl

omit [AdeleTopologyProperties k] in
theorem gv_dd_eq_dg_pow (v : Pl k) (D : (Ad k)ˣ) : gv v (dd m D) = dg fun i => Units.map (pv v).toMonoidHom D ^ (m - i.val) :=
  (((reductionTheory_matrix_holds _ _).map _ (pv v)).2.2.1 _).trans (by simp only [map_pow])

omit [AdeleTopologyProperties k] in
theorem conj_jFin₂ (v : Pl k) (d : G k n) (κ) : d * finitePlaceEmbedding v κ * d⁻¹ = finitePlaceEmbedding v (gv v d * κ * (gv v d)⁻¹) :=
  have A := adelicAnalysis_aux_three_holds k n
  A.ext _ _ (by simp [(A.jF v _).1]) fun w => by
    by_cases e : w = v
    · subst e; simp [(A.jF w _).2.1]
    · simp [(A.jF v _).2.2 w e]

omit [AdeleTopologyProperties k] in
theorem diagonal_mem_maximalCompact₄ {v : Pl k} {t : Fin n → (v.adicCompletion k)ˣ} (h : ∀ i, ‖(t i).val‖ = 1) : dg t ∈ KO v n :=
  ((adelicAnalysis_aux_three_holds k n).ko v _).2 fun a b => by simp only [dg, diagonal_apply]; split_ifs <;> simp [h]

theorem of_nf {v : Pl k} (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {h φ₀ h₀ c c₀ ϖ} (E : Eigen (⟨m + 1, h, φ₀, h₀⟩ : Form k))
    (gs : HasScalarZetaCoefficients v μ ⟨m + 1, h, φ₀, h₀⟩ c) (hU : IsUnramifiedCharacterOff c₀ {v}ᶜ) (hϖ : Unif v ϖ) :
    ∃ N a : ℕ, N ≤ a ∧ Ord c a ∧ ∀ Φ, InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ Φ → IsWhittakerNormalForm v ϖ c₀ Φ → IsFixedByLastRowCongruence v (ϖ.val ^ N) (finitePlaceEmbedding v) Φ := by
  have B := s_converseTheoremPreliminaries_St_base
  have clsp := s_LocalZetaFunction_classClosedUnderSpan
  have coL := s_RecurrencesAndSeparation_St_coL
  obtain ⟨d, hd, -⟩ := chr B.bas B.dif numberFieldPlaces_residueCard_holds s_LocalZetaFunction_St_chr hU hϖ
  obtain ⟨φ', M₁, cl', m1, s'⟩ := NewvectorExistence.simple s_LocalZetaFunction_eigenformClassNonempty clsp s_LocalZetaFunction_simpleVectorExists v _ E
  obtain ⟨Φ₀, Φs, Φn, Φf⟩ := NewvectorExistence.exists_newvector_in_span B clsp s_LocalZetaFunction_levelIffLocalLevel s_LocalZetaFunction_modulusWithGivenComponent coL s_LocalLevelBound_St_nf LocalLevelBoundSteps.inj v m h φ₀ h₀ c₀ ϖ hU hϖ φ' M₁ cl' s'.1
  have one := LocalLevelBoundSteps.one k v μ m d c₀ ϖ h φ₀ h₀ φ' M₁ c hU hϖ hd cl' m1 s' gs
  obtain ⟨N, -, -, o0⟩ := one Φ₀ Φs Φn Φf
  have all : ∀ Φ ∈ spn {v} φ', IsWhittakerNormalForm v ϖ c₀ Φ → IsFixedByLastRowCongruence v (ϖ.val ^ N) (finitePlaceEmbedding v) Φ := fun Φ hs hf => by
    by_cases h0 : Φ = 0
    · subst h0; intro _ _ _ _; rfl
    · obtain ⟨N', -, fx, o⟩ := one Φ hs h0 hf
      rwa [show N' = N by have := ord_uniq o o0; omega] at fx
  refine ⟨N, N + (m + 1) * d, by omega, by push_cast; exact o0, fun Φ cl nf κ hκ hr g => ?_⟩
  obtain ⟨cf, -, M, -, lev⟩ := id cl
  have l : Lev {v} M Φ := fun y g hy => lev y g ⟨hy.1, fun w hw => (hw trivial).elim, hy.2.2⟩
  obtain ⟨ν, sν, hν⟩ := s_LocalLevelBound_St_nf k v m c₀ M ϖ hU hϖ
  have om : ∀ x y : G k (m + 1), IsTrivialOffPlaces {v} x → IsTrivialOffPlaces {v} y → IsTrivialOffPlaces {v} (x * y) := fun _ _ => on_mul
  have s1 : ∀ y ∈ (ν - .single 1 1).support, IsTrivialOffPlaces {v} y := fun y hy => (Finset.mem_union.1 (Finsupp.support_sub hy)).elim (sν y) fun hy =>
    Finset.mem_singleton.1 (Finsupp.support_single_subset hy) ▸ on_one _
  have a1 : ∀ (F : G k (m + 1) → ℂ) g, act (ν - .single 1 1) F g = act ν F g - F g := fun F g => by rw [act_sub]; simp [act]
  have e : act ν Φ = Φ := by
    have gd := Good_of_mem_spn clsp cl (act_mem_translateSpan₂ (self_mem_translateSpan₃ {v} Φ) sν)
    obtain ⟨nf', e⟩ := hν Φ cf.cont (fun γ g _ => cf.inv γ g) l
    refine funext fun g => sub_eq_zero.1 ((a1 Φ g).symm.trans (congrFun (LocalLevelBoundSteps.inj k v m c₀ h φ₀ h₀ Φ hU.1 cl _ (act_mem_translateSpan₂ (self_mem_translateSpan₃ _ _) s1) fun y x hy => ?_) g))
    obtain ⟨L, ⟨u, κ, hu, hκ, rfl⟩, -⟩ := everyPlace_iwa_holds k v m ϖ hϖ x
    have r := fun {F} c i (n : IsWhittakerNormalForm v ϖ c₀ F) => Proofs₂.LocalLevelBoundColumnInvariance.fourierCoeff_iwasawa_reduction B s_EisensteinSums_St_coC (c := c₀) (Φ := F) c i
      (fun κ hκ g => by rw [← adelicBlockEmbed_localEmbed B.cmp]; exact n.1 κ hκ g) hy (d := dg fun j => ϖ ^ L j) hu hκ
    rw [coL k _ c₀ 0 _ Φ cf.cont, a1, ← coL k _ c₀ 0 _ Φ cf.cont, show up m.le_succ (finitePlaceEmbedding v _ : G k m) = _ from adelicBlockEmbed_localEmbed B.cmp v _,
      r gd.1 (InvQ_of_Good gd) nf', r cf.cont (fun γ g _ => cf.inv γ g) nf, ← mul_sub, ← adelicBlockEmbed_localEmbed B.cmp]
    by_cases hL : L = 0
    · rw [show dg (fun j => ϖ ^ L j) = 1 from Units.ext (by simp [dg, hL]), map_one, map_one, mul_one, e y hy, sub_self, mul_zero]
    · rw [nf.2 y L hy hL, nf'.2 y L hy hL, sub_self, mul_zero]
  have z := s_LocalLevelBound_St_adm k v _ φ' Φ M (tw (finitePlaceEmbedding v κ) 1 ν - ν) cl' cl (fun y hy => (Finset.mem_union.1 (Finsupp.support_sub hy)).elim
    (tw_supp om (localEmbedding_supported_singleton B.cmp v κ) (on_one _) sν y) (sν y)) (fun ψ hψ => funext fun g => by
      have gd := Good_of_mem_spn clsp cl' hψ.1
      simp only [act_sub, act_tw, mul_one]
      exact sub_eq_zero.2 (all _ (act_mem_translateSpan₂ hψ.1 sν) (hν ψ gd.1 (InvQ_of_Good gd) hψ.2).1 κ hκ hr g)) l
  simpa only [act_sub, act_tw, mul_one, e, Pi.zero_apply, sub_eq_zero] using congrFun z g

variable (k)
theorem s_new : St_new k := by
  intro m v D t μ _ h φ₀ h₀ c hD E gs
  have B := s_converseTheoremPreliminaries_St_base
  have A := B.cmp k (m + 1)
  obtain ⟨c₀, hU⟩ := s_RecurrencesAndSeparation_existsUnramifiedAdditiveCharacter k v
  obtain ⟨ϖ, hϖ⟩ := Proofs₂.RankinSelbergHolomorphy.unif_ex v
  obtain ⟨N, a', le, o, H⟩ := of_nf μ E gs hU hϖ
  refine ⟨⟨a', o⟩, fun a φ oa ht cl no κ hκ hr g => ?_⟩
  obtain rfl : a = a' := by have := ord_uniq oa o; omega
  have sp := translate_mem_translateSpan₃ (self_mem_translateSpan₃ {v} φ) (localEmbedding_supported_singleton B.cmp v (gv v (dd m D))⁻¹)
  have cΦ := s_LocalZetaFunction_classClosedUnderSpan k _ φ _ {v} cl sp fun e => cl.1.ne (funext fun g => by simpa using congrFun e (g * finitePlaceEmbedding v (gv v (dd m D))))
  have := H _ cΦ ⟨fun x hx g => ?_, fun y l hy hl => by_contra fun ne => hl ?_⟩ κ hκ (fun b => (hr b).trans (ht.trans ?_)) (g * finitePlaceEmbedding v (gv v (dd m D)))
  · rw [conj_jFin₂]; simpa [mul_assoc] using this
  · have := no.1 x hx (g * (finitePlaceEmbedding v (gv v (dd m D)))⁻¹)
    rw [conj_jFin₂] at this
    rw [adelicBlockEmbed_localEmbed B.cmp]
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using this
  · obtain ⟨C, hC⟩ := cΦ.1.bdd
    have e := s_RecurrencesAndSeparation_whittakerCoefficientTranslate k (m + 1) (Units.mk0 c₀ hU.1) (.ofNormedAddCommGroup _ cΦ.1.cont C hC) (fun γ g _ => cΦ.1.inv γ g) 0
    replace ne := fun h => ne ((e _).trans (((B.co1 k (m + 1) 1).rt 0 φ _ _).trans h))
    obtain ⟨u, hu⟩ : ∃ u, u = Units.map ((pv v).comp (algebraMap k (Ad k))).toMonoidHom (Units.mk0 c₀ hU.1) := ⟨_, rfl⟩
    have ec : gv v (rat (RecurrencesAndSeparation.dc (m + 1) (Units.mk0 c₀ hU.1))) = dg fun i => u ^ (m - i.val) :=
      (((B.mat _ _).map _ ((pv v).comp (algebraMap k (Ad k)))).2.2.1 _).trans (by simp only [map_pow, hu]; rfl)
    have nu : ‖(u / Units.map (pv v).toMonoidHom D).val‖ = 1 := by
      rw [Units.val_div_eq_div_val, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (Units.ne_zero _)), hu]; exact hU.2 D hD v (by simp)
    generalize hδ : Units.map (pv v).toMonoidHom D = δ at nu
    obtain ⟨x, hx, κ, hκ, e⟩ := no.2 _ ((dg fun i => u ^ (m - i.val)) * (dg fun i => ϖ ^ l i) * (dg fun i => δ ^ (m - i.val))⁻¹) (by
      simp only [map_mul, map_inv, ec, hy, one_mul, show up m.le_succ (finitePlaceEmbedding v _ : G k m) = _ from adelicBlockEmbed_localEmbed B.cmp v _, (A.jF v _).2.1, gv_dd_eq_dg_pow, hδ, up_pow]) ne
    rw [gv_dd_eq_dg_pow, hδ, up_pow, map_mul, map_inv, mul_left_inj, mul_assoc] at e
    refine (Proofs₂.LocalLevelNormalisedVector.key0 (B.bas k) (B.cmp k m) A B.mat hϖ (κ := (dg fun i => (u / δ) ^ (m - i.val)) * κ⁻¹)
      (mul_mem (diagonal_mem_maximalCompact₄ fun i => by simp [-Units.val_div_eq_div_val, nu]) (inv_mem hκ)) (Proofs₂.LocalLevelBoundColumnInvariance.uni_up B
        (((B.mat _ m).dg.2.2.2 0 (fun i => δ ^ (m - i.val)) x (((B.mat _ m).z0 x).2.1.1 hx)).1)) (one_mem _) ?_).1
    rw [mul_one, ← mul_assoc, map_mul, map_inv, mul_inv_eq_iff_eq_mul, map_mul _ (_ * x), map_mul _ _ x, map_inv, mul_assoc, mul_assoc, ← e, eq_inv_mul_iff_mul_eq, ← map_mul]
    simp only [← (B.mat _ m).dg.1]
    congr 2; funext i; simp only [Pi.mul_apply, div_pow]; rw [mul_left_comm, mul_div_cancel, mul_comm]
  · rw [norm_pow, Proofs₂.TorusLaurentExpansion.nrm_unif B.bas v hϖ, inv_pow]
    have := (numberFieldPlaces_residueCard_holds k).1 v
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) le)

end GeneralLinearForms.Growth
