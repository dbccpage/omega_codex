import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.TwistsTranslateSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TranslateSpanAtPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cont_uni {i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩

theorem jFin_comm (hc : AdelicGLComponentProperties k n) {w w' : Pl k} (hne : w ≠ w')
    (g : GL (Fin n) (w.adicCompletion k)) (h : GL (Fin n) (w'.adicCompletion k)) :
    finitePlaceEmbedding w g * finitePlaceEmbedding w' h = finitePlaceEmbedding w' h * finitePlaceEmbedding w g := by
  apply hc.ext
  · simp only [map_mul, (hc.jF w g).1, (hc.jF w' h).1]
  · intro x
    simp only [map_mul]
    by_cases hx : x = w
    · subst hx
      rw [(hc.jF x g).2.1, (hc.jF w' h).2.2 x hne, mul_one, one_mul]
    · rw [(hc.jF w g).2.2 x hx]
      by_cases hx' : x = w'
      · subst hx'; rw [(hc.jF x h).2.1, mul_one, one_mul]
      · rw [(hc.jF w' h).2.2 x hx', one_mul]

theorem orbit_fin (hcos : St_cos) (w : Pl k) (i : ℕ) (ϖ : (w.adicCompletion k)ˣ) (hϖ : Unif w ϖ) (hi : i ≤ n) :
    (MulAction.orbit (KO w n) ((blockScalarDiagonal i ϖ : GL (Fin n) (w.adicCompletion k)) : _ ⧸ KO w n)).Finite := by
  obtain ⟨U, -, hbij⟩ := hcos k w n i ϖ hϖ hi
  rw [← hbij.image_eq]
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_iUnion fun I : Finset (Fin n) =>
    (Set.finite_singleton I).prod (U I).finite_toSet) fun p hp => Set.mem_iUnion.2 ⟨p.1, ⟨rfl, hp.2⟩⟩)

theorem lev_nhd (c : AdelicGLComponentProperties k n) {U : Set (G k n)} (hU : U ∈ 𝓝 (1 : G k n)) :
    ∃ M', IsModulus₂ Set.univ M' ∧ ∀ y : G k n, Near Set.univ 0 M' y → y ∈ U := by
  obtain ⟨ε, M, hε, hM, h⟩ := c.nhd' U hU
  exact ⟨M, hM, fun y hy => h y ⟨hy.1.trans hε.le, hy.2⟩⟩

theorem ginf_eq_one_of_near_zero {M : (Ad k)ˣ} {y : G k n} (hy : Near Set.univ 0 M y) : glInfiniteComponent y = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))

theorem near_zero_of_near_one_of_ginf_eq_one {M : (Ad k)ˣ} {y : G k n} (h : Near Set.univ 1 M y) (h1 : glInfiniteComponent y = 1) : Near Set.univ 0 M y :=
  ⟨by rw [h1, Units.val_one, sub_self, norm_zero], h.2⟩

theorem sat_tr (c : AdelicGLComponentProperties k n) {v w : Pl k} (hw : w ≠ v) (h : GL (Fin n) (v.adicCompletion k)) {u : G k n → ℂ}
    {a : Multiset ℂ} (hu : Sat w u a) : Sat w (fun g => u (g * finitePlaceEmbedding v h)) a := by
  refine ⟨hu.1, fun y hy g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show u (g * finitePlaceEmbedding w y * finitePlaceEmbedding v h) = u (g * finitePlaceEmbedding v h)
    rw [mul_assoc, jFin_comm c hw, ← mul_assoc, hu.2.1 y hy]
  · rw [← hu.2.2 ϖ hϖ i hi (g * finitePlaceEmbedding v h)]
    simp only [hecke]
    refine finsum_congr fun x => finsum_congr fun _ => ?_
    rw [mul_assoc, jFin_comm c hw, ← mul_assoc]

theorem sat_add (hcos : St_cos) {w : Pl k} {u₁ u₂ : G k n → ℂ} {a : Multiset ℂ} (h₁ : Sat w u₁ a) (h₂ : Sat w u₂ a) :
    Sat w (u₁ + u₂) a := by
  refine ⟨h₁.1, fun y hy g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simp only [Pi.add_apply, h₁.2.1 y hy, h₂.2.1 y hy]
  · have hf := orbit_fin hcos w i ϖ hϖ hi
    have e : hecke w (blockScalarDiagonal i ϖ) (u₁ + u₂) g = hecke w (blockScalarDiagonal i ϖ) u₁ g + hecke w (blockScalarDiagonal i ϖ) u₂ g := by
      simp only [hecke, Pi.add_apply]
      rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf,
        finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_add_distrib]
    rw [e, h₁.2.2 ϖ hϖ i hi, h₂.2.2 ϖ hϖ i hi, Pi.add_apply, mul_add]

theorem sat_smul (hcos : St_cos) {w : Pl k} {u : G k n → ℂ} {a : Multiset ℂ} (c : ℂ) (h : Sat w u a) :
    Sat w (c • u) a := by
  refine ⟨h.1, fun y hy g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simp only [Pi.smul_apply, h.2.1 y hy]
  · have hf := orbit_fin hcos w i ϖ hϖ hi
    have e : hecke w (blockScalarDiagonal i ϖ) (c • u) g = c * hecke w (blockScalarDiagonal i ϖ) u g := by
      simp only [hecke, Pi.smul_apply, smul_eq_mul]
      rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.mul_sum]
    rw [e, h.2.2 ϖ hϖ i hi, Pi.smul_apply, smul_eq_mul]; ring

structure Gd [AdeleTopologyProperties k] (v : Pl k) (φ : G k n → ℂ) (η : (Ad k)ˣ → ℂ) (u : G k n → ℂ) : Prop where
  cont : Continuous u
  cu : IsCuspidalFunction₂ u
  cen : ∀ z g, u (blockScalarDiagonal n z * g) = η z * u g
  bdd : ∃ C, ∀ g, ‖u g‖ ≤ C
  lev : ∃ M', IsModulus₂ Set.univ M' ∧ Lev Set.univ M' u
  sat : ∀ w ≠ v, ∀ a, Sat w φ a → Sat w u a

variable [AdeleTopologyProperties k] {v : Pl k} {φ : G k n → ℂ} {η : (Ad k)ˣ → ℂ}

theorem Gd.tr (c : AdelicGLComponentProperties k n) (h : GL (Fin n) (v.adicCompletion k)) {u : G k n → ℂ} (hu : Gd v φ η u) :
    Gd v φ η (fun g => u (g * finitePlaceEmbedding v h)) := by
  refine ⟨hu.cont.comp (continuous_mul_const _), ⟨fun γ g hγ => ?_, fun i h0 h1 g => ?_⟩, fun z g => ?_, ?_, ?_,
    fun w hw a ha => sat_tr c hw h (hu.sat w hw a ha)⟩
  · show u (rat γ * g * finitePlaceEmbedding v h) = u (g * finitePlaceEmbedding v h)
    rw [mul_assoc]; exact hu.cu.1 γ _ hγ
  · have := hu.cu.2 i h0 h1 (g * finitePlaceEmbedding v h)
    simpa only [mul_assoc] using this
  · show u (blockScalarDiagonal n z * g * finitePlaceEmbedding v h) = _
    rw [mul_assoc]; exact hu.cen z _
  · obtain ⟨C, hC⟩ := hu.bdd
    exact ⟨C, fun g => hC _⟩
  · obtain ⟨M, -, hL⟩ := hu.lev
    have hc : Continuous fun y : G k n => (finitePlaceEmbedding v h)⁻¹ * y * finitePlaceEmbedding v h := by fun_prop
    have hU : (fun y : G k n => (finitePlaceEmbedding v h)⁻¹ * y * finitePlaceEmbedding v h) ⁻¹' {y | Near Set.univ 1 M y} ∈ 𝓝 (1 : G k n) := by
      refine hc.continuousAt.preimage_mem_nhds ?_
      rw [mul_one, inv_mul_cancel]
      exact c.opn 1 M one_pos
    obtain ⟨M', hM', hy'⟩ := lev_nhd c hU
    refine ⟨M', hM', fun y g hy => ?_⟩
    have h1 : Near Set.univ 0 M ((finitePlaceEmbedding v h)⁻¹ * y * finitePlaceEmbedding v h) := by
      refine near_zero_of_near_one_of_ginf_eq_one (hy' y hy) ?_
      rw [map_mul, map_mul, map_inv, (c.jF v h).1, ginf_eq_one_of_near_zero hy]; simp
    have := hL _ (g * finitePlaceEmbedding v h) h1
    show u (g * y * finitePlaceEmbedding v h) = u (g * finitePlaceEmbedding v h)
    rw [← this]; congr 1; group

theorem Gd.add (hB : ConverseTheoremPreliminaries.St_base) {u₁ u₂ : G k n → ℂ} (h₁ : Gd v φ η u₁) (h₂ : Gd v φ η u₂) : Gd v φ η (u₁ + u₂) := by
  have c := hB.cmp k n
  refine ⟨h₁.cont.add h₂.cont, ⟨fun γ g hγ => ?_, fun i h0 h1 g => ?_⟩, fun z g => ?_, ?_, ?_,
    fun w hw a ha => sat_add hB.cos (h₁.sat w hw a ha) (h₂.sat w hw a ha)⟩
  · simp only [Pi.add_apply, h₁.cu.1 γ g hγ, h₂.cu.1 γ g hγ]
  · have A := hB.avg k (Blk n i)
    have e1 := h₁.cu.2 i h0 h1 g
    have e2 := h₂.cu.2 i h0 h1 g
    have c1 : Continuous fun x : Blk n i → Ad k => u₁ (uni x * g) := h₁.cont.comp (cont_uni.mul continuous_const)
    have c2 : Continuous fun x : Blk n i → Ad k => u₂ (uni x * g) := h₂.cont.comp (cont_uni.mul continuous_const)
    simp only [avg, Pi.add_apply] at e1 e2 ⊢
    rw [integral_add (A.int _ c1) (A.int _ c2), e1, e2, add_zero]
  · simp only [Pi.add_apply, h₁.cen, h₂.cen, mul_add]
  · obtain ⟨C₁, hC₁⟩ := h₁.bdd
    obtain ⟨C₂, hC₂⟩ := h₂.bdd
    exact ⟨C₁ + C₂, fun g => (norm_add_le _ _).trans (add_le_add (hC₁ g) (hC₂ g))⟩
  · obtain ⟨M₁, -, hL₁⟩ := h₁.lev
    obtain ⟨M₂, -, hL₂⟩ := h₂.lev
    obtain ⟨M', hM', hy'⟩ := lev_nhd c (Filter.inter_mem (c.opn 1 M₁ one_pos) (c.opn 1 M₂ one_pos))
    refine ⟨M', hM', fun y g hy => ?_⟩
    simp only [Pi.add_apply, hL₁ y g (near_zero_of_near_one_of_ginf_eq_one (hy' y hy).1 (ginf_eq_one_of_near_zero hy)), hL₂ y g (near_zero_of_near_one_of_ginf_eq_one (hy' y hy).2 (ginf_eq_one_of_near_zero hy))]

theorem Gd.smul (hB : ConverseTheoremPreliminaries.St_base) (c : ℂ) {u : G k n → ℂ} (h : Gd v φ η u) : Gd v φ η (c • u) := by
  refine ⟨h.cont.const_smul c, ⟨fun γ g hγ => ?_, fun i h0 h1 g => ?_⟩, fun z g => ?_, ?_, ?_,
    fun w hw a ha => sat_smul hB.cos c (h.sat w hw a ha)⟩
  · simp only [Pi.smul_apply, h.cu.1 γ g hγ]
  · have e1 := h.cu.2 i h0 h1 g
    simp only [avg, Pi.smul_apply] at e1 ⊢
    rw [integral_smul, e1, smul_zero]
  · simp only [Pi.smul_apply, h.cen, smul_eq_mul]; ring
  · obtain ⟨C, hC⟩ := h.bdd
    exact ⟨‖c‖ * C, fun g => by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)⟩
  · obtain ⟨M, hM, hL⟩ := h.lev
    exact ⟨M, hM, fun y g hy => by simp only [Pi.smul_apply, hL y g hy]⟩

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_f1 → TranslateSpanCuspForm := by
  intro hB _ k _ _ f v M hM hL u hu
  haveI := hB.adl k
  have c := hB.cmp k f.n
  choose η hη using f.cusp.cen
  have base : Gd v f.φ η f.φ :=
    ⟨f.cusp.cont, (hB.cusp k f.n f.φ).1 f.cusp, hη, f.cusp.bdd, ⟨M, hM, hL⟩, fun _ _ _ h => h⟩
  have key : Gd v f.φ η u := by
    refine Submodule.span_induction (p := fun u _ => Gd v f.φ η u) ?_ ?_ (fun _ _ _ _ h₁ h₂ => h₁.add hB h₂)
      (fun a _ _ h => h.smul hB a) hu
    · rintro _ ⟨h, rfl⟩
      exact base.tr c h
    · have := base.smul hB 0
      rwa [zero_smul] at this
  exact ⟨fun hne => (hB.cusp k f.n u).2 key.cont key.cu (fun z => ⟨η z, key.cen z⟩) key.bdd hne, key.lev, key.sat⟩

end GeneralLinearForms.GodementJacquet.TranslateSpanAtPlace
