import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Pointwise
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideTranspose
section fub
variable {X Y R : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace R]
theorem it {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {F : X × Y → ℂ} (hF : Integrable F (μ.prod ν)) {I : X → ℂ}
    (h : ∀ x, Integrable (fun y => F (x, y)) ν → I x = ∫ y, F (x, y) ∂ν) : ∫ x, I x ∂μ = ∫ p, F p ∂μ.prod ν := by
  rw [integral_prod _ hF]
  exact integral_congr_ae (hF.prod_right_ae.mono h)
theorem int_count {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] (f : A → ℂ) :
    ∫ a, f a ∂count = ∑' a, f a := by
  by_cases h : Integrable f count
  · simp [integral_countable h]
  · rw [integral_undef h, tsum_eq_zero_of_not_summable fun s => h (integrable_count_iff.2 s.norm)]
theorem meas_tsum {A : Type} [Countable A] {f : A → X → ℂ} (h : ∀ a, Measurable (f a)) : Measurable fun x => ∑' a, f a x := by
  letI : MeasurableSpace A := ⊤
  simp only [← int_count]
  exact (StronglyMeasurable.integral_prod_right (f := fun x a => f a x)
    (measurable_from_prod_countable_left h).stronglyMeasurable).measurable
theorem mp_as (μ : Measure X) (ν : Measure Y) (ρ : Measure R) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun x : (X × Y) × R => (x.1.1, x.1.2, x.2)) ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) :=
  measurePreserving_prodAssoc μ ν ρ
theorem mp_sa (μ : Measure X) (ν : Measure Y) (ρ : Measure R) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun x : X × Y × R => ((x.1, x.2.1), x.2.2)) (μ.prod (ν.prod ρ)) ((μ.prod ν).prod ρ) :=
  (measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc
theorem measurePreserving_swap_first_two (μ : Measure X) (ν : Measure Y) (ρ : Measure R) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun x : X × Y × R => (x.2.1, x.1, x.2.2)) (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
  (mp_as ν μ ρ).comp ((measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp (mp_sa μ ν ρ))
theorem mp_int {μ : Measure X} {ν : Measure Y} {T : X → Y} (h : MeasurePreserving T μ ν) {f : Y → ℂ}
    (hf : AEStronglyMeasurable f ν) : ∫ x, f (T x) ∂μ = ∫ y, f y ∂ν := by
  rw [← h.map_eq] at hf
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf]
theorem two {A B : Type} [Countable A] [Countable B] {μ : Measure X} {f : A × B → X → ℂ} (h : ∀ a, Measurable (f a))
    (fin : ∫⁻ x, ∑' p, ‖f p x‖ₑ ∂μ ≠ ∞) : ∫ x, ∑' p, f p x ∂μ = ∫ x, ∑' a, ∑' b, f (a, b) x ∂μ := by
  refine integral_congr_ae ((ae_lt_top (Measurable.tsum fun p => (h p).enorm) fin).mono fun x hx => ?_)
  exact (Summable.of_enorm hx.ne).tsum_prod
theorem out {A B : Type} [Countable A] [Countable B] {μ : Measure X} {f : A × B → X → ℂ} (h : ∀ a, Measurable (f a))
    (fin : ∫⁻ x, ∑' p, ‖f p x‖ₑ ∂μ ≠ ∞) : ∫ x, ∑' p, f p x ∂μ = ∑' a, ∫ x, ∑' b, f (a, b) x ∂μ := by
  rw [two h fin]
  refine integral_tsum (fun a => (meas_tsum fun b => h _).aestronglyMeasurable) (ne_top_of_le_ne_top fin ?_)
  rw [← lintegral_tsum fun a => (meas_tsum fun b => h (a, b)).enorm.aemeasurable]
  refine lintegral_mono fun x => ?_
  rw [ENNReal.tsum_prod']
  exact ENNReal.tsum_le_tsum fun a => enorm_tsum_le_tsum_enorm
theorem core {S P Z Y Q Λ A : Type} [MeasurableSpace S] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace Q] [Countable Λ] [Countable A] (ν : Measure S) (m : Measure P) (ζ : Measure Z) (η₁ η₂ : Measure Y)
    (κ : Measure Q) [SFinite ν] [SFinite m] [SFinite ζ] [SFinite η₁] [SFinite η₂] [SFinite κ] {r₁ r₂ : Λ → P → Z × Y}
    (m₁ : ∀ l, Measurable (r₁ l)) (m₂ : ∀ l, Measurable (r₂ l))
    (h₁ : ∀ f : Z × Y → ℝ≥0∞, Measurable f → ∫⁻ p, ∑' l, f (r₁ l p) ∂m = ∫⁻ x, f x ∂ζ.prod η₁)
    (h₂ : ∀ f : Z × Y → ℝ≥0∞, Measurable f → ∫⁻ p, ∑' l, f (r₂ l p) ∂m = ∫⁻ x, f x ∂ζ.prod η₂)
    {L : Y × Y → Q} (hL : MeasurePreserving L (η₁.prod η₂) κ) (W : Z → Z → A → Q → S → ℂ)
    (mW : ∀ a, Measurable fun x : (Z × Z × Q) × S => W x.1.1 x.1.2.1 a x.1.2.2 x.2)
    (fin : ∫⁻ z₁, ∫⁻ z₂, ∑' a, ∫⁻ q, ∫⁻ s, ‖W z₁ z₂ a q s‖ₑ ∂ν ∂κ ∂ζ ∂ζ ≠ ∞) :
    ∫ s, ∫ p₁, ∫ p₂, ∑' x : Λ × Λ × A, W (r₁ x.1 p₁).1 (r₂ x.2.1 p₂).1 x.2.2 (L ((r₁ x.1 p₁).2, (r₂ x.2.1 p₂).2)) s ∂m ∂m ∂ν =
      ∫ z₁, ∫ z₂, ∑' a, ∫ q, ∫ s, W z₁ z₂ a q s ∂ν ∂κ ∂ζ ∂ζ := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSpace Λ := ⊤
  have mp : ∀ {r : Λ → P → Z × Y} {η : Measure Y} [SFinite η], (∀ l, Measurable (r l)) →
      (∀ f : Z × Y → ℝ≥0∞, Measurable f → ∫⁻ p, ∑' l, f (r l p) ∂m = ∫⁻ x, f x ∂ζ.prod η) →
      MeasurePreserving (fun x : P × Λ => r x.2 x.1) (m.prod count) (ζ.prod η) := fun {r η} _ a b => by
    have c : Measurable fun x : P × Λ => r x.2 x.1 := measurable_from_prod_countable_left a
    refine ⟨c, Measure.ext_of_lintegral _ fun f hf => ?_⟩
    rw [lintegral_map hf c, ← b f hf]
    refine (lintegral_prod _ (hf.comp c).aemeasurable).trans ?_
    simp only [lintegral_count]; rfl
  let F : (Z × Z × A × Q) × S → ℂ := fun x => W x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2
  have mF : Measurable F := by
    have : Measurable fun x : ((Z × Z × Q) × S) × A => W x.1.1.1 x.1.1.2.1 x.2 x.1.1.2.2 x.1.2 :=
      measurable_from_prod_countable_left mW
    exact this.comp (f := fun x : (Z × Z × A × Q) × S => (((x.1.1, x.1.2.1, x.1.2.2.2), x.2), x.1.2.2.1)) (by fun_prop)
  have iF : Integrable F ((ζ.prod (ζ.prod (count.prod κ))).prod ν) := by
    refine ⟨mF.aestronglyMeasurable, lt_top_iff_ne_top.2 ?_⟩
    have g := mF.enorm.lintegral_prod_right' (ν := ν)
    rw [lintegral_prod _ mF.enorm.aemeasurable, lintegral_prod _ g.aemeasurable]
    convert fin using 3 with z₁
    refine (lintegral_prod _ (g.comp measurable_prodMk_left).aemeasurable).trans (lintegral_congr fun z₂ => ?_)
    exact (lintegral_prod _ (g.comp (measurable_prodMk_left.comp measurable_prodMk_left)).aemeasurable).trans (lintegral_count _)
  have i := fun {T : Type} [MeasurableSpace T] (μ : Measure T) => MeasurePreserving.id μ
  have T : MeasurePreserving (fun x : P × P × Λ × Λ × A => ((r₁ x.2.2.1 x.1).1, (r₂ x.2.2.2.1 x.2.1).1, x.2.2.2.2,
      L ((r₁ x.2.2.1 x.1).2, (r₂ x.2.2.2.1 x.2.1).2))) (m.prod (m.prod (count.prod (count.prod count))))
      (ζ.prod (ζ.prod (count.prod κ))) :=
    ((i ζ).prod ((i ζ).prod (((i count).prod hL).comp (measurePreserving_swap.comp (mp_sa η₁ η₂ count))))).comp
      (((i ζ).prod (measurePreserving_swap_first_two η₁ ζ _)).comp (((i ζ).prod ((i η₁).prod (mp_as ζ η₂ count))).comp ((mp_as ζ η₁ _).comp
        (((mp m₁ h₁).prod (((mp m₂ h₂).prod (i count)).comp (mp_sa m count count))).comp
          ((mp_sa m count _).comp ((i m).prod (measurePreserving_swap_first_two m count _)))))))
  have c : (count : Measure (Λ × Λ × A)) = count.prod (count.prod count) := by
    refine Measure.ext_of_singleton fun ⟨a, b, c⟩ => ?_
    rw [← singleton_prod_singleton, prod_prod, ← singleton_prod_singleton, prod_prod]; simp
  rw [show (∫ z₁, ∫ z₂, ∑' a, ∫ q, ∫ s, W z₁ z₂ a q s ∂ν ∂κ ∂ζ ∂ζ) = _ from
    it iF.integral_prod_left fun z₁ a => it a fun z₂ b => (int_count _).symm.trans (it b fun _ _ => rfl),
    ← integral_integral_swap (f := fun s x => F (x, s)) iF.swap]
  refine integral_congr_ae (iF.prod_left_ae.mono fun s hs => ?_)
  refine .trans ?_ (mp_int T hs.1)
  refine it (T.integrable_comp_of_integrable hs) fun p₁ a => it a fun p₂ b => ?_
  rw [← c, int_count]; rfl
end fub
section fd
variable {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X] {μ : Measure X} {s : Set X}
theorem fd_ae [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] (h : IsFundamentalDomain Γ s μ) :
    ∀ᵐ x ∂μ, ∃! g : Γ, g • x ∈ s := by
  have : ∀ᵐ x ∂μ, ∀ g k : Γ, g • x ∈ s → k • x ∈ s → g = k := ae_all_iff.2 fun g => ae_all_iff.2 fun k => by
    by_cases e : g = k
    · exact .of_forall fun _ _ _ => e
    · refine (measure_eq_zero_iff_ae_notMem.1 (h.aedisjoint (i := g⁻¹) (j := k⁻¹) (by simpa using e))).mono fun x hx a b => ?_
      exact (hx ⟨mem_inv_smul_set_iff.2 a, mem_inv_smul_set_iff.2 b⟩).elim
  filter_upwards [this, h.ae_covers] with x a ⟨g, hg⟩
  exact ⟨g, hg, fun k hk => a _ _ hk hg⟩
theorem ae_fd (hm : NullMeasurableSet s μ) (h : ∀ᵐ x ∂μ, ∃! g : Γ, g • x ∈ s) : IsFundamentalDomain Γ s μ :=
  ⟨hm, h.mono fun _ a => a.exists, fun g k e => measure_eq_zero_iff_ae_notMem.2 (h.mono fun x a b =>
    e (inv_injective (a.unique (mem_smul_set_iff_inv_smul_mem.1 b.1) (mem_smul_set_iff_inv_smul_mem.1 b.2))))⟩
end fd
theorem fdu {H H' S Λ : Type} [Group H] [Group H'] [MeasurableSpace H] [MeasurableSpace H'] [MeasurableSpace S]
    [MeasurableMul H] [MeasurableMul H'] [Countable Λ] {Γ : Subgroup H} {Γ' : Subgroup H'} [Countable Γ] [Countable Γ']
    {μ : Measure H} {μ' : Measure H'} {ν : Measure S} [μ.IsMulLeftInvariant] [μ'.IsMulLeftInvariant] [SFinite μ'] [SFinite ν]
    {D : Set H} {D' : Set H'} (hD : IsFundamentalDomain Γ D μ) (hD' : IsFundamentalDomain Γ' D' μ') {π : H' × S → H}
    (hπ : MeasurePreserving π (μ'.prod ν) μ) (e : H' → H) (he : ∀ γ h s, π (γ * h, s) = e γ * π (h, s)) (u : Λ → Γ)
    (m : ∀ γ : Γ', e γ ∈ Γ) (hu : Function.Bijective fun p : Λ × Γ' => (u p.1)⁻¹ * ⟨_, m p.2⟩) (e1 : e 1 = 1) :
    ∃ E : Set H, NullMeasurableSet E μ ∧ (μ.restrict E = sum fun l => (μ.restrict D).map fun x => (u l : H) * x) ∧
    (∀ F : H → ℝ≥0∞, Measurable F → (∀ γ ∈ Γ', ∀ x, F (e γ * x) = F x) →
      ∫⁻ x in E, F x ∂μ = ∫⁻ p, F (π p) ∂(μ'.restrict D').prod ν) ∧
    ∀ F : H → ℂ, Measurable F → (∀ γ ∈ Γ', ∀ x, F (e γ * x) = F x) →
      ∫ x in E, F x ∂μ = ∫ p, F (π p) ∂(μ'.restrict D').prod ν := by
  letI : MulAction Γ' (H' × S) := { smul := fun γ p => (γ * p.1, p.2), one_smul := fun p => Prod.ext (one_mul _) rfl
                                    mul_smul := fun a b p => Prod.ext (mul_assoc _ _ _) rfl }
  have sm : ∀ (γ : Γ') (p : H' × S), γ • p = (γ * p.1, p.2) := fun _ _ => rfl
  haveI : MeasurableConstSMul Γ' (H' × S) := ⟨fun γ => (measurable_const_mul (γ : H')).prodMap measurable_id⟩
  haveI : SMulInvariantMeasure Γ' (H' × S) (μ'.prod ν) := ⟨fun γ s hs =>
    ((measurePreserving_mul_left μ' (γ : H')).prod (MeasurePreserving.id ν)).measure_preimage hs.nullMeasurableSet⟩
  have nE : NullMeasurableSet (⋃ l, u l • D) μ := .iUnion fun l => hD.nullMeasurableSet_smul _
  have f1 : IsFundamentalDomain Γ' (π ⁻¹' ⋃ l, u l • D) (μ'.prod ν) := by
    refine ae_fd (nE.preimage hπ.quasiMeasurePreserving) ((hπ.quasiMeasurePreserving.ae (fd_ae hD)).mono ?_)
    rintro p ⟨g, hg, ug⟩
    have k : ∀ γ : Γ', γ • p ∈ π ⁻¹' (⋃ l, u l • D) ↔ ∃ l, ((u l)⁻¹ * ⟨_, m γ⟩ : Γ) • π p ∈ D := fun γ => by
      simp only [mem_preimage, mem_iUnion, mem_smul_set_iff_inv_smul_mem, sm, he, mul_smul]; rfl
    obtain ⟨⟨l, γ⟩, rfl⟩ := hu.2 g
    refine ⟨γ, (k γ).2 ⟨l, hg⟩, fun δ hδ => ?_⟩
    obtain ⟨l', h'⟩ := (k δ).1 hδ
    exact congrArg Prod.snd (hu.1 (a₁ := (l', δ)) (a₂ := (l, γ)) (ug _ h'))
  have f2 : IsFundamentalDomain Γ' (D' ×ˢ (univ : Set S)) (μ'.prod ν) :=
    ae_fd (hD'.nullMeasurableSet.prod nullMeasurableSet_univ)
      ((quasiMeasurePreserving_fst.ae (fd_ae hD')).mono fun p a => by simpa [sm] using (show ∃! g : Γ', (g : H') * p.1 ∈ D' from a))
  have r : (μ'.prod ν).restrict (D' ×ˢ univ) = (μ'.restrict D').prod ν := (restrict_prod_eq_prod_univ _).symm
  have mp : MeasurePreserving π ((μ'.prod ν).restrict (π ⁻¹' ⋃ l, u l • D)) (μ.restrict (⋃ l, u l • D)) :=
    ⟨hπ.measurable, by
      ext s hs
      rw [map_apply hπ.measurable hs, restrict_apply (hπ.measurable hs), restrict_apply hs, ← preimage_inter,
        hπ.measure_preimage (hs.nullMeasurableSet.inter nE)]⟩
  refine ⟨_, nE, ?_, fun F a b => ?_, fun F a b => ?_⟩
  · rw [restrict_iUnion_ae (s := fun l => u l • D) (fun a b h => hD.aedisjoint fun e => h ?_) fun l => hD.nullMeasurableSet_smul _]
    · congr 1; funext l
      exact ((measurePreserving_mul_left μ (u l : H)).restrict_image_emb (measurableEmbedding_mulLeft _) D).map_eq.symm
    · exact congrArg Prod.fst (hu.1 (a₁ := (a, 1)) (a₂ := (b, 1)) (by simp only [e]))
  · rw [← r, ← f1.setLIntegral_eq f2 _ fun g p => by rw [sm, he, b _ g.2], mp.lintegral_comp a]
  · rw [← r, ← f1.setIntegral_eq f2 (f := fun p => F (π p)) fun g p => by rw [sm, he, b _ g.2], mp_int mp a.aestronglyMeasurable]
end CyclicBaseChange.E.GeometricSideTranspose
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideTranspose
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def vc (A : Matrix ι ι (AdeleRingProduct K)) : AdelicRowVector K (ι × ι) := fun p => A p.1 p.2
theorem nrm_row (A : Matrix ι ι (AdeleRingProduct K)) (i : ι) : ‖inf (A i)‖ ≤ ‖inf (vc A)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => norm_le_pi_norm (inf (vc A)) (i, k)
theorem mat_bd {S : Set (AutomorphicRepresentationsGL.GA K ι)} (hS : IsCompact S) : ∃ (c : ℝ) (M : ℕ), 1 ≤ c ∧ 0 < M ∧ ∀ g ∈ S,
    ∀ A : Matrix ι ι (AdeleRingProduct K), ‖inf (vc (A * adelicMatrixHom₂ g))‖ ≤ c * ‖inf (vc A)‖ ∧
      ∀ N, Lev N (vc A) → Lev (N * M) (vc (A * adelicMatrixHom₂ g)) := by
  obtain ⟨c, M, c1, M0, h⟩ := RankinSelbergTheory.act_bd hS
  refine ⟨c, M, c1, M0, fun g hg A => ⟨?_, fun N hN p => ?_⟩⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
    have a1 : ‖inf (vc (A * adelicMatrixHom₂ g)) p‖ ≤ ‖inf (RankinSelbergTheory.act (A p.1) g)‖ := norm_le_pi_norm (inf (RankinSelbergTheory.act (A p.1) g)) p.2
    have a2 := (h g hg (A p.1)).1
    have a3 := mul_le_mul_of_nonneg_left (nrm_row A p.1) (by positivity : 0 ≤ c)
    linarith
  · exact (h g hg (A p.1)).2 N (fun k => hN (p.1, k)) p.2
theorem nrm_tr (A : Matrix ι ι (AdeleRingProduct K)) : ‖inf (vc Aᵀ)‖ ≤ ‖inf (vc A)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => norm_le_pi_norm (inf (vc A)) (p.2, p.1)
theorem lev_tr {N : ℕ} {A : Matrix ι ι (AdeleRingProduct K)} (h : Lev N (vc A)) : Lev N (vc Aᵀ) := fun p => h (p.2, p.1)
theorem transpose_adelicMatrix_eq_inverseTranspose_inv (g : AutomorphicRepresentationsGL.GA K ι) : (adelicMatrixHom₂ g)ᵀ = adelicMatrixHom₂ (iT g⁻¹) := by rw [RankinSelbergTheory.vG_iT_eq_transpose, inv_inv]
theorem mat_bd2 {S T : Set (AutomorphicRepresentationsGL.GA K ι)} (hS : IsCompact S) (hT : IsCompact T) : ∃ (c : ℝ) (M : ℕ), 1 ≤ c ∧ 0 < M ∧
    ∀ g ∈ S, ∀ h ∈ T, ∀ A : Matrix ι ι (AdeleRingProduct K), ‖inf (vc (adelicMatrixHom₂ g * A * adelicMatrixHom₂ h))‖ ≤ c * ‖inf (vc A)‖ ∧
      ∀ N, Lev N (vc A) → Lev (N * M) (vc (adelicMatrixHom₂ g * A * adelicMatrixHom₂ h)) := by
  obtain ⟨c₁, M₁, a1, b1, h1⟩ := mat_bd hT
  have cs : IsCompact ((fun g : AutomorphicRepresentationsGL.GA K ι => iT g⁻¹) '' S) := hS.image (RankinSelbergTheory.continuous_adelicInvTranspose.comp continuous_inv)
  obtain ⟨c₂, M₂, a2, b2, h2⟩ := mat_bd cs
  refine ⟨c₁ * c₂, M₂ * M₁, by nlinarith, by positivity, fun g hg h hh A => ?_⟩
  have e : adelicMatrixHom₂ g * A = (Aᵀ * adelicMatrixHom₂ (iT g⁻¹))ᵀ := by rw [← transpose_adelicMatrix_eq_inverseTranspose_inv, ← transpose_mul, transpose_transpose]
  obtain ⟨p1, p2⟩ := h2 _ ⟨g, hg, rfl⟩ Aᵀ
  refine ⟨?_, fun N hN => ?_⟩
  · have q1 := (h1 h hh (adelicMatrixHom₂ g * A)).1
    have q2 : ‖inf (vc (adelicMatrixHom₂ g * A))‖ ≤ c₂ * ‖inf (vc A)‖ := by
      rw [e]
      refine (nrm_tr _).trans (p1.trans ?_)
      have := nrm_tr A
      gcongr
    have := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ c₁)
    linarith
  · have q := p2 N (lev_tr hN)
    have q' : Lev (N * M₂) (vc (adelicMatrixHom₂ g * A)) := by rw [e]; exact lev_tr q
    rw [← mul_assoc]
    exact (h1 h hh _).2 _ q'
theorem exists_summable_majorant_rational {L : ℕ} (hL : 0 < L) {k : ℝ} (hk : RankinSelbergTheory.nd K (ι × ι) < k) {S T : Set (AutomorphicRepresentationsGL.GA K ι)} (hS : IsCompact S)
    (hT : IsCompact T) : ∃ u : Matrix ι ι K → ℝ, Summable u ∧ ∀ g ∈ S, ∀ h ∈ T, ∀ a : Matrix ι ι K,
      wt L k (vc (adelicMatrixHom₂ g * a.map (φK K) * adelicMatrixHom₂ h)) ≤ u a := by
  obtain ⟨c, M, c1, M0, hb⟩ := mat_bd2 hS.inv hT.inv
  have k0 : 0 ≤ k := RankinSelbergTheory.zero_le_nd.trans hk.le
  refine ⟨fun a => c ^ k * wt (L * M) k (vc (a.map (φK K))), ?_, fun g hg h hh a => ?_⟩
  · have s := (RankinSelbergTheory.wt_sum (K := K) (ι := ι × ι) (Nat.mul_pos hL M0) hk).mul_left (c ^ k)
    exact s.comp_injective (i := fun (a : Matrix ι ι K) (p : ι × ι) => a p.1 p.2) fun a b e =>
      Matrix.ext fun x y => congrFun e (x, y)
  set A := a.map (φK K) with hA
  set B := adelicMatrixHom₂ g * A * adelicMatrixHom₂ h with hB
  have i1 : adelicMatrixHom₂ g⁻¹ * adelicMatrixHom₂ g = 1 := by rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]
  have i2 : adelicMatrixHom₂ h * adelicMatrixHom₂ h⁻¹ = 1 := by rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one]
  have eA : adelicMatrixHom₂ g⁻¹ * B * adelicMatrixHom₂ h⁻¹ = A := by
    have : adelicMatrixHom₂ g⁻¹ * B * adelicMatrixHom₂ h⁻¹ = (adelicMatrixHom₂ g⁻¹ * adelicMatrixHom₂ g) * A * (adelicMatrixHom₂ h * adelicMatrixHom₂ h⁻¹) := by
      rw [hB]; simp only [Matrix.mul_assoc]
    rw [this, i1, i2, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨p1, p2⟩ := hb g⁻¹ (Set.inv_mem_inv.2 hg) h⁻¹ (Set.inv_mem_inv.2 hh) B
  rw [eA] at p1 p2
  by_cases hl : Lev L (vc B)
  · have e1 : wt L k (vc B) = (1 + ‖inf (vc B)‖) ^ (-k) := by rw [RankinSelbergTheory.wt, if_pos hl]
    have e2 : wt (L * M) k (vc A) = (1 + ‖inf (vc A)‖) ^ (-k) := by rw [RankinSelbergTheory.wt, if_pos (p2 L hl)]
    show _ ≤ c ^ k * wt (L * M) k (vc A)
    rw [e1, e2]
    have c0 : 0 < c := by linarith
    have nb := norm_nonneg (inf (vc B))
    have na := norm_nonneg (inf (vc A))
    have t : 1 + ‖inf (vc A)‖ ≤ c * (1 + ‖inf (vc B)‖) := by nlinarith
    have h' := Real.rpow_le_rpow_of_nonpos (by positivity) t (neg_nonpos.2 k0)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg c0.le k, inv_mul_le_iff₀ (by positivity)] at h'
    exact h'
  · have e1 : wt L k (vc B) = 0 := by rw [RankinSelbergTheory.wt, if_neg hl]
    show _ ≤ c ^ k * wt (L * M) k (vc A)
    rw [e1]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (RankinSelbergTheory.wt_nonneg _ _ _)
theorem wt_mk_le {L : ℕ} {k : ℝ} (hk : 0 ≤ k) (A : Matrix (Fin j) (Fin j) (AdeleRingProduct K)) (r w : Fin j → AdeleRingProduct K) :
    wt L k (mk A r w : X (AdeleRingProduct K) j) ≤ wt L k (vc A) := by
  unfold RankinSelbergTheory.wt
  by_cases h : Lev L (mk A r w : X (AdeleRingProduct K) j)
  · have h' : Lev L (vc A) := fun p => h (.inl p)
    rw [if_pos h, if_pos h']
    have : ‖inf (vc A)‖ ≤ ‖inf (mk A r w : X (AdeleRingProduct K) j)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => norm_le_pi_norm (inf (mk A r w : X (AdeleRingProduct K) j)) (.inl p)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hk)
  · rw [if_neg h]; exact RankinSelbergTheory.wt_nonneg _ _ _
theorem jGi (z : G K j) : ((jG z)⁻¹).val = adelicMatrixHom₂ z⁻¹ := by rw [← _root_.map_inv]; rfl
theorem continuous_mk_param {Y : Type*} [TopologicalSpace Y] {g : Y → Matrix (Fin j) (Fin j) (AdeleRingProduct K)} {v w : Y → Fin j → AdeleRingProduct K}
    (hg : Continuous g) (hv : Continuous v) (hw : Continuous w) : Continuous fun y => (mk (g y) (v y) (w y) : X (AdeleRingProduct K) j) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨a, b⟩ | a | a
  · exact hg.matrix_elem a b
  · exact (continuous_apply a).comp hv
  · exact (continuous_apply a).comp hw
theorem continuous_act_param {Y : Type*} [TopologicalSpace Y] {g : Y → G K j} {p : Y → X (AdeleRingProduct K) j} (hg : Continuous g) (hp : Continuous p) :
    Continuous fun y => act (jG (g y)) (p y) := by
  have h1 : Continuous fun y => adelicMatrixHom₂ (g y) := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp hg
  have h2 : Continuous fun y => adelicMatrixHom₂ (g y)⁻¹ := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp hg.inv
  have h3 : Continuous fun y => mt (p y) := continuous_matrix fun a b => (continuous_apply (Sum.inl (a, b) : MatrixRowColumnIndex j)).comp hp
  have h4 : Continuous fun y => rw (p y) := continuous_pi fun a => (continuous_apply (Sum.inr (Sum.inl a) : MatrixRowColumnIndex j)).comp hp
  have h5 : Continuous fun y => cl (p y) := continuous_pi fun a => (continuous_apply (Sum.inr (Sum.inr a) : MatrixRowColumnIndex j)).comp hp
  have e : ∀ y, act (jG (g y)) (p y) = mk (adelicMatrixHom₂ (g y)⁻¹ * mt (p y) * adelicMatrixHom₂ (g y)) (rw (p y) ᵥ* adelicMatrixHom₂ (g y)) (adelicMatrixHom₂ (g y)⁻¹ *ᵥ cl (p y)) := fun y => by
    simp only [act, jGi]; rfl
  simp only [e]
  exact continuous_mk_param ((h2.matrix_mul h3).matrix_mul h1) (h4.matrix_vecMul h1) (h2.matrix_mulVec h5)
theorem wt_split {L : ℕ} {k : ℝ} (hk : 0 ≤ k) (A : Matrix (Fin j) (Fin j) (AdeleRingProduct K)) (q : AdelicRowVector K (Fin j ⊕ Fin j)) :
    wt L (2 * k) (mk A (q ∘ .inl) (q ∘ .inr) : X (AdeleRingProduct K) j) ≤ wt L k (vc A) * wt L k q := by
  set p : X (AdeleRingProduct K) j := mk A (q ∘ .inl) (q ∘ .inr)
  have e : ∀ i, q i = p (.inr i) := fun i => by rcases i with i | i <;> rfl
  by_cases h : Lev L p
  · have h' : Lev L (vc A) := fun p => h (.inl p)
    have h2 : Lev L q := fun i => e i ▸ h (.inr i)
    have a : ‖inf (vc A)‖ ≤ ‖inf p‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (inf p) (.inl i)
    have b : ‖inf q‖ ≤ ‖inf p‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        have := norm_le_pi_norm (inf p) (.inr i); simpa only [RankinSelbergTheory.inf, e] using this
    simp only [RankinSelbergTheory.wt, if_pos h, if_pos h', if_pos h2]
    rw [show -(2 * k) = -k + -k by ring, Real.rpow_add (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hk))
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hk)) (by positivity) (by positivity)
  · rw [RankinSelbergTheory.wt, if_neg h]; exact mul_nonneg (RankinSelbergTheory.wt_nonneg _ _ _) (RankinSelbergTheory.wt_nonneg _ _ _)
theorem map_act (g : AutomorphicRepresentationsGL.GA K ι) : (μV K ι).map (fun x => RankinSelbergTheory.act x g) = ENNReal.ofReal (ad g)⁻¹ • μV K ι := by
  have h := addEquivAddHaarChar_smul_map (μV K ι) (RankinSelbergTheory.actContinuousAddEquiv g)
  have e : (addEquivAddHaarChar (RankinSelbergTheory.actContinuousAddEquiv g) : ℝ≥0∞) = ENNReal.ofReal (ad g) := by
    rw [← RankinSelbergTheory.Δ_eq, RankinSelbergTheory.Δ, ENNReal.ofReal_coe_nnreal]
  conv_rhs => rw [← h, ENNReal.smul_def, smul_smul, e, ← ENNReal.ofReal_mul (inv_pos.2 (RankinSelbergTheory.ad_pos g)).le,
    inv_mul_cancel₀ (RankinSelbergTheory.ad_pos g).ne', ENNReal.ofReal_one, one_smul]
  rfl
theorem act_meas (g : AutomorphicRepresentationsGL.GA K ι) : Measurable fun x : AdelicRowVector K ι => RankinSelbergTheory.act x g :=
  (RankinSelbergTheory.act_cont continuous_id continuous_const).measurable
theorem mp_act {g : AutomorphicRepresentationsGL.GA K ι} (h : ad g = 1) : MeasurePreserving (fun x => RankinSelbergTheory.act x g) (μV K ι) (μV K ι) :=
  ⟨act_meas g, by simp [map_act, h]⟩
theorem mp_L {g g' : AutomorphicRepresentationsGL.GA K ι} (h : ad g * ad g' = 1) : MeasurePreserving
    (fun x : AdelicRowVector K ι × AdelicRowVector K ι => (Sum.elim (RankinSelbergTheory.act x.2 g) (RankinSelbergTheory.act x.1 g') : AdelicRowVector K (ι ⊕ ι))) ((μV K ι).prod (μV K ι)) (μV K _) := by
  have a : MeasurePreserving (Prod.map (fun x => RankinSelbergTheory.act x g) fun x => RankinSelbergTheory.act x g') ((μV K ι).prod (μV K ι))
      ((μV K ι).prod (μV K ι)) := ⟨(act_meas g).prodMap (act_meas g'), by
    rw [← Measure.map_prod_map _ _ (act_meas g) (act_meas g'), map_act, map_act, Measure.prod_smul_left, Measure.prod_smul_right,
      smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 (RankinSelbergTheory.ad_pos g)).le, ← mul_inv, h]; simp⟩
  have b := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : ι ⊕ ι => AdeleRingProduct K) fun _ => (RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)
  convert (b.comp (a.comp Measure.measurePreserving_swap)) using 1
  · funext x i; rcases i with i | i <;> rfl
  · rfl
end CyclicBaseChange.E.GeometricSideTranspose
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideTranspose
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG jG_tG_eq_self adelicEmbedding_rational_eq_map isClosedEmbedding_jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK sA ColumnRadicalFundamentalDomain νV AdelicColumnRadical jH jH_mk1_eq_self isClosedEmbedding_jH adelicGL_embedding_injective mk1 mem_adelicColumnRadical rG jH_rG_eq_map mem_ΓL qV)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain μV ad iT em AdelicVectorFundamentalDomain rv)
open SymplecticTransfer (UniT supA)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
abbrev Z (K : Type) [Field K] [NumberField K] (j : ℕ) := AdelicColumnRadical j K 1
theorem uV (z : Z K j) : UniT (jH z.1) := col_iff.1 (mem_adelicColumnRadical.1 z.2)
def mkV (g : GL (Fin j) (AdeleRingProduct K)) (h : UniT g) : Z K j := ⟨mk1 g (uni_det h), mem_adelicColumnRadical.2 (by rw [jH_mk1_eq_self]; exact col_iff.2 h)⟩
theorem jH_mkV_eq (g : GL (Fin j) (AdeleRingProduct K)) (h) : jH (mkV g h).1 = g := jH_mk1_eq_self g (uni_det h)
theorem Z_ext {a b : Z K j} (h : jH a.1 = jH b.1) : a = b := Subtype.ext (adelicGL_embedding_injective h)
theorem continuous_of_continuous_toGL {Y : Type} [TopologicalSpace Y] {f : Y → Z K j} (h : Continuous fun y => jH (f y).1) : Continuous f :=
  continuous_induced_rng.2 (isClosedEmbedding_jH.isInducing.continuous_iff.2 h)
theorem continuous_jH_on_Z : Continuous fun z : Z K j => jH z.1 := isClosedEmbedding_jH.continuous.comp continuous_subtype_val
theorem continuous_bm {Y : Type} [TopologicalSpace Y] {M : Y → Matrix (Fin j) (Fin j) (AdeleRingProduct K)} {x y : Y → Fin j → AdeleRingProduct K} {t : AdeleRingProduct K}
    (a : Continuous M) (b : Continuous x) (c : Continuous y) : Continuous fun p => bm (M p) (x p) (y p) t :=
  continuous_matrix fun r s => by
    induction r using Fin.lastCases <;> induction s using Fin.lastCases <;> simp only [borderedMatrix_castSucc_castSucc₂, borderedMatrix_castSucc_last₂, borderedMatrix_last_castSucc₂, borderedMatrix_last_last₂] <;> fun_prop
def hV : Z K j × AdelicRowVector K (Fin j) ≃ₜ Z K (j + 1) where
  toFun p := mkV (PP (jH p.1.1) p.2 1) ((uniT_PP_iff _).2 (uV _))
  invFun n := (mkV (ul (jH n.1) (uV n)) ((uniT_PP_iff _).1 ((PP_ul_eq_self (uV n)).symm ▸ uV n)), fun r => (jH n.1).val r.castSucc (Fin.last j))
  left_inv p := by
    have := PP_ul_eq_self (uV (mkV (PP (jH p.1.1) p.2 1) ((uniT_PP_iff _).2 (uV _))))
    have := parabolicElement_inj (this.trans (LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _))
    exact Prod.ext (Z_ext ((LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _).trans this.1)) this.2.1
  right_inv n := Z_ext (by simp only [jH_mkV_eq, PP_ul_eq_self])
  continuous_toFun := continuous_of_continuous_toGL (by
    simp only [jH_mkV_eq]
    have a := Units.continuous_val.comp ((continuous_jH_on_Z (K := K) (j := j)).comp (continuous_fst (Y := AdelicRowVector K (Fin j))))
    have b := Units.continuous_coe_inv.comp ((continuous_jH_on_Z (K := K) (j := j)).comp (continuous_fst (Y := AdelicRowVector K (Fin j))))
    exact Units.continuous_iff.2 ⟨continuous_bm a continuous_snd continuous_const,
      continuous_bm b (by exact ((b.matrix_mulVec continuous_snd).const_smul ((1 : (AdeleRingProduct K)ˣ)⁻¹).val).neg) continuous_const⟩)
  continuous_invFun := by
    have a := Units.continuous_val.comp (continuous_jH_on_Z (K := K) (j := j + 1))
    have b := Units.continuous_coe_inv.comp (continuous_jH_on_Z (K := K) (j := j + 1))
    refine .prodMk (continuous_of_continuous_toGL ?_) (continuous_pi fun r => a.matrix_elem _ _)
    simp only [jH_mkV_eq]
    exact Units.continuous_iff.2 ⟨a.matrix_submatrix _ _, b.matrix_submatrix _ _⟩
theorem jH_hV_eq_PP (p : Z K j × AdelicRowVector K (Fin j)) : jH (hV p).1 = PP (jH p.1.1) p.2 1 := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
theorem mv_act (g : G K j) (x : AdelicRowVector K (Fin j)) : adelicMatrixHom₂ g *ᵥ x = RankinSelbergTheory.act x (iT g⁻¹) := by
  rw [RankinSelbergTheory.act, ← transpose_adelicMatrix_eq_inverseTranspose_inv, vecMul_transpose]
theorem hV_mul_hV (p q : Z K j × AdelicRowVector K (Fin j)) : hV p * hV q = hV (p.1 * q.1, p.2 + RankinSelbergTheory.act q.2 (iT p.1.1.1⁻¹)) := Z_ext (by
  rw [Subgroup.coe_mul, map_mul, jH_hV_eq_PP, jH_hV_eq_PP, jH_hV_eq_PP, parabolicElement_mul₂, Subgroup.coe_mul, map_mul, ← mv_act, mul_one, Units.val_one, one_smul,
    add_comm p.2]; rfl)
theorem ad_Z (z : Z K j) : ad z.1.1 = 1 := mem_normOneSubgroup.1 z.1.2
theorem ad_Z' (z : Z K j) : ad (iT z.1.1⁻¹) = 1 := by rw [RankinSelbergTheory.absDet_adelicInvTranspose, show z.1.1⁻¹ = (z⁻¹).1.1 from rfl, ad_Z, inv_one]
instance : (νV j K 1).IsHaarMeasure := (qV 1).1
abbrev mP (K : Type) [Field K] [NumberField K] (j : ℕ) : Measure (Z K j × AdelicRowVector K (Fin j)) := (νV j K 1).prod (μV K _)
theorem map_haar : ((mP K j).map hV).IsHaarMeasure := by
  have h1 : ((mP K j).map hV).IsMulLeftInvariant := ⟨fun u => by
    obtain ⟨b, rfl⟩ := hV.surjective u
    have m := (measurePreserving_mul_left (νV j K 1) b.1).prod
      ((measurePreserving_add_left (μV K (Fin j)) b.2).comp (mp_act (ad_Z' b.1)))
    rw [Measure.map_map (measurable_const_mul _) hV.measurable]
    conv_rhs => rw [mP, ← m.map_eq, Measure.map_map hV.measurable m.measurable]
    congr 1; funext q; exact hV_mul_hV b q⟩
  have h2 : IsFiniteMeasureOnCompacts ((mP K j).map hV) := MeasureTheory.Measure.IsFiniteMeasureOnCompacts.map _ hV
  have h3 : ((mP K j).map hV).IsOpenPosMeasure := hV.continuous.isOpenPosMeasure_map hV.surjective
  exact {}
theorem rat_uni {δ : GL (Fin j) K} (h : UniT (GeneralLinearGroup.map (φK K) δ)) : UniT δ := fun a b e => (φK K).injective (by
  have := h a b e
  rw [one_apply] at this ⊢
  exact this.trans (by split_ifs <;> simp))
theorem uni_map {δ : GL (Fin j) K} (h : UniT δ) : UniT (GeneralLinearGroup.map (φK K) δ) :=
  fun a b e => by
    show φK K (δ.val a b) = _
    rw [h a b e, one_apply, one_apply]; split_ifs <;> simp
theorem Γ_iff (p : Z K j × AdelicRowVector K (Fin j)) : (hV p).1 ∈ Γ1 K (Fin (j + 1)) ↔ p.1.1 ∈ Γ1 K (Fin j) ∧ ∃ α, rv α = p.2 := by
  simp only [mem_ΓL]
  constructor
  · rintro ⟨δ, e⟩
    have u : UniT δ := rat_uni (by rw [← jH_rG_eq_map, e]; exact uV _)
    have := congrArg jH e
    rw [jH_rG_eq_map, jH_hV_eq_PP, ← PP_ul_eq_self u, map_parabolicElement] at this
    obtain ⟨a, b, -⟩ := parabolicElement_inj this
    exact ⟨⟨_, adelicGL_embedding_injective ((jH_rG_eq_map _).trans a)⟩, _, b⟩
  · rintro ⟨⟨δ, e⟩, α, e'⟩
    exact ⟨PP δ α 1, adelicGL_embedding_injective (by rw [jH_rG_eq_map, jH_hV_eq_PP, map_parabolicElement, ← e, ← e', jH_rG_eq_map, map_one]; rfl)⟩
theorem isQ : SymplecticTransfer.IsQ (Γ1 K (Fin (j + 1))) (AdelicColumnRadical (j + 1) K 1) ((mP K j).map hV) (hV '' (ColumnRadicalFundamentalDomain j K 1 ×ˢ AdelicVectorFundamentalDomain K _)) := by
  have q := qV (F := K) (n := j) 1
  refine ⟨map_haar, ae_fd ?_ ?_, ?_, ?_⟩
  · rw [hV.image_eq_preimage_symm]
    exact (q.2.1.nullMeasurableSet.prod RankinSelbergTheory.measurableSet_DV.nullMeasurableSet).preimage
      ((MeasurePreserving.symm hV.toMeasurableEquiv ⟨hV.measurable, rfl⟩).quasiMeasurePreserving)
  · rw [hV.measurableEmbedding.ae_map_iff]
    refine (Measure.quasiMeasurePreserving_fst.ae (fd_ae q.2.1)).mono ?_
    rintro p ⟨γ, h1, h2⟩
    obtain ⟨α, a1, a2⟩ := RankinSelbergTheory.existsUnique_add_mem_DV (RankinSelbergTheory.act p.2 (iT γ.1.1.1⁻¹))
    refine ⟨⟨hV (γ.1, rv α), Subgroup.mem_subgroupOf.2 ((Γ_iff _).2 ⟨γ.2, α, rfl⟩)⟩, ⟨_, ?_, (hV_mul_hV _ _).symm⟩, ?_⟩
    · exact ⟨h1, a1⟩
    · rintro ⟨w, hw⟩ ⟨x, hx, e⟩
      obtain ⟨⟨z, y⟩, rfl⟩ := hV.surjective w
      obtain ⟨a, β, rfl⟩ := (Γ_iff _).1 (Subgroup.mem_subgroupOf.1 hw)
      obtain rfl := hV.injective (e.trans (hV_mul_hV _ _))
      obtain rfl := h2 ⟨z, a⟩ hx.1
      obtain rfl := a2 β hx.2
      rfl
  · rw [hV.measurableEmbedding.map_apply, hV.injective.preimage_image, Measure.prod_prod, q.2.2.1, RankinSelbergTheory.measure_DV_eq_one, one_mul]
  · obtain ⟨T, hT, h⟩ := RankinSelbergTheory.exists_isCompact_superset_DV (K := K) (ι := Fin j)
    obtain ⟨T', hT', h'⟩ := q.2.2.2
    exact ⟨hV '' (T' ×ˢ T), (hT'.prod hT).image hV.continuous, Set.image_mono (Set.prod_mono h' h)⟩
abbrev ζ (K : Type) [Field K] [NumberField K] (j : ℕ) : Measure (Z K j) := (νV j K 1).restrict (ColumnRadicalFundamentalDomain j K 1)
abbrev m0 (K : Type) [Field K] [NumberField K] (j : ℕ) : Measure (Z K j × AdelicRowVector K (Fin j)) :=
  (ζ K j).prod ((μV K _).restrict (AdelicVectorFundamentalDomain K _))
theorem int_V (f : Z K (j + 1) → ℂ) (hf : ∀ γ : Z K (j + 1), γ.1 ∈ Γ1 K (Fin (j + 1)) → ∀ u, f (γ * u) = f u) :
    ∫ u in ColumnRadicalFundamentalDomain (j + 1) K 1, f u ∂νV (j + 1) K 1 = ∫ x, f (hV x) ∂m0 K j := by
  rw [(qV 1).integral_eq isQ hf, hV.measurableEmbedding.setIntegral_map, hV.injective.preimage_image, m0, ζ, Measure.prod_restrict]
def rr (α : Fin j → K) (p : Z K j × AdelicRowVector K (Fin j)) : Z K j × AdelicRowVector K (Fin j) := (p.1, RankinSelbergTheory.act (rv α - p.2) (iT p.1.1.1))
theorem continuous_rr (α : Fin j → K) : Continuous (rr α) := continuous_fst.prodMk (RankinSelbergTheory.act_cont (continuous_const.sub continuous_snd)
  (RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))))
attribute [local instance] RankinSelbergTheory.ra
theorem lintegral_tsum_rr_eq (f : Z K j × AdelicRowVector K (Fin j) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, ∑' α, f (rr α p) ∂m0 K j = ∫⁻ x, f x ∂(ζ K j).prod (μV K _) := by
  have : MeasurableConstVAdd (Fin j → K) (AdelicRowVector K (Fin j)) := ⟨fun ξ => measurable_const_add (rv ξ)⟩
  have : VAddInvariantMeasure (Fin j → K) (AdelicRowVector K (Fin j)) (μV K _) := ⟨fun ξ s _ => measure_preimage_add _ (rv ξ) s⟩
  have m := fun α : Fin j → K => hf.comp (continuous_rr α).measurable
  rw [lintegral_prod _ hf.aemeasurable]
  refine (lintegral_prod _ (Measurable.tsum m).aemeasurable).trans (lintegral_congr fun z => ?_)
  have g : Measurable fun y => f (z, y) := hf.comp measurable_prodMk_left
  have a : ad (iT z.1.1) = 1 := by rw [RankinSelbergTheory.absDet_adelicInvTranspose, ad_Z, inv_one]
  rw [← ((mp_act a).comp (Measure.measurePreserving_neg _)).lintegral_comp g, (RankinSelbergTheory.fdV (K := K) (ι := Fin j)).lintegral_eq_tsum' (μ := μV K _) fun a => f (z, ((fun x => RankinSelbergTheory.act x (iT z.1.1)) ∘ Neg.neg) a)]
  refine (lintegral_tsum fun α => ((m α).comp measurable_prodMk_left).aemeasurable).trans (tsum_congr fun α => lintegral_congr fun y => ?_)
  show f (z, RankinSelbergTheory.act (rv α - y) _) = f (z, RankinSelbergTheory.act (-(rv (-α) + y)) _)
  rw [RankinSelbergTheory.rv_map_neg, neg_add, neg_neg, sub_eq_add_neg]
def Th (φ : GL (Fin j) K → GL (Fin j) (AdeleRingProduct K) → ℂ) (n₁ n₂ : Z K j) : ℂ :=
  (∑' a : GL (Fin j) K, φ a (jG (n₁.1.1⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂.1.1))) * (conj (χK K (sA n₁.1)) * conj (χK K (sA n₂.1)))
theorem unipotentDoublePeriod_eq_integral (φ : GL (Fin (j + 1)) K → GL (Fin (j + 1)) (AdeleRingProduct K) → ℂ)
    (h : ∀ n a, UniT n → φ (n * a) = φ a ∧ φ (a * tr n) = φ a) :
    NN φ = ∫ p₁, ∫ p₂, Th φ (hV p₁) (hV p₂) ∂m0 K j ∂m0 K j := by
  have s : ∀ γ : Z K (j + 1), γ.1 ∈ Γ1 K (Fin (j + 1)) → ∃ δ, UniT δ ∧ γ.1.1 = rationalToAdelicGL₄ K _ δ ∧
      ∀ u : Z K (j + 1), χK K (sA (γ * u).1) = χK K (sA u.1) := fun γ hγ => by
    obtain ⟨δ, e⟩ := mem_ΓL.1 hγ
    refine ⟨δ, rat_uni (by rw [← jH_rG_eq_map, e]; exact uV _), by rw [← e]; rfl, fun u => ?_⟩
    rw [Subgroup.coe_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul γ.2 u.2, ← e, LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_rat, AddChar.map_add_eq_mul, psK.rat, one_mul]
  have a : ∀ n₁, ∫ n₂ in ColumnRadicalFundamentalDomain (j + 1) K 1, Th φ n₁ n₂ ∂νV (j + 1) K 1 = ∫ p₂, Th φ n₁ (hV p₂) ∂m0 K j := fun n₁ =>
    int_V _ fun γ hγ u => by
      obtain ⟨δ, d1, d2, d3⟩ := s γ hγ
      rw [Th, Th, d3, ← (Equiv.mulRight (tr δ)).tsum_eq]
      congr 2; funext a
      simp only [Equiv.coe_mulRight, (h δ a d1).2, Subgroup.coe_mul, d2, RankinSelbergTheory.adelicInvTranspose_mul, RankinSelbergTheory.iT_ratG, map_mul (rationalToAdelicGL₄ K _), mul_assoc]
      rw [← mul_assoc (rationalToAdelicGL₄ K _ (tr δ)), ← map_mul (rationalToAdelicGL₄ K _), show tr δ * RankinSelbergTheory.rationalInverseTranspose δ = 1 from mul_inv_cancel (tr δ), map_one, one_mul]
  refine (integral_congr_ae (.of_forall a)).trans (int_V _ fun γ hγ u => ?_)
  obtain ⟨δ, d1, d2, d3⟩ := s γ hγ
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [Th]
  rw [d3, ← (Equiv.mulLeft δ).tsum_eq]
  congr 2; funext a
  simp only [Equiv.coe_mulLeft, (h δ a d1).1, Subgroup.coe_mul, d2, map_mul (rationalToAdelicGL₄ K _), mul_assoc, _root_.mul_inv_rev,
    inv_mul_cancel_left]
end CyclicBaseChange.E.GeometricSideTranspose
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideTranspose
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG jG_tG_eq_self adelicEmbedding_rational_eq_map isClosedEmbedding_jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK sA ColumnRadicalFundamentalDomain νV AdelicColumnRadical jH jH_mk1_eq_self isClosedEmbedding_jH adelicGL_embedding_injective mk1 mem_adelicColumnRadical rG jH_rG_eq_map mem_ΓL qV)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain μV ad iT em AdelicVectorFundamentalDomain rv wt)
open SymplecticTransfer (UniT supA)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem key2 {A : Type} [CommRing A] (h c : GL (Fin j) A) (d : Aˣ) (e β₁ β₂ : Fin j → A) :
    (d⁻¹).val * ((e ᵥ* h.val) ⬝ᵥ ((h⁻¹).val *ᵥ (d.val • β₁)) +
      ((d.val • β₂) ᵥ* (tr c⁻¹ * h).val) ⬝ᵥ ((h⁻¹).val *ᵥ (e ᵥ* c.val))) = e ⬝ᵥ β₁ + e ⬝ᵥ β₂ := by
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec, ← Units.val_mul,
    mul_inv_cancel_right, tr_val, mulVec_transpose, vecMul_vecMul, Units.mul_inv, vecMul_one, dotProduct_smul, smul_dotProduct,
    dotProduct_comm β₂, ← smul_add, smul_eq_mul, Units.inv_mul_cancel_left]
theorem toAdelicGL_inverseTranspose (g : G K j) : jG (iT g) = tr (jG g)⁻¹ := Units.ext rfl
theorem toAdelicGL_embed (g : G K j) : jG (em j.le_succ g) = PP (jG g) 0 1 := (jG_tG_eq_self _).trans (emb_eq_PP_zero_one _)
theorem adelicVector_lastBasis_eq : rv (eL K j) = eL (AdeleRingProduct K) j := by funext i; simp only [rv, eL]; split_ifs <;> simp
theorem adelicVector_lastBasis_vecMul (c : GL (Fin j) K) : rv (eL K j ᵥ* c.val) = eL (AdeleRingProduct K) j ᵥ* (jG (rationalToAdelicGL₄ K _ c)).val := by
  rw [← RankinSelbergTheory.act_rat, adelicVector_lastBasis_eq]; rfl
theorem jG_ratG_PP (c : GL (Fin j) K) (x t) : jG (rationalToAdelicGL₄ K _ (PP c x t)) = PP (jG (rationalToAdelicGL₄ K _ c)) (rv x) (uA t) := by
  rw [adelicEmbedding_rational_eq_map, map_parabolicElement]; rfl
theorem adelicUnit_one : uA (1 : Kˣ) = 1 := map_one _
theorem jG_ratG_tr (c : GL (Fin j) K) : jG (rationalToAdelicGL₄ K _ (tr c)) = tr (jG (rationalToAdelicGL₄ K _ c)) := Units.ext rfl
theorem toAdelicGL_rational_decomposition (x y) (c : GL (Fin j) K) (t) : jG (rationalToAdelicGL₄ K _ (dec x y c t)) = dec (rv x) (rv y) (jG (rationalToAdelicGL₄ K _ c)) (uA t) := by
  simp only [dec, map_mul, jG_ratG_tr, jG_ratG_PP, adelicUnit_one, map_one, RankinSelbergTheory.rationalVector_zero₂]
theorem mu_mul (C : UnitaryIdeleCharacterPair K) (a b : G K j) : C.mu (a * b) = C.mu a * C.mu b := by
  simp only [UnitaryIdeleCharacterPair.mu, adelicDet_mul, map_mul, Units.val_mul]; ring
theorem mu_em (C : UnitaryIdeleCharacterPair K) (a : G K j) : C.mu (em j.le_succ a) = C.mu a := by
  have : adelicDet (em j.le_succ a) = adelicDet a := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, toAdelicGL_embed, PP_val_eq_bm, det_borderedMatrix_zero_row]; simp)
  simp only [UnitaryIdeleCharacterPair.mu, this]
theorem mu_nrm (C : UnitaryIdeleCharacterPair K) (a : G K j) : ‖C.mu a‖ = 1 := by simp [UnitaryIdeleCharacterPair.mu, C.u₁, C.u₂]
theorem continuous_mu₂ (C : UnitaryIdeleCharacterPair K) : Continuous (C.mu : G K j → ℂ) :=
  (Units.continuous_val.comp (C.c₁.comp continuous_adelicDet)).div (Units.continuous_val.comp (C.c₂.comp continuous_adelicDet)) fun _ => Units.ne_zero _
theorem rationalCharValue_map_mul (χ : IdeleGroup₃ K →* ℂˣ) (a b : K) : rv1 χ (a * b) = rv1 χ a * rv1 χ b := by
  by_cases ha : a = 0
  · simp [rv1, ha]
  by_cases hb : b = 0
  · simp [rv1, hb]
  simp [rv1, ha, hb, Units.mk0_mul]
def sc (d : Kˣ) : G K j := rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar _ d)
theorem act_sc (d : Kˣ) (x : AdelicRowVector K (Fin j)) : RankinSelbergTheory.act x (sc d) = (uA d).val • x := by
  have : adelicMatrixHom₂ (sc d : G K j) = diagonal fun _ => (uA d).val := by
    refine Matrix.ext fun a b => ?_; simp only [sc, RankinSelbergTheory.adelicMatrix_rationalGL, map_apply, GeneralLinearGroup.scalar, diagonal_apply]
    by_cases h : a = b <;> simp [h, uA]
  funext i; simp [RankinSelbergTheory.act, this, vecMul_diagonal, mul_comm]
def LL (h : G K j) (c : GL (Fin j) K) (d : Kˣ) (x : AdelicRowVector K (Fin j) × AdelicRowVector K (Fin j)) : AdelicRowVector K (Fin j ⊕ Fin j) :=
  Sum.elim (RankinSelbergTheory.act x.2 (sc d * (iT (rationalToAdelicGL₄ K _ c) * h))) (RankinSelbergTheory.act x.1 (sc d * iT h))
theorem measurePreserving_LL (h : G K j) (c d) : MeasurePreserving (LL h c d) ((μV K _).prod (μV K _)) (μV K _) :=
  mp_L (by simp [RankinSelbergTheory.ad_mul, RankinSelbergTheory.absDet_adelicInvTranspose, RankinSelbergTheory.ad_rat, sc, (RankinSelbergTheory.ad_pos h).ne'])
def pt (h : G K j) (c a : GL (Fin j) K) (z₁ z₂ : Z K j) : X (AdeleRingProduct K) j :=
  act (jG h) (mk (jG (z₁.1.1⁻¹ * rationalToAdelicGL₄ K _ a * iT z₂.1.1) * jG (iT (rationalToAdelicGL₄ K _ c))).val (eL _ j) (rv (eL K j ᵥ* c.val)))
variable (C : UnitaryIdeleCharacterPair K) (θ : K → ℂ) (Φ : X (AdeleRingProduct K) (j + 1) → ℂ) (h : G K j) (c : GL (Fin j) K) (d b : Kˣ)
def DescentOrbitIntegrand (z₁ z₂ : Z K j) (a : GL (Fin j) K) (q : AdelicRowVector K (Fin j ⊕ Fin j)) (s : G K (j + 1)) : ℂ :=
  θ (a.val.det / c.val.det * d / b) * (Φ (act (jG s) (yd (uA d) (uA b) (mk (mt (pt h c a z₁ z₂)) (q ∘ .inl) (q ∘ .inr)))) * C.mu s *
    χK K (φK K (d⁻¹ : Kˣ) * (rw (pt h c a z₁ z₂) ⬝ᵥ q ∘ .inr + q ∘ .inl ⬝ᵥ cl (pt h c a z₁ z₂)))) *
    (conj (χK K (sA z₁.1)) * conj (χK K (sA z₂.1)))
def ph (z : G K (j + 1)) (c : GL (Fin (j + 1)) K) (d : K) (a : GL (Fin (j + 1)) K) (g : GL (Fin (j + 1)) (AdeleRingProduct K)) : ℂ :=
  (if eL K _ ⬝ᵥ a.val *ᵥ eL K _ = d then θ (a.val.det / c.val.det) else 0) *
    Φ (act (jG z) (mk (g * jG (iT (rationalToAdelicGL₄ K _ c))).val (eL _ _) (RankinSelbergTheory.rv (eL K _ ᵥ* c.val))))
theorem lastEntry_unipotent_invariant {n a : GL (Fin j) K} (u : UniT n) : eL K _ ⬝ᵥ (n * a).val *ᵥ eL K _ = eL K _ ⬝ᵥ a.val *ᵥ eL K _ ∧
    eL K _ ⬝ᵥ (a * tr n).val *ᵥ eL K _ = eL K _ ⬝ᵥ a.val *ᵥ eL K _ :=
  ⟨by rw [Units.val_mul, ← mulVec_mulVec, dotProduct_mulVec, lastBasis_vecMul_unipotent u],
    by rw [Units.val_mul, ← mulVec_mulVec, tr_val, mulVec_transpose, lastBasis_vecMul_unipotent u]⟩
theorem summand_unipotent_invariant (z c d) (n a) (u : UniT n) : ph θ Φ z c d (n * a) = ph θ Φ z c d a ∧ ph θ Φ z c d (a * tr n) = ph θ Φ z c d a := by
  constructor <;> funext g
  · rw [ph, (lastEntry_unipotent_invariant u).1, Units.val_mul, det_mul, uni_det u, one_mul, ph]
  · rw [ph, (lastEntry_unipotent_invariant u).2, Units.val_mul, det_mul, tr_val, det_transpose, uni_det u, mul_one, ph]
theorem chi_V (p : Z K j × AdelicRowVector K (Fin j)) (α : Fin j → K) :
    conj (χK K (sA (hV p).1)) = conj (χK K (sA p.1.1)) * χK K (eL _ j ⬝ᵥ (rr α p).2) := by
  have e : (rr α p).2 = ((jH p.1.1)⁻¹).val *ᵥ (rv α - p.2) := by
    show RankinSelbergTheory.act _ _ = _; exact vecMul_transpose _ _
  rw [e, dotProduct_mulVec, lastBasis_vecMul_unipotent (uni_inv (uV _)), dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, ← adelicVector_lastBasis_eq, RankinSelbergTheory.character_dotProduct_rationalVector,
    one_mul, psK.neg, ← map_mul, ← AddChar.map_add_eq_mul, sA, jH_hV_eq_PP, supA_PP_eq_add, adelicVector_lastBasis_eq]; rfl
theorem term (s : G K (j + 1)) (p₁ p₂ : Z K j × AdelicRowVector K (Fin j)) (x : (Fin j → K) × (Fin j → K) × GL (Fin j) K) :
    C.mu s * (ph θ Φ (em j.le_succ h * s) (PP c 0 b) d (dec x.1 x.2.1 x.2.2 d)
      (jG ((hV p₁).1.1⁻¹ * rationalToAdelicGL₄ K _ (dec x.1 x.2.1 x.2.2 d) * iT (hV p₂).1.1)) *
      (conj (χK K (sA (hV p₁).1)) * conj (χK K (sA (hV p₂).1)))) =
    DescentOrbitIntegrand C θ Φ h c d b (rr x.1 p₁).1 (rr x.2.1 p₂).1 x.2.2 (LL h c d ((rr x.1 p₁).2, (rr x.2.1 p₂).2)) s := by
  obtain ⟨α₁, α₂, a⟩ := x
  have e : ∀ α (p : Z K j × AdelicRowVector K (Fin j)), (rr α p).2 = ((jH p.1.1)⁻¹).val *ᵥ (rv α - p.2) := fun _ _ => by
    show RankinSelbergTheory.act _ _ = _; exact vecMul_transpose _ _
  have l1 : ∀ x, LL h c d x ∘ .inl = ((uA d).val • x.2) ᵥ* (tr (jG (rationalToAdelicGL₄ K _ c))⁻¹ * jG h).val := fun x => by
    show RankinSelbergTheory.act _ _ = _
    rw [RankinSelbergTheory.act_mul, act_sc, ← toAdelicGL_inverseTranspose, ← map_mul]; rfl
  have l2 : ∀ x, LL h c d x ∘ .inr = ((jG h)⁻¹).val *ᵥ ((uA d).val • x.1) := fun x => by
    show RankinSelbergTheory.act _ _ = _
    rw [RankinSelbergTheory.act_mul, act_sc]; exact vecMul_transpose _ _
  have v : rv (eL K _ ᵥ* (PP c 0 b).val) = fun r => (uA b).val * eL (AdeleRingProduct K) (j + 1) r := by
    rw [adelicVector_lastBasis_vecMul, jG_ratG_PP, eL_vecMul_eq_last_row, PP_val_eq_bm, RankinSelbergTheory.rationalVector_zero₂]
    funext r; induction r using Fin.lastCases <;> simp
  have k := key (jG h) (jH p₁.1.1) (jH p₂.1.1) (jG (rationalToAdelicGL₄ K _ a)) (jG (rationalToAdelicGL₄ K _ c)) p₁.2 p₂.2 (rv α₁) (rv α₂) (uA d) (uA b)
  have k2 := key2 (jG h) (jG (rationalToAdelicGL₄ K _ c)) (uA d) (eL _ j) (rr α₁ p₁).2 (rr α₂ p₂).2
  have j1 : ∀ p : Z K j × AdelicRowVector K (Fin j), jG (hV p).1.1 = PP (jH p.1.1) p.2 1 := jH_hV_eq_PP
  have t : (a.val.det * d) / (c.val.det * b) = a.val.det / c.val.det * d / b := by ring
  rw [chi_V p₁ α₁, chi_V p₂ α₂, DescentOrbitIntegrand, ph, eL_dotProduct_mulVec_eL, dec_val, borderedMatrix_last_last₂, if_pos rfl, ← dec_val, dec_det, PP_val_eq_bm, det_borderedMatrix_zero_row, ← PP_val_eq_bm, v, l1, l2, t,
    map_mul jG (em _ _), toAdelicGL_embed, act_mul]
  simp only [map_mul jG, map_inv jG, toAdelicGL_inverseTranspose, j1, toAdelicGL_rational_decomposition, jG_ratG_PP, RankinSelbergTheory.rationalVector_zero₂]
  rw [k]
  have k3 : φK K (d⁻¹ : Kˣ) * (rw (pt h c a (rr α₁ p₁).1 (rr α₂ p₂).1) ⬝ᵥ ((jG h)⁻¹).val *ᵥ ((uA d).val • (rr α₁ p₁).2) +
      (((uA d).val • (rr α₂ p₂).2) ᵥ* (tr (jG (rationalToAdelicGL₄ K _ c))⁻¹ * jG h).val) ⬝ᵥ cl (pt h c a (rr α₁ p₁).1 (rr α₂ p₂).1)) =
      eL (AdeleRingProduct K) j ⬝ᵥ (rr α₁ p₁).2 + eL (AdeleRingProduct K) j ⬝ᵥ (rr α₂ p₂).2 := by
    rw [← k2, ← adelicVector_lastBasis_vecMul]; rfl
  rw [k3, AddChar.map_add_eq_mul]
  have k4 : mt (pt h c a (rr α₁ p₁).1 (rr α₂ p₂).1) = ((jG h)⁻¹).val * ((jH p₁.1.1)⁻¹ * jG (rationalToAdelicGL₄ K _ a) * tr (jH p₂.1.1)⁻¹ *
      tr (jG (rationalToAdelicGL₄ K _ c))⁻¹).val * (jG h).val := by
    simp only [pt, map_mul jG, map_inv jG, toAdelicGL_inverseTranspose]; rfl
  rw [k4, ← e, ← e]
  show _ = _ * (_ * _ * _) * (conj (χK K (sA p₁.1.1)) * conj (χK K (sA p₂.1.1)))
  ring
theorem unfold (s : G K (j + 1)) : C.mu s * NN (ph θ Φ (em j.le_succ h * s) (PP c 0 b) d) =
    ∫ p₁, ∫ p₂, ∑' x : (Fin j → K) × (Fin j → K) × GL (Fin j) K,
      DescentOrbitIntegrand C θ Φ h c d b (rr x.1 p₁).1 (rr x.2.1 p₂).1 x.2.2 (LL h c d ((rr x.1 p₁).2, (rr x.2.1 p₂).2)) s ∂m0 K j ∂m0 K j := by
  rw [unipotentDoublePeriod_eq_integral _ (summand_unipotent_invariant θ Φ _ _ _)]
  simp only [← integral_const_mul, ← term, tsum_mul_left, tsum_mul_right, Th]
  congr 1; funext p₁; congr 1; funext p₂; congr 2
  refine (Function.Injective.tsum_eq (g := fun x : (Fin j → K) × (Fin j → K) × GL (Fin j) K => dec x.1 x.2.1 x.2.2 d)
    (fun x y e => ?_) fun a ha => ?_).symm
  · obtain ⟨a, b, c, -⟩ := dec_inj e
    exact Prod.ext a (Prod.ext b c)
  · obtain ⟨x, y, g, e⟩ := dec_ex a d (by
      by_contra hn
      exact ha (by simp only [ph]; rw [eL_dotProduct_mulVec_eL, if_neg hn, zero_mul]))
    exact ⟨(x, y, g), e⟩
end CyclicBaseChange.E.GeometricSideTranspose
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideTranspose
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG jG_tG_eq_self adelicEmbedding_rational_eq_map isClosedEmbedding_jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK sA ColumnRadicalFundamentalDomain νV AdelicColumnRadical jH jH_mk1_eq_self isClosedEmbedding_jH adelicGL_embedding_injective mk1 mem_adelicColumnRadical rG jH_rG_eq_map mem_ΓL qV)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain μV ad iT em AdelicVectorFundamentalDomain rv wt)
open SymplecticTransfer (UniT supA)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
variable (C : UnitaryIdeleCharacterPair K) {θ : K → ℂ} {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} (h : G K j) (c : GL (Fin j) K) (d b : Kˣ)
theorem continuous_Z_val_val : Continuous fun z : Z K j => z.1.1 := continuous_subtype_val.comp continuous_subtype_val
theorem matrixPart_point (a : GL (Fin j) K) (z₁ z₂ : Z K j) :
    mt (pt h c a z₁ z₂) = adelicMatrixHom₂ (h⁻¹ * z₁.1.1⁻¹) * a.val.map (φK K) * adelicMatrixHom₂ (iT z₂.1.1 * iT (rationalToAdelicGL₄ K _ c) * h) := by
  have e : ∀ g : G K j, (jG g).val = adelicMatrixHom₂ g := fun _ => rfl
  rw [pt, act_mk, jGi, ← map_mul jG, e, e, ← RankinSelbergTheory.adelicMatrix_rationalGL]
  rw [show ∀ g v w, mt (mk g v w : X (AdeleRingProduct K) j) = g from fun _ _ _ => rfl]
  simp only [← map_mul, mul_assoc]
theorem measurable_of_continuous_four {A Q S : Type} [TopologicalSpace A] [TopologicalSpace Q] [TopologicalSpace S] [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace S] [BorelSpace A] [BorelSpace Q] [BorelSpace S] [SecondCountableTopology A] [SecondCountableTopology Q]
    [SecondCountableTopology S] {f : A → A → Q → S → ℂ} (h : ∀ (T : Type) [TopologicalSpace T] (a b : T → A) (q : T → Q) (s : T → S),
      Continuous a → Continuous b → Continuous q → Continuous s → Continuous fun x => f (a x) (b x) (q x) (s x)) :
    Measurable fun x : (A × A × Q) × S => f x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  (h _ _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).measurable
theorem Wf_meas (hΦ : Continuous Φ) (a : GL (Fin j) K) :
    Measurable fun x : (Z K j × Z K j × AdelicRowVector K (Fin j ⊕ Fin j)) × G K (j + 1) => DescentOrbitIntegrand C θ Φ h c d b x.1.1 x.1.2.1 a x.1.2.2 x.2 := by
  refine measurable_of_continuous_four (f := fun z₁ z₂ q s => DescentOrbitIntegrand C θ Φ h c d b z₁ z₂ a q s) fun T _ f₁ f₂ g s' z1 z2 hg hs => ?_
  have q1 : Continuous fun x : T => g x ∘ Sum.inl := continuous_pi fun i => by simp only [Function.comp]; fun_prop
  have q2 : Continuous fun x : T => g x ∘ Sum.inr := continuous_pi fun i => by simp only [Function.comp]; fun_prop
  have m : Continuous fun x : T => mt (pt h c a (f₁ x) (f₂ x)) := by
    simp only [matrixPart_point]
    exact ((LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp (continuous_const.mul (continuous_Z_val_val.comp z1).inv)).matrix_mul continuous_const).matrix_mul
      (LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp (((RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_Z_val_val.comp z2)).mul continuous_const).mul continuous_const))
  have v : Continuous fun x : T => vecMulVec (g x ∘ Sum.inr) (g x ∘ Sum.inl) := continuous_matrix fun r s => by
    simp only [vecMulVec_apply, Function.comp]; fun_prop
  have y : Continuous fun x : T => yd (uA d) (uA b) (mk (mt (pt h c a (f₁ x) (f₂ x))) (g x ∘ .inl) (g x ∘ .inr)) := by
    simp only [yd_mk_eq_mk_bm]
    exact continuous_mk_param (continuous_bm (by exact m.add (v.const_smul ((uA d)⁻¹).val)) (by exact q2.const_smul ((uA b)⁻¹).val) q1) continuous_const continuous_const
  have s : ∀ {f : T → Z K j}, Continuous f → Continuous fun x => conj (χK K (sA (f x).1)) := fun hf =>
    Complex.continuous_conj.comp (psK.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp (continuous_subtype_val.comp hf)))
  refine ((continuous_const.mul (((hΦ.comp (continuous_act_param hs y)).mul ((continuous_mu₂ C).comp hs)).mul
    (psK.cont.comp (continuous_const.mul (.add ?_ ?_))))).mul ((s z1).mul (s z2)))
  · exact (continuous_const (y := eL _ j ᵥ* (jG h).val)).dotProduct q2
  · exact q1.dotProduct (continuous_const (y := ((jG h)⁻¹).val *ᵥ rv (eL K j ᵥ* c.val)))
theorem Wf_fin (hθ : ∀ t, ‖θ t‖ ≤ 1) {ν : Measure (G K (j + 1))} {Φ'} (hD : IsDescentWithMajorant C ν d b Φ Φ') :
    ∫⁻ z₁, ∫⁻ z₂, ∑' a, ∫⁻ q, ∫⁻ s, ‖DescentOrbitIntegrand C θ Φ h c d b z₁ z₂ a q s‖ₑ ∂ν ∂μV K _ ∂ζ K j ∂ζ K j ≠ ∞ := by
  obtain ⟨L, hL, hb⟩ := hD.2
  obtain ⟨k, hk⟩ := exists_nat_gt (max (RankinSelbergTheory.nd K (Fin j × Fin j)) (RankinSelbergTheory.nd K (Fin j ⊕ Fin j)))
  obtain ⟨M, hM⟩ := hb (2 * k)
  have q := qV (F := K) (n := j) 1
  obtain ⟨T, hT, hE⟩ := q.2.2.2
  have ae : ∀ᵐ z ∂ζ K j, z ∈ T := (ae_restrict_mem₀ q.2.1.nullMeasurableSet).mono fun _ hu => hE hu
  have := q.prob
  obtain ⟨u, us, hu⟩ := exists_summable_majorant_rational hL ((le_max_left _ _).trans_lt hk) (hT.image (continuous_const.mul continuous_Z_val_val.inv :
    Continuous fun z : Z K j => h⁻¹ * z.1.1⁻¹)) (hT.image (((RankinSelbergTheory.continuous_adelicInvTranspose.comp continuous_Z_val_val).mul continuous_const).mul continuous_const :
    Continuous fun z : Z K j => iT z.1.1 * iT (rationalToAdelicGL₄ K _ c) * h))
  have u0 : ∀ a, 0 ≤ u a ∨ T = ∅ := fun a => (Set.eq_empty_or_nonempty T).symm.imp_left fun ⟨z, hz⟩ =>
    (RankinSelbergTheory.wt_nonneg _ _ _).trans (hu _ ⟨z, hz, rfl⟩ _ ⟨z, hz, rfl⟩ a)
  have I := (RankinSelbergTheory.wt_int (K := K) (ι := Fin j ⊕ Fin j) hL ((le_max_right _ _).trans_lt hk)).lintegral_lt_top
  let B : ℝ≥0∞ := ∑' a : GL (Fin j) K, ENNReal.ofReal (|M| * |u a.val|) *
    ∫⁻ x : AdelicRowVector K (Fin j ⊕ Fin j), ENNReal.ofReal (wt L k x) ∂μV K _
  have hB : B ≠ ∞ := by
    simp only [B]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (show Summable fun a : GL (Fin j) K => |M| * |u a.val| from (us.abs.comp_injective Units.val_injective).mul_left _)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top I.ne
  refine ne_top_of_le_ne_top hB ?_
  calc _ ≤ ∫⁻ z₁, ∫⁻ z₂, B ∂ζ K j ∂ζ K j := lintegral_mono_ae (ae.mono fun z₁ h₁ => lintegral_mono_ae (ae.mono fun z₂ h₂ => ?_))
    _ = B := by simp
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => le_trans (lintegral_mono fun s => ?_) ((hM (mk (mt (pt h c a z₁ z₂)) (x ∘ .inl) (x ∘ .inr))).trans ?_)
  · rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [DescentOrbitIntegrand, norm_mul, mu_nrm, psK.nrm, Complex.norm_conj, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ _)
  · rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self _) ?_ (RankinSelbergTheory.wt_nonneg _ _ _) (abs_nonneg _))
    push_cast
    refine (wt_split (Nat.cast_nonneg k) _ x).trans (mul_le_mul_of_nonneg_right ?_ (RankinSelbergTheory.wt_nonneg _ _ _))
    rw [matrixPart_point]
    exact (hu _ ⟨z₁, h₁, rfl⟩ _ ⟨z₂, h₂, rfl⟩ _).trans (le_abs_self _)
theorem sTI (hΦ : Continuous Φ) (hθ : ∀ t, ‖θ t‖ ≤ 1) {ν : Measure (G K (j + 1))} [SFinite ν] {Φ'} (hD : IsDescentWithMajorant C ν d b Φ Φ') :
    ∫ s, TId C θ Φ d (em j.le_succ h * s) (PP c 0 b) ∂ν =
      rv1 C.χ₂ b * SumTIntegrand C (fun t => θ (t * d / b)) (RowColumnFourierTransform (d⁻¹ : Kˣ) Φ') h c := by
  have e : ∀ s, TId C θ Φ d (em j.le_succ h * s) (PP c 0 b) =
      rv1 C.χ₂ b * (C.mu h * rv1 C.χ₂ c.val.det * (C.mu s * NN (ph θ Φ (em j.le_succ h * s) (PP c 0 b) d))) := fun s => by
    show C.mu _ * rv1 _ (PP c 0 b).val.det * NN (ph θ Φ (em j.le_succ h * s) (PP c 0 b) d) = _
    rw [mu_mul, mu_em, PP_val_eq_bm, det_borderedMatrix_zero_row, rationalCharValue_map_mul]; ring
  have := (qV (F := K) (n := j) 1).prob
  simp only [e, integral_const_mul, unfold]
  rw [core ν (m0 K j) (ζ K j) (μV K _) (μV K _) (μV K _) (fun α => (continuous_rr α).measurable) (fun α => (continuous_rr α).measurable) lintegral_tsum_rr_eq lintegral_tsum_rr_eq
    (measurePreserving_LL h c d) (DescentOrbitIntegrand C θ Φ h c d b) (Wf_meas C h c d b hΦ) (Wf_fin C h c d b hθ hD), SumTIntegrand, NN]
  simp only [DescentOrbitIntegrand, integral_const_mul, integral_mul_const, tsum_mul_right, RowColumnFourierTransform, hD.1]
  rfl
end CyclicBaseChange.E.GeometricSideTranspose
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideTranspose
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG jG_tG_eq_self adelicEmbedding_rational_eq_map isClosedEmbedding_jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK sA ColumnRadicalFundamentalDomain νV AdelicColumnRadical jH jH_mk1_eq_self isClosedEmbedding_jH adelicGL_embedding_injective mk1 mem_adelicColumnRadical rG jH_rG_eq_map mem_ΓL qV)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain μV ad iT em AdelicVectorFundamentalDomain rv wt)
open SymplecticTransfer (UniT supA)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem sfG {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] (μ : Measure H) [μ.IsHaarMeasure] : SFinite μ := inferInstance
instance mmG (n : ℕ) : MeasurableMul (G K n) := ContinuousMul.measurableMul
instance cΓ (n k : ℕ) : Countable (RankinSelbergTheory.ΓR K n k) :=
  Set.Countable.to_subtype (s := (RankinSelbergTheory.ΓR K n k : Set (G K n))) ((Set.countable_range (rationalToAdelicGL₄ K (Fin n))).mono (by
    rintro _ ⟨γ, _, e⟩; exact ⟨γ, e⟩))
theorem q_eq {a b : GL (Fin j) K} : (Quotient.mk _ a : AuxiliarySpace₂ K j) = Quotient.mk _ b ↔ ∃ n, UniT n ∧ b = n * a :=
  Quotient.eq.trans (QuotientGroup.rightRel_apply.trans ⟨fun h => ⟨_, uni_iff.2 h, by simp⟩, fun ⟨n, h, e⟩ => by
    simpa [e] using uni_iff.1 h⟩)
theorem q_out (a : GL (Fin j) K) : ∃ n, UniT n ∧ (Quotient.mk _ a : AuxiliarySpace₂ K j).out = n * a := q_eq.1 (Quotient.out_eq _).symm
theorem q_sum {β : Type} [AddCommMonoid β] [TopologicalSpace β] {f : GL (Fin j) K → β} (hf : ∀ n a, UniT n → f (n * a) = f a)
    (g : GL (Fin j) K) : ∑' q : AuxiliarySpace₂ K j, f (q.out * g) = ∑' q : AuxiliarySpace₂ K j, f q.out := by
  let e : AuxiliarySpace₂ K j ≃ AuxiliarySpace₂ K j := Quotient.congr (Equiv.mulRight g) fun a b => by simp [QuotientGroup.rightRel_apply, mul_assoc]
  rw [← e.tsum_eq fun q => f q.out]
  refine tsum_congr fun q => ?_
  obtain ⟨n, h, k⟩ := q_out (q.out * g)
  rw [show e q = Quotient.mk _ (q.out * g) from (congrArg e q.out_eq.symm).trans rfl, k, hf _ _ h]
theorem uni_one {A : Type} [CommRing A] : UniT (1 : GL (Fin j) A) := fun _ _ _ => rfl
theorem parabolicElement_mul_levi_split {A : Type} [CommRing A] (n c : GL (Fin j) A) (x) (b : Aˣ) : PP n x 1 * PP c 0 b = PP 1 x 1 * PP (n * c) 0 b := by
  simp [parabolicElement_mul₂]
def io (x : (Kˣ × Kˣ) × (Fin j → K) × AuxiliarySpace₂ K j) : AuxiliarySpace₂ K (j + 1) × K :=
  (Quotient.mk _ (PP x.2.2.out 0 x.1.2 * tr (PP 1 x.2.1 1)), x.1.1)
theorem cosetInclusion_injective : Function.Injective (io : _ → AuxiliarySpace₂ K (j + 1) × K) := by
  rintro ⟨⟨d, b⟩, β, q⟩ ⟨⟨d', b'⟩, β', q'⟩ e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨n, u, k⟩ := q_eq.1 e1
  obtain ⟨n', x, rfl⟩ : ∃ n' x, PP n' x 1 = n := ⟨_, _, PP_ul_eq_self u⟩
  rw [← mul_assoc, parabolicElement_mul_levi_split, mul_assoc] at k
  have o : PP (1 : GL (Fin j) K) 0 1 = 1 := Units.ext borderedMatrix_one₂
  obtain ⟨-, rfl, k2, rfl⟩ := dec_inj (x := 0) (y := β') (g := q'.out) (t := b') (y' := β) (t' := b) (by rw [dec, o, one_mul]; exact k)
  obtain rfl : q = q' := by rw [← q.out_eq, ← q'.out_eq]; exact q_eq.2 ⟨_, (uniT_PP_iff _).1 u, k2⟩
  obtain rfl := Units.ext e2
  rfl
theorem exists_io_eq_of_ne_zero (q : AuxiliarySpace₂ K (j + 1)) (d : K) (hd : d ≠ 0) (hq : q.out.val (Fin.last j) (Fin.last j) ≠ 0) : ∃ x, io x = (q, d) := by
  obtain ⟨x, y, g, e⟩ := dec_ex q.out (Units.mk0 _ hq) rfl
  obtain ⟨n, u, k⟩ := q_out g
  refine ⟨((Units.mk0 d hd, Units.mk0 _ hq), y, Quotient.mk _ g), Prod.ext ?_ rfl⟩
  refine .trans ?_ ((congrArg (Quotient.mk _) e).trans q.out_eq)
  refine (q_eq.2 ⟨PP n 0 1, (uniT_PP_iff _).2 u, ?_⟩).symm.trans (q_eq.2 ⟨_, (uniT_PP_iff x).2 uni_one, rfl⟩)
  simp only [k, ← mul_assoc, parabolicElement_mul₂]; simp
theorem vanish {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} (h : HasRegularSupport Φ) (C θ d z c) (ne : TId C θ Φ d z c ≠ 0) :
    d ≠ 0 ∧ c.val (Fin.last j) (Fin.last j) ≠ 0 := by
  by_contra! k
  refine ne ?_
  have : ∀ (n₁ n₂ : Z K (j + 1)) a, ph θ Φ z c d a (jG (n₁.1.1⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂.1.1)) = 0 := fun n₁ n₂ a => by
    by_contra e
    obtain ⟨e1, e2⟩ := mul_ne_zero_iff.1 e
    obtain ⟨a1, a2⟩ := h _ e2
    rw [(d_act _ _ _ _).1] at a1
    rw [(d_act _ _ _ _).2] at a2
    refine a2 ?_
    rw [eL_vecMul_eq_last_row, dotProduct, Fin.sum_univ_castSucc]
    simp only [eL_castSucc, eL_last, zero_mul, Finset.sum_const_zero, zero_add, one_mul, rv]
    rw [k fun hd => a1 ?_, map_zero]
    have e3 : eL K _ ⬝ᵥ a.val *ᵥ eL K _ = 0 := by by_contra hn; exact e1 (if_neg (hd ▸ hn))
    have u1 : eL _ _ ᵥ* ((jG n₁.1.1)⁻¹).val = _ := lastBasis_vecMul_unipotent (uni_inv (uV n₁))
    have u2 : eL _ _ ᵥ* ((jG n₂.1.1)⁻¹).val = _ := lastBasis_vecMul_unipotent (uni_inv (uV n₂))
    simp only [adelicVector_lastBasis_vecMul, map_mul jG, map_inv jG, toAdelicGL_inverseTranspose, Units.val_mul, ← mulVec_mulVec, tr_val, mulVec_transpose, vecMul_vecMul,
      Units.mul_inv, vecMul_one, u2]
    rw [dotProduct_mulVec, u1, eL_dotProduct_mulVec_eL]
    rw [eL_dotProduct_mulVec_eL] at e3
    exact (congrArg (φK K) e3).trans (map_zero _)
  show _ * NN (ph θ Φ z c d) = 0
  simp only [NN, this, tsum_zero, zero_mul, integral_zero, mul_zero]
theorem em_rat (δ : GL (Fin j) K) : em j.le_succ (rationalToAdelicGL₄ K _ δ) = rationalToAdelicGL₄ K _ (PP δ 0 1) :=
  isClosedEmbedding_jG.injective (by rw [toAdelicGL_embed, jG_ratG_PP, RankinSelbergTheory.rationalVector_zero₂, adelicUnit_one])
theorem continuous_embed_succ : Continuous (em j.le_succ : G K j → _) := isClosedEmbedding_jG.isInducing.continuous_iff.2 (by
  have a := Units.continuous_val.comp (isClosedEmbedding_jG (K := K) (ι := Fin j)).continuous
  have b := Units.continuous_coe_inv.comp (isClosedEmbedding_jG (K := K) (ι := Fin j)).continuous
  refine Continuous.congr (f := fun g => PP (jG g) 0 1) ?_ fun g => (toAdelicGL_embed g).symm
  exact Units.continuous_iff.2 ⟨continuous_bm a continuous_const continuous_const,
    continuous_bm b (by exact ((b.matrix_mulVec continuous_const).const_smul ((1 : (AdeleRingProduct K)ˣ)⁻¹).val).neg) continuous_const⟩)
def uu (β : Fin j → K) : RankinSelbergTheory.ΓR K (j + 1) 0 := (⟨rationalToAdelicGL₄ K _ (PP 1 β 1), _, uni_iff.1 ((uniT_PP_iff _).2 uni_one), rfl⟩ : RankinSelbergTheory.ΓR K (j + 1) 0)⁻¹
theorem em_mem (γ : RankinSelbergTheory.ΓR K j 0) : em j.le_succ γ.1 ∈ RankinSelbergTheory.ΓR K (j + 1) 0 :=
  let ⟨δ, a, e⟩ := γ.2; ⟨_, uni_iff.1 ((uniT_PP_iff 0).2 (uni_iff.2 a)), by rw [← e, em_rat]⟩
theorem unipotent_inv_mul_embed_bijective : Function.Bijective fun p : (Fin j → K) × RankinSelbergTheory.ΓR K j 0 => (uu p.1)⁻¹ * ⟨_, em_mem p.2⟩ := by
  have k : ∀ (β) (δ : GL (Fin j) K), rationalToAdelicGL₄ K _ (PP 1 β 1) * em j.le_succ (rationalToAdelicGL₄ K _ δ) = rationalToAdelicGL₄ K _ (PP δ β 1) := fun β δ => by
    rw [em_rat, ← map_mul, parabolicElement_mul₂]; simp
  constructor
  · rintro ⟨β, _, δ, a, rfl⟩ ⟨β', _, δ', a', rfl⟩ e
    have := (k β δ).symm.trans ((congrArg Subtype.val e).trans (k β' δ'))
    have := congrArg jG this
    rw [jG_ratG_PP, jG_ratG_PP] at this
    obtain ⟨e1, e2, -⟩ := parabolicElement_inj this
    exact Prod.ext (RankinSelbergTheory.rationalVector_injective₃ e2) (Subtype.ext (isClosedEmbedding_jG.injective e1))
  · rintro ⟨_, n, a, rfl⟩
    have u := uni_iff.2 a
    obtain ⟨n', x, rfl⟩ : ∃ n' x, PP n' x 1 = n := ⟨_, _, PP_ul_eq_self u⟩
    refine ⟨(x, ⟨rationalToAdelicGL₄ K _ n', n', uni_iff.1 ((uniT_PP_iff _).1 u), rfl⟩), Subtype.ext ?_⟩
    simp only [uu, inv_inv, Subgroup.coe_mul, k]
theorem integral_tsum_unfold_succ {μ' : Measure (G K (j + 1))} {μ : Measure (G K j)} {ν D' D} [μ'.IsHaarMeasure] [μ.IsHaarMeasure] (hS : Sec μ' μ ν)
    (h' : IsRationalFundamentalDomain 0 μ' D') (h : IsRationalFundamentalDomain 0 μ D) {t : G K (j + 1) → GL (Fin j) K → ℂ} (tc : ∀ c, Continuous fun z => t z c)
    (t1 : ∀ z n c, UniT n → t z (n * c) = t z c) (t2 : ∀ z n c, UniT n → t (em j.le_succ (rationalToAdelicGL₄ K _ n) * z) c = t z (c * (tr n)⁻¹))
    (fin : ∫⁻ z in D', ∑' x : (Fin j → K) × AuxiliarySpace₂ K j, ‖t ((uu x.1).1 * z) x.2.out‖ₑ ∂μ' ≠ ∞) :
    ∫ z in D', ∑' x : (Fin j → K) × AuxiliarySpace₂ K j, t ((uu x.1).1 * z) x.2.out ∂μ' =
      ∫ h in D, ∑' q : AuxiliarySpace₂ K j, ∫ s, t (em j.le_succ h * s) q.out ∂ν ∂μ := by
  have := hS.1
  have := sfG μ
  have mπ : Measurable fun p : G K j × G K (j + 1) => em j.le_succ p.1 * p.2 :=
    ((continuous_embed_succ.comp continuous_fst).mul continuous_snd).measurable
  have hπ : MeasurePreserving (fun p : G K j × G K (j + 1) => em j.le_succ p.1 * p.2) (μ.prod ν) μ' :=
    ⟨mπ, Measure.ext_of_lintegral _ fun f hf => by
      rw [lintegral_map hf mπ, hS.2 f hf]; exact lintegral_prod _ (hf.comp mπ).aemeasurable⟩
  obtain ⟨E, nE, hE, l1, l2⟩ := fdu h' h hπ (em j.le_succ) (fun γ a s => by rw [map_mul, mul_assoc]) uu em_mem unipotent_inv_mul_embed_bijective (map_one _)
  have mF : Measurable fun z => ∑' q : AuxiliarySpace₂ K j, t z q.out := meas_tsum fun q => (tc _).measurable
  have mG : Measurable fun z => ∑' q : AuxiliarySpace₂ K j, ‖t z q.out‖ₑ := Measurable.tsum fun q => (tc _).measurable.enorm
  have iF := l2 _ mF (by
    rintro _ ⟨δ, a, rfl⟩ z
    simp only [t2 _ _ _ (uni_iff.2 a)]; exact q_sum (t1 z) _)
  have iG := l1 _ mG (by
    rintro _ ⟨δ, a, rfl⟩ z
    simp only [t2 _ _ _ (uni_iff.2 a)]; exact q_sum (f := fun c => ‖t z c‖ₑ) (fun n a u => by rw [t1 z n a u]) _)
  have m := fun β : Fin j → K => measurable_const_mul (uu β).1
  have fG : ∫⁻ z in E, ∑' q : AuxiliarySpace₂ K j, ‖t z q.out‖ₑ ∂μ' ≠ ∞ := by
    rw [hE, lintegral_sum_measure]
    simp only [lintegral_map mG (m _)]
    rw [← lintegral_tsum (f := fun β z => ∑' q : AuxiliarySpace₂ K j, ‖t ((uu β).1 * z) q.out‖ₑ) fun β => (mG.comp (m β)).aemeasurable]
    simpa only [ENNReal.tsum_prod'] using fin
  have iE : Integrable (fun z => ∑' q : AuxiliarySpace₂ K j, t z q.out) (μ'.restrict E) :=
    ⟨mF.aestronglyMeasurable, (lintegral_mono fun z => enorm_tsum_le_tsum_enorm).trans_lt fG.lt_top⟩
  rw [iG] at fG
  have iP : Integrable (fun p : G K j × G K (j + 1) => ∑' q : AuxiliarySpace₂ K j, t (em j.le_succ p.1 * p.2) q.out) ((μ.restrict D).prod ν) :=
    ⟨(mF.comp mπ).aestronglyMeasurable, (lintegral_mono fun z => enorm_tsum_le_tsum_enorm).trans_lt fG.lt_top⟩
  rw [out (f := fun (x : (Fin j → K) × AuxiliarySpace₂ K j) z => t ((uu x.1).1 * z) x.2.out) (fun x => (tc _).measurable.comp (m _)) fin]
  rw [hE] at iE iF
  rw [integral_sum_measure iE, integral_prod _ iP] at iF
  simp only [integral_map (m _).aemeasurable mF.aestronglyMeasurable] at iF
  refine iF.trans (integral_congr_ae ?_)
  replace fG := (lintegral_prod _ (mG.comp mπ).aemeasurable).symm.trans_ne fG
  refine (ae_lt_top (mG.comp mπ).lintegral_prod_right' fG).mono fun a ha => ?_
  have c : ∀ q : AuxiliarySpace₂ K j, Measurable fun s => t (em j.le_succ a * s) q.out := fun q => ((tc q.out).comp (continuous_const_mul (em j.le_succ a))).measurable
  refine integral_tsum (fun q => (c q).aestronglyMeasurable) ?_
  rw [← lintegral_tsum fun q => (c q).enorm.aemeasurable]
  exact ha.ne
end CyclicBaseChange.E.GeometricSideTranspose
namespace CyclicBaseChange.E
open GeometricSideTranspose AutomorphicRepresentationsGL
open RankinSelbergTheory (em)
theorem sumT_recursion (hL : SchwartzBruhatCalculus) (hI : SumTAbsolutelyConvergent) (hT : TIb) : SumTRecursion := by
  intro K _ _ j C μ' μ ν D' D θ Φ Φd h1 h2 hS h' h hθ hΦ hN hD
  obtain ⟨L, L0, hB⟩ := ((hL.1 K _).1 Φ).1 hΦ
  obtain ⟨m, N, B, hb⟩ := hI K (j + 1) μ' D' L h1 h' L0
  obtain ⟨M, hM⟩ := hB m N
  have ct := ((hL.1 K _).2.1 _ _ _ _ _ L0 hM).1
  obtain ⟨c1, -, c3, c4, -⟩ := hT K (j + 1) C θ Φ hθ hΦ
  have fin : ∫⁻ z in D', ∑' p : AuxiliarySpace₂ K (j + 1) × K, ‖TId C θ Φ p.2 z p.1.out‖ₑ ∂μ' ≠ ∞ := by
    simp only [ENNReal.tsum_prod']
    exact ((hb C θ M Φ hθ hM).trans_lt ENNReal.ofReal_lt_top).ne
  have e : ∀ x z, TId C θ Φ (io x).2 z (io x).1.out = TId C θ Φ x.1.1 ((uu x.2.1).1 * z) (PP x.2.2.out 0 x.1.2) := fun x z => by
    obtain ⟨n, u, k⟩ := q_out (PP x.2.2.out 0 x.1.2 * tr (PP 1 x.2.1 1))
    rw [io, k, (c4 _ _ _ _ u).1, ← (c4 _ ((uu x.2.1).1 * z) (PP x.2.2.out 0 x.1.2) _ ((uniT_PP_iff x.2.1).2 uni_one)).2]
    congr 1
    simp only [uu, Subgroup.coe_inv, mul_inv_cancel_left]
  have su : ∀ z, Function.support (fun p : AuxiliarySpace₂ K (j + 1) × K => TId C θ Φ p.2 z p.1.out) ⊆ Set.range io := fun z p hp =>
    exists_io_eq_of_ne_zero _ _ (vanish hN _ _ _ _ _ hp).1 (vanish hN _ _ _ _ _ hp).2
  have fin2 : ∫⁻ z in D', ∑' x : (Kˣ × Kˣ) × (Fin j → K) × AuxiliarySpace₂ K j,
      ‖TId C θ Φ x.1.1 ((uu x.2.1).1 * z) (PP x.2.2.out 0 x.1.2)‖ₑ ∂μ' ≠ ∞ := by
    simp only [← e]
    exact ne_top_of_le_ne_top fin (lintegral_mono fun z => ENNReal.tsum_comp_le_tsum_of_injective cosetInclusion_injective
      fun p => ‖TId C θ Φ p.2 z p.1.out‖ₑ)
  have := hS.1
  calc _ = ∫ z in D', ∑' p : AuxiliarySpace₂ K (j + 1) × K, TId C θ Φ p.2 z p.1.out ∂μ' := by
        rw [two (f := fun (p : AuxiliarySpace₂ K (j + 1) × K) z => TId C θ Φ p.2 z p.1.out) (fun p => (c1 _ _).measurable) fin]; simp only [(c3 _ _).tsum_eq, TT]
    _ = ∫ z in D', ∑' x : (Kˣ × Kˣ) × (Fin j → K) × AuxiliarySpace₂ K j, TId C θ Φ x.1.1 ((uu x.2.1).1 * z) (PP x.2.2.out 0 x.1.2) ∂μ' := by
        simp only [← e]
        exact integral_congr_ae (.of_forall fun z => (cosetInclusion_injective.tsum_eq (su z)).symm)
    _ = _ := ?_
  rw [out (f := fun (x : (Kˣ × Kˣ) × (Fin j → K) × AuxiliarySpace₂ K j) z => TId C θ Φ x.1.1 ((uu x.2.1).1 * z) (PP x.2.2.out 0 x.1.2))
    (fun x => (c1 _ _).measurable.comp (measurable_const_mul _)) fin2]
  refine tsum_congr fun d => ?_
  rw [integral_tsum_unfold_succ hS h' h (t := fun z c => TId C θ Φ d.1 z (PP c 0 d.2)) (fun c => c1 _ _) (fun z n c u => ?_) (fun z n c u => ?_)
    (ne_top_of_le_ne_top fin2 (lintegral_mono fun z => ?_))]
  · simp only [sTI C _ _ _ _ ct hθ (hD d), tsum_mul_left, integral_const_mul, TT]
  · rw [← (c4 _ _ (PP c 0 d.2) _ ((uniT_PP_iff 0).2 u)).1, parabolicElement_mul₂]; simp
  · rw [em_rat, ← (c4 _ z (PP (c * (tr n)⁻¹) 0 d.2) _ ((uniT_PP_iff 0).2 u)).2]
    congr 1
    show _ = _ * tr _
    rw [transpose_leviElement, parabolicElement_mul₂]; simp
  · exact ENNReal.tsum_comp_le_tsum_of_injective (Prod.mk_right_injective d) fun x : (Kˣ × Kˣ) × (Fin j → K) × AuxiliarySpace₂ K j =>
      ‖TId C θ Φ x.1.1 ((uu x.2.1).1 * z) (PP x.2.2.out 0 x.1.2)‖ₑ
end CyclicBaseChange.E
end
end
