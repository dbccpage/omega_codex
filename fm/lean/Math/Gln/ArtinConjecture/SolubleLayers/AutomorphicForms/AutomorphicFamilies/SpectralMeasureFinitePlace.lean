import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.MeasureRelations
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.GenericComponents
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.CollectedStatements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.DiagonalExistence
import Gln.ArtinConjecture.GaloisFields.Analysis.SpectralTheorem.Main
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
namespace ArtinSoluble.X.Fr.FinitePlaceSpectralMeasure
open A12.P3 A12.P3.SmoothApproximation SpectralMeasureRelation
open scoped ArtinSoluble.X.A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace Classical
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} {w w' β β' : RamanujanSelberg.G k r → ℂ} {v : RamanujanSelberg.Pl k} {j L : ℕ} {B : ℝ}

theorem sum_ind {ι M : Type} [AddCommGroup M] [Module ℂ M] (P : M → Prop) (lin : ∀ (a : ℂ) {x y}, P x → P y → P (a • x + y)) {x} (h : P x) (s : Finset ι) (c : ι → ℂ)
    {f : ι → M} (H : ∀ i, P (f i)) : P (∑ i ∈ s, c i • f i) := by
  induction s using Finset.induction with
  | empty => simpa using lin (-1) h h
  | insert i s n ih => rw [Finset.sum_insert n]; exact lin _ (H i) ih

def EventuallyOfLevel (w : RamanujanSelberg.G k r → ℂ) : Prop := ∀ᶠ n : ℕ in atTop, ArtinGalois.AdelicMeasuresSpectralDensities.Lev n.factorial w

theorem val_le (L0 : 0 < L) {n} (l : L ≤ n) : Valued.v (n.factorial : v.adicCompletion k) ≤ Valued.v (L : v.adicCompletion k) := by
  obtain ⟨m, e⟩ := Nat.dvd_factorial L0 l
  rw [e, Nat.cast_mul, map_mul]; exact mul_le_of_le_one_right' (natCast_mem (v.adicCompletionIntegers k) m)

theorem EventuallyOfLevel.of (L0 : 0 < L) (h : ArtinGalois.AdelicMeasuresSpectralDensities.Lev L w) : EventuallyOfLevel w :=
  eventually_atTop.2 ⟨L, fun _ l u a b => h u a fun v => ⟨(b v).1, fun i j => ((b v).2 i j).trans (val_le L0 l)⟩⟩

theorem EventuallyOfLevel.map (h : EventuallyOfLevel w) (h' : EventuallyOfLevel w') (f : ℂ → ℂ → ℂ) : EventuallyOfLevel fun g => f (w g) (w' g) :=
  (h.and h').mono fun _ h u a b g => congrArg₂ f (h.1 u a b g) (h.2 u a b g)

theorem cont_jFin : Continuous fun x : GL (Fin r) (v.adicCompletion k) => RamanujanSelberg.finitePlaceEmbedding v x := by
  have this (ι : v.adicCompletion k →ₙ+* RamanujanSelberg.Ad k) (c : Continuous ι) : Continuous (RamanujanSelberg.emb (n := r) ι) :=
    Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map c))
  let f (x : v.adicCompletion k) : RestrictedProduct (fun u : RamanujanSelberg.Pl k => u.adicCompletion k) (fun u => u.adicCompletionIntegers k) (𝓟 {v}ᶜ) :=
    ⟨Pi.single v x, fun u (n : u ≠ v) => by simp [n]⟩
  have c : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_single (A := fun u : RamanujanSelberg.Pl k => u.adicCompletion k) v)
  exact this _ (continuous_const.prodMk ((RestrictedProduct.continuous_inclusion (le_principal_iff.2 (Set.finite_singleton v).compl_mem_cofinite)).comp c))

theorem EventuallyOfLevel.near (h : EventuallyOfLevel w) : ∀ᶠ x in 𝓝 1, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g := by
  obtain ⟨n, h⟩ := h.exists
  filter_upwards [(cont_jFin.tendsto' 1 1 (map_one _)).eventually ((Bump.isOpen_KL (r := r) {v} n.factorial_pos).eventually_mem (Subgroup.one_mem _))] with x m
  refine h _ (fun i j => by rw [← Bump.inf_apply, Bump.inf_jFin]; rfl) fun u => ⟨m.1 u, ?_⟩
  by_cases e : u = v
  exacts [m.2 u (Finset.mem_singleton.2 e), by simp [Bump.cpt_jFin_ne e]]

theorem EventuallyOfLevel.right (h : EventuallyOfLevel w) (y) : EventuallyOfLevel fun g => w (g * RamanujanSelberg.finitePlaceEmbedding v y) := by
  have c : Continuous fun g : RamanujanSelberg.G k r => cpt v g :=
    .units_map _ (continuous_id.matrix_map ((RestrictedProduct.continuous_eval v).comp continuous_snd))
  have c : Continuous fun u : RamanujanSelberg.G k r => y⁻¹ * (cpt v u * y * (cpt v u)⁻¹) := continuous_const.mul ((c.mul continuous_const).mul c.inv)
  obtain ⟨L, L0, ε, ε0, H⟩ := Bump.exists_small {v} ((c.tendsto' 1 1 (by simp)).eventually h.near)
  filter_upwards [h, eventually_ge_atTop L] with n h l u a b g
  have ar : Bump.ar u = 1 := by
    rw [← map_one Bump.ar]; ext; rw [Bump.ar_apply_eq_toC, Bump.ar_apply_eq_toC, map_one, show Bump.inf u = 1 from Units.ext (Matrix.ext a)]
  have := H u ⟨fun v => (b v).1, fun v _ i j => ((b v).2 i j).trans (val_le L0 l)⟩ (by
    simpa only [Bump.pr, inv_one, map_one, ar, MonoidHom.mem_ker.1 (Bump.ar.ker.inv_mem ar), Metric.ball, Set.mem_setOf, PseudoMetricSpace.dist_self]) (g * RamanujanSelberg.finitePlaceEmbedding v y)
  rw [Bump.cpt_cut, if_pos (by simp), mul_assoc, ← map_mul, mul_inv_cancel_left, ← h u a b, mul_assoc, jFin_mul] at this
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using this

theorem hasDeriv_rightTranslate {a} (h : HasLieDerivative a w w') (y) : HasLieDerivative a (fun g => w (g * RamanujanSelberg.finitePlaceEmbedding v y)) fun g => w' (g * RamanujanSelberg.finitePlaceEmbedding v y) := fun g => by
  have e (t) : RamanujanSelberg.finitePlaceEmbedding v y * flow a t = flow a t * RamanujanSelberg.finitePlaceEmbedding v y := by rw [jFin_mul, archimedean_jC _ _ v, inv_one, one_mul, mul_one]
  simpa only [mul_assoc, e] using h (g * RamanujanSelberg.finitePlaceEmbedding v y)

theorem smooth_map_of_hasD (T : (RamanujanSelberg.G k r → ℂ) → (RamanujanSelberg.G k r → ℂ) → RamanujanSelberg.G k r → ℂ) (c : ∀ {f g}, Continuous f → Continuous g → Continuous (T f g))
    (d : ∀ {a f f' g g'}, HasLieDerivative a f f' → HasLieDerivative a g g' → HasLieDerivative a (T f g) (T f' g')) (h : IsSmoothAtInfinity₃ w) (h' : IsSmoothAtInfinity₃ w') : IsSmoothAtInfinity₃ (T w w') := by
  have d (l a) : HasLieDerivative a (T (der l w) (der l w')) (T (der (a :: l) w) (der (a :: l) w')) :=
    d (fun g => ((h l).2 a g).hasDerivAt) fun g => ((h' l).2 a g).hasDerivAt
  have e (l) : der l (T w w') = T (der l w) (der l w') := by
    induction l with
    | nil => rfl
    | cons a l ih => exact (congrArg (dr a) ih).trans (d l a).eq
  intro l
  rw [e]; exact ⟨c (h l).1 (h' l).1, fun a g => (d l a g).differentiableAt⟩

structure Sm (Sg : Finset (RamanujanSelberg.Pl k)) (β : RamanujanSelberg.G k r → ℂ) : Prop where
  smooth₄ : IsSmoothAtInfinity₃ β
  lv : EventuallyOfLevel β
  cs : HasCompactSupport β
  supp : ∀ v ∉ Sg, ∀ g, β g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r
  sph : ∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, β (g * RamanujanSelberg.finitePlaceEmbedding v x) = β g

theorem testFunction_iff_smooth : IsAdelicTestFunction₂ Sg β ↔ Sm Sg β ∧ Sm Sg fun g => β g⁻¹ := by
  refine ⟨fun ⟨a, b, c, ⟨L, L0, l⟩, h⟩ => ⟨⟨a, .of L0 l.1, c, fun v n => (h v n).1, fun v n => (h v n).2⟩, b, .of L0 l.2, c.comp_homeomorph (.inv _),
    fun v n g z => by simpa only [map_inv, inv_mem_iff] using (h v n).1 _ z, fun v n x m g => ?_⟩,
    fun ⟨a, b⟩ => ⟨a.smooth₄, b.smooth₄, a.cs, (a.lv.and b.lv).exists.elim fun n h => ⟨_, n.factorial_pos, h⟩, fun v n => ⟨a.supp v n, a.sph v n⟩⟩⟩
  rw [mul_inv_rev, ← map_inv]
  by_cases z : cpt v g⁻¹ ∈ RamanujanSelberg.KO v r
  · rw [jFin_mul, (h v n).2 _ (mul_mem (mul_mem (inv_mem z) (inv_mem m)) z)]
  rw [not_imp_comm.1 ((h v n).1 _) z]
  exact not_imp_comm.1 ((h v n).1 _) (by rwa [map_mul, Bump.cpt_jFin, mul_mem_cancel_left (inv_mem m)])

theorem Sm.map (h : Sm Sg β) (h' : Sm Sg β') (f : ℂ × ℂ →L[ℝ] ℂ) : Sm Sg fun g => f (β g, β' g) :=
  ⟨smooth_map_of_hasD (fun a b g => f (a g, b g)) (fun a b => f.continuous.comp (a.prodMk b)) (fun a b g => f.hasFDerivAt.comp_hasDerivAt _ ((a g).prodMk (b g))) h.smooth₄ h'.smooth₄,
    h.lv.map h'.lv fun a b => f (a, b), h.cs.comp₂_left (m := fun a b => f (a, b)) h'.cs f.map_zero,
    fun v n g => not_imp_comm.1 fun z => by rw [not_imp_comm.1 (h.supp v n g) z, not_imp_comm.1 (h'.supp v n g) z]; exact f.map_zero,
    fun v n x m g => by rw [h.sph v n x m, h'.sph v n x m]⟩

theorem test_lin (a : ℂ) (h : IsAdelicTestFunction₂ Sg β) (h' : IsAdelicTestFunction₂ Sg β') : IsAdelicTestFunction₂ Sg (a • β + β') := by
  rw [testFunction_iff_smooth] at *; exact ⟨h.1.map h'.1 (a • .fst ℝ ℂ ℂ + .snd ℝ ℂ ℂ), h.2.map h'.2 (a • .fst ℝ ℂ ℂ + .snd ℝ ℂ ℂ)⟩

theorem test_adj (h : IsAdelicTestFunction₂ Sg β) : IsAdelicTestFunction₂ Sg fun g => star (β g⁻¹) := by
  simp only [testFunction_iff_smooth, inv_inv] at *
  exact ⟨h.2.map h.2 (Complex.conjCLE.toContinuousLinearMap ∘L .fst ℝ ℂ ℂ), h.1.map h.1 (Complex.conjCLE.toContinuousLinearMap ∘L .fst ℝ ℂ ℂ)⟩

theorem norm_right (h : Z.L2 Sg w) (a) : eLpNorm (fun g => w (g * a)) 2 (Z.μ.restrict Z.D) = eLpNorm w 2 (Z.μ.restrict Z.D) :=
  have := (zUni_holds k r Z).1; eLpNorm_mul Z.fd h.2.1 a

theorem sobolev_mul_right (h : Z.L2 Sg w) (s : Z.Sob j B w) (y) : Z.Sob j B fun g => w (g * RamanujanSelberg.finitePlaceEmbedding v y) := by
  induction j generalizing w with
  | zero => exact sobolev_zero_iff.2 ((continuous_eLpNorm_le_of_sobolev s).imp (·.comp (continuous_mul_const _)) (norm_right h _).trans_le)
  | succ j ih =>
    exact sobolev_succ ((continuous_eLpNorm_le_of_sobolev s).imp (·.comp (continuous_mul_const _)) (norm_right h _).trans_le) fun a =>
      ⟨_, hasDeriv_rightTranslate (hasD_and_sobolev_dr s a).1 y, ih (l2_lieDerivative h s a) (hasD_and_sobolev_dr s a).2⟩

variable {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → GL (Fin r) (v.adicCompletion k))

def rt (w : RamanujanSelberg.G k r → ℂ) : RamanujanSelberg.G k r → ℂ := ∑ i ∈ s, c i • fun g => w (g * RamanujanSelberg.finitePlaceEmbedding v (y i))
def lt (β : RamanujanSelberg.G k r → ℂ) : RamanujanSelberg.G k r → ℂ := ∑ i ∈ s, c i • fun g => β ((RamanujanSelberg.finitePlaceEmbedding v (y i))⁻¹ * g)

theorem rightTranslateSum_eq : rt s c y w = fun g => ∑ i ∈ s, c i * w (g * RamanujanSelberg.finitePlaceEmbedding v (y i)) := funext fun _ => Finset.sum_apply ..

theorem R_sum {β : ι → RamanujanSelberg.G k r → ℂ} (t : ∀ i, IsAdelicTestFunction₂ Sg (β i)) (cw : Continuous w) : Z.R (∑ i ∈ s, c i • β i) w = ∑ i ∈ s, c i • Z.R (β i) w := by
  ext g
  simp only [Fix.R, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, ← integral_const_mul]
  exact integral_finset_sum _ fun i _ => (int_R (t i) cw g).const_mul _

theorem eLpNorm_rightTranslateSum_sub_le (h : Z.L2 Sg w) (h' : Z.L2 Sg w') :
    eLpNorm (rt s c y w - rt s c y w') 2 (Z.μ.restrict Z.D) ≤ (∑ i ∈ s, ‖c i‖₊ : NNReal) * eLpNorm (w - w') 2 (Z.μ.restrict Z.D) := by
  have h := l2_lin (-1) h' h
  rw [neg_one_smul, neg_add_eq_sub] at h
  rw [show rt s c y w - rt s c y w' = rt s c y (w - w') by ext; simp only [rightTranslateSum_eq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib], rt]
  refine (CompatibilityTheory.MeasureTheory.eLpNorm_sum_le (fun i _ => by exact ((h.1.comp (continuous_mul_const _)).const_smul (c i)).aestronglyMeasurable) one_le_two).trans_eq ?_
  simp only [eLpNorm_const_smul, norm_right h, ENNReal.coe_finset_sum, Finset.sum_mul, enorm_eq_nnnorm]

variable (hv : v ∈ Sg)
include hv

theorem cpt_off {u} (n : u ∉ Sg) (y : GL (Fin r) _) : cpt u (RamanujanSelberg.finitePlaceEmbedding v y) = 1 := Bump.cpt_jFin_ne (ne_of_mem_of_not_mem hv n).symm _

theorem swap {u} (n : u ∉ Sg) (g : RamanujanSelberg.G k r) (x y) : g * RamanujanSelberg.finitePlaceEmbedding u x * RamanujanSelberg.finitePlaceEmbedding v y = g * RamanujanSelberg.finitePlaceEmbedding v y * RamanujanSelberg.finitePlaceEmbedding u x := by
  rw [mul_assoc, jFin_mul, cpt_off hv n, inv_one, one_mul, mul_one, mul_assoc]

theorem test_left (h : IsAdelicTestFunction₂ Sg β) (y) : IsAdelicTestFunction₂ Sg fun g => β ((RamanujanSelberg.finitePlaceEmbedding v y)⁻¹ * g) := by
  obtain ⟨a, b⟩ := testFunction_iff_smooth.1 h
  simp only [testFunction_iff_smooth, ← mul_inv_rev]
  refine ⟨⟨smooth_map_of_hasD (fun f _ g => f ((RamanujanSelberg.finitePlaceEmbedding v y)⁻¹ * g)) (fun c _ => c.comp (continuous_const_mul _))
      (fun d _ g => by simpa only [mul_assoc] using d ((RamanujanSelberg.finitePlaceEmbedding v y)⁻¹ * g)) a.smooth₄ a.smooth₄,
    a.lv.mono fun _ h u a b g => by simp only [← mul_assoc, h u a b], a.cs.comp_homeomorph (.mulLeft _), fun u n g z => ?_,
    fun u n x m g => by rw [← mul_assoc, a.sph u n x m]⟩,
    smooth_map_of_hasD (fun f _ g => f (g * RamanujanSelberg.finitePlaceEmbedding v y)) (fun c _ => c.comp (continuous_mul_const _)) (fun d _ => hasDeriv_rightTranslate d y) b.smooth₄ b.smooth₄,
    b.lv.right y, b.cs.comp_homeomorph (.mulRight _), fun u n g z => ?_, fun u n x m g => by rw [swap hv n, b.sph u n x m]⟩
  · simpa only [map_mul, map_inv, cpt_off hv n, inv_one, one_mul] using a.supp u n _ z
  · simpa only [map_mul, cpt_off hv n, mul_one] using b.supp u n _ z

theorem test_lt (h : IsAdelicTestFunction₂ Sg β) : IsAdelicTestFunction₂ Sg (lt s c y β) := sum_ind (IsAdelicTestFunction₂ Sg) (fun a _ _ => test_lin a) h _ _ fun _ => test_left hv h _

theorem R_lt (h : IsAdelicTestFunction₂ Sg β) (cw : Continuous w) : Z.R (lt s c y β) w = rt s c y (Z.R β w) :=
  (R_sum s c (fun i => test_left hv h (y i)) cw).trans (Finset.sum_congr rfl fun _ _ => congrArg _ (funext (R_left _)))

theorem inH_rightTranslate (h : Z.InPoincareClosure Sg w) (y) : Z.InPoincareClosure Sg fun g => w (g * RamanujanSelberg.finitePlaceEmbedding v y) := by
  have c := h.1.comp (continuous_mul_const (RamanujanSelberg.finitePlaceEmbedding v y))
  refine ⟨c, fun _ _ => by simp only [mul_assoc, h.2.1], fun u n x m g => by simp only [swap hv n, h.2.2.1 u n x m],
    memLp_iff.2 ((norm_right (l2 h) _).trans_lt (memLp_iff.1 h.2.2.2.1)), fun e e0 => ?_⟩
  obtain ⟨f, c, s, b, l⟩ := h.2.2.2.2 e e0
  have d := l2_lin (-1) (p_l2 Z c s fun u n x m g => (b u n x m g).1) (l2 h)
  rw [neg_one_smul, neg_add_eq_sub] at d
  rw [← norm_right d (RamanujanSelberg.finitePlaceEmbedding v y)] at l
  refine ⟨fun g => f (g * RamanujanSelberg.finitePlaceEmbedding v y), c.comp (continuous_mul_const _), s.comp_homeomorph (.mulRight _), fun u n x m g => ?_, ?_⟩
  · beta_reduce; rw [swap hv n, mul_assoc _ g]; exact b u n x m _
  · simpa only [Pi.sub_def, Fix.P, mul_assoc] using l

omit hv in
theorem exists_mean {H G : Type} [Group H] [Group G] [TopologicalSpace H] [IsTopologicalGroup H] {U : Subgroup H} (cU : IsCompact U.carrier) (j : H →* G)
    (α : G → ℂ) (h : ∀ᶠ x in 𝓝 1, ∀ g, α (g * j x)⁻¹ = α g⁻¹) : ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → H), (∀ i, y i ∈ U) ∧ ∑ i ∈ s, c i = 1 ∧
      ∑ i ∈ s, ‖c i‖₊ = 1 ∧ ∀ u ∈ U, ∀ g, ∑ i ∈ s, c i • α ((j (y i))⁻¹ * (j u * g)) = ∑ i ∈ s, c i • α ((j (y i))⁻¹ * g) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp cU
  let N : Subgroup U := .ofDiv {x | ∀ g, α (g * j x.1)⁻¹ = α g⁻¹} ⟨1, by simp⟩ fun x a y b g => by
    rw [← b, mul_assoc, ← map_mul, ← U.coe_mul, inv_mul_cancel_right, a]
  have := N.quotient_finite_of_isOpen (N.isOpen_of_mem_nhds ((continuous_subtype_val.tendsto (1 : U)).eventually h))
  have := Fintype.ofFinite (U ⧸ N)
  refine ⟨U ⧸ N, .univ, fun _ => (Fintype.card (U ⧸ N))⁻¹, (·.out.1), (·.out.2), by simp, by simp, fun u m g => ?_⟩
  lift u to U using m
  refine (Fintype.sum_bijective _ (MulAction.bijective u) _ _ fun q => ?_).symm
  congr 1
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul N (u • q.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  simpa [e, mul_assoc] using (b.2 (g⁻¹ * j q.out.1)).symm

theorem exists_avg (r0 : 0 < r) (h : Z.L2 Sg w) {U : Subgroup (GL (Fin r) (v.adicCompletion k))} (cU : IsCompact U.carrier)
    (fix : ∀ x ∈ U, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) {e : ℝ} (e0 : 0 < e) :
    ∃ β, IsAdelicTestFunction₂ Sg β ∧ (∀ u ∈ U, ∀ g, β (RamanujanSelberg.finitePlaceEmbedding v u * g) = β g) ∧ eLpNorm (Z.R β w - w) 2 (Z.μ.restrict Z.D) ≤ .ofReal e := by
  obtain ⟨α, t, l⟩ := (CAppr0_holds k r Z r0 Sg w h).2 e e0
  obtain ⟨ι, s, c, y, m, c1, c2, inv⟩ := exists_mean cU (RamanujanSelberg.finitePlaceEmbedding v) α (testFunction_iff_smooth.1 t).2.lv.near
  refine ⟨lt s c y α, test_lt _ _ _ hv t, by simpa only [lt, Finset.sum_apply, Pi.smul_apply] using inv, ?_⟩
  have := eLpNorm_rightTranslateSum_sub_le s c y (l2_R h t) h
  rw [show rt s c y w = w by simp only [rightTranslateSum_eq, fix _ (m _), ← Finset.sum_mul, c1, one_mul], c2, ENNReal.coe_one, one_mul, ← R_lt _ _ _ hv t h.1] at this
  exact this.trans l

theorem rel (ky : Key) (S2 : BilinearSpectralMeasure) (r0 : 0 < r) (h : Z.L2 Sg w) {κ} (hκ : Z.L2 Sg κ) {U : Subgroup (GL (Fin r) (v.adicCompletion k))} (cU : IsCompact U.carrier)
    (fix : ∀ x ∈ U, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) {n} (s : Fin n → Finset ι) (c : Fin n → ι → ℂ) {F} {m : Fin n → Dat k → ℂ} (b : IsBoundedMeasurable₃ F) (bm : ∀ i, IsBoundedMeasurable₃ (m i))
    (hW : ∀ i, Z.L2 Sg (rt (s i) (c i) y w))
    (H : ∀ x, F x ≠ 0 → ∀ f (τ : ℂ), IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → ∀ β β', IsAdelicTestFunction₂ Sg β → IsAdelicTestFunction₂ Sg β' → (∀ u ∈ U, ∀ g, β' (RamanujanSelberg.finitePlaceEmbedding v u * g) = β' g) →
      Z.R β (∑ i, m i x • rt (s i) (c i) y (Z.R β' f)) = τ • f → τ = 0) : ∑ i, sp Z Sg (fun x => F x * m i x) (rt (s i) (c i) y w) κ = 0 := by
  choose β t inv l using fun t : ℕ => exists_avg hv r0 h cU fix (Nat.one_div_pos_of_nat (n := t))
  have t' (a i) := test_lt (s i) (c i) y hv (t a)
  refine tendsto_nhds_unique (tendsto_finset_sum _ fun i _ => tendsto_sp_of_tendsto_eLpNorm S2 r0 (boundedMeasurable_mul_pointwise b (bm i)) (fun a => l2_R h (t' a i)) (hW i) hκ ?_)
    (tendsto_const_nhds.congr fun a => ?_)
  · have T := ENNReal.Tendsto.const_mul (a := (∑ j ∈ s i, ‖c i j‖₊ : NNReal)) (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (.inr ENNReal.coe_ne_top)
    rw [ENNReal.ofReal_zero, mul_zero] at T
    refine tendsto_nhds_bot_mono' T fun a => ?_
    grw [R_lt _ _ _ hv (t a) h.1, eLpNorm_rightTranslateSum_sub_le _ _ _ (l2_R h (t a)) h, l a]
  choose ν d sp e _ using fun i => exists_spectralMeasure_integral_eq S2 r0 (l2_R h (t' a i)) hκ
  simp only [e _ (boundedMeasurable_mul_pointwise b (bm _))]
  refine (ky k r Z r0 Sg n m _ F b (fun i => ⟨bm i, t' a i⟩) (fun x z f τ gd eig ne E => ?_) w κ ν d h hκ sp).symm
  have cf : Continuous f := (gd.1 []).1
  rw [← R_sum _ _ (fun i => test_adj (t' a i)) (sum_ind Continuous (fun a _ _ c => (c.const_smul a).add) cf _ _ fun i =>
    r_cont (β := lt (s i) (c i) y (β a)) ((t' a i).1 []).1 (t' a i).2.2.1 cf)] at E
  simp only [R_lt _ _ _ hv (t a) cf] at E
  exact H x z f τ gd eig ne _ _ (sum_ind (IsAdelicTestFunction₂ Sg) (fun a _ _ => test_lin a) (t a) _ _ fun i => test_adj (t' a i)) (t a) (inv a) E

omit hv in
theorem merge {n} (m : Fin n → ℂ) (s : Fin n → Finset ι) (c : Fin n → ι → ℂ) : ∃ (t : Finset ι) (d : ι → ℂ),
    ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (f : ι → M), ∑ g ∈ t, d g • f g = ∑ i, m i • ∑ g ∈ s i, c i g • f g := by
  let d : ι →₀ ℂ := ∑ i, m i • ∑ g ∈ s i, Finsupp.single g (c i g)
  exact ⟨d.support, d, fun f => show Finsupp.linearCombination ℂ f d = _ by simp [d]⟩

end FinitePlaceSpectralMeasure
open FinitePlaceSpectralMeasure SpectralMeasureRelation A12.P3.SmoothApproximation

theorem secondSpectralMeasureComparison_holds : ArtinGalois.BaseChangeLemmaOfInputs.SecondSpectralMeasureComparison := fun tr ky af XM S2 _ _ S3 SA ar ε rec hL k _ _ r Z r0 => by
  obtain ⟨j, H⟩ := exists_tendsto S2 r0 (ArtinGaloisProofs.HeckeSpectralMeasurePair.spectralMeasureExists_holds ArtinGalois.BaseChangeLemmaOfInputs.nSpecThm_holds) XM S3 SA Z
  refine ⟨j, fun Sg w L B v U n m s c ν d un h L0 lv sob hv fix oU cU bm Hm sm F mF bF => ?_⟩
  have iH (i) : Z.InPoincareClosure Sg (rt (v := v) (s i) (c i) id w) := sum_ind (Z.InPoincareClosure Sg) (fun a _ _ => inH_smul_add a) h _ _ fun _ => inH_rightTranslate hv h _
  have lv (i) : EventuallyOfLevel (rt (v := v) (s i) (c i) id w) := sum_ind EventuallyOfLevel (fun a _ _ h k => h.map k (a * · + ·)) (.of L0 lv) _ _ fun _ => (EventuallyOfLevel.of L0 lv).right _
  have sob (i) : ∃ B, Z.Sob j B (rt (v := v) (s i) (c i) id w) :=
    sum_ind (∃ B, Z.Sob j B ·) (fun a _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, sobolev_smul_add a h k⟩) ⟨B, sob⟩ _ _ fun _ => ⟨B, sobolev_mul_right (l2 h) sob _⟩
  obtain ⟨L, lv⟩ := (eventually_all.2 lv).exists
  obtain ⟨κ, hκ, T⟩ := H Sg _ un L.factorial_pos
  refine tendsto_nhds_unique (tendsto_finset_sum _ fun i _ => T (iH i) (lv i) (sob i).choose_spec (by rw [rightTranslateSum_eq]; exact sm i) (boundedMeasurable_mul_pointwise ⟨mF, bF⟩ (bm i)))
    (tendsto_const_nhds.congr fun t => .symm ?_)
  simp only [fun i => funext fun x => Set.indicator_mul_left (i := x) (sums r Sg) F (m i)]
  refine rel _ hv ky S2 r0 (l2 h) (hκ t) (U := U) cU fix s c (boundedMeasurable_indicator ⟨mF, bF⟩ (XM k r Sg).1) bm (fun i => l2 (iH i)) fun x z f τ gd eig ne β β' t t' inv E => ?_
  obtain ⟨S, hS⟩ := Set.mem_of_indicator_ne_zero z
  obtain ⟨σ, par, -, ⟨σ', du⟩, -⟩ := (A12.NTrMeas_holds ArtinGalois.CuspFormRankinSelbergHypotheses.all tr ar ε rec hL k r Z r0 Sg v hv).1 S x hS
  obtain ⟨s', c', e⟩ := merge (m · x) s c
  refine af ar ε rec hL k r Z r0 Sg x S f β v U σ σ' s' c' τ gd eig ne hS hv par du t oU cU (fun y h => (e _).trans (Hm S x σ σ' hS par du y h)) β' t' inv
    (.trans (congrArg _ (funext fun g => (e (M := ℂ) _).trans ?_)) E)
  simp only [Finset.sum_apply, Pi.smul_apply, rt]; rfl

end ArtinSoluble.X.Fr
