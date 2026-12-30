import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.EulerProducts
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
open AdelicSymplecticBasics
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} {b0 : ℝ} {sg : ℤ}
theorem wPhi_N {s : ℂ} {f : M.G → GL (Fin n) (Fv F v) → ℂ} (hf : IsSec M P s f)
    (hP : ∀ W ∈ P, ∀ u, UniT u → ∀ a, W (u * a) = (ψ (supA u.val) : ℂ) * W a) (Φ : SchwartzBruhatSpace n v)
    {x : Sp n (Fv F v)} (hx : x ∈ unipotentRadicalSp (wtB n) (Fv F v)) (g) :
    wPhi M Φ f (x * g) = (ψ (genericCharacterArg 2⁻¹ x) : ℂ) * wPhi M Φ f g := by
  obtain ⟨u, b, hu, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 hx
  have e : mS u * nS b * g = M.pr (M.mt u * M.nt b * M.lift g) := by
    simp [M.proj_auxMap_eq, M.proj_unipotentLift, M.proj_lift₂]
  have hd : u.val.det = 1 := hu.det
  have h1 : M.γψ 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [M.γψ_norm 1 one_ne_zero]; exact one_ne_zero)
  have h2 := hP _ (hf.1 (M.lift g)) u hu 1
  rw [mul_one] at h2
  rw [e, weilWhittakerProduct_proj M Φ hf.2.1, hf.2.2.1, genericCharacterArg_siegelLevi_mul_siegelUnipotent _ hu, map_mul, map_mul, Module.End.mul_apply,
    Module.End.mul_apply, M.ω_m, M.ω_n, lastBasisVector_vecMul hu, hd, wPhi, AddChar.map_add_eq_mul]
  simp only [Pi.smul_apply, rt, one_mul, h2, norm_one, Real.one_rpow, Complex.ofReal_one,
    Complex.one_cpow, mul_one, smul_eq_mul, Circle.coe_mul, div_eq_mul_inv]
  field_simp
theorem wPhi_K {f : ℂ → M.G → GL (Fin n) (Fv F v) → ℂ} (ho : OddUnram v ψ) (hs : SphSec M b0 sg f)
    {Φ : SchwartzBruhatSpace n v} (hΦ : Φ.1 = integralVectorIndicator n v) {s : ℂ} (h : b0 + 1 < sg * s.re)
    (hz : ∀ x, f s (M.zz * x) = -f s x) {k} (hk : k ∈ Kv n v) : wPhi M Φ (f s) k = 1 := by
  obtain ⟨h1, -, -, h2⟩ := M.good ho
  obtain ⟨W, hW, -, h3⟩ := hs
  have := weilWhittakerProduct_proj M Φ hz (M.s ⟨k, h1 ▸ hk⟩)
  rw [M.projSection] at this
  rw [this, h2 _ _ hΦ, h3 s h, hW.1, hΦ, mul_one, integralVectorIndicator, if_pos]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  unfold eA; split_ifs <;> simp
theorem wPhi_sph {f : ℂ → M.G → GL (Fin n) (Fv F v) → ℂ} (hf : HolSec M P b0 sg f) (ho : OddUnram v ψ)
    (hs : SphSec M b0 sg f) {Φ : SchwartzBruhatSpace n v} (hΦ : Φ.1 = integralVectorIndicator n v)
    (iw : ∀ g : Sp n (Fv F v), ∃ x ∈ unipotentRadicalSp (wtB n) (Fv F v), ∃ μ, ∃ k ∈ Kv n v, g = x * mS (tμ n v μ) * k)
    {s : ℂ} (h : b0 + 1 < sg * s.re) {k} (hk : k ∈ Kv n v) (g) :
    wPhi M Φ (f s) (g * k) = wPhi M Φ (f s) g := by
  obtain ⟨h1, -, -, h2⟩ := M.good ho
  obtain ⟨W, -, -, h3⟩ := hs
  obtain ⟨x, hx, μ, k', hk', rfl⟩ := iw g
  obtain ⟨u, b, -, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 hx
  have hS := hf.1 s h
  set y := M.mt u * M.nt b * (M.mt (tμ n v μ) * M.nt 0 * M.s ⟨k', h1 ▸ hk'⟩) with hy
  have e : mS u * nS b * mS (tμ n v μ) * k' = M.pr y := by
    simp [hy, M.proj_auxMap_eq, M.proj_unipotentLift, M.projSection, mul_assoc]
  have e2 : f s (y * M.s ⟨k, h1 ▸ hk⟩) = f s y := by
    rw [hy, mul_assoc (M.mt u * M.nt b), mul_assoc (M.mt _ * M.nt 0), ← map_mul, hS.2.2.1, hS.2.2.1,
      hS.2.2.1, hS.2.2.1, h3 s h, h3 s h]
  have := weilWhittakerProduct_proj M Φ hS.2.1 (y * M.s ⟨k, h1 ▸ hk⟩)
  rw [map_mul, M.projSection] at this
  rw [e, this, weilWhittakerProduct_proj M Φ hS.2.1, e2, map_mul, Module.End.mul_apply, h2 _ _ hΦ]
theorem wPhi_level {f : ℂ → M.G → GL (Fin n) (Fv F v) → ℂ} (hf : HolSec M P b0 sg f) (Φ : SchwartzBruhatSpace n v) :
    ∃ U ∈ 𝓝 (1 : Sp n (Fv F v)), ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ g, ∀ k ∈ U,
      wPhi M Φ (f s) (g * k) = wPhi M Φ (f s) g := by
  refine ⟨Subtype.val '' ({k : M.K' | ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ x, f s (x * M.s k) = f s x} ∩
    {k | M.ω (M.s k) Φ = Φ}), IsOpen.mem_nhds (M.K'_open.isOpenMap_subtype_val _
      (hf.2.2.1.inter (M.ω_smooth Φ))) ⟨1, ⟨by simp, by simp⟩, rfl⟩, ?_⟩
  rintro s hs g _ ⟨k, ⟨h1, h2⟩, rfl⟩
  have := weilWhittakerProduct_proj M Φ (hf.1 s hs).2.1 (M.lift g * M.s k)
  rw [map_mul, M.proj_lift₂, M.projSection] at this
  rw [this, map_mul, Module.End.mul_apply, h2, h1 s hs, wPhi]
theorem line_re {ς : ℝ} (h : sg = 1 ∨ sg = -1) (τ : ℝ) :
    (sg : ℝ) * ((sg : ℂ) * ς + τ * Complex.I).re = ς := by
  rcases h with rfl | rfl <;> simp
theorem wPhi_cont {f : ℂ → M.G → GL (Fin n) (Fv F v) → ℂ} (hf : HolSec M P b0 sg f) (Φ : SchwartzBruhatSpace n v)
    {ς : ℝ} (h : sg = 1 ∨ sg = -1) (hς : b0 + 1 < ς) :
    Continuous fun p : ℝ × Sp n (Fv F v) => wPhi M Φ (f (sg * ς + p.1 * Complex.I)) p.2 := by
  obtain ⟨U, hU, h1⟩ := wPhi_level hf Φ
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hl : ∀ τ : ℝ, b0 + 1 < (sg : ℝ) * ((sg : ℂ) * ς + τ * Complex.I).re := fun τ => by
    rwa [line_re h]
  have c1 : Continuous fun q : ℝ × Sp n (Fv F v) => wPhi M Φ (f (sg * ς + q.1 * Complex.I)) p.2 :=
    continuous_const.mul ((hf.2.1 _ _).continuousOn.comp_continuous (by fun_prop) fun q => hl q.1)
  refine c1.continuousAt.congr ?_
  have c2 : Continuous fun q : ℝ × Sp n (Fv F v) => p.2⁻¹ * q.2 := by fun_prop
  filter_upwards [c2.continuousAt (x := p) (by simpa using hU)] with q hq
  rw [← h1 _ (hl q.1) p.2 _ hq, mul_inv_cancel_left]
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {sg : ℤ}
def OneOff (T : Finset (Pf F S0)) (f : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ) : Prop :=
  ∀ v ∉ T, ∀ k ∈ Kv n v.1, f v k = 1
def finprodLocalFunctions (f : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ) (h : FiniteAdelicSymplecticGroup F S0 n) : ℂ := ∏ᶠ v, f v (spMap (finiteAdeleEval v) h)
theorem OneOff.fin {T f} (h : OneOff (F := F) (S0 := S0) (n := n) T f) (x : FiniteAdelicSymplecticGroup F S0 n) :
    (Function.mulSupport fun v => f v (spMap (finiteAdeleEval v) x)).Finite :=
  (T.finite_toSet.union (eventually_spMap_evf_mem_Kv x)).subset fun v hv => by
    by_contra hc
    simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hc
    exact hv (h v hc.1 _ hc.2)
theorem OneOff.eq_prod {T f} (h : OneOff (F := F) (S0 := S0) (n := n) T f) {T' : Finset (Pf F S0)}
    (hT : T ⊆ T') {x : FiniteAdelicSymplecticGroup F S0 n} (hx : ∀ v ∉ T', spMap (finiteAdeleEval v) x ∈ Kv n v.1) :
    finprodLocalFunctions f x = ∏ v ∈ T', f v (spMap (finiteAdeleEval v) x) :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
    by_contra hc
    exact hv (h v (fun h' => hc (hT h')) _ (hx v hc))
theorem OneOff.mul {T T' f g} (h : OneOff (F := F) (S0 := S0) (n := n) T f) (h' : OneOff T' g) :
    OneOff (open Classical in T ∪ T') fun v x => f v x * g v x := fun v hv k hk => by
  simp only [Finset.mem_union, not_or] at hv
  show f v k * g v k = 1
  rw [h v hv.1 k hk, h' v hv.2 k hk, mul_one]
theorem OneOff.fp_mul {T T' f g} (h : OneOff (F := F) (S0 := S0) (n := n) T f) (h' : OneOff T' g) (x) :
    finprodLocalFunctions (fun v x => f v x * g v x) x = finprodLocalFunctions f x * finprodLocalFunctions g x := finprod_mul_distrib (h.fin x) (h'.fin x)
theorem continuous_finprodLocalFunctions_param {X : Type} [TopologicalSpace X] {T : Finset (Pf F S0)}
    {f : X → ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ} (h : ∀ x, OneOff T (f x))
    (hc : ∀ v, Continuous fun p : X × Sp n (Fv F v.1) => f p.1 v p.2) :
    Continuous fun p : X × FiniteAdelicSymplecticGroup F S0 n => finprodLocalFunctions (f p.1) p.2 := by
  classical
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hfin : {v | ¬ spMap (finiteAdeleEval v) p.2 ∈ Kv n v.1}.Finite := eventually_spMap_evf_mem_Kv p.2
  have c1 : Continuous fun q : X × FiniteAdelicSymplecticGroup F S0 n =>
      ∏ v ∈ T ∪ hfin.toFinset, f q.1 v (spMap (finiteAdeleEval v) q.2) := continuous_finset_prod _ fun v _ =>
    (hc v).comp (continuous_fst.prodMk ((spMap_cont (continuous_finiteAdeleEval v)).comp continuous_snd))
  refine c1.continuousAt.congr ?_
  have c2 : Continuous fun q : X × FiniteAdelicSymplecticGroup F S0 n => p.2⁻¹ * q.2 := by fun_prop
  filter_upwards [c2.continuousAt (x := p) (Kf_open.mem_nhds (by simp))] with q hq
  refine ((h _).eq_prod Finset.subset_union_left fun v hv => ?_).symm
  have h1 : spMap (finiteAdeleEval v) p.2 ∈ Kv n v.1 := by
    by_contra hc; exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 hc))
  have := mul_mem h1 (mem_Kf.1 hq v)
  rwa [← spMap_mul, mul_inv_cancel_left] at this
theorem spMap_evf_mem_unipotentRadicalSp {wt} {x : FiniteAdelicSymplecticGroup F S0 n} (hx : x ∈ unipotentRadicalSp wt (Af F S0)) (v) :
    spMap (finiteAdeleEval v) x ∈ unipotentRadicalSp wt (Fv F v.1) := mem_unipotentRadicalSp.2 (radical_iff_forall_finiteAdeleEval.1 (mem_unipotentRadicalSp.1 hx) v)
theorem N_fin (ψ : GlobalAddCharacter F S0) (x : FiniteAdelicSymplecticGroup F S0 n) :
    ψ.N (1, x) = ∏ᶠ v, (ψ.loc v (genericCharacterArg 2⁻¹ (spMap (finiteAdeleEval v) x)) : ℂ) := by simp [GlobalAddCharacter.N]
theorem N_fin_supp (ψ : GlobalAddCharacter F S0) (x : FiniteAdelicSymplecticGroup F S0 n) :
    (Function.mulSupport fun v => (ψ.loc v (genericCharacterArg 2⁻¹ (spMap (finiteAdeleEval v) x)) : ℂ)).Finite := by
  have := ψ.finite_mulSupport_localCharacter (genericCharacterArg (toFiniteAdelesAway F S0 2⁻¹) x)
  simpa only [← genericCharacterArg_spMap, finiteAdeleEval_toFiniteAdelesAway, map_inv₀, map_ofNat] using this
variable {M : Mps ψ n} {P : ∀ v : Pf F S0, Submodule ℂ (GL (Fin n) (Fv F v.1) → ℂ)} {f : LocalSectionFamilies M}
  {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
theorem wF_eq (s : ℂ) : wF M Φ f s = finprodLocalFunctions fun v => wPhi (M v) (Φ v) (f v s) := rfl
theorem wF_good (hf : GlobSec M P b0 sg f) (hΦ : IsPureSchwartzTensor Φ) : ∃ T : Finset (Pf F S0),
    ∀ s : ℂ, b0 + 1 < sg * s.re → OneOff T fun v => wPhi (M v) (Φ v) (f v s) := by
  have h := hf.2.and hΦ
  refine ⟨(show {v | ¬ _}.Finite from h).toFinset, fun s hs v hv k hk => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hv
  exact wPhi_K hv.1.1 hv.1.2 hv.2 hs ((hf.1 v).1.1 s hs).2.1 hk
theorem wF_N (hf : GlobSec M P b0 sg f) (hΦ : IsPureSchwartzTensor Φ) {s : ℂ} (hs : b0 + 1 < sg * s.re)
    {x : FiniteAdelicSymplecticGroup F S0 n} (hx : x ∈ unipotentRadicalSp (wtB n) (Af F S0)) (g) :
    wF M Φ f s (x * g) = ψ.N (1, x) * wF M Φ f s g := by
  obtain ⟨T, hT⟩ := wF_good hf hΦ
  rw [N_fin, wF, wF, ← finprod_mul_distrib (N_fin_supp ψ x) ((hT s hs).fin g)]
  refine finprod_congr fun v => ?_
  rw [spMap_mul, wPhi_N ((hf.1 v).1.1 s hs) (hf.1 v).2 _ (spMap_evf_mem_unipotentRadicalSp hx v)]
theorem wF_level (hf : GlobSec M P b0 sg f) (hΦ : IsPureSchwartzTensor Φ) (iw : ∀ (v : Pl F) (g : Sp n (Fv F v)),
    ∃ x ∈ unipotentRadicalSp (wtB n) (Fv F v), ∃ μ, ∃ k ∈ Kv n v, g = x * mS (tμ n v μ) * k) :
    ∃ lv : Pf F S0 → ℕ, (∀ᶠ v in cofinite, lv v = 0) ∧ ∀ s : ℂ, b0 + 1 < sg * s.re →
      ∀ g, ∀ k ∈ KfG S0 n lv, wF M Φ f s (g * k) = wF M Φ f s g := by
  classical
  have h : ∀ v, ∃ m : ℕ, ((OddUnram v.1 (ψ.loc v) ∧ SphSec (M v) b0 sg (f v)) ∧
      (Φ v).1 = integralVectorIndicator n v.1 → m = 0) ∧ ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ g, ∀ k ∈ Kvc n v.1 m,
      wPhi (M v) (Φ v) (f v s) (g * k) = wPhi (M v) (Φ v) (f v s) g := fun v => by
    by_cases hv : (OddUnram v.1 (ψ.loc v) ∧ SphSec (M v) b0 sg (f v)) ∧ (Φ v).1 = integralVectorIndicator n v.1
    · exact ⟨0, fun _ => rfl, fun s hs g k hk =>
        wPhi_sph (hf.1 v).1 hv.1.1 hv.1.2 hv.2 (iw _) hs (Kvc_le _ hk) g⟩
    · obtain ⟨U, hU, h1⟩ := wPhi_level (hf.1 v).1 (Φ v)
      obtain ⟨m, hm⟩ := exists_Kvc hU
      exact ⟨m, fun h => absurd h hv, fun s hs g k hk => h1 s hs g k (hm k hk)⟩
  choose lv h1 h2 using h
  refine ⟨lv, (hf.2.and hΦ).mono h1, fun s hs g k hk => finprod_congr fun v => ?_⟩
  rw [spMap_mul, h2 v s hs _ _ (hk v)]
theorem wF_cont (hf : GlobSec M P b0 sg f) (hΦ : IsPureSchwartzTensor Φ) {ς : ℝ} (h : sg = 1 ∨ sg = -1)
    (hς : b0 + 1 < ς) :
    Continuous fun p : ℝ × FiniteAdelicSymplecticGroup F S0 n => wF M Φ f (sg * ς + p.1 * Complex.I) p.2 := by
  obtain ⟨T, hT⟩ := wF_good hf hΦ
  exact continuous_finprodLocalFunctions_param (f := fun (τ : ℝ) v => wPhi (M v) (Φ v) (f v (sg * ς + τ * Complex.I)))
    (fun τ => hT _ (by rwa [line_re h])) fun v => wPhi_cont (hf.1 v).1 _ h hς
end SymplecticTransfer.AbstractUnfolding
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem Kf_prod {𝕜 : Type} [RCLike 𝕜] (T : Finset (Pf F S0)) (f : ∀ v : Pf F S0, Sp n (Fv F v.1) → 𝕜)
    (hf : ∀ v, Continuous (f v)) :
    ∫ k : Kf S0 n, ∏ v ∈ T, f v (spMap (finiteAdeleEval v) k.1) ∂normalizedHaar _ Set.univ =
      ∏ v ∈ T, ∫ k : Kv n v.1, f v k.1 ∂normalizedHaar _ Set.univ := by
  classical
  let p : Kf S0 n →* ((v : T) → Kv n v.1.1) :=
    { toFun := fun k v => KfEquiv S0 n k v.1, map_one' := by ext; simp, map_mul' := fun a b => by ext; simp }
  have hp : Continuous p := continuous_pi fun v => (continuous_apply v.1).comp (KfEquiv S0 n).continuous
  have hs : Function.Surjective p := fun x =>
    ⟨(KfEquiv S0 n).symm fun v => if h : v ∈ T then x ⟨v, h⟩ else 1, funext fun v => by simp [p, v.2]⟩
  have := Measure.isHaarMeasure_map_of_isFiniteMeasure (normalizedHaar (Kf S0 n) Set.univ) p hp hs
  have e : (normalizedHaar (Kf S0 n) Set.univ).map p = Measure.pi fun v : T => normalizedHaar (Kv n v.1.1) Set.univ :=
    haar_unique _ _ (B := Set.univ) (by rw [Measure.map_apply hp.measurable .univ]; simp)
      (by simp) (by simp)
  rw [← Finset.prod_coe_sort T, ← integral_fintype_prod_eq_prod (fun (v : T) (k : Kv n v.1.1) => f v k.1),
    ← e, integral_map hp.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  exact (Finset.prod_coe_sort T fun v => f v (spMap (finiteAdeleEval v) k.1)).symm
theorem exists_adelic_torus_element (a : Pf F S0 →₀ (Fin n → ℤ)) :
    ∃ g : FiniteAdelicSymplecticGroup F S0 n, ∀ v, spMap (finiteAdeleEval v) g = mS (tμ n v.1 (a v)) :=
  exists_finiteAdelicSp_map_eq _ (a.support.eventually_cofinite_notMem.mono fun v hv => by
    rw [Finsupp.notMem_support_iff.1 hv, tμ_zero, siegelLevi_one₂]; exact one_mem _)
def tA (a : Pf F S0 →₀ (Fin n → ℤ)) : FiniteAdelicSymplecticGroup F S0 n := (exists_adelic_torus_element a).choose
theorem spMap_evf_tA (a : Pf F S0 →₀ (Fin n → ℤ)) (v) : spMap (finiteAdeleEval v) (tA a) = mS (tμ n v.1 (a v)) :=
  (exists_adelic_torus_element a).choose_spec v
theorem δinv_pos (v : Pl F) (μ : Fin n → ℤ) : 0 < δinv n v μ :=
  Finset.prod_pos fun _ _ => zpow_pos (residueCard_pos₃ v) _
theorem δinv_zero (v : Pl F) : δinv n v 0 = 1 := by simp [δinv]
def term {𝕜 : Type} [RCLike 𝕜] (v : Pl F) (f : Sp n (Fv F v) → 𝕜) (μ : Fin n → ℤ) : 𝕜 :=
  (δinv n v μ : 𝕜) * ∫ k : Kv n v, f (mS (tμ n v μ) * k.1) ∂normalizedHaar _ Set.univ
theorem term_zero {𝕜 : Type} [RCLike 𝕜] {v : Pl F} {f : Sp n (Fv F v) → 𝕜} (h : ∀ k ∈ Kv n v, f k = 1) :
    term v f 0 = 1 := by
  simp [term, δinv_zero, tμ_zero, siegelLevi_one₂, fun k : Kv n v => h k.1 k.2]
theorem term_glob {𝕜 : Type} [RCLike 𝕜] {T : Finset (Pf F S0)} {f : ∀ v : Pf F S0, Sp n (Fv F v.1) → 𝕜}
    (hf : ∀ v, Continuous (f v)) (h : ∀ v ∉ T, ∀ k ∈ Kv n v.1, f v k = 1) (a : Pf F S0 →₀ (Fin n → ℤ)) :
    ((∏ᶠ v, δinv n v.1 (a v) : ℝ) : 𝕜) * ∫ k : Kf S0 n, ∏ᶠ v, f v (spMap (finiteAdeleEval v) (tA a * k.1))
      ∂normalizedHaar _ Set.univ = ∏ᶠ v, term v.1 (f v) (a v) := by
  classical
  have h1 : T ⊆ T ∪ a.support := Finset.subset_union_left
  have h2 : a.support ⊆ T ∪ a.support := Finset.subset_union_right
  rw [fp_eq (A := fun v : Pf F S0 => term v.1 (f v)) (fun v hv => term_zero (h v hv)) h1 h2,
    fp_eq (A := fun v : Pf F S0 => δinv n v.1) (fun v _ => δinv_zero _) h1 h2]
  simp only [term, Finset.prod_mul_distrib]
  rw [← Kf_prod _ (fun v x => f v (mS (tμ n v.1 (a v)) * x)) fun v => (hf v).comp (by fun_prop)]
  push_cast
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [spMap_mul, spMap_evf_tA]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
  by_contra hc
  refine hv ?_
  show f v _ = 1
  rw [Finsupp.notMem_support_iff.1 fun h => hc (h2 h), tμ_zero, siegelLevi_one₂, one_mul]
  exact h v (fun h => hc (h1 h)) _ (mem_Kf.1 k.2 v)
def IsBruhatFunction₃ (β : FiniteAdelicSymplecticGroup F S0 n → ℝ) : Prop := Continuous β ∧ (∀ g, 0 ≤ β g) ∧
  ∀ g, ∫⁻ a : unipotentRadicalSp (wtB n) (Af F S0), ENNReal.ofReal (β (a.1 * g)) ∂haarAny _ = 1
variable (S0 n) in
def ρI : Measure (FiniteAdelicSymplecticGroup F S0 n) := Measure.sum fun a : Pf F S0 →₀ (Fin n → ℤ) =>
  ENNReal.ofReal (∏ᶠ v, δinv n v.1 (a v)) • (normalizedHaar (Kf S0 n) Set.univ).map fun k => tA a * k.1
theorem measurable_tA_mul (a : Pf F S0 →₀ (Fin n → ℤ)) : Measurable fun k : Kf S0 n => tA a * k.1 :=
  Continuous.measurable (by fun_prop)
def IsUnipotentLeftInvariant {X : Type} (f : FiniteAdelicSymplecticGroup F S0 n → X) : Prop := ∀ x ∈ unipotentRadicalSp (wtB n) (Af F S0), ∀ g, f (x * g) = f g
variable (S0 n) in
def IsIwasawaConstant (c : ℝ≥0∞) : Prop := c ≠ 0 ∧ c ≠ ∞ ∧ ∀ β : FiniteAdelicSymplecticGroup F S0 n → ℝ, IsBruhatFunction₃ β → ∀ f : FiniteAdelicSymplecticGroup F S0 n → ℝ≥0∞,
  Measurable f → IsUnipotentLeftInvariant f → ∫⁻ g, ENNReal.ofReal (β g) * f g ∂haarAny _ = c * ∫⁻ g, f g ∂ρI S0 n
theorem exists_iwasawa_constant (I : AdelicIwasawaIntegration (F := F) S0 n) : ∃ c, IsIwasawaConstant (F := F) S0 n c := by
  obtain ⟨c, h0, h1, h⟩ := I (haarAny _) (haarAny _) tA inferInstance inferInstance spMap_evf_tA
  refine ⟨c, h0, h1, fun β hβ f hf hN => ?_⟩
  rw [h (fun g => ENNReal.ofReal (β g) * f g) (hβ.1.measurable.ennreal_ofReal.mul hf), ρI, lintegral_sum_measure]
  congr 1
  refine tsum_congr fun a => ?_
  rw [lintegral_smul_measure, lintegral_map hf (measurable_tA_mul a), smul_eq_mul]
  congr 1
  refine lintegral_congr fun k => ?_
  have hc : Continuous fun x : unipotentRadicalSp (wtB n) (Af F S0) => β (x.1 * (tA a * k.1)) :=
    hβ.1.comp (continuous_subtype_val.mul continuous_const)
  simp only [mul_assoc, fun x : unipotentRadicalSp (wtB n) (Af F S0) => hN x.1 x.2 (tA a * k.1)]
  rw [lintegral_mul_const _ hc.measurable.ennreal_ofReal, hβ.2.2, one_mul]
theorem enorm_β {β : ℝ} (h : 0 ≤ β) (z : ℂ) : ‖(β : ℂ) * z‖ₑ = ENNReal.ofReal β * ‖z‖ₑ := by
  rw [enorm_mul, ← ofReal_norm (β : ℂ), Complex.norm_real, Real.norm_of_nonneg h]
theorem IsIwasawaConstant.int {c} (hc : IsIwasawaConstant (F := F) S0 n c) {β} (hβ : IsBruhatFunction₃ β) {f : FiniteAdelicSymplecticGroup F S0 n → ℂ} (hf : Measurable f)
    (hN : IsUnipotentLeftInvariant f) (hi : Integrable (fun g => (β g : ℂ) * f g) (haarAny _)) :
    Integrable f (ρI S0 n) ∧ ∫ g, (β g : ℂ) * f g ∂haarAny _ = c.toReal * ∫ g, f g ∂ρI S0 n := by
  have hm := hβ.1.measurable.ennreal_ofReal
  constructor
  · refine ⟨hf.aestronglyMeasurable, ?_⟩
    have := hi.2
    rw [hasFiniteIntegral_iff_enorm] at this ⊢
    simp only [enorm_β (hβ.2.1 _)] at this
    rw [hc.2.2 β hβ _ hf.enorm fun x hx g => by simp only [hN x hx g]] at this
    exact lt_top_iff_ne_top.2 fun h => by simp [h, hc.1] at this
  have e : ((haarAny _).withDensity fun g => ENNReal.ofReal (β g)).map f = c • (ρI S0 n).map f := by
    ext s hs
    rw [Measure.smul_apply, Measure.map_apply hf hs, Measure.map_apply hf hs, smul_eq_mul,
      ← lintegral_indicator_one (hf hs), ← lintegral_indicator_one (hf hs),
      lintegral_withDensity_eq_lintegral_mul _ hm (measurable_one.indicator (hf hs))]
    exact hc.2.2 β hβ _ (measurable_one.indicator (hf hs)) fun x hx g => by
      by_cases h : f g ∈ s <;> simp [Set.indicator, hN x hx g, h]
  have e2 := congrArg (fun m : Measure ℂ => ∫ z, z ∂m) e
  simp only [integral_smul_measure] at e2
  rw [integral_map (f := fun z => z) hf.aemeasurable aestronglyMeasurable_id, integral_map
    (f := fun z => z) hf.aemeasurable aestronglyMeasurable_id, integral_withDensity_eq_integral_toReal_smul hm (by simp)] at e2
  simpa [ENNReal.toReal_ofReal (hβ.2.1 _)] using e2
theorem cont_int {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {E : Type}
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
theorem nrm_eq {v : Pl F} {f : Sp n (Fv F v) → ℂ} (hf : Continuous f) :
    iwasawaLOneNorm n v f = ∑' μ, ENNReal.ofReal (term v (fun x => ‖f x‖) μ) := by
  refine tsum_congr fun μ => ?_
  rw [term, ← ofReal_integral_norm_eq_lintegral_enorm (cont_int (by fun_prop)),
    ← ENNReal.ofReal_mul (δinv_pos v μ).le]; rfl
theorem term_nonneg {v : Pl F} (f : Sp n (Fv F v) → ℂ) (μ) : 0 ≤ term v (fun x => ‖f x‖) μ :=
  mul_nonneg (δinv_pos v μ).le (integral_nonneg fun _ => norm_nonneg _)
theorem term_summable {v : Pl F} {f : Sp n (Fv F v) → ℂ} (hf : Continuous f) (h : iwasawaLOneNorm n v f ≠ ∞) :
    Summable (term v fun x => ‖f x‖) := by
  rw [nrm_eq hf] at h
  simpa [ENNReal.toReal_ofReal (term_nonneg f _)] using ENNReal.summable_toReal h
theorem term_summable' {v : Pl F} {f : Sp n (Fv F v) → ℂ} (hf : Continuous f) (h : iwasawaLOneNorm n v f ≠ ∞) :
    Summable (term v f) := (term_summable hf h).of_norm_bounded fun μ => by
  rw [term, term, norm_mul, RCLike.norm_ofReal, abs_of_pos (δinv_pos v μ)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (δinv_pos v μ).le
theorem OneOff.norm {T f} (h : OneOff (F := F) (S0 := S0) (n := n) T f) (x) :
    ‖finprodLocalFunctions f x‖ = ∏ᶠ v, ‖f v (spMap (finiteAdeleEval v) x)‖ := (normHom (α := ℂ)).toMonoidHom.map_finprod (h.fin x)
theorem continuous_finprodLocalFunctions {T : Finset (Pf F S0)} {f : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ} (h : OneOff T f)
    (hc : ∀ v, Continuous (f v)) : Continuous (finprodLocalFunctions f) :=
  (continuous_finprodLocalFunctions_param (X := Unit) (f := fun _ => f) (fun _ => h) fun v => (hc v).comp continuous_snd).comp
    (Continuous.prodMk_right ())
theorem fp_L1 {T : Finset (Pf F S0)} {f : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ} (h : OneOff T f)
    (hf : ∀ v, Continuous (f v)) {B : Pf F S0 → ℝ} (hB0 : ∀ v, 0 ≤ B v)
    (hB : ∀ v, iwasawaLOneNorm n v.1 (f v) ≤ ENNReal.ofReal (B v)) {K : ℝ} (hK : ∀ S : Finset _, ∏ v ∈ S, B v ≤ K) :
    ∫⁻ g, ‖finprodLocalFunctions f g‖ₑ ∂ρI S0 n ≤ ENNReal.ofReal K := by
  have hc := continuous_finprodLocalFunctions h hf
  have hs := fun v => term_summable (hf v) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB v))
  have h1 : ∀ v ∉ T, ∀ k ∈ Kv n v.1, ‖f v k‖ = 1 := fun v hv k hk => by rw [h v hv k hk, norm_one]
  obtain ⟨s1, s2⟩ := finsupp_bd (A := fun v : Pf F S0 => term v.1 fun x => ‖f v x‖)
    (fun v => term_nonneg _) hs (fun v hv => term_zero (h1 v hv)) (fun v => by
      have := hB v
      rwa [nrm_eq (hf v), ← ENNReal.ofReal_tsum_of_nonneg (term_nonneg _) (hs v),
        ENNReal.ofReal_le_ofReal_iff (hB0 v)] at this) hK
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal s2)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun a => finprod_nonneg fun v => term_nonneg _ _) s1, ρI,
    lintegral_sum_measure]
  refine tsum_congr fun a => ?_
  rw [lintegral_smul_measure, lintegral_map hc.measurable.enorm (measurable_tA_mul a), smul_eq_mul,
    ← term_glob (fun v => (hf v).norm) h1,
    ← ofReal_integral_norm_eq_lintegral_enorm (cont_int (by fun_prop)),
    ← ENNReal.ofReal_mul (finprod_nonneg fun v => (δinv_pos _ _).le)]
  simp only [h.norm]; rfl
theorem fp_int {T : Finset (Pf F S0)} {f : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ} (h : OneOff T f)
    (hf : ∀ v, Continuous (f v)) (hB : ∀ v, iwasawaLOneNorm n v.1 (f v) ≠ ∞) (hi : Integrable (finprodLocalFunctions f) (ρI S0 n)) :
    HasProd (fun v => iwasawaIntegral n v.1 (f v)) (∫ g, finprodLocalFunctions f g ∂ρI S0 n) := by
  have hc := continuous_finprodLocalFunctions h hf
  have h1 : HasSum (fun a : Pf F S0 →₀ (Fin n → ℤ) => ∏ᶠ v, term v.1 (f v) (a v))
      (∫ g, finprodLocalFunctions f g ∂ρI S0 n) := by
    refine (congrArg (HasSum · _) (funext fun a => ?_)).mp (hasSum_integral_measure hi)
    rw [integral_smul_measure, integral_map (measurable_tA_mul a).aemeasurable hc.aestronglyMeasurable,
      ← term_glob hf h, ENNReal.toReal_ofReal (finprod_nonneg fun v => (δinv_pos _ _).le)]
    rfl
  rw [← h1.tsum_eq]
  exact hasProd_finsupp (A := fun v : Pf F S0 => term v.1 (f v)) (fun v => term_summable' (hf v) (hB v))
    (fun v hv => term_zero (h v hv)) h1.summable
theorem wF_L1 {ψ : GlobalAddCharacter F S0} (I : AdelicIwasawaIntegration (F := F) S0 n) {M : Mps ψ n} {b0 : ℝ} (hl : LocalL1NormBound ψ M b0)
    {P sg f Φ} {ς : ℝ} (hsg : sg = 1 ∨ sg = -1) (hς : b0 + n + 1 < ς) (hf : GlobSec M P b0 sg f)
    (hΦ : IsPureSchwartzTensor Φ) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ β : FiniteAdelicSymplecticGroup F S0 n → ℝ, IsBruhatFunction₃ β → ∀ τ : ℝ,
      ∫⁻ g, ‖(β g : ℂ) * wF M Φ f (sg * ς + τ * Complex.I) g‖ₑ ∂haarAny _ ≤ K := by
  obtain ⟨c, hc⟩ := exists_iwasawa_constant I
  obtain ⟨B, h0, ⟨C, hC⟩, hB⟩ := hl P sg f Φ ς hsg hς hf hΦ
  obtain ⟨K, hK⟩ := prod_bdd h0 ((summable_residueCard_rpow_neg_subtype (fun v => v ∉ S0) (σ := 3 / 2) (by norm_num)).mul_left C)
    (by simpa only [neg_div] using hC)
  obtain ⟨T, hT⟩ := wF_good hf hΦ
  have hς' : b0 + 1 < ς := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨c * ENNReal.ofReal K, ENNReal.mul_ne_top hc.2.1 ENNReal.ofReal_ne_top, fun β hβ τ => ?_⟩
  have hl := line_re (ς := ς) hsg τ
  simp only [enorm_β (hβ.2.1 _)]
  rw [hc.2.2 β hβ (fun g => ‖wF M Φ f (sg * ς + τ * Complex.I) g‖ₑ) ((wF_cont hf hΦ hsg hς').comp (Continuous.prodMk_right τ)).measurable.enorm
    fun x hx g => by
      simp only [wF_N hf hΦ (hl.symm ▸ hς') hx, ← ofReal_norm, norm_mul, ψ.N_norm, one_mul]]
  exact mul_le_mul_right (fp_L1 (hT (sg * ς + τ * Complex.I) (hl.symm ▸ hς')) (fun v =>
    (wPhi_cont (hf.1 v).1 _ hsg hς').comp (Continuous.prodMk_right τ)) h0 (fun v => hB v _ hl) hK) _
end SymplecticTransfer.AbstractUnfolding
end
end
