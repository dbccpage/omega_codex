import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.LocalNormTrace
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
open WeilDeligneTheory.F (Ex)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (L) in
def placesOver₃ (v : Pl K) : Finset (Pl L) :=
  ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).preimage (f := HeightOneSpectrum.asIdeal)
    fun _ _ _ _ e => HeightOneSpectrum.ext e).toFinset
theorem mem_placesOver_iff₃ {v : Pl K} {w : Pl L} : w ∈ placesOver₃ L v ↔ w.asIdeal.under (𝓞 K) = v.asIdeal := by
  rw [placesOver₃, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2.1.symm, fun h => ⟨w.isPrime, ⟨h.symm⟩⟩⟩
theorem exists_completion_hom_of_mem_plOv {v : Pl K} {w : Pl L} (h : w ∈ placesOver₃ L v) :
    ∃ f : Fv K v →+* Fv L w, Ex (algebraMap K L) f := WeilDeligneTheory.F.PlaceLiesOverAlong₂.ex (mem_placesOver_iff₃.1 h)
def nmL (v : Pl K) (w : Pl L) : Fv L w →* Fv K v :=
  if h : ∃ f : Fv K v →+* Fv L w, Ex (algebraMap K L) f then
    (letI := h.choose.toAlgebra; Algebra.norm (Fv K v)) else 1
variable {v : Pl K} {w : Pl L}
theorem localNorm_eq {f : Fv K v →+* Fv L w} (hf : Ex (algebraMap K L) f) :
    nmL v w = (letI := f.toAlgebra; Algebra.norm (Fv K v)) := by
  have h : ∃ f : Fv K v →+* Fv L w, Ex (algebraMap K L) f := ⟨f, hf⟩
  rw [nmL, dif_pos h, h.choose_spec.uniq hf]
theorem continuous_localNorm (h : w ∈ placesOver₃ L v) : Continuous (nmL v w) := by
  obtain ⟨f, hf⟩ := exists_completion_hom_of_mem_plOv h
  rw [localNorm_eq hf]
  let _ := f.toAlgebra
  have := hf.smul
  have := hf.fin
  exact ((Algebra.leftMulMatrix (Module.finBasis (Fv K v) (Fv L w))).toLinearMap.continuous_of_finiteDimensional.matrix_det).congr
    fun x => (Algebra.norm_eq_matrix_det _ x).symm
theorem norm_localNorm_le_one (h : w ∈ placesOver₃ L v) {b} (hb : ‖b‖ ≤ 1) : ‖nmL v w b‖ ≤ 1 := by
  refine WeilDeligneTheory.F.int_dense (isClosed_le (continuous_localNorm h).norm continuous_const) (fun a => ?_) (WeilDeligneTheory.F.nle.1 hb)
  obtain ⟨f, hf⟩ := exists_completion_hom_of_mem_plOv h
  show ‖nmL v w _‖ ≤ 1
  rw [localNorm_eq hf]
  let _ := f.toAlgebra
  have : IsScalarTower ℤ (Fv K v) (Fv L w) := AddCommGroup.intIsScalarTower
  exact WeilDeligneTheory.F.nle.2 (WeilDeligneTheory.F.int_le (Algebra.isIntegral_norm _ a.isIntegral_coe.algebraMap))
theorem prod_int {x : FiniteAdeles₄ L} (h : ∀ w ∈ placesOver₃ L v, ‖ev w x‖ ≤ 1) : ‖∏ w ∈ placesOver₃ L v, nmL v w (ev w x)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun w hw => norm_localNorm_le_one hw (h w hw)
variable (K) in
def finiteAdeleNorm₂ : FiniteAdeles₄ L →* FiniteAdeles₄ K where
  toFun x := FiniteAdeles₄.mk' (fun v => ∏ w ∈ placesOver₃ L v, nmL v w (ev w x))
    ((Set.Finite.image (fun w : Pl L => w.under (𝓞 K)) (ev_int x)).subset fun v hv => by
      by_contra n
      exact hv (prod_int fun w hw => by
        by_contra e; exact n ⟨w, e, HeightOneSpectrum.ext (mem_placesOver_iff₃.1 hw)⟩))
  map_one' := ext_ev fun v => by simp
  map_mul' x y := ext_ev fun v => (Finset.prod_congr rfl fun w _ => by rw [map_mul, map_mul]).trans
    Finset.prod_mul_distrib
theorem eval_finiteAdeleNorm (x : FiniteAdeles₄ L) : ev v (finiteAdeleNorm₂ K x) = ∏ w ∈ placesOver₃ L v, nmL v w (ev w x) := rfl
theorem continuous_units_finiteAdeleNorm : Continuous (Units.map (finiteAdeleNorm₂ K) : (FiniteAdeles₄ L)ˣ → _) := by
  have a : ∀ {X : Type} [TopologicalSpace X] (g : X → FiniteAdeles₄ L), Continuous g → (∀ x, g x ∈ IntegralFiniteAdeles₃ L) →
      Continuous fun x => finiteAdeleNorm₂ K (g x) := fun g hg h => continuous_finiteAdeles_of_components₃ ∅ (fun x v _ => prod_int fun w _ => h x w)
    fun v => continuous_finsetProd _ fun w hw => (continuous_localNorm hw).comp ((ev_cont w).comp hg)
  refine continuous_of_continuousAt_one _ (ContinuousOn.continuousAt ?_ (isOpen_integralFiniteAdeleUnits.mem_nhds (one_mem _)))
  rw [continuousOn_iff_continuous_domRestrict]
  exact Units.continuous_iff.2 ⟨a _ (Units.continuous_val.comp continuous_subtype_val) fun x => x.2.1,
    a _ (Units.continuous_coe_inv.comp continuous_subtype_val) fun x => x.2.2⟩
theorem finiteAdeleNorm_algebraMap (a : L) : finiteAdeleNorm₂ K (algebraMap L (FiniteAdeles₄ L) a) = algebraMap K (FiniteAdeles₄ K) (Algebra.norm K a) := ext_ev fun v => by
  choose f hf using fun w : placesOver₃ L v => exists_completion_hom_of_mem_plOv w.2
  let _ := fun w => (f w).toAlgebra
  rw [ev_alg, norm_eq_prod_loc (placesOver₃ L v) (fun _ => mem_placesOver_iff₃) (fun w => (hf w).1) (fun w => (hf w).2), eval_finiteAdeleNorm,
    ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun w _ => by rw [localNorm_eq (hf w)]; rfl
theorem finiteAdeleNorm_upd (h : w ∈ placesOver₃ L v) (b) : finiteAdeleNorm₂ K (upd w 1 b) = upd v 1 (nmL v w b) := ext_ev fun v' => by
  rw [eval_finiteAdeleNorm]
  by_cases e : v' = v
  · subst e
    rw [ev_update_self, Finset.prod_eq_single_of_mem w h fun w' _ e => by simp [ev_update_ne e], ev_update_self]
  · rw [ev_update_ne e, map_one]
    refine Finset.prod_eq_one fun w' hw => ?_
    rw [ev_update_ne, map_one, map_one]
    rintro rfl
    exact e (HeightOneSpectrum.ext ((mem_placesOver_iff₃.1 hw).symm.trans (mem_placesOver_iff₃.1 h)))
variable (K)
theorem exists_relativeIdeleNorm (x : IdeleGroup₃ L) : ∃ y : IdeleGroup₃ K, (∀ τ, embeddingComponent y τ =
    ∏ σ : L →+* ℂ, if σ.comp (algebraMap K L) = τ then embeddingComponent x σ else 1) ∧ y.2 = Units.map (finiteAdeleNorm₂ K) x.2 := by
  refine exists_idele_embeddingComponent_eq _ (fun τ => ?_) _
  rw [map_prod]
  refine Fintype.prod_equiv (Function.Involutive.toPerm conjugation₂ embeddingConj_embeddingConj) _ _ fun σ => ?_
  have : (conjugation₂ σ).comp (algebraMap K L) = τ ↔ σ.comp (algebraMap K L) = conjugation₂ τ :=
    ⟨fun h => by rw [← h]; exact (embeddingConj_embeddingConj _).symm, fun h => (congrArg conjugation₂ h).trans (embeddingConj_embeddingConj _)⟩
  show _ = uC (if (conjugation₂ σ).comp _ = τ then embeddingComponent x (conjugation₂ σ) else 1)
  simp only [this, apply_ite uC, map_one, embeddingComponent_conj, uC_involutive]
def nmI : IdeleGroup₃ L →* IdeleGroup₃ K := MonoidHom.mk' (fun x => (exists_relativeIdeleNorm K x).choose) fun x y => idele_ext_embeddingComponent (fun τ => by
  rw [embeddingComponent_mul, (exists_relativeIdeleNorm K (x * y)).choose_spec.1, (exists_relativeIdeleNorm K x).choose_spec.1,
    (exists_relativeIdeleNorm K y).choose_spec.1, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun σ _ => by split_ifs <;> simp [embeddingComponent_mul]) (by
  rw [(exists_relativeIdeleNorm K (x * y)).choose_spec.2, Prod.snd_mul, Prod.snd_mul, (exists_relativeIdeleNorm K x).choose_spec.2,
    (exists_relativeIdeleNorm K y).choose_spec.2, map_mul])
variable {K}
theorem embeddingComponent_nmI (x : IdeleGroup₃ L) (τ) : embeddingComponent (nmI K x) τ =
    ∏ σ : L →+* ℂ, if σ.comp (algebraMap K L) = τ then embeddingComponent x σ else 1 := (exists_relativeIdeleNorm K x).choose_spec.1 τ
theorem relativeIdeleNorm_finite (x : IdeleGroup₃ L) : (nmI K x).2 = Units.map (finiteAdeleNorm₂ K) x.2 := (exists_relativeIdeleNorm K x).choose_spec.2
theorem continuous_relativeIdeleNorm : Continuous (nmI K : IdeleGroup₃ L → _) := continuous_idele_of_embeddingComponent (fun τ => by
  simp only [embeddingComponent_nmI]
  exact continuous_finsetProd _ fun σ _ => by
    split_ifs
    exacts [continuous_embeddingComponent σ, continuous_const]) (by simp only [relativeIdeleNorm_finite]; exact continuous_units_finiteAdeleNorm.comp continuous_snd)
theorem relativeIdeleNorm_principal (a : Lˣ) : nmI K (principalIdele₂ L a) = principalIdele₂ K (Units.map (Algebra.norm K) a) := by
  refine idele_ext_embeddingComponent (fun τ => Units.ext ?_) (by rw [relativeIdeleNorm_finite]; exact Units.ext (finiteAdeleNorm_algebraMap a.val))
  let _ := τ.toAlgebra
  rw [embeddingComponent_ratI, embeddingComponent_nmI, ← Finset.prod_filter, Units.coe_prod]
  refine Eq.trans ?_ (Algebra.norm_eq_prod_embeddings K ℂ a.val).symm
  symm
  refine Finset.prod_bij (fun σ _ => σ.toRingHom) (fun σ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.comp_algebraMap⟩)
    (fun _ _ _ _ e => AlgHom.coe_ringHom_injective e) (fun σ h => ⟨⟨σ, fun r => ?_⟩, Finset.mem_univ _, rfl⟩)
    fun σ _ => (embeddingComponent_ratI a _).symm
  exact DFunLike.congr_fun (Finset.mem_filter.1 h).2 r
theorem relativeIdeleNorm_localInclusion (h : w ∈ placesOver₃ L v) (b) : nmI K (localIdeleEmbedding₂ w b) = localIdeleEmbedding₂ v (Units.map (nmL v w) b) :=
  idele_ext_embeddingComponent (fun τ => by simp [embeddingComponent_nmI, embeddingComponent_eq_one_of_fst_eq_one (x := localIdeleEmbedding₂ _ _) rfl]) (by rw [relativeIdeleNorm_finite]; exact Units.ext (finiteAdeleNorm_upd h _))
theorem prod_ite_ite_embedding (φ : L →+* ℂ) (τ : K →+* ℂ) (z : ℂˣ) :
    (∏ σ : L →+* ℂ, if σ.comp (algebraMap K L) = τ then (if σ = φ then z else 1) else 1) =
      if τ = φ.comp (algebraMap K L) then z else 1 := by
  rw [Finset.prod_eq_single φ (fun σ _ e => by simp [e]) (by simp)]; simp [eq_comm]
theorem relativeIdeleNorm_embeddingInclusion (φ : L →+* ℂ) (z) : nmI K (iE φ z) = iE (φ.comp (algebraMap K L)) z :=
  idele_ext_embeddingComponent (fun τ => by
    rw [embeddingComponent_nmI, embeddingComponent_iE, ← prod_ite_ite_embedding, show conjugation₂ (φ.comp (algebraMap K L)) = (conjugation₂ φ).comp _ from rfl, ← prod_ite_ite_embedding,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun σ _ => by rw [embeddingComponent_iE]; split_ifs <;> simp) (by simp [relativeIdeleNorm_finite, iE_snd_eq_one])
theorem relativeIdeleNorm_realInclusion (w' : RP L) (w : RP K) (h : w'.1.comap (algebraMap K L) = w.1) (y) :
    nmI K (iR w' y) = iR w y := idele_ext_embeddingComponent (fun τ => by
  have : w.1.embedding = w'.1.embedding.comp (algebraMap K L) := by
    rw [← h]
    conv_lhs => rw [← w'.1.mk_embedding, InfinitePlace.comap_mk]
    exact InfinitePlace.embedding_mk_eq_of_isReal ((InfinitePlace.isReal_iff.1 w'.2).comp _)
  simp only [embeddingComponent_nmI, embeddingComponent_iR, prod_ite_ite_embedding, this]) (by rw [relativeIdeleNorm_finite]; exact map_one _)
variable (L) in
def Hecke.nm (χ : Hecke K) : Hecke L :=
  ⟨χ.χ.comp (nmI K), χ.cont.comp continuous_relativeIdeleNorm, fun a => (congrArg χ.χ (relativeIdeleNorm_principal a)).trans (χ.triv _)⟩
theorem Hecke.hecke_norm_local (χ : Hecke K) (h : w ∈ placesOver₃ L v) (b) :
    (χ.nm L).loc w b = χ.loc v (Units.map (nmL v w) b) := by
  rw [loc_apply, loc_apply, ← relativeIdeleNorm_localInclusion h]; rfl
theorem Hecke.hecke_norm_embeddingParam (B : T.LocInf) (χ : Hecke K) (φ) :
    (χ.nm L).cusp.parameterAtEmbedding φ = χ.cusp.parameterAtEmbedding (φ.comp (algebraMap K L)) := by
  obtain ⟨k, u, e, h⟩ := χ.exists_embeddingParam_cusp B (φ.comp (algebraMap K L))
  rw [e]; exact Hecke.embeddingParam_cusp_eq B _ _ _ _ fun z => by rw [← h, ← relativeIdeleNorm_embeddingInclusion]; rfl
theorem Hecke.parR_nm_eq_parR (B : T.LocInf) (χ : Hecke K) (w' : RP L) (w : RP K)
    (h : w'.1.comap (algebraMap K L) = w.1) : (χ.nm L).cusp.parR w' = χ.cusp.parR w := by
  obtain ⟨e, t, x, hx⟩ := char_real _ (χ.re_cont w)
  rw [χ.parR_cusp B w e t x hx]
  exact Hecke.parR_cusp B _ _ _ _ _ fun y => by rw [← hx, re_eq, re_eq, ← relativeIdeleNorm_realInclusion w' w h]; rfl
open WeilDeligneTheory CharactersWithLocalConditions in
theorem Hecke.par_nm_of_Ov (W : WeilGroupTheorems) (B : T.LocalComponentsAdmissible) (H : LocalLanglandsGL) {x y : Pt} {s} (h : Ov x y s) (χ : Hecke x.k) :
    letI := (incl h.le).toAlgebra
    (χ.nm y.k).cusp.par y = resP x y s (χ.cusp.par x) := by
  let _ := (incl h.le).toAlgebra
  have o : y.v ∈ placesOver₃ y.k x.v := mem_placesOver_iff₃.2 (WeilDeligneTheory.F.liesOver_inclusion_of_le h.mid_le)
  rw [Hecke.par_cusp B H, Hecke.par_cusp B H, parameterOfQuasicharacter, parameterOfQuasicharacter,
    restrictParam_characterParam W.weil h ((W.rc.ch1 x _).2 ⟨_, χ.loc_cont _, rfl⟩)]
  congr 1; funext g
  by_cases hg : g ∈ y.W
  · have h1 := h.leW W.weil hg
    have h2 := (h.memW W.weil).1 h1
    obtain ⟨f, hf⟩ := exists_completion_hom_of_mem_plOv o
    rw [restrictConjCharacter_of_mem hg, chQ, chQ, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ h2, χ.hecke_norm_local o,
      ← W.rc.conj x y.P y.max h.mid.ov ⟨_, h2⟩ ⟨g, h1⟩ s h.mem h.eq (by simp [mul_assoc])]
    congr 2
    refine Units.ext (((W.rc.norm h.mid y h.mid_le ⟨g, h1⟩ ⟨g, hg⟩ rfl).trans ?_).symm)
    rw [WeilDeligneTheory.F.localNorm_eq₂ (x := h.mid) h.le hf, localNorm_eq hf]; rfl
  · rw [restrictConjCharacter_of_not_mem hg, chQ, subgroupExtendByZero_of_not_mem _ hg]
theorem norm (W : WeilGroupTheorems) (B : Bas) (H : LocalLanglandsGL) : T.Norm := fun k k' _ _ h χ =>
  letI := (incl h).toAlgebra
  ⟨χ.nm k', fun P hP => Hecke.par_nm_of_Ov W B.locF H (x := ptk k P hP) (y := ptk k' P hP)
    ⟨h, one_mem _, (one_smul _ _).symm⟩ χ, χ.hecke_norm_embeddingParam B.locInf, χ.parR_nm_eq_parR B.locInf⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K]
theorem Hecke.parR_of (B : T.LocInf) (χ : Hecke K) (w) (e : Bool) (t : ℝ)
    (hp : ∀ y : ℝˣ, 0 < (y : ℝ) → (χ.re w y : ℂ) = Complex.exp (t * Real.log y * Complex.I))
    (hn : χ.re w (-1) = if e then -1 else 1) : χ.cusp.parR w = {(.inl (e, t), 0)} := by
  have p : ∀ y : ℝˣ, 0 < (y : ℝ) → (χ.re w y : ℂ) = ((y : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) + t * Complex.I) := fun y hy => by
    rw [hp y hy, Complex.cpow_def_of_ne_zero (by simp), Complex.ofReal_log hy.le]
    congr 1; push_cast; ring
  refine χ.parR_cusp B w e t 0 fun y => ?_
  rw [chR]
  rcases y.ne_zero.lt_or_gt with h | h
  · rw [show χ.re w y = χ.re w (-1) * χ.re w (-y) by rw [← map_mul]; simp, Units.val_mul,
      p (-y) (by simpa using h), abs_of_neg h, sign_neg h, hn]
    cases e <;> simp
  · rw [p y h, abs_of_pos h, sign_pos h]; simp
variable (K) in
def unitTrivialExponents : AddSubgroup (InfinitePlace K → ℝ) where
  carrier := {t | ∀ u : (𝓞 K)ˣ, ∃ n : ℤ, ∑ w, t w * Real.log (w (u : K)) = n * (2 * Real.pi)}
  zero_mem' u := ⟨0, by simp⟩
  add_mem' ha hb u := by
    obtain ⟨m, hm⟩ := ha u; obtain ⟨n, hn⟩ := hb u
    exact ⟨m + n, by simp [add_mul, Finset.sum_add_distrib, hm, hn]⟩
  neg_mem' ha u := by
    obtain ⟨m, hm⟩ := ha u
    exact ⟨-m, by simp [hm]⟩
variable [IsTotallyReal K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem in
theorem mem_span_unitTrivialExponents (t : InfinitePlace K → ℝ) : t ∈ Submodule.span ℝ (unitTrivialExponents K : Set (InfinitePlace K → ℝ)) := by
  have m : ∀ w : InfinitePlace K, w.mult = 1 := fun w => InfinitePlace.mult_isReal ⟨w, IsTotallyReal.isReal w⟩
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let T : Module.Dual ℝ (logSpace K) →ₗ[ℝ] (InfinitePlace K → ℝ) := LinearMap.pi fun w =>
    if h : w = w₀ then 0 else LinearMap.applyₗ (Pi.single ⟨w, h⟩ 1)
  have T0 : ∀ l, T l w₀ = 0 := fun l => by simp [T]
  have T1 : ∀ l (w : {w : InfinitePlace K // w ≠ w₀}), T l w = l (Pi.single w 1) := fun l w => by simp [T, w.2]
  have h1 : ∀ i, T ((2 * Real.pi) • b.coord i) ∈ unitTrivialExponents K := fun i u => by
    have hu : logEmbedding K (Additive.ofMul u) ∈ unitLattice K := ⟨_, trivial, rfl⟩
    refine ⟨(basisUnitLattice K).repr ⟨_, hu⟩ i, ?_⟩
    have e := (basisUnitLattice K).ofZLatticeBasis_repr_apply ℝ (unitLattice K) ⟨_, hu⟩ i
    have e' := LinearMap.pi_apply_eq_sum_univ (b.coord i) (logEmbedding K (Additive.ofMul u))
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, T0, zero_mul, zero_add, ← e]
    refine Eq.trans ?_ (congrArg (· * (2 * Real.pi)) e'.symm)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [T1, logEmbedding_component, m, show (fun j => if w = j then (1 : ℝ) else 0) = Pi.single w 1 from
      funext fun j => by simp [Pi.single_apply, eq_comm]]
    simp; ring
  have h2 : ∀ l, T l ∈ Submodule.span ℝ (unitTrivialExponents K : Set (InfinitePlace K → ℝ)) := fun l => by
    rw [← b.sum_dual_apply_smul_coord l, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (l (b i) / (2 * Real.pi)) (Submodule.subset_span (R := ℝ) (h1 i))
    rwa [← map_smul, smul_smul, div_mul_cancel₀ _ (by positivity)] at this
  have h3 : (1 : InfinitePlace K → ℝ) ∈ unitTrivialExponents K := fun u => ⟨0, by simpa [m] using sum_mult_mul_log u⟩
  have := add_mem (h2 (Fintype.linearCombination ℝ fun w => t w - t w₀))
    (Submodule.smul_mem _ (t w₀) (Submodule.subset_span (R := ℝ) h3))
  convert this using 1
  funext w
  by_cases h : w = w₀
  · simp [h, T0]
  · simp [T1 _ ⟨w, h⟩]
def szS (t : InfinitePlace K → ℝ) (x : IdeleGroup₃ K) : ℝ := ∑ w : RP K, t w.1 * Real.log (x.1.1 w)
def szC (t : InfinitePlace K → ℝ) : IdeleGroup₃ K →* ℂˣ :=
  MonoidHom.mk' (fun x => Units.mk0 _ (Complex.exp_ne_zero (szS t x * Complex.I))) fun x y => Units.ext (by
    simp only [szS, Units.val_mul, Units.val_mk0, ← Complex.exp_add, Prod.fst_mul, Pi.mul_apply,
      Real.log_mul (Units.ne_zero _) (Units.ne_zero _), mul_add, Finset.sum_add_distrib]
    push_cast; ring_nf)
theorem archimedeanAbsCharacter_val (t) (x : IdeleGroup₃ K) : (szC t x : ℂ) = Complex.exp (szS t x * Complex.I) := rfl
theorem continuous_archimedeanAbsCharacter (t : InfinitePlace K → ℝ) : Continuous (szC t) := by
  have sc : Continuous (szS t) := continuous_finsetSum _ fun w _ => continuous_const.mul
    (Continuous.log (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst.fst)) fun _ => Units.ne_zero _)
  exact Units.isEmbedding_val₀.continuous_iff.2
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp sc).mul continuous_const))
theorem archimedeanAbsCharacter_unit {t} (ht : t ∈ unitTrivialExponents K) {a : Kˣ} (hu : (principalIdele₂ K a).2 ∈ IntegralFiniteAdeleUnits K) : szC t (principalIdele₂ K a) = 1 := by
  obtain ⟨p, hp⟩ := LocalHarmonicAnalysis.Red.int_of (x := a.val) hu.1
  obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.Red.int_of (x := a⁻¹.val) hu.2
  have e : p * q = 1 := RingOfIntegers.ext (by simp [hp, hq])
  obtain ⟨n, hn⟩ := ht (Units.mkOfMulEqOne p q e)
  have : szS t (principalIdele₂ K a) = n * (2 * Real.pi) := by
    rw [← hn]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv IsTotallyReal.isReal) _ _ fun w => ?_
    rw [← Real.log_abs]
    exact congrArg (t w.1 * Real.log ·) ((abs_realEmbedding_eq_place w a).trans (congrArg w.1 hp.symm))
  refine Units.ext ?_
  rw [archimedeanAbsCharacter_val, this, Units.val_one, ← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1; push_cast; ring
theorem exists_size {t} (ht : t ∈ unitTrivialExponents K) : ∃ χ : Hecke K, χ.cusp.Unitary ∧
    ∀ (w : RP K) (y : ℝˣ), (χ.re w y : ℂ) = Complex.exp (t w.1 * Real.log y * Complex.I) := by
  obtain ⟨χ, h1, h2, h3⟩ := extend_char (A := IdeleGroup₃ K) ((IntegralFiniteAdeleUnits K).comap (MonoidHom.snd _ _)) (principalIdele₂ K).range
    (isOpen_integralFiniteAdeleUnits.preimage continuous_snd) ((szC t).comp (Subgroup.subtype _))
    ((continuous_archimedeanAbsCharacter t).comp continuous_subtype_val) fun u ⟨a, ha⟩ =>
      (congrArg (szC t) ha).symm.trans (archimedeanAbsCharacter_unit ht (by rw [ha]; exact u.2))
  have h4 : ∀ x : IdeleGroup₃ K, x.2 = 1 → (χ x : ℂ) = Complex.exp (szS t x * Complex.I) := fun x hx =>
    congrArg Units.val (h3 ⟨x, show x.2 ∈ IntegralFiniteAdeleUnits K from hx ▸ one_mem _⟩)
  refine ⟨⟨χ, h1, fun a => h2 _ ⟨a, rfl⟩⟩, Hecke.unitary_of _ ?_, fun w y => ?_⟩
  · exact (congrArg Norm.norm (h4 _ rfl)).trans (Complex.norm_exp_ofReal_mul_I _)
  · refine (h4 (iR w y) rfl).trans ?_
    rw [show szS t (iR w y) = t w.1 * Real.log y from (Finset.sum_eq_single w (fun w' _ e => by simp [iR, e])
      (by simp)).trans (by simp [iR])]
    simp
end AutomorphicRepresentationsGL
end
end
