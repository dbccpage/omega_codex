import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryWeightTwo
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.OpenLevelForms
open AutomorphicRepresentationsGL (ev ev_cont IntegralFiniteAdeles₃)

section cut
variable {A : Type} [CommRing A]

theorem cut_aux {e : A} (he : e * e = e) {a b : Matrix (Fin 2) (Fin 2) A} (h : a * b = 1) :
    (1 + e • (a - 1)) * (1 + e • (b - 1)) = 1 := by
  have h2 : (a - 1) * (b - 1) = -(a - 1) - (b - 1) := by
    have : (a - 1) * (b - 1) = a * b - a - b + 1 := by noncomm_ring
    rw [this, h]; abel
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, he, h2]
  module

def cut (e : A) (he : e * e = e) (k : GL (Fin 2) A) : GL (Fin 2) A :=
  ⟨1 + e • (k.val - 1), 1 + e • (k⁻¹.val - 1), cut_aux he (by simp), cut_aux he (by simp)⟩

theorem cut_add {e f : A} (he : e * e = e) (hf : f * f = f) (hef : e * f = 0) (h : (e + f) * (e + f) = e + f)
    (k : GL (Fin 2) A) : cut (e + f) h k = cut e he k * cut f hf k := by
  apply Units.ext
  show 1 + (e + f) • (k.val - 1) = (1 + e • (k.val - 1)) * (1 + f • (k.val - 1))
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, hef, zero_smul]
  module

theorem cut_zero (h : (0 : A) * 0 = 0) (k : GL (Fin 2) A) : cut 0 h k = 1 := by
  apply Units.ext
  show 1 + (0 : A) • (k.val - 1) = 1
  simp

theorem cut_congr {e f : A} (h : e = f) (he : e * e = e) (hf : f * f = f) (k : GL (Fin 2) A) :
    cut e he k = cut f hf k := by
  subst h; rfl

theorem tendsto_cut [TopologicalSpace A] [IsTopologicalRing A] {ι : Type} {l : Filter ι} {e : ι → A}
    (he : ∀ i, e i * e i = e i) (h : Tendsto e l (𝓝 1)) (k : GL (Fin 2) A) :
    Tendsto (fun i => cut (e i) (he i) k) l (𝓝 k) := by
  refine Units.isEmbedding_embedProduct.isInducing.tendsto_nhds_iff.2 ?_
  have h1 : ∀ a : Matrix (Fin 2) (Fin 2) A, Tendsto (fun i => 1 + e i • (a - 1)) l (𝓝 a) := fun a => by
    have := (h.smul_const (a - 1)).const_add 1
    simpa using this
  exact (h1 k.val).prodMk_nhds (MulOpposite.continuous_op.continuousAt.tendsto.comp (h1 k⁻¹.val))
end cut

variable {F : Type} [Field F] [NumberField F]

def idm (T : Finset (HeightOneSpectrum (𝓞 F))) : AutomorphicRepresentationsGL.FiniteAdeles₄ F :=
  AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => if v ∈ T then 1 else 0) (.of_forall fun v => by split_ifs <;> simp)

theorem ev_idempotent (T : Finset (HeightOneSpectrum (𝓞 F))) (v) : ev v (idm T) = if v ∈ T then 1 else 0 := rfl

theorem idm_mul_self (T : Finset (HeightOneSpectrum (𝓞 F))) : idm T * idm T = idm T :=
  AutomorphicRepresentationsGL.ext_ev fun v => by rw [map_mul, ev_idempotent]; split_ifs <;> simp

theorem indicatorElement_empty : idm (∅ : Finset (HeightOneSpectrum (𝓞 F))) = 0 :=
  AutomorphicRepresentationsGL.ext_ev fun v => by rw [ev_idempotent]; simp

theorem idempotent_insert {T : Finset (HeightOneSpectrum (𝓞 F))} {v} (h : v ∉ T) : idm (insert v T) = idm {v} + idm T :=
  AutomorphicRepresentationsGL.ext_ev fun w => by
    rw [map_add, ev_idempotent, ev_idempotent, ev_idempotent]
    by_cases a : w = v
    · subst a; simp [h]
    · simp [a]

theorem idm_singleton_mul_eq_zero {T : Finset (HeightOneSpectrum (𝓞 F))} {v} (h : v ∉ T) : idm {v} * idm T = 0 :=
  AutomorphicRepresentationsGL.ext_ev fun w => by
    rw [map_mul, ev_idempotent, ev_idempotent, map_zero]
    by_cases a : w = v
    · subst a; simp [h]
    · simp [a]

theorem tendsto_idempotent : Tendsto (idm (F := F)) atTop (𝓝 1) := by
  let s := RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => v.adicCompletionIntegers F) cofinite
  have c : Continuous s := RestrictedProduct.isEmbedding_structureMap.continuous
  let x : Finset (HeightOneSpectrum (𝓞 F)) → ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F :=
    fun T v => if v ∈ T then 1 else 0
  have hx : Tendsto x atTop (𝓝 1) := tendsto_pi_nhds.2 fun v =>
    tendsto_const_nhds.congr' ((eventually_ge_atTop {v}).mono fun T hT => by
      have : v ∈ T := hT (Finset.mem_singleton_self v)
      simp [x, this])
  have e : ∀ T, s (x T) = idm T := fun T => AutomorphicRepresentationsGL.ext_ev fun v => by
    rw [ev_idempotent]
    show ((x T v : v.adicCompletionIntegers F) : v.adicCompletion F) = _
    by_cases h : v ∈ T <;> simp [x, h]
  have := (c.tendsto 1).comp hx
  refine this.congr e |>.trans (le_of_eq ?_)
  congr 1

def pr (v : HeightOneSpectrum (𝓞 F)) : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GL (Fin 2) (v.adicCompletion F) :=
  Matrix.GeneralLinearGroup.map (ev v)

theorem continuous_pr₄ (v : HeightOneSpectrum (𝓞 F)) : Continuous (pr v) :=
  Continuous.units_map _ ((continuous_id.matrix_map (ev_cont v)))

theorem ev_one (w : HeightOneSpectrum (𝓞 F)) (i j : Fin 2) :
    ev w ((1 : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j) = (1 : Matrix (Fin 2) (Fin 2) (w.adicCompletion F)) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem eval_single_adele (v w : HeightOneSpectrum (𝓞 F)) (y : v.adicCompletion F) :
    ev w (ModularityStatementComparison.sg (F := F) v y) = if h : w = v then h ▸ y else 0 := by
  split_ifs with h
  · subst h
    exact RestrictedProduct.single_eq_same (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) w y
  · exact RestrictedProduct.single_eq_of_ne' (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) _ (Ne.symm h)

theorem cut_single (v : HeightOneSpectrum (𝓞 F)) (k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    cut (idm {v}) (idm_mul_self _) k = ModularityStatementComparison.kk v (pr v k) := by
  apply Units.ext
  refine Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev (K := F) fun w => ?_
  show ev w (((1 : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) + idm {v} • (k.val - 1)) i j) =
    ev w (((1 : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) + ((pr v k).val - 1).map (ModularityStatementComparison.sg v)) i j)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_add, map_mul,
    map_sub, ev_idempotent, eval_single_adele, ev_one]
  by_cases h : w = v
  · subst h
    simp only [Finset.mem_singleton, if_true, dite_true, one_mul]
    rfl
  · simp [h]

theorem mem_of_local {H : Subgroup (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))} (hc : IsClosed (H : Set (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))))
    {k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (h : ∀ v, ModularityStatementComparison.kk v (pr v k) ∈ H) : k ∈ H := by
  refine hc.mem_of_tendsto (tendsto_cut idm_mul_self tendsto_idempotent k) (.of_forall fun T => ?_)
  induction T using Finset.induction_on with
  | empty =>
    have : cut (idm (∅ : Finset (HeightOneSpectrum (𝓞 F)))) (idm_mul_self _) k = 1 := by
      rw [cut_congr indicatorElement_empty (idm_mul_self _) (by simp), cut_zero]
    exact this ▸ one_mem _
  | insert v T hv ih =>
    have e := idempotent_insert hv
    have : cut (idm (insert v T)) (idm_mul_self _) k = cut (idm {v}) (idm_mul_self _) k * cut (idm T) (idm_mul_self _) k := by
      rw [cut_congr e (idm_mul_self _) (by rw [← e]; exact idm_mul_self _),
        cut_add (idm_mul_self _) (idm_mul_self _) (idm_singleton_mul_eq_zero hv)]
    show cut (idm (insert v T)) (idm_mul_self _) k ∈ H
    rw [this, cut_single]
    exact H.mul_mem (h v) ih

theorem jAf_cont : Continuous (TotallyRealEllipticStatement.jAf (F := F)) :=
  Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map
    (continuous_const.prodMk continuous_id)))

theorem st_closed {φ : GT.G F → ℂ} (hc : Continuous φ) : IsClosed (ModularityStatementComparison.st φ : Set (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := by
  have : (ModularityStatementComparison.st φ : Set (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) = ⋂ g, {k | φ (g * TotallyRealEllipticStatement.jAf k) = φ g} := by
    ext k; simp [ModularityStatementComparison.st]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (hc.comp (continuous_const.mul jAf_cont)) continuous_const

def IntegralAdelicGL2Set (F : Type) [Field F] [NumberField F] : Set (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :=
  {k | (∀ i j, k.val i j ∈ IntegralFiniteAdeles₃ F) ∧ ∀ i j, (k⁻¹).val i j ∈ IntegralFiniteAdeles₃ F}

theorem isOpen_Wo : IsOpen (IntegralAdelicGL2Set F) := by
  have a : ∀ i j, IsOpen {k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) | k.val i j ∈ IntegralFiniteAdeles₃ F} := fun i j =>
    AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (f := fun k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => k.val i j)
      ((continuous_id.matrix_elem i j).comp Units.continuous_val)
  have b : ∀ i j, IsOpen {k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) | (k⁻¹).val i j ∈ IntegralFiniteAdeles₃ F} := fun i j =>
    AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (f := fun k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => (k⁻¹).val i j)
      ((continuous_id.matrix_elem i j).comp Units.continuous_coe_inv)
  have e : IntegralAdelicGL2Set F = (⋂ i, ⋂ j, {k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) | k.val i j ∈ IntegralFiniteAdeles₃ F}) ∩
      ⋂ i, ⋂ j, {k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) | (k⁻¹).val i j ∈ IntegralFiniteAdeles₃ F} := by
    ext k; simp [IntegralAdelicGL2Set]
  rw [e]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (a i)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (b i))

theorem int_fix {φ : GT.G F → ℂ} {v : HeightOneSpectrum (𝓞 F)} (hu : TotallyRealEllipticStatement.UnramifiedAt φ v)
    {k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (hk : k ∈ IntegralAdelicGL2Set F) : ModularityStatementComparison.kk v (pr v k) ∈ ModularityStatementComparison.st φ := fun g => by
  rw [← ModularityStatementComparison.jFin_eq]
  let a : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers F) := fun i j =>
    ⟨ev v (k.val i j), (SymplecticTransfer.mem_int_iff _).2 (hk.1 i j v)⟩
  let b : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers F) := fun i j =>
    ⟨ev v ((k⁻¹).val i j), (SymplecticTransfer.mem_int_iff _).2 (hk.2 i j v)⟩
  let sb := (v.adicCompletionIntegers F).subtype
  have ma : a.map sb = (pr v k).val := rfl
  have mb : b.map sb = (pr v k)⁻¹.val := rfl
  have inj : Function.Injective fun M : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers F) => M.map sb :=
    Matrix.map_injective Subtype.val_injective
  have ab : a * b = 1 := inj (by
    show (a * b).map sb = (1 : Matrix _ _ _).map sb
    rw [Matrix.map_mul, ma, mb, Matrix.map_one _ (map_zero _) (map_one _)]
    simp)
  have ba : b * a = 1 := inj (by
    show (b * a).map sb = (1 : Matrix _ _ _).map sb
    rw [Matrix.map_mul, ma, mb, Matrix.map_one _ (map_zero _) (map_one _)]
    simp)
  have := hu ⟨a, b, ab, ba⟩ g
  have e : Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype ⟨a, b, ab, ba⟩ = pr v k := Units.ext ma
  rwa [e] at this

theorem level_open {φ : GT.G F → ℂ} (hc : Continuous φ) (ho : ∀ v, IsOpen {k | ∀ g, φ (g * GT.jFin v k) = φ g})
    (hu : ∀ᶠ v in cofinite, TotallyRealEllipticStatement.UnramifiedAt φ v) : IsOpen {k | ∀ g, φ (g * TotallyRealEllipticStatement.jAf k) = φ g} := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, TotallyRealEllipticStatement.UnramifiedAt φ v :=
    ⟨(Filter.eventually_cofinite.1 hu).toFinset, fun v hv => by simpa using hv⟩
  have ok : ∀ v, {x | ModularityStatementComparison.kk v x ∈ ModularityStatementComparison.st φ} = {k | ∀ g, φ (g * GT.jFin v k) = φ g} := fun v => by
    ext x; simp only [ModularityStatementComparison.jFin_eq]; rfl
  refine (ModularityStatementComparison.st φ).isOpen_of_mem_nhds (g := 1) ?_
  have h1 : IntegralAdelicGL2Set F ∈ 𝓝 (1 : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := isOpen_Wo.mem_nhds ⟨fun i j => ?_, fun i j => ?_⟩
  · have h2 : (⋂ v ∈ S, pr v ⁻¹' {x | ModularityStatementComparison.kk v x ∈ ModularityStatementComparison.st φ}) ∈ 𝓝 (1 : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :=
      (Filter.biInter_finset_mem S).2 fun v _ => by
        refine ((ok v ▸ ho v).preimage (continuous_pr₄ v)).mem_nhds ?_
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_one]
        exact one_mem _
    refine Filter.mem_of_superset (Filter.inter_mem h1 h2) fun k hk => ?_
    refine mem_of_local (st_closed hc) fun v => ?_
    by_cases hv : v ∈ S
    · exact Set.mem_iInter₂.1 hk.2 v hv
    · exact int_fix (hS v hv) hk.1
  · by_cases h : i = j <;> simp [h, one_mem, zero_mem]
  · by_cases h : i = j <;> simp [h, one_mem, zero_mem]

theorem isHilbertWeightTwo_of_isForm (hH : Hol) [IsTotallyReal F] {φ : GT.G F → ℂ} (h : IsForm φ)
    (hu : ∀ᶠ v in cofinite, TotallyRealEllipticStatement.UnramifiedAt φ v) : TotallyRealEllipticStatement.IsHilbertWeightTwo φ := by
  obtain ⟨c, z, w, o⟩ := h
  have cas : HasCasimirZero φ := ⟨c, z, fun u hu => ⟨(w u hu).1, (w u hu).2.2⟩⟩
  exact ⟨c, z, level_open c.cont o hu, fun u hu' => hH F φ cas u hu' (w u hu')⟩
end TotallyRealModularity.OpenLevelForms
