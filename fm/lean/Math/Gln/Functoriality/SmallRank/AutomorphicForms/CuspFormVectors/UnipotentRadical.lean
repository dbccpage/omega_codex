import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.UnipotentMeasure
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace UnipotentRadicalParametrization
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev wt (c : Fin n) : Fin n → ℤ := fun a => if a ≤ c then 1 else 0
theorem ad_ext {a b : Ad K} (h1 : ∀ w : RP K, evI w.1 a = evI w.1 b) (h2 : ∀ w : CP K, evI w.1 a = evI w.1 b)
    (h3 : a.2 = b.2) : a = b :=
  Prod.ext (funext fun w => (w.isReal_or_isComplex).elim (fun h => h1 ⟨w, h⟩) fun h => h2 ⟨w, h⟩) h3
theorem one_ent {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a b : Fin n) :
    f ((1 : Matrix (Fin n) (Fin n) A) a b) = (1 : Matrix (Fin n) (Fin n) B) a b := by
  simp [one_apply, apply_ite f]
section mat
variable {A B : Type} [CommRing A] [CommRing B] {i : ℕ}
theorem uni_val (x : Blk n i → A) (a b : Fin n) :
    (uni x).val a b = (1 : Matrix (Fin n) (Fin n) A) a b + blk x a b := rfl
theorem blk_pos (x : Blk n i → A) {a b : Fin n} (h : a.val < i ∧ i ≤ b.val) : blk x a b = x ⟨(a, b), h⟩ := dif_pos h
theorem blk_neg (x : Blk n i → A) {a b : Fin n} (h : ¬ (a.val < i ∧ i ≤ b.val)) : blk x a b = 0 := dif_neg h
theorem ne_of_blk {a b : Fin n} (h : a.val < i ∧ i ≤ b.val) : a ≠ b := fun e => by
  have := congrArg Fin.val e
  omega
theorem uni_ent (x : Blk n i → A) (p : Blk n i) : (uni x).val p.1.1 p.1.2 = x p := by
  rw [uni_val, one_apply_ne (ne_of_blk p.2), zero_add, blk_pos _ p.2]
theorem map_uni (f : A →+* B) (x : Blk n i → A) :
    GeneralLinearGroup.map f (uni x) = uni fun p => f (x p) := Units.ext (by
  ext a b
  show f ((uni x).val a b) = (uni fun p => f (x p)).val a b
  rw [uni_val, uni_val, map_add, one_ent]
  by_cases k : a.val < i ∧ i ≤ b.val
  · rw [blk_pos _ k, blk_pos _ k]
  · rw [blk_neg _ k, blk_neg _ k, map_zero])
theorem blk_add (x y : Blk n i → A) : blk (x + y) = blk x + blk y := by
  ext a b
  by_cases k : a.val < i ∧ i ≤ b.val
  · simp [blk_pos _ k]
  · simp [blk_neg _ k]
theorem uni_add (x y : Blk n i → A) : uni (x + y) = uni x * uni y := Units.ext (by
  show 1 + blk (x + y) = (1 + blk x) * (1 + blk y)
  simp only [blk_add, add_mul, mul_add, one_mul, mul_one, blk_mul, add_zero]
  abel)
theorem wt_le {c a b : Fin n} (k : ¬ (a.val < c.val + 1 ∧ c.val + 1 ≤ b.val)) : wt c a ≤ wt c b := by
  simp only [wt, Fin.le_def]
  split_ifs <;> omega
theorem rad_uni (c : Fin n) (x : Blk n (c.val + 1) → A) : SymplecticTransfer.Rad (wt c) (uni x).val := by
  intro a b h
  rw [uni_val, blk_neg, add_zero]
  rintro ⟨h1, h2⟩
  simp only [wt, Fin.le_def] at h
  split_ifs at h <;> omega
end mat
variable {e : G K n ≃ₜ* GK K n} (c : Fin n) (hE : IsAdelicModelComparison e)
include hE
theorem ent {w : Fin n → ℤ} {g : G K n} (h : e g ∈ adelicUnipotentRadical K (Fin n) w) (a b : Fin n) (l : w a ≤ w b) :
    g.val a b = (1 : Matrix (Fin n) (Fin n) (Ad K)) a b := by
  obtain ⟨h1, h2, h3⟩ := mem_adelicUnipotentRadical.1 h
  refine ad_ext (fun w => (ringEquivRealOfIsReal w.2).injective ?_) (fun w => (ringEquivComplexOfIsComplex w.2).injective ?_) ?_
  · have := h1 w a b l
    rw [((hE g).1 w)] at this
    exact this.trans (one_ent ((ringEquivRealOfIsReal w.2).toRingHom.comp (evI w.1)) a b).symm
  · have := h2 w a b l
    rw [((hE g).2.1 w)] at this
    exact this.trans (one_ent ((ringEquivComplexOfIsComplex w.2).toRingHom.comp (evI w.1)) a b).symm
  · have := h3 a b l
    rw [((hE g).2.2)] at this
    exact this.trans (one_ent (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)) a b).symm
theorem eq_uni {g : G K n} (h : e g ∈ adelicUnipotentRadical K (Fin n) (wt c)) :
    g = uni (i := c.val + 1) fun p => g.val p.1.1 p.1.2 := Units.ext (by
  ext a b
  show g.val a b = (uni _).val a b
  rw [uni_val]
  by_cases k : a.val < c.val + 1 ∧ c.val + 1 ≤ b.val
  · rw [blk_pos _ k, one_apply_ne (ne_of_blk k), zero_add]
  · rw [blk_neg _ k, add_zero]
    exact ent hE h a b (wt_le k))
theorem uni_rad (x : Blk n (c.val + 1) → Ad K) : e (uni x) ∈ adelicUnipotentRadical K (Fin n) (wt c) := mem_adelicUnipotentRadical.2
  ⟨fun w => by rw [(hE _).1 w, map_uni]; exact rad_uni c _, fun w => by rw [(hE _).2.1 w, map_uni]; exact rad_uni c _,
    by
      have h := map_uni (A := Ad K) (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K) : Ad K →+* FiniteAdeles₄ K) x
      have e2 : (e (uni x)).2 = uni fun p => (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K) : Ad K →+* FiniteAdeles₄ K) (x p) :=
        ((hE _).2.2).trans h
      rw [e2]
      exact rad_uni c _⟩
theorem unipotentOfBlock_mem_normOne (x : Blk n (c.val + 1) → Ad K) : e (uni x) ∈ G1 K (Fin n) :=
  mem_normOneSubgroup.2 (by rw [adelicDet_eq_one_of_mem_unipotentRadical (uni_rad c hE x), ideleNorm_one₂])
omit hE
theorem blk_cont {i : ℕ} (a b : Fin n) : Continuous fun x : Blk n i → Ad K => blk x a b := by
  by_cases k : a.val < i ∧ i ≤ b.val
  · simp only [blk_pos _ k]
    exact continuous_apply _
  · simp only [blk_neg _ k]
    exact continuous_const
theorem uni_cont {i : ℕ} : Continuous (uni : (Blk n i → Ad K) → G K n) := by
  refine SymplecticTransfer.cont_gl (fun a b => ?_) (fun a b => ?_)
  · exact continuous_const.add (blk_cont a b)
  · exact continuous_const.sub (blk_cont a b)
include hE
def Phi : (Blk n (c.val + 1) → Ad K) ≃ₜ (adelicUnipotentRadical K (Fin n) (wt c)).subgroupOf (G1 K (Fin n)) where
  toFun x := ⟨⟨e (uni x), unipotentOfBlock_mem_normOne c hE x⟩, Subgroup.mem_subgroupOf.2 (uni_rad c hE x)⟩
  invFun u := fun p => (e.symm u.1.1).val p.1.1 p.1.2
  left_inv x := funext fun p => by
    show (e.symm (e (uni x))).val p.1.1 p.1.2 = x p
    rw [e.symm_apply_apply, uni_ent]
  right_inv u := Subtype.ext (Subtype.ext (by
    have h : e (e.symm u.1.1) ∈ adelicUnipotentRadical K (Fin n) (wt c) := by
      rw [e.apply_symm_apply]; exact Subgroup.mem_subgroupOf.1 u.2
    show e (uni _) = _
    rw [← eq_uni c hE h, e.apply_symm_apply]))
  continuous_toFun := (e.continuous.comp uni_cont).subtype_mk _ |>.subtype_mk _
  continuous_invFun := continuous_pi fun p => (SymplecticTransfer.gl_entry_cont p.1.1 p.1.2).comp
    (e.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
theorem Phi_add (x y : Blk n (c.val + 1) → Ad K) : Phi c hE (x + y) = Phi c hE x * Phi c hE y :=
  Subtype.ext (Subtype.ext (by
    show e (uni (x + y)) = e (uni x) * e (uni y)
    rw [uni_add, map_mul]))
theorem Phi_mem (h1 : ∀ γ, e (GeneralLinearGroup.map (algebraMap K (Ad K)) γ) = rationalToAdelicGL₄ K _ γ)
    (a : Blk n (c.val + 1) → Ad K) :
    a ∈ AddSubgroup.pi Set.univ (fun _ : Blk n (c.val + 1) => AdeleRing.principalSubgroup (𝓞 K) K) ↔
      Phi c hE a ∈ (Γ1 K (Fin n)).subgroupOf _ := by
  rw [Subgroup.mem_subgroupOf, mem_Γ1]
  constructor
  · intro h
    have h' : ∀ p, ∃ b : K, algebraMap K (Ad K) b = a p := fun p => h p (Set.mem_univ p)
    choose b hb using h'
    refine ⟨uni b, ?_⟩
    rw [← h1, map_uni]
    simp only [hb]
    rfl
  · rintro ⟨γ, hγ⟩
    have : GeneralLinearGroup.map (algebraMap K (Ad K)) γ = uni a := e.injective ((h1 γ).trans hγ)
    intro p _
    exact ⟨γ.val p.1.1 p.1.2, (congrArg (fun g : G K n => g.val p.1.1 p.1.2) this).trans (uni_ent a p)⟩
end UnipotentRadicalParametrization
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace UnipotentRadicalParametrization
open GT.San
variable {K : Type} [Field K] [NumberField K] {n i : ℕ}
abbrev PS (K : Type) [Field K] [NumberField K] (n i : ℕ) : AddSubgroup (Blk n i → Ad K) :=
  AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 K) K
instance instBorelSpaceForallBlkAd : BorelSpace (Blk n i → Ad K) := ⟨rfl⟩
instance : Countable (PS K n i) :=
  Function.Injective.countable (f := fun y (p : Blk n i) =>
    (⟨y.1 p, y.2 p (Set.mem_univ p)⟩ : AdeleRing.principalSubgroup (𝓞 K) K))
    fun a b h => Subtype.ext (funext fun p => congrArg Subtype.val (congrFun h p))
variable (K n i) in
def ProductFundamentalDomain : Set (Blk n i → Ad K) := Set.univ.pi fun _ => D0 K
theorem DP_meas : MeasurableSet (ProductFundamentalDomain K n i) := by
  have : ProductFundamentalDomain K n i = ⋂ p, (fun x => x p) ⁻¹' D0 K := by
    ext x; simp [ProductFundamentalDomain, Set.mem_pi]
  rw [this]
  exact MeasurableSet.iInter fun p => (continuous_apply p).measurable D0_meas
theorem fdP (μ : Measure (Blk n i → Ad K)) : IsAddFundamentalDomain (PS K n i) (ProductFundamentalDomain K n i) μ := by
  refine IsAddFundamentalDomain.mk' DP_meas.nullMeasurableSet fun x => ?_
  choose c hc using fun p => exists_rep (x p)
  refine ⟨⟨fun p => algebraMap K (Ad K) (c p), fun p _ => ⟨c p, rfl⟩⟩, fun p _ => hc p, ?_⟩
  rintro ⟨y, hy⟩ h
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨c', e'⟩ : ∃ c' : K, algebraMap K (Ad K) c' = y p := hy p (Set.mem_univ p)
  have h' : algebraMap K (Ad K) c' + x p ∈ D0 K := by
    rw [e']
    exact h p (Set.mem_univ p)
  show y p = _
  rw [← e']
  exact congrArg (algebraMap K (Ad K)) (rep_unique h' (hc p))
theorem DP_compact : ∃ C : Set (Blk n i → Ad K), IsCompact C ∧ ProductFundamentalDomain K n i ⊆ C := by
  obtain ⟨C, hC, hs⟩ := D0_compact (K := K)
  exact ⟨Set.univ.pi fun _ => C, isCompact_univ_pi fun _ => hC, Set.pi_mono fun _ _ => hs⟩
end UnipotentRadicalParametrization
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace UnipotentRadicalParametrization
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rad_eq (c : Fin n) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ n K (wt c) = (adelicUnipotentRadical K (Fin n) (wt c)).subgroupOf (G1 K (Fin n)) :=
  Subgroup.ext fun u => by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h.map (RingHom.snd _ _)⟩,
    fun h a b hab => ?_⟩
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_)
    ((h.2.2 a b hab).trans ?_) <;> simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem exQ (c : Fin n) : ∃ ν E, SymplecticTransfer.IsQ (Γ1 K (Fin n)) ((adelicUnipotentRadical K (Fin n) (wt c)).subgroupOf (G1 K (Fin n))) ν E :=
  rad_eq (K := K) c ▸ LocalHarmonicAnalysis.StrongMultiplicityOne₂.quot (wt c)
theorem wt_mem (c b : Fin n) (h : c < b) : (adelicUnipotentRadical K (Fin n) (wt c)).subgroupOf (G1 K (Fin n)) ∈ 𝒩 K (Fin n) :=
  ⟨c, ⟨b, h⟩, rfl⟩
variable {e : G K n ≃ₜ* GK K n}
theorem cusp_to (hE : IsAdelicModelComparison e) (h1 : ∀ γ, e (GeneralLinearGroup.map (algebraMap K (Ad K)) γ) = rationalToAdelicGL₄ K _ γ)
    {φ : GK K n → ℂ} (hφ : IsCuspForm fun g => φ (e g)) : SymplecticTransfer.Cuspidal (Γ1 K (Fin n)) (𝒩 K (Fin n)) (res1 φ) := by
  rintro U ⟨c, ⟨b, hb⟩, rfl⟩ ν E ⟨hν, hF, -, -⟩ g
  obtain ⟨μ, a1, a2, a3⟩ := GT.Cus.transfer (Phi c hE) (Phi_add c hE) (PS K n (c.val + 1))
    ((Γ1 K (Fin n)).subgroupOf _) (Phi_mem c hE h1) ν E hν hF
  refine (a3.setIntegral_preimage_emb (Phi c hE).measurableEmbedding _ E).symm.trans ?_
  have hc : c.val + 1 < n := by
    have := Fin.lt_def.1 hb
    omega
  refine Eq.trans ?_ (hφ.cusp (c.val + 1) (by omega) hc μ _ a2 (e.symm g.1))
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show φ (e (uni x) * g.1) = φ (e (uni x * e.symm g.1))
  rw [map_mul, e.apply_symm_apply]
theorem setIntegral_unipotentOfBlock_mul_normOne_eq_zero (hE : IsAdelicModelComparison e) (hS : FundamentalDomainCuspidalityTest) (h1 : ∀ γ, e (GeneralLinearGroup.map (algebraMap K (Ad K)) γ) = rationalToAdelicGL₄ K _ γ)
    {φ : GK K n → ℂ} (hφ : Cb φ) (c b : Fin n) (hb : c < b) (μ : Measure (Blk n (c.val + 1) → Ad K)) [μ.IsAddHaarMeasure]
    (D : Set (Blk n (c.val + 1) → Ad K)) (hD : IsAddFundamentalDomain (PS K n (c.val + 1)) D μ) (y : G1 K (Fin n)) :
    ∫ x in D, φ (e (uni x) * y.1) ∂μ = 0 := by
  obtain ⟨ν, E, q⟩ := exQ (K := K) c
  have h0 := hφ.cusp _ (wt_mem c b hb) ν E q y
  obtain ⟨hν, hF, -, -⟩ := q
  obtain ⟨μ₀, a1, a2, a3⟩ := GT.Cus.transfer (Phi c hE) (Phi_add c hE) (PS K n (c.val + 1))
    ((Γ1 K (Fin n)).subgroupOf _) (Phi_mem c hE h1) ν E hν hF
  have f0 : ∫ x in Phi c hE ⁻¹' E, φ (e (uni x) * y.1) ∂μ₀ = 0 :=
    (a3.setIntegral_preimage_emb (Phi c hE).measurableEmbedding (fun u => res1 φ (u.1 * y)) E).trans h0
  refine ((hS K n (c.val + 1)).2 μ₀ μ _ D a2 hD).2.2 _ (hφ.cont.comp ((e.continuous.comp uni_cont).mul continuous_const))
    (fun a x => ?_) f0
  show φ (e (uni ((fun p => algebraMap K (Ad K) (a p)) + x)) * y.1) = φ (e (uni x) * y.1)
  rw [uni_add, map_mul, ← map_uni (algebraMap K (Ad K)) a, h1, mul_assoc]
  exact hφ.inv _ _
end UnipotentRadicalParametrization
open UnipotentRadicalParametrization
theorem sanDom : FundamentalDomainCuspidalityTest := fun F _ _ n i => by
  refine ⟨⟨Measure.addHaar, ProductFundamentalDomain F n i, inferInstance, fdP _⟩, fun μ μ' _ _ D D' hD hD' => ?_⟩
  have e : μ D = μ (ProductFundamentalDomain F n i) := hD.measure_eq (fdP μ)
  obtain ⟨C, hC, hs⟩ := DP_compact (K := F) (n := n) (i := i)
  have hμ : μ ≠ 0 := fun h0 => by
    have := isOpen_univ.measure_pos μ Set.univ_nonempty
    simp [h0] at this
  refine ⟨pos_iff_ne_zero.2 (hD.measure_ne_zero hμ), e ▸ (measure_mono hs).trans_lt hC.measure_lt_top, fun f _ hf h => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : NNReal, μ' = c • μ := ⟨_, Measure.isAddLeftInvariant_eq_smul μ' μ⟩
  have h2 : IsAddFundamentalDomain (PS F n i) D' μ :=
    hD'.mono (Measure.absolutelyContinuous_isAddHaarMeasure μ μ')
  have h3 := hD.setIntegral_eq h2 (f := f) (by
    rintro ⟨y, hy⟩ x
    have h' : ∀ p, ∃ b : F, algebraMap F (Ad F) b = y p := fun p => hy p (Set.mem_univ p)
    choose a ha using h'
    have : y = fun p => algebraMap F (Ad F) (a p) := funext fun p => (ha p).symm
    subst this
    exact hf a x)
  rw [hc, Measure.restrict_smul, integral_smul_nnreal_measure, ← h3, h, smul_zero]
theorem isoC : AdelicModelFunctionTransfer := fun hB K _ _ n e φ hE hφ => by
  obtain ⟨h1, -, -, -, h5, -⟩ := hB K n e hE
  refine ⟨(hφ.cont.comp e.symm.continuous).congr fun g => ?_, fun γ g => ?_, fun z => ?_, ?_, cusp_to hE h1 hφ, ?_⟩
  · show φ (e (e.symm g)) = φ g
    rw [e.apply_symm_apply]
  · have : φ (e (_ * e.symm g)) = φ (e (e.symm g)) := hφ.inv γ (e.symm g)
    rwa [map_mul, h1, e.apply_symm_apply] at this
  · obtain ⟨z', hz⟩ := h5 z
    obtain ⟨c, hc⟩ := hφ.cen z'
    refine ⟨c, fun g => ?_⟩
    have : φ (e (blockScalarDiagonal n z' * e.symm g)) = c * φ (e (e.symm g)) := hc _
    rwa [map_mul, hz, e.apply_symm_apply] at this
  · obtain ⟨C, hC⟩ := hφ.bdd
    refine ⟨C, fun g => ?_⟩
    have : ‖φ (e (e.symm g))‖ ≤ C := hC _
    rwa [e.apply_symm_apply] at this
  · intro h
    refine hφ.ne (funext fun g => ?_)
    show φ (e g) = 0
    rw [h]
    rfl
theorem isoD : AdelicModelCuspidalityTransfer := fun hB hS K _ _ n e φ hE hφ => by
  obtain ⟨h1, -, -, -, -, h6⟩ := hB K n e hE
  refine ⟨hφ.cont.comp e.continuous, fun γ g => ?_, fun z => ?_, ?_, ?_, ?_⟩
  · show φ (e (_ * g)) = φ (e g)
    rw [map_mul, h1]
    exact hφ.inv γ _
  · obtain ⟨z', hz⟩ := h6 z
    obtain ⟨c, hc⟩ := hφ.cen z'
    exact ⟨c, fun g => by
      show φ (e (blockScalarDiagonal n z * g)) = c * φ (e g)
      rw [map_mul, hz, hc]⟩
  · obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => hC _⟩
  · intro i i0 iN μ _ D hD g
    obtain ⟨c, rfl⟩ : ∃ c : Fin n, i = c.val + 1 := ⟨⟨i - 1, by omega⟩, by simp only; omega⟩
    obtain ⟨k, hk⟩ := hφ.cen (aI (tG (e g)))
    have h := setIntegral_unipotentOfBlock_mul_normOne_eq_zero hE hS h1 hφ c ⟨c.val + 1, iN⟩ (Fin.lt_def.2 (by simp)) μ D hD (pj (e g))
    have : ∀ x : Blk n (c.val + 1) → Ad K, φ (e (uni x * g)) = k * φ (e (uni x) * (pj (e g)).1) := fun x => by
      have a : e (uni x * g) = scA (aI (tG (e g))) * (e (uni x) * (pj (e g)).1) := by
        rw [map_mul, ← mul_assoc, AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc, adelicScalar_mul_normOneProj]
      rw [a, hk]
    show ∫ x in D, φ (e (uni x * g)) ∂μ = 0
    simp only [this]
    rw [integral_const_mul, h, mul_zero]
  · intro h
    exact hφ.ne (funext fun g => by simpa using congrFun h (e.symm g))
end RamanujanSelberg
end
end
