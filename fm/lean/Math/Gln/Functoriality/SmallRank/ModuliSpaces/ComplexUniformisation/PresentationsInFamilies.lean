import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RealPresentations
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodFibres
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ContinuousFamiliesWeilPairing
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.ProjectiveModules
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex Filter Topology
open scoped Real
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace «un-hol»
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (CF val mkExp psh psh_val fib_ext P_over LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D}
theorem embVNsmul (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : archimedeanEmbeddingVector₂ (n • y) = n • archimedeanEmbeddingVector₂ y := by ext w j; simp [archimedeanEmbeddingVector₂]
theorem embXNsmul (x : GUa F) (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : twistedRationalEmbedding c x (n • y) = n • twistedRationalEmbedding c x y := by
  simp only [twistedRationalEmbedding]
  rw [← map_nsmul, ← Matrix.mulVec_smul]; congr 2; ext j; simp [rationalToAdelicVector₂]
structure Fib {T : Type} [CommRing T] (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (σ : T →+* ℂ) (lam : Fin (2 * c.D.g) → Fin c.D.g → ℂ)
    (exz : (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A)) : Type 1 where
  o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ
  g : o'.X.A ⟶ o.X.A
  bc : o.IsNaiveObjectBaseChange₃ σ o' g
  d' : o'.X.Lie
  ℓ : d'.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)
  ex : d'.V →+ o'.X.P ℂ
  exp : UnitaryShimuraModels.PeriodMap₃.IsExp o'.X d' ex
  ker : ∀ v, ex v = 0 ↔ ℓ v ∈ Submodule.span ℤ (Set.range lam)
  ind : LinearIndependent ℝ lam
  val : ∀ v, (ex v).1 ≫ g = exz (ℓ v)
theorem exists_period_family_fibres₂ (per : UniformisationInFamilies) (hob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) {T : Type} [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (d : o.X.Lie)
    (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A))
      (lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ),
      (∀ r, DifferentiableOn ℂ (lam r) (Metric.ball 0 ch.r)) ∧
      (∀ w : Metric.ball (0 : Fin n → ℂ) ch.r → Fin c.D.g → ℂ, Continuous w → CF fun z => exz z.1 (w z)) ∧
      ∀ z ∈ Metric.ball 0 ch.r, Nonempty (Fib o (ch.σ z).toRingHom (fun r => lam r z) (exz z)) := by
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := per T n _ o.X d b σ₀
  refine ⟨ch, exz, lam, h1, fun w hw z₀ U h0 => ?_, fun z hz => ?_⟩
  · have hc : Continuous fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z) := continuous_subtype_val.prodMk hw
    have ho := (h2 U 0).1
    have he : ∀ᶠ z in 𝓝 z₀, ⊤ ≤ exz z.1 (w z) ⁻¹ᵁ U :=
      (hc.continuousAt.eventually_mem (ho.mem_nhds ⟨z₀.2, h0⟩)).mono fun z h => h.2
    refine ⟨he, fun φ => ?_⟩
    obtain ⟨G, hG, hv⟩ := (h2 U φ).2
    have := ContinuousAt.comp (f := fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z))
      (hG.continuousOn.continuousAt (ho.mem_nhds ⟨z₀.2, h0⟩)) hc.continuousAt
    refine this.congr (he.mono fun z h => ?_)
    show G (z.1, w z) = val _ U φ
    rw [val, dif_pos h, hv z.1 _ h z.2]
  · obtain ⟨o', g, bc⟩ := (hob c.k c.D T ℂ (ch.σ z).toRingHom).1 i o
    obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ _ o'.X
    obtain ⟨b', tan⟩ := _root_.UnitaryShimuraModels.Om.tan_ex bc.1 d d' b
    obtain ⟨e, ℓ, hU, hL, h4, h5, h6⟩ := h3 z hz o'.X g d' b' bc.1 fun j => tan _ _ _ _ j
    obtain ⟨ex, e1, e2, e3⟩ := mkExp hU hL
    exact ⟨⟨o', g, bc, d', ℓ, ex, e1, e3, h5, fun v => by rw [e2, h6]⟩⟩
theorem torsion_sections_eq_of_eq_at_point₂ {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z] {T : Type} [CommRing T] [Algebra ℂ T]
    {g : ℕ} {X : AbS T g} {σ : Z → (T →+* ℂ)} (s s' : ∀ z, X.Pt (spm (σ z))) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, m • s z = 0) (h' : ∀ z, m' • s' z = 0) (hs : CF fun z => (s z).1) (hs' : CF fun z => (s' z).1)
    (z₀ : Z) (h0 : (s z₀).1 = (s' z₀).1) (z : Z) : (s z).1 = (s' z).1 :=
  congrArg Subtype.val (_root_.UnitaryShimuraModels.PeriodMap₃.torsion_continuity Z T g X σ s s' (m * m') (Nat.mul_pos hm hm')
    (fun z => by rw [mul_comm, mul_smul, h, smul_zero]) (fun z => by rw [mul_smul, h', smul_zero]) hs hs' z₀
    (Subtype.ext h0) z)
theorem presentation_spreads_over_connected_family₂ {T : Type} [CommRing T] [Algebra ℂ T] [IsNoetherianRing T] {Z : Type} [TopologicalSpace Z]
    [PreconnectedSpace Z] {o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {σ : Z → (T →ₐ[ℂ] ℂ)} (hσ : ∀ t, Continuous fun z => σ z t)
    {lam : Z → Fin (2 * c.D.g) → Fin c.D.g → ℂ} (hl : ∀ r, Continuous fun z => lam z r)
    {exz : Z → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A)} (hx : ∀ w : Z → Fin c.D.g → ℂ, Continuous w → CF fun z => exz z (w z))
    (Fb : ∀ z, Fib o (σ z).toRingHom (lam z) (exz z)) (z₀ : Z) {x : GUa F} {K₀ q}
    (h : Pres c (Fb z₀).o' (Fb z₀).d' (Fb z₀).ex x K₀ q) :
    ∃ cr : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin (2 * c.D.g) → ℝ), ∀ z, ∃ K,
      Pres c (Fb z).o' (Fb z).d' (Fb z).ex x K q ∧ ∀ u, (Fb z).ℓ (K u) = LL (lam z) (cr u) := by
  let L₀ := LinearEquiv.ofBijective _ (LL_bijective_of_linearIndependent (Fb z₀).ind)
  let cr := L₀.symm.toLinearMap ∘ₗ ((Fb z₀).ℓ.restrictScalars ℝ).toLinearMap ∘ₗ K₀
  let K : ∀ z, (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fb z).d'.V := fun z =>
    ((Fb z).ℓ.restrictScalars ℝ).symm.toLinearMap ∘ₗ (LL (lam z)) ∘ₗ cr
  have hJ : ∀ z u, (Fb z).ℓ (K z u) = LL (lam z) (cr u) := fun z u => (Fb z).ℓ.apply_symm_apply _
  have h0 : ∀ u, K z₀ u = K₀ u := fun u => (Fb z₀).ℓ.injective ((hJ z₀ u).trans (L₀.apply_symm_apply _))
  have hk : ∀ z y, (Fb z).ex (K z (archimedeanEmbeddingVector₂ y)) = 0 ↔ twistedRationalEmbedding c x y ∈ c.D.Λ := fun z y => by
    rw [← h.ker, ← h0, (Fb z).ker, (Fb z₀).ker, hJ, hJ, linearCombination_mem_span_iff (Fb z).ind, linearCombination_mem_span_iff (Fb z₀).ind]
  have ht : ∀ z {n : ℕ} {y}, n • twistedRationalEmbedding c x y ∈ c.D.Λ → n • (Fb z).ex (K z (archimedeanEmbeddingVector₂ y)) = 0 := fun z n y hn => by
    rw [← map_nsmul, ← map_nsmul, ← embVNsmul, hk, embXNsmul]; exact hn
  have hc : ∀ y, CF fun z => ((Fb z).ex (K z (archimedeanEmbeddingVector₂ y))).1 ≫ (Fb z).g := fun y => by
    simp only [Fib.val, hJ]
    refine hx _ ?_
    simp only [Fintype.linearCombination_apply]
    exact continuous_finsetSum _ fun r _ => (hl r).const_smul (cr (archimedeanEmbeddingVector₂ y) r)
  have hc' : ∀ y, CF fun z => (psh (Fb z).bc.1 ((Fb z).ex (K z (archimedeanEmbeddingVector₂ y)))).1 := fun y => by
    simp only [psh_val]; exact hc y
  have hsec : ∀ (P : o.X.Pt (𝟙 _)) (n : ℕ) y, 0 < n → n • P = 0 →
      ((Fb z₀).ex (K z₀ (archimedeanEmbeddingVector₂ y))).1 ≫ (Fb z₀).g = spm (σ z₀).toRingHom ≫ P.1 →
      ∀ z, ((Fb z).ex (K z (archimedeanEmbeddingVector₂ y))).1 ≫ (Fb z).g = spm (σ z).toRingHom ≫ P.1 := fun P n y hn hP e z => by
    obtain ⟨m, hm, hm'⟩ := c.D.tors (twistedRationalEmbedding c x y)
    have := torsion_sections_eq_of_eq_at_point₂ (fun z => psh (Fb z).bc.1 ((Fb z).ex (K z (archimedeanEmbeddingVector₂ y))))
      (fun z => Pt.res o.X (spm (σ z).toRingHom) (Category.comp_id _) P) hm hn
      (fun z => by rw [← map_nsmul, ht z hm', map_zero]) (fun z => by rw [← map_nsmul, hP, map_zero]) (hc' y)
      ((_root_.UnitaryShimuraModels.PeriodMap₃.continuousFamilyCalculus_holds Z).1 _ _ P.1 _ ((_root_.UnitaryShimuraModels.PeriodMap₃.continuousFamilyCalculus_holds Z).2 T (fun z => (σ z).toRingHom) hσ)) z₀
      ((psh_val _ _).trans e) z
    exact (psh_val _ _).symm.trans this
  have hcr : Function.Bijective cr := L₀.symm.bijective.comp (((Fb z₀).ℓ.restrictScalars ℝ).bijective.comp h.bij)
  refine ⟨cr, fun z => ⟨K z, ⟨(Fb z).exp, ((Fb z).ℓ.restrictScalars ℝ).symm.bijective.comp
    ((LL_bijective_of_linearIndependent (Fb z).ind).comp hcr), hk z, fun v hv => ?_, fun a y => ?_, fun j y e => ?_, fun s y e => ?_,
    fun m y y' hm e e' => ?_⟩, hJ z⟩⟩
  · obtain ⟨t, ht'⟩ := (LL_bijective_of_linearIndependent (Fb z).ind).2 ((Fb z).ℓ v)
    rw [(Fb z).ker, ← ht', linearCombination_mem_span_iff (Fb z).ind, ← linearCombination_mem_span_iff (Fb z₀).ind] at hv
    obtain ⟨y, hy'⟩ := h.onto ((Fb z₀).ℓ.symm (LL (lam z₀) t)) (by
      rw [(Fb z₀).ker, LinearEquiv.apply_symm_apply]; exact hv)
    refine ⟨y, (Fb z).ℓ.injective ?_⟩
    rw [hJ, ← ht']
    congr 1
    apply (LL_bijective_of_linearIndependent (Fb z₀).ind).1
    rw [← hJ, h0, hy', LinearEquiv.apply_symm_apply]
  · obtain ⟨m, hm, hm'⟩ := c.D.tors (twistedRationalEmbedding c x y)
    obtain ⟨n, hn, hn'⟩ := c.D.tors (twistedRationalEmbedding c x fun j => (c.eO a : F) * y j)
    have hv : ∀ z (p : (Fb z).o'.X.P ℂ), (_root_.UnitaryShimuraModels.orderActionOnPoints (Fb z).o'.ι a p).1 ≫ (Fb z).g =
        (p.1 ≫ (Fb z).g) ≫ Hom.m (End.h (o.ι a)) :=
      fun z p => by rw [Hom.app_val, Category.assoc, (Fb z).bc.2.1, Category.assoc]
    have := torsion_sections_eq_of_eq_at_point₂ (fun z => psh (Fb z).bc.1 ((Fb z).ex (K z (archimedeanEmbeddingVector₂ fun j => (c.eO a : F) * y j))))
      (fun z => psh (Fb z).bc.1 (_root_.UnitaryShimuraModels.orderActionOnPoints (Fb z).o'.ι a ((Fb z).ex (K z (archimedeanEmbeddingVector₂ y))))) hn hm
      (fun z => by rw [← map_nsmul, ht z hn', map_zero])
      (fun z => by rw [← map_nsmul, ← map_nsmul, ht z hm', map_zero, map_zero]) (hc' _)
      (by simp only [psh_val, hv]; exact (_root_.UnitaryShimuraModels.PeriodMap₃.continuousFamilyCalculus_holds Z).1 _ _ _ _ (hc y)) z₀
      (by rw [h0, h0, h.lin]) z
    rw [psh_val, psh_val] at this
    exact Subtype.ext (fib_ext (Fb z).bc.1 (P_over _) (P_over _) this)
  · have := hsec (o.u.P j) i.n y (by have := i.hn; omega) (o.u.P_torsion j)
      (by rw [h0, h.P j y e]; exact (Fb z₀).bc.2.2.2.1 j) z
    exact fib_ext (Fb z).bc.1 (P_over _) ((Fb z).o'.u.P j).2 (this.trans ((Fb z).bc.2.2.2.1 j).symm)
  · have := hsec (o.Q s) i.m y i.hm (o.Q_tors s) (by rw [h0, h.Q s y e]; exact (Fb z₀).bc.2.2.2.2 s) z
    exact fib_ext (Fb z).bc.1 (P_over _) ((Fb z).o'.Q s).2 (this.trans ((Fb z).bc.2.2.2.2 s).symm)
  · exact _root_.UnitaryShimuraModels.PeriodMap₃.weilPairing_continuity Z T _ o.X o.u.pol σ (fun z => (Fb z).o'.X) (fun z => (Fb z).g)
      (fun z => (Fb z).o'.u.pol) (fun z => (Fb z).ex (K z (archimedeanEmbeddingVector₂ y))) (fun z => (Fb z).ex (K z (archimedeanEmbeddingVector₂ y'))) m hm
      o.u.pol_isInvertible (fun z => (Fb z).bc.1) (fun z => (Fb z).bc.2.2.1) (fun z => ht z e) (fun z => ht z e')
      (hc y) (hc y') z₀ _ (by rw [h0, h0]; exact h.weil m y y' hm e e') z
end «un-hol»
end MiddleDegreeVanishing
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open scoped ComplexOrder TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace «un-hol»
section
open _root_.UnitaryShimuraModels (Sp spm)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D}
theorem isUnit_discriminant₂ (c : UnitarySimilitudeSetting F) : IsUnit (c.sC c.D.dis) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have h1 : c.D.dis = 0 := c.sC_inj (by rw [h, map_zero])
  simp only [MiddleDegreeVanishing.SG.Dat.dis, mul_eq_zero, Int.cast_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    Finset.mem_erase] at h1
  rcases h1 with h1 | ⟨j, j', ⟨hne, -⟩, h1⟩
  · exact c.D.dZ_ne_zero h1
  · exact hne (c.D.sep (sub_eq_zero.1 h1)).symm
theorem exists_fibre_point_with_level (lv : MiddleDegreeVanishing.SG.LevelStructureCalculus) (S : MiddleDegreeVanishing.SG.Sh i c.sC) {o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {yz : Sp ℂ ⟶ S.X}
    (hc : yz ≫ S.c = S.pt (RingHom.id ℂ) o') : ∃ p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC, MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o' := by
  have h1 : o'.Adm ((RingHom.id ℂ).comp c.sC) := (S.adm (RingHom.id ℂ) o' Function.injective_id).1 ⟨yz, hc⟩
  exact ((lv c.k c.D ℂ c.sC i (isUnit_discriminant₂ c)).1 o').1 (by simpa using h1)
theorem unitMap (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F) (w : InfinitePlace F) : IsUnit (γ.val.map w.embedding).det := by
  have h : IsUnit γ.val.det := (Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit
  have := h.map w.embedding
  rwa [RingHom.map_det] at this
theorem complexStructure_translated_frame₂ {V : Type} [AddCommGroup V] [Module ℂ V] {Z' : UniformisedCompactification.Frame₃ F} (hZ' : UniformisedCompactification.IsNeg Z') {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F}
    (hγ : γ ∈ GUq F) {K K' : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] V}
    (hK : ∀ u, K (fun w => γ.val.map w.embedding *ᵥ u w) = K' u)
    (hJ : ∀ u, K' (fun w => FrameComplexStructure₄ Z' w *ᵥ u w) = -(I • K' u)) (u : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    K (fun w => FrameComplexStructure₄ (UniformisedCompactification.actF γ.val Z') w *ᵥ u w) = -(I • K u) := by
  obtain ⟨c₀, hc0, hcf⟩ := hγ
  have hG : ∀ w : InfinitePlace F, γ.val.map w.embedding * (γ.val.map w.embedding)⁻¹ = 1 := fun w =>
    Matrix.mul_nonsing_inv _ (unitMap γ w)
  let u' : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ := fun w => (γ.val.map w.embedding)⁻¹ *ᵥ u w
  have e1 : (fun w => FrameComplexStructure₄ (UniformisedCompactification.actF γ.val Z') w *ᵥ u w) =
      fun w => γ.val.map w.embedding *ᵥ (FrameComplexStructure₄ Z' w *ᵥ u' w) := by
    funext w
    rw [complexStructure_smul_eq_conj Z' w hc0.ne' hcf (unitMap γ w) (isUnitForm hZ' w), ← mulVec_mulVec, ← mulVec_mulVec]
  have e2 : u = fun w => γ.val.map w.embedding *ᵥ u' w := by
    funext w
    simp only [u']
    rw [mulVec_mulVec, hG, one_mulVec]
  rw [e1, hK, hJ, ← hK]
  conv_rhs => rw [e2]
theorem fibPt (uniformisationExists₄ : UniformisationExists₃) (unsurj : UniformisationSurjective₄) (uniff : UnIff) (ent : MiddleDegreeVanishing.SG.Entry) (lv : MiddleDegreeVanishing.SG.LevelStructureCalculus) (pcmp : PresCmp)
    {s : ℚ} (hs : s ≠ 0) (pof : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F)
      (i : MiddleDegreeVanishing.SG.Lev c.D) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (d : o.X.Lie)
      (ex : d.V →+ o.X.P ℂ), UniformisedCompactification.IsNeg Z → IsUniformisedBy₄ c p Z x → MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o → UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex →
      ∃ K q, 0 < q * s ∧ Pres c o d ex x K q ∧ ∀ u, K (fun w => FrameComplexStructure₄ Z w *ᵥ u w) = -(I • K u))
    (hU : UnitaryLift.Unr F) (S : MiddleDegreeVanishing.SG.Sh i c.sC) {o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {yz : Sp ℂ ⟶ S.X} (h1 : yz ≫ S.f = 𝟙 _)
    (hc : yz ≫ S.c = S.pt (RingHom.id ℂ) o') {d' : o'.X.Lie} {ex : d'.V →+ o'.X.P ℂ} {x₀ : GUa F} {K q₀}
    (hP : Pres c o' d' ex x₀ K q₀) (hq : 0 < q₀ * s) :
    ∃ Zc : UniformisedCompactification.Frame₃ F, UniformisedCompactification.IsNeg Zc ∧ (∀ u, K (fun w => FrameComplexStructure₄ Zc w *ᵥ u w) = -(I • K u)) ∧
      ∀ h : UniformisedCompactification.PlacewiseMatrixTwo F, (∀ w, IsUnit (h w).det) → PtOf c i S (UniformisedCompactification.changeFrame₃ Zc h) x₀ yz := by
  obtain ⟨p, hp⟩ := exists_fibre_point_with_level lv S hc
  obtain ⟨Z', x', hZ', hUn'⟩ := uniformisationExists₄ F c p hU
  obtain ⟨K', q', hq', hP', hJ'⟩ := pof F c i p o' Z' x' d' ex hZ' hUn' hp hP.exp
  have hqq : 0 < q₀ * q' := by
    have h2 := mul_pos hq hq'
    rw [show q₀ * s * (q' * s) = q₀ * q' * (s * s) by ring] at h2
    exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hs)).1 h2
  obtain ⟨γ, hγ, δ, hδ, hx, hK⟩ := pcmp F c i o' d' ex x₀ x' K K' q₀ q' hP hP' hqq
  refine ⟨UniformisedCompactification.actF γ.val Z', ?_, complexStructure_translated_frame₂ hZ' hγ hK hJ', fun h hh => ?_⟩
  · have e : UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z') (fun _ => 1) = UniformisedCompactification.actF γ.val Z' := by
      funext w; simp only [UniformisedCompactification.changeFrame₃, Matrix.mul_one]
    rw [← e]
    exact negAct hZ' hγ fun _ => by simp
  · have hneg := negAct hZ' hγ hh
    obtain ⟨p'', hUn''⟩ := unsurj F c _ x₀ hneg
    obtain ⟨u'', hu''⟩ := ent c.k c.D ℂ c.sC i p''
    have rel : MiddleDegreeVanishing.SG.Rel δ p p'' := (uniff F c p p'' Z' _ x' x₀ δ hZ' hneg hUn' hUn'').2
      ⟨γ, hγ, ⟨h, Finset.prod_ne_zero_iff.2 fun w _ => (hh w).ne_zero, rfl⟩, hx⟩
    have iso := ((lv c.k c.D ℂ c.sC i (isUnit_discriminant₂ c)).2.2 p p'' o' u'' hp hu'').2 ⟨δ, hδ, rel⟩
    exact ⟨h1, p'', u'', hu'', hUn'', hc.trans ((S.pt_iff (RingHom.id ℂ) o' u'').2 iso)⟩
end
section
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.PeriodMap₃ (CF LL)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D}
theorem specMap_comp₂ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  simp only [spm]; rw [← Spec.map_comp]; rfl
theorem spmId {R : Type} [CommRing R] : spm (RingHom.id R) = 𝟙 (Sp R) := by simp [spm]
theorem negChg {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) {h : UniformisedCompactification.PlacewiseMatrixTwo F} (hh : ∀ w, IsUnit (h w).det) :
    UniformisedCompactification.IsNeg (UniformisedCompactification.changeFrame₃ Z h) := by
  have e : UniformisedCompactification.actF (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val Z = Z := by
    funext w; simp [UniformisedCompactification.actF]
  have := negAct hZ (one_mem (GUq F)) hh
  rwa [e] at this
theorem ptFib {S : MiddleDegreeVanishing.SG.Sh i c.sC} {T : Type} [CommRing T] [Algebra ℂ T] {y : Sp T ⟶ S.X}
    (hy : y ≫ S.f = spm (algebraMap ℂ T)) {o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} (ho : y ≫ S.c = S.pt (algebraMap ℂ T) o)
    (σ : T →ₐ[ℂ] ℂ) {o' g} (bc : o.IsNaiveObjectBaseChange₃ σ.toRingHom o' g) :
    (spm σ.toRingHom ≫ y) ≫ S.f = 𝟙 _ ∧ (spm σ.toRingHom ≫ y) ≫ S.c = S.pt (RingHom.id ℂ) o' := by
  have e : σ.toRingHom.comp (algebraMap ℂ T) = RingHom.id ℂ := RingHom.ext fun a => σ.commutes a
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, hy, ← specMap_comp₂, e, spmId]
  · have h2 := S.pt_bc (algebraMap ℂ T) σ.toRingHom o o' g bc
    rw [e] at h2
    rw [h2, Category.assoc, ho]
theorem chartEx (per : UniformisationInFamilies) {T : Type} [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] {g : ℕ} (X : AbS ℂ g) (σ₀ : T →ₐ[ℂ] ℂ) :
    Nonempty (Chart T n σ₀) := by
  obtain ⟨⟨d⟩, hd⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ _ X
  obtain ⟨X', gA, hb⟩ := _root_.UnitaryShimuraModels.bcEx_holds ℂ T (algebraMap ℂ T) g X
  obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T _ X'
  obtain ⟨e, -⟩ := _root_.UnitaryShimuraModels.Om.tan_e hb d d'
  have h1 : Module.finrank ℂ d.V = g := by
    have := hd d ⟨⊥, Ideal.isPrime_bot⟩
    rwa [Module.rankAtStalk_eq_finrank_of_free] at this
  obtain ⟨ch, -⟩ := per T n g X' d' ((Algebra.TensorProduct.basis T (Module.finBasisOfFinrankEq ℂ d.V h1)).map e) σ₀
  exact ⟨ch⟩
theorem core (per : UniformisationInFamilies) (hob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (uniformisationExists₄ : UniformisationExists₃) (unsurj : UniformisationSurjective₄) (uniff : UnIff) (ent : MiddleDegreeVanishing.SG.Entry)
    (lv : MiddleDegreeVanishing.SG.LevelStructureCalculus) (pof : PresOf) (pcmp : PresCmp) (hU : UnitaryLift.Unr F) (S : MiddleDegreeVanishing.SG.Sh i c.sC) {T : Type} [CommRing T]
    [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    {y : Sp T ⟶ S.X} (hy : y ≫ S.f = spm (algebraMap ℂ T)) {o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T}
    (ho : y ≫ S.c = S.pt (algebraMap ℂ T) o) (d : o.X.Lie) (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (x : GUa F) (v : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F), DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
      ∀ z ∈ Metric.ball 0 ch.r, UniformisedCompactification.IsNeg (v z) ∧ PtOf c i S (v z) x (spm (ch.σ z).toRingHom ≫ y) := by
  obtain ⟨s, hs, pof'⟩ := pof
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℂ T
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := exists_period_family_fibres₂ per hob n o d b σ₀
  let Zb := Metric.ball (0 : Fin n → ℂ) ch.r
  have : PreconnectedSpace Zb := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  let Fb := fun z : Zb => (h3 z.1 z.2).some
  let z₀ : Zb := ⟨0, Metric.mem_ball_self ch.pos⟩
  obtain ⟨-, e2⟩ := ptFib hy ho (ch.σ 0) (Fb z₀).bc
  obtain ⟨p, hp⟩ := exists_fibre_point_with_level lv S e2
  obtain ⟨Z₀, x₀, hZ₀, hUn₀⟩ := uniformisationExists₄ F c p hU
  obtain ⟨K₀, q₀, hq, hP₀, -⟩ := pof' F c i p _ Z₀ x₀ (Fb z₀).d' (Fb z₀).ex hZ₀ hUn₀ hp (Fb z₀).exp
  obtain ⟨cr, hcr⟩ := presentation_spreads_over_connected_family₂ (σ := fun z : Zb => ch.σ z) (lam := fun z r => lam r z.1) (exz := fun z => exz z.1)
    (fun t => (ch.hol t).continuousOn.domRestrict) (fun r => (h1 r).continuousOn.domRestrict) h2 Fb z₀ hP₀
  let jR : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) := fun z => (LL fun r => lam r z) ∘ₗ cr
  have hjR : ∀ u, DifferentiableOn ℂ (fun z => jR z u) (Metric.ball 0 ch.r) := fun u => by
    simp only [jR, LinearMap.comp_apply, Fintype.linearCombination_apply]
    exact DifferentiableOn.fun_sum fun r _ => (h1 r).const_smul (cr u r)
  have key : ∀ z, z ∈ Metric.ball 0 ch.r → ∃ Zc : UniformisedCompactification.Frame₃ F, UniformisedCompactification.IsNeg Zc ∧
      (∀ u, jR z (fun w => FrameComplexStructure₄ Zc w *ᵥ u w) = -(I • jR z u)) ∧ Function.Injective (jR z) ∧
      ∀ h : UniformisedCompactification.PlacewiseMatrixTwo F, (∀ w, IsUnit (h w).det) → PtOf c i S (UniformisedCompactification.changeFrame₃ Zc h) x₀ (spm (ch.σ z).toRingHom ≫ y) := by
    intro z hz
    obtain ⟨K, hP, hJ⟩ := hcr ⟨z, hz⟩
    obtain ⟨f1, f2⟩ := ptFib hy ho (ch.σ z) (Fb ⟨z, hz⟩).bc
    obtain ⟨Zc, n1, n2, n3⟩ := fibPt uniformisationExists₄ unsurj uniff ent lv pcmp hs pof' hU S f1 f2 hP hq
    have hjk : ∀ u, jR z u = (Fb ⟨z, hz⟩).ℓ (K u) := fun u => (hJ u).symm
    refine ⟨Zc, n1, fun u => ?_, fun u u' e => ?_, n3⟩
    · rw [hjk, hjk, n2, map_neg, map_smul]
    · rw [hjk, hjk] at e
      exact hP.bij.1 ((Fb ⟨z, hz⟩).ℓ.injective e)
  choose! Zf hZ1 hZ2 hZ3 hZ4 using key
  obtain ⟨r', hr', hle, hD⟩ := frameHol ch.pos hjR hZ3 hZ1 hZ2
  obtain ⟨ch₁, c1, c2⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.shrink_holds T n σ₀ ch r' hr' hle
  have hh : ∀ z, z ∈ Metric.ball 0 ch.r → ∀ w, IsUnit (((frameBottomBlock₂ (Zf z) w)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).det) :=
    fun z hz w => (Matrix.isUnit_nonsing_inv_det_iff).2 (botUnit (hZ1 z hz) w)
  refine ⟨ch₁, x₀, _, c1 ▸ hD, fun z hz => ?_⟩
  rw [c1] at hz
  have hz' := Metric.ball_subset_ball hle hz
  rw [c2]
  exact ⟨negChg (hZ1 z hz') (hh z hz'), hZ4 z hz' _ (hh z hz')⟩
end
end «un-hol»
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open «un-hol»
theorem frame_differentiableOn_comp {F : Type} [Field F] [NumberField F] [IsCMField F] {n m : ℕ} {v : (Fin m → ℂ) → UniformisedCompactification.Frame₃ F}
    {w : (Fin n → ℂ) → Fin m → ℂ} {s : Set (Fin n → ℂ)} {t : Set (Fin m → ℂ)} (h1 : DifferentiableOn ℂ v t)
    (h2 : DifferentiableOn ℂ w s) (h : ∀ z ∈ s, w z ∈ t) : DifferentiableOn ℂ (v ∘ w) s := by
  let _ : NormedAddCommGroup (Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) := Matrix.normedSpace
  exact DifferentiableOn.comp h1 h2 h
theorem unHol (per : UniformisationInFamilies) (hob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (uniformisationExists₄ : UniformisationExists₃) (unsurj : UniformisationSurjective₄) (uniff : UnIff) (ent : MiddleDegreeVanishing.SG.Entry)
    (lv : MiddleDegreeVanishing.SG.LevelStructureCalculus) (pof : PresOf) (pcmp : PresCmp) : UniformisationHolomorphicLifts := by
  intro F _ _ _ c i S T _ _ _ e _ y σ₀ hy hU
  obtain ⟨o, ho⟩ := S.pt_surj (algebraMap ℂ T) (y ≫ S.c) (by rw [Category.assoc]; exact hy)
  obtain ⟨⟨d⟩, hd⟩ := _root_.UnitaryShimuraModels.lieEx_holds T _ o.X
  obtain ⟨f, hf, ⟨b⟩⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.projective_free_after_localisation T d.V _ σ₀.toRingHom (hd d)
  let T' := Localization.Away f
  have i0 := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := T') f
  have i1 : Algebra.IsStandardSmoothOfRelativeDimension e ℂ T' := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.trans e 0 ℂ T T'
    rwa [zero_add] at this
  have i2 := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth e (R := ℂ) (S := T')
  let σ' : T' →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom f (f := σ₀) (Ne.isUnit hf)
  have hσ : ∀ t, σ' (algebraMap T T' t) = σ₀ t := fun t => IsLocalization.Away.lift_eq f (Ne.isUnit hf) t
  obtain ⟨o', g, bc⟩ := (hob c.k c.D T T' (algebraMap T T')).1 i o
  obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T' _ o'.X
  obtain ⟨e', -⟩ := _root_.UnitaryShimuraModels.Om.tan_e bc.1 d d'
  have hy' : (spm (algebraMap T T') ≫ y) ≫ S.f = spm (algebraMap ℂ T') := by
    rw [Category.assoc, hy, ← specMap_comp₂, ← IsScalarTower.algebraMap_eq]
  have ho' : (spm (algebraMap T T') ≫ y) ≫ S.c = S.pt (algebraMap ℂ T') o' := by
    rw [IsScalarTower.algebraMap_eq ℂ T T', S.pt_bc _ _ o o' g bc, Category.assoc, ho]
  obtain ⟨ch', x, v, h1, h2⟩ := core per hob uniformisationExists₄ unsurj uniff ent lv pof pcmp hU S e hy' ho' d' (b.map e') σ'
  obtain ⟨X₀, -⟩ := _root_.UnitaryShimuraModels.bcEx_holds T ℂ σ₀.toRingHom _ o.X
  obtain ⟨ch₀⟩ := chartEx per e X₀ σ₀
  obtain ⟨ch, w, h3, h4⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.chart_localisation_holds T T' f e σ₀ σ' hσ ch₀ ch'
  refine ⟨ch, x, v ∘ w, frame_differentiableOn_comp h1 h3 fun z hz => (h4 z hz).1, fun z hz => ?_⟩
  have e2 : spm (ch.σ z).toRingHom = spm (ch'.σ (w z)).toRingHom ≫ spm (algebraMap T T') := by
    rw [← specMap_comp₂]; congr 1; exact RingHom.ext fun t => ((h4 z hz).2 t).symm
  have := h2 _ (h4 z hz).1
  rw [← Category.assoc, ← e2] at this
  exact this
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace MarkingRealMap
section
open CategoryTheory AlgebraicGeometry NumberField Complex Filter Topology
open scoped TensorProduct
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies evalAt lieEx_holds bcEx_holds)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (CF val)
open _root_.UnitaryShimuraModels.Un (pt pt_val)
variable {T : Type} [CommRing T] [Algebra ℂ T] {n g : ℕ}
structure FamilyPeriodData (X : AbS T g) (r : ℝ) (σ : (Fin n → ℂ) → (T →ₐ[ℂ] ℂ))
    (exz : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ X.A)) (lam : Fin (2 * g) → (Fin n → ℂ) → Fin g → ℂ) : Prop where
  cont : ∀ j, ContinuousOn (lam j) (Metric.ball 0 r)
  cf : ∀ (Z : Type) [TopologicalSpace Z] (κ : Z → Fin n → ℂ) (w : Z → Fin g → ℂ), Continuous κ →
    (∀ q, κ q ∈ Metric.ball 0 r) → Continuous w → CF fun q => exz (κ q) (w q)
  fib : ∀ z ∈ Metric.ball 0 r, ∀ (Y : AbS ℂ g) (gA : Y.A ⟶ X.A), IsBC (σ z).toRingHom X Y gA →
    ∃ (e : _) (h : UnitarySimilitudeShimura.Unif Y.f Y.L g (Submodule.span ℤ (Set.range fun j => lam j z)) e),
      LinearIndependent ℝ (fun j => lam j z) ∧ ∀ w, (pt h w).1 ≫ gA = exz z w
theorem fam_free (per : UniformisationInFamilies) [Algebra.FiniteType ℂ T] [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    (X : AbS T g) (d : X.Lie) (b : Module.Basis (Fin g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (exz : _) (lam : _), FamilyPeriodData X ch.r ch.σ exz lam := by
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := per T n g X d b σ₀
  refine ⟨ch, exz, lam, fun j => (h1 j).continuousOn, fun Z _ κ w hκ hm hw z₀ U h0 => ?_, fun z hz Y gA bc => ?_⟩
  · have hc : Continuous fun q => (κ q, w q) := hκ.prodMk hw
    have ho := (h2 U 0).1
    have he : ∀ᶠ q in 𝓝 z₀, ⊤ ≤ exz (κ q) (w q) ⁻¹ᵁ U :=
      (hc.continuousAt.eventually_mem (ho.mem_nhds ⟨hm z₀, h0⟩)).mono fun z h => h.2
    refine ⟨he, fun φ => ?_⟩
    obtain ⟨G, hG, hv⟩ := (h2 U φ).2
    have := ContinuousAt.comp (f := fun q => (κ q, w q))
      (hG.continuousOn.continuousAt (ho.mem_nhds ⟨hm z₀, h0⟩)) hc.continuousAt
    refine this.congr ((he.and (Eventually.of_forall hm)).mono fun z h => ?_)
    show G (κ z, w z) = val _ U φ
    rw [val, dif_pos h.1, hv _ _ h.1 h.2]
  · obtain ⟨⟨d'⟩, -⟩ := lieEx_holds ℂ _ Y
    obtain ⟨b', tan⟩ := _root_.UnitaryShimuraModels.Om.tan_ex bc d d' b
    obtain ⟨e, ℓ, hU, hL, h4, h5, h6⟩ := h3 z hz Y gA d' b' bc fun j => tan _ _ _ _ j
    exact ⟨e, hU, h5, fun w => by rw [pt_val]; exact h6 w⟩
theorem FamilyPeriodData.pull {X : AbS T g} {r r' : ℝ} {σ σ' : (Fin n → ℂ) → (T →ₐ[ℂ] ℂ)} {exz lam} (h : FamilyPeriodData X r σ exz lam)
    {κ : (Fin n → ℂ) → Fin n → ℂ} (hc : ContinuousOn κ (Metric.ball 0 r')) (hm : ∀ z ∈ Metric.ball 0 r', κ z ∈ Metric.ball 0 r)
    (hs : ∀ z ∈ Metric.ball 0 r', σ (κ z) = σ' z) :
    FamilyPeriodData X r' σ' (fun z => exz (κ z)) (fun j z => lam j (κ z)) where
  cont j := (h.cont j).comp hc hm
  cf Z _ a w ha hb hw := h.cf Z (κ ∘ a) w (hc.comp_continuous ha hb) (fun q => hm _ (hb q)) hw
  fib z hz Y gA bc := h.fib _ (hm z hz) Y gA (by rw [hs z hz]; exact bc)
theorem chart_ex (per : UniformisationInFamilies) [Algebra.FiniteType ℂ T] [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    (X : AbS ℂ g) (σ₀ : T →ₐ[ℂ] ℂ) : Nonempty (Chart T n σ₀) := by
  obtain ⟨⟨d⟩, hd⟩ := lieEx_holds ℂ _ X
  obtain ⟨X', gA, hb⟩ := bcEx_holds ℂ T (algebraMap ℂ T) g X
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds T _ X'
  obtain ⟨e, -⟩ := _root_.UnitaryShimuraModels.Om.tan_e hb d d'
  have h1 : Module.finrank ℂ d.V = g := by
    have := hd d ⟨⊥, Ideal.isPrime_bot⟩
    rwa [Module.rankAtStalk_eq_finrank_of_free] at this
  obtain ⟨ch, -⟩ := per T n g X' d' ((Algebra.TensorProduct.basis T (Module.finBasisOfFinrankEq ℂ d.V h1)).map e) σ₀
  exact ⟨ch⟩
theorem one_fam (per : UniformisationInFamilies) [Algebra.FiniteType ℂ T] [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    (X : AbS T g) (σ₀ : T →ₐ[ℂ] ℂ) : ∃ (ch : Chart T n σ₀) (exz : _) (lam : _), FamilyPeriodData X ch.r ch.σ exz lam := by
  obtain ⟨⟨d⟩, hd⟩ := lieEx_holds T _ X
  obtain ⟨f, hf, ⟨b⟩⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.projective_free_after_localisation T d.V _ σ₀.toRingHom (hd d)
  let T' := Localization.Away f
  have i0 := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := T') f
  have i1 : Algebra.IsStandardSmoothOfRelativeDimension n ℂ T' := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.trans n 0 ℂ T T'
    rwa [zero_add] at this
  have i2 := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := ℂ) (S := T')
  let σ' : T' →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom f (f := σ₀) (Ne.isUnit hf)
  have hσ : ∀ t, σ' (algebraMap T T' t) = σ₀ t := fun t => IsLocalization.Away.lift_eq f (Ne.isUnit hf) t
  obtain ⟨X', gX, hb⟩ := bcEx_holds T T' (algebraMap T T') g X
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds T' _ X'
  obtain ⟨e, -⟩ := _root_.UnitaryShimuraModels.Om.tan_e hb d d'
  obtain ⟨ch', exz', lam', hF⟩ := fam_free (n := n) per X' d' (b.map e) σ'
  obtain ⟨X₀, -⟩ := bcEx_holds T ℂ σ₀.toRingHom g X
  obtain ⟨ch₀⟩ := chart_ex per (n := n) X₀ σ₀
  obtain ⟨ch, w, h3, h4⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.chart_localisation_holds T T' f n σ₀ σ' hσ ch₀ ch'
  refine ⟨ch, fun z v => exz' (w z) v ≫ gX, fun j z => lam' j (w z), ⟨fun j => ?_, fun Z _ κ v hκ hm hv => ?_,
    fun z hz Y gA bc => ?_⟩⟩
  · exact (hF.cont j).comp h3.continuousOn fun z hz => (h4 z hz).1
  · exact (_root_.UnitaryShimuraModels.PeriodMap₃.continuousFamilyCalculus_holds Z).1 _ _ gX _ (hF.cf Z (w ∘ κ) v (h3.continuousOn.comp_continuous hκ hm)
      (fun q => (h4 _ (hm q)).1) hv)
  · have e1 : (ch.σ z).toRingHom = (ch'.σ (w z)).toRingHom.comp (algebraMap T T') :=
      RingHom.ext fun t => ((h4 z hz).2 t).symm
    have hw : gA ≫ X.f = (Y.f ≫ spm (ch'.σ (w z)).toRingHom) ≫ spm (algebraMap T T') := by
      rw [bc.pb.w, Category.assoc, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉, ← e1]
    let l := hb.pb.lift gA _ hw
    have bc' : IsBC (ch'.σ (w z)).toRingHom X' Y l := _root_.UnitaryShimuraModels.AbelianSchemeRigidity.IsBC.cancel l hb (by rw [← e1]; exact bc)
      (hb.pb.lift_fst _ _ _) (hb.pb.lift_snd _ _ _)
    obtain ⟨e, h, hl, hv⟩ := hF.fib _ (h4 z hz).1 Y l bc'
    exact ⟨e, h, hl, fun v => by rw [← hv, Category.assoc, hb.pb.lift_fst]⟩
theorem chart_cmp {σ₀ : T →ₐ[ℂ] ℂ} (a b : Chart T n σ₀) : ∃ r : ℝ, 0 < r ∧ r ≤ b.r ∧ ∃ κ : (Fin n → ℂ) → Fin n → ℂ,
    ContinuousOn κ (Metric.ball 0 r) ∧ ∀ z ∈ Metric.ball 0 r, κ z ∈ Metric.ball 0 a.r ∧ a.σ (κ z) = b.σ z := by
  obtain ⟨t, ht⟩ := a.crd
  obtain ⟨S, ε, hε, hS⟩ := a.nhd a.r a.pos
  have h0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) b.pos
  have hc : ∀ s : T, ContinuousOn (fun z => b.σ z s) (Metric.ball 0 b.r) := fun s => (b.hol s).continuousOn
  have he : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ s ∈ S, ‖b.σ z s - σ₀ s‖ < ε := by
    refine (Filter.eventually_all_finset S).2 fun s _ => ?_
    have h1 := (hc s).continuousAt (Metric.isOpen_ball.mem_nhds h0)
    have h2 : b.σ 0 s = σ₀ s := by rw [b.ctr]
    rw [ContinuousAt, h2] at h1
    have := (Metric.tendsto_nhds.1 h1) ε hε
    simpa [dist_eq_norm] using this
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 he
  refine ⟨min r b.r, lt_min hr b.pos, min_le_right _ _, fun z i => b.σ z (t i) - σ₀ (t i), ?_, fun z hz => ?_⟩
  · refine continuousOn_pi.2 fun i => ((hc (t i)).mono (Metric.ball_subset_ball (min_le_right _ _))).sub continuousOn_const
  · obtain ⟨z', h1, h2⟩ := hS (b.σ z) (hb z (Metric.ball_subset_ball (min_le_left _ _) hz))
    have hz' : z' ∈ Metric.ball 0 a.r := by simpa using h1
    have : (fun i => b.σ z (t i) - σ₀ (t i)) = z' := by
      funext i
      rw [← h2, ht z' hz' i, add_sub_cancel_left]
    beta_reduce
    rw [this]
    exact ⟨hz', h2⟩
theorem pair (per : UniformisationInFamilies) [Algebra.FiniteType ℂ T] [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    (X X' : AbS T g) (σ₀ : T →ₐ[ℂ] ℂ) : ∃ (ch : Chart T n σ₀) (exz : _) (lam : _) (exz' : _) (lam' : _),
      FamilyPeriodData X ch.r ch.σ exz lam ∧ FamilyPeriodData X' ch.r ch.σ exz' lam' := by
  obtain ⟨a, exz, lam, h⟩ := one_fam (n := n) per X σ₀
  obtain ⟨b, exz', lam', h'⟩ := one_fam (n := n) per X' σ₀
  obtain ⟨r, hr, hr', κ, hκ, hm⟩ := chart_cmp a b
  obtain ⟨ch, e1, e2⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.shrink_holds T n σ₀ b r hr hr'
  refine ⟨ch, _, _, _, _, h.pull (κ := κ) (by rwa [e1]) (fun z hz => (hm z (e1 ▸ hz)).1) fun z hz => ?_,
    h'.pull (κ := id) continuousOn_id (fun z hz => Metric.ball_subset_ball hr' (e1 ▸ hz)) fun z _ => by rw [e2]; rfl⟩
  rw [e2]
  exact (hm z (e1 ▸ hz)).2
end
section
open CategoryTheory AlgebraicGeometry NumberField Complex Filter Topology
open scoped Classical
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies bcEx_holds Inv)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (CF psh psh_val fib_ext P_over LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero)
variable {T : Type} [CommRing T] [Algebra ℂ T] {n g : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} {X : AbS T g} {ch : Chart T n σ₀} {exz lam}
def secAt (exz : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ X.A)) (lam : Fin (2 * g) → (Fin n → ℂ) → Fin g → ℂ)
    (t : Fin (2 * g) → ℝ) (z : Fin n → ℂ) : Sp ℂ ⟶ X.A := exz z (LL (fun j => lam j z) t)
instance ball_conn (r : ℝ) : PreconnectedSpace (Metric.ball (0 : Fin n → ℂ) r) :=
  Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
theorem continuousFamily_section_comp (hF : FamilyPeriodData X ch.r ch.σ exz lam) (Z : Type) [TopologicalSpace Z] {κ : Z → Fin n → ℂ} (hκ : Continuous κ)
    (hm : ∀ q, κ q ∈ Metric.ball 0 ch.r) (t) : CF fun q => secAt exz lam t (κ q) := by
  refine hF.cf Z κ _ hκ hm ?_
  simp only [LL, Fintype.linearCombination_apply]
  exact continuous_finsetSum _ fun j _ => ((hF.cont j).comp_continuous hκ hm).const_smul (t j)
def IsRat (N : ℕ) (t : Fin (2 * g) → ℝ) : Prop := ∃ a : Fin (2 * g) → ℤ, N • t = fun r => (a r : ℝ)
theorem fib_tors {Y : AbS ℂ g} {lam' : Fin (2 * g) → Fin g → ℂ} {e}
    (h : UnitarySimilitudeShimura.Unif Y.f Y.L g (Submodule.span ℤ (Set.range lam')) e) (hl : LinearIndependent ℝ lam') {N t} (ht : IsRat N t) :
    N • pt h (LL lam' t) = 0 := by
  obtain ⟨a, ha⟩ := ht
  rw [← map_nsmul, ← map_nsmul, ha, pt_zero, linearCombination_mem_span_iff hl]
  exact ⟨a, rfl⟩
theorem sc_pt (hF : FamilyPeriodData X ch.r ch.σ exz lam) {z} (hz : z ∈ Metric.ball 0 ch.r) {N t} (ht : IsRat N t) :
    ∃ P : X.Pt (spm (ch.σ z).toRingHom), P.1 = secAt exz lam t z ∧ N • P = 0 := by
  obtain ⟨Y, gA, hb⟩ := bcEx_holds T ℂ (ch.σ z).toRingHom g X
  obtain ⟨e, h, hl, hv⟩ := hF.fib z hz Y gA hb
  refine ⟨psh hb (pt h (LL (fun j => lam j z) t)), (psh_val _ _).trans (hv _), ?_⟩
  rw [← map_nsmul, fib_tors h hl ht, map_zero]
theorem sec_eq {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') {s s' : Metric.ball (0 : Fin n → ℂ) ch.r → (Sp ℂ ⟶ X.A)}
    (hs : ∀ z, ∃ P : X.Pt (spm (ch.σ z.1).toRingHom), P.1 = s z ∧ N • P = 0)
    (hs' : ∀ z, ∃ P : X.Pt (spm (ch.σ z.1).toRingHom), P.1 = s' z ∧ N' • P = 0) (cf : CF s) (cf' : CF s')
    (z₀ : Metric.ball (0 : Fin n → ℂ) ch.r) (h0 : s z₀ = s' z₀) (z) : s z = s' z := by
  choose P hP hP' using hs
  choose P' hQ hQ' using hs'
  have := congrArg Subtype.val (_root_.UnitaryShimuraModels.PeriodMap₃.torsion_continuity _ T g X (fun z : Metric.ball (0 : Fin n → ℂ) ch.r =>
    (ch.σ z.1).toRingHom) P P' (N * N') (Nat.mul_pos hN hN')
    (fun z => by rw [mul_comm, mul_smul, hP', smul_zero]) (fun z => by rw [mul_smul, hQ', smul_zero])
    (by simpa only [hP] using cf) (by simpa only [hQ] using cf') z₀ (Subtype.ext (by rw [hP, hQ, h0])) z)
  rwa [hP, hQ] at this
theorem continuous_chart_eval (ch : Chart T n σ₀) (t : T) :
    Continuous fun z : Metric.ball (0 : Fin n → ℂ) ch.r => ch.σ z.1 t :=
  (ch.hol t).continuousOn.comp_continuous continuous_subtype_val fun z => z.2
theorem sc_const (hF : FamilyPeriodData X ch.r ch.σ exz lam) {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') {t} (ht : IsRat N t)
    (P : X.Pt (𝟙 _)) (hP : N' • P = 0) (h0 : secAt exz lam t 0 = spm σ₀.toRingHom ≫ P.1) {z} (hz : z ∈ Metric.ball 0 ch.r) :
    secAt exz lam t z = spm (ch.σ z).toRingHom ≫ P.1 := by
  have hb := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  refine sec_eq (ch := ch) (s := fun z => secAt exz lam t z.1) (s' := fun z => spm (ch.σ z.1).toRingHom ≫ P.1) hN hN'
    (fun z => sc_pt hF z.2 ht) (fun z => ⟨Pt.res X _ (Category.comp_id _) P, rfl, by rw [← map_nsmul, hP, map_zero]⟩)
    (continuousFamily_section_comp hF _ continuous_subtype_val (fun z => z.2) t)
    ((_root_.UnitaryShimuraModels.PeriodMap₃.continuousFamilyCalculus_holds _).1 _ _ P.1 _ ((_root_.UnitaryShimuraModels.PeriodMap₃.continuousFamilyCalculus_holds _).2 T _ fun t => continuous_chart_eval ch t)) ⟨0, hb⟩
    (by simp only [ch.ctr]; exact h0) ⟨z, hz⟩
theorem sc_hom {X' : AbS T g} {exz' lam'} (hF : FamilyPeriodData X ch.r ch.σ exz lam) (hF' : FamilyPeriodData X' ch.r ch.σ exz' lam')
    (φ : Hom X X') {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') {t t'} (ht : IsRat N t) (ht' : IsRat N' t')
    (h0 : secAt exz lam t 0 ≫ Hom.m φ = secAt exz' lam' t' 0) {z} (hz : z ∈ Metric.ball 0 ch.r) :
    secAt exz lam t z ≫ Hom.m φ = secAt exz' lam' t' z := by
  have hb := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  refine sec_eq (ch := ch) (s := fun z => secAt exz lam t z.1 ≫ Hom.m φ) (s' := fun z => secAt exz' lam' t' z.1) hN hN'
    (fun z => ?_) (fun z => sc_pt hF' z.2 ht')
    ((_root_.UnitaryShimuraModels.PeriodMap₃.continuousFamilyCalculus_holds _).1 _ _ _ _ (continuousFamily_section_comp hF _ continuous_subtype_val (fun z => z.2) t))
    (continuousFamily_section_comp hF' _ continuous_subtype_val (fun z => z.2) t') ⟨0, hb⟩ h0 ⟨z, hz⟩
  obtain ⟨P, h1, h2⟩ := sc_pt hF z.2 ht
  exact ⟨Hom.app φ _ P, by rw [Hom.app_val, h1], by rw [← map_nsmul, h2, map_zero]⟩
structure WeilFib (X : AbS T g) (M : X.A.Modules) (s s' : Sp ℂ ⟶ X.A) (σ : T →+* ℂ) : Type 1 where
  Y : AbS ℂ g
  gA : Y.A ⟶ X.A
  M' : Y.A.Modules
  bc : IsBC σ X Y gA
  iso : Nonempty (pb gA M ≅ M')
  a : Y.P ℂ
  b : Y.P ℂ
  ha : a.1 ≫ gA = s
  hb : b.1 ≫ gA = s'
theorem weil_mv [IsNoetherianRing T] (hF : FamilyPeriodData X ch.r ch.σ exz lam) (M : X.A.Modules) (hM : Inv M) {m : ℕ} (hm : 0 < m) {t t'}
    (ht : IsRat m t) (ht' : IsRat m t') {z₀ z₁} (h0 : z₀ ∈ Metric.ball 0 ch.r) (h1 : z₁ ∈ Metric.ball 0 ch.r)
    (A₀ : WeilFib X M (secAt exz lam t z₀) (secAt exz lam t' z₀) (ch.σ z₀).toRingHom)
    (A₁ : WeilFib X M (secAt exz lam t z₁) (secAt exz lam t' z₁) (ch.σ z₁).toRingHom) {w : ℂ}
    (hw : _root_.UnitaryShimuraModels.Lvc.W A₀.Y A₀.M' m A₀.a A₀.b w) : _root_.UnitaryShimuraModels.Lvc.W A₁.Y A₁.M' m A₁.a A₁.b w := by
  let Z := Metric.ball (0 : Fin n → ℂ) ch.r × ℝ
  let W : Z → Type 1 := fun q => WeilFib X M (secAt exz lam t q.1.1) (secAt exz lam t' q.1.1) (ch.σ q.1.1).toRingHom
  have can : ∀ q, Nonempty (W q) := fun q => by
    obtain ⟨Y, gA, hb⟩ := bcEx_holds T ℂ (ch.σ q.1.1).toRingHom g X
    obtain ⟨e, h, hl, hv⟩ := hF.fib _ q.1.2 Y gA hb
    exact ⟨⟨Y, gA, _, hb, ⟨Iso.refl _⟩, pt h _, pt h _, hv _, hv _⟩⟩
  let q₀ : Z := (⟨z₀, h0⟩, 0)
  let q₁ : Z := (⟨z₁, h1⟩, 1)
  have hq : q₁ ≠ q₀ := fun e => one_ne_zero (congrArg Prod.snd e)
  let Fb : ∀ q, W q := Function.update (Function.update (fun q => (can q).some) q₀ A₀) q₁ A₁
  have e0 : Fb q₀ = A₀ := by simp [Fb, Function.update_of_ne hq.symm]
  have e1 : Fb q₁ = A₁ := by simp [Fb]
  have tor : ∀ q {s : Fin (2 * g) → ℝ} (_ : IsRat m s) (a : (Fb q).Y.P ℂ),
      a.1 ≫ (Fb q).gA = secAt exz lam s q.1.1 → m • a = 0 := fun q s hs a ha => by
    obtain ⟨e, h, hl, hv⟩ := hF.fib _ q.1.2 _ _ (Fb q).bc
    have : a = pt h (LL (fun j => lam j q.1.1) s) :=
      Subtype.ext (fib_ext (Fb q).bc (P_over _) (P_over _) (ha.trans (hv _).symm))
    rw [this]; exact fib_tors h hl hs
  have hc : ∀ s, CF fun q : Z => secAt exz lam s q.1.1 := fun s =>
    continuousFamily_section_comp hF Z (continuous_subtype_val.comp continuous_fst) (fun q => q.1.2) s
  have key := _root_.UnitaryShimuraModels.PeriodMap₃.weilPairing_continuity Z T g X M (fun q => ch.σ q.1.1) (fun q => (Fb q).Y) (fun q => (Fb q).gA)
    (fun q => (Fb q).M') (fun q => (Fb q).a) (fun q => (Fb q).b) m hm hM (fun q => (Fb q).bc) (fun q => (Fb q).iso)
    (fun q => tor q ht _ (Fb q).ha) (fun q => tor q ht' _ (Fb q).hb)
    (by simpa only [WeilFib.ha] using hc t) (by simpa only [WeilFib.hb] using hc t') q₀ w (by rw [e0]; exact hw) q₁
  rw [e1] at key
  exact key
end
end MarkingRealMap
end MiddleDegreeVanishing
end
end
