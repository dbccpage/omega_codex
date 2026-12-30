import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.GeneralLinearGeometry
import Gln.Functoriality.SmallRank.Heights.UnitaryU22.ProductFormula
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
set_option autoImplicit false
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa absF finiteLatticeHeight prodGL localComponentGL atC IsLev)
open UnitaryCusps.UnitarySymmetricSpace₂ (congruenceByInverse archimedeanHeight archimedeanDetNormSq detF rationalToFiniteAdelic)
open IntegralDuality (IsGeneralLinearLevel)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.t6_ht

theorem cnt_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G] (H : Subgroup G) (ho : IsOpen (H : Set G)) : Countable (G ⧸ H) := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun q : G ⧸ H => {g : G | (g : G ⧸ H) = q}) ?_ ?_ ?_
  · intro a b hab
    exact Set.disjoint_left.2 fun g ha hb => hab (ha.symm.trans hb)
  · intro q
    have e : {g : G | (g : G ⧸ H) = q} = (fun g => g⁻¹ * q.out) ⁻¹' (H : Set G) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq
    rw [e]; exact ho.preimage (continuous_inv.mul continuous_const)
  · intro q; exact ⟨q.out, QuotientGroup.out_eq' q⟩

theorem cnt_prod {G P : Type} [Group G] [Countable P] {H : P → Type} [∀ u, Group (H u)]
    (c : ∀ u, G →* H u) (J : ∀ u, Subgroup (H u)) [∀ u, Countable (H u ⧸ J u)]
    (hf : ∀ g, {u | c u g ∉ J u}.Finite) (K : Subgroup G) (hK : ⨅ u, (J u).comap (c u) ≤ K) :
    Countable (G ⧸ K) := by
  classical
  let F : G → Set (Σ u, H u ⧸ J u) := fun g => {x | c x.1 g ∉ J x.1 ∧ x.2 = (c x.1 g : H x.1 ⧸ J x.1)}
  have hF : ∀ g, (F g).Finite := fun g => ((hf g).image fun u => (⟨u, (c u g : H u ⧸ J u)⟩ : Σ u, H u ⧸ J u)).subset (by
    rintro ⟨u, q⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    exact ⟨u, h1, by rw [h2]⟩)
  have key : ∀ g h, F g = F h → g⁻¹ * h ∈ K := by
    intro g h e
    refine hK (Subgroup.mem_iInf.2 fun u => ?_)
    rw [Subgroup.mem_comap, map_mul, map_inv, ← QuotientGroup.eq]
    by_contra hne
    by_cases hg : c u g ∈ J u
    · have hh : c u h ∉ J u := fun hh => hne (QuotientGroup.eq.2 ((J u).mul_mem ((J u).inv_mem hg) hh))
      have : (⟨u, (c u h : H u ⧸ J u)⟩ : Σ u, H u ⧸ J u) ∈ F h := ⟨hh, rfl⟩
      rw [← e] at this
      exact this.1 hg
    · have : (⟨u, (c u g : H u ⧸ J u)⟩ : Σ u, H u ⧸ J u) ∈ F g := ⟨hg, rfl⟩
      rw [e] at this
      exact hne this.2
  let f : Finset (Σ u, H u ⧸ J u) → G ⧸ K := fun s =>
    if h : ∃ g, (hF g).toFinset = s then ((Classical.choose h : G) : G ⧸ K) else ((1 : G) : G ⧸ K)
  refine Function.Surjective.countable (f := f) fun q => ⟨(hF q.out).toFinset, ?_⟩
  have h : ∃ g, (hF g).toFinset = (hF q.out).toFinset := ⟨q.out, rfl⟩
  simp only [f, dif_pos h]
  have e := Classical.choose_spec h
  rw [Set.Finite.toFinset_inj] at e
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  exact QuotientGroup.eq.2 (key _ _ e)

section nf
variable {E : Type} [Field E] [NumberField E]

theorem finite_places_not_mem_integralGL {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    {u : Pl E | localComponentGL u g ∉ SymplecticTransfer.IntegralGLSubgroup u ι}.Finite := by
  refine Filter.eventually_cofinite.1 ?_
  have h1 := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ArithmeticGroupCohomology.LatticeHeightProductFormula.int_ae (E := E) (g.val i j)
  have h2 := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    ArithmeticGroupCohomology.LatticeHeightProductFormula.int_ae (E := E) ((g⁻¹).val i j)
  filter_upwards [h1, h2] with u a b
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  refine ⟨fun i j => a i j, fun i j => ?_⟩
  rw [← map_inv]; exact b i j

theorem ae_lev {ι : Type} [Fintype ι] [DecidableEq ι] {J : ∀ w : Pl E, Subgroup (GL ι (Fv E w))} (hJ : IsLev J)
    (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : {u : Pl E | localComponentGL u g ∉ J u}.Finite := by
  refine (hJ.2.union (finite_places_not_mem_integralGL g)).subset fun u hu => ?_
  by_cases e : J u = SymplecticTransfer.IntegralGLSubgroup u ι
  · right; show localComponentGL u g ∉ SymplecticTransfer.IntegralGLSubgroup u ι; rw [← e]; exact hu
  · left; exact e

theorem cnt_loc {ι : Type} [Fintype ι] [DecidableEq ι] {J : ∀ w : Pl E, Subgroup (GL ι (Fv E w))} (hJ : IsLev J)
    (u : Pl E) : Countable (GL ι (Fv E u) ⧸ J u) := cnt_open (J u) (hJ.1 u).1

theorem countable_adelicGL_quotient_level₂ (N : ℕ) (K : Subgroup (GLa E N)) (hK : IsGeneralLinearLevel K) : Countable (GLa E N ⧸ K) := by
  obtain ⟨J, hJ, hle⟩ := hK.2
  have := cnt_loc hJ
  exact cnt_prod (fun u => localComponentGL u) J (ae_lev hJ) K hle
end nf

section ht
open ArithmeticGroupCohomology.LatticeHeightProductFormula (matrixQuadraticForm matrixQuadraticForm_pos matrixQuadraticForm_smul vectorAtComplexPlace continuous_matrixQuadraticForm)
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem prod_formula {x : E} (hx : x ≠ 0) :
    (∏ᶠ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ)) * ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ^ 2 = 1 := by
  have h1 := NumberField.prod_abs_eq_one hx
  have hfin : ∏ᶠ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) = ∏ᶠ w : FinitePlace E, w x := by
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun u => ?_
    rw [ArithmeticGroupCohomology.LatticeHeightProductFormula.absF_eq_norm, FinitePlace.equivHeightOneSpectrum_symm_apply]; rfl
  have hinf : ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ^ 2 = ∏ w : InfinitePlace E, w x ^ w.mult := by
    refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun w => IsTotallyComplex.isComplex w) _ _ fun w => ?_
    rw [Equiv.subtypeUnivEquiv_apply, InfinitePlace.mult_isComplex w, AutomorphicRepresentationsGL.coE, InfinitePlace.norm_embedding_eq]
  rw [hfin, hinf, mul_comm]; exact h1

theorem fin_of_ne {x : E} (hx : x ≠ 0) :
    (∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) x‖) * ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ^ 2 = 1 := by
  have := prod_formula hx
  rwa [finprod_congr fun u => ArithmeticGroupCohomology.LatticeHeightProductFormula.absF_eq_norm u _] at this

theorem complexVector_ne_zero (w : AutomorphicRepresentationsGL.CP E) {v : ι → E} (hv : v ≠ 0) : vectorAtComplexPlace w v ≠ 0 := by
  intro h; apply hv; funext i
  have := congrFun h i
  simpa [vectorAtComplexPlace] using this

theorem complexVector_smul (w : AutomorphicRepresentationsGL.CP E) (c : E) (v : ι → E) : vectorAtComplexPlace w (c • v) = AutomorphicRepresentationsGL.coE w c • vectorAtComplexPlace w v := by
  funext i; simp [vectorAtComplexPlace]

theorem complexEmbedding_mulVec (w : AutomorphicRepresentationsGL.CP E) (M : Matrix ι ι E) (v : ι → E) :
    (fun i => AutomorphicRepresentationsGL.coE w ((M *ᵥ v) i)) = M.map (AutomorphicRepresentationsGL.coE w) *ᵥ fun i => AutomorphicRepresentationsGL.coE w (v i) := by
  funext i; exact RingHom.map_mulVec _ _ _ _

theorem alg_mulVec (M : Matrix ι ι E) (v : ι → E) :
    (fun i => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((M *ᵥ v) i)) = M.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) *ᵥ
      fun i => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v i) := by
  funext i; exact RingHom.map_mulVec _ _ _ _

theorem finiteLatticeHeight_rat (γ : GL ι E) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) :
    finiteLatticeHeight (rationalToFiniteAdelic γ * g) (γ.val *ᵥ v) = finiteLatticeHeight g v := by
  show finiteLatticeHeight (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ * g) (γ.val *ᵥ v) = finiteLatticeHeight g v
  have key : ((GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ * g)⁻¹).val *ᵥ
      (fun j => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((γ.val *ᵥ v) j)) = (g⁻¹).val *ᵥ fun j => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v j) := by
    rw [alg_mulVec, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec]
    have : (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ)⁻¹.val * γ.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 1 := by
      rw [← Units.inv_mul (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ)]; rfl
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, this, Matrix.mul_one]
  unfold finiteLatticeHeight
  rw [key]

theorem archimedeanHeight_eq (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) : archimedeanHeight Q v = ∏ w, matrixQuadraticForm (Q w) (vectorAtComplexPlace w v) := rfl

theorem archimedeanHeight_pos {Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ} (hQ : ∀ w, (Q w).PosDef) {v : ι → E} (hv : v ≠ 0) :
    0 < archimedeanHeight Q v :=
  Finset.prod_pos fun w _ => matrixQuadraticForm_pos (hQ w) (complexVector_ne_zero w hv)

theorem archimedeanHeight_smul (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) (c : E) :
    archimedeanHeight Q (c • v) = (∏ w, ‖AutomorphicRepresentationsGL.coE w c‖ ^ 2) * archimedeanHeight Q v := by
  rw [archimedeanHeight_eq, archimedeanHeight_eq, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => by rw [complexVector_smul, matrixQuadraticForm_smul]

theorem ht_smul (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) {c : E} (hc : c ≠ 0) :
    archimedeanHeight Q (c • v) * finiteLatticeHeight g (c • v) = archimedeanHeight Q v * finiteLatticeHeight g v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [archimedeanHeight_smul, ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_smul _ hv hc]
  have e := fin_of_ne hc
  calc _ = ((∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) c‖) * ∏ w, ‖AutomorphicRepresentationsGL.coE w c‖ ^ 2) * (archimedeanHeight Q v * finiteLatticeHeight g v) := by
        ring
    _ = _ := by rw [e, one_mul]

theorem finiteHeight_mul_integral (g k : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι)) (v : ι → E) :
    finiteLatticeHeight (g * k) v = finiteLatticeHeight g v := by
  refine ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_mul_inv g k (fun u y => ?_) v
  have h := Subgroup.mem_iInf.1 hk u
  rw [Subgroup.mem_comap] at h
  have h' := (SymplecticTransfer.IntegralGLSubgroup u ι).inv_mem h
  rw [← map_inv] at h'
  exact ArithmeticGroupCohomology.LatticeHeightProductFormula.finitePlaceMaxNorm_mulVec_of_integral h' y

theorem archimedeanHeight_cont (v : ι → E) : Continuous fun Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ => archimedeanHeight Q v :=
  continuous_finsetProd _ fun w _ => continuous_matrixQuadraticForm (continuous_apply w) _

theorem det_unit (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : g.val.det * (g⁻¹).val.det = 1 := by
  rw [← det_mul, Units.mul_inv, det_one]

theorem finiteDetNorm_pos (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : 0 < detF g := by
  have hfin := ArithmeticGroupCohomology.HeightRationalInvariance.finite_mulSupport_absF _ _ (det_unit g)
  unfold detF
  rw [finprod_eq_prod _ hfin]
  refine Finset.prod_pos fun u _ => ?_
  rw [ArithmeticGroupCohomology.HeightRationalInvariance.coe_absF_eq_norm, norm_pos_iff]
  intro h0
  have := congrArg (AutomorphicRepresentationsGL.ev u) (det_unit g)
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

theorem finiteDetNorm_mul (g h : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : detF (g * h) = detF g * detF h := by
  unfold detF
  rw [Units.val_mul, det_mul]
  exact ArithmeticGroupCohomology.HeightRationalInvariance.finprod_absF_mul _ _ _ _ (det_unit g) (det_unit h)

theorem finiteDetNorm_eq_one_of_integral {k : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι)) : detF k = 1 := by
  unfold detF
  have h : ∀ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u k.val.det) : ℝ) = 1 := fun u => by
    have hu := Subgroup.mem_iInf.1 hk u
    rw [Subgroup.mem_comap] at hu
    have e : (ArithmeticGroupCohomology.localComponentGL u k).val.det = AutomorphicRepresentationsGL.ev u k.val.det := (RingHom.map_det (AutomorphicRepresentationsGL.ev u) k.val).symm
    rw [ArithmeticGroupCohomology.HeightRationalInvariance.coe_absF_eq_norm, ← e]
    exact SymplecticTransfer.norm_det_integralGLSubgroup hu
  rw [finprod_congr h, finprod_one]

theorem finiteDetNorm_rational_mul_norm (γ : GL ι E) : detF (rationalToFiniteAdelic γ) * archimedeanDetNormSq γ = 1 := by
  have hd : γ.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  have key := prod_formula hd
  have e1 : ∀ u : Pl E, AutomorphicRepresentationsGL.ev u (rationalToFiniteAdelic γ).val.det = algebraMap E (Fv E u) γ.val.det := fun u => by
    rw [show (rationalToFiniteAdelic γ).val.det = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) γ.val.det from (RingHom.map_det _ _).symm]
    rfl
  have e2 : ∀ w : AutomorphicRepresentationsGL.CP E, (atC w γ).val.det = AutomorphicRepresentationsGL.coE w γ.val.det := fun w => (RingHom.map_det (AutomorphicRepresentationsGL.coE w) γ.val).symm
  unfold detF archimedeanDetNormSq
  simp only [e1, e2]
  exact key

theorem archimedeanHeight_rat (γ : GL ι E) (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) :
    archimedeanHeight (fun w => congruenceByInverse (atC w γ) (Q w)) (γ.val *ᵥ v) = archimedeanHeight Q v := by
  unfold archimedeanHeight
  refine Finset.prod_congr rfl fun w _ => ?_
  dsimp only [congruenceByInverse]
  rw [complexEmbedding_mulVec]
  have : γ.val.map (AutomorphicRepresentationsGL.coE w) = (atC w γ).val := rfl
  rw [this, ArithmeticGroupCohomology.HeightRationalInvariance.quad_conj]

end ht
end ArtinGaloisProofs.t6_ht

namespace ArtinGalois.RCt
open ArtinGaloisProofs.t6_ht

theorem htAll_holds : ArtinGalois.RCt.HtAll := by
  intro E ι _ _ _ _ _
  exact ⟨fun Q v hQ hv => archimedeanHeight_pos hQ hv, fun g v hv => ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_pos g hv,
    fun Q g v c hc => ht_smul Q g v hc, fun g k v hk => ⟨finiteHeight_mul_integral g k hk v, finiteDetNorm_eq_one_of_integral hk⟩,
    fun h => ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_shift h, fun v => archimedeanHeight_cont v,
    fun g h => ⟨finiteDetNorm_pos g, finiteDetNorm_mul g h⟩, fun γ => finiteDetNorm_rational_mul_norm γ,
    fun γ Q g v => ⟨archimedeanHeight_rat γ Q v, ArtinGaloisProofs.t6_ht.finiteLatticeHeight_rat γ g v⟩⟩

theorem cosetCountability_holds : ArtinGalois.RCt.CountableCosetsGL := fun _ _ _ _ N K hK => countable_adelicGL_quotient_level₂ N K hK

end ArtinGalois.RCt
end
