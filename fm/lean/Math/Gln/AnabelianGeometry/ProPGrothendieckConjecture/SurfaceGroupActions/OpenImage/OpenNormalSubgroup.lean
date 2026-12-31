import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.UnitAutomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PlaceValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.ClassModulo

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
section
variable {P : Type} [Group P] (I G : Subgroup P) [n : I.Normal]
def tzS : Subgroup P where
  carrier := {x | ∀ g ∈ G, g * x * g⁻¹ * x⁻¹ ∈ I}
  one_mem' g _ := by simp
  mul_mem' {x y} u v g m := by convert mul_mem (u g m) (n.conj_mem _ (v g m) x) using 1; group
  inv_mem' {x} u g m := by convert n.conj_mem _ (inv_mem (u g m)) x⁻¹ using 1; group
variable {I G}
theorem mem_normalizer_of_conj_mem {x : P} (h : ∀ g ∈ G, x * g * x⁻¹ ∈ G ∧ x⁻¹ * g * x ∈ G) : x ∈ Subgroup.normalizer (G : Set P) :=
  fun g => ⟨fun m => (h g m).1, fun m => by simpa [mul_assoc] using (h _ m).2⟩
theorem centralizerModulo_le_normalizer (h : I ≤ G) : tzS I G ≤ Subgroup.normalizer (G : Set P) := fun x u => mem_normalizer_of_conj_mem fun g m =>
  ⟨by convert mul_mem (inv_mem (h (u g m))) m using 1; group, by convert mul_mem (inv_mem (h (inv_mem u g m))) m using 1; group⟩
theorem conj_mem_centralizerModulo_of_mem_normalizer {x y : P} (u : x ∈ tzS I G) (v : y ∈ Subgroup.normalizer (G : Set P)) : y⁻¹ * x * y ∈ tzS I G := fun g m => by
  convert n.conj_mem _ (u _ ((v g).1 m)) y⁻¹ using 1; group
theorem isClosed_normalizer_of_isClosed₃ [TopologicalSpace P] [IsTopologicalGroup P] (h : IsClosed (G : Set P)) : IsClosed (Subgroup.normalizer (G : Set P) : Set P) := by
  have : (Subgroup.normalizer (G : Set P) : Set P) = ⋂ g ∈ G, (fun x => x * g * x⁻¹) ⁻¹' G ∩ (fun x => x⁻¹ * g * x) ⁻¹' G := by
    ext x
    simp only [Set.mem_iInter]
    exact ⟨fun u g m => ⟨(u g).1 m, (Subgroup.mem_normalizer_iff''.1 u g).1 m⟩, mem_normalizer_of_conj_mem⟩
  rw [this]
  exact isClosed_biInter fun g _ => (h.preimage (by fun_prop)).inter (h.preimage (by fun_prop))
theorem infinite_image_of_finite_quotient {C : Type} [Group C] (f : P →* C) (W : Subgroup P) [Finite (P ⧸ W)] (h : Infinite f.range) : (f '' W).Infinite := fun k => by
  refine Set.infinite_coe_iff.1 h (((Set.finite_range fun x : P ⧸ W => f x.out).image2 (· * ·) k).subset ?_)
  rintro _ ⟨x, rfl⟩
  obtain ⟨w, e⟩ := QuotientGroup.mk_out_eq_mul W x
  exact ⟨_, ⟨x, rfl⟩, _, ⟨_, inv_mem w.2, rfl⟩, by simp [e]⟩
end
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
abbrev tzP : Type := (meM Y.Q)ˣ × ℤ_[p]ˣ
def innerToProduct : Y.Q →* tzP Y := (MonoidHom.inl _ _).comp innerAutomorphismUnit
def productToMulAut : tzP Y →* MulAut Y.Q := meK.comp (MonoidHom.fst _ _)
variable {Y}
theorem ext_of_productToMulAut_eq_of_snd_eq {x y : tzP Y} (u : productToMulAut Y x = productToMulAut Y y) (v : x.2 = y.2) : x = y :=
  Prod.ext (Units.ext (endomorphism_coe_injective (funext fun q => DFunLike.congr_fun u q))) v
theorem productToMulAut_innerToProduct (q) : productToMulAut Y (innerToProduct Y q) = MulAut.conj q := rfl
theorem continuous_productToMulAut (x) : Continuous (productToMulAut Y x) := continuous_endomorphism_apply _
theorem innerToProduct_productToMulAut_eq_conj (x q) : innerToProduct Y (productToMulAut Y x q) = x * innerToProduct Y q * x⁻¹ := ext_of_productToMulAut_eq_of_snd_eq (by
  simp only [map_mul, map_inv, productToMulAut_innerToProduct]; ext y; simp) (show 1 = x.2 * 1 * x.2⁻¹ by simp)
instance instNormalRangeInnerToProduct : (innerToProduct Y).range.Normal := ⟨by rintro _ ⟨q, rfl⟩ x; exact ⟨_, innerToProduct_productToMulAut_eq_conj x q⟩⟩
theorem inv_mul_mul_mem_meE {x : tzP Y} (h : x ∈ similitudesTrivialModP p Y.a Y.b) (y) : y⁻¹ * x * y ∈ similitudesTrivialModP p Y.a Y.b := by
  obtain ⟨z, hz⟩ := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p (isProPSurfaceGroup_surfaceSystem_top Y.sf) (productToMulAut Y y)
  rw [h2_action_iff_forall_om_comp_eq_mul] at hz
  let s := (productToMulAut Y y⁻¹).toMonoidHom
  let t := (productToMulAut Y x).toMonoidHom
  refine ⟨fun l m hl hm => ?_, fun l hl q => ?_⟩
  · have h1 := hz ((l.comp s).comp t) ((m.comp s).comp t) ((hl.comp (continuous_productToMulAut _)).comp (continuous_productToMulAut _)) ((hm.comp (continuous_productToMulAut _)).comp (continuous_productToMulAut _))
    have h2 : om p Y.a Y.b ((l.comp s).comp t) ((m.comp s).comp t) = _ := h.1 (l.comp s) (m.comp s) (hl.comp (continuous_productToMulAut _)) (hm.comp (continuous_productToMulAut _))
    have h3 := hz (l.comp s) (m.comp s) (hl.comp (continuous_productToMulAut _)) (hm.comp (continuous_productToMulAut _))
    have h4 : om p (productToMulAut Y y ∘ Y.a) (productToMulAut Y y ∘ Y.b) (l.comp s) (m.comp s) = om p Y.a Y.b l m := by simp [om, s]
    rw [h2, mul_left_comm, ← h3, h4] at h1
    exact h1.trans (by simp)
  · have := h.2 (l.comp s) (hl.comp (continuous_productToMulAut _)) (productToMulAut Y y q)
    rw [MonoidHom.comp_apply, map_div, show s (productToMulAut Y y q) = q by simp [s]] at this
    exact this
theorem exists_productToMulAut_eq_and_snd_eq (c : MulAut Y.Q) (h : Continuous c) (u) : ∃ x : tzP Y, productToMulAut Y x = c ∧ x.2 = u :=
  ⟨(unitOfContinuousMulAut c h (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv) h), u), rfl, rfl⟩
theorem continuous_action_kappa_uncurry (Z : Ac Y) : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 :=
  (Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff.2 (by simp only [Function.comp_def, (Z.inn _ _).1]; have := Z.con.1; fun_prop)
theorem exists_continuous_hom_productToMulAut_eq (Z : Ac Y) : ∃ φ : Z.E →* tzP Y, Continuous φ ∧ ∀ e, productToMulAut Y (φ e) = Z.κ e ∧ (φ e).2 = padicCyclotomicChar (Z.pr e) := by
  choose f u v using fun e => exists_productToMulAut_eq_and_snd_eq (Z.κ e) ((continuous_action_kappa_uncurry Z).comp (Continuous.prodMk_right e)) (padicCyclotomicChar (Z.pr e))
  let φ : Z.E →* tzP Y := .mk' f fun x y => ext_of_productToMulAut_eq_of_snd_eq (by simp [u]) (by simp [v])
  have c (q) : Continuous fun e => meF (φ e).1.1 q := ((continuous_action_kappa_uncurry Z).comp (Continuous.prodMk_left q)).congr fun e => (DFunLike.congr_fun (u e) q).symm
  have cc : Continuous (padicCyclotomicChar : padicAbsGaloisGroup p → ℤ_[p]ˣ) := Units.continuous_iff.2 ⟨padicCyclotomicChar_cont, by simp only [← map_inv]; exact padicCyclotomicChar_cont.comp continuous_inv⟩
  refine ⟨φ, Continuous.prodMk (f := fun e => (φ e).1) (Units.continuous_iff.2 ⟨continuous_of_continuous_meF_apply c, continuous_of_continuous_meF_apply fun q => ?_⟩) ((cc.comp Z.con.2.2).congr fun e => (v e).symm), fun e => ⟨u e, v e⟩⟩
  simpa only [Function.comp_def, map_inv, Prod.fst_inv] using (c q).comp continuous_inv
theorem exists_open_normal_le_trivialModPSubgroup (Z : Ac Y) (U : OpenNormalSubgroup Z.E) {c : MulAut Y.Q} (h : CommutesInOuterGroup Z (Z.pr.ker ⊓ U) c) :
    ∃ W : Subgroup Z.E, W.Normal ∧ IsOpen (W : Set Z.E) ∧ (∀ q, Z.j q ∈ W) ∧ W ≤ trivialModPSubgroup p Z.κ ∧ CommutesInOuterGroup Z (Z.pr.ker ⊓ W) c := by
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U.isOpen.inter (isOpen_trivialModPSubgroup (proP_su_group Y) Y.sf (continuous_action_kappa_uncurry Z))) ⟨one_mem _, one_mem _⟩
  have : Z.j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ x; exact ⟨_, (Z.inn x q).1⟩⟩
  refine ⟨V.toSubgroup ⊔ Z.j.range, inferInstance, Subgroup.isOpen_mono le_sup_left V.isOpen, fun q => Subgroup.mem_sup_right ⟨q, rfl⟩, sup_le (fun x m => (hV m).2) ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩ l _ y; simp [kappa_j_eq_mulAut_conj]
  · rintro e ⟨k, m⟩
    obtain ⟨u, m', _, ⟨q, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
    obtain ⟨r, s⟩ := h u ⟨by simpa [(Z.inn 1 q).2] using k, (hV m').1⟩
    refine ⟨c⁻¹ q⁻¹ * r * q, ?_⟩
    rw [map_mul, kappa_j_eq_mulAut_conj, ← mul_assoc, s]
    ext y
    simp [mul_assoc]
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
