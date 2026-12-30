import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.ComparisonAndCount
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.ConvolutionOperator
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeConvolutionHomotopy
open ArtinGaloisProofs.LocalLevelHeckeOperator
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem exists_valid (h6 : LevelSubgroupOpenCompact (B := B)) (hh : RamifiedHeckeFunction D c W0) : ∃ Rs, Valid D hh Rs := by
  obtain ⟨-, hop, hcp⟩ := h6 D 0 1 le_rfl
  have : DiscreteTopology (FiniteAdelicGL₁₁ D ⧸ LevelSubgroup D 0 1) := QuotientGroup.discreteTopology hop
  obtain ⟨R0, hR0⟩ := hh.cpt
  have hfin : ({q : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D | hh.h q.out ≠ 0}).Finite := by
    refine Set.Finite.of_finite_image (f := fun q => ((q.out : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ LevelSubgroup D 0 1))
      (Set.Finite.subset (Set.Finite.biUnion R0.finite_toSet fun x _ =>
        ((hcp.image (continuous_id.mul continuous_const : Continuous fun u : FiniteAdelicGL₁₁ D => u * x)).image
          QuotientGroup.continuous_mk).finite_of_discrete) ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨x, hx, u, hu, u', hu', e⟩ := hR0 _ hq
      refine Set.mem_biUnion (Finset.mem_coe.2 hx) ⟨u * x, ⟨u, mem_levelSubgroup_of_mem_tameLevelSet D hu, rfl⟩, ?_⟩
      refine QuotientGroup.eq.2 ?_
      rw [e, inv_mul_cancel_left]
      exact mem_levelSubgroup_of_mem_tameLevelSet D hu'
    · intro q hq q' hq' e
      have e' := QuotientGroup.eq.1 e
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
      refine QuotientGroup.eq.2 fun w => ⟨fun hw => localComponent_mem_congruenceSubgroup_outsideP D e' w hw, fun hw => ?_⟩
      rw [map_mul, map_inv, hh.supp _ hq w hw, hh.supp _ hq' w hw, inv_one, one_mul]
  have hinv : ∀ y : FiniteAdelicGL₁₁ D, hh.h (y : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D).out = hh.h y := fun y => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (TameLocalLevelSubgroup D) y
    rw [hu]
    have := hh.binv y 1 u (TameLocalLevelSubgroup D).one_mem u.2
    rwa [one_mul] at this
  refine ⟨hfin.toFinset.image Quotient.out, fun x hx => ?_, fun y hy => ⟨(y : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D).out, ⟨?_, ?_⟩, ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    exact hfin.mem_toFinset.1 hq
  · exact Finset.mem_image.2 ⟨_, hfin.mem_toFinset.2 (show hh.h _ ≠ 0 by rw [hinv]; exact hy), rfl⟩
  · exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (y : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D))
  · rintro z ⟨hz, hz'⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hz
    have : q = (y : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D) := by rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.2 hz'
    rw [this]

theorem h_right (hh : RamifiedHeckeFunction D c W0) (x : FiniteAdelicGL₁₁ D) {s : FiniteAdelicGL₁₁ D} (hs : s ∈ LocalLevelProductSet D) : hh.h (x * s) = hh.h x := by
  have := hh.binv x 1 s (TameLocalLevelSubgroup D).one_mem hs
  rwa [one_mul] at this

section conv
variable (hh hh' : RamifiedHeckeFunction D c W0) (Rs Rs' : Finset (FiniteAdelicGL₁₁ D))

def cv (g : FiniteAdelicGL₁₁ D) : c.O := ∑ x ∈ Rs, hh.h x * hh'.h (x⁻¹ * g)

theorem exists_ne_zero_of_convolution_ne_zero₃ {g : FiniteAdelicGL₁₁ D} (hg : cv hh hh' Rs g ≠ 0) : ∃ x ∈ Rs, hh.h x ≠ 0 ∧ hh'.h (x⁻¹ * g) ≠ 0 := by
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  exact ⟨x, hx, left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

def conv (hR : Valid D hh Rs) (hR' : Valid D hh' Rs') : RamifiedHeckeFunction D c W0 where
  h := cv hh hh' Rs
  supp g hg w hw := by
    obtain ⟨x, -, h1, h2⟩ := exists_ne_zero_of_convolution_ne_zero₃ hh hh' Rs hg
    have := hh'.supp _ h2 w hw
    rwa [map_mul, map_inv, hh.supp x h1 w hw, inv_one, one_mul] at this
  cpt := ⟨(Rs ×ˢ Rs').image fun z => z.1 * z.2, fun g hg => by
    obtain ⟨x, hx, -, h2⟩ := exists_ne_zero_of_convolution_ne_zero₃ hh hh' Rs hg
    obtain ⟨y, ⟨hy, hyu⟩, -⟩ := hR'.2 _ h2
    refine ⟨x * y, Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩, 1, (TameLocalLevelSubgroup D).one_mem, _, hyu, ?_⟩
    group⟩
  binv g u u' hu hu' := by
    refine sum_reindex D hh hR hR ((TameLocalLevelSubgroup D).inv_mem hu) _ _ fun x hx x' hx' hm => ?_
    have e : hh.h x = hh.h x' := by
      rw [← h_left D hh ((TameLocalLevelSubgroup D).inv_mem hu) x, ← h_right hh x' hm, mul_inv_cancel_left]
    have e' : x⁻¹ * (u * g * u') = (x'⁻¹ * (u⁻¹ * x))⁻¹ * (x'⁻¹ * g) * u' := by group
    rw [e, e', hh'.binv _ _ _ ((TameLocalLevelSubgroup D).inv_mem hm) hu']
  integ g v hv := by
    have key : ((cv hh hh' Rs g : c.O) : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D g) v = ∑ x ∈ Rs,
        ((hh.h x : c.O) : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D x)
          (((hh'.h (x⁻¹ * g) : c.O) : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D (x⁻¹ * g)) v) := by
      simp only [cv, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, smul_smul, ← Module.End.mul_apply, ← map_mul, ← pPart_mul, mul_inv_cancel_left]
    show ((cv hh hh' Rs g : c.O) : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D g) v ∈ DescendedBasicLattice c W0
    rw [key]
    exact Submodule.sum_mem _ fun x _ => hh.integ x _ (hh'.integ _ v hv)
end conv

section sc
variable {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
  [Algebra O A]

theorem scAct_zero (a : PadicGeneralLinearProduct D) : scAct D Lt A 0 a = 0 := by
  have h : ∀ y ∈ Lt, ((0 : Ql B.p) • WeylModulePadicRepresentation W a) y ∈ Lt := fun y _ => by simp
  have e : (((0 : Ql B.p) • WeylModulePadicRepresentation W a).restrictScalars O).restrict h = 0 := LinearMap.ext fun v => Subtype.ext (by simp)
  rw [scAct, dif_pos h, e, LinearMap.baseChange_zero]

theorem scAct_add (r r' : Ql B.p) (a : PadicGeneralLinearProduct D) (h : ∀ y ∈ Lt, (r • WeylModulePadicRepresentation W a) y ∈ Lt) (h' : ∀ y ∈ Lt, (r' • WeylModulePadicRepresentation W a) y ∈ Lt) :
    scAct D Lt A (r + r') a = scAct D Lt A r a + scAct D Lt A r' a := by
  have h'' : ∀ y ∈ Lt, ((r + r') • WeylModulePadicRepresentation W a) y ∈ Lt := fun y hy => by
    rw [add_smul]; exact Lt.add_mem (h y hy) (h' y hy)
  rw [scAct, dif_pos h'', scAct, dif_pos h, scAct, dif_pos h', ← LinearMap.baseChange_add]
  exact congrArg _ (LinearMap.ext fun v => Subtype.ext (by simp [add_smul]))

theorem scAct_sum {ι : Type} (s : Finset ι) (r : ι → Ql B.p) (a : PadicGeneralLinearProduct D) (h : ∀ i ∈ s, ∀ y ∈ Lt, (r i • WeylModulePadicRepresentation W a) y ∈ Lt) :
    scAct D Lt A (∑ i ∈ s, r i) a = ∑ i ∈ s, scAct D Lt A (r i) a := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, scAct_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, scAct_add _ _ _ _ _ (h i (Finset.mem_insert_self i s)) ?_,
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]
    intro y hy
    rw [Finset.sum_smul, LinearMap.sum_apply]
    exact Lt.sum_mem fun j hj => h j (Finset.mem_insert_of_mem hj) y hy

theorem scAct_comp (r r' : Ql B.p) (a b : PadicGeneralLinearProduct D) (ha : ∀ y ∈ Lt, (r • WeylModulePadicRepresentation W a) y ∈ Lt)
    (hb : ∀ y ∈ Lt, (r' • WeylModulePadicRepresentation W b) y ∈ Lt) (m : TensorProduct O A Lt) :
    scAct D Lt A r a (scAct D Lt A r' b m) = scAct D Lt A (r * r') (a * b) m := by
  have e : ∀ y, ((r * r') • WeylModulePadicRepresentation W (a * b)) y = (r • WeylModulePadicRepresentation W a) ((r' • WeylModulePadicRepresentation W b) y) := fun y => by
    simp only [LinearMap.smul_apply, map_mul, Module.End.mul_apply, map_smul, smul_smul]
    rw [mul_comm r r']
  have hab : ∀ y ∈ Lt, ((r * r') • WeylModulePadicRepresentation W (a * b)) y ∈ Lt := fun y hy => by
    rw [e]; exact ha _ (hb y hy)
  rw [scAct, dif_pos ha, scAct, dif_pos hb, scAct, dif_pos hab, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  congr 2
  exact LinearMap.ext fun v => Subtype.ext (e v.1).symm
end sc

section comp
variable (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
  (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1))

include H in
theorem term_inv (hh : RamifiedHeckeFunction D c W0) (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (g x x' : FiniteAdelicGL₁₁ D)
    (hx : hh.h x ≠ 0) (hx' : hh.h x' ≠ 0) (hm : x'⁻¹ * x ∈ LocalLevelProductSet D) :
    scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh.h x : c.O) : Ql B.p) (pPart D x) (f.1 (g * x)) =
      scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh.h x' : c.O) : Ql B.p) (pPart D x') (f.1 (g * x')) := by
  have := compat D c W0 n 𝔞 cc H hh f g 1 x x' hx hx' (by rw [OneMemClass.coe_one, adelicRestrictToPlaces_outsideP_one, one_mul]; exact hm)
  rw [OneMemClass.coe_one, mul_one, inv_one, map_one] at this
  exact this

theorem isHeckeAlgebraOperator_unique₂ (hh : RamifiedHeckeFunction D c W0) {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : Valid D hh Rs)
    {ψ φ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ) (h' : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh φ) : ψ = φ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext <| LinearMap.ext fun f =>
    Subtype.ext (funext fun g => (h Rs hR.1 hR.2 f g).trans (h' Rs hR.1 hR.2 f g).symm))

include H in
theorem isHeckeAlgebraOperator_comp (hh hh' : RamifiedHeckeFunction D c W0) {Rs Rs' : Finset (FiniteAdelicGL₁₁ D)} (hR : Valid D hh Rs) (hR' : Valid D hh' Rs')
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ) (h' : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh' ψ') :
    IsHeckeAlgebraOperator D c W0 n 𝔞 cc (conv hh hh' Rs Rs' hR hR') (ψ' ≫ ψ) := by
  intro T hT1 hT2 f g
  show (Rep.fn D ψ (Rep.fn D ψ' f)).1 g = _
  rw [h Rs hR.1 hR.2]
  simp only [h' Rs' hR'.1 hR'.2, map_sum]
  let Q : Finset (FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D) := (Rs ×ˢ Rs').image fun z => ((z.1 * z.2 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D)
  let Z : Finset (FiniteAdelicGL₁₁ D) := Q.image Quotient.out
  let cH := conv hh hh' Rs Rs' hR hR'
  have hval : Valid D cH (Z.filter fun z => cH.h z ≠ 0) := by
    refine ⟨fun z hz => (Finset.mem_filter.1 hz).2, fun y hy => ?_⟩
    obtain ⟨x, hx, -, h2⟩ := exists_ne_zero_of_convolution_ne_zero₃ hh hh' Rs hy
    obtain ⟨y', ⟨hy', hyu⟩, -⟩ := hR'.2 _ h2
    have hq : ((x * y' : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D) = (y : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D) := QuotientGroup.eq.2 (by
      rw [mul_inv_rev, mul_assoc]; exact hyu)
    have hu : (y : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D).out⁻¹ * y ∈ TameLocalLevelSubgroup D := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    refine ⟨(y : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D).out, ⟨Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, Finset.mem_image.2
      ⟨(x, y'), Finset.mem_product.2 ⟨hx, hy'⟩, hq⟩, rfl⟩, ?_⟩, hu⟩, ?_⟩
    · rw [← h_right cH _ hu, mul_inv_cancel_left]; exact hy
    · rintro z ⟨hz, hz'⟩
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hz).1
      have : q = (y : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D) := by rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.2 hz'
      rw [this]
  refine Eq.trans ?_ (sum_reindex D cH ⟨hT1, hT2⟩ hval (TameLocalLevelSubgroup D).one_mem _ _ fun z hz z' hz' hm =>
    term_inv n 𝔞 cc H cH f g z z' (hT1 z hz) (hval.1 z' hz') (by rwa [one_mul] at hm)).symm
  rw [Finset.sum_filter_of_ne (s := Z) (p := fun z => cH.h z ≠ 0) fun z _ hz h0 => hz (by
    rw [h0, ZeroMemClass.coe_zero, scAct_zero, LinearMap.zero_apply])]
  have hint : ∀ z, ∀ x ∈ Rs, ∀ y ∈ DescendedBasicLattice c W0,
      ((((hh.h x : c.O) : Ql B.p) * ((hh'.h (x⁻¹ * z) : c.O) : Ql B.p)) • WeylModulePadicRepresentation (WFb W0) (pPart D z)) y ∈ DescendedBasicLattice c W0 := by
    intro z x _ y hy
    have := hh.integ x _ (hh'.integ (x⁻¹ * z) y hy)
    simp only [LinearMap.smul_apply, map_smul, smul_smul, ← Module.End.mul_apply, ← map_mul, ← pPart_mul,
      mul_inv_cancel_left] at this
    rw [mul_comm, LinearMap.smul_apply]
    exact this
  have hz : ∀ z, scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((cH.h z : c.O) : Ql B.p) (pPart D z) (f.1 (g * z)) =
      ∑ x ∈ Rs, scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh.h x : c.O) : Ql B.p) (pPart D x)
        (scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh'.h (x⁻¹ * z) : c.O) : Ql B.p) (pPart D (x⁻¹ * z))
          (f.1 (g * x * (x⁻¹ * z)))) := by
    intro z
    show scAct D _ _ ((cv hh hh' Rs z : c.O) : Ql B.p) _ _ = _
    simp only [cv, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    rw [scAct_sum _ _ _ _ _ (hint z), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [scAct_comp _ _ _ _ _ _ (hh.integ x) (hh'.integ _), ← pPart_mul, mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left]
  rw [Finset.sum_congr rfl fun z _ => hz z, Finset.sum_comm (s := Z)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← map_sum, ← map_sum]
  congr 1
  let G : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n 𝔞 := fun y =>
    scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh'.h y : c.O) : Ql B.p) (pPart D y) (f.1 (g * x * y))
  let T' : Finset (FiniteAdelicGL₁₁ D) := (Z.image fun z => x⁻¹ * z).filter fun y => hh'.h y ≠ 0
  have hT' : Valid D hh' T' := by
    refine ⟨fun y hy => (Finset.mem_filter.1 hy).2, fun y hy => ?_⟩
    obtain ⟨y', ⟨hy', hyu⟩, -⟩ := hR'.2 y hy
    have hq : ((x * y' : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D) = ((x * y : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D) := QuotientGroup.eq.2 (by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact hyu)
    have hu : ((x * y : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D).out⁻¹ * (x * y) ∈ TameLocalLevelSubgroup D := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    refine ⟨x⁻¹ * ((x * y : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D).out, ⟨Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_,
      Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨(x, y'), Finset.mem_product.2 ⟨hx, hy'⟩, hq⟩, rfl⟩, rfl⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← h_right hh' _ hu, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]; exact hy
    · show (x⁻¹ * _)⁻¹ * y ∈ LocalLevelProductSet D
      rw [mul_inv_rev, inv_inv, mul_assoc]; exact hu
    · rintro z ⟨hz1, hz'⟩
      obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hz1).1
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hz0
      have : q = ((x * y : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ TameLocalLevelSubgroup D) := by
        rw [← QuotientGroup.out_eq' q]
        refine QuotientGroup.eq.2 ?_
        rwa [mul_inv_rev, inv_inv, mul_assoc] at hz'
      rw [this]
  show ∑ y ∈ Rs', G y = ∑ z ∈ Z, G (x⁻¹ * z)
  rw [← Finset.sum_image (f := G) (g := fun z => x⁻¹ * z) fun a _ b _ e => mul_left_cancel e,
    ← Finset.sum_filter_of_ne (s := Z.image fun z => x⁻¹ * z) (p := fun y => hh'.h y ≠ 0) fun y _ hy h0 => hy (by
      simp only [G]; rw [h0, ZeroMemClass.coe_zero, scAct_zero, LinearMap.zero_apply])]
  exact sum_reindex D hh' hR' hT' (TameLocalLevelSubgroup D).one_mem _ _ fun y hy y' hy' hm =>
    term_inv n 𝔞 cc H hh' f (g * x) y y' (hR'.1 y hy) (hT'.1 y' hy') (by rwa [one_mul] at hm)
end comp

end ArtinGaloisProofs.HeckeConvolutionHomotopy
