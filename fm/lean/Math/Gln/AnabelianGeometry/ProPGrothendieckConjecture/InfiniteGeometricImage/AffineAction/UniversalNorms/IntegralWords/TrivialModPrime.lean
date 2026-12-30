import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RankOneNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Corestriction

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U V : Subgroup Y.Q} {κ : MulAut Y.Q}

theorem continuous_toZMod₂ : Continuous (PadicInt.toZMod (p := p)) := IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun x => ⟨Metric.ball x 1, Metric.isOpen_ball, by simp, fun y m =>
  sub_eq_zero.1 ((map_sub _ y x).symm.trans (PadicInt.ker_toZMod.ge (PadicInt.mem_nonunits.2 (mem_ball_iff_norm.1 m))))⟩)

def isNormPair (U V : Subgroup Y.Q) (a b : Y.Q → ℤ_[p]) : Prop := IsZeroExtendedHom V a ∧ IsZeroExtendedHom U b ∧ ∀ z ∈ V, b z = AbsoluteGrothendieck.SurfaceGroupFreeCover.cor U V a z

theorem corestriction_of_isNormPair {a b : Y.Q → ℤ_[p]} (h : isNormPair U V a b) : C.IsNormOfForm U V b a :=
  ⟨h.2.1, h.1, fun z hz => h.2.2 z (by simpa using hz 1 U.one_mem)⟩

theorem Ho_sub₂ {O : Subgroup Y.Q} {a b : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom O a) (h' : IsZeroExtendedHom O b) : IsZeroExtendedHom O (a - b) :=
  Ho_of_mem_span (sub_mem (Submodule.subset_span h) (Submodule.subset_span h'))

theorem Ho_smul {O : Subgroup Y.Q} {a : Y.Q → ℤ_[p]} (c : ℤ_[p]) (h : IsZeroExtendedHom O a) : IsZeroExtendedHom O (c • a) :=
  Ho_of_mem_span (Submodule.smul_mem _ c (Submodule.subset_span h))

theorem isNormPair_unique (oV : IsOpen (V : Set Y.Q)) (le : V ≤ U) {a b b' : Y.Q → ℤ_[p]} (h : isNormPair U V a b) (h' : isNormPair U V a b') : b = b' := by
  have e := (Ho_indicator_and_eq_zero_of_restrict (isForm_padicComplex_comp (Ho_sub₂ h.2.1 h'.2.1)) oV le).2 fun y hy => by simp [h.2.2 y hy, h'.2.2 y hy]
  funext z
  have := congrFun e z
  simp only [Function.comp_apply, Pi.sub_apply, Pi.zero_apply] at this
  exact sub_eq_zero.1 (zC_injective (this.trans (map_zero _).symm))

theorem isNormPair_zero : isNormPair U V 0 0 :=
  ⟨Ho_of_mem_span (zero_mem _), Ho_of_mem_span (zero_mem _), fun z _ => by simp [AbsoluteGrothendieck.SurfaceGroupFreeCover.cor]⟩

theorem isNormPair_sub (oV : IsOpen (V : Set Y.Q)) {a b a' b' : Y.Q → ℤ_[p]} (h : isNormPair U V a b) (h' : isNormPair U V a' b') : isNormPair U V (a - a') (b - b') := by
  have := AbsoluteGrothendieck.SurfaceGroupFreeCover.finite_quotient_subgroupOf_of_isOpen U V oV
  exact ⟨Ho_sub₂ h.1 h'.1, Ho_sub₂ h.2.1 h'.2.1, fun z hz => by
    rw [Pi.sub_apply, h.2.2 z hz, h'.2.2 z hz, ← AbsoluteGrothendieck.SurfaceGroupFreeCover.corestriction_sub]; rfl⟩

theorem isNormPair_smul (oV : IsOpen (V : Set Y.Q)) (c : ℤ_[p]) {a b : Y.Q → ℤ_[p]} (h : isNormPair U V a b) : isNormPair U V (c • a) (c • b) := by
  have := AbsoluteGrothendieck.SurfaceGroupFreeCover.finite_quotient_subgroupOf_of_isOpen U V oV
  exact ⟨Ho_smul c h.1, Ho_smul c h.2.1, fun z hz => by
    rw [Pi.smul_apply, h.2.2 z hz, smul_eq_mul]
    exact (AbsoluteGrothendieck.SurfaceGroupFreeCover.corestriction_map U V (AddMonoidHom.mulLeft c) a z).symm⟩

theorem isNormPair_add (oV : IsOpen (V : Set Y.Q)) {a b a' b' : Y.Q → ℤ_[p]} (h : isNormPair U V a b) (h' : isNormPair U V a' b') : isNormPair U V (a + a') (b + b') := by
  have := isNormPair_sub oV h (isNormPair_sub oV isNormPair_zero h')
  simpa using this

theorem isNormPair_sum (oV : IsOpen (V : Set Y.Q)) {ι : Type} (s : Finset ι) (c : ι → ℤ_[p]) {a b : ι → Y.Q → ℤ_[p]} (h : ∀ i, isNormPair U V (a i) (b i)) :
    isNormPair U V (∑ i ∈ s, c i • a i) (∑ i ∈ s, c i • b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNormPair_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact isNormPair_add oV (isNormPair_smul oV _ (h i)) ih

section
variable (hI : IsIntersectionPairingFamily I) (cU : IsOpenCharacteristicSubgroup U) (cV : IsOpenCharacteristicSubgroup V) (le : V ≤ U)
include hI cU cV le

theorem isNormPair_pairing {y} (m : y ∈ V) : isNormPair U V (I V y) (I U y) :=
  ⟨u_ho hI cV.1 m, u_ho hI cU.1 (le m), fun z hz => ((hI U cU.1).2.2.2.1 V le cV.1 y m).2.2 z fun u _ => by
    simpa using (normal_of_Cr cV).conj_mem z hz u⁻¹⟩

theorem isNormPair_comp (cκ : Continuous κ) (hκ : HasMultiplier₂ κ 1) {a b : Y.Q → ℤ_[p]} (h : isNormPair U V a b) : isNormPair U V (a ∘ κ) (b ∘ κ) := by
  obtain ⟨y, my, rfl⟩ := ((hI V cV.1).1 a).1 h.1
  obtain rfl := isNormPair_unique cV.1 le h (isNormPair_pairing hI cU cV le my)
  have e : ∀ O, IsOpenCharacteristicSubgroup O → I O y ∘ κ = I O (κ⁻¹ y) := fun O cO => funext fun z => by
    have := (hI O cO.1).2.2.1 κ 1 hκ (Ke_of_Cr cO cκ) (κ⁻¹ y) z
    simpa using this
  rw [e V cV, e U cU]
  exact isNormPair_pairing hI cU cV le (((Ke_of_Cr cV cκ).2 (κ⁻¹ y)).1 (by simpa using my))

theorem isNormPair_of_smul (c : ℤ_[p]) {a b : Y.Q → ℤ_[p]} (ha : IsZeroExtendedHom V a) (h : isNormPair U V (c • a) b) : ∃ b', isNormPair U V a b' ∧ b = c • b' := by
  obtain ⟨y, my, rfl⟩ := ((hI V cV.1).1 a).1 ha
  exact ⟨I U y, isNormPair_pairing hI cU cV le my, isNormPair_unique cV.1 le h (isNormPair_smul cV.1 c (isNormPair_pairing hI cU cV le my))⟩
end

theorem comp_sub_eq_prime_smul (cV : IsOpenCharacteristicSubgroup V) (cκ : Continuous κ) (T : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → f ∘ κ = f) {a : Y.Q → ℤ_[p]} (ha : IsZeroExtendedHom V a) :
    ∃ a', IsZeroExtendedHom V a' ∧ a ∘ κ - a = (p : ℤ_[p]) • a' := by
  have hf : IsZeroExtendedHom V (PadicInt.toZMod ∘ a) := ⟨continuous_toZMod₂.comp ha.1, fun x hx => by simp [ha.2.1 x hx], fun x hx y hy => by simp [ha.2.2 x hx y hy]⟩
  have hd : IsZeroExtendedHom V (a ∘ κ - a) := Ho_sub₂ (isForm_comp_of_isOpenInvariant ha cκ (Ke_of_Cr cV cκ)) ha
  have dv : ∀ z, (p : ℤ_[p]) ∣ (a ∘ κ - a) z := fun z => by
    have h1 := congrFun (T _ hf) z
    simp only [Function.comp_apply] at h1
    have h2 : (a ∘ κ - a) z ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [RingHom.mem_ker, Pi.sub_apply, map_sub, Function.comp_apply, h1, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at h2
    exact Ideal.mem_span_singleton.1 h2
  obtain ⟨g, x, L, -, B⟩ := exists_surface_generators_dual_basis Y cV.1
  choose e he using fun i => dv ((Subtype.val ∘ x) i)
  refine ⟨∑ i, e i • L i, Ho_of_mem_span (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (B.1 i).1)), funext fun y => ?_⟩
  rw [B.z hd y]
  simp only [he, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end ProPGrothendieck.SO.A
