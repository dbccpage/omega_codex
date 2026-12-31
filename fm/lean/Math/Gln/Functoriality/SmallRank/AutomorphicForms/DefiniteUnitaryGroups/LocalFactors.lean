import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.IntegralModel
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.OpenSubgroupsLocal
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {K : Fld} [NumberField K] {a : ℕ} {v : HeightOneSpectrum (𝓞 K)}

theorem maximalCompact_eq₂ : Kx v a = SymplecticTransfer.IntegralGLSubgroup v (Fin a) := by
  unfold Kx Par SymplecticTransfer.IntegralGLSubgroup
  congr 1; ext g
  simp [SymplecticTransfer.IsIntegralMatrix₃]
  constructor
  · intro h; exact ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩
  · intro h i j; exact ⟨h.1 i j, h.2 i j⟩

theorem mem_maximalCompact₂ {g : Gv v a} : g ∈ Kx v a ↔ (∀ i j, Valued.v (g.val i j) ≤ 1) ∧ ∀ i j, Valued.v (g⁻¹.val i j) ≤ 1 := by
  rw [maximalCompact_eq₂, SymplecticTransfer.mem_integralGLSubgroup]; simp [SymplecticTransfer.IsIntegralMatrix₃]

variable [IsCMField K] {T : Finset (Ideal Zb)}
  {B : Type} [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B]
  {C : AdConj K} {S : Finset (AutomorphyLiftingStatement.Pl K)} {F : DefiniteUnitaryGroup.Frame a B C S} (H : DefiniteUnitaryGroup.FrameFacts F)
  (hG : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → w ∉ S ∧ conjPlace K w ≠ w)

def iot (w : Pl K) (hw : conjPlace K w ≠ w) : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C := Classical.choose (H.iota w hw)

theorem localInclusion_spec (w : Pl K) (hw : conjPlace K w ≠ w) : (iot H w hw).range = DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w ∧
    (∀ x, DefiniteUnitaryGroup.prG C w (iot H w hw x) = x) ∧
    ∀ x, iot H w hw x ∈ F.K ↔ (x : DefiniteUnitaryGroup.LocalAlgebraAt B w) ∈ F.O w ∧ ((x⁻¹ : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) : DefiniteUnitaryGroup.LocalAlgebraAt B w) ∈ F.O w :=
  (Classical.choose_spec (H.iota w hw)).2

include hG in
def fi (w : Pl K) : Gv w a →* DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C :=
  if h : Gd (PolarisedDeformation.kp K) T w then (iot H w (hG w h).2).comp
    (Units.map (F.ψ w (hG w h).1).symm.toRingEquiv.toRingHom.toMonoidHom) else 1

variable (F) in
include hG in
def fp (w : Pl K) : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Gv w a :=
  if h : Gd (PolarisedDeformation.kp K) T w then DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w (hG w h).1) else 1

include hG in
theorem localProjection_localInclusion₂ (w : Pl K) (h : Gd (PolarisedDeformation.kp K) T w) (x : Gv w a) : fp F hG w (fi H hG w x) = x := by
  unfold fp fi; rw [dif_pos h, dif_pos h]
  ext i j
  simp [DefiniteUnitaryGroup.splitPlaceProjection, (localInclusion_spec H w (hG w h).2).2.1]

include hG in
theorem localInclusion_mem_localGL (w : Pl K) (h : Gd (PolarisedDeformation.kp K) T w) (x : Gv w a) : fi H hG w x ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w := by
  unfold fi; rw [dif_pos h, ← (localInclusion_spec H w (hG w h).2).1]; exact ⟨_, rfl⟩

include hG in
theorem fp_eq_one {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) {g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C} :
    fp F hG w g = (1 : Gv w a) ↔ DefiniteUnitaryGroup.prG C w g = 1 := by
  unfold fp; rw [dif_pos h]; exact DefiniteUnitaryGroup.iw_eq_one_iff_prG_eq_one _

include H hG in
theorem localProjection_mem_maximalCompact {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C} (hu : u ∈ F.K) :
    fp F hG w u ∈ Kx w a := by
  have key : ∀ g ∈ F.K, ∀ i j, Valued.v ((fp F hG w g : Gv w a).val i j) ≤ 1 := fun g hg i j => by
    have := (H.mem_K g).1 hg w
    rw [← SetLike.mem_coe, F.O_spl w (hG w h).1] at this
    unfold fp; rw [dif_pos h]; exact this i j
  refine mem_maximalCompact₂.2 ⟨key u hu, fun i j => ?_⟩
  rw [← map_inv]; exact key _ (F.K.inv_mem hu) i j

include hG in
theorem fi_mem_K_of_mem_Kx {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) {x : Gv w a} (hx : x ∈ Kx w a) : fi H hG w x ∈ F.K := by
  unfold fi; rw [dif_pos h]
  refine ((localInclusion_spec H w (hG w h).2).2.2 _).2 ⟨?_, ?_⟩
  · rw [← SetLike.mem_coe, F.O_spl w (hG w h).1]
    intro i j; simpa using (mem_maximalCompact₂.1 hx).1 i j
  · rw [← SetLike.mem_coe, F.O_spl w (hG w h).1]
    intro i j; simpa [← map_inv] using (mem_maximalCompact₂.1 hx).2 i j

variable (T) in
include hG H in
def fac (hA : ∀ w w' : Pl K, Gd (PolarisedDeformation.kp K) T w → Gd (PolarisedDeformation.kp K) T w' → Apart (PolarisedDeformation.kp K) w w' →
    w' ≠ w ∧ w' ≠ conjPlace K w) : Fac (PolarisedDeformation.kp K) K T a (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) F.K where
  i := fi H hG
  p := fp F hG
  pi w h x := localProjection_localInclusion₂ H hG w h x
  po w w' h h' hap x := (fp_eq_one hG h').2 (DefiniteUnitaryGroup.mem_Gv'.1 (localInclusion_mem_localGL H hG w h x) w' (hA w w' h h' hap).1
    (hA w w' h h' hap).2)
  cm w h g x hg := by
    have h1 := (fp_eq_one hG h).1 hg
    have h2 := DefiniteUnitaryGroup.UnitaryClosureOpenness.unitaryComponent_conjPlace_eq_one h1
    exact (H.cm w _ (localInclusion_mem_localGL H hG w h x) g (DefiniteUnitaryGroup.mem_trivialComponentsSubgroup_iff.2 fun u hu => by
      rcases hu with rfl | hu
      · exact h1
      · rw [Set.mem_singleton_iff.1 hu]; exact h2)).symm
  pU w h u hu := localProjection_mem_maximalCompact H hG h hu
  iU w h x hx := fi_mem_K_of_mem_Kx H hG h hx

end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {K : Fld} [NumberField K] [IsCMField K] {a : ℕ}
  {B : Type} [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B]
  {C : AdConj K} {S : Finset (AutomorphyLiftingStatement.Pl K)} {F : DefiniteUnitaryGroup.Frame a B C S} (H : DefiniteUnitaryGroup.FrameFacts F)
  {τT : Type} [Fintype τT] [DecidableEq τT] (w : τT → Pl K) (dd : τT → ℕ)
  (r : ∀ t, (DefiniteUnitaryGroup.LocalAlgebraAt B (w t))ˣ →* WeilDeligneTheory.Mat (dd t) ℂ)

abbrev TensorMultiIndex : Type := ∀ t, Fin (dd t)
variable (C) in
def ρ0 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix (TensorMultiIndex dd) (TensorMultiIndex dd) ℂ := DefiniteUnitaryGroup.piHom fun t => (r t).comp (DefiniteUnitaryGroup.prG C (w t))

theorem ρ0_congr {g g' : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C} (h : ∀ t, DefiniteUnitaryGroup.prG C (w t) g = DefiniteUnitaryGroup.prG C (w t) g') :
    ρ0 C w dd r g = ρ0 C w dd r g' := by
  ext i j; simp [ρ0, DefiniteUnitaryGroup.piHom, h]

include H in
theorem ρ0_open (hr : ∀ t, IsOpen {x | r t x = 1}) :
    IsOpen ((ρ0 C w dd r).ker : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)) := by
  have := H.top
  have V : IsOpen (⋂ t, (fun g => DefiniteUnitaryGroup.prG C (w t) g) ⁻¹' {x | r t x = 1}) :=
    isOpen_iInter_of_finite fun t => (hr t).preimage (H.projectionContinuous₂ (w t))
  have V1 : (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) ∈ ⋂ t, (fun g => DefiniteUnitaryGroup.prG C (w t) g) ⁻¹' {x | r t x = 1} := by simp
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (V.mem_nhds V1) fun g hg => ?_)
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq] at hg
  exact DefiniteUnitaryGroup.piHom_one _ fun t => hg t

include H in
theorem ρ0_fin (hr : ∀ t, IsOpen {x | r t x = 1}) : (ρ0 C w dd r '' (F.K : Set _)).Finite := by
  have := H.top
  have hc : CompactSpace F.K := isCompact_iff_compactSpace.1 H.K_cpt
  let N : Subgroup F.K := ((ρ0 C w dd r).comp F.K.subtype).ker
  have ho : IsOpen (N : Set F.K) := (ρ0_open H w dd r hr).preimage continuous_subtype_val
  have := N.quotient_finite_of_isOpen ho
  refine (Set.finite_range fun q : F.K ⧸ N => ρ0 C w dd r (q.out : F.K)).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨((⟨k, hk⟩ : F.K) : F.K ⧸ N), ?_⟩
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul N (⟨k, hk⟩ : F.K)
  simp only [e, Subgroup.coe_mul, map_mul]
  have : ρ0 C w dd r (h : F.K) = 1 := h.2
  rw [this, mul_one]
section ell
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
def eI : TensorMultiIndex dd ≃ Fin (Fintype.card (TensorMultiIndex dd)) := Fintype.equivFin _
variable (C) in
def ρ1 (g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) : Matrix (Fin (Fintype.card (TensorMultiIndex dd))) (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l) :=
  Matrix.reindex (eI dd) (eI dd) ((ρ0 C w dd r g⁻¹)ᵀ.map ι.symm)

theorem ρ1_one : ρ1 C w dd r ι 1 = 1 := by
  ext i j; simp [ρ1, Matrix.one_apply, (eI dd).symm.injective.eq_iff]

theorem ρ1_mul (g h : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) : ρ1 C w dd r ι (g * h) = ρ1 C w dd r ι g * ρ1 C w dd r ι h := by
  have e : (ρ0 C w dd r (g * h)⁻¹)ᵀ.map ι.symm =
      (ρ0 C w dd r g⁻¹)ᵀ.map ι.symm * (ρ0 C w dd r h⁻¹)ᵀ.map ι.symm := by
    rw [mul_inv_rev, map_mul, Matrix.transpose_mul]
    exact Matrix.map_mul (f := ι.symm.toRingHom)
  unfold ρ1; rw [e]; exact (Matrix.reindexAlgEquiv (Ql l) (Ql l) (eI dd)).map_mul _ _

theorem ρ1_congr {g g' : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C} (h : ∀ t, DefiniteUnitaryGroup.prG C (w t) g = DefiniteUnitaryGroup.prG C (w t) g') :
    ρ1 C w dd r ι g = ρ1 C w dd r ι g' := by
  unfold ρ1; rw [ρ0_congr w dd r (g := g⁻¹) (g' := g'⁻¹) fun t => by simp [h]]

variable (C F) in
def good (g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) : Prop := ∃ k ∈ F.K, ∀ t, DefiniteUnitaryGroup.prG C (w t) k = DefiniteUnitaryGroup.prG C (w t) g

variable (F) in
def ρℓ (X : GL (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) (g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) :
    Matrix (Fin (Fintype.card (TensorMultiIndex dd))) (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l) :=
  if good C F w g then X.val * ρ1 C w dd r ι g * X⁻¹.val else 1

theorem good_of_mem {g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ F.K) : good C F w g := ⟨g, hg, fun _ => rfl⟩

theorem ρℓ_rep (X : GL (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) : RepOn F.K (ρℓ F w dd r ι X) := by
  refine ⟨?_, fun g hg h hh => ?_⟩
  · rw [ρℓ, if_pos (good_of_mem w (one_mem _)), ρ1_one]; simp
  · rw [ρℓ, ρℓ, ρℓ, if_pos (good_of_mem w (mul_mem hg hh)), if_pos (good_of_mem w hg),
      if_pos (good_of_mem w hh), ρ1_mul]
    simp only [Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (X⁻¹.val), ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem ρℓ_inv (X : GL (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) {g g' : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C}
    (h : ∀ t, DefiniteUnitaryGroup.prG C (w t) g' = 1) : ρℓ F w dd r ι X (g * g') = ρℓ F w dd r ι X g := by
  have e : ∀ t, DefiniteUnitaryGroup.prG C (w t) (g * g') = DefiniteUnitaryGroup.prG C (w t) g := fun t => by simp [h t]
  have eg : good C F w (g * g') ↔ good C F w g := by simp only [good, e]
  unfold ρℓ; rw [ρ1_congr w dd r ι e]
  by_cases hg : good C F w g
  · rw [if_pos (eg.2 hg), if_pos hg]
  · rw [if_neg (mt eg.1 hg), if_neg hg]

set_option maxHeartbeats 1000000 in
include H in
theorem ρℓ_int (hL : Lat) (hr : ∀ t, IsOpen {x | r t x = 1}) : ∃ X : GL (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l),
    ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ g i j, ρℓ F w dd r ι X g i j ∈ OE E := by
  let Hs : Set (Matrix (Fin (Fintype.card (TensorMultiIndex dd))) (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) :=
    ρ1 C w dd r ι '' (F.K : Set _)
  have fin0 := ρ0_fin H w dd r hr
  have hfin : Hs.Finite := by
    have : Hs = (fun m => Matrix.reindex (eI dd) (eI dd) (mᵀ.map ι.symm)) '' (ρ0 C w dd r '' (F.K : Set _)) := by
      ext m; constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨_, ⟨k⁻¹, F.K.inv_mem hk, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨k⁻¹, F.K.inv_mem hk, by simp only [ρ1, inv_inv]⟩
    rw [this]; exact fin0.image _
  have h1 : (1 : Matrix _ _ (Ql l)) ∈ Hs := ⟨1, one_mem _, ρ1_one w dd r ι⟩
  have hm : ∀ x ∈ Hs, ∀ y ∈ Hs, x * y ∈ Hs := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩; exact ⟨g * h, mul_mem hg hh, ρ1_mul w dd r ι g h⟩
  obtain ⟨E, hE, hEm⟩ := (hL l _ Hs h1 hm).1 hfin
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ Hs, ∀ i j, ‖x i j‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hfin.image fun x => ∑ i, ∑ j, ‖x i j‖).bddAbove
    refine ⟨M, fun x hx i j => le_trans ?_ (hM ⟨x, hx, rfl⟩)⟩
    exact le_trans (Finset.single_le_sum (f := fun j => ‖x i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)) (Finset.single_le_sum (f := fun i => ∑ j, ‖x i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  obtain ⟨X, hX⟩ := (hL l _ Hs h1 hm).2 E hE hEm ⟨M, hM⟩
  refine ⟨X, E, hE, fun g i j => ?_⟩
  unfold ρℓ; split_ifs with hg
  · obtain ⟨k, hk, e⟩ := hg
    rw [← ρ1_congr w dd r ι e]; exact hX _ ⟨k, hk, rfl⟩ i j
  · rw [Matrix.one_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
end ell

end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {a : ℕ} {l : ℕ} [Fact l.Prime]
  (ι : Ql l ≃+* ℂ)
  {B : Type} [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B]
  {C : AdConj K} {S : Finset (AutomorphyLiftingStatement.Pl K)} {A : UnitaryTraceComparison.Arch a (E := K) B} (lw : UnitaryBaseChange.HighestWeightDatum A)
  {d : ℕ} (ξ : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix (Fin d) (Fin d) (Ql l)) (e' : Fin d ≃ lw.κ) (Y : GL lw.κ ℂ)
  {τT : Type} [Fintype τT] [DecidableEq τT] (dd : τT → ℕ) (X : GL (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l))

def InverseComparisonMatrix : Matrix (TensorMultiIndex dd) (Fin (Fintype.card (TensorMultiIndex dd))) ℂ := fun i b => ι (X⁻¹.val (eI dd i) b)
def Am' : Matrix (Fin (Fintype.card (TensorMultiIndex dd))) (TensorMultiIndex dd) ℂ := fun b i => ι (X.val b (eI dd i))
def WeightComparisonMatrix : Matrix lw.κ (Fin d) ℂ := fun k b => Y.val k (e' b)
def Mm' : Matrix (Fin d) lw.κ ℂ := fun b k => Y⁻¹.val (e' b) k

theorem Am'_Am : Am' ι dd X * InverseComparisonMatrix ι dd X = 1 := by
  ext b b'
  have := congrArg (fun m : Matrix _ _ (Ql l) => ι (m b b')) (X.mul_inv)
  simp only [Am', InverseComparisonMatrix, Matrix.mul_apply]
  rw [(eI dd).sum_comp (fun c => ι (X.val b c) * ι (X⁻¹.val c b'))]
  rw [Matrix.mul_apply, map_sum] at this
  simp only [map_mul] at this
  rw [this]; simp [Matrix.one_apply, apply_ite ι]

theorem Am_Am' : InverseComparisonMatrix ι dd X * Am' ι dd X = 1 := by
  ext i i'
  have := congrArg (fun m : Matrix _ _ (Ql l) => ι (m (eI dd i) (eI dd i'))) (X.inv_mul)
  simpa [Am', InverseComparisonMatrix, Matrix.mul_apply, map_sum, Matrix.one_apply, apply_ite ι,
    (eI dd).injective.eq_iff] using this

theorem inv_mul_weightComparisonMatrix : Mm' lw e' Y * WeightComparisonMatrix lw e' Y = 1 := by
  ext b b'
  have := congrArg (fun m : Matrix lw.κ lw.κ ℂ => m (e' b) (e' b')) (Y.inv_mul)
  simpa [Mm', WeightComparisonMatrix, Matrix.mul_apply, Matrix.one_apply, e'.injective.eq_iff] using this

theorem Mm_mul_right_inverse : WeightComparisonMatrix lw e' Y * Mm' lw e' Y = 1 := by
  ext k k'
  have := congrArg (fun m : Matrix lw.κ lw.κ ℂ => m k k') (Y.mul_inv)
  simp only [Mm', WeightComparisonMatrix, Matrix.mul_apply]
  rw [e'.sum_comp (fun c => Y.val k c * Y⁻¹.val c k')]
  rw [Matrix.mul_apply] at this; exact this

abbrev Φd (f : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l) : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → TensorMultiIndex dd × lw.κ → ℂ :=
  Φ ι (InverseComparisonMatrix ι dd X) (WeightComparisonMatrix lw e' Y) ξ f

def cmp (F : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → TensorMultiIndex dd × lw.κ → ℂ) (i : TensorMultiIndex dd) : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ := fun g k => F g (i, k)

def TransportedConstituent (π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ)) :
    Submodule (Ql l) (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l) where
  carrier := {f | ∀ i, cmp lw dd (Φd ι lw ξ e' Y dd X f) i ∈ π}
  add_mem' {f f'} h h' i := by
    have : cmp lw dd (Φd ι lw ξ e' Y dd X (f + f')) i =
        cmp lw dd (Φd ι lw ξ e' Y dd X f) i + cmp lw dd (Φd ι lw ξ e' Y dd X f') i := by
      simp only [Φd, Φ_add]; rfl
    rw [this]; exact π.add_mem (h i) (h' i)
  zero_mem' i := by
    have : cmp lw dd (Φd ι lw ξ e' Y dd X 0) i = 0 := by
      ext g k; simp [cmp, Φd, Φ, Lm, Matrix.mulVec, dotProduct]
    rw [this]; exact π.zero_mem
  smul_mem' c f h i := by
    have : cmp lw dd (Φd ι lw ξ e' Y dd X (c • f)) i = ι c • cmp lw dd (Φd ι lw ξ e' Y dd X f) i := by
      simp only [Φd, Φ_smul]; rfl
    rw [this]; exact π.smul_mem _ (h i)

theorem Vs_stable_right_translation (π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ)) (hπ : ∀ g, ∀ f ∈ π, DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g f ∈ π)
    (u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) (f) (hf : f ∈ TransportedConstituent ι lw ξ e' Y dd X π) :
    sh (fun g => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (Fintype.card (TensorMultiIndex dd)))
      (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) (ξ g)) u 1 f ∈ TransportedConstituent ι lw ξ e' Y dd X π := by
  intro i
  have : cmp lw dd (Φd ι lw ξ e' Y dd X (sh (fun g => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (Fintype.card
      (TensorMultiIndex dd))) (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) (ξ g)) u 1 f)) i =
      DefiniteUnitaryGroup.act UnitaryBaseChange.t1 u (cmp lw dd (Φd ι lw ξ e' Y dd X f) i) := by
    ext g k
    have := Φ_act ι (InverseComparisonMatrix ι dd X) (WeightComparisonMatrix lw e' Y) ξ f u g
    simp only [sh, mul_one] at this ⊢
    simp [DefiniteUnitaryGroup.act, cmp, Φd, this]
  rw [this]; exact hπ u _ (hf i)
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (π' : Cusp K (Fin a))

structure Cx : Type 1 where
  B : Type
  [i1 : DivisionRing B]
  [i2 : Algebra K B]
  [i3 : StarRing B]
  [i4 : StarModule K B]
  [i5 : FiniteDimensional K B]
  C : AdConj K
  S : Finset (AutomorphyLiftingStatement.Pl K)
  A : UnitaryTraceComparison.Arch a (E := K) B
  dat : DefiniteUnitaryGroup.Datum B a C S
  F : DefiniteUnitaryGroup.Frame a B C S
  H : DefiniteUnitaryGroup.FrameFacts F
  hyp : ∀ v : Pl K, conjPlace K v = v → DefiniteUnitaryGroup.Hyp B a C v (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C v)
  hG : ∀ v : Pl K, Gd (PolarisedDeformation.kp K) T v → v ∉ S ∧ conjPlace K v ≠ v
  hA : ∀ v v' : Pl K, Gd (PolarisedDeformation.kp K) T v → Gd (PolarisedDeformation.kp K) T v' → Apart (PolarisedDeformation.kp K) v v' → v' ≠ v ∧ v' ≠ conjPlace K v
  w : T → Pl K
  wS : ∀ v, v ∈ S ↔ ∃ t, v = w t ∨ v = conjPlace K (w t)
  wD : ∀ t t', w t' = w t ∨ w t' = conjPlace K (w t) → t = t'
  dd : T → ℕ
  r : ∀ t, (DefiniteUnitaryGroup.LocalAlgebraAt B (w t))ˣ →* WeilDeligneTheory.Mat (dd t) ℂ
  irr : ∀ t, SimpleTraceFormula.IsIrreducibleSmoothDivisionRep (r t)
  sc : ∀ t, AutomorphicRepresentationsGL.SC (π'.loc (w t))
  jl : ∀ t, SimpleTraceFormula.JLs (v := w t) (fun g => (r t g).trace) (π'.loc (w t))
  X : GL (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)
  int : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ g i j, ρℓ F w dd r ι X g i j ∈ OE E
attribute [instance] Cx.i1 Cx.i2 Cx.i3 Cx.i4 Cx.i5

variable {l a K ι T π'} (cx : Cx l a K ι T π')

theorem Cx.cS {v : Pl K} (h : v ∉ cx.S) : conjPlace K v ∉ cx.S := fun h' =>
  h (cPl_cPl v ▸ (cx.dat.spl _ h').2)

theorem Cx.place_ne_of_good (t : T) {v : Pl K} (hv : Gd (PolarisedDeformation.kp K) T v) : cx.w t ≠ v ∧ cx.w t ≠ conjPlace K v := by
  have h1 := (cx.hG v hv).1
  have hw : cx.w t ∈ cx.S := (cx.wS _).2 ⟨t, .inl rfl⟩
  exact ⟨fun e => h1 (e ▸ hw), fun e => cx.cS h1 (e ▸ hw)⟩
def Cx.G (ha : 0 < a) (htors : Tors) : DefiniteUnitaryGroupDatum l a K T where
  Γ := DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C
  Δ := DefiniteUnitaryGroup.RationalPoints cx.B cx.C
  U := cx.F.K
  D := fac T cx.H cx.hG cx.hA
  n := Fintype.card (TensorMultiIndex cx.dd)
  ρ := ρℓ cx.F cx.w cx.dd cx.r ι cx.X
  rep := ρℓ_rep cx.w cx.dd cx.r ι cx.X
  inv v hv g h := ρℓ_inv cx.w cx.dd cx.r ι cx.X fun t =>
    DefiniteUnitaryGroup.mem_Gv'.1 (localInclusion_mem_localGL cx.H cx.hG v hv h) (cx.w t) (cx.place_ne_of_good t hv).1 (cx.place_ne_of_good t hv).2
  int := cx.int
  cls := (DefiniteUnitaryGroup.tFin a K cx.B cx.C cx.S cx.F ha cx.dat
    (DefiniteUnitaryGroup.reducedNormStatement_holds a K cx.B ha cx.dat.central cx.dat.dim) cx.H).1
  fin x := by
    have h := (DefiniteUnitaryGroup.tFin a K cx.B cx.C cx.S cx.F ha cx.dat
      (DefiniteUnitaryGroup.reducedNormStatement_holds a K cx.B ha cx.dat.central cx.dat.dim) cx.H).2 x⁻¹
    refine Set.Finite.to_subtype (h.subset fun k hk => ⟨hk.1, ?_⟩)
    obtain ⟨δ, hδ, e⟩ := Subgroup.mem_map.1 hk.2
    rw [← e]; simpa [MulAut.conj_apply, mul_assoc] using hδ
  emb v hv δ hδ h1 := by
    have h2 := (fp_eq_one cx.hG hv).1 h1
    obtain ⟨b, hb⟩ := Subgroup.mem_subgroupOf.1 hδ
    have h3 : Algebra.TensorProduct.includeRight (R := K) (A := DefiniteUnitaryGroup.Ew K v) (B := cx.B) (b : cx.B) = 1 := by
      have := congrArg Units.val h2
      rw [Units.val_one] at this
      rw [← this]
      simp only [DefiniteUnitaryGroup.prG, MonoidHom.comp_apply, Subgroup.coe_subtype, Units.coe_map, ← hb]
      simp [DefiniteUnitaryGroup.pr, DefiniteUnitaryGroup.ev]
    have h4 : (b : cx.B) = 1 := Algebra.TensorProduct.includeRight_injective
      (algebraMap K (DefiniteUnitaryGroup.Ew K v)).injective (h3.trans (map_one _).symm)
    apply Subtype.ext; rw [← hb]; ext; simp [h4, Algebra.TensorProduct.one_def]
  tors := htors K cx.B a cx.C cx.S cx.dat

end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} (cx : Cx l a K ι T π')

structure WeightComparisonData where
  lw : UnitaryBaseChange.HighestWeightDatum cx.A
  d : ℕ
  ξ : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C →* Matrix (Fin d) (Fin d) (Ql l)
  e' : Fin d ≃ lw.κ
  Y : GL lw.κ ℂ
  pass : ∀ γ : unitary cx.B, Y.val * Matrix.reindex e' e' ((ξ (DefiniteUnitaryGroup.jG cx.B cx.C γ)).map ι) = lw.ρ γ * Y.val

variable {cx} (wx : WeightComparisonData cx)

def Good (p : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ) × Cusp K (Fin a)) : Prop :=
  UnitaryBaseChange.ConstA (C := cx.C) wx.lw p.1 ∧ UnitaryBaseChange.IsUnitaryBaseChangeOf cx.S wx.lw.a p.1 p.2 ∧
  (∀ v : Pl K, conjPlace K v = v → DefiniteUnitaryGroup.HasNonzeroFixedVector UnitaryBaseChange.t1 p.1 (cx.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C v : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C))) ∧
  ∀ t, ∃ σ', UnitaryBaseChange.LocalJacquetLanglandsComponent p.1 (cx.w t) σ' ∧ DefiniteUnitaryGroup.IsUnramifiedTwist σ' (π'.loc (cx.w t))

def GoodConstituents : Type := {p : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ) × Cusp K (Fin a) // Good wx p}

def ConstituentSubmodule (x : GoodConstituents wx) : Submodule (Ql l) (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → Fin (Fintype.card (TensorMultiIndex cx.dd)) × Fin wx.d → Ql l) :=
  TransportedConstituent ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X x.1.1
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {τT P : Type} [Fintype τT] (dd : τT → ℕ)

def dO : Option τT → ℕ
  | some t => dd t
  | none => 1

def optionCoordinate (i : ∀ t, Fin (dd t)) : ∀ o, Fin (dO dd o)
  | some t => i t
  | none => (0 : Fin 1)

theorem optionCoordinate_eq {i : ∀ t, Fin (dd t)} {t : τT} {o : Option τT} (e : o = some t) (x : Fin (dO dd o))
    (h : i t = (e ▸ x : Fin (dO dd (some t)))) : optionCoordinate dd i o = x := by
  subst e; exact h

theorem fin_dO_eq_of_eq_none {o : Option τT} (e : o = none) (x y : Fin (dO dd o)) : x = y := by
  subst e; exact Subsingleton.elim (α := Fin 1) x y

variable {dd} {Q' : Finset P} {o : P → Option τT} {W : τT → P}

def eO (dd : τT → ℕ) (Q' : Finset P) (o : P → Option τT) (i : ∀ t, Fin (dd t)) :
    ∀ w : Q', Fin (dO dd (o w)) := fun w => optionCoordinate dd i (o w)

theorem eO_bijective (hQ : ∀ t, W t ∈ Q') (ho : ∀ t, o (W t) = some t) (hs : ∀ w t, o w = some t → W t = w) :
    Function.Bijective (eO dd Q' o) := by
  constructor
  · intro i i' h
    funext t
    have := congrFun h ⟨W t, hQ t⟩
    simp only [eO] at this
    have key : ∀ o' (e : o' = some t), optionCoordinate dd i o' = optionCoordinate dd i' o' → i t = i' t := by
      rintro _ rfl h; exact h
    exact key _ (ho t) this
  · intro a
    refine ⟨fun t => (ho t ▸ a ⟨W t, hQ t⟩ : Fin (dO dd (some t))), ?_⟩
    funext ⟨w, hw⟩
    simp only [eO]
    have hc : o w = none ∨ ∃ t, o w = some t := by
      cases o w with
      | none => exact .inl rfl
      | some t => exact .inr ⟨t, rfl⟩
    obtain e | ⟨t, e⟩ := hc
    · exact fin_dO_eq_of_eq_none dd e _ _
    · obtain rfl := hs _ _ e
      exact optionCoordinate_eq dd (ho t) _ rfl

theorem prod_eq_prod_mul_prod_of_disjoint_union {Q : Finset P} (hQ' : Q' = Q ∪ Finset.univ.image W) (hd : Disjoint Q (Finset.univ.image W))
    (hW : Function.Injective W) (ho : ∀ t, o (W t) = some t) (hn : ∀ w ∈ Q, o w = none)
    (G : P → Option τT → ℂ) (c : P → ℂ) (R : τT → ℂ) (h1 : ∀ w ∈ Q, G w none = c w)
    (h2 : ∀ t, G (W t) (some t) = R t) :
    ∏ w : Q', G w (o w) = (∏ w ∈ Q, c w) * ∏ t, R t := by
  rw [Finset.prod_coe_sort Q' (fun w => G w (o w)), hQ', Finset.prod_union hd,
    Finset.prod_image (fun _ _ _ _ e => hW e)]
  congr 1
  · exact Finset.prod_congr rfl fun w hw => by rw [hn w hw, h1 w hw]
  · exact Finset.prod_congr rfl fun t _ => by rw [ho t, h2 t]

theorem mulVec_bij {I A : Type} [Fintype I] [Fintype A] (e : I ≃ A) (M : Matrix A A ℂ) (N : Matrix I I ℂ)
    (h : ∀ a b, M (e a) (e b) = N a b) (y : I → ℂ) :
    (fun a => (M *ᵥ (y ∘ e.symm)) (e a)) = N *ᵥ y := by
  funext a
  simp only [Matrix.mulVec, dotProduct, Function.comp]
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun b _ => by simp [h]

end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
