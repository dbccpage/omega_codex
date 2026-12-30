import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF Cu IsSmoothBoundedCuspidal PartialWhittakerCoefficient pW AeS)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter qV IsArchimedeanUnitriangular)
open SymplecticTransfer (UniT supA IntegralGLSubgroup PrincipalCongruenceSubgroupGL)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

variable {χ : AddChar (AdeleRingProduct K) ℂ} {φ φ' : G K n → ℂ} {w : ArchimedeanGL₃ K n → ℂ} {W : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin n) v → ℂ}

theorem integrableOn_whittaker_integrand (ps : IsNondegenerateAdeleCharacter χ) (c : Continuous φ) (g : G K n) :
    IntegrableOn (fun u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1 => φ (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1))) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K 1) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K 1) :=
  (qV 1).integrableOn ((c.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const)).mul
    (Complex.continuous_conj.comp (ps.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val))))

theorem eq_zero_of_whittaker_eq_zero₂ [NeZero n] (ps : IsNondegenerateAdeleCharacter χ) (h : Cu φ) (z : ∀ g, PartialWhittakerCoefficient χ 1 φ g = 0) : φ = 0 := funext fun g => by
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.W_inj (Φ := res1 (SymplecticTransfer.rt g φ)) ps ⟨h.cont.comp (continuous_subtype_val.mul continuous_const),
    fun γ y => (congrArg φ (mul_assoc _ _ _)).trans (h.inv γ _)⟩ (h.cuspidalTranslate g) (NeZero.pos n) (funext fun y => Eq.trans (by
      simp only [PartialWhittakerCoefficient, ← mul_assoc]; rfl) (z (y.1 * g)))
  exact (congrArg φ (one_mul g).symm).trans (congrFun this 1)

theorem invariant_of_whittaker_invariant [NeZero n] (ps : IsNondegenerateAdeleCharacter χ) (h : Cu φ) {x} (z : ∀ g, PartialWhittakerCoefficient χ 1 φ (g * x) = PartialWhittakerCoefficient χ 1 φ g) (g) : φ (g * x) = φ g := by
  have cu : Cu fun g => φ (g * x) - φ g := by
    refine ⟨⟨(h.cont.comp (continuous_mul_const x)).sub h.cont, fun γ g => by rw [mul_assoc, h.inv, h.inv]⟩, fun g b hb ν E q y => ?_⟩
    have i (g : G K n) := q.integrableOn (f := fun u => res1 (SymplecticTransfer.rt g φ) (u.1 * y))
      (h.cont.comp ((continuous_subtype_val.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const))
    have := integral_sub (i (g * x)) (i g)
    rw [h.cuspidalTranslate _ b hb ν E q, h.cuspidalTranslate _ b hb ν E q, sub_zero] at this
    exact Eq.trans (integral_congr_ae (.of_forall fun u => congrArg (φ · - _) (mul_assoc _ g x))) this
  refine sub_eq_zero.1 (congrFun (eq_zero_of_whittaker_eq_zero₂ ps cu fun g => ?_) g)
  simp only [PartialWhittakerCoefficient, sub_mul, mul_assoc]
  rw [integral_sub (integrableOn_whittaker_integrand ps h.cont _) (integrableOn_whittaker_integrand ps h.cont _)]
  exact sub_eq_zero.2 (z g)

theorem whittaker_unipotent_mul (ps : IsNondegenerateAdeleCharacter χ) (h : Cu φ) {u : G K n} (hu : u ∈ RankinSelbergTheory.Eu.AdelicUnipotent₂ K n) (g) : PartialWhittakerCoefficient χ 1 φ (u * g) = χ (supA (jG u).val) * PartialWhittakerCoefficient χ 1 φ g :=
  RankinSelbergTheory.C2.W_V ps (RankinSelbergTheory.C2.pa_of_au h.toAu) (RankinSelbergTheory.Eu.φU.symm ⟨u, hu⟩).2 g

def rest (v : RankinSelbergTheory.Pl K) (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin n) v → ℂ) (g : G K n) : ℂ := w g.1 * ∏ᶠ (u) (_ : u ≠ v), W u (cp u g.2)

theorem productWhittaker_eq_rest_mul (ae : AeS W) (v g) : pW w W g = rest v w W g * W v (cp v g.2) := by
  rw [pW, rest, ← mul_finprod_cond_ne v (RankinSelbergTheory.LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS ae g.2)]; ring

theorem productWhittaker_jF_mul (ae : AeS W) (v x g y) : pW w W (finitePlaceEmbeddingGL v x * g * finitePlaceEmbeddingGL v y) = rest v w W g * W v (x * cp v g.2 * y) := by
  rw [productWhittaker_eq_rest_mul ae v]
  simp only [rest, Prod.fst_mul, Prod.snd_mul, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst, map_mul, cp_jF_snd, one_mul, mul_one]
  rw [finprod_congr fun u => finprod_congr fun (h : u ≠ v) => by rw [localComponent_finiteEmbedding_of_ne₂ h, localComponent_finiteEmbedding_of_ne₂ h, one_mul, mul_one]]

theorem almostEverywhereSpherical_update (ae : AeS W) (v F) : AeS (Function.update W v F) := by
  filter_upwards [ae, eventually_cofinite_ne v] with u h ne
  rwa [Function.update_of_ne ne]

theorem productWhittaker_update (ae : AeS W) (v F g) : pW w (Function.update W v F) g = rest v w W g * F (cp v g.2) := by
  rw [productWhittaker_eq_rest_mul (almostEverywhereSpherical_update ae v F) v, Function.update_self, rest, rest,
    finprod_congr fun u => finprod_congr fun (h : u ≠ v) => by rw [Function.update_of_ne h]]

variable (χ φ w W) in
structure Pure : Prop where
  ps : IsNondegenerateAdeleCharacter χ
  cu : Cu φ
  ne : φ ≠ 0
  ae : AeS W
  wk : PartialWhittakerCoefficient χ 1 φ = pW w W

def Lev {v : RankinSelbergTheory.Pl K} (F : GLv (Fin n) v → ℂ) : Prop := ∃ j, 0 < j ∧ ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) j, ∀ g, F (g * κ) = F g

namespace Pure
variable [NeZero n] (h : Pure χ φ w W)
include h

theorem exists_ne : ∃ g, pW w W g ≠ 0 := by
  by_contra! z
  exact h.ne (eq_zero_of_whittaker_eq_zero₂ h.ps h.cu (h.wk ▸ z))

theorem fin_eq (v) : ∃ (c : ℂ) (g : G K n), ∀ x y, W v (x * y) = c * PartialWhittakerCoefficient χ 1 φ (finitePlaceEmbeddingGL v x * g * finitePlaceEmbeddingGL v y) := by
  obtain ⟨g, ne⟩ := h.exists_ne
  rw [productWhittaker_eq_rest_mul h.ae v] at ne
  refine ⟨(rest v w W g)⁻¹, finitePlaceEmbeddingGL v (cp v g.2)⁻¹ * g, fun x y => ?_⟩
  rw [← mul_assoc, ← map_mul, h.wk, productWhittaker_jF_mul h.ae, inv_mul_cancel_left₀ (left_ne_zero_of_mul ne), inv_mul_cancel_right]

theorem inf_eq : ∃ (c : ℂ) (g : GF K n), ∀ x, w x = PartialWhittakerCoefficient χ 1 φ (x, g) * c := by
  obtain ⟨g, ne⟩ := h.exists_ne
  exact ⟨_, g.2, fun x => by rw [h.wk]; exact (mul_inv_cancel_right₀ (right_ne_zero_of_mul ne) _).symm⟩

theorem cont (v) : Continuous (W v) := by
  obtain ⟨c, g, e⟩ := h.fin_eq v
  refine Continuous.congr ?_ fun y => (e 1 y).symm.trans (congrArg _ (one_mul y))
  exact continuous_const.mul ((RankinSelbergTheory.C2.W_cont h.ps h.cu.cont 1).comp (continuous_const.mul (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)))

theorem cont_inf : Continuous w := by
  obtain ⟨c, g, e⟩ := h.inf_eq
  exact (((RankinSelbergTheory.C2.W_cont h.ps h.cu.cont 1).comp (continuous_id.prodMk continuous_const)).mul continuous_const).congr fun x => (e x).symm

theorem unip (v) {u : GLv (Fin n) v} (hu : UniT u) (x) : W v (u * x) = χ (supA (jG (finitePlaceEmbeddingGL v u)).val) * W v x := by
  obtain ⟨c, g, e⟩ := h.fin_eq v
  replace e := fun x => e x 1
  simp only [map_one, mul_one] at e
  rw [e, e, map_mul, mul_assoc, whittaker_unipotent_mul h.ps h.cu (u := finitePlaceEmbeddingGL v u) ⟨(RankinSelbergTheory.ArchUnipotent K n).one_mem, (RankinSelbergTheory.WhittakerModels.unitriangular_localEmbedding hu).1⟩, mul_left_comm]

theorem unip_inf {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) (x) : w (u * x) = χ (supA (jG ((u, 1) : G K n)).val) * w x := by
  obtain ⟨c, g, e⟩ := h.inf_eq
  rw [e, e, ← mul_assoc, ← whittaker_unipotent_mul h.ps h.cu (u := (u, 1)) (RankinSelbergTheory.Eu.mem_UA_iff.2 ⟨hu, SymplecticTransfer.UniT.one⟩), Prod.mk_mul_mk u x, one_mul]

theorem rel {v} {ι : Type} {s : Finset ι} {t : ι → GLv (Fin n) v} {l : ℂ} (H : ∀ g, ∑ i ∈ s, φ (g * finitePlaceEmbeddingGL v (t i)) = l * φ g) (x) :
    ∑ i ∈ s, W v (x * t i) = l * W v x := by
  have key (g) : ∑ i ∈ s, PartialWhittakerCoefficient χ 1 φ (g * finitePlaceEmbeddingGL v (t i)) = l * PartialWhittakerCoefficient χ 1 φ g := by
    unfold PartialWhittakerCoefficient
    rw [← integral_finset_sum _ fun i _ => integrableOn_whittaker_integrand h.ps h.cu.cont _, ← integral_const_mul]
    simp only [← Finset.sum_mul, ← mul_assoc, H]
  obtain ⟨c, g, e⟩ := h.fin_eq v
  have e1 := e x 1
  simp only [map_one, mul_one] at e1
  simp only [e, e1, ← Finset.mul_sum, key]
  ring

theorem exists_fix (lev : ∀ v, Lev (W v)) : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ := by
  choose j _ hj using lev
  let T := (eventually_cofinite.1 h.ae).toFinset
  refine ⟨AutomorphicRepresentationsGL.Loc.Kf K (Fin n) ⊓ ⨅ v : T, (PrincipalCongruenceSubgroupGL v.1 (Fin n) (j v)).comap (cp v.1), ?_, fun u hu => invariant_of_whittaker_invariant h.ps h.cu fun g => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.inter (isOpen_iInter_of_finite fun v => (SymplecticTransfer.principalCongruenceSubgroupGL_open _).preimage (continuous_localComponent₂ v.1))
  simp only [h.wk, pW, Prod.fst_mul, Prod.snd_mul, mul_one, map_mul]
  refine congrArg _ (finprod_congr fun v => ?_)
  by_cases m : v ∈ T
  · exact hj v _ (Subgroup.mem_iInf.1 hu.2 ⟨v, m⟩) _
  · exact (not_not.1 ((Finite.mem_toFinset _).not.1 m)).2 _ (AutomorphicRepresentationsGL.Loc.mem_Kf.1 hu.1 v) _

end Pure
end ArtinSoluble.X.A12.Norm
