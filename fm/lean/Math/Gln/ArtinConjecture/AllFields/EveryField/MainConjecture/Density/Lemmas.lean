import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Flag.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S} {B B' σ : Type} [CommRing B] [IsCNL B] [CommRing B'] [IsCNL B']
  {H H' : Subgroup (𝔾 p)} {T : Set (Place p)} {t : Fin n → B} {x : 𝔾 p → Mat n B} {y z : Mat n B} {g : 𝔾 p} {e : ℕ}

namespace DensityLemmas
open Gal (orderMul_apply)

theorem cong_iff {I : Ideal B} : (∀ i k, y i k - z i k ∈ I) ↔ y.map (Ideal.Quotient.mk I) = z.map (Ideal.Quotient.mk I) := by
  simp [← Matrix.ext_iff, Ideal.Quotient.eq]

theorem near_iff : Near y ↔ y.map (residue B) = 1 := (cong_iff (z := 1)).trans (by rw [Matrix.map_one _ (map_zero _) (map_one _)]; rfl)

theorem mem_of_sup {I : Ideal B} {a} (h : ∀ e : ℕ, a ∈ I ⊔ maximalIdeal B ^ e) : a ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine (Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := B ⧸ I) (maximalIdeal B) Ideal.IsPrime.ne_top').le ((Submodule.mem_iInf _).2 fun e => ?_)
  rw [Ideal.smul_top_eq_map]; exact Ideal.mem_quotient_iff_mem_sup.2 (sup_comm I _ ▸ h e)

theorem eq_of_cong {a b : B} (h : ∀ e : ℕ, a - b ∈ maximalIdeal B ^ e) : a = b := sub_eq_zero.1 (mem_of_sup (I := ⊥) fun e => Ideal.mem_sup_right (h e))

theorem near_cancel (h : Near y) {a b} (eq : triangularAlgebraMul t a y = triangularAlgebraMul t b y) : a = b := by
  suffices ∀ e, Cong e a b from Matrix.ext fun i k => eq_of_cong (this · i k)
  have eq' : Gal.Ot.of t a * Gal.Ot.of t y = Gal.Ot.of t b * Gal.Ot.of t y := eq
  have d : Gal.Ot.of t a - Gal.Ot.of t b = -((Gal.Ot.of t a - Gal.Ot.of t b) * (Gal.Ot.of t y - 1)) := by simp [mul_sub, sub_mul, eq']
  intro e; induction e with
  | zero => simp [Cong]
  | succ e ih =>
    intro i k
    rw [show a i k - b i k = -triangularAlgebraMul t (a - b) (y - 1) i k from congrFun₂ d i k, orderMul_apply, pow_succ]
    exact neg_mem (sum_mem fun m _ => Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (ih i m)) (h m k))

theorem apply_one_of_isResiduallyTrivialRep (h : IsResiduallyTrivialRep H T t x) : x 1 = 1 := near_cancel (t := t) (h.near 1 H.one_mem) (by simpa using (h.mul 1 H.one_mem 1 H.one_mem).symm)

theorem omul_inv_eq_one_of_isResiduallyTrivialRep (h : IsResiduallyTrivialRep H T t x) (m : g ∈ H) : triangularAlgebraMul t (x g⁻¹) (x g) = 1 := by rw [← h.mul _ (inv_mem m) _ m, inv_mul_cancel, apply_one_of_isResiduallyTrivialRep h]

theorem transpose_complexConjugation_conj_eq_inv (h : IsPr H T t x) (m : g ∈ H) : (x (complexConjugation p * g * (complexConjugation p)⁻¹))ᵀ = x g⁻¹ := near_cancel (h.near g m) ((h.par g m).trans (omul_inv_eq_one_of_isResiduallyTrivialRep h.1 m).symm)

theorem isResiduallyTrivialRep_mono (h : IsResiduallyTrivialRep H T t x) (l : H' ≤ H) : IsResiduallyTrivialRep H' .univ t x :=
  ⟨fun g m => h.near g (l m), fun g a k b => h.mul g (l a) k (l b), fun i k => (h.cont i k).comp (continuous_inclusion l), by simp⟩

section
variable (f : B →+* B') [IsLocalHom f]

theorem map_cong {a b} (h : a - b ∈ maximalIdeal B ^ e) : f a - f b ∈ maximalIdeal B' ^ e :=
  f.map_sub a b ▸ Ideal.le_comap_pow f e (Ideal.pow_right_mono (map_nonunit f) e h)

theorem map_near (h : Near y) : Near (y.map f) := fun i k => by
  rw [← Matrix.map_one f f.map_zero f.map_one, ← Matrix.map_sub f f.map_sub]; exact map_nonunit f _ (h i k)

theorem isResiduallyTrivialRep_map (h : IsResiduallyTrivialRep H T t x) : IsResiduallyTrivialRep H T (f ∘ t) fun g => (x g).map f :=
  ⟨fun g m => map_near f (h.near g m), fun g a k b => by rw [h.mul g a k b, Gal.map_orderMul], fun i k => (h.cont i k).localHom f, fun w a g b => by simp [h.unr w a g b]⟩

theorem map_sl {Y : ParallelSolutionData M n B} {s} (h : IsSl Y T s) : IsSl (Y.map f) T s := by
  refine ⟨⟨isResiduallyTrivialRep_map f h.toIsResiduallyTrivialRep, fun g m => ?_⟩, fun j => map_nonunit f _ (h.t_mem j), fun i => map_near f (h.j_near i), fun i a => map_nonunit f _ (h.η_mem i a),
    fun i => ⟨isResiduallyTrivialRep_map f (h.loc i).1, fun g m a b o => ?_, fun g m o a => ?_⟩, fun i g m => ?_, fun i => ?_⟩
  · simp [← Matrix.transpose_map, ← Gal.map_orderMul, ParallelSolutionData.map, h.par g m]
  · simp [(h.loc i).upper g m a b o]
  · simp [(h.loc i).tors g m o]
  · simp only [ParallelSolutionData.map, ← Gal.map_orderMul, h.frame i g m]
  · simp [ParallelSolutionData.map, h.chart i, Matrix.map_add, Gal.map_orderPolyShift]

omit [IsCNL B] [IsCNL B'] [IsLocalHom f] in
theorem map_poly (η : Fin (n + 1) → B) : (RankInduction₂.poly η).map f = RankInduction₂.poly (f ∘ η) := by simp [RankInduction₂.poly, Polynomial.map_sum]

omit [IsCNL B] [IsCNL B'] [IsLocalHom f] in
theorem map_diamondEquation (q η) : (diamondEquation t q η y).map f = diamondEquation (f ∘ t) q (f ∘ η) (y.map f) := by
  simp [diamondEquation, Polynomial.map_modByMonic _ (Matrix.charpoly_monic _), ← Matrix.charpoly_map, Gal.map_toMat, map_poly, Matrix.map_sub]

include f in
theorem pComplete [PComplete p B] : PComplete p B' := .of_mem (maximalIdeal _) (map_natCast f p ▸ map_nonunit f _ (PComplete.mem_maximalIdeal p B))

end

theorem exists_conv [h : Finite (ResidueField B)] (a : ℕ → B) : ∃ b, Conv a b := by
  have : Finite (B ⧸ maximalIdeal B) := h
  have ex (e : ℕ) : ∃ b, ∀ᶠ m in NatHyperfilter, a m ≡ b [SMOD maximalIdeal B ^ e] := by
    have := Ideal.finite_quotient_pow (maximalIdeal B).fg_of_isNoetherianRing e
    obtain ⟨⟨b⟩, h⟩ := NatHyperfilter.eventually_exists_iff.1 (.of_forall fun m => (⟨_, rfl⟩ : ∃ b, Ideal.Quotient.mk (maximalIdeal B ^ e) (a m) = b))
    exact ⟨b, h⟩
  choose b h using ex
  obtain ⟨L, k⟩ := IsPrecomplete.prec' (I := maximalIdeal B) b fun {i j} l => by
    obtain ⟨m, x, y⟩ := ((h i).and (h j)).exists
    simpa using x.symm.trans (y.mono (Ideal.pow_le_pow_right l))
  exact ⟨L, fun e => (h e).mono fun m x => SModEq.sub_mem.1 (x.trans (by simpa using k e))⟩

variable [Finite σ]

theorem exists_nat {I : Ideal (MvPowerSeries σ ℤ_[p])} (hp : ↑p ∈ I) (h : ∀ i, .X i ∈ I) (a : MvPowerSeries σ ℤ_[p]) : ∃ c < p, a - c ∈ I := by
  obtain ⟨c, l, m⟩ := a.constantCoeff.exists_mem_range
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at m
  exact ⟨c, l, by simpa using add_mem (span_range_le.2 h (Iwasawa.Adic.sub_C_mem a)) (I.mem_of_dvd (map_dvd MvPowerSeries.C m) (by simpa))⟩

theorem X_mem (i) : .X i ∈ maximalIdeal (MvPowerSeries σ ℤ_[p]) := by simp [MvPowerSeries.isUnit_iff_constantCoeff]

scoped instance instIsCNLMvPowerSeriesPadicInt : IsCNL (MvPowerSeries σ ℤ_[p]) := {}
scoped instance instPCompleteMvPowerSeriesPadicInt : PComplete p (MvPowerSeries σ ℤ_[p]) := .of_mem (maximalIdeal _) fun h => PadicInt.p_nonunit (p := p) (by simpa using h.map MvPowerSeries.constantCoeff)
scoped instance instFiniteResidueFieldMvPowerSeriesPadicInt : Finite (ResidueField (MvPowerSeries σ ℤ_[p])) := .of_surjective (fun c : Fin p => residue _ c.1) <| residue_surjective.forall.2 fun a =>
  let ⟨c, l, h⟩ := exists_nat (PComplete.mem_maximalIdeal p _) X_mem a; ⟨⟨c, l⟩, (Ideal.Quotient.eq.2 h).symm⟩

theorem max_le {I : Ideal (MvPowerSeries σ ℤ_[p])} (hp : ↑p ∈ I) (h : ∀ i, .X i ∈ I) : maximalIdeal _ ≤ I := fun a m => by
  replace m : a.constantCoeff ∈ maximalIdeal _ := mt MvPowerSeries.isUnit_iff_constantCoeff.2 m
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at m
  simpa using add_mem (span_range_le.2 h (Iwasawa.Adic.sub_C_mem a)) (I.mem_of_dvd (map_dvd MvPowerSeries.C m) (by simpa))

variable (p) in
theorem exists_local_eval [PComplete p B] [Algebra ℤ_[p] B] (a : σ → B) (h : ∀ i, a i ∈ maximalIdeal B) :
    ∃ f : MvPowerSeries σ ℤ_[p] →ₐ[ℤ_[p]] B, IsLocalHom f.toRingHom ∧ ∀ i, f (.X i) = a i :=
  let ⟨f, e⟩ := CA.exists_eval (R := ℤ_[p]) _ a h
  ⟨f, ⟨fun _ => not_imp_not.1 fun m => max_le (I := (maximalIdeal B).comap f)
    (by simpa using PComplete.mem_maximalIdeal p B) (fun i => Ideal.mem_comap.2 (e i ▸ h i)) m⟩, e⟩

end DensityLemmas

end ArtinAllFields.EF.MC.ParallelDensity
