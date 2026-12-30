import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.AsaiMeanBound.EulerProduct
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.SplitInertPlaces
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.LFunctions.Asai.FiniteAdeles
noncomputable section
open Filter Topology MeasureTheory Real ArtinGalois.AW ArtinGalois.AW.Places
open scoped ComplexConjugate
namespace ArtinSoluble.X.Fr.AsaiMeanBound
open scoped Classical
open NumberField
open ArtinGaloisProofs.a12_as (ch ch_injective₃ ch_surjective)

theorem mertens_field (K : Type) [Field K] [NumberField K] : Mertens fun v : RamanujanSelberg.Pl K => log (SymplecticTransfer.qv v) := by
  have q2 (v : RamanujanSelberg.Pl K) : 2 ≤ SymplecticTransfer.qv v := Nat.ofNat_le_cast.2 (DirichletSeriesPositivity.two_le_norm K v)
  have q0 (v) := two_pos.trans_le (q2 v)
  have e (s) (v : RamanujanSelberg.Pl K) : SymplecticTransfer.qv v ^ (-(1 + s)) = tt s (log (SymplecticTransfer.qv v)) := by rw [rpow_def_of_pos (q0 v), tt, mul_comm]
  have sm (s : ℝ) (h : 0 < s) := (SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := K) (CompatibilityTheory.lt_add_of_pos_right 1 h)).congr (e s)
  have t : Tendsto (fun x => 1 + exp (-x)) atTop (𝓝[>] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_exp_neg_atTop_nhds_zero.const_add 1, by simp [exp_pos]⟩
  obtain ⟨C, hC⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp t).norm.log (by simp [dedekindZeta_residue_ne_zero])).abs.isBoundedUnder_le.eventually_le
  obtain ⟨D, hD⟩ := (sm 1 one_pos).mul_left 2
  refine ⟨sm, C + |D|, hC.mono fun x h => ?_⟩
  have s0 := exp_pos (-x)
  have P := (ArtinSatoTate.FormalEulerProduct.eulerZ K (1 + exp (-x) : ℝ) (CompatibilityTheory.lt_add_of_pos_right 1 s0)).norm
  have ec (v : RamanujanSelberg.Pl K) : (Ideal.absNorm v.asIdeal : ℂ) ^ (-((1 + exp (-x) : ℝ) : ℂ)) = tt (exp (-x)) (log (SymplecticTransfer.qv v)) := by
    rw [← e, Complex.ofReal_cpow (q0 v).le, Complex.ofReal_neg]; rfl
  simp only [ec] at P
  have key (l) (h : log 2 ≤ l) : ‖(1 - tt (exp (-x)) l : ℂ)⁻¹‖ ∈ Set.Icc (exp (tt (exp (-x)) l)) (exp (tt (exp (-x)) l + 2 * tt 1 l)) := by
    have := mul_pos s0 ((log_pos one_lt_two).trans_le h)
    have a : tt (exp (-x)) l ≤ 2⁻¹ := by rw [tt, ← le_log_iff_exp_le (by simp), log_inv]; linarith
    have b : tt (exp (-x)) l ^ 2 ≤ tt 1 l := by rw [tt, tt, sq, ← exp_add, exp_le_exp]; linarith
    generalize tt (exp (-x)) l = t at a b
    have p : 0 < 1 - t := by linarith
    rw [norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg p.le]
    exact ⟨le_inv_of_le_inv₀ p (exp_neg t ▸ one_sub_le_exp_neg t), le_trans (b := t + 2 * t ^ 2 + 1)
      ((inv_le_iff_one_le_mul₀ p).2 (by nlinarith [sq_nonneg t])) (by grw [b]; exact add_one_le_exp _)⟩
  replace key (v) := key _ (log_le_log two_pos (q2 v))
  have lo := le_of_tendsto_of_tendsto' (sm _ s0).hasSum.rexp P fun S => Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun v _ => (key v).1
  have hi := le_of_tendsto_of_tendsto' P ((sm _ s0).hasSum.add hD).rexp fun S => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => (key v).2
  have z := (exp_pos _).trans_le lo
  rw [← le_log_iff_exp_le z] at lo; rw [← log_le_iff_le_exp z] at hi
  rw [Function.comp_apply, norm_mul, show ((1 + exp (-x) : ℝ) - 1 : ℂ) = (exp (-x) : ℝ) by simp, Complex.norm_of_nonneg s0.le, log_mul s0.ne' z.ne', log_exp] at h
  rw [abs_le] at h ⊢; constructor <;> linarith [le_abs_self D, abs_nonneg D]

theorem Mertens.congr {V U : Type} {l : U → ℝ} (H : Mertens l) (e : V ≃ U) {m : V → ℝ} (h : ∀ᶠ v in cofinite, m v = l (e v)) : Mertens m := by
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 h).exists_finset
  have sum (s) (s0 : 0 < s) := ((hasSum_sum_of_ne_finset_zero (s := S) (f := fun v => tt s (m v) - tt s (l (e v))) fun v n => by
    rw [not_not.1 (mt (hS v).2 n), sub_self]).add (e.hasSum_iff.2 (H.1 s s0).hasSum)).congr_fun (g := fun v => tt s (m v)) (by simp)
  obtain ⟨C, hC⟩ := H.2
  obtain ⟨D, hD⟩ := ((Continuous.tendsto (f := fun s => |∑ v ∈ S, (tt s (m v) - tt s (l (e v)))|) (by unfold tt; fun_prop) 0).comp
    tendsto_exp_neg_atTop_nhds_zero).isBoundedUnder_le.eventually_le
  refine ⟨fun s h => ⟨_, sum s h⟩, D + C, (hD.and hC).mono fun x h => ?_⟩
  rw [(sum _ (exp_pos _)).tsum_eq, add_sub_assoc]; exact (abs_add_le ..).trans (add_le_add h.1 h.2)

open ArtinGalois.PW
variable {k k' L K : DworkFamily.St.Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : ArtinGalois.FieldTowers.Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)

def down : (base T).V ≃ RamanujanSelberg.Pl (maximalRealSubfield k) := .ofBijective (ch (k := k)) ⟨ch_injective₃, ch_surjective⟩

theorem unram : ∀ᶠ v in cofinite, CMBaseChange.Spl k (down T v) ∨ CMBaseChange.Ine k (down T v) :=
  (down T).injective.tendsto_cofinite.eventually (CMBaseChange.ae_spl (Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield k) k))

theorem lq_eq (v) (h : CMBaseChange.Spl k (down T v) ∨ CMBaseChange.Ine k (down T v)) : lq v = log (SymplecticTransfer.qv (down T v)) := by
  unfold lq; split_ifs with s
  · exact congrArg log (ArtinGaloisProofs.a12_as.cls_split v h s).2
  · rw [show ((base T).q v : ℝ) = SymplecticTransfer.qv (down T v) ^ 2 from (ArtinGaloisProofs.a12_as.cls_inert v h s).2]; simp

theorem mertens : Mertens (lq (B := base T)) := (mertens_field _).congr (down T) ((unram T).mono (lq_eq T))

theorem eta_le : ∃ C, ∀ᶠ x in atTop, ∑' v : (base T).V, tt (exp (-x)) (lq v) * (if (base T).split v then 1 else -1) ≤ C := by
  obtain ⟨C, hC⟩ := (mertens T).2
  obtain ⟨D, hD⟩ := (mertens_field k).2
  obtain ⟨E, hE⟩ : Summable fun v => if CMBaseChange.Spl k (down T v) ∨ CMBaseChange.Ine k (down T v) then (0 : ℝ) else 2 :=
    summable_zero.congr_cofinite ((unram T).mono fun v h => (if_pos h).symm)
  refine ⟨C + D + E, (hC.and hD).mono fun x h => ?_⟩
  have s0 := exp_pos (-x)
  have fib := ((down T).hasSum_iff.2 (((mertens_field k).1 _ s0).hasSum.tsum_fiberwise (·.under (𝓞 (maximalRealSubfield k))))).congr_fun
    (g := fun v => ∑ w ∈ AutomorphicRepresentationsGL.placesOver₃ k (down T v), tt (exp (-x)) (log (SymplecticTransfer.qv w))) fun v =>
      (Finset.tsum_subtype' _ _).symm.trans (tsum_congr_set_coe (fun w : RamanujanSelberg.Pl k => tt (exp (-x)) (log (SymplecticTransfer.qv w))) (by 
        ext w; simp [AutomorphicRepresentationsGL.placesOver₃]
        exact ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.2.over.symm, fun h => ⟨w.isPrime, ⟨congrArg (·.asIdeal) h.symm⟩⟩⟩))
  refine (hasSum_le (fun v => ?_) ((((mertens T).1 _ s0).norm.of_norm_bounded fun v => by split_ifs <;> simp).hasSum)
    ((fib.add hE).sub ((mertens T).1 _ s0).hasSum)).trans (by simp only [abs_le] at h; linarith)
  have p := (AutomorphicRepresentationsGL.placesOver₃ k (down T v)).sum_nonneg fun w _ => (tt_pos (exp (-x)) (log (SymplecticTransfer.qv w))).le
  have : tt (exp (-x)) (lq v) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by unfold lq; positivity))
  split_ifs with s u <;> try linarith only [p, this]
  have c : (AutomorphicRepresentationsGL.placesOver₃ k (down T v)).card = 2 := (congrArg _ (ArtinGaloisProofs.a12_as.cls_split v u s).1).trans (Finset.card_pair (Ne.symm s))
  rw [Finset.sum_eq_card_nsmul (b := tt (exp (-x)) (lq v)) fun w m => by
    rw [lq_eq T v u, ← ((u.resolve_right fun h => absurd (c.symm.trans h.1) (by decide)).2 ⟨w, m⟩).1], c, two_nsmul]
  simp

end ArtinSoluble.X.Fr.AsaiMeanBound
