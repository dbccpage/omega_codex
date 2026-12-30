import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.AdelicLine.Line
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open NumberField ArtinAllFields.Cx
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E] [NumberField E]

theorem abs_prime (w : Pl E) : FinitePlace.mk w (p : E) = ((p : ℝ) ^ locDeg p w)⁻¹ ∧ (locDeg p w = 0 ↔ w ∉ wild p E) := by
  have one : FinitePlace.mk w (p : E) = 1 ↔ w ∉ wild p E := FinitePlace.norm_eq_one_iff_notMem E w (p : 𝓞 E)
  suffices e : _ from ⟨e, by rw [← one, e, inv_eq_one]; norm_cast; simp [hp.out.ne_one]⟩
  by_cases m : w ∈ wild p E
  · obtain ⟨k, e⟩ := EpsilonCharacter.absNorm_wild m
    have : FinitePlace.mk w (p : E) = (w.asIdeal.absNorm : ℝ) ^ WithZero.log (w.valuation E p) := by
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← WithZero.exp_log (x := w.valuation E p) (by simp [hp.out.ne_zero]), WithZero.log_exp,
        WithZeroMulInt.toNNReal_neg_apply _ (by simp)]; rfl
    rw [this, locDeg, e, padicValNat.prime_pow, pow_mul', ← zpow_natCast _ (Int.toNat _), EpsilonCharacter.toNat_log]; simp
  · simp [one.2 m, locDeg, padicValNat.eq_zero_of_not_dvd (EpsilonCharacter.absNorm_tame m)]

theorem exists_other {X : ArtinSoluble.Z.K.CMTypeData E p} {χ} (q : Kron.IsQuad X χ) : ∃ w, wild p E \ X.conn = {w} ∧ locDeg p w = 1 := by
  have s := q.isSide (K := E)
  have : Kron.above E X.conn = X.conn := Set.ext fun w =>
    ⟨fun ⟨v, h, e⟩ => (IsDedekindDomain.HeightOneSpectrum.ext (x := w) (y := v) e) ▸ h, fun h => ⟨w, h, rfl⟩⟩
  rw [this, Module.finrank_self] at s
  have fin : (wild p E).Finite := by simpa [wild] using Ideal.finite_factors (I := Ideal.span {(p : 𝓞 E)}) (by simpa using hp.out.ne_zero)
  obtain ⟨F, hF⟩ := (fin.diff (t := X.conn)).exists_finset
  have e := Kron.EulerLocalisation.half_compl s
  simp only [(abs_prime _).1] at e
  rw [finprod_mem_eq_prod_of_subset (s := X.connᶜ) (t := F) _ (fun w m => (hF w).2 ⟨by_contra fun n => m.2 (by simp [(abs_prime w).2.2 n]), m.1⟩) fun w m => ((hF w).1 m).2,
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, inv_inj] at e
  replace e : ∑ w ∈ F, locDeg p w = 1 := Nat.pow_right_injective hp.out.two_le (mod_cast e)
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (by
    simpa [e] using F.card_nsmul_le_sum (locDeg p) 1 fun w m => Nat.pos_of_ne_zero fun z => (abs_prime w).2.1 z ((hF w).1 m).1)
    (Finset.nonempty_of_sum_ne_zero (e.trans_ne one_ne_zero)).card_pos)
  exact ⟨w, Set.ext fun v => by rw [← hF]; simp, by simpa using e⟩

open ArtinSoluble.Z.K.Ad in
theorem dense_smul {w : Pl E} {y : PerfectRings.half {w}} (ne : y ≠ 0) : DenseRange fun a : E => a • y := by
  have inj {x y : PerfectRings.half {w}} (e : ev w x = ev w y) : x = y := Subtype.ext ((Eq.symm x.2).trans (Eq.trans (ev_ext fun v => by
    rcases eq_or_ne v w with rfl | n; exacts [by simp [e], by simp [ev_idem, n]]) y.2))
  let m (a : Af E) : PerfectRings.half {w} := ⟨a * y, (mul_left_comm _ _ _).trans (congrArg _ y.2)⟩
  have : Surjective m := fun x => by
    obtain ⟨a, e⟩ : ∃ a, ev w a = ev w x / ev w y := ⟨RestrictedProduct.single (fun v : Pl E => v.adicCompletionIntegers E) w (ev w x / ev w y),
      Pi.single_eq_same (M := fun v : Pl E => v.adicCompletion E) w _⟩
    exact ⟨a, inj ((map_mul _ _ _).trans ((eq_div_iff fun z => ne (inj z)).1 e))⟩
  convert this.denseRange.comp denseRange_algebraMap ((continuous_mul_const y.1).subtype_mk _) using 1
  exact funext fun a => Subtype.ext (Algebra.smul_def a y.1)

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
