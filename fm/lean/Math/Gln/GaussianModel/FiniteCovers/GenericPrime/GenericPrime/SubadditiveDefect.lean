import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.Identities
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.WindowWeight
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open GaussianFoundations GaussianFoundations.Motives MeasureTheory Set Filter Real
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) (S : Finset Nat.Primes) (Δ : ℝ) (N : PrimePlace L → L.Sub Unit)
  (s e : ℝ) (X : L.Sub Unit)

def Over (H : PrimePlace L → Prop) : Prop := ∀ q ∈ S, ∀ᵐ v ∂placesOver P.D q, H (q, v)

abbrev red (ω : PrimePlace L) : Spec L (Loc ω.2 (order P Δ ω)) := redAt ω.2 (order P Δ ω)

structure Loses : Prop where
  nonempty : S.Nonempty
  pos : 0 < Δ
  bdl : Bdl X
  le : MeanLE P S (e - ht X / (Δ * weight S)) fun ω => exc (red P Δ ω X) (red P Δ ω (N ω))

structure IsFit : Prop extends Loses P S Δ N e X where
  rat : P.Rat X
  inW : P.IsSubspaceOfW X
  le_rk : s - e ≤ rk X
  rk_family : Over P S fun ω => rk (N ω) ≤ s + e

variable {P S Δ N s e X} {S' : Finset Nat.Primes} {Δ' e' η k : ℝ} {N' : PrimePlace L → L.Sub Unit} {Y E : L.Sub Unit} {H H' : PrimePlace L → Prop}

theorem Over.mono (h : Over P S H) (l : ∀ ω, ω.1 ∈ S → H ω → H' ω) : Over P S H' := fun q m => (h q m).mono fun _ => l _ m

theorem Over.and (h : Over P S H) (k : Over P S H') : Over P S fun ω => H ω ∧ H' ω := fun q m => (h q m).and (k q m)

theorem mean_mono {f g : PrimePlace L → ℝ} (h : MeanLE P S e f) (l : e ≤ e') (k : ∀ ω, g ω ≤ f ω) : MeanLE P S e' g :=
  h.mono l fun _ _ => .of_forall fun _ => k _

theorem mean_nonneg {f : PrimePlace L → ℝ} (h : MeanLE P S e f) (n : S.Nonempty) (k : ∀ ω, 0 ≤ f ω) : 0 ≤ e :=
  h.le n fun _ _ => .of_forall fun _ => k _

theorem mean_restrict {f : PrimePlace L → ℝ} (h : MeanLE P S e f) (p : ∀ ω, 0 ≤ f ω) (s : S' ⊆ S) (l : e * weight S ≤ e' * weight S') :
    MeanLE P S' e' f := by
  obtain ⟨δ, i, a, b⟩ := h
  exact ⟨δ, fun q m => i q (s m), fun q m => a q (s m), (Finset.sum_le_sum_of_subset_of_nonneg s fun q m _ =>
    mul_nonneg (log_div_pos q).le (integral_nonneg_of_ae ((a q m).mono fun _ => (p _).trans))).trans (b.trans l)⟩

theorem exc_redAt_mono₂ {v : L.Place} {a b : ℝ} (r : RegularPlace v) (p : 0 < a) (l : a ≤ b) (X Y : L.Sub Unit) :
    exc (redAt v a X) (redAt v a Y) ≤ exc (redAt v b X) (redAt v b Y) := by
  have := Integers.monotone_locDist v X Y l
  simp only [r.locDist_eq p, r.locDist_eq (p.trans_le l), dist_eq_two_mul_excess, Spec.rk_eq] at this
  linarith

theorem excess_spec_sup {L' : Lin} [Ranked L'] (φ : Spec L L') (X Y : L.Sub Unit) : exc (φ (X ⊔ Y)) (φ X ⊔ φ Y) = rk (X ⊔ Y) - rk (φ X ⊔ φ Y) := by
  rw [excess_of_ge₂ (φ.sup_le X Y), φ.rk_eq]

namespace Loses

theorem bot (n : S.Nonempty) (p : 0 < Δ) : Loses P S Δ N 0 ⊥ :=
  ⟨n, p, Bdl.bot, mean_mono (.const 0) (by simp) fun _ => (excess_eq_zero₂.2 (by simp)).le⟩

variable (h : Loses P S Δ N e X)
include h

theorem size_pos : 0 < Δ * weight S := mul_pos h.pos (weight_pos h.nonempty)

theorem mono (l : e ≤ e') : Loses P S Δ N e' X := { h with le := mean_mono h.le (by linarith) fun _ => le_rfl }

theorem mean : MeanLE P S e fun ω => exc (red P Δ ω X) (red P Δ ω (N ω)) :=
  mean_mono h.le (sub_le_self _ (div_nonneg (ht_nonneg h.bdl) h.size_pos.le)) fun _ => le_rfl

theorem nonneg : 0 ≤ e := mean_nonneg h.mean h.nonempty fun _ => exc_nonneg ..

theorem ht_le : ht X ≤ e * (Δ * weight S) := (div_le_iff₀ h.size_pos).1 (sub_nonneg.1 (mean_nonneg h.le h.nonempty fun _ => exc_nonneg ..))

theorem rk_le (r : Over P S fun ω => rk (N ω) ≤ s) : rk X ≤ s + e :=
  sub_le_iff_le_add'.1 <| h.mean.le h.nonempty fun q m => (r q m).mono fun v l => by
    have := rk_le_rk_add_excess (red P Δ (q, v) X) (red P Δ (q, v) (N (q, v)))
    simp only [Spec.rk_eq] at this l ⊢; linarith

theorem congr (l : Over P S fun ω => exc (N ω) (N' ω) ≤ η) : Loses P S Δ N' (e + η) X :=
  { h with
    le := (h.le.add (.const η)).mono (by linarith) fun q m => (l q m).mono fun v l =>
      (excess_triangle₄ _ (red P Δ (q, v) (N (q, v))) _).trans (add_le_add le_rfl ((Spec.excess_spec_le ..).trans l)) }

theorem gate (τ : Aut L) : Loses P S Δ (fun ω => τ • N ω) e (τ • X) :=
  { h with
    bdl := (Aut.bundle_smul_iff₂ τ).2 h.bdl
    le := mean_mono h.le (by rw [Aut.ht_smul τ h.bdl]) fun ω => by
      simp only [red, ← Aut.smul_redAt, exc, ← Aut.loc_smul_sup, Aut.rk_loc_smul, le_rfl] }

theorem perm {g} (fix : ∀ ω, perm g (N ω) = N ω) : Loses P S Δ N e (GaussianFoundations.perm g X) :=
  { h with
    bdl := Invariant.bdl_perm g h.bdl
    le := mean_mono h.le (by rw [Invariant.ht_perm g h.bdl]) fun ω => by
      conv_lhs => rw [← fix ω]
      simp only [red, ← perm_redAt, Emb.excess_hom_eq, le_rfl] }

theorem sup (k : Loses P S Δ N e' Y) : Loses P S Δ N (e + e') (X ⊔ Y) := by
  have p := h.size_pos
  have c := MeanLE.cost_meanLE_of_liouville (P := P) (S := S) (ε := (ht X + ht Y - ht (X ⊔ Y)) / (Δ * weight S)) ((cost_lengthBound_sup h.bdl k.bdl).le (by
    rw [mul_assoc, div_mul_cancel₀ _ p.ne']; linarith [ht_nonneg (Bdl.inf h.bdl k.bdl)])) h.pos
  refine { h with bdl := Bdl.sup h.bdl k.bdl, le := mean_mono (c.add (h.le.add k.le)) (le_of_eq (by ring)) fun ω => ?_ }
  exact (excess_triangle₄ _ (red P Δ ω X ⊔ red P Δ ω Y) _).trans (add_le_add (excess_spec_sup ..).le (excess_sup_le₂ ..))

theorem shrink (s : S' ⊆ S) (n : S'.Nonempty) (p : 0 < Δ') (l : Δ' ≤ Δ) (r : Δ * weight S ≤ k * (Δ' * weight S')) : Loses P S' Δ' N (k * e) X := by
  have p₁ := h.size_pos
  have p₂ := mul_pos p (weight_pos n)
  have z := mean_nonneg h.le h.nonempty fun _ => exc_nonneg ..
  have w : weight S ≤ k * weight S' := le_of_mul_le_mul_left (by nlinarith [weight_pos h.nonempty]) p
  refine ⟨n, p, h.bdl, (mean_restrict (e' := k * (e - ht X / (Δ * weight S))) h.le (fun _ => exc_nonneg ..) s (by nlinarith)).mono ?_ fun q _ => ?_⟩
  · have : ht X / (Δ' * weight S') ≤ k * (ht X / (Δ * weight S)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ p₂ p₁]; nlinarith [ht_nonneg h.bdl]
    linarith
  · filter_upwards [ae_liesOver P.D q] with v o
    have := o.pos
    have := log_div_pos q
    exact exc_redAt_mono₂ o.regular (by simp only [order]; positivity) (by simp only [order]; gcongr) _ _

theorem exists_rat_inW_loses (c : (range N).Countable) (o : ∀ ω, P.IsSubspaceOfW (N ω)) (r : P.Rat X) (p : 0 < e) (q : 0 < η) :
    ∃ Y, P.Rat Y ∧ P.IsSubspaceOfW Y ∧ Loses P S Δ N η Y ∧ η * exc X Y ≤ 2 * e := by
  let A := {t | ∃ Y e, P.Rat Y ∧ Loses P S Δ N e Y ∧ t = η * rk Y - e}
  have z : 0 ∈ A := ⟨⊥, 0, Class.bot _, .bot h.nonempty h.pos, by simp⟩
  have b : BddAbove A := ⟨η, by rintro _ ⟨Y, e, -, l, rfl⟩; nlinarith [l.nonneg, rk_le_one Y]⟩
  obtain ⟨_, ⟨Y, e', y, l, rfl⟩, t0, t⟩ : ∃ t ∈ A, 0 ≤ t ∧ sSup A - e < t := by
    obtain ⟨t, m, l⟩ := exists_lt_of_lt_csSup ⟨0, z⟩ (sub_lt_self (sSup A) p)
    exact (le_total 0 t).elim (⟨t, m, ·, l⟩) (⟨0, z, le_rfl, l.trans_le ·⟩)
  have := c.to_subtype
  obtain ⟨g, fix, off⟩ := Maass.exists_perm_off_family P.countable_sites (X := fun x : range N => x.1) (by rintro ⟨_, ω, rfl⟩; exact o ω) fun _ : Unit => Y
  have l := l.perm fun ω => fix ⟨_, ω, rfl⟩
  have y : P.Rat (GaussianFoundations.perm g Y) := P.c.alg_perm.2 y
  refine ⟨_, y, off (), l.mono (by nlinarith [rk_le_one Y]), ?_⟩
  have := le_csSup b ⟨_, _, P.Rat.sup r y, h.sup l, rfl⟩
  rw [exc, Emb.rk_eq]; linarith

end Loses

namespace IsFit
variable (h : IsFit P S Δ N s e X)
include h

theorem mono (l : e ≤ e') : IsFit P S Δ N s e' X :=
  ⟨h.1.mono l, h.rat, h.inW, by linarith [h.le_rk], h.rk_family.mono fun _ _ _ => by linarith⟩

theorem congr (p : 0 ≤ η) (l : Over P S fun ω => dist (N ω) (N' ω) ≤ η) : IsFit P S Δ N' s (e + η) X :=
  ⟨h.1.congr (l.mono fun _ _ => (excess_le_dist₂ ..).trans), h.rat, h.inW, by linarith [h.le_rk],
    (h.rk_family.and l).mono fun ω _ k => by linarith [k.1, k.2, (abs_le.1 (abs_rk_sub_le (N ω) (N' ω))).1]⟩

theorem gate {τ} (m : τ ∈ P.Gate) : IsFit P S Δ (fun ω => τ • N ω) s e (τ • X) :=
  ⟨h.1.gate τ, P.Rat.relImage (P.rat_of_const m.1) h.rat, Aut.on_smul m.2 h.inW, by simpa using h.le_rk, by simpa using h.rk_family⟩

theorem shrink (sub : S' ⊆ S) (n : S'.Nonempty) (p : 0 < Δ') (l : Δ' ≤ Δ) (r : Δ * weight S ≤ k * (Δ' * weight S')) (one : 1 ≤ k) :
    IsFit P S' Δ' N s (k * e) X :=
  have := le_mul_of_one_le_left h.1.nonneg one
  ⟨h.1.shrink sub n p l r, h.rat, h.inW, (h.mono this).le_rk, fun q m => (h.mono this).rk_family q (sub m)⟩

theorem dist_le (k : IsFit P S Δ N s e Y) : dist X Y ≤ 8 * e := by
  rw [dist_eq_rk]; linarith [(h.1.sup k.1).rk_le h.rk_family, h.le_rk, k.le_rk, rk_sup_add_inf X Y]

theorem mean_dist : MeanLE P S (4 * e) fun ω => dist (red P Δ ω X) (red P Δ ω (N ω)) :=
  ((h.1.mean.const_mul zero_le_two).add (.const (2 * e))).mono (by linarith) fun q m => (h.rk_family q m).mono fun v l => by
    simp only [dist_eq_two_mul_excess, Spec.rk_eq] at l ⊢; linarith [h.le_rk]

end IsFit
end FiniteCoverTheory.Generic.Prime
