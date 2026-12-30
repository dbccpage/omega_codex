import Gln.ArtinConjecture.GaloisFields.Parts.Part08
set_option autoImplicit false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuotientContinuity
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz

theorem continuousAt_DL_of_continuousAt_DD {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) (z : ℂ) (hd : ContinuousAt (W.DD π π') z)
    (hz : z ≠ 0) : ContinuousAt (W.DL π π') z := by
  by_cases h : π = π'
  · have e : W.DL π π' = fun z => W.DD π π' z * (z + 1) / z :=
      funext fun z => by unfold TowerWithFamilies.DL; rw [if_pos h]
    rw [e]; exact (hd.mul (continuousAt_id.add continuousAt_const)).div continuousAt_id hz
  · have e : W.DL π π' = W.DD π π' := funext fun z => by unfold TowerWithFamilies.DL; rw [if_neg h]
    rw [e]; exact hd

theorem denominator_inv_cont {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) (z : ℂ) (hd : ContinuousAt (W.DD π π') z)
    (hne : W.DD π π' z ≠ 0) (h1 : z + 1 ≠ 0) : ContinuousAt (fun z => (W.DL π π' z)⁻¹) z := by
  by_cases h : π = π'
  · have e : (fun z => (W.DL π π' z)⁻¹) = fun z => z * (W.DD π π' z * (z + 1))⁻¹ :=
      funext fun z => by unfold TowerWithFamilies.DL; rw [if_pos h, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
    rw [e]
    exact continuousAt_id.mul ((hd.mul (continuousAt_id.add continuousAt_const)).inv₀ (mul_ne_zero hne h1))
  · have e : (fun z => (W.DL π π' z)⁻¹) = fun z => (W.DD π π' z)⁻¹ :=
      funext fun z => by unfold TowerWithFamilies.DL; rw [if_neg h]
    rw [e]; exact hd.inv₀ hne

theorem continuous_pairFactor_comp {B : Base} (W : TowerWithFamilies B) {X : Type} [TopologicalSpace X] (π π' : B.Form) (g g' : X → ℂ)
    (hg : Continuous g) (hg' : Continuous g')
    (h1 : ∀ x, ContinuousAt (W.DL (B.star π) π') (0 - g x - g' x))
    (h2 : ∀ x, ContinuousAt (W.DL π (B.star π')) (0 + g x + g' x))
    (h3 : ∀ x, ContinuousAt (fun z => (W.DL π π' z)⁻¹) (0 + g x - g' x))
    (h4 : ∀ x, ContinuousAt (fun z => (W.DL π' π z)⁻¹) (0 + g' x - g x)) :
    Continuous fun x => W.pf 0 (π, g x) (π', g' x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have e1 := (h1 x).comp (f := fun x => 0 - g x - g' x) ((continuous_const.sub hg).sub hg').continuousAt
  have e2 := (h2 x).comp (f := fun x => 0 + g x + g' x) ((continuous_const.add hg).add hg').continuousAt
  have e3 := (h3 x).comp (f := fun x => 0 + g x - g' x) ((continuous_const.add hg).sub hg').continuousAt
  have e4 := (h4 x).comp (f := fun x => 0 + g' x - g x) ((continuous_const.add hg').sub hg).continuousAt
  exact ((e1.mul e2).mul e3).mul e4

theorem continuousAt_DDc (B : Base) (S : Finset B.V) (π π' : B.Form) (z : ℂ)
    (hz : -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1) < z.re) : ContinuousAt (ArtinGalois.PW.DDc B S π π') z := by
  unfold ArtinGalois.PW.DDc
  by_cases h : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1) < z.re} ∧
      ∀ z : ℂ, 0 < z.re → G z = (if π = π' then z / (z + 1) else 1) *
        Places.D (Places.sh (Places.off S (B.dat π)) z) (Places.st (Places.off S (B.dat π')))
  · simp only [dif_pos h]
    exact (h.choose_spec.1 z hz).continuousAt
  · simp only [dif_neg h]
    exact continuousAt_const

theorem asc_eq {B : Base} (W : TowerWithFamilies B) (c : ℤˣ) (π : B.Form) (h : ∃ G, IsAs W c π G) :
    AsC W c π = h.choose := by
  unfold AsC; rw [dif_pos h]

theorem cond_one_le {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : (ArtinGalois.PW.base T).Form) : 1 ≤ (ArtinGalois.PW.base T).cond π := by
  show 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  apply one_le_mul_of_one_le_of_one_le
  · refine one_le_finprod fun v => ?_
    apply one_le_pow₀
    unfold RamanujanSelberg.q
    have : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
    exact_mod_cast this
  · refine Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun τ _ => ?_
    refine Multiset.prod_induction (fun x => 1 ≤ x) _ (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun z hz => ?_
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.1 hz
    simp

theorem ne_zero_of_re {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 := fun e => h (by rw [e]; simp)

theorem add_one_ne {z : ℂ} (h : z.re = 0) : z + 1 ≠ 0 := fun e => by
  have := congrArg Complex.re e
  simp [h] at this

end ArtinGaloisProofs.QuotientContinuity
