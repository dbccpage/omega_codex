import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Main
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.FiniteWeights
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core.ValDirac
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} [HasQuad K]

omit [Fact (7 ≤ p)] [HasQuad K] in
theorem val_bdd {r : ℕ} {χ : Chars G ℂ_[p]} (cv : E.Conv (algebraMap (NormalClosureIntegers K) ℂ_[p]) r χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E.𝔸 (NormalClosureIntegers K), x.Over r r → ‖E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) x χ‖ ≤ B := by
  obtain ⟨M, ρ, r0, lt, le⟩ := cv.small
  refine ⟨max M 0 / ‖E.t χ‖ ^ r, by positivity, fun x ⟨b, hb⟩ => ?_⟩
  have hs := Bdry.Conv.hasSum cv hb
  refine le_of_tendsto' ((continuous_norm.tendsto _).comp hs) fun T => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  have t0 : 0 < ‖E.t χ‖ := norm_pos_iff.2 cv.ne_zero
  rw [norm_smul, norm_inv, norm_pow, pow_add, pow_mul, mul_inv, mul_comm (((‖E.t χ‖ ^ r) ^ k)⁻¹), mul_assoc, inv_mul_eq_div]
  gcongr
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ‖ev (algebraMap (NormalClosureIntegers K) ℂ_[p]) (b k) χ‖ ≤ M * ρ ^ k := le k _ (hb.mem k)
    _ ≤ max M 0 * ρ ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg r0 k)
    _ ≤ max M 0 * (‖E.t χ‖ ^ r) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 lt.le k) (le_max_right _ _)
    _ = _ := mul_comm _ _

variable (F S) in
theorem exists_dirac (s : Bool) (b : ℤ) (hS : S.IsUniv) (h a : ℕ) :
    ∀ᶠ y in farOn ℂ_[p] 𝔈 S s b, ∀ α β, ∃ d : ℕ → (GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p]),
      (∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, IsHolder F h a Ω →
        ‖((d n).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)) -
          E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (mu₂ F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β) y.2‖ ≤ ε) ∧
      ∃ C : ℝ, ∀ n, ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, IsHolder F h a Ω →
        ‖(d n).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)‖ ≤ C := by
  classical
  obtain ⟨r, hr⟩ := Overconvergence.exists_over_mu2_of_isHolder N F s hS h a
  filter_upwards [MeasureScalarRules.of_near ((E.eventually_conv (BoundaryVector.isPoint K) r).and (tendsto_val_of_isWeakAdicLimit ℂ_[p] E (BoundaryVector.isPoint K) r))] with y ⟨cv, wl⟩ α β
  let f (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) : ℂ_[p] := E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (BoundaryVector.m2 F S s Ω α β) y.2
  have has {Ω} (H : IsHolder F h a Ω) : BoundaryVector.Has F S s r y.2 α β Ω (f Ω) := ⟨BoundaryVector.cont F H, hr Ω H α β, rfl⟩
  obtain ⟨B, B0, hB⟩ := val_bdd cv
  let Hh : Submodule (NormalClosureIntegers K) (GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) := Overconvergence.hol N F (NormalClosureIntegers K) h a
  choose T hT using fun n => Overconvergence.base_net N F h (a * n)
  let small (n : ℕ) : Set ℝ := {x | ∃ Ω, IsHolder F h a Ω ∧ (∀ k, (p : NormalClosureIntegers K) ^ n ∣ Ω k) ∧ x = ‖f Ω‖}
  have bd (n) : BddAbove (small n) := ⟨B, fun x ⟨Ω, H, _, e⟩ => e ▸ hB _ (hr Ω H α β)⟩
  let ε' (n : ℕ) : ℝ := sSup (small n)
  have le' (n) : ε' n ≤ B := Real.sSup_le (fun x ⟨Ω, H, _, e⟩ => e ▸ hB _ (hr Ω H α β)) B0
  have ex (n) : ∃ w : GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p], ∀ Ω ∈ Hh,
      ‖(w.sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)) - f Ω‖ ≤ ε' n := by
    refine exists_weights _ BoundaryVector.inj f (ε' n) (T n) Hh (fun x hx y hy => ((has hx).add cv (has hy)).val) (fun c x hx => ((has hx).smul cv c).val) fun Ω H z => ?_
    refine le_csSup (bd n) ⟨Ω, H, fun k => ?_, rfl⟩
    obtain ⟨t, ht, cl⟩ := hT n k
    simpa [z t ht] using Overconvergence.hol_sub H cl
  choose d hd using ex
  refine ⟨d, fun ε hε => ?_, B, fun n Ω H => ?_⟩
  · by_contra neg
    have bad (n₀ : ℕ) : ∃ n ≥ n₀, ∃ Ω, IsHolder F h a Ω ∧ (∀ k, (p : NormalClosureIntegers K) ^ n ∣ Ω k) ∧ ε < ‖f Ω‖ := by
      by_contra none
      refine neg ⟨n₀, fun n hn Ω H => (hd n Ω H).trans (Real.sSup_le ?_ hε.le)⟩
      rintro _ ⟨Ω', H', v, rfl⟩
      exact le_of_not_gt fun l => none ⟨n, hn, Ω', H', v, l⟩
    choose n hn Ω H v l using bad
    have z0 : IsHolder F h a (0 : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) := Hh.zero_mem
    have w : IsWeakAdicLimit atTop (fun i => BoundaryVector.m2 F S s (Ω i) α β) (BoundaryVector.m2 F S s 0 α β) := fun e j => by
      filter_upwards [eventually_ge_atTop e] with i hi
      refine ⟨0, ?_⟩
      rw [mul_zero, map_zero, sub_zero, ← neg_sub]
      exact neg_mem (BoundaryVector.m2_close (BoundaryVector.cont F (H i)) (BoundaryVector.cont F z0) fun k => by
        simpa using (pow_dvd_pow _ (hi.trans (hn i))).trans (v i k))
    have t := wl ℕ atTop _ _ w (.of_forall fun i => hr _ (H i) α β)
    rw [show E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (BoundaryVector.m2 F S s 0 α β) y.2 = 0 from ((BoundaryVector.Has.zero cv).val)] at t
    have t' := t.norm
    rw [norm_zero] at t'
    obtain ⟨i, hi⟩ := (t'.eventually_lt_const hε).exists
    exact lt_asymm (l i) hi
  · have a₁ := (hd n Ω H).trans (le' n)
    have a₂ : ‖f Ω‖ ≤ B := hB _ (hr Ω H α β)
    rw [← sub_add_cancel ((d n).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)) (f Ω)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a₁ a₂)

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core.ValDirac
