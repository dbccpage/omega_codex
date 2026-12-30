import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.CollectedStatements
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.EulerProductBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.ContinuationOnEdge
open NumberField Filter Topology
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
variable {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {π : Form k}
  {Sg : Finset (places k).V}

namespace Res
open ArtinGaloisProofs.g1true
open scoped ComplexOrder

section
variable {F : Type} [Field F] [NumberField F] {N : ℕ} (S : Finset (RamanujanSelberg.Pl F)) (α : RamanujanSelberg.Pl F → Fin N → ℂ)

def term (s : ℂ) (w : RamanujanSelberg.Pl F) (m : ℕ) : ℂ := (∑ i, α w i ^ m) * star (∑ i, α w i ^ m) * ((w.asIdeal.absNorm : ℂ) ^ (-s)) ^ m / m

def euler (s : ℂ) : ℂ := .exp (∑' x : {w // w ∉ S} × ℕ, term α s x.1 (x.2 + 1))

theorem euler_nonneg (σ : ℝ) : 0 ≤ euler S α σ := by
  simp only [euler, term, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_tsum, ← Complex.ofReal_exp]
  exact Complex.zero_le_real.2 (Real.exp_nonneg _)

theorem isPartialLFunction_euler (h : ∀ w ∉ S, ∀ j, ‖α w j‖ = 1) : RankinSelbergTheory.IsPartialRankinSelbergL S α (star α) (euler S α) := fun s hs => by
  have q (w : RamanujanSelberg.Pl F) : 2 ≤ w.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm w
  have e (w : RamanujanSelberg.Pl F) : ‖(w.asIdeal.absNorm : ℂ) ^ (-s)‖ = (w.asIdeal.absNorm : ℝ) ^ (-s.re) := Complex.norm_natCast_cpow_of_pos (two_pos.trans_le (q w)) _
  have l (w : RamanujanSelberg.Pl F) : ‖(w.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
    have q : (2 : ℝ) ≤ w.asIdeal.absNorm := mod_cast q w
    rw [e]; refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs.le)).trans ?_
    rw [Real.rpow_neg_one, one_div]; gcongr
  have s1 : Summable fun w : {w // w ∉ S} => ‖(w.1.asIdeal.absNorm : ℂ) ^ (-s)‖ := by simp only [e]; exact (ArtinGaloisProofs.a12_ht.q_summable (F := F) hs).subtype _
  have sm : Summable fun x : {w // w ∉ S} × ℕ => term α s x.1 (x.2 + 1) := by
    refine ((s1.mul_of_nonneg summable_geometric_two (fun _ => norm_nonneg _) fun _ => by simp).mul_left (N * N : ℝ)).of_norm_bounded fun x => ?_
    have : ‖∑ i, α x.1 i ^ (x.2 + 1)‖ ≤ N := (norm_sum_le _ _).trans (by simp [h _ x.1.2])
    rw [term, norm_div, norm_mul, norm_mul, norm_star, norm_pow, Complex.norm_natCast, pow_succ' ‖_‖]
    refine (div_le_self (by positivity) (by simp)).trans ?_
    gcongr; exact l _
  refine (sm.hasSum.prod_fiberwise fun w => (sm.prod_factor w).hasSum).cexp.congr_fun fun w => ?_
  have l (i j) : ‖α w i * star (α w j) * (w.1.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1 := by simpa [h _ w.2] using (l w).trans_lt one_half_lt_one
  have := hasSum_sum (s := .univ) fun i _ => hasSum_sum (s := .univ) fun j _ => Complex.hasSum_taylorSeries_neg_log (l i j)
  replace this := (hasSum_nat_add_iff' 1).2 (this.congr_fun (g := term α s w) fun m => by
    rw [term, star_sum, Finset.sum_mul_sum]; simp only [Finset.sum_mul, Finset.sum_div, mul_pow, star_pow])
  rw [Finset.sum_range_one, term, Nat.cast_zero, div_zero, sub_zero] at this
  simp only [Function.comp_apply, this.tsum_eq, Complex.exp_sum, Complex.exp_neg, Complex.exp_log (isUnit_one_sub_of_norm_lt_one (l _ _)).ne_zero,
    Finset.prod_inv_distrib]
  rfl

theorem pole (I : ArtinGalois.BaseChangeLemmaOfInputs.In) (f : RamanujanSelberg.Form F) (e : f.n = N) {t : RamanujanSelberg.Pl F → Multiset ℂ} (h : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (t w) ∧ ∀ z ∈ t w, ‖z‖ = 1) :
    ∃ α : RamanujanSelberg.Pl F → Fin N → ℂ, (∀ w ∉ S, ∀ j, ‖α w j‖ = 1) ∧ (∀ w ∉ S, t w = Finset.univ.val.map (α w)) ∧
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re → g s = (s - 1) * euler S α s := by
  subst e
  obtain ⟨π, u, l⟩ := RamanujanSelberg.down F f
  have (w) (m : w ∉ S) : ∃ a, AutomorphicRepresentationsGL.HeckeM (π.loc w) a ∧ t w = Finset.univ.val.map a := by
    obtain ⟨s, e⟩ := (I.dic.locD I.dic.hkL I.dic.satU F _ _ π w l).1 _ (h w m).1
    obtain ⟨-, -, a, b⟩ := I.dic.satU F _ π w
    exact (a.1 s).imp fun a h => ⟨h, e.symm.trans (b a h)⟩
  choose! α sat eq using this
  have one (w) (m : w ∉ S) (j) : ‖α w j‖ = 1 := (h w m).2 _ (by simp [eq w m])
  obtain ⟨γ, hγ, e⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual (π := π) (S := S) (α := α) sat
  obtain ⟨g, L, d, -, ls, ne, hg⟩ := (I.rs.part F _ _ π π.dual S α γ f.pos f.pos u u.dual sat hγ).2 0 ⟨rfl, by simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero]⟩
  refine ⟨α, one, eq, g, d, ne 1 le_rfl, fun s hs => ?_⟩
  rw [hg s hs, (ls s hs).unique ((isPartialLFunction_euler S α one s hs).congr_fun fun w => ?_)]
  · simp
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  simpa [AutomorphicRepresentationsGL.ms, List.prod_ofFn, Complex.inv_eq_conj (one w w.2 _)] using congrArg (fun m => (m.map fun z => 1 - α w i * z * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)).prod) (e w w.2)
end

open ArtinGalois.AW.Places in
theorem notMem_iff (p : (places k).P) : wOf p ∉ above Sg ↔ pl p ∉ Sg := by
  have inv : Function.Involutive (conjOf (k := k)) := conjOf_conjOf
  have a (w) : conjOf w ∉ above Sg ↔ w ∉ above Sg := by simp only [notMem_above, ne_eq, inv.eq_iff, inv _, and_comm]
  have b (v : (places k).V) : v.1 ∉ above Sg ↔ v ∉ Sg := notMem_above.trans ⟨fun h m => (h v m).1 rfl, fun h u m =>
    have n : v.1 ≠ u.1 := fun e => h ((Subtype.ext e : v = u) ▸ m)
    ⟨n, fun e => n (e.trans (conjOf_of_chosen u.2 (e ▸ v.2)))⟩⟩
  unfold wOf; split_ifs; exacts [(a _).trans (b _), b _]

theorem notMem_S (sub : PlacesOfRealSubfield Tw ⊆ Sg) {w} (h : w ∉ above Sg) : w ∉ Tw.S := by
  obtain ⟨p, rfl⟩ := Prod.fst_surjective.comp (toPlaceNat_bij (k := k)).2 w
  exact fun m => (notMem_iff p).1 h (sub ((wOf_mem_iff Tw p).2 m))

open ArtinGalois.AW.Places in
theorem D_eq {N : ℕ} {α : RamanujanSelberg.Pl k → Fin N → ℂ} {a : (places k).P → ℂ}
    (h : ∀ p, pl p ∉ Sg → a p = (∑ i, α (wOf p) i ^ deg p) / (Real.sqrt (deg p * nm p) : ℂ)) (z : ℂ) :
    ArtinGalois.AW.Places.D (sh (off Sg a) z) (st (off Sg a)) = euler (above Sg) α (z + 1) := by
  classical
  have bb (p : (places k).P) : bar (bar p) = p := by
    by_cases s : (places k).split p.1.1
    · rw [show bar p = _ from dif_pos s]; exact (dif_pos s).trans (Subtype.ext (by simp))
    · have : bar p = p := dif_neg s
      rw [this, this]
  let f (x : RamanujanSelberg.Pl k × ℕ) := if x.1 ∉ above Sg then term α (z + 1) x.1 (x.2 + 1) else 0
  refine congrArg Complex.exp ((tsum_congr fun p => ?_).trans (((Equiv.ofBijective _ toPlaceNat_bij).tsum_eq f).trans
    ((((Subtype.val_injective (p := (· ∉ above Sg))).prodMap Function.injective_id).tsum_eq (f := f) fun x m =>
      ⟨(⟨x.1, (ite_ne_right_iff.1 m).1⟩, x.2), rfl⟩).symm.trans (tsum_congr fun x => if_pos x.1.2))))
  show _ = if wOf p ∉ above Sg then term α (z + 1) (wOf p) (deg p - 1 + 1) else 0
  simp only [notMem_iff, sh, st, bb, off]
  by_cases m : pl p ∈ Sg
  · simp [m]
  have q : ((wOf p).asIdeal.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 (wOf p).ne_bot)
  rw [if_neg m, if_pos m, Nat.sub_add_cancel (show 1 ≤ deg p from p.1.2.2.2), h p m, mul_right_comm, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), absNorm_wOf, term, neg_add, Complex.cpow_add _ _ q, Complex.cpow_neg_one]
  push_cast
  rw [← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.star_def]; ring

end Res

open scoped ComplexOrder in
theorem exists_res (H : Hyps) (hk : BaseField k) (hn : 1 ≤ n) (hN : Tw.N = 2 * n + 1) (sub : (W0 T Tw n gc).S ⊆ Sg) (M : Match T gc Tw n i τ π) :
    ∃ (α : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ) (Λ : ℂ → ℂ),
      (∀ w ∉ above Sg, (∀ j, ‖α w j‖ = 1) ∧ ∃ h : w ∉ Tw.S, τ.1 ⟨w, h⟩ = Finset.univ.val.map (α w)) ∧
      RankinSelbergTheory.IsPartialRankinSelbergL (above Sg) α (star α) Λ ∧ PartialRankinSelbergResidue (base T) Sg π ≠ 0 ∧
      Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * Λ σ) (𝓝[>] 1) (𝓝 (PartialRankinSelbergResidue (base T) Sg π : ℂ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, shape, -, -, I, -⟩ := H
  have fl : τ.1 ∈ Tw.Floor i.1 := let ⟨_, _, e⟩ := i.2.2; (e.le τ.2.1).1
  obtain ⟨f, hf⟩ := id fl
  have out {w} (m : w ∉ above Sg) := Res.notMem_S (Tw := Tw) sub m
  have sat {w} (m : w ∉ above Sg) : satAt Tw τ.1 w = τ.1 ⟨w, out m⟩ := dif_pos _
  obtain ⟨α, one, eq, g, d, ne, hg⟩ := Res.pole (above Sg) I f (hf.1.1.trans hN) (t := satAt Tw τ.1) fun w m =>
    ⟨by rw [sat m]; exact hf.2.2.1 ⟨w, out m⟩, (shape k Tw n _ hk hN _ fl w (out m)).1⟩
  have D := Res.D_eq (Sg := Sg) (α := α) (a := (base T).dat π) fun p m => by
    have m' := (Res.notMem_iff p).2 m
    refine (if_neg (mt (@sub _) m)).symm.trans ((M.2 p (mt (@sub _) m)).trans (congrArg (· / _)
      ((ArtinGaloisProofs.g1true.trace_eq_satake_power_sum shape hk T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hN i τ p (out m')).trans ?_)))
    rw [eq _ m', Multiset.map_map]; rfl
  have r : PartialRankinSelbergResidue (base T) Sg π = ‖g 1‖ := congrArg norm ((ArtinGaloisProofs.EdgeLowerBound.continuationOnEdge_eq_ite (base T) Sg π π (fun z => g (z + 1)) (by fun_prop)
    (fun z h => (hg _ (by simpa)).trans (congrArg₂ _ ((add_sub_cancel_right z 1).trans (if_pos rfl).symm) (D z).symm)) π.out.1.pos 0 le_rfl).trans (by simp))
  have t : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * Res.euler (above Sg) α σ) (𝓝[>] 1) (𝓝 (g 1)) :=
    tendsto_nhdsWithin_congr (fun (σ : ℝ) h => hg σ h) (d.continuous.comp Complex.continuous_ofReal).continuousWithinAt
  refine ⟨α, _, fun w m => ⟨one w m, out m, (sat m).symm.trans (eq w m)⟩, Res.isPartialLFunction_euler _ _ one, by simpa [r], ?_⟩
  rwa [r, Complex.norm_of_nonneg' (ge_of_tendsto t (eventually_nhdsWithin_of_forall fun σ h =>
    mul_nonneg (sub_nonneg.2 (Complex.real_le_real.2 (le_of_lt h))) (Res.euler_nonneg _ _ σ)))]

end ArtinSoluble.X.A12.Norm
