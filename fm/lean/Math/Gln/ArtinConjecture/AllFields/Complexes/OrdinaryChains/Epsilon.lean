import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.RootsOfUnity
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.NeatLatticeStabilisers
import Gln.ArtinConjecture.AllFields.Chains.Duality
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch
variable {p N : ℕ} {K R B : Type} [Field K] [NumberField K] [CommRing R] [Ring B] [Algebra (Af K) B] (X : Side p K) (T T' : Set (Pl K))

variable [Fact p.Prime] [Algebra ℤ_[p] R]

include X in
theorem Side.totallyComplex : IsTotallyComplex K :=
  X.mu.elim fun _ h => EpsilonCharacter.totallyComplex_of h ((Fact.out : p.Prime).two_le.lt_of_ne' X.odd)

macro "totally_complex" : tactic => `(tactic| first | assumption | exact Side.totallyComplex ‹_› | infer_instance)

theorem existsUnique_eps (tc : IsTotallyComplex K := by totally_complex) : ∃! ε : (Af K)ˣ →* ℤ_[p]ˣ, IsEps p ε :=
  ⟨_, EpsilonCharacter.isEps, fun _ h => EpsilonCharacter.eq_of_isEps h EpsilonCharacter.isEps⟩

theorem EpsilonCharacter.val_eps (x) : (eps p T R x : R) = algebraMap ℤ_[p] R (eps p T ℤ_[p] x) := rfl

theorem eps_princ (x : Kˣ) (tc : IsTotallyComplex K := by totally_complex) : eps p T R (princ x) * eps p Tᶜ R (princ x) = 1 := by
  simp only [eps, MonoidHom.comp_apply, ← map_mul, part_mul_compl]
  rw [EpsilonCharacter.isEps.princ, map_one]

theorem eps_smooth (h : IsNilpotent (p : R)) (tc : IsTotallyComplex K := by totally_complex) : IsLocallyConstant (eps p T R) := by
  obtain ⟨n, hn⟩ := h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.tendsto_nhds.1 ((Units.continuous_val.comp (EpsilonCharacter.continuous_eps (p := p) T)).tendsto x) ((p : ℝ) ^ (-n : ℤ))
    (zpow_pos (mod_cast NeZero.pos p) _)] with y hy
  rw [dist_eq_norm] at hy
  have := map_dvd (algebraMap ℤ_[p] R) (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 hy.le))
  rw [map_pow, map_natCast, hn, zero_dvd_iff, map_sub, sub_eq_zero] at this
  exact Units.ext this

theorem eps_unif {v : Pl K} (h : v ∉ wild p K) (m : v ∈ T) (tc : IsTotallyComplex K := by totally_complex) :
    (eps p T R (unif v) : R) * Ideal.absNorm v.asIdeal = 1 := by
  rw [EpsilonCharacter.val_eps, ← map_natCast (algebraMap ℤ_[p] R), ← map_mul, ← map_one (algebraMap ℤ_[p] R)]
  refine congrArg _ (PadicInt.ext ?_)
  rw [PadicInt.coe_mul, EpsilonCharacter.eps_eq, show part T (unif v) = unif v by rw [unif, part_part, Set.inter_singleton_of_mem m],
    EpsilonCharacter.nm_eq_one_of_part_wild_eq_one (by rw [unif, part_part, Set.inter_singleton_eq_empty.2 h, Lc.part_empty]), EpsilonCharacter.absv_unif_eq_inv_absNorm]
  simp [EpsilonCharacter.absNorm_ne]

theorem eps_unit (h : wild p K ⊆ T') {x} (u : IsSUnit T' x) (tc : IsTotallyComplex K := by totally_complex) : eps p T R (part T'ᶜ x) = 1 := by
  rw [← Units.val_eq_one, EpsilonCharacter.val_eps, ← map_one (algebraMap ℤ_[p] R)]
  refine congrArg _ (PadicInt.ext ?_)
  rw [EpsilonCharacter.eps_eq, EpsilonCharacter.adelicPadicNorm_congr (y := 1) fun v m => by simp [Lc.ev_part, h m],
    EpsilonCharacter.absv_eq_one_of_val_eq_one fun v => by by_cases m : v ∈ T' <;> simp [Lc.valuation_part, m, u v]]
  simp

variable (p) in
def locDeg (v : Pl K) : ℕ := (-WithZero.log (v.valuation K p)).toNat * padicValNat p (Ideal.absNorm v.asIdeal)

namespace Side
include X

theorem sum_locDeg : ∑ᶠ v ∈ X.P, locDeg p v = deg K ∧ ∑ᶠ v ∈ X.Pᶜ, locDeg p v = deg K := by
  have := X.totallyComplex
  obtain ⟨θ, n, hθ, hn, e⟩ := X.quad
  exact ⟨EpsilonCharacter.sum_side X.odd hθ hn fun v h => by simp [e, h],
    EpsilonCharacter.sum_side X.odd (θ := -θ) (by rwa [neg_sq]) hn fun v h => by simp [e, h, EpsilonCharacter.other_side X.odd hθ hn h]⟩

theorem pred_dvd_deg : p - 1 ∣ deg K := by
  obtain ⟨ζ, h⟩ := X.mu
  rw [← X.sum_locDeg.1]
  refine finsum_mem_induction (p - 1 ∣ ·) (dvd_zero _) (fun _ _ => dvd_add) fun v _ => Dvd.dvd.mul_right ?_ _
  rw [← Int.natCast_dvd_natCast, EpsilonCharacter.toNat_log, dvd_neg]
  exact EpsilonCharacter.dvd_log h v

theorem even_deg : Even (deg K) := even_iff_two_dvd.2 (((Fact.out : p.Prime).even_sub_one X.odd).two_dvd.trans X.pred_dvd_deg)

theorem nonempty : X.P.Nonempty ∧ X.P ⊂ wild p K := by
  obtain ⟨v, hv, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero (X.sum_locDeg.1.trans_ne Fintype.card_ne_zero)
  obtain ⟨w, hw, h⟩ := exists_ne_zero_of_finsum_mem_ne_zero (X.sum_locDeg.2.trans_ne Fintype.card_ne_zero)
  obtain ⟨θ, n, -, -, e⟩ := X.quad
  exact ⟨⟨v, hv⟩, e.le.trans (Set.sep_subset _ _), fun k => h (by simp [locDeg, Lc.valuation_tame fun m => hw (k m)])⟩

theorem dvd_eps {m : ℕ} (h : ∀ v ∈ T, ∃ ζ : v.adicCompletion K, IsPrimitiveRoot ζ (p ^ m)) (x) : (p : R) ^ m ∣ eps p T R x - 1 := by
  have := X.totallyComplex
  rw [EpsilonCharacter.val_eps]
  simpa using map_dvd (algebraMap ℤ_[p] R) (EpsilonCharacter.dvd_eps X.odd h x)

theorem coset_good {U : Subgroup (GA K N)} (o : IsOpen (U : Set (GA K N))) (le : U ≤ cong p K N) (a : GA K N) : a • (U : Set (GA K N)) ∈ X.good :=
  EpsilonCharacter.coset_good X (EpsilonCharacter.wild_nonempty p K) o le a

theorem finite_classes {U : Subgroup (GA K N)} (o : IsOpen (U : Set (GA K N))) : ∃ T : Finset (GA K N), ∀ a, ∃ γ, ∃ u ∈ U, X.emb γ * a * u ∈ T :=
  EpsilonCharacter.finite_classes X (EpsilonCharacter.wild_nonempty p K) o

theorem isFund (N m : ℕ) [NeZero N] [NeZero m] : (fib K N m).IsFund (dimX K N) X.latAct X.good (X.fund N m) :=
  have := X.totallyComplex
  Classical.epsilon_spec (exists_fund m X.latAct)

end ArtinAllFields.Cx.Side
