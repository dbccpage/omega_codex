import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Sequences
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Amice
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities

noncomputable section
namespace ArtinSoluble.C.Mix.MixedFunctionalEquation
open Z Filter Topology Ultra
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {S T U I J : Set (Place p)} {χ ψ : Twist K}
  {X Y : ℕ → GQ → ℂ_[p]} {k : GQ → ℤ} {v : ℕ → QPlace}
open IsUltrametricDist

theorem exists_series {P : ℕ → Polynomial ℂ_[p]} (h : ∀ᶠ m in NatHyperfilter, ∀ n, ‖(P m).coeff n‖ ≤ 1) : ∃ q : PowerSeries (𝕌 p),
    HasLim (fun m => (P m).coeff 0) q.constantCoeff ∧
    ∀ τ : ℂ_[p], ‖τ‖ < 1 → ∃ y, HasLim (fun m => (P m).eval τ) y ∧ (q, y) ∈ PointsOnArcs.graph (algebraMap _ _ τ) := by
  choose q hq using fun n => exists_hasLim (h.mono fun _ h => h n)
  have le (n) := (hq n).norm_le (h.mono fun _ h => h n)
  have tail {F : Type} [NormedField F] [IsUltrametricDist F] {a : ℕ → F} {τ y : F} (s : HasSum (fun n => a n * τ ^ n) y)
      (le : ∀ n, ‖a n‖ ≤ 1) (h : ‖τ‖ < 1) (N) : ‖y - ∑ n ∈ .range N, a n * τ ^ n‖ ≤ ‖τ‖ ^ N := by
    rw [← ((hasSum_nat_add_iff' N).2 s).tsum_eq]
    exact norm_tsum_le_of_forall_le fun n => (norm_mul_le_of_le (le _) ((norm_pow _ _).trans_le
      (pow_le_pow_of_le_one (norm_nonneg _) h.le (N.le_add_left n)))).trans (one_mul _).le
  refine ⟨.mk q, hq 0, fun τ hτ => ?_⟩
  obtain ⟨y, s⟩ : Summable fun n => q n * algebraMap _ (𝕌 p) τ ^ n := .of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hτ).mul_left 1) fun n => norm_mul_le_of_le (le n) (by simp)
  refine ⟨y, .of_approx fun e he => ?_, ⟨1, by simpa using le⟩, by simpa using s⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he hτ
  refine ⟨_, _, .sum (.range N) fun n _ => (hq n).mul ((HasLim.const τ).pow n), (tail s le (by simpa) N).trans (by simpa using hN.le),
    h.mono fun m h => (tail ?_ h hτ N).trans hN.le⟩
  rw [Polynomial.eval_eq_sum]
  exact hasSum_sum_of_ne_finset_zero (by simp +contextual)

variable (fixed : IsFixedField K.toSubgroup)
include fixed

theorem exists_nat {l : K.toSubgroup → ℤ_[p]} (hl : Continuous l) : ∃ L : ℕ → GQ → ℕ,
    ∀ N s (h : ofSeq p s ∈ K.toSubgroup), ∀ᶠ m in NatHyperfilter, L m (s m) % p ^ N = Amice.rs N (l ⟨_, h⟩) := by
  choose f _ hf using fun N => exists_locallyConstant_seq ((Amice.isLocallyConstant_rs N).comp_continuous hl)
  obtain ⟨j, hj⟩ := exists_diag (P := fun N m => ∀ i ∈ Finset.Iic N, ∀ g ∈ fixedGrp K, f N m g % p ^ i = f i m g) fun N =>
    (eventually_all_finset _).2 fun i hi => los_eventually_forall fun s hs => by
      filter_upwards [hf N s ((fieldSeq fixed s).2 hs), hf i s ((fieldSeq fixed s).2 hs)] with m a b
      simp only [a, b, Function.comp, Amice.rs]
      rw [← ZMod.val_natCast, ZMod.natCast_val, PadicInt.cast_toZModPow _ _ (Finset.mem_Iic.1 hi)]
  refine ⟨fun m => f (j m) m, fun N s h => ?_⟩
  filter_upwards [hj N, hf N s h, (fieldSeq fixed s).1 h] with m a b c using (a.2 N (Finset.mem_Iic.2 a.1) _ c).trans b

variable {γ : ℕ → GQ →₀ WittSubring p} (hγ : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (γ m).support, g ∈ fixedGrp K)
include hγ

theorem sum_le {r : ℝ} (r0 : 0 ≤ r) (h : ∀ᶠ m in NatHyperfilter, ∀ g ∈ fixedGrp K, ‖X m g‖ ≤ r) : ∀ᶠ m in NatHyperfilter, ‖(γ m).sum fun g a => a * X m g‖ ≤ r := by
  filter_upwards [hγ, h] with m a b
  exact norm_sum_le_of_forall_le_of_nonneg r0 fun g hg => (norm_mul_le_of_le (wittSubring_le_integers (γ m g).2) (b g (a g hg))).trans (one_mul r).le

theorem Alg.exists_unit (h : Alg B k χ X) (mass : ∀ᶠ m in NatHyperfilter, ‖(γ m).sum fun _ a => (a : ℂ_[p])‖ = 1) :
    ∃ q₀ ≠ 0, ∀ l : Dir p (Cl K.toSubgroup T), ∃ q : PowerSeries (𝕌 p), q.constantCoeff = q₀ ∧
      ∀ ξ : Multiplicative ℤ_[p] →ₜ* (Qp p)ˣ, IsOfFinOrder ξ → ∀ ψ Y, Alg B k ψ Y → (∀ g, ψ g = χ g * ξ (l (toCl _ T g))) →
        ∃ y, HasLim (fun m => (γ m).sum fun g a => a * Y m g) y ∧ (q, y) ∈ PointsOnArcs.graph (emb (ξ (.ofAdd 1)).1 - 1) := by
  obtain ⟨q₀, h0⟩ := exists_hasLim (sum_le fixed hγ zero_le_one (h.le_one fixed))
  refine ⟨q₀, fun z => ?_, fun l => ?_⟩
  · obtain ⟨m, a, b, c, d⟩ := (hγ.and (mass.and ((h.near_one fixed).and (h0.eventually_lt (C := 1) (by simp [z]))))).exists
    have add (a b : ℂ_[p]) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) := (norm_add_le_max a b).trans_lt (max_lt ha hb)
    have : ‖(γ m).sum fun g a => a * (1 - X m g)‖ < 1 := Finset.sum_induction _ (‖·‖ < 1) add (by simp) fun g hg =>
      (norm_mul_le_of_le (wittSubring_le_integers (γ m g).2) (norm_sub_rev _ _).le).trans_lt ((one_mul _).trans_lt (c g (a g hg)))
    simpa [← Finsupp.sum_add, ← mul_add, b] using add _ _ d this
  obtain ⟨L, hL⟩ := exists_nat fixed (l := fun g => (l (toCl _ T g)).toAdd) (continuous_toAdd.comp' (by fun_prop))
  obtain ⟨q, q1, q2⟩ := exists_series (P := fun m => ∑ g ∈ (γ m).support, Polynomial.C (γ m g * X m g) * (Polynomial.X + 1) ^ L m g) (by
    filter_upwards [hγ, h.le_one fixed] with m a b n
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow, smul_eq_mul]
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun g hg => ?_
    exact (norm_mul_le_of_le (norm_mul_le_of_le (wittSubring_le_integers (γ m g).2) (b g (a g hg))) (norm_natCast_le_one ℂ_[p] ((L m g).choose n))).trans_eq
      ((mul_one _).trans (mul_one _)))
  refine ⟨q, q1.unique (by simpa [-map_mul, Polynomial.coeff_X_add_one_pow, Finsupp.sum] using h0), fun ξ fin ψ Y hY e => ?_⟩
  obtain ⟨N, hN⟩ := (PointsOnArcs.of_fin fin).2
  obtain ⟨ζ, hζ⟩ : ∃ ζ, algebraMap (Qp p) ℂ_[p] (ξ (.ofAdd 1)).1 = ζ := ⟨_, rfl⟩
  obtain ⟨y, y1, y2⟩ := q2 (ζ - 1) (by rw [← hζ, ← map_one (algebraMap (Qp p) ℂ_[p]), ← map_sub, norm_algebraMap']; exact PointsOnArcs.root_near (hN _))
  refine ⟨y, y1.of_sub (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun r r0 => ?_), by rwa [map_sub, map_one, ← hζ] at y2⟩
  refine (sum_le fixed hγ (X := fun m g => Y m g - X m g * ζ ^ L m g) r0.le (los_eventually_forall fun s hs => ?_)).mono fun m h => by
    simpa [Polynomial.eval_finsetSum, Finsupp.sum, mul_sub, mul_assoc] using h
  have m := (fieldSeq fixed s).2 hs
  have pw (x) : (ξ x).1 = (ξ (.ofAdd 1)).1 ^ Amice.rs N x.toAdd := Amice.char_eq (ν := ξ.toMonoidHom) hN x
  have := ((hY.lim s m).sub ((h.lim s m).mul_const (ζ ^ Amice.rs N (l (toCl _ T ⟨_, m⟩)).toAdd))).norm
  rw [cc_apply, cc_apply, e, Units.val_mul, map_mul, pw, map_pow, hζ, sub_self, norm_zero] at this
  filter_upwards [this.eventually_le_const r0, hL N s m] with m a b
  rwa [pow_eq_pow_mod (n := p ^ N) _ (by rw [← hζ, ← map_pow, ← Units.val_pow_eq_pow_val, hN, Units.val_one, map_one]), b]

end ArtinSoluble.C.Mix.MixedFunctionalEquation
