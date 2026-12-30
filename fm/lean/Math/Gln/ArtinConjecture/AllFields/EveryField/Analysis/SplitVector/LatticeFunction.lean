import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalOverconvergence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalPullback
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.IntegralBase
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.An.SplitVector
open ArtinAllFieldsProofs.AnalyticPairing ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (HasAdicSumModPowers)
open scoped ArtinAllFields.EF.Op.Weak
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {F : Model 𝔈 K}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  {𝔉 : Vec.Frame N F} {j e : ℕ} {A : ((Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) → Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K)} {f g h : (Vec.Two N F →₀ ℕ) → NormalClosureIntegers K}
  {Γ : Matrix (Vec.Two N F) (Vec.Two N F) (Q2 p)}

theorem mahler_linear {I R : Type} [Fintype I] [CommRing R] (z : I → R) (x y : R) (f g : (I →₀ ℕ) → R) (n) :
    Vec.mahlerCoefficient z (fun k => x * f k + y * g k) n = x * Vec.mahlerCoefficient z f n + y * Vec.mahlerCoefficient z g n := by
  change Vec.pair (x • f + y • g) _ = _
  rw [map_add, map_smul, map_smul]; rfl

theorem val_lin (hS : S.IsUniv) (hA : IsVecA F S 𝔉 j A) (hg : MahlerCoeffDivisible F g) (hh : MahlerCoeffDivisible F h) (x y : NormalClosureIntegers K) : ∀ᶠ χ in E.near ℂ_[p], ∀ a,
    E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (A (fun k => x * g k + y * h k) a) χ =
      (algebraMap (NormalClosureIntegers K) ℂ_[p]) x * E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (A g a) χ + (algebraMap (NormalClosureIntegers K) ℂ_[p]) y * E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (A h a) χ := by
  obtain ⟨M, ε, u, R, _, _, _, _, ι, ψ, T, t, c, out, κ, hM, hs, hι, hψ, eT, t0, t1, -, -, hp, deep, -, pts, k0, k1, -, eA⟩ := hA
  have su {g} (hg : MahlerCoeffDivisible F g) (a) : Summable fun m => Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1)
      (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m * κ m a := by
    have := Vec.CoefficientExtension₂.ultra K
    have one {v : Kˣ} (h : ‖(v : K) - 1‖ ≤ (p : ℝ)⁻¹) : ‖(v : K)‖ = 1 := Pow.norm_of_sub_one (h.trans_lt (Pow.inv_p_lt p))
    have hm := hs.norm_mahler_centre_mul_le (ψ.comp S.π.toMonoidHom) T.1 (pow_pos t0 M).le (pow_lt_one₀ t0.le t1 (by omega))
      (hp.trans_eq (pow_mul ..)) (fun v _ => hψ (S.π v))
      (fun v a b => (deep (S.π v) (by rwa [hS.ℓ_π v (one a), hS.ℓ_π _ (one (hs.near (.inl 𝔉.o)))])).trans_eq (pow_mul ..))
      (by rw [eT, add_sub_cancel]; exact (norm_eq_zero.2 (sub_self _)).trans_le (sq_nonneg _))
      (g := fun k => ι (g k)) fun m => by
        obtain ⟨z, hz⟩ : (p : NormalClosureIntegers K) ^ m.degree ∣ Vec.mahlerCoefficient 1 g m := by
          rw [An.Overconvergence.dvd_iff, Vec.OverconvergentProduct.map_mahler]; simp only [Pi.one_apply, map_one]; exact hg m
        have e := Vec.OverconvergentProduct.map_mahler ι 1 g m
        simp only [hz, Pi.one_apply, map_one, map_mul, map_pow, map_natCast] at e
        refine (congrArg norm e).ge.trans ((norm_mul_le_of_le (norm_pow_le _ _) (hι z)).trans ?_)
        rw [mul_one]; gcongr; exact hp.trans (pow_le_pow_of_le_one t0.le t1.le (by omega))
    obtain ⟨A', -, a1, -⟩ := Vec.OverconvergentProduct.exists_sum t0 t1
      (x := fun m a => Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1) (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m * κ m a)
      (fun m => by simpa only [mul_zero] using (k0 m).const_mul _) fun m e a => (norm_mul_le_of_le (hm m) (k1 m a)).trans <| by
        rw [inv_pow, ← pow_mul, ← pow_mul, mul_inv_le_iff₀ (by positivity), ← pow_add]
        refine pow_le_pow_of_le_one t0.le t1.le ?_
        linarith only [Nat.mul_le_mul_right m.degree (Nat.add_one_le_iff.2 hM),
          Nat.le_mul_of_pos_right (p ^ 3 * Fintype.card (Vec.Two N F)) (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff m).1 e))]
    exact (a1 a).summable
  filter_upwards [pts] with χ ⟨φ, _, _, _, _, i, _, v⟩ a
  simp only [eA, v, ι.map_add, ι.map_mul, add_mul, mul_assoc, mahler_linear]
  rw [(((su hg a).hasSum.mul_left _).add ((su hh a).hasSum.mul_left _)).tsum_eq, φ.map_add, φ.map_mul, φ.map_mul, i, i]

theorem isPullOf (hA : IsVecA F S 𝔉 j A) (hΓ : IsUnit Γ) (hg : MahlerCoeffDivisible F g) : IsPullOf Γ (A g) (familyPullback Γ (A g)) := by
  obtain ⟨c, m, o⟩ := ArtinAllFieldsProofs.AnalyticPairing.over_one F hA
  obtain ⟨B, hB, -, e⟩ := LocPull.exists_values hΓ (o g hg).1 (o g hg).2
  exact Classical.epsilon_spec (p := IsPullOf Γ (A g)) ⟨B, ⟨_, hB⟩, (E.eventually_conv (LocPull.isPoint K) (c + 1)).mono e⟩

theorem pull_lin (hS : S.IsUniv) (hA : IsVecA F S 𝔉 j A) (hΓ : IsUnit Γ) (hf : MahlerCoeffDivisible F f) (hg : MahlerCoeffDivisible F g) (hh : MahlerCoeffDivisible F h) {x y : NormalClosureIntegers K}
    (q : f = fun k => x * g k + y * h k) : familyPullback Γ (A f) = x • familyPullback Γ (A g) + y • familyPullback Γ (A h) := by
  obtain ⟨⟨_, nf⟩, vf⟩ := isPullOf hA hΓ hf
  obtain ⟨ng : _ ∈ Vec.CoefficientExtension₂.nulls _ (NormalClosureIntegers K) E, vg⟩ := isPullOf hA hΓ hg
  obtain ⟨nh : _ ∈ Vec.CoefficientExtension₂.nulls _ (NormalClosureIntegers K) E, vh⟩ := isPullOf hA hΓ hh
  have a := Submodule.smul_mem _ x ng
  have b := Submodule.smul_mem _ y nh
  obtain ⟨_, n⟩ := add_mem a b
  have i := LocPull.isPoint K
  refine LocPull.eq_of_val nf n ?_
  filter_upwards [vf, vg, vh, val_lin hS hA hg hh x y, Vec.CoefficientExtension₂.val_add i a b, Vec.CoefficientExtension₂.val_smul i ng, Vec.CoefficientExtension₂.val_smul i nh]
    with χ ⟨u, u1, u2⟩ ⟨v, v1, v2⟩ ⟨w, w1, w2⟩ l ad s1 s2 a
  have : u = (algebraMap (NormalClosureIntegers K) ℂ_[p]) x • v + (algebraMap (NormalClosureIntegers K) ℂ_[p]) y • w := by
    ext a; rw [u1, q, l, ← v1, ← w1]; rfl
  rw [Pi.add_apply, ad, Pi.smul_apply, Pi.smul_apply, s1, s2, u2, v2, w2, this, map_add, map_smul, map_smul]; rfl

def Fine (e : ℕ) (g : (Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) : Prop :=
  ∀ n, ‖Vec.mahlerCoefficient (1 : Vec.Two N F → ℂ_[p]) (fun k => (algebraMap (NormalClosureIntegers K) ℂ_[p]) (g k)) n‖ ≤ ((p : ℝ)⁻¹ ^ (e + 1)) ^ n.degree

theorem Fine.small (hg : Fine e g) : MahlerCoeffDivisible F g := fun n => (hg n).trans <| by
  gcongr; exact pow_le_of_le_one (Pow.inv_p_pos p).le (Pow.inv_p_lt p).le e.succ_ne_zero

theorem Fine.exists_eq (hf : Fine e f) (hg : Fine e g) {x : NormalClosureIntegers K} (z : f 0 = x * g 0) :
    ∃ h, MahlerCoeffDivisible F h ∧ f = fun k => x * g k + (p : NormalClosureIntegers K) ^ e * h k := by
  have p0 := Pow.inv_p_pos p
  have p1 := Pow.inv_p_lt p
  have b (n) : ‖Vec.mahlerCoefficient (1 : Vec.Two N F → ℂ_[p]) (fun k => (algebraMap (NormalClosureIntegers K) ℂ_[p]) (f k - x * g k)) n‖ ≤ (p : ℝ)⁻¹ ^ e * (p : ℝ)⁻¹ ^ n.degree := by
    obtain rfl | n0 := eq_or_ne n 0
    · rw [Vec.Smooth.mahler_zero, z, sub_self, map_zero, norm_zero]; positivity
    simp only [show ∀ k, f k - x * g k = 1 * f k + -x * g k from fun k => by ring, RingHom.map_add, RingHom.map_mul, mahler_linear]
    have le (a : NormalClosureIntegers K) : ‖(algebraMap (NormalClosureIntegers K) ℂ_[p]) a‖ ≤ 1 := a.2.2
    refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_mul_le_of_le (le _) (hf n)) (norm_mul_le_of_le (le _) (hg n)))).trans ?_
    rw [one_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one p0.le p1.le (by nlinarith [Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff n).1 n0)])
  have d (k) : (p : NormalClosureIntegers K) ^ e ∣ f k - x * g k := An.Overconvergence.dvd_iff.2 ((Vec.Smooth.bd_of_norm_mahler_le b p0.le p1.le 1).1 k)
  choose h hh using d
  refine ⟨h, fun n => le_of_mul_le_mul_left (le_of_eq_of_le ?_ (b n)) (pow_pos p0 e), funext fun k => by rw [← hh]; ring⟩
  have := mahler_linear (1 : Vec.Two N F → ℂ_[p]) ((p : ℂ_[p]) ^ e) 0 (fun k => (algebraMap (NormalClosureIntegers K) ℂ_[p]) (h k)) 0 n
  simp only [zero_mul, add_zero] at this
  simp only [hh, map_mul, map_pow, map_natCast, this, norm_mul, norm_pow, Pow.norm_p]

theorem pull_cong (hS : S.IsUniv) (hA : IsVecA F S 𝔉 j A) (hΓ : IsUnit Γ) (hf : Fine e f) (hg : Fine e g) {x : NormalClosureIntegers K} (z : f 0 = x * g 0) (a) :
    familyPullback Γ (A f) a - algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) x * familyPullback Γ (A g) a ∈ E.𝕀 (NormalClosureIntegers K) ^ e := by
  obtain ⟨h, hh, q⟩ := hf.exists_eq hg z
  rw [pull_lin hS hA hΓ hf.small hg.small hh q, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, add_sub_cancel_left, map_pow,
    map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (EF.Op.Weak.p_mem (NormalClosureIntegers K) E) e)

end ArtinAllFields.EF.An.SplitVector
