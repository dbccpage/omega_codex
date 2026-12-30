import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.Reduction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.MultiplicationSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.SeriesRepresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCoverCoordinates
noncomputable section
namespace ArtinSoluble.L.Op.EllipticFunctions.Ser
open PowerSeries WeierstrassTaylor Loc Filter Topology NumberField
variable {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {Λ : PeriodPair} {x f : ℂ → ℂ} {u : ℂ} {c t : ℂ_[p]} {𝔈 : Curve p} {s : Bool}

def ser (ι : ℂ →+* ℂ_[p]) (c : ℂ_[p]) (f : ℂ → ℂ) : ℂ_[p]⟦X⟧ := sb (.C c * HondaQuasiLog₂ p 0) (tay ι f)

theorem ser_scale (α : ℂ) : ser ι c (fun w => f (α * w)) = ser ι (ι α * c) f := by
  simp [ser, tay_scale, rescale_eq_sb, substitution_substitution, substitution_X, mul_assoc]

theorem IsMul.ser {a h} (H : IsMul 𝔈 s a h) : sb h (ser ι c f) = ser ι (e2 s a * c) f := by
  simp [Ser.ser, substitution_substitution, H.lg, mul_assoc, mul_left_comm]

theorem ser_deriv : d⁄dX (ser ι c f) = c • ser ι c (deriv f) * d⁄dX (HondaQuasiLog₂ p 0) := by
  simp [ser, tay_deriv, derivative_sb, smul_eq_C_mul]; ring

variable (ι x c) in
def DiscPointCorresponds (t : ℂ_[p]) (u : ℂ) : Prop := Val t (ser ι c x) (ι (x u)) ∧ Val t (ser ι c (deriv x)) (ι (deriv x u))

variable (ι Λ x c) in
structure Par : Prop where
  existsIsMontgomeryCoord : ∃ κ a, IsMontgomeryCoord Λ x κ a
  alg : ∀ z, ∃ y : PadicAlgCl p, y = ι z
  ne : c ≠ 0
  mem : ser ι c x ∈ SeriesWithCoeffIn (W2 p)
  near : ∀ u, Tor p Λ u → Near ι x u
  tor : ∀ u, Near ι x u → ∀ {n : ℕ}, n ≠ 0 → n * u ∈ Λ.lattice → Tor p Λ u
  uniq : ∀ u, Near ι x u → ∃! t, DiscPointCorresponds ι x c t u

theorem exists_par (𝔈 : Curve p) (odd : p ≠ 2) (cm : Inert p Λ) (alg : ∀ z, ∃ y : PadicAlgCl p, y = ι z) : ∃ x c, Par ι Λ x c := by
  obtain ⟨x, κ, a, h, ha⟩ := exists_isMontgomeryCoord_norm_le_one ι Λ
  obtain ⟨s, J, hs⟩ := h.exists_jac ι
  obtain ⟨π, H⟩ := exists_isMul 𝔈 true (norm_p2.trans_le inv_lt.le)
  obtain ⟨⟨c, c1, hc, m⟩, near⟩ := exists_honda h ha J hs mixed odd cm (W := W2 p) ArtinSoluble.C.Rec.IsRingOfIntegersOfClosed.closed
    (fun a h k => one_div a ▸ ArtinSoluble.C.Rec.IsRingOfIntegersOfClosed.div 1 (one_mem _) a h (by simp [k])) (fun a e => (teich_mem a e).1)
    H.mem H.zero H.frob mk_typ_const_eq_C_mul_Lg (by rw [H.lg, map_natCast (e2 (p := p) true)])
  have κ0 : ι κ ≠ 0 := by simp [h.ne]
  have ex : ser ι (ι κ * c) x = sb (.C c * HondaQuasiLog₂ p 0) (s ^ 2) := by rw [← ser_scale, ser, tay_scale, hs]
  have ey : sb (.C c * HondaQuasiLog₂ p 0) (d⁄dX (s ^ 2)) = ser ι (ι κ * c) (deriv x) * .C (ι κ) := by
    rw [← ser_scale, ser, tay_scale, ← hs]; simp [rescale_eq_sb, derivative_sb, tay_deriv]
  refine ⟨x, ι κ * c, ⟨κ, a, h⟩, alg, mul_ne_zero κ0 (by rintro rfl; simp at c1), by rwa [ex, map_pow], near,
    fun u k => k.tor h ha J hs mixed, fun u k => ?_⟩
  refine (existsUnique_congr fun t => ?_).1 (J.existsUnique (norm_two mixed odd) ha hc (by simpa) k.2 (z := ι (deriv x u) * ι κ)
    (by simpa [map_ofNat, mul_comm κ] using congrArg ι (h.ode u k.1)))
  rw [ey, ← ex]
  refine and_congr_right fun v => ⟨fun w => ?_, (·.mul (val_C v.lt _))⟩
  have := w.mul (val_C v.lt (ι κ)⁻¹)
  rwa [mul_assoc, ← map_mul, mul_assoc, mul_inv_cancel₀ κ0, map_one, mul_one, mul_one] at this

theorem Tor.of_mem (h : u ∈ Λ.lattice) : Tor p Λ u := ⟨0, by simpa⟩

theorem val_zero {g : ℂ_[p]⟦X⟧} (h : g ∈ Span p) : Val 0 g (constantCoeff g) :=
  ⟨by simp, Span.bdd h, by simpa using hasSum_single (f := fun n => coeff n g * 0 ^ n) 0 (by simp +contextual)⟩

namespace Par
variable (H : Par ι Λ x c)
include H

theorem deriv_mem : ser ι c (deriv x) ∈ Span p := by
  obtain ⟨g, hg, e⟩ := Span.exists_mul (deriv_hondaLog_mem (p := p)) (by simp [const_deriv])
  have : d⁄dX (ser ι c x) ∈ SeriesWithCoeffIn (W2 p) := mem_In.2 fun n => by
    rw [coeff_derivative]; exact mul_mem (mem_In.1 H.mem _) (add_mem (natCast_mem _ _) (one_mem _))
  have := (Span p).smul_mem (mul_mem (span this) hg) c⁻¹
  rwa [ser_deriv, mul_assoc, e, mul_one, inv_smul_smul₀ H.ne] at this

theorem at_zero (r : Reg x u) : DiscPointCorresponds ι x c 0 u ↔ u ∈ Λ.lattice := by
  obtain ⟨κ, a, h⟩ := H.existsIsMontgomeryCoord
  have z (u) (m : u ∈ Λ.lattice) : x u = 0 ∧ deriv x u = 0 :=
    have e := (h.zero u (h.reg_mem m)).2 m
    ⟨e, by simpa [e, h.ne] using h.ode u (h.reg_mem m)⟩
  have v : DiscPointCorresponds ι x c 0 0 := by simpa [DiscPointCorresponds, ser] using And.intro (val_zero (span H.mem)) (val_zero H.deriv_mem)
  exact ⟨fun k => by simpa [z 0 (zero_mem _), h.zero u r] using k.1.unique v.1, fun m => by simpa [DiscPointCorresponds, z u m, z 0 (zero_mem _)] using v⟩

theorem val (hf : IsEll Λ f) (an : ∀ u, Near ι x u → AnalyticAt ℂ f u) :
    ser ι c f ∈ Span p ∧ ∀ {t u}, Near ι x u → DiscPointCorresponds ι x c t u → Val t (ser ι c f) (ι (f u)) := by
  obtain ⟨κ, a, h⟩ := H.existsIsMontgomeryCoord
  obtain ⟨A, B, Q, -, root, g⟩ := h.rat f hf
  have no (y) (e : Q.eval y = 0) : 1 ≤ ‖ι y‖ := not_lt.1 fun l => by
    obtain ⟨z, r, n, rfl⟩ := root y e
    exact n (reg (an z ⟨r, l⟩))
  have n0 := H.near 0 (.of_mem (zero_mem _))
  have T := h.tay ι
  have e : ser ι c f * (Q.map ι).aeval (ser ι c x) = (A.map ι).aeval (ser ι c x) + ser ι c (deriv x) * (B.map ι).aeval (ser ι c x) := by
    simp only [ser, Polynomial.aeval_algHom_apply, ← map_mul, ← map_add]
    exact congrArg _ ((((Tay.mk (an 0 n0) rfl).mul (T.poly Q)).iff ((T.poly A).add ((Tay.mk T.an.deriv rfl).mul (T.poly B)))).2 (g 0))
  obtain ⟨w, hw, inv⟩ := Span.noRoot H.alg H.mem (by simp [ser, h.zero 0 n0.1]) no
  have m := mul_mem (add_mem (Span.aeval (span H.mem) (A.map ι)) (mul_mem H.deriv_mem (Span.aeval (span H.mem) (B.map ι)))) hw
  rw [← e, mul_assoc, inv, mul_one] at m
  refine ⟨m, fun {t u} k ⟨a, b⟩ => ?_⟩
  obtain ⟨y, v⟩ := exists_val a.lt (Span.bdd m)
  have e := (v.mul (a.aeval _)).unique ((a.aeval _).add (b.mul (a.aeval _))) e
  have ax := h.an u k.1
  have g := tendsto_nhds_unique_of_eventuallyEq ((WeierstrassTaylor.lim (an u k).continuousAt).mul (lim_eval ax Q))
    ((lim_eval ax A).add ((WeierstrassTaylor.lim ax.deriv.continuousAt).mul (lim_eval ax B))) (g u)
  simp only [Polynomial.eval_map_apply] at e
  rw [← map_mul, ← map_add, ← g, map_mul] at e
  exact mul_right_cancel₀ ((map_ne_zero ι).2 fun q => (no _ q).not_gt k.2) e ▸ v

end Par

variable {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}

theorem exists_den (y : k) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ (n * y) := by
  obtain ⟨n, h, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).2 (Algebra.IsAlgebraic.isAlgebraic y)).exists_integral_multiple
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> exact ⟨n, by simpa using h, by simpa using i⟩

def IsRing (σ : k →+* ℂ) (Λ : PeriodPair) : Prop := ∀ z, z ∈ Λ.lattice ↔ ∃ y, IsIntegral ℤ y ∧ σ y = z

theorem IsRing.mem {σ : k →+* ℂ} (h : IsRing σ Λ) {y : k} : σ y ∈ Λ.lattice ↔ IsIntegral ℤ y := by simp [h _, σ.injective.eq_iff]

theorem IsRing.tor {σ : k →+* ℂ} (h : IsRing σ Λ) {y : k} : Tor p Λ (σ y) ↔ ∃ n : ℕ, IsIntegral ℤ ((p : k) ^ n * y) := by
  simp [← h.mem, Tor]

theorem IsRing.mul {σ : k →+* ℂ} (h : IsRing σ Λ) {y : k} (i : IsIntegral ℤ y) (l) (m : l ∈ Λ.lattice) : σ y * l ∈ Λ.lattice := by
  obtain ⟨z, j, rfl⟩ := (h l).1 m
  exact map_mul σ y z ▸ h.mem.2 (i.mul j)

theorem exists_isRing (hk : Module.finrank ℚ k = 2) {σ : k →+* ℂ} (hσ : ¬ ComplexEmbedding.IsReal σ) : ∃ Λ, IsRing σ Λ := by
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 k) ((RingOfIntegers.rank k).trans hk)
  have key {y} (i : IsIntegral ℤ y) : ∃ m n : ℤ, m * σ (b 0) + n * σ (b 1) = σ y := by
    obtain ⟨y, rfl⟩ : ∃ z : 𝓞 k, (z : k) = y := ⟨⟨y, i⟩, rfl⟩
    refine ⟨b.repr y 0, b.repr y 1, ?_⟩
    conv_rhs => rw [← b.sum_repr y, Fin.sum_univ_two]
    simp
  suffices h : LinearIndependent ℝ ![σ (b 0), σ (b 1)] from ⟨⟨_, _, h⟩, fun z =>
    PeriodPair.mem_lattice.trans ⟨fun ⟨m, n, e⟩ => ⟨_, (m * b 0 + n * b 1 : 𝓞 k).isIntegral_coe, by simpa⟩, fun ⟨y, i, e⟩ => e ▸ key i⟩⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun z _ => ?_) (by simp)
  have mem (y) : σ y ∈ Submodule.span ℝ (Set.range ![σ (b 0), σ (b 1)]) := by
    obtain ⟨d, h, i⟩ := exists_den y
    obtain ⟨m, n, e⟩ := key i
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨![m / d, n / d], by simp [div_mul_eq_mul_div, ← add_div, e, h]⟩
  obtain ⟨y, hy⟩ : ∃ y, (σ y).im ≠ 0 := by simpa [ComplexEmbedding.isReal_iff, RingHom.ext_iff, Complex.conj_eq_iff_im] using hσ
  rw [show z = z.re • σ 1 + (z.im / (σ y).im) • (σ y - (σ y).re • σ 1) by simp [Complex.ext_iff, hy]]
  exact add_mem (Submodule.smul_mem _ _ (mem 1)) (Submodule.smul_mem _ _ (sub_mem (mem y) (Submodule.smul_mem _ _ (mem 1))))

theorem exists_nonresidue (Q : Quad p k 𝔈) : ∃ (α : k) (D : ℤ), α ^ 2 = D ∧ ¬ IsSquare (D : ZMod p) := by
  have odd : ringChar (ZMod p) ≠ 2 := by have := Q.seven_le; rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨d, hd⟩ := ZMod.intCast_surjective.exists.1 (FiniteField.exists_nonsquare odd)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (d : PadicAlgCl p) two_pos
  have y1 : ‖y‖ ≤ 1 := by simpa [← hy] using IsUltrametricDist.norm_intCast_le_one (PadicAlgCl p) d
  obtain ⟨z, hz⟩ := Q.dense.exists_dist_lt ⟨y, unramifiedQuadratic_eq_adjoin hy hd ▸ IntermediateField.mem_adjoin_simple_self _ y⟩ one_pos
  have hz : ‖y - (Q.e z).1‖ < 1 := dist_eq_norm y _ ▸ hz
  have z1 : ‖(Q.e z).1‖ ≤ 1 := by simpa using sub_le y1 hz.le
  obtain ⟨n, hn, i⟩ := (norm_e_le_iff Q z).1 z1
  obtain ⟨t, N, e⟩ : ∃ t N : ℤ, (n * z) ^ 2 - t * (n * z) + N = 0 := by
    obtain ⟨w, hw⟩ : ∃ w : 𝓞 k, (w : k) = n * z := ⟨⟨_, i⟩, rfl⟩
    let b := Module.finBasisOfFinrankEq ℤ (𝓞 k) ((RingOfIntegers.rank k).trans Q.rank)
    have := (Algebra.leftMulMatrix b w).aeval_self_charpoly
    rw [Polynomial.aeval_algHom_apply, map_eq_zero_iff _ (Algebra.leftMulMatrix_injective b), Matrix.charpoly_fin_two] at this
    exact ⟨_, _, by simpa [← hw] using congrArg (algebraMap _ k) this⟩
  refine ⟨2 * (n * z) - t, t ^ 2 - 4 * N, by push_cast; linear_combination 4 * e, fun ⟨r, hr⟩ => hd ?_⟩
  let F := IsLocalRing.ResidueField (O (PadicAlgCl p))
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((residue_O _).2 ((norm_p (PadicAlgCl p)).trans_lt inv_lt))
  obtain ⟨v, a, b⟩ : ∃ v : F, v ^ 2 = d ∧ (n * v) ^ 2 - t * (n * v) + N = 0 := by
    lift y to O (PadicAlgCl p) using y1
    obtain ⟨w, hw⟩ : ∃ w : O (PadicAlgCl p), w.1 = Q.e z := ⟨⟨_, z1⟩, rfl⟩
    have a : y ^ 2 = d := Subtype.ext hy
    have b : (n * w) ^ 2 - t * (n * w) + N = 0 := (O (PadicAlgCl p)).subtype_injective (by
      simpa [hw] using congrArg (fun y => (Q.e y).1) e)
    have c := (residue_O (y - w)).2 (show ‖y.1 - w.1‖ < 1 by rwa [hw])
    rw [map_sub, sub_eq_zero] at c
    exact ⟨IsLocalRing.residue _ w, by simpa [c] using congrArg (IsLocalRing.residue _) a, by simpa using congrArg (IsLocalRing.residue _) b⟩
  obtain ⟨j⟩ : Nonempty (ZMod p →+* F) := ⟨ZMod.castHom dvd_rfl F⟩
  obtain ⟨r, e⟩ : ∃ r, 2 * n * v - t = j r := by
    have := congrArg j hr
    simp [map_ofNat] at this
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 (show (2 * n * v - t) ^ 2 = j r ^ 2 by linear_combination 4 * b + this)).elim
      (⟨r, ·⟩) fun e => ⟨-r, by simpa⟩
  obtain ⟨w, rfl⟩ : ∃ w, j w = v := ⟨(r + t) / (2 * n), by
    rw [map_div₀, div_eq_iff ((map_ne_zero j).2 (mul_ne_zero (Ring.two_ne_zero odd) (mt (ZMod.natCast_eq_zero_iff n p).1 hn)))]
    simp [← e, map_ofNat, mul_comm]⟩
  exact ⟨w, j.injective (by simp [← a, sq])⟩

theorem exists_cluster (𝔈 : Curve p) (s : Bool) {B : ℕ → Q2 p} (hB : ∀ n, ‖B n‖ ≤ 1) :
    ∃ b : Q2 p, ‖b‖ ≤ 1 ∧ ∀ y n, ∃ N ≥ n, tor 𝔈 s (y * b) = tor 𝔈 s (y * B N) := by
  have := FiniteDimensional.proper ℚ_[p] (Q2 p)
  obtain ⟨b, hb, φ, m, t⟩ := (isCompact_closedBall (0 : Q2 p) 1).tendsto_subseq fun n => mem_closedBall_zero_iff.2 (hB n)
  refine ⟨b, mem_closedBall_zero_iff.1 hb, fun y n => ?_⟩
  obtain ⟨N, hN, l⟩ := ((eventually_ge_atTop n).and (Metric.tendsto_nhds.1 (t.const_mul y) 1 one_pos)).exists
  rw [dist_eq_norm', Function.comp_apply] at l
  exact ⟨φ N, hN.trans m.le_apply, (lev_eq_iff 𝔈 s _ _).2 ⟨_, l.le, by rw [← add_smul, add_sub_cancel]⟩⟩

namespace Par
variable (H : Par Q.ι Λ x c) (R : IsRing (Q.emb s) Λ)
include H R

theorem near_iff {y : k} : Near Q.ι x (Q.emb s y) ↔ ∃ n : ℕ, IsIntegral ℤ ((p : k) ^ n * y) := by
  obtain ⟨n, h, i⟩ := exists_den y
  exact .trans ⟨fun k => H.tor _ k h (by simpa using R.mem.2 i), H.near _⟩ R.tor

theorem smul {α : k} (i : IsIntegral ℤ α) {ξ : 𝔈.X} (n : Near Q.ι x u) (v : DiscPointCorresponds Q.ι x c (lev 𝔈 s ξ) u) :
    DiscPointCorresponds Q.ι x c (lev 𝔈 s (Q.e α • ξ)) (Q.emb s α * u) := by
  obtain ⟨κ, a, h⟩ := H.existsIsMontgomeryCoord
  obtain rfl | a0 := eq_or_ne α 0
  · simp [lev_zero, H.at_zero (h.reg_mem (zero_mem _))]
  have a0 : Q.emb s α ≠ 0 := by simpa
  have an (z) (n : Near Q.ι x z) : AnalyticAt ℂ x (Q.emb s α * z) := h.an _ <| by
    refine (em _).elim (fun m => ?_) h.reg_two
    obtain ⟨y, -, e⟩ := (R _).1 m
    obtain ⟨y, rfl⟩ : ∃ y, Q.emb s y = z := ⟨y / 2 / α, by simp [e, map_ofNat, a0]⟩
    rw [← map_mul]
    exact ((H.near_iff R).2 (((H.near_iff R).1 n).imp fun n j => by rw [mul_left_comm]; exact i.mul j)).1
  obtain ⟨g, G⟩ := exists_isMul 𝔈 s ((norm_e_le_iff Q α).2 ⟨1, hp.out.not_dvd_one, by simpa⟩)
  have key {f} (e : IsEll Λ f) (m : ser Q.ι c f ∈ Span p) (an : ∀ z, Near Q.ι x z → AnalyticAt ℂ f (Q.emb s α * z)) :
      Val (lev 𝔈 s (Q.e α • ξ)) (ser Q.ι c f) (Q.ι (f (Q.emb s α * u))) := by
    obtain ⟨y, w⟩ := exists_val (lev_lt 𝔈 s (Q.e α • ξ)) (Span.bdd m)
    rwa [((H.val (e.scale a0 (R.mul i)) fun z n => analyticAt_comp_const_mul (an z n)).2 n v).unique ((G.val ξ).sb (SeriesWithCoeffIn.mem_integralSeries_of_coeff_mem G.mem) G.zero w)
      (by rw [G.ser, ser_scale, ι_emb])]
  exact ⟨key h.ell (span H.mem) an, key h.ell.deriv H.deriv_mem fun z n => (an z n).deriv⟩

theorem exists_gen : ∃ b : Q2 p, b ≠ 0 ∧ ‖b‖ ≤ 1 ∧
    ∀ (y : k) (n : ℕ), IsIntegral ℤ ((p : k) ^ n * y) → DiscPointCorresponds Q.ι x c (EllipticFunctions.tor 𝔈 s (Q.e y * b)) (Q.emb s y) := by
  have p0 := hp.out.ne_zero
  have near {y n} (i) := (H.near_iff R (y := y)).2 ⟨n, i⟩
  have step (n : ℕ) : ∃ b : Q2 p, ‖b‖ ≤ 1 ∧ ∀ y, IsIntegral ℤ ((p : k) ^ n * y) → DiscPointCorresponds Q.ι x c (EllipticFunctions.tor 𝔈 s (Q.e y * b)) (Q.emb s y) := by
    have m := near (n := n) (y := ((p : k) ^ n)⁻¹) (by simp [p0, isIntegral_one])
    obtain ⟨t, v, -⟩ := H.uniq _ m
    obtain ⟨ξ, rfl⟩ := (range_lev 𝔈 s).ge v.1.lt
    have w (y) (i : IsIntegral ℤ ((p : k) ^ n * y)) : DiscPointCorresponds Q.ι x c (lev 𝔈 s (Q.e y • Q.e (p ^ n) • ξ)) (Q.emb s y) := by
      have := H.smul R i m v
      rwa [← map_mul, mul_comm _ y, mul_inv_cancel_right₀ (by simp [p0]), map_mul, mul_smul] at this
    have i : IsIntegral ℤ ((p : k) ^ n * 1) := by simpa using isIntegral_algebraMap (A := k) (x := (p : ℤ) ^ n)
    obtain ⟨b, hb, e⟩ := (lev_eq_iff 𝔈 s _ 0).1
      (((H.uniq _ (near i)).unique (w 1 i) ((H.at_zero (near i).1).2 (R.mem.2 isIntegral_one))).trans (lev_zero 𝔈 s).symm)
    rw [map_one, one_smul, zero_add] at e
    exact ⟨b, hb, fun y i => by rw [EllipticFunctions.tor, mul_smul, ← e]; exact w y i⟩
  choose B hB v using step
  obtain ⟨b, hb, cl⟩ := exists_cluster 𝔈 s hB
  have all (y : k) (n : ℕ) (i : IsIntegral ℤ ((p : k) ^ n * y)) : DiscPointCorresponds Q.ι x c (EllipticFunctions.tor 𝔈 s (Q.e y * b)) (Q.emb s y) := by
    obtain ⟨N, hN, e⟩ := cl (Q.e y) n
    rw [e]
    refine v N y ?_
    rw [← pow_sub_mul_pow _ hN, mul_assoc]
    simpa using i.nsmul (p ^ (N - n))
  refine ⟨b, fun e => ?_, hb, all⟩
  have i : IsIntegral ℤ ((p : k) ^ 1 * (p : k)⁻¹) := by simp [p0, isIntegral_one]
  have := all _ _ i
  rw [e, mul_zero, EllipticFunctions.tor, zero_smul, lev_zero, H.at_zero (near i).1, R.mem] at this
  have := (norm_e_le_iff Q (p : k)⁻¹).2 ⟨1, hp.out.not_dvd_one, by simpa⟩
  rw [map_inv₀, map_natCast, norm_inv, norm_p2, inv_inv] at this
  exact this.not_gt (mod_cast hp.out.one_lt)

end Par

theorem norm_natCast_eq_one_of_not_dvd₅ {m : ℕ} (h : ¬ p ∣ m) : ‖(m : Q2 p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (Q2 p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]; exact h

theorem ι_alg (Q : Quad p k 𝔈) (z) : ∃ y : PadicAlgCl p, y = Q.ι z := ⟨Q.j z, rfl⟩

end ArtinSoluble.L.Op.EllipticFunctions.Ser
