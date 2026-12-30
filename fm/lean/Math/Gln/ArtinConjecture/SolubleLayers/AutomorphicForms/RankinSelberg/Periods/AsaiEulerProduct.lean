import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.EulerProductResidue
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMasses.PairSeriesAtZero
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.InertPlaces
import Gln.Functoriality.SmallRank.LFunctions.Asai.Holomorphy
open NumberField
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per.Asai
open ArtinGalois.PW ArtinGaloisProofs.g1true
open ArtinGalois.Pair (ps)
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

open scoped Pointwise in
theorem fibre_of {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {c : E ≃ₐ[F] E} (ne : c ≠ 1) {v : RamanujanSelberg.Pl F} {w u : RamanujanSelberg.Pl E} (h : w ∈ AutomorphicRepresentationsGL.placesOver₃ E v)
    (mem : ∀ y, y ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom c.toRingEquiv.toRingHom y ∈ w.asIdeal) (w') : w' ∈ AutomorphicRepresentationsGL.placesOver₃ E v ↔ w' = w ∨ w' = u := by
  replace mem (y : 𝓞 E) : y ∈ u.asIdeal ↔ c • y ∈ w.asIdeal := mem y
  constructor
  · intro h'
    have : w.asIdeal.LiesOver v.asIdeal := ⟨(AutomorphicRepresentationsGL.mem_placesOver_iff₃.1 h).symm⟩
    have : w'.asIdeal.LiesOver v.asIdeal := ⟨(AutomorphicRepresentationsGL.mem_placesOver_iff₃.1 h').symm⟩
    obtain ⟨σ, e⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w'.asIdeal w.asIdeal (E ≃ₐ[F] E)
    refine (em (σ = 1)).imp (fun o => ?_) fun o => ?_
    · ext1; rw [← e, o, one_smul]
    obtain rfl := ((Nat.card_eq_two_iff' 1).1 ((IsGalois.card_aut_eq_finrank F E).trans
      (Algebra.IsQuadraticExtension.finrank_eq_two _ _))).unique o ne
    ext y; rw [mem, ← e, Ideal.smul_mem_pointwise_smul_iff]
  rintro (rfl | rfl); · exact h
  rw [AutomorphicRepresentationsGL.mem_placesOver_iff₃] at h ⊢
  rw [← h]; ext y
  rw [Ideal.mem_comap, Ideal.mem_comap, mem, smul_algebraMap]

theorem fibre {v : RamanujanSelberg.Pl (maximalRealSubfield k)} {w} (h : w ∈ AutomorphicRepresentationsGL.placesOver₃ k v) (w') : w' ∈ AutomorphicRepresentationsGL.placesOver₃ k v ↔ w' = w ∨ w' = conjOf w :=
  fibre_of (IsCMField.complexConj_ne_one k) h (fun y => by rw [conjOf_eq, AutomorphicTensorProduct.cv, AutomorphicTensorProduct.mem_below]) w'

theorem ps_tens (a b : Multiset ℂ) (m) : ps (AutomorphicTensorProduct.tens a b) m = ps a m * ps b m := by
  simp [ps, AutomorphicTensorProduct.tens, Multiset.map_bind, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

def term (c : ℕ → ℂ) (x : ℂ) (m : ℕ) : ℂ := c (m + 1) * x ^ (m + 1) / (m + 1)

theorem norm_q {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) (s : ℂ) : ‖(SymplecticTransfer.qv w : ℂ) ^ (-s)‖ = SymplecticTransfer.qv w ^ (-s.re) :=
  Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ w) _

theorem summable_term (c : RamanujanSelberg.Pl k → ℕ → ℂ) (C : ℕ) (h : ∀ w m, ‖c w m‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    Summable fun x : RamanujanSelberg.Pl k × ℕ => term (c x.1) ((SymplecticTransfer.qv x.1 : ℂ) ^ (-s)) x.2 := by
  have s1 : Summable fun w : RamanujanSelberg.Pl k => ‖(SymplecticTransfer.qv w : ℂ) ^ (-s)‖ := by simp only [norm_q]; exact SymplecticTransfer.summable_residueCard_rpow_neg₂ hs
  refine ((s1.mul_of_nonneg summable_geometric_two (fun _ => norm_nonneg _) fun _ => by simp).mul_left (C : ℝ)).of_norm_bounded fun x => ?_
  rw [term, norm_div, norm_mul, norm_pow, ← Nat.cast_succ, Complex.norm_natCast, pow_succ']
  refine (div_le_self (by positivity) (by simp)).trans ?_
  gcongr; · exact h _ _
  have q : (2 : ℝ) ≤ SymplecticTransfer.qv x.1 := Nat.ofNat_le_cast.2 (HeightOneSpectrum.one_lt_absNorm x.1)
  rw [norm_q]; refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs.le)).trans ?_
  rw [Real.rpow_neg_one, one_div]; gcongr

theorem inert_log {U : Multiset ℂ} {x : ℂ} (h : ∀ a ∈ U, ‖a * x‖ < 1) : ((_root_.CMBaseChange.asP U).eval x)⁻¹ =
    .exp (tsum (term (fun m => if Odd m then ps U m else 0) x) + tsum (term (ps U * ps U) (x ^ 2)) / 2) := by
  obtain ⟨ρ, s : HasSum (term (fun m => if Even m then ps U (m / 2) ^ 2 else ps U m) x) ρ, e⟩ := _root_.CMBaseChange.asaiPolynomial_log U x h
  have i := mul_right_injective₀ (two_ne_zero (α := ℕ))
  rw [e, ← s.tsum_eq, ← tsum_even_add_odd (s.summable.comp_injective i) (s.summable.comp_injective ((add_left_injective 1).comp i)),
    ← tsum_div_const]
  congr 2
  · refine (tsum_congr fun m => by simp [term]).trans (i.tsum_eq fun m n => ?_)
    obtain ⟨m, rfl | rfl⟩ := m.even_or_odd'
    exacts [⟨m, rfl⟩, (n (by simp [term, parity_simps])).elim]
  refine tsum_congr fun m => ?_
  simp only [term, show 2 * m + 1 + 1 = 2 * (m + 1) from rfl, even_two_mul, if_true, Nat.mul_div_cancel_left _ two_pos, div_div, Pi.mul_apply]
  push_cast; ring

variable (t : RamanujanSelberg.Pl k → Multiset ℂ)
def c1 (w : RamanujanSelberg.Pl k) (m : ℕ) : ℂ := if conjOf w = w ∧ Odd m then ps (t w) m else 0
def c2 (w : RamanujanSelberg.Pl k) : ℕ → ℂ := ps (t w) * ps (t (conjOf w))
def fac (s : ℂ) (v : RamanujanSelberg.Pl (maximalRealSubfield k)) : ℂ := (_root_.CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ k v) t).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s))

variable {t} (un : ∀ v : RamanujanSelberg.Pl (maximalRealSubfield k), _root_.CMBaseChange.Spl k v ∨ _root_.CMBaseChange.Ine k v) (one : ∀ w, ∀ z ∈ t w, ‖z‖ = 1)
include un one

theorem fac_inv {s : ℂ} (hs : 0 < s.re) (v) : (fac t (2 * s) v)⁻¹ = .exp (∑ w ∈ AutomorphicRepresentationsGL.placesOver₃ k v,
    (tsum (term (c1 t w) ((SymplecticTransfer.qv w : ℂ) ^ (-s))) + tsum (term (c2 t w) ((SymplecticTransfer.qv w : ℂ) ^ (-(2 * s)))) / 2)) := by
  have lt : ‖(SymplecticTransfer.qv v : ℂ) ^ (-(2 * s))‖ < 1 := (norm_q _ _).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (SymplecticTransfer.one_lt_residueCard₇ v) (by simpa))
  obtain ⟨c, q⟩ | ⟨c, q⟩ := un v
  · obtain ⟨w, w', ne, e, as⟩ : ∃ w w', w ≠ w' ∧ AutomorphicRepresentationsGL.placesOver₃ k v = {w, w'} ∧ _root_.CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ k v) t = AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.tens (t w) (t w')) := by
      unfold _root_.CMBaseChange.asaiEulerPolynomial
      split_ifs with h
      · exact ⟨_, _, h.choose_spec.1, by convert h.choose_spec.2, rfl⟩
      obtain ⟨w, w', a, b⟩ := Finset.card_eq_two.1 c
      exact (h ⟨(w, w'), a, by convert b⟩).elim
    have m : w ∈ AutomorphicRepresentationsGL.placesOver₃ k v := by simp [e]
    have m' : w' ∈ AutomorphicRepresentationsGL.placesOver₃ k v := by simp [e]
    obtain ⟨ρ, h : HasSum (term (ps _) _) ρ, r⟩ := _root_.CMBaseChange.eulerPolynomial_log (AutomorphicTensorProduct.tens (t w) (t w')) ((SymplecticTransfer.qv v : ℂ) ^ (-(2 * s))) (by
      simp only [AutomorphicTensorProduct.tens, Multiset.mem_bind, Multiset.mem_map]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rwa [norm_mul, norm_mul, one _ _ ha, one _ _ hb, one_mul, one_mul])
    obtain rfl := ((fibre m _).1 m').resolve_left ne.symm
    have z {w} (n : conjOf w ≠ w) (x) : tsum (term (c1 t w) x) = 0 := by unfold term; simp [c1, n]
    rw [fac, as, r, e, Finset.sum_pair ne, z ne.symm, z (by rwa [conjOf_conjOf]), (q ⟨_, m⟩).1, (q ⟨_, m'⟩).1, c2, c2, conjOf_conjOf,
      mul_comm (ps (t (conjOf w))), zero_add, add_halves, ← h.tsum_eq, funext (ps_tens _ _)]
    rfl
  obtain ⟨w, e⟩ := Finset.card_eq_one.1 c
  have m : w ∈ AutomorphicRepresentationsGL.placesOver₃ k v := by simp [e]
  have cw : conjOf w = w := by simpa [e] using (fibre m _).2 (.inr rfl)
  have x : (SymplecticTransfer.qv v : ℂ) ^ (-(2 * s)) = (SymplecticTransfer.qv w : ℂ) ^ (-s) := by
    rw [(q ⟨_, m⟩).1, ← Real.rpow_two, ← Complex.cpow_mul_ofReal_nonneg (SymplecticTransfer.residueCard_pos₃ v).le]; simp
  rw [fac, e, _root_.CMBaseChange.asaiEulerPolynomial_singleton, inert_log fun a h => by rwa [norm_mul, one _ _ h, one_mul], Finset.sum_singleton, x, ← mul_neg,
    Complex.cpow_ofNat_mul]
  unfold c1 c2; simp only [cw, true_and]

open ArtinGalois.AW.Places in
theorem hasProd_fac {N : ℕ} (card : ∀ w, (t w).card ≤ N) {a : (places k).P → ℂ}
    (h : ∀ p, a p = ps (t (wOf p)) (deg p) / (Real.sqrt (deg p * nm p) : ℂ)) {u : ℂ} (hu : 1 / 2 < u.re) :
    HasProd (fun v => (fac t (2 * (u + 1 / 2)) v)⁻¹)
      (.exp (∑' p, mu p * sh a u p / (Real.sqrt (deg p) : ℂ) + pr (sh a u) (sh a u) / 2)) := by
  have b (p) : sh a u p = ps (t (wOf p)) (deg p) * ((SymplecticTransfer.qv (wOf p) : ℂ) ^ (-(u + 1 / 2))) ^ deg p / (Real.sqrt (deg p) : ℂ) := by
    have q : (nm p : ℂ) ≠ 0 := by rw [absNorm_wOf]; exact Nat.cast_ne_zero.2 (pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 (wOf p).ne_bot))
    rw [show (SymplecticTransfer.qv (wOf p) : ℂ) = ((wOf p).asIdeal.absNorm : ℕ) from rfl, ← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul, ← Nat.cast_pow,
      ← absNorm_wOf, sh, h, neg_add, Complex.cpow_add _ _ q, Complex.cpow_neg _ (1 / 2), Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul,
      Real.sqrt_eq_rpow (nm p), Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast; ring
  have hs : 1 < (u + 1 / 2).re := by norm_num; linarith
  generalize u + 1 / 2 = s at *
  have le (w m) : ‖ps (t w) m‖ ≤ N := (norm_multiset_sum_le _).trans <|
    (Multiset.sum_le_card_nsmul _ 1 (by simp +contextual [one w, Multiset.mem_replicate])).trans (by simpa using card w)
  have s1 := summable_term (c1 t) N (fun w m => by unfold c1; split_ifs <;> simp [le]) hs
  have s2 := summable_term (c2 t) (N * N) (s := 2 * s) (fun w m => by push_cast; exact norm_mul_le_of_le (le _ _) (le _ _)) (by simp; linarith)
  have := (((s1.hasSum.prod_fiberwise fun w => (s1.prod_factor w).hasSum).add
    ((s2.hasSum.prod_fiberwise fun w => (s2.prod_factor w).hasSum).div_const 2)).tsum_fiberwise (·.under (𝓞 (maximalRealSubfield k)))).cexp
  have pn (c : RamanujanSelberg.Pl k → ℕ → ℂ) (s : ℂ) : ∑' x : RamanujanSelberg.Pl k × ℕ, term (c x.1) ((SymplecticTransfer.qv x.1 : ℂ) ^ s) x.2 =
      ∑' p : (places k).P, c (wOf p) (deg p) * ((SymplecticTransfer.qv (wOf p) : ℂ) ^ s) ^ deg p / (Real.sqrt (deg p) : ℂ) ^ 2 := by
    refine ((Equiv.ofBijective _ toPlaceNat_bij).tsum_eq _).symm.trans (tsum_congr fun p => ?_)
    show term (c (wOf p)) ((SymplecticTransfer.qv (wOf p) : ℂ) ^ s) (deg p - 1) = _
    rw [term, ← Nat.cast_add_one, Nat.sub_add_cancel (show 1 ≤ deg p from p.1.2.2.2), ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; rfl
  rw [pn, pn] at this
  refine (congrArg (HasProd _) (congrArg Complex.exp (congrArg₂ (· + · / 2) (tsum_congr fun p => ?_) (tsum_congr fun p => ?_)))).mp
    (this.congr_fun fun v => (fac_inv un one (by linarith) v).trans (congrArg Complex.exp ?_))
  · have : conjOf (wOf p) = wOf p ↔ ¬ (places k).split (pl p) := by
      refine Iff.trans ?_ not_not.symm
      unfold wOf; split_ifs; exacts [by rw [conjOf_conjOf]; exact eq_comm, .rfl]
    simp only [c1, mu, this, b]; split_ifs <;> ring
  · have : wOf (bar p) = conjOf (wOf p) := by
      by_cases s : (places k).split p.1.1
      · rw [show bar p = _ from dif_pos s]; by_cases e : p.1.2.1 = true <;> simp [wOf, e, conjOf_conjOf]
      · rw [show bar p = p from dif_neg s, wOf, if_neg (mt p.2 s)]; exact (not_not.1 s).symm
    rw [b, b, this, ArtinGaloisProofs.SpectralMassNewtonSums.deg_bar, show SymplecticTransfer.qv (conjOf (wOf p)) = SymplecticTransfer.qv (wOf p) from congrArg Nat.cast (absNorm_conjOf _), c2,
      ← mul_neg, Complex.cpow_ofNat_mul, Pi.mul_apply]
    ring
  · have (f : RamanujanSelberg.Pl k → ℂ) : ∑ w ∈ AutomorphicRepresentationsGL.placesOver₃ k v, f w = ∑' w : (fun w : RamanujanSelberg.Pl k => w.under (𝓞 (maximalRealSubfield k))) ⁻¹' {v}, f w :=
      (Finset.tsum_subtype' _ f).symm.trans (tsum_congr_set_coe f (Set.ext fun w =>
        AutomorphicRepresentationsGL.mem_placesOver_iff₃.trans (IsDedekindDomain.HeightOneSpectrum.ext_iff (x := w.under _) (y := v)).symm))
    exact this _

end ArtinSoluble.X.A12.Per.Asai
