import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.Descent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.HondaDisc
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
noncomputable section
namespace ArtinSoluble.L.Op.EllipticFunctions.Ser
open PowerSeries Loc
variable {p : ℕ} [hp : Fact p.Prime] {f g h : ℂ_[p]⟦X⟧}

theorem norm_p (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

theorem norm_p2 : ‖(p : Q2 p)‖ = (p : ℝ)⁻¹ := norm_p (PadicAlgCl p)

theorem inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)

theorem mixed : P.Honda.Mixed p 2 ℂ_[p] := ⟨le_rfl, mod_cast hp.out.ne_zero, (norm_p _).trans_lt inv_lt⟩

theorem e2_mem {W : Subring ℂ_[p]} (cl : IsClosed (W : Set ℂ_[p])) (teich : ∀ a, a ^ p ^ 2 = a → a ∈ W) (s : Bool) {a : Q2 p}
    (ha : ‖a‖ ≤ 1) : e2 s a ∈ W := by
  have (n : ℕ) : ∃ b, e2 s b ∈ W ∧ ‖a - b‖ ≤ (p : ℝ)⁻¹ ^ n := by
    induction n generalizing a with
    | zero => exact ⟨0, by simp, by rwa [sub_zero]⟩
    | succ n ih =>
      obtain ⟨t, e, l⟩ := Q2.exists_digit ha
      obtain ⟨b, m, l⟩ := ih (a := (a - t) / p) (by rw [norm_div, norm_p2]; exact div_le_one_of_le₀ l (by simp))
      refine ⟨t + p * b, by rw [map_add, map_mul, map_natCast]; exact add_mem (teich _ (by rw [← map_pow, e])) (mul_mem (natCast_mem _ _) m), ?_⟩
      have := norm_mul_le_of_le (norm_p2 (p := p)).le l
      rwa [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.out.ne_zero), sub_sub, ← pow_succ'] at this
  refine (Metric.mem_of_closed' (a := a) (cl.preimage (e2 (p := p) s).toLinearMap.continuous_of_finiteDimensional)).2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt (p := p))
  obtain ⟨b, m, l⟩ := this n
  exact ⟨b, m, (dist_eq_norm a b).trans_lt (l.trans_lt hn)⟩

theorem mem_W2 {z : ℂ_[p]} : z ∈ W2 p ↔ ∃ a : Q2 p, ‖a‖ ≤ 1 ∧ e2 true a = z :=
  ⟨fun ⟨a, h, e⟩ => ⟨⟨a, h.1⟩, h.2, e⟩, fun ⟨a, h, e⟩ => ⟨a, ⟨a.2, h⟩, e⟩⟩

theorem coe_mem_W2 {a : PadicAlgCl p} (h : a ∈ Q2 p) (l : ‖(a : ℂ_[p])‖ ≤ 1) : (a : ℂ_[p]) ∈ W2 p := ⟨a, ⟨h, by simpa using l⟩, rfl⟩

theorem teich_mem (a : ℂ_[p]) (e : a ^ p ^ 2 = a) : a ∈ W2 p ∧ a ∈ Witt p := by
  obtain rfl | a0 := eq_or_ne a 0
  · exact ⟨zero_mem _, zero_mem _⟩
  have q := Cartier.one_lt_q (p := p)
  have e : a ^ (p ^ 2 - 1) = 1 := mul_left_cancel₀ a0 (by rw [mul_pow_sub_one (by omega), e, mul_one])
  refine ⟨?_, Subring.le_topologicalClosure _ (Subring.subset_closure ⟨_, fun d => ?_, e⟩)⟩
  · have : NeZero (p ^ 2 - 1) := ⟨by omega⟩
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ 2 - 1)
    obtain ⟨i, -, rfl⟩ := (h.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective).eq_pow_of_pow_eq_one e
    exact (W2 p).pow_mem ⟨ζ, ⟨IntermediateField.subset_adjoin _ _ (h.mem_nthRootsFinset (by omega)),
      (h.isOfFinOrder this.ne).norm_eq_one.le⟩, rfl⟩ i
  · exact hp.out.not_dvd_one ((Nat.dvd_sub_iff_right q.le (dvd_pow_self p two_ne_zero)).1 d)

theorem W2_le_witt : W2 p ≤ Witt p := fun z m => by
  obtain ⟨a, h, rfl⟩ := mem_W2.1 m
  exact e2_mem (Subring.isClosed_topologicalClosure _) (fun a e => (teich_mem a e).2) _ h

theorem e2_mem_W2 (s : Bool) {a : Q2 p} (ha : ‖a‖ ≤ 1) : e2 s a ∈ W2 p :=
  e2_mem ArtinSoluble.C.Rec.IsRingOfIntegersOfClosed.closed (fun a e => (teich_mem a e).1) s ha

theorem SeriesWithCoeffIn.mem_integralSeries_of_coeff_mem (h : f ∈ SeriesWithCoeffIn (W2 p)) : f ∈ IntegralSeries₂ ℂ_[p] := fun n => ArtinSoluble.C.Rec.IsRingOfIntegersOfClosed.le (mem_In.1 h n)

theorem mk_typ_const_eq_C_mul_Lg (c : ℂ_[p]) : .mk (Cartier.typ p fun _ => c) = PowerSeries.C c * HondaQuasiLog₂ p 0 := by
  ext n
  rw [coeff_mk, coeff_C_mul, HondaQuasiLog₂, coeff_mk]
  split_ifs with h
  · conv_lhs => rw [h.choose_spec, zero_add, pow_mul, Cartier.pTypical_pow]
    rfl
  · rw [Cartier.typ_eq_zero_of_not_pow _ (by simpa [pow_mul, eq_comm] using h), mul_zero]

@[simp] theorem constantCoeff_Lg_zero : constantCoeff (HondaQuasiLog₂ p 0) = 0 := by
  simpa [Ser.typ_apply_zero] using congrArg constantCoeff (mk_typ_const_eq_C_mul_Lg (p := p) 1).symm

@[simp] theorem coeff_one_Lg_zero : coeff 1 (HondaQuasiLog₂ p 0) = 1 := by simpa [Cartier.pTypical_one] using congrArg (coeff 1) (mk_typ_const_eq_C_mul_Lg (p := p) 1).symm

theorem exists_map_eq_Lg : ∃ l : (Q2 p)⟦X⟧, PowerSeries.map (e2 (p := p) true).toRingHom l = HondaQuasiLog₂ p 0 := by
  classical
  refine ⟨.mk fun n => if h : ∃ i : ℕ, n = p ^ (0 + 2 * i) then ((p : Q2 p) ^ h.choose)⁻¹ else 0, ?_⟩
  ext n
  rw [coeff_map, HondaQuasiLog₂, coeff_mk, coeff_mk]
  split_ifs <;> simp

theorem map_mem {l : (Q2 p)⟦X⟧} (e : PowerSeries.map (e2 (p := p) true).toRingHom l = f) (h : f ∈ IntegralSeries₂ ℂ_[p]) : f ∈ SeriesWithCoeffIn (W2 p) := by
  subst e; exact mem_In.2 fun n => coe_mem_W2 (coeff n l).2 (h n)

theorem deriv_hondaLog_mem : d⁄dX (HondaQuasiLog₂ p 0) ∈ SeriesWithCoeffIn (W2 p) := by
  obtain ⟨l, e⟩ := exists_map_eq_Lg (p := p)
  exact map_mem (l := d⁄dX l) (by ext; simp [← e, coeff_derivative]) (derivative_hondaLog_bound 0)

theorem val_ev {x : ℂ_[p]} (hx : ‖x‖ < 1) (h : f ∈ Bdd ℂ_[p]) : Val x f (ev f x) := ⟨hx, h, (summable hx h).of_norm.hasSum⟩

theorem Val.ev {x y : ℂ_[p]} (h : Val x f y) : ev f x = y := h.sum.tsum_eq

theorem conv (h : f ∈ Bdd ℂ_[p]) : Conv f := let ⟨_, h⟩ := h; EllipticFunctions.SeriesBoundedBy.conv h

variable (𝔈 : Curve p) (s : Bool)

theorem lev_lt (x : 𝔈.X) : ‖lev 𝔈 s x‖ < 1 := (range_lev 𝔈 s).le ⟨x, rfl⟩

structure IsMul (a : Q2 p) (h : ℂ_[p]⟦X⟧) : Prop where
  mem : h ∈ SeriesWithCoeffIn (W2 p)
  zero : constantCoeff h = 0
  lg : sb h (HondaQuasiLog₂ p 0) = .C (e2 s a) * HondaQuasiLog₂ p 0
  val : ∀ x, Val (lev 𝔈 s x) h (lev 𝔈 s (a • x))

theorem exists_isMul {a : Q2 p} (ha : ‖a‖ ≤ 1) : ∃ h, IsMul 𝔈 s a h := by
  obtain ⟨h, m, h1, law⟩ := exists_law 𝔈 s (f := X) (g := 0) ha X_mem (IntegralSeries₂ ℂ_[p]).zero_mem (by simp) (by simp)
  have val (x) : Val (lev 𝔈 s x) h (lev 𝔈 s (a • x)) := by
    have l := lev_lt 𝔈 s x
    rw [← add_zero (a • x), law x 0 _ l (val_X l).ev.symm (by simp [lev_zero, ev])]
    exact val_ev l (bdd m)
  have h0 : constantCoeff h = 0 := by
    have := (val 0).sum.unique (hasSum_single 0 (by simp +contextual [lev_zero]))
    simpa [lev_zero] using this.symm
  have lg : sb h (HondaQuasiLog₂ p 0) = .C (e2 s a) * HondaQuasiLog₂ p 0 := by
    obtain ⟨G, c, e, v⟩ := (converges_hondaLog 0).exists_comp m h1
    have c' := (converges_hondaLog 0).smul (-e2 s a)
    have : EllipticFunctions.SeriesBoundedBy _ 0 := (c.add c').le_iff.2 fun t ht => by
      obtain ⟨x, rfl⟩ := (range_lev 𝔈 s).ge ht
      rw [ev_add c c' ht, ev_smul, v _ ht, (val x).ev, (lev_spec 𝔈 s _).2, (lev_spec 𝔈 s _).2, 𝔈.q_smul]; simp
    rw [sb_eq_subst₂ h0, ← e h0]
    ext n; simpa [add_neg_eq_zero] using this n
  refine ⟨h, ?_, h0, lg, val⟩
  obtain ⟨l, e⟩ := exists_map_eq_Lg (p := p)
  obtain ⟨b, -, hb⟩ := mem_W2.1 (e2_mem_W2 s ha)
  have l0 : constantCoeff l = 0 := by simpa using congrArg (coeff 0) e
  let _ : Invertible (coeff 1 l) := invertibleOfNonzero fun k => by simpa [k] using congrArg (coeff 1) e
  have inv := map_sub' (e2 (p := p) true).toRingHom l0 (substInv l)
  rw [subst_substInv_left l l0, e, ← sb_eq_subst₂ constantCoeff_Lg_zero, map_X] at inv
  refine map_mem (l := subst (.C b * l : (Q2 p)⟦X⟧) (substInv l)) ?_ m
  rw [map_sub' _ (by simp [l0]), map_mul, map_C, e, ← sb_eq_subst₂ (by simp), show (e2 (p := p) true).toRingHom b = _ from hb, ← lg, ← substitution_substitution, ← inv]
  simp [substitution_X, h0]

variable {𝔈 s} in
theorem IsMul.frob (H : IsMul 𝔈 s p h) : CoeffsBoundedBy₂ ‖(p : ℂ_[p])‖ (h - X ^ p ^ 2) :=
  (conv (bdd (sub_mem (SeriesWithCoeffIn.mem_integralSeries_of_coeff_mem H.mem) (pow_mem X_mem _)))).le_iff.2 fun t ht => by
    obtain ⟨x, rfl⟩ := (range_lev 𝔈 s).ge ht
    rw [((H.val x).sub ((val_X ht).pow _)).ev, Nat.cast_smul_eq_nsmul]
    have a := (lev_spec 𝔈 s x).1
    have b := (lev_spec 𝔈 s (p • x)).1
    rw [← norm_p ℂ_[p]] at a b
    have c := mixed.pow_sub ht.le (by simpa using sub_le ht.le (a.trans mixed.lt.le)) a (Nat.zero_le 2)
    rw [pow_zero, one_mul] at c
    simpa only [𝔈.T_p, sub_sub_sub_cancel_right] using sub_le b (c.trans a)

variable (p) in
def Span : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧ := Algebra.adjoin ℂ_[p] (SeriesWithCoeffIn (W2 p))

theorem span (h : f ∈ SeriesWithCoeffIn (W2 p)) : f ∈ Span p := Algebra.subset_adjoin h

theorem mem_span : f ∈ Span p ↔ f ∈ Submodule.span ℂ_[p] (SeriesWithCoeffIn (W2 p) : Set ℂ_[p]⟦X⟧) :=
  SetLike.ext_iff.1 (Algebra.adjoin_eq_span_of_subset ℂ_[p] fun _ h => Submodule.subset_span ((SeriesWithCoeffIn (W2 p)).toSubmonoid.closure_eq.le h)) f

namespace Span

theorem overW (h : f ∈ Span p) : IsDefinedOverWitt f := Submodule.span_mono (fun _ h n => W2_le_witt (mem_In.1 h n)) (mem_span.1 h)

theorem bdd : Span p ≤ Bdd ℂ_[p] := Algebra.adjoin_le fun _ h => Ser.bdd (SeriesWithCoeffIn.mem_integralSeries_of_coeff_mem h)

theorem sb (hf : f ∈ SeriesWithCoeffIn (W2 p)) (f0 : constantCoeff f = 0) : Span p ≤ (Span p).comap (sb f) :=
  Algebra.adjoin_le fun g h => span (f := Ser.sb f g) (sb_eq_subst₂ f0 g ▸ SeriesWithCoeffIn.subst h hf f0)

theorem aeval (h : f ∈ Span p) (Q : Polynomial ℂ_[p]) : Q.aeval f ∈ Span p :=
  Algebra.adjoin_singleton_le h (Polynomial.aeval_mem_adjoin_singleton _ _)

theorem exists_mul (h : f ∈ SeriesWithCoeffIn (W2 p)) (f0 : constantCoeff f = 1) : ∃ g ∈ Span p, f * g = 1 := by
  obtain ⟨F, rfl⟩ := h
  exact ⟨_, span ⟨invOfUnit F 1, rfl⟩, by rw [← map_mul, mul_invOfUnit F 1 (Subtype.ext f0), map_one]⟩

open Polynomial in
theorem linear (hf : f ∈ SeriesWithCoeffIn (W2 p)) (f0 : PowerSeries.constantCoeff f = 0) {y : PadicAlgCl p} (hy : 1 ≤ ‖y‖) :
    ∃ g ∈ Span p, (f - .C (y : ℂ_[p])) * g = 1 := by
  let M := (minpoly ℚ_[p] y).map (algebraMap ℚ_[p] (PadicAlgCl p))
  have no (z) (hz : ‖z‖ < 1) : M.eval z ≠ 0 := fun e => by
    have : minpoly ℚ_[p] y = minpoly ℚ_[p] z := isConjRoot_of_aeval_eq_zero (Algebra.IsIntegral.isIntegral y) (by simpa [M] using e)
    exact (hz.trans_le hy).ne' (congrArg spectralValue this)
  let N := Polynomial.C (M.eval 0)⁻¹ * M
  have le (i) : ‖N.coeff i‖ ≤ 1 := by
    simpa [N, show M.aeval (.X : (PadicAlgCl p)⟦X⟧) = M from eval₂_C_X_eq_coe] using noRoot no X_mem i
  have m (i) : M.coeff i ∈ Q2 p := by rw [Polynomial.coeff_map]; exact (Q2 p).algebraMap_mem _
  obtain ⟨g, hg, e⟩ := exists_mul (SeriesWithCoeffIn.aeval (P := N.map (algebraMap _ ℂ_[p])) hf fun i => ⟨N.coeff i, ⟨by
    rw [Polynomial.coeff_C_mul, ← coeff_zero_eq_eval_zero]; exact mul_mem (inv_mem (m 0)) (m i), le i⟩, (Polynomial.coeff_map _ _).symm⟩)
    (by rw [const_aeval, f0, eval_zero_map, eval_mul, eval_C, inv_mul_cancel₀ (no 0 (by simp)), map_one])
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 (show N.IsRoot y by simp [N, M])
  refine ⟨_, mul_mem (aeval (span hf) (R.map (algebraMap _ ℂ_[p]))) hg, ?_⟩
  rw [← e, hR, Polynomial.map_mul, map_mul, mul_assoc, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sub, aeval_X, aeval_C]
  rfl

theorem noRoot {ι : ℂ →+* ℂ_[p]} (alg : ∀ z, ∃ y : PadicAlgCl p, y = ι z) (hf : f ∈ SeriesWithCoeffIn (W2 p)) (f0 : constantCoeff f = 0)
    {Q : Polynomial ℂ} (hQ : ∀ z, Q.eval z = 0 → 1 ≤ ‖ι z‖) : ∃ g ∈ Span p, (Q.map ι).aeval f * g = 1 := by
  let S : Submonoid (Polynomial ℂ) := ⟨⟨{Q | ∃ g ∈ Span p, (Q.map ι).aeval f * g = 1}, fun ⟨g, a, b⟩ ⟨h, c, d⟩ =>
    ⟨_, mul_mem a c, by rw [Polynomial.map_mul, map_mul, mul_mul_mul_comm, b, d, mul_one]⟩⟩, 1, one_mem _, by simp⟩
  have Q0 : Q ≠ 0 := fun e => (hQ 0 (by simp [e])).not_gt (by simp)
  show Q ∈ S
  rw [(IsAlgClosed.splits Q).eq_prod_roots]
  refine mul_mem ⟨_, (Span p).algebraMap_mem (ι Q.leadingCoeff)⁻¹, by simp [← map_mul, Q0]⟩ (multiset_prod_mem _ fun P hP => ?_)
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hP
  obtain ⟨y, e⟩ := alg x
  simpa [S, e] using linear hf f0 (y := y) (by simpa [← e] using hQ x (Polynomial.isRoot_of_mem_roots hx))

end Span
end ArtinSoluble.L.Op.EllipticFunctions.Ser
