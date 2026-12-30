import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.IndicatorZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.LaurentPolynomials

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.Arcs (Mv ft zl ordAt muAt intAt)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem bd {α} {w : G k n → ℂ} (h : Arcs.InClass α w) (g : G k n) (e : ℤ) : Bd fun x : AdicGeneralLinear v n => w (g * finitePlaceEmbedding v (x ^ e)) := by
  obtain ⟨⟨S, ⟨hc, ⟨C, hC⟩, -⟩, -⟩, -⟩ := h
  exact ⟨hc.comp (continuous_const.mul (RamanujanBound.Cusp.continuous_matrixAt.comp (continuous_zpow e))), C, fun _ => hC _⟩

theorem Bd.comp {F : AdicGeneralLinear v n → ℂ} (h : Bd F) {τ : AdicGeneralLinear v n → AdicGeneralLinear v n} (hτ : Continuous τ) : Bd fun x => F (τ x) := ⟨h.1.comp hτ, h.2.imp fun _ a _ => a _⟩

theorem fix {w : G k n → ℂ} (h : Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v n) w) (g : G k n) :
    (∀ x ∈ iwahoriSet₅ v n, w (g * finitePlaceEmbedding v (x ^ (1 : ℤ))) = w (g * finitePlaceEmbedding v (1 ^ (1 : ℤ)))) ∧ ∀ x ∈ iwahoriSet₅ v n, w (g * finitePlaceEmbedding v (x ^ (-1 : ℤ))) = w (g * finitePlaceEmbedding v (1 ^ (-1 : ℤ))) :=
  ⟨fun x hx => by simpa using h x hx g, fun x hx => by simpa using h _ (stab_inv hx) g⟩

theorem scalarUnit_commute_adic (z : (v.adicCompletion k)ˣ) (x : AdicGeneralLinear v n) : blockScalarDiagonal n z * x = x * blockScalarDiagonal n z := by
  ext a b; simp [blockScalarDiagonal, mul_comm]

theorem stein (H : Arcs.St_haar k) (hn : 0 < n) (I : IwahoriCosetRules v n) {α} {φ : G k n → ℂ} (hφ : Arcs.InClass α φ) (hI : Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v n) φ)
    (he : ∀ i, eP v (finitePlaceEmbedding v) i φ = 0) {P} (hP : P ∈ piI v n 1) {X : ℂ} (hX : Small n v X) (g : G k n) :
    zl 1 (one v (HereditaryOrderPowerBound 0)) X φ g + (-1) ^ n * (wt X P * zl 1 (one v (HereditaryOrderPowerBound 0)) X φ (g * finitePlaceEmbedding v P)) = (muAt n v).real (iwahoriSet₅ v n) * φ g ∧
    zl (-1) (one v (HereditaryOrderPowerBound 0)) X φ g + (-1) ^ n * (wt X P * zl (-1) (one v (HereditaryOrderPowerBound 0)) X φ (g * (finitePlaceEmbedding v P)⁻¹)) = (muAt n v).real (iwahoriSet₅ v n) * φ g := by
  have h1 := ends H hn I hX (bd hφ g 1) (fix hI g).1 fun J a b => by
    obtain ⟨i, hi⟩ := right (v := v) a b
    obtain ⟨s, κ, hs, hκ, h⟩ := reps I i
    refine kill H hn hX hs (fun C => (bd hφ g 1).comp (continuous_mul_const (κ C))) (fun C hC => ?_) fun x => by simpa [mul_assoc] using h φ (he i) (g * finitePlaceEmbedding v x)
    rw [shiftR H hX.1 (hi _ (hκ C hC)) (hi _ (stab_inv (hκ C hC))), wt_one (hκ C hC).1, one_mul]
  have h2 := ends H hn I hX (bd hφ g (-1)) (fix hI g).2 fun J a b => by
    obtain ⟨i, hi⟩ := left (v := v) a b
    obtain ⟨s, κ, hs, hκ, h⟩ := reps I i
    refine kill H hn hX hs (fun C => (bd hφ g (-1)).comp (continuous_const_mul (κ C)⁻¹)) (fun C hC => ?_) fun x => by simpa [mul_assoc] using h φ (he i) (g * finitePlaceEmbedding v x⁻¹)
    rw [shiftL H hX.1 (hi _ (stab_inv (hκ C hC))) (hi _ (hκ C hC)), wt_one (stab_inv (hκ C hC)).1, one_mul]
  rw [(shift H I hX.1 hP).1] at h1
  rw [(shift H I hX.1 hP).2] at h2
  simpa [localZeta_indicator_eq H, mul_assoc] using And.intro h1 h2

end SignLemmas
open SignLemmas GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.Arcs (Mv ft zl yl muAt)

theorem s_sign (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : IwahoriCosetRulesAllPlaces k → Arcs.St_haar k → Arcs.St_class k → St_sign k := by
  intro Hi H _ v n hn α β g φ hs L hφ h0 hz hI he
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have I := Hi v (m + 1) (by omega)
  have pos : 0 < m + 1 := by omega
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, Unif v ϖ := by
    obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective k (WithZero.exp (-1 : ℤ))
    exact ⟨Units.mk0 x fun a => WithZero.exp_ne_zero (by rw [← hx, a, map_zero]), hx⟩
  obtain ⟨P, hP, hPn⟩ := I.ex ϖ hϖ
  obtain ⟨c, hc, hft⟩ := fourierTransform_indicator_iwahoriOrder (n := m + 1) hs
  obtain ⟨c₀, δ, hc₀, hg⟩ := L.shape
  have pw : ∀ i : ℕ, P ^ i ∈ piI v (m + 1) i := fun i => by
    induction i with
    | zero => simpa [I.zero] using I.one
    | succ i ih => simpa [pow_succ] using I.mul _ _ _ ih _ hP
  set s : ℝ := (q v)⁻¹ ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) with hs'
  have s0 : (s : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos (inv_pos.2 q0) _).ne'
  have q0' : (q v : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  have ζ0 := mul_ne_zero (mul_ne_zero hc₀ hc) (pow_ne_zero m (div_ne_zero q0' s0))
  have vol : ((muAt (m + 1) v).real (iwahoriSet₅ v (m + 1)) : ℂ) ≠ 0 := by
    have := (H.haar (m + 1) v).1
    have t := I.zero ▸ I.top 0
    exact_mod_cast (ENNReal.toReal_pos (t.2.measure_ne_zero _ ⟨1, I.one⟩) t.1.measure_lt_top.ne).ne'
  have per : ∀ w : G k (m + 1) → ℂ, (∀ z x, w (x * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z)) = w x) → ∀ e X x,
      zl e (one v (HereditaryOrderPowerBound 0)) X w (x * finitePlaceEmbedding v P ^ (m + 1)) = zl e (one v (HereditaryOrderPowerBound 0)) X w x := fun w hw e X x => by
    simp only [localZeta_indicator_eq H, ← map_pow, hPn, mul_assoc, ← map_mul, scalarUnit_commute_adic]
    simp only [map_mul, ← mul_assoc, hw]
  have := wrap (finitePlaceEmbedding v P) pos (C := {w | Arcs.InClass α w ∧ (∀ z x, w (x * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z)) = w x) ∧ Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v (m + 1)) w})
    (L := fun w X => yl β (one v (HereditaryOrderPowerBound 0)) X w) (T := fun w X => zl 1 (one v (HereditaryOrderPowerBound 0)) X w) (T' := fun w X => zl (-1) (one v (HereditaryOrderPowerBound 0)) X w)
    (c := c₀ * c * (q v / s) ^ m) (z := -(-1) ^ (m + 1) * s) (e := δ + m) (q0 (v := v)) L.roots.2 ζ0 vol (mul_ne_zero (by simp) s0)
    (fun w hw x => ⟨by rw [← map_pow, hPn, hw.2.1], fun X => ⟨per w hw.2.1 .., per w hw.2.1 ..⟩⟩) (fun w _ => ⟨_, fun X => rfl⟩)
    (fun w hw => (small (n := m + 1) (v := v)).mono fun X hX => (Classical.epsilon_spec ((L.poly _ w (step _) hw.1).imp fun _ a => a.1) X hX.1 hX.2).symm)
    (fun w hw => ?_) (fun w hw x => ?_) ⟨hφ, hz, hI⟩ h0 ((small (n := m + 1) (v := v)).mono fun X hX x => ?_)
  · refine ⟨_, ζ0, fun w a b c P' hP' x => .trans ?_ (this w ⟨a, b, c⟩ x)⟩
    have := I.mul _ _ _ (I.inv _ _ hP) _ hP'
    rw [neg_add_cancel, I.zero] at this
    rw [← c _ this (x * finitePlaceEmbedding v P), mul_assoc, ← map_mul, mul_inv_cancel_left]
  · filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop (q v ^ (m + 1))] with X hX x
    have X0 : X ≠ 0 := norm_pos_iff.1 ((pow_pos q0 _).trans_le hX)
    have e1 : zl (-1) (ft (one v (HereditaryOrderPowerBound 0))) (q v * X)⁻¹ w x = c * zl (-1) (one v (HereditaryOrderPowerBound (-m))) (q v * X)⁻¹ w x := by
      simp only [hft, zl, H.int, ← integral_const_mul, mul_assoc]; simp
    have e2 := per w hw.2.1 (-1) (q v * X)⁻¹ (x * (finitePlaceEmbedding v P)⁻¹)
    rw [localZeta_indicator_eq H, (shift H I (inv_ne_zero (mul_ne_zero q0' X0)) (I.inv _ _ (pw m))).2, wt_eq (I.inv _ _ (pw m)).1] at e1
    rw [L.equation _ w X (step _) hw.1 hX, hg X X0, ← e2, localZeta_indicator_eq H]
    refine (congrArg (_ * ·) e1).trans ?_
    simp only [← hs', pow_succ', mul_assoc, inv_mul_cancel_left, _root_.zpow_neg, _root_.zpow_one, _root_.zpow_natCast, _root_.mul_inv_rev, inv_inv, map_mul, map_pow, zpow_add₀ X0, ← inv_pow]
    change _ * (_ * (Arcs.pol _ (X⁻¹ * (q v : ℂ)⁻¹) * _)) = _
    ring
  · simpa [localZeta_indicator_eq H] using And.intro (lim H pos I (bd hw.1 x 1) (fix hw.2.2 x).1) (lim H pos I (bd hw.1 x (-1)) (fix hw.2.2 x).2)
  · have := stein H pos I hφ hI he hP hX x
    rw [wt_eq hP.1, _root_.zpow_one] at this
    exact ⟨by linear_combination this.1, by linear_combination this.2⟩

end GeneralLinearForms.JacquetLanglandsSteinberg
