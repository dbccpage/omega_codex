import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.FrobeniusSurjective

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc MumfordTateTateForms.LU MvPolynomial
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
namespace GO
theorem far (x : K) : Far fun v : Plc K => ∀ L : Lcl v, x ∈ L.O := by
  obtain ⟨m, m0, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  filter_upwards [eventually_gt_atTop m.natAbs] with q l v e L
  refine (L.mem x).2 ⟨⟨_, h⟩, m, fun k => v.max.ne_top ((Ideal.eq_top_iff_one _).2 ?_), by simp⟩
  obtain ⟨a, b, c⟩ := (Nat.prime_iff_prime_int.1 v.p.2).irreducible.coprime_iff_not_dvd (n := m) |>.2 fun d =>
    (Nat.le_of_dvd (Int.natAbs_pos.2 m0) (Int.natCast_dvd.1 d)).not_gt (e ▸ l)
  have := congrArg (Int.cast : ℤ → 𝓞 K) c
  push_cast at this
  exact this ▸ add_mem (v.I.mul_mem_left _ v.mem) (v.I.mul_mem_left _ k)
variable {v : Plc K} (L : Lcl v)
theorem int_mem {x : K} (h : IsIntegral ℤ (x : ℂ)) : x ∈ L.O :=
  (L.mem x).2 ⟨⟨x, (isIntegral_algebraMap_iff (B := ℂ)).1 h⟩, 1, (Ideal.ne_top_iff_one _).1 v.max.ne_top, one_mul x⟩
theorem loc : IsLocalRing L.O := .of_isUnit_or_isUnit_one_sub_self fun x => by
  have k : ∀ y : L.O, 1 ≤ ‖L.io (y.1 : K)‖ → IsUnit y := fun y h => .of_mul_eq_one ⟨y.1⁻¹, (L.io_le _).2 (by
    rw [IntermediateField.coe_inv, map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h)⟩ (Subtype.ext (mul_inv_cancel₀ fun e => by simp [e, not_le.2 one_pos] at h))
  have := IsUltrametricDist.norm_add_le_max (L.io (x.1 : K)) (L.io ((1 - x).1 : K))
  rw [← map_add, show ((x.1 : K) : ℂ) + ((1 - x).1 : K) = 1 by simp, map_one, norm_one, le_max_iff] at this
  exact this.imp (k _) (k _)
theorem chr (v : Plc K) : CharP v.k v.p.1 := (CharP.charP_iff_prime_eq_zero v.p.2).2 (by
  rw [← map_natCast v.ρ]; exact Ideal.Quotient.eq_zero_iff_mem.2 v.mem)
include L in
theorem res (x : v.k) : ∃ a : ℤ, x = a := by
  obtain ⟨y, rfl⟩ : ∃ y, v.ρ y = x := Ideal.Quotient.mk_surjective x
  have m : (y : K) ∈ L.O := (L.mem _).2 ⟨y, 1, (Ideal.ne_top_iff_one _).1 v.max.ne_top, by simp⟩
  obtain ⟨a, b, e⟩ := L.int ⟨_, m⟩ 1
  have := congrArg L.ρ e
  have c := chr v
  rw [map_sub, L.ρ_eq, map_mul, pow_one, map_natCast, CharP.cast_eq_zero, zero_mul, map_intCast] at this
  exact ⟨a, sub_eq_zero.1 this⟩
theorem up_inj : Function.Injective (L.up (n := n)) := fun _ _ h => MvPowerSeries.ext fun β => Subtype.ext (congrArg (MvPowerSeries.coeff β) h)
theorem taylorAt_mem_range_of_integral {y : Fin n → K} (hy : ∀ i, y i ∈ L.O) {P : MvPolynomial (Fin n) K} (h : ∀ μ, P.coeff μ ∈ L.O) : pat y P ∈ L.up.range := by
  rw [pat, aeval_def, eval₂_eq]
  have a : ∀ x ∈ L.O, MvPowerSeries.C x ∈ (L.up (n := n)).range := fun x h => ⟨.C ⟨_, h⟩, MvPowerSeries.map_C _ _⟩
  have b : ∀ i, MvPowerSeries.X i ∈ (L.up (n := n)).range := fun i => ⟨.X i, MvPowerSeries.map_X _ _⟩
  exact sum_mem fun μ _ => mul_mem (a _ (h μ)) (prod_mem fun i _ => pow_mem (add_mem (a _ (hy i)) (b i)) _)
theorem constantCoeff_taylorAt₂ (y : Fin n → K) (P : MvPolynomial (Fin n) K) : ((MvPowerSeries.constantCoeff (pat y P) : K) : ℂ) = aeval (fun i => (y i : ℂ)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [algHom_C, algHom_C]; rfl
  | add _ _ a b => rw [map_add, map_add, map_add, ← a, ← b]; rfl
  | mul_X _ i a => rw [map_mul, map_mul, map_mul, ← a]; simp [pat]
theorem bd_int {l} (h : Std Φ K l) : ∃ q : MvPolynomial (Fin n) K, (∀ μ, IsIntegral ℤ (q.coeff μ : ℂ)) ∧ ∀ τ : Φ.T, bd Φ τ = aeval (Φ.y τ) q := by
  obtain ⟨P, e⟩ := pol_range.ge (bd_mem h)
  refine ⟨P.map ((IntegersAwayFrom₂ K 1).subtype.codRestrict K fun x => (mem_localizedIntegers_one_iff.1 x.2).1), fun μ => ?_, fun τ => ?_⟩
  · rw [coeff_map]; exact (mem_localizedIntegers_one_iff.1 (P.coeff μ).2).2
  · rw [← e, polynomialFunction_apply, aeval_def, aeval_def, eval₂_map]; rfl

theorem trm {N} (X : Tow Φ K N) (f) : (∑ σ : X.G, σ.1 f).1 ∈ RegK Φ K := (X.fixed _).1 fun τ m => by
  rw [map_sum]; exact Equiv.sum_comp (Equiv.mulLeft (⟨τ, m⟩ : X.G)) fun σ => σ.1 f
theorem dl {N} (X : Tow Φ K N) : ∃ (k : ℕ) (s : Finset (X.S × X.S)), ∀ σ : X.G, ∑ x ∈ s, x.1 * σ.1 x.2 = if σ = 1 then 2 ^ k else 0 := by
  convert X.exists_dual
include L in
theorem srj {l N} (odd : v.p.1 ≠ 2) (st : Std Φ K l) (X : Tow Φ K N) (z : Φ.T) (hK : Φ.fld z ≤ K) {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] (Λ₀ : X.S →+* Matrix β β v.k)
    (h : ∀ (f : X.S) (q : MvPolynomial _ K), (∀ τ : Φ.T, f.1 τ = aeval (Φ.y τ) q) → ∃ a : v.k, Λ₀ f = a • 1) (r : ℕ) : ∀ f, ∃ f', Λ₀ f = Λ₀ f' ^ v.p.1 ^ r := by
  have ch := chr v
  obtain ⟨k₂, s, hs⟩ := dl X
  have : Finite v.k := .of_surjective (ZMod.castHom dvd_rfl v.k : ZMod v.p.1 → _) fun x => (res L x).elim fun a e => ⟨a, by rw [e, map_intCast]⟩
  have ki := RingHom.kerLift_injective Λ₀
  have := Finite.of_injective _ ki
  have := RingHom.charP _ ki v.p.1
  let π := Ideal.Quotient.mk (RingHom.ker Λ₀)
  obtain ⟨Z, z₁, z₂, z₃⟩ := per v.p.1 (π.comp (Subring.inclusion X.le))
  have sc : ∀ (f : RegK Φ K) (q : MvPolynomial _ K), (∀ τ : Φ.T, f.1 τ = aeval (Φ.y τ) q) → f ∈ Z := fun f q e => z₂ f (ki (by
    obtain ⟨a, e⟩ := h ⟨_, X.le f.2⟩ q e
    obtain ⟨a, rfl⟩ := res L a
    rw [map_pow]
    show Λ₀ ⟨_, X.le f.2⟩ ^ _ = Λ₀ ⟨_, X.le f.2⟩
    rw [e, smul_pow, one_pow, ← frobenius_def, map_intCast]))
  have al := reg_ind st Z (fun x h => sc _ (.C ⟨x, regular_apply_mem_field st z hK h⟩) fun τ => by rw [aeval_C]; rfl) (fun i => sc _ (.X i) fun τ => by rw [aeval_X]; rfl) z₁
  have al' : ∀ t : X.S, t.1 ∈ RegK Φ K → π t ∈ (frobenius _ v.p.1).range := fun t m => z₃ _ (al ⟨t.1, m⟩)
  have on : ∀ f, ∃ f', Λ₀ f = Λ₀ f' ^ v.p.1 := fun f => by
    obtain ⟨w, hw⟩ := v.p.2.odd_of_ne_two odd
    have half : π ((w + 1 : ℕ) * 2) = 1 := by
      rw [show ((w + 1 : ℕ) * 2 : X.S) = (v.p.1 : ℕ) + 1 by rw [hw]; push_cast; ring, map_add, map_natCast, CharP.cast_eq_zero, zero_add, map_one]
    obtain ⟨y, e⟩ := onto v.p.1 π X.G s ((w + 1 : ℕ) ^ k₂) (fun σ => by
      rw [hs]; split_ifs
      exacts [by rw [← mul_pow, map_pow, half, one_pow], by rw [mul_zero, map_zero]]) (fun f => al' _ (trm X f)) f
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨y, (congrArg (RingHom.kerLift Λ₀) e).symm.trans (map_pow _ _ _)⟩
  exact r.rec (fun f => ⟨f, by simp⟩) fun r ih f => let ⟨f₁, e₁⟩ := on f; let ⟨f₂, e₂⟩ := ih f₁; ⟨f₂, by rw [e₁, e₂, pow_succ, pow_mul]⟩
theorem scal {R F k β : Type} [CommRing R] [CommRing F] [CommRing k] [Fintype β] [DecidableEq β] [Nonempty β] {up : R →+* F} (i : Function.Injective up) (χ : R →+* k)
    {t : Matrix β β R} {E : Matrix β β F} (u : IsUnit E) {s : F} (e : t.map up * E = E * s • 1) : ∃ a : k, χ.mapMatrix t = a • 1 := by
  rw [mul_smul_one, ← smul_one_mul] at e
  replace e := u.mul_right_cancel e
  obtain ⟨x⟩ := ‹Nonempty β›
  have : ∀ y y', t y y' = if y = y' then t x x else 0 := fun y y' => i ((congrFun₂ e y y').trans (by
    have : up (t x x) = _ := congrFun₂ e x x
    simp [Matrix.one_apply, apply_ite up, this]))
  exact ⟨χ (t x x), Matrix.ext fun y y' => (congrArg χ (this y y')).trans (by simp [Matrix.one_apply, apply_ite χ])⟩

variable {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {z : Φ.T} {w : ℕ → Ax → PS n K} (𝒥 : Cx.JetsOnAllBranches c z w) (j : ℕ)
open Cx
def M₀ : (c.X j).S →+* Matrix (c.β.ι j) (c.β.ι j) (PS n K) := (𝒥.M j).comp (c.embedIntoCoverHom j)
theorem y_eq (i) : (𝒥.y₀ i : ℂ) = Φ.y z i := by
  have := congrArg MvPowerSeries.constantCoeff ((𝒥.ev_eq 0).2 i)
  rw [𝒥.y_eq] at this
  simpa using this
theorem M_sk {f : TowerFunctionSubring (c.X j)} {q} (h : ∀ τ : Φ.T, f.1 τ = aeval (Φ.y τ) q) : 𝒥.M j (c.iso j (C f)) = pat 𝒥.y₀ q • 1 := by
  have : (𝒥.ev j).toRingHom.comp c.rn = (pat 𝒥.y₀).toRingHom := ringHom_ext (fun r => by
    rw [RingHom.comp_apply, rn_C]; exact ((𝒥.ev j).commutes r).trans ((pat 𝒥.y₀).commutes r).symm) fun i => by
    rw [RingHom.comp_apply, rn_X]; exact (𝒥.y_eq j i).trans (show pat 𝒥.y₀ (.X i) = _ by rw [pat, aeval_X]).symm
  rw [c.iso_pol j h]
  exact (𝒥.M_y j _).trans (congrArg (· • _) (RingHom.congr_fun this q))
theorem M_pol {f : (c.X j).S} {q} (h : ∀ τ : Φ.T, f.1 τ = aeval (Φ.y τ) q) : M₀ 𝒥 j f = pat 𝒥.y₀ q • 1 := M_sk 𝒥 j (f := c.inS j f) h
theorem cc (q) : ((MvPowerSeries.constantCoeff (pat 𝒥.y₀ q) : K) : ℂ) = aeval (Φ.y z) q := by rw [constantCoeff_taylorAt₂, funext (y_eq 𝒥)]
variable (c) in
abbrev rg (f : BaseFunction Φ) (h : f ∈ RegK Φ K) : (c.X j).S := ⟨f, (c.X j).le h⟩
theorem reg (hy : ∀ i, 𝒥.y₀ i ∈ L.O) (hb : ∀ x : K, x = bd Φ z → x⁻¹ ∈ L.O) (t : (c.X j).S) (m : t.1 ∈ RegK Φ K) :
    ∃ r : Fin c.d₀ → PS n L.O, M₀ 𝒥 j t = ∑ i, L.up (r i) • M₀ 𝒥 j (rg c j _ rawAuxFunction_mem_regular ^ (i : ℕ)) := by
  obtain ⟨q, qi, hq⟩ := bd_int c.st
  obtain ⟨r, hr⟩ := taylorAt_mem_range_of_integral L hy fun μ => int_mem L (qi μ)
  have e : ((MvPowerSeries.constantCoeff r).1 : ℂ) = bd Φ z := by rw [hq, ← cc 𝒥, ← hr]; rfl
  obtain ⟨r', ur⟩ := (MvPowerSeries.isUnit_iff_constantCoeff.2 (.of_mul_eq_one ⟨_, hb _ e⟩ (Subtype.ext (mul_inv_cancel₀ fun o =>
    bd_ne c.std.2.1 z (by rw [← e, o]; rfl))))).exists_left_inv
  obtain ⟨C₁, C₂, hbase⟩ := c.base
  obtain ⟨s, hs⟩ := sz_int c.st ((c.X j).int _ t.2)
  obtain ⟨P, hP, sm⟩ := hbase j s t m (hs _ _ _)
  choose ρ hρ using fun i => taylorAt_mem_range_of_integral L hy fun μ => int_mem L ((sm i).2 μ).1
  choose π hπ using c.ex_pol j
  have a : c.inS j (rg c j _ (pol_le (bd_mem c.st)) ^ (s + C₁) * t) = ∑ i, π (P i) * c.inS j (rg c j _ rawAuxFunction_mem_regular ^ (i : ℕ)) :=
    Subtype.ext (funext fun τ => by simpa [hπ] using hP τ)
  have b : M₀ 𝒥 j _ = _ := congrArg (fun f => 𝒥.M j (c.iso j (MvPolynomial.C f))) a
  rw [map_mul, map_pow, M_pol 𝒥 j (f := rg c j _ (pol_le (bd_mem c.st))) hq, smul_pow, one_pow, smul_one_mul, ← hr] at b
  simp only [map_sum, map_mul, M_sk 𝒥 j (hπ _), smul_one_mul, ← hρ] at b
  refine ⟨fun i => r' ^ (s + C₁) * ρ i, ?_⟩
  simp only [map_mul, mul_smul, ← Finset.smul_sum]
  refine .trans ?_ (congrArg (_ • ·) b)
  rw [smul_smul, ← map_pow, ← map_mul, ← mul_pow, ur, one_pow, map_one, one_smul]

set_option maxHeartbeats 800000 in
theorem nonempty_integral_jet_form (odd : v.p.1 ≠ 2) (half : (2⁻¹ : K) ∈ L.O) (hz : z ∈ c.Z) (hy : ∀ i, 𝒥.y₀ i ∈ L.O) (hb : ∀ x : K, x = bd Φ z → x⁻¹ ∈ L.O) : Nonempty (IntegralJetForm 𝒥 j L) := by
  have hK := c.Z_finite_nonempty_le.2.2 z hz
  obtain ⟨k₂, s, hs⟩ := dl (c.X j)
  let T := (RegK Φ K).comap (c.X j).S.subtype
  have fx : ∀ t ∈ T, ∀ σ : (c.X j).G, σ.1 t = t := fun t m σ => ((c.X j).fixed t).2 m _ σ.2
  have tr : ∀ f, ∑ σ : (c.X j).G, σ.1 f ∈ T := trm _
  have nm : ∏ σ : (c.X j).G, σ.1 (c.fr j).h ∈ T := ((c.X j).fixed _).1 fun τ m => by
    rw [map_prod]; exact Equiv.prod_comp (Equiv.mulLeft (⟨τ, m⟩ : (c.X j).G)) fun σ => σ.1 (c.fr j).h
  let d := rg c j _ (pol_le (bd_mem c.st))
  let b := fun σ => d ^ (c.C₀ * c.ν j ^ 2 + c.C₀) * (c.fr j).b σ
  have hu : ∀ x, M₀ 𝒥 j (b (c.eβ j x).1 * rg c j _ rawAuxFunction_mem_regular ^ ((c.eβ j x).2 : ℕ)) *ᵥ 𝒥.u j = Pi.single x 1 := fun x =>
    (congrArg (𝒥.M j · *ᵥ _) (((c.iso_eq j).2 _).2.2 x rfl)).trans (𝒥.M_u j x)
  have di : rg c j _ inv_mem_regularFunctions * d = 1 := Subtype.ext (funext fun τ => inv_mul_cancel₀ (bd_ne c.std.2.1 τ))
  have gen : ∀ f, ∃ t : (c.X j).G → _, (∀ σ, t σ ∈ T) ∧ (c.fr j).h * f = ∑ σ, t σ * b σ := fun f =>
    ⟨fun σ => (c.fr j).co f σ * rg c j _ inv_mem_regularFunctions ^ _, fun σ => mul_mem ((c.fr j).mem f σ) (pow_mem inv_mem_regularFunctions _), ((c.fr j).sum f).trans
      (Finset.sum_congr rfl fun σ _ => by rw [mul_assoc, ← mul_assoc (_ ^ _), ← mul_pow, di, one_pow, one_mul])⟩
  obtain ⟨q, q0, f', hf⟩ := exists_mul_eq_nonvanishing_polynomial c.st (c.X j) z hK (∏ σ : (c.X j).G, σ.1 (c.fr j).h) fun φ o => by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun σ _ => ((tame_at hz j o).1 σ).2
  have un : IsUnit (M₀ 𝒥 j (∏ σ : (c.X j).G, σ.1 (c.fr j).h)) := by
    have := M_pol 𝒥 j (f := _ * f') hf
    rw [map_mul, ← Algebra.algebraMap_eq_smul_one] at this
    exact (((Commute.all _ f').map _).isUnit_mul_iff.1 (this ▸ (unit_of fun e => q0 ((cc 𝒥 q).symm.trans e)).map _)).1
  have rr := reg L 𝒥 j hy hb
  obtain ⟨γ, C, hC⟩ := exists_coordinates_mulVec L.up _ _ T b _ _ hu rr rawAuxFunction_mem_regular nm un (fun f => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), mul_assoc]; exact gen _) (fun x : s => x.1.1)
    (fun x => .mk' (fun f => ∑ σ : (c.X j).G, σ.1 (x.1.2 * f)) fun _ _ => by simp only [mul_add, map_add, Finset.sum_add_distrib])
    (fun x t m f => by simp only [AddMonoidHom.mk'_apply, mul_left_comm _ t, map_mul, fx t m, Finset.mul_sum]) (fun _ _ => tr _)
    (2 ^ k₂) (MvPowerSeries.C ⟨_, half⟩ ^ k₂) (by
      rw [← map_natCast L.up, ← map_mul, Nat.cast_pow, ← mul_pow, ← map_natCast MvPowerSeries.C, ← map_mul,
        show (⟨_, half⟩ * (2 : ℕ) : L.O) = 1 from Subtype.ext (inv_mul_cancel₀ (two_ne_zero (α := K))), map_one, one_pow, map_one]) fun f => by
      rw [nsmul_eq_mul, Nat.cast_pow]
      simp only [AddMonoidHom.mk'_apply, map_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, fun σ => (s.sum_coe_sort _).trans (hs σ), ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl
  obtain ⟨s₁, -, hh⟩ := c.h_eq j
  have := loc L
  obtain ⟨Λ, ω, E, E', B, ⟨e₁, e₂, e₃⟩, e₄, e₅⟩ := lat L.up (up_inj L) _ _ _ γ C (d ^ s₁ * (c.fr j).h) hu (hC · |>.1) (hC · |>.2) fun f => by
    obtain ⟨t, m, e⟩ := gen (d ^ s₁ * f)
    exact intg L.up _ _ T b _ _ hu rr m (e ▸ by ring)
  refine ⟨⟨Λ, ω, E, E', ⟨e₁, e₂, fun f => c.em_eq j f ▸ e₃ f⟩, e₄.trans (congrArg (𝒥.M j) (hh _ rfl)), fun r F hF => ?_⟩⟩
  have ch := chr v
  have : Nonempty (c.β.ι j) := card_pos_iff.1 (Nat.cast_pos.1 (c.β.pos j))
  have : CharP (PS n v.k) v.p.1 := charP_of_injective_algebraMap (MvPowerSeries.C_injective (R := v.k)) _
  have tp : ∀ {R : Type} [CommRing R] (φ : PS n L.O →+* R) x, (∑ i, B.map φ i x • φ.mapMatrix.comp Λ (γ i)) *ᵥ (φ ∘ ω) = Pi.single x 1 := fun φ x => funext fun y => by
    have := congrArg φ (congrFun (e₅ x) y)
    simpa [mulVec, dotProduct, Matrix.sum_apply, Pi.single_apply, apply_ite φ] using this
  obtain ⟨i, a, a'⟩ := frob v.p.1 r _ _ γ _ (tp L.dn) F hF
  refine ⟨i, ?_, a, a'⟩
  let χ := MvPowerSeries.constantCoeff (σ := Fin n) (R := v.k)
  let Λ₀ := (χ.comp L.dn).mapMatrix.comp Λ
  rw [isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det]
  refine unit (v.p.1 ^ r) Λ₀ _ (χ ∘ F ∘ L.dn ∘ ω) γ _ _ (tp _) (funext fun y => (RingHom.map_mulVec χ ..).symm.trans (congrArg χ (congrFun a y)))
    (fun f => ⟨_, (map_mul ..).symm.trans ((congrArg χ.mapMatrix (a' f)).trans (by rw [map_mul, map_pow]; rfl))⟩) ?_
  exact srj L odd c.st _ z hK Λ₀ (fun f q h => scal (up_inj L) _ e₁ ((e₃ f).trans (congrArg _ (M_pol 𝒥 j h)))) r
end GO

theorem integral_jets_holds : JetsAtNodesStatement := fun _ _ _ _ _ => .of_forall fun _ _ n _ Φ K _ _ _ _ _ _ c _ _ _ _ _ z hz => by
  have hK := c.Z_finite_nonempty_le.2.2 z hz
  filter_upwards [GO.far (K := K) (⟨_, regular_apply_mem_field c.st z hK (pol_le (bd_mem c.st))⟩ : K)⁻¹,
    eventually_all.2 fun i => GO.far (K := K) ⟨_, regular_apply_mem_field c.st z hK (pol_le (coordinate_mem_polynomialSubring i))⟩, eventually_ne_atTop 2, GO.far (K := K) 2⁻¹] with q a b odd half v e L w 𝒥 j
  exact GO.nonempty_integral_jet_form L 𝒥 j (e ▸ odd) (half v e L) hz (fun i => (Subtype.ext (GO.y_eq 𝒥 i) : 𝒥.y₀ i = ⟨_, _⟩) ▸ b i v e L) fun x h => (Subtype.ext h : x = ⟨_, _⟩) ▸ a v e L

end TranscendenceDegreeOne.E
