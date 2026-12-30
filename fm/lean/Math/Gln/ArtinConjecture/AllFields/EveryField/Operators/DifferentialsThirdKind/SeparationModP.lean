import Gln.ArtinConjecture.AllFields.EveryField.Operators.DifferentialsThirdKind.ResidueField
import Gln.ArtinConjecture.AllFields.EveryField.Operators.DifferentialsThirdKind.MontgomeryModel
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.DifferentialsThirdKind
open PowerSeries Filter Topology PeriodPair ArtinSoluble.L.Loc ArtinSoluble.L.Op ArtinSoluble.L.Op.WeierstrassTaylor ArtinSoluble.L.Op.EllipticFunctions ArtinSoluble.L.Op.EllipticFunctions.Ser
open ArtinSoluble.C.Rec (Pole M)
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈) {s : Bool} {Ω : ℂ_[p]} {Λ : PeriodPair} {x : ℂ → ℂ} {κ a : ℂ}

structure IsPt (b : k) : Prop where
  le : ‖Q.e b‖ ≤ 1
  even : ∀ n : ℕ, Odd n → ¬ IsIntegral ℤ (n * b)

theorem exists_div (h3 : ¬ p ∣ 3) {b b' : k} (h : IsPt Q b) (h' : IsPt Q b') {e : ℕ} (tor : IsIntegral ℤ (3 ^ e * (b - b'))) (n : ℕ) :
    ∃ φ : k → ℤ, Good ⟨3, 3, dvd_rfl, h3⟩ (∅ : Set (Submodule k k)) φ ∧ ∀ l, (φ (p ^ n * l) * EllipticFunctions.ball n 0 (Q.e (p ^ n * l)) : ℂ) =
      (if IsIntegral ℤ (l - b) then 1 else 0) - if IsIntegral ℤ (l - b') then 1 else 0 := by
  obtain ⟨O, lat, mO⟩ : ∃ O : AddSubgroup k, IsLattice O ∧ ∀ x, x ∈ O ↔ IsIntegral ℤ x := ⟨_, Kron.isLattice_OK, fun _ => .rfl⟩
  have odd := hp.out.odd_of_ne_two (by have := Q.seven_le; omega)
  let ψ (b l : k) : ℤ := if l - p ^ n * b ∈ away p O then 1 else 0
  have per (a) (m : a ∈ away p O) (b l) : ψ b (l + a) = ψ b l := if_congr (by rw [add_sub_right_comm, add_mem_cancel_right m]) rfl rfl
  have miss {b} (h : IsPt Q b) {a} : a ∈ away 3 O → ψ b a = 0 := fun ⟨i, m⟩ => if_neg fun ⟨j, m'⟩ =>
    h.even (3 ^ i * p ^ (j + n)) (.mul (.pow (by decide)) odd.pow) ((mO _).1 (by convert sub_mem (nsmul_mem m (p ^ j)) (nsmul_mem m' (3 ^ i)) using 1; simp; ring))
  have cut {b} (h : IsPt Q b) (l) : (ψ b (p ^ n * l) * EllipticFunctions.ball n 0 (Q.e (p ^ n * l)) : ℂ) = if IsIntegral ℤ (l - b) then 1 else 0 := by
    have : IsIntegral ℤ (l - b) ↔ ‖Q.e l‖ ≤ 1 ∧ p ^ n * l - p ^ n * b ∈ away p O := by
      refine ⟨fun i => ⟨by simpa using Ser.add_le (Kron.norm_int Q i) h.le, 0, by convert nsmul_mem ((mO _).2 i) (p ^ n) using 1; simp; ring⟩, fun ⟨le, i, m⟩ => ?_⟩
      obtain ⟨d, nd, m'⟩ := (Kron.norm_le_iff Q (l - b)).1 (by rw [map_sub, sub_eq_add_neg]; exact Ser.add_le le ((norm_neg _).trans_le h.le))
      obtain ⟨u, v, e⟩ := ((hp.out.coprime_iff_not_dvd.2 nd).pow_left (i + n)).isCoprime
      have e := congrArg (Int.cast : ℤ → k) e
      rw [← mO] at m' ⊢
      convert add_mem (zsmul_mem m u) (zsmul_mem m' v) using 1
      simp at e ⊢; linear_combination (b - l) * e
    rw [map_mul, show (EllipticFunctions.ball n 0 _ : ℂ) = _ from Deuring₂.ball_scale Q n 0 (Q.e l)]
    simp only [this, EllipticFunctions.ball, sub_zero, pow_zero, ite_and, ψ]; split_ifs <;> simp
  have mu : 3 ^ e • (p ^ n * (b - b')) ∈ away p O := ⟨0, by convert nsmul_mem ((mO _).2 tor) (p ^ n) using 1; simp; ring⟩
  refine ⟨fun l => ψ b l - ψ b' l, ⟨⟨?_, O, lat, fun a m l => by simp only [per a m]⟩, ⟨O, lat, fun u z a m => by simp [(Submodule.mem_bot k).1 z, miss h m, miss h' m]⟩, by simp,
    fun T le _ => ⟨e, 1, fun _ => p ^ n * (b - b'), fun _ => ⟨by simp [Set.subset_empty_iff.1 le], fun l => by simp only [per _ mu]⟩, fun l => ?_⟩⟩,
    fun l => by rw [Int.cast_sub, sub_mul, cut h, cut h']⟩
  · refine ⟨O ⊔ .closure {b, b'}, ⟨lat.fg.sup ⟨{b, b'}, by simp⟩, fun x => (lat.full x).imp fun _ => .imp_right AddSubgroup.mem_sup_left⟩, fun l => not_imp_comm.1 fun no => ?_⟩
    have (c) (mc : c ∈ ({b, b'} : Set k)) : ψ c l = 0 := if_neg fun ⟨i, m⟩ => no ⟨i,
      AddSubgroup.mem_sup.2 ⟨_, m, _, nsmul_mem (AddSubgroup.subset_closure mc) (p ^ (i + n)), by simp; ring⟩⟩
    simp [this]
  · have sh (i : ℕ) : ψ b' (l + i • (p ^ n * (b - b'))) = ψ b (l + (i + 1) • (p ^ n * (b - b'))) := if_congr (iff_of_eq (congrArg _ (by simp; ring))) rfl rfl
    have := Finset.sum_range_sub' (fun i => ψ b (l + i • (p ^ n * (b - b')))) (3 ^ e)
    rw [per _ mu, zero_smul, add_zero, sub_self, Finset.sum_range, ← (Equiv.funUnique (Fin 1) _).sum_comp] at this
    simp only [Fin.sum_univ_one, sh]; exact this

variable {Q} {μ : (k → ℤ) → Pole p Unit → ℂ_[p]}

theorem exists_series (E : Q.IsEis s Ω μ) (R : Ser.IsRing (Q.emb s) Λ) (h3 : ¬ p ∣ 3) {b b' : k} (h : IsPt Q b) (h' : IsPt Q b') {e : ℕ} (tor : IsIntegral ℤ (3 ^ e * (b - b')))
    (n : ℕ) : ∃ φ : k → ℤ, Good ⟨3, 3, dvd_rfl, h3⟩ (∅ : Set (Submodule k k)) φ ∧ ∃ w ∈ IntegralSeries₂ ℂ_[p],
    (∀ (α : Pole p Unit) (i : ℕ), α.e () = i • (Tr.dg p s n).e () → ‖coeff i (X * w * d⁄dX (HondaQuasiLog₂ p 0)) - μ φ α‖ < 1) ∧ ∀ r, jet 𝔈 s w (r + 2) 0 =
      𝔈.per s s * Ω⁻¹ ^ (r + 3) * Q.ι ((r + 2).factorial * (Λ.sumInvPow (-Q.emb s b) (r + 3) - Λ.sumInvPow (-Q.emb s b') (r + 3))) := by
  obtain ⟨φ, good, cut⟩ := exists_div Q h3 h h' tor n
  obtain ⟨L, nm, eμ⟩ := Tr.exists_form (μ := μ φ) fun α => ArtinSoluble.Z.wittSubring_le_integers (E.witt φ α)
  obtain ⟨g, le, res⟩ := Tr.exists_res 𝔈 s nm n
  refine ⟨φ, good, 𝔈.per s s • g, fun i => ?_, fun α i e => ?_, fun r => ?_⟩
  · simpa using (le_div_iff₀' (norm_pos_iff.2 (𝔈.per_ne_zero s s))).1 (le i)
  · rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, ← res.apply_symbol_pow_eq_coeff, eμ, ← map_sub]
    grw [nm.2, (Tr.level 𝔈 s n).pow (N := 0) (one_dvd _) e, one_mul, pow_one]
    exact (mixed (p := p)).3
  have cs (b) := CMCurveConjugates.hasSum_coset (Q.emb s).toAddMonoidHom (Q.emb s).injective (L := Λ) (fun l => ((R l).1 l.2).imp fun _ => And.right) b (r := r + 3) (by omega) 1
  have p0 := hp.out.ne_zero
  have sum : HasSum (fun l => φ l * EllipticFunctions.ball n 0 (Q.e l) / Q.emb s l ^ (r + 3))
      ((Λ.sumInvPow (-Q.emb s b) (r + 3) - Λ.sumInvPow (-Q.emb s b') (r + 3)) / (p ^ n) ^ (r + 3)) := by
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, R.mem, zero_sub, map_neg, Int.cast_one, one_mul] at cs
    refine (Equiv.mulLeft₀ ((p : k) ^ n) (by simp [p0])).hasSum_iff.1 ((((cs b).sub (cs b')).div_const _).congr_fun fun l => ?_)
    simp only [Function.comp_apply, Equiv.mulLeft₀_apply, cut]
    rw [map_mul, map_pow, map_natCast]; push_cast; ring
  have bl : Q.ι ∘ EllipticFunctions.ball n (0 : Q2 p) = EllipticFunctions.ball n 0 := by ext; simp [EllipticFunctions.ball]
  have cc := bl ▸ Tr.isCc_ball (p := p) n 0
  rw [Kron.j_smul, res.jet (Ser.conv ⟨_, le⟩), mul_zero, ← Tr.pair_eq, ← eμ, ← bl, E.val φ good.thetaAdmissible_of_good _ (cc.1.desc _ _ Q.ι.injective)
    ((hasCompactSupport_comp_left (map_eq_zero Q.ι)).1 cc.2), Quad.val1, Deuring₂.eisensteinKronecker_zero_eq_tsum _ sum.summable, sum.tsum_eq]
  have : (p : ℂ_[p]) ≠ 0 := mod_cast p0
  simp [Quad.per, pow_mul]; field_simp

theorem const_of_jets {f g : ℂ_[p]⟦X⟧} (hf : f ∈ IntegralSeries₂ ℂ_[p]) (hg : g ∈ IntegralSeries₂ ℂ_[p]) (h : ∀ r, jet 𝔈 s f (r + 2) 0 = jet 𝔈 s g (r + 2) 0) : ∃ e, f = g + C e := by
  obtain ⟨δ, m, rfl⟩ : ∃ δ ∈ IntegralSeries₂ ℂ_[p], g + δ = f := ⟨_, sub_mem hf hg, by ring⟩
  simp only [Kron.j_add (Ser.conv ⟨_, hg⟩) (Ser.conv ⟨_, m⟩), add_eq_left] at h
  obtain ⟨a, b, e⟩ : ∃ a b, δ = sb (C (𝔈.per s s * 1) * HondaQuasiLog₂ p 0) (C a + C b * X) := ⟨jet 𝔈 s δ 0 0, jet 𝔈 s δ 1 0, Kron.eq_of_jets (𝔈 := 𝔈) (s := s) fun r => by
    rw [jet_subst_period_mul_log]; rcases r with _ | _ | r <;> simp [h]⟩
  obtain ⟨b, rfl⟩ : ∃ b, δ = C a + C b * HondaQuasiLog₂ p 0 := ⟨b * 𝔈.per s s, by simpa [substitution_X, mul_assoc] using e⟩
  have : b = 0 := by_contra fun ne => by
    obtain ⟨i, lt⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 ne) (mixed (p := p)).3
    have := m (p ^ (2 * i))
    rw [map_add, coeff_C_mul, Tr.coeff_hondaLog, coeff_C, if_neg (NeZero.ne _), zero_add, ← div_eq_mul_inv, norm_div, div_le_one (norm_pos_iff.2 (NeZero.ne _)), norm_pow] at this
    exact lt.not_ge this
  exact ⟨a, by simp [this]⟩

theorem norm_x {ι : ℂ →+* ℂ_[p]} (h3 : ¬ p ∣ 3) (h : IsMontgomeryCoord Λ x κ a) (ha : ‖ι a‖ ≤ 1) {u} (m : u ∈ away 3 Λ.lattice.toAddSubgroup) :
    Reg x u ∧ ‖ι (x u)‖ ≤ 1 ∧ ‖ι (yy x κ u)‖ ≤ 1 ∧ (‖ι (x u)‖ < 1 → u ∈ Λ.lattice) := by
  obtain ⟨σ, J, hs⟩ := h.exists_jac ι
  have key {u} : u ∈ away 3 Λ.lattice.toAddSubgroup → Reg x u ∧ (‖ι (x u)‖ < 1 → u ∈ Λ.lattice) ∧ ¬ Half Λ u := fun ⟨n, m⟩ => by
    rw [nsmul_eq_mul] at m
    have o : Odd (3 ^ n) := .pow (by decide)
    exact ⟨h.reg_odd o m, fun l => Ser.Near.mem h ha J hs mixed ⟨h.reg_odd o m, l⟩ (mt hp.out.dvd_of_dvd_pow h3) m, (half_odd · o m)⟩
  obtain ⟨r, nr, nh⟩ := key m
  obtain ⟨r₂, nr₂, -⟩ := key (add_mem m m)
  have sq := congr(ι $(yCoord_sq h r))
  have dup := congr(ι $(addition h r r r₂))
  simp only [num, map_add, map_mul, map_pow, map_one, map_sub, map_ofNat] at sq dup
  have cubic {v : ℂ_[p]} (l : ‖v‖ ≤ 1) : ‖v * (1 + ι a * v + v ^ 2)‖ ≤ ‖v‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Ser.add_le (Ser.add_le norm_one.le (by grw [norm_mul, ha, l, one_mul])) (by grw [norm_pow, l, one_pow]))
  have le : ‖ι (x u)‖ ≤ 1 := not_lt.1 fun lt => by
    have ne := norm_pos_iff.1 (one_pos.trans lt)
    refine nh ⟨fun m => ne (by rw [(h.zero u r).2 m, map_zero]), two_mul u ▸ nr₂ ?_⟩
    generalize ι (x u) = ξ at *
    have l : ‖ξ⁻¹‖ < 1 := norm_inv ξ ▸ inv_lt_one_of_one_lt₀ lt
    have l₂ : ‖ξ⁻¹ ^ 2‖ < ‖(-1 : ℂ_[p])‖ := by rw [norm_pow, norm_neg, norm_one]; exact pow_lt_one₀ (norm_nonneg _) l two_ne_zero
    have e : (ξ⁻¹ ^ 2 + -1) ^ 2 * ι (x (u + u)) = (4 : ℕ) * (ξ⁻¹ * (1 + ι a * ξ⁻¹ + ξ⁻¹ ^ 2)) := by
      generalize ι (x (u + u)) = z at dup
      push_cast; field_simp; linear_combination 2 * sq - dup
    have e := congrArg norm e
    rw [norm_mul, norm_pow, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l₂.ne, max_eq_right l₂.le, norm_neg, norm_one, one_pow, one_mul, norm_mul] at e
    grw [e, cubic l.le, IsUltrametricDist.norm_natCast_le_one, one_mul]; exact l
  exact ⟨r, le, (sq_le_one_iff₀ (norm_nonneg _)).1 (by rw [← norm_pow, sq]; exact (cubic le).trans le), nr⟩

theorem exists_residue (K : Type) [NormedField K] [IsUltrametricDist K] : ∃ (O F : Type) (_ : CommRing O) (_ : Field F) (i : O →+* K) (ρ : O →+* F),
    Function.Injective i ∧ (∀ {z}, ‖z‖ ≤ 1 → ∃ y, i y = z) ∧ (∀ {y}, ρ y = 0 ↔ ‖i y‖ < 1) ∧ ∀ {y}, ‖i y‖ = 1 → IsUnit y := by
  let v := NormedField.valuation (K := K)
  have key {y} : IsLocalRing.residue v.valuationSubring y = 0 ↔ ‖y.1‖ < 1 := (IsLocalRing.residue_eq_zero_iff y).trans (Valuation.mem_maximalIdeal_iff _ v)
  exact ⟨_, _, _, _, v.valuationSubring.subtype, _, Subtype.val_injective, fun h => ⟨⟨_, h⟩, rfl⟩, key,
    fun e => (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun z => (key.1 z).ne e⟩

set_option maxHeartbeats 500000 in
theorem separate (P : IsParam Q s Ω) (E : Q.IsEis s Ω μ) (h3 : ¬ p ∣ 3) (T : Finset (Pole p Unit)) (t : Pole p Unit → ℂ_[p]) (t1 : ∀ α, ‖t α‖ ≤ 1) {α} (mα : α ∈ T)
    (un : ¬ ‖t α‖ < 1) : ∃ φ : k → ℤ, Good ⟨3, 3, dvd_rfl, h3⟩ (∅ : Set (Submodule k k)) φ ∧ 1 ≤ ‖∑ α ∈ T, t α * μ φ α‖ := by
  by_contra! small
  obtain ⟨Λ, R⟩ := exists_isRing Q.rank (σ := Q.emb s) (by cases s; exacts [mt NumberField.ComplexEmbedding.isReal_conjugate_iff.1 Q.imag, Q.imag])
  obtain ⟨x, κ, a, ⟨ω, half, ex⟩, h, ha⟩ := exists_mont' Q.ι Λ
  obtain ⟨σ, J, hs⟩ := h.exists_jac Q.ι
  obtain ⟨c1, int⟩ := integral P R h ha J hs
  obtain ⟨O, F, _, _, i, ρ, inj, lift, ker, unit⟩ := exists_residue ℂ_[p]
  have lifts {f} (m : f ∈ IntegralSeries₂ ℂ_[p]) : ∃ g : O⟦X⟧, g.map i = f := ⟨.mk fun n => (lift (m n)).choose, PowerSeries.ext fun n => by simpa using (lift (m n)).choose_spec⟩
  obtain ⟨a', ea⟩ := lift ha
  obtain ⟨c, ec⟩ := lift c1.le
  obtain ⟨S, eS⟩ := lifts int
  obtain ⟨L, eL⟩ := lifts (SeriesWithCoeffIn.mem_integralSeries_of_coeff_mem deriv_hondaLog_mem)
  have p0 : (p : F) = 0 := by rw [← map_natCast ρ, ker, map_natCast]; exact (mixed (p := p)).3
  have := (CharP.charP_iff_prime_eq_zero hp.out).2 p0
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt two_pos (by have := Q.seven_le; omega)
  have L1 : L.map ρ = 1 := by
    rw [← sub_eq_zero, ← map_one (PowerSeries.map ρ), ← map_sub]; ext n
    have := derivative_hondaLog_bound (p := p) (0 + 2) n
    rw [Lg_add_two_eq_smul_sub, Derivation.map_smul, map_smul, norm_smul, pow_zero, pow_one, Derivation.map_sub, derivative_X, Ser.norm_p, pow_two] at this
    rw [coeff_map, map_zero, ker, ← coeff_map, map_sub (PowerSeries.map i), eL, map_one]
    exact (le_of_mul_le_mul_left this (by simp [hp.out.pos])).trans_lt Ser.inv_lt
  have nx (u : away 3 Λ.lattice.toAddSubgroup) := norm_x h3 h ha u.2
  choose ξ eξ using fun u => lift (nx u).2.1
  choose η eη using fun u => lift (nx u).2.2.1
  choose t' et using fun α => lift (t1 α)
  have cv (u) : η u ^ 2 = ξ u * (1 + a' * ξ u + ξ u ^ 2) := inj (by simpa [eξ, eη, ea] using congr(Q.ι $(yCoord_sq h (nx u).1)))
  obtain ⟨u, eu⟩ : ∃ u : ℕ → away 3 Λ.lattice.toAddSubgroup, ∀ m, (u m).1 = 3⁻¹ ^ (m + 1) :=
    ⟨fun m => ⟨3⁻¹ ^ (m + 1), m + 1, by simpa using R.mem.2 isIntegral_one⟩, fun _ => rfl⟩
  have fl : Flow (Q.ι a) (σ ^ 2) (σ * d⁄dX σ) := ⟨by rw [mul_pow, J.sq]; ring, by simp, by simp [J.second]; linear_combination J.sq⟩
  choose G hG dG using fun m => (fl.add (flow Q.ι h (nx (u m)).1) (by simp [J.zero]) (const_germ ..) (const_germ ..)).2
  obtain ⟨n, hn⟩ := (T.eventually_all.2 fun α _ => (Tr.idx_spec s α 0).and ((Tr.tendsto_idx s α).eventually_gt_atTop 1)).exists
  obtain ⟨τ, eτ⟩ : ∃ τ : F⟦X⟧ →ₗ[F] F, ∀ g, τ g = ∑ α ∈ T, ρ (t' α) * coeff (Tr.idx s α n) (X * g) :=
    ⟨∑ α ∈ T, ρ (t' α) • coeff (Tr.idx s α n) ∘ₗ LinearMap.mulLeft F X, by simp⟩
  have two : (2 : F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p 2).1 h2
  suffices z : ∀ g, τ g = 0 by
    have z := z (X ^ (Tr.idx s α n - 1))
    rw [eτ, ← pow_succ', Nat.sub_add_cancel (hn α mα).2.le, Finset.sum_eq_single_of_mem α mα fun β m ne => ?_] at z
    · exact un (by simpa [ker, et] using z)
    · rw [coeff_X_pow, if_neg fun e => ne (ArtinSoluble.C.Rec.Pole.ext (funext fun () => by rw [(hn β m).1.2, (hn α mα).1.2, e])), mul_zero]
  refine jets_mod i inj ρ (p - 1) (by simp [Nat.cast_pred hp.out.pos]) two (a := a') (unit (ec ▸ c1)) (ea ▸ J) eS (by rw [← ec]; simp [eL])
    (isUnit_iff_constantCoeff.2 (unit (by rw [show i (constantCoeff L) = 1 from congr(constantCoeff $eL).trans Tr.dLg_zero, norm_one]))) L1 (fun m => cv (u m))
    (fun sm m m' e => ?_) (G := G) (by simpa only [eξ, eη] using hG) (N := T.sup (Tr.idx s · n) + 1)
    (fun g d => (eτ g).trans (Finset.sum_eq_zero fun α m => by rw [X_pow_dvd_iff.1 (d.mul_left _) _ (Nat.lt_succ_of_le (T.le_sup (f := (Tr.idx s · n)) m)), mul_zero]))
    ((eτ 1).trans (Finset.sum_eq_zero fun α m => by simp [coeff_X, (hn α m).2.ne'])) fun m ⟨g, eg⟩ => ?_
  · have z {v} (q : ℚ) (z : ρ (ξ v) = 0) (e : v.1 = q) (l : |q| < 1) : q = 0 := by
      have := (nx v).2.2.2 (eξ v ▸ ker.1 z)
      rw [e, ← map_ratCast (Q.emb s), R.mem] at this
      obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (A := ℚ) (B := k)).1 this)
      rw [eq_intCast] at l; simp [Int.abs_lt_one_iff.1 (mod_cast l : |n| < 1)]
    have b (m : ℕ) : 0 < (3⁻¹ : ℚ) ^ (m + 1) ∧ (3⁻¹ : ℚ) ^ (m + 1) ≤ 3⁻¹ := ⟨by positivity, pow_le_of_le_one (by norm_num) (by norm_num) m.succ_ne_zero⟩
    obtain e | e := eq_or_neg (x := fun u => ρ (ξ u)) (y := fun u => ρ (η u)) two sm (fun u => by simpa using congr(ρ $(cv u))) (fun z u => by
      have : num a' (ξ z) (η z) (ξ u) (η u) = (1 - ξ u * ξ z) ^ 2 * ξ (z + u) :=
        inj (by simpa [num, eξ, eη, ea, map_ofNat] using congr(Q.ι $(addition h (nx z).1 (nx u).1 (nx (z + u)).1)))
      simpa [num, map_ofNat] using congr(ρ $this)) (u := u m') (congrArg ρ (inj (by simp [eξ, h.even]))) (.trans (congrArg ρ (inj (by simp [eη, yy_neg_eq_neg h]))) (map_neg ρ _)) e
    · linarith only [b m, b m', z (3⁻¹ ^ (m + 1) + 3⁻¹ ^ (m' + 1)) e (by simp [eu]) (abs_lt.2 (by constructor <;> linarith only [b m, b m']))]
    · exact Nat.succ_injective (pow_right_injective₀ (by norm_num) (by norm_num)
        (sub_eq_zero.1 (z (3⁻¹ ^ (m + 1) - 3⁻¹ ^ (m' + 1)) e (by simp [eu, sub_eq_add_neg]) (abs_lt.2 (by constructor <;> linarith only [b m, b m'])))))
  obtain ⟨y, iy, ey⟩ := (R _).1 half.two
  have off (m : ℕ) {n : ℕ} (o : Odd n) : (n : ℂ) * ((u m).1 + ω) ∉ Λ.lattice := fun mem => half_odd half (o.mul ((by decide : Odd 3).pow (n := m + 1))) <| by
    convert sub_mem (nsmul_mem mem (3 ^ (m + 1))) (nsmul_mem (R.mem.2 isIntegral_one) n) using 1
    simp [eu]; field_simp; ring
  have eb (m) : -Q.emb s (-(3⁻¹ ^ (m + 1) + y / 2)) = u m + ω := by simp [eu, ey, map_ofNat]
  have pt (m : ℕ) : IsPt Q (-(3⁻¹ ^ (m + 1) + y / 2)) := ⟨(Kron.norm_le_iff Q _).2 ⟨2 * 3 ^ (m + 1), hp.out.not_dvd_mul h2 (mt hp.out.dvd_of_dvd_pow h3), by
    refine (congrArg (IsIntegral ℤ) ?_).mp ((isIntegral_one.nsmul 2).add (iy.nsmul (3 ^ (m + 1)))).neg; simp; field_simp⟩, fun n o i => off m o (by
    rw [← eb, mul_neg, ← map_natCast (Q.emb s), ← map_mul]; exact neg_mem (R.mem.2 i))⟩
  obtain ⟨φ, good, w, iw, co, jt⟩ := exists_series E R h3 (pt m) (pt 0) (e := m + 1) (by
    refine (congrArg (IsIntegral ℤ) ?_).mp (((isIntegral_one (R := ℤ) (B := k)).nsmul (3 ^ m)).sub isIntegral_one); simp; field_simp; ring) n
  obtain ⟨w, rfl⟩ := lifts iw
  have le (y) : ‖i y‖ ≤ 1 := not_lt.1 fun lt => by
    have l : ‖(i y)⁻¹‖ < 1 := norm_inv (i y) ▸ inv_lt_one_of_one_lt₀ lt
    obtain ⟨z, e⟩ := lift l.le
    simpa [ker.2 (e ▸ l)] using congrArg ρ (inj (by simp [e, norm_pos_iff.1 (one_pos.trans lt)]) : z * y = 1)
  obtain ⟨e, he⟩ := const_of_jets (𝔈 := 𝔈) (s := s) (g := (C c * g).map i) iw (fun _ => le _) fun r => by
    have dx (m) : iteratedDeriv (r + 1) x (u m) = κ ^ 2 * ((r + 2).factorial * Λ.sumInvPow (u m + ω) (r + 3)) := by
      have := Λ.iteratedDeriv_weierstrassPExcept_self (u m + ω) (n := r + 1)
      rw [Λ.weierstrassPExcept_of_notMem _ (by simpa using off m odd_one), if_neg r.succ_ne_zero] at this
      simp only [ex, iteratedDeriv_const_mul_field, sub_eq_neg_add, iteratedDeriv_const_add r.succ_pos, iteratedDeriv_comp_add_const]
      exact congrArg _ this
    have cg (m) := eq_div_of_mul_eq (Nat.cast_add_one_ne_zero _) ((coeff_derivative _ _).symm.trans congr(coeff (r + 1) $(dG m)))
    have κ0 : Q.ι κ ≠ 0 := by simp [h.ne]
    have Ω0 := P.ne
    have r0 := Nat.cast_add_one_ne_zero (R := ℂ_[p]) (r + 1)
    have f0 : ((r + 1).factorial : ℂ_[p]) ≠ 0 := mod_cast Nat.factorial_ne_zero _
    rw [map_mul, map_C, ← smul_eq_C_mul, Kron.j_smul, eg, jet_subst_period_mul_log, jt, eb, eb, ec]
    simp only [map_sub, cg, coeff_germ, dx, map_mul, map_pow, map_natCast]
    rw [(r + 1).factorial_succ, Nat.cast_mul, Nat.cast_succ (r + 1)]
    generalize ((r + 1 : ℕ) : ℂ_[p]) + 1 = q at r0
    simp only [inv_pow]; field_simp; ring
  refine ⟨w, e, by rw [he, map_mul, map_C, eg], ?_⟩
  choose ν eν using fun α => lift (ArtinSoluble.Z.wittSubring_le_integers (E.witt φ α))
  rw [eτ, ← (ker (y := ∑ α ∈ T, t' α * ν α)).2 (by simpa [et, eν] using small φ good), map_sum]
  refine T.sum_congr rfl fun α m => ?_
  have := (ker (y := coeff (Tr.idx s α n) (X * w * L) - ν α)).2 (by simpa only [map_sub, eν, ← coeff_map, map_mul, map_X, eL] using co α _ (hn α m).1.2)
  simp only [map_sub, sub_eq_zero, ← coeff_map, map_mul, map_X, L1, mul_one] at this
  rw [this, map_mul]

end ArtinAllFields.EF.Op.DifferentialsThirdKind
