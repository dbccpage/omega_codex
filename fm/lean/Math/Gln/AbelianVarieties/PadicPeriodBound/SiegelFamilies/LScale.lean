import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.Family
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.IntegralModel

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.L
open Raw
variable {p : ℕ} [Fact p.Prime] {io : ℂ →+* ℂ_[p]} {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

theorem flat {K : IntermediateField ℚ ℂ} (h : MumfordTateTateForms.LG.Std Φ K l) (β : Fin n →₀ ℕ) (i j) : ∃ f ∈ RegK Φ K, ∀ τ, f τ =
    (∏ i, (β i).factorial : ℕ) * MvPowerSeries.coeff β (Φ.ser τ fun y => (Φ.per y * (Φ.per τ)⁻¹) i j) := by
  have hΦ := h.fam
  choose cf hcf using hΦ.conn
  obtain ⟨m, w, P, hw1, hw2, hw3⟩ := reg_sys h (fun q : Fin n × Fin (g + g) × Fin (g + g) =>
    fun τ : Φ.T => (cf q.1 q.2.1 q.2.2).1 τ) (fun q => reg_mem h _)
  obtain ⟨C0, hC0⟩ := poly_rec (flatSectionSystem P)
  let W : flatSectionVariable n g m → BaseFunction Φ := Sum.elim w fun p => if p.1 = p.2 then 1 else 0
  have hWreg : ∀ v, W v ∈ RegK Φ K := by
    rintro (a | p)
    · exact hw2 a
    · show (if p.1 = p.2 then 1 else 0) ∈ RegK Φ K
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  obtain ⟨Q, -, -, hQ⟩ := hC0 β.toMultiset.toList (Sum.inr (i, j))
  have hmem : MvPolynomial.aeval W Q ∈ RegK Φ K := by
    have := ringHom_map_aeval_int₂ (RegK Φ K).subtype (fun v => (⟨W v, hWreg v⟩ : RegK Φ K)) Q
    exact this ▸ Subtype.prop _
  refine ⟨_, hmem, fun τ => ?_⟩
  · set M := (Φ.per τ)⁻¹
    let F : Fin (g + g) × Fin (g + g) → BaseFunction Φ := fun p y => (Φ.per y * M) p.1 p.2
    let Wτ : flatSectionVariable n g m → BaseFunction Φ := Sum.elim w F
    have hdec : ∀ p, F p = ∑ t, cst Φ (M t p.2) * fun y : Φ.T => Φ.per y p.1 t := by
      intro p; funext y
      simp only [F, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]
      exact Finset.sum_congr rfl fun t _ => by rw [mul_comm]; rfl
    have hpr : ∀ a t, (fun y : Φ.T => Φ.per y a t) ∈ AnalyticFunctionRing hΦ := fun a t => isAnalytic_restrict hΦ (hΦ.an.2.1 a t)
    have han : ∀ v, Wτ v ∈ AnalyticFunctionRing hΦ := by
      rintro (a | p)
      · exact regularSubring_le_analyticSubring hΦ (hw2 a)
      · show F p ∈ AnalyticFunctionRing hΦ
        rw [hdec p]
        exact sum_mem fun t _ => mul_mem (const_mem_analyticSubring hΦ _) (hpr _ _)
    have hstep : ∀ k v, dy Φ (Finsupp.single k 1) (Wτ v) = MvPolynomial.aeval Wτ (flatSectionSystem P k v) := by
      rintro k (a | p)
      · simp only [Wτ, flatSectionSystem, Sum.elim_inl, MvPolynomial.aeval_rename, Sum.elim_comp_inl]
        exact hw3 k a
      · simp only [Wτ, flatSectionSystem, Sum.elim_inr]
        rw [hdec p, coordDeriv_finset_sum hΦ _ _ _ fun t => mul_mem (const_mem_analyticSubring hΦ _) (hpr _ _)]
        have hds : ∀ a t (y : Φ.T), dy Φ (Finsupp.single k 1) (fun y : Φ.T => Φ.per y a t) y =
            ∑ s, (cf k a s).1 y * Φ.per y s t := fun a t y =>
          (coordDeriv_single_restrict hΦ k (fun x => Φ.per x a t) y).trans (hcf k y y.2 a t)
        funext y
        simp only [coordDeriv_const_mul hΦ, Finset.sum_apply, Pi.mul_apply, constFunction_apply_eq, hds]
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hw1, Finset.sum_apply,
          Pi.mul_apply, F, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have hfold := hQ (BaseFunction Φ) (AnalyticFunctionRing hΦ) (fun ν => dy Φ (Finsupp.single ν 1)) Wτ han
      (fun k f hf f' hf' => ⟨coordDeriv_add hΦ _ hf hf', coordDeriv_single_mul hΦ k hf hf'⟩) hstep
    rw [← coordDeriv_eq_foldr_single hΦ β (han _)] at hfold
    have hev := congrFun hfold τ
    have hW : (fun v => W v τ) = fun v => Wτ v τ := by
      have hI : Φ.per τ * M = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (per_det hΦ τ.2))
      funext v
      rcases v with a | p
      · rfl
      · simp only [W, Wτ, F, Sum.elim_inr, hI, Matrix.one_apply]
        split_ifs <;> rfl
    calc MvPolynomial.aeval W Q τ = MvPolynomial.aeval (fun v => W v τ) Q := aeval_int_function_apply W Q τ
      _ = MvPolynomial.aeval (fun v => Wτ v τ) Q := by rw [hW]
      _ = MvPolynomial.aeval Wτ Q τ := (aeval_int_function_apply Wτ Q τ).symm
      _ = dy Φ β (Wτ (Sum.inr (i, j))) τ := hev.symm
      _ = _ := by
        show (_ : ℂ) * MvPowerSeries.coeff β (Φ.ser τ (ext Φ fun y : Φ.T => (Φ.per y * M) i j)) = _
        rw [ser_res hΦ (fun x => (Φ.per x * M) i j) τ.2]

theorem norm_nat {b : ℕ} (h : ¬p ∣ b) : ‖(b : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)

theorem pt_W (h : MumfordTateTateForms.LG.Std Φ K₀ l) (z : Φ.T) (h1 : ¬p ∣ Φ.b) (h2 : ∀ i, Φ.y z i ∈ W io)
    (h3 : ‖io (MvPolynomial.aeval (Φ.y z) Φ.d)‖ = 1) : RegK Φ K₀ ≤ (W io).comap (Pi.evalRingHom _ z) := by
  have hb := norm_nat h1
  have hP : Pol Φ K₀ ≤ (W io).comap (Pi.evalRingHom _ z) := pol_ind (fun c hc => integers_le_valuationSubring hc) h2
  refine reg_le hP ?_ ?_ ?_
  · obtain ⟨k, C, B, w, m, e0, -⟩ := a_root h
    have : ‖io (Φ.b ^ k * Φ.a z)‖ ≤ 1 := int_norm (io.comp (Pi.evalRingHom _ z)) (fun r : Pol Φ K₀ => hP r.2) ⟨B, m, e0⟩
    rwa [map_mul, map_pow, map_natCast, norm_mul, norm_pow, hb, one_pow, one_mul] at this
  · change ‖io (Φ.b ^ _ * _)⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv, map_mul, map_pow, map_natCast, norm_mul, norm_pow, hb, h3]; simp
  · change ‖io (Φ.b : ℂ)⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv, map_natCast, hb]; simp

theorem fact_W (k : ℕ) : (p : ℂ) ^ k / k.factorial ∈ W io := by
  obtain ⟨e, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd k.factorial_ne_zero p (Fact.out : p.Prime).ne_one
  have he : e ≤ k := ((padicValNat_dvd_iff_le k.factorial_ne_zero).1 ⟨m, h⟩).trans (padicValNat_factorial_le p k)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le he
  have : (p : ℂ) ^ k / k.factorial = p ^ r * (m : ℂ)⁻¹ := by
    rw [h, hr, pow_add, Nat.cast_mul, Nat.cast_pow, mul_div_mul_left _ _ (pow_ne_zero e p_ne), div_eq_mul_inv]
  rw [this]
  exact mul_mem (pow_mem (natCast_mem _ _) r) (by rw [mem_W, map_inv₀, norm_inv, map_natCast, norm_nat hm, inv_one])

theorem tc_smul (G : Fn n) (s : ℂ) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (tc fun ξ => G (s • ξ)) = (∏ i, s ^ d i) * MvPowerSeries.coeff d (tc G) := by
  have h : ∀ L : List (Fin n), L.foldr partialDerivAt (fun ξ => G (s • ξ)) = fun ξ => s ^ L.length * L.foldr partialDerivAt G (s • ξ) := by
    intro L
    induction L with
    | nil => simp
    | cons k L ih => rw [List.foldr_cons, ih, partialDeriv_const_mul_comp_smul, ← pow_succ]; rfl
  have hl : d.toMultiset.toList.length = ∑ i, d i := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ fun _ => rfl]; rfl
  show (d.toMultiset.toList.foldr partialDerivAt _) 0 / _ = _ * ((d.toMultiset.toList.foldr partialDerivAt G) 0 / _)
  simp only [h, hl, smul_zero, Finset.prod_pow_eq_pow_sum, mul_div_assoc]

def dil (Φ : Raw K₀ n g) (p : ℕ) : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b) →+* MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b) :=
  (MvPolynomial.aeval (R := IntegersAwayFrom₂ K₀ Φ.b) fun i => (p : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) * MvPolynomial.X i).toRingHom
def sc (Φ : Raw K₀ n g) (p : ℕ) : Sc K₀ n := ⟨Φ.b, dil Φ p Φ.d, 0, p, 1⟩

theorem aeval_dil (y : Fin n → ℂ) : (MvPolynomial.aeval ((p : ℂ)⁻¹ • (y - 0))).toRingHom.comp (dil Φ p) =
    (MvPolynomial.aeval y).toRingHom := by
  refine RingHom.ext fun Q => (MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval ((p : ℂ)⁻¹ • (y - 0))) Q).trans ?_
  have := p_ne (p := p)
  simp [this]

theorem adm_sc (fin : FiniteDimensional ℚ K₀) (h : Bas Φ l) : Adm Φ (sc Φ p) := by
  obtain ⟨A, u, w, m, e, k⟩ := h.etale
  refine ⟨le_rfl, fin, h.b_dvd.2.1, ⟨fun _ => zero_mem _, natCast_mem _ _, one_mem _⟩, ⟨p_ne, one_ne_zero⟩,
    ⟨1, one_mem _, one_ne_zero, fun τ => (RingHom.congr_fun (aeval_dil _) _).trans (one_mul _).symm⟩,
    A.map (dil Φ p), u.map (dil Φ p), w.map (dil Φ p), m.map _, ?_, fun τ hτ => ?_⟩
  · have := congrArg (Polynomial.map (dil Φ p)) e
    rwa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, Polynomial.map_C] at this
  · have := k τ hτ
    rwa [← aeval_dil (p := p), ← Polynomial.eval₂_map, ← one_mul (Φ.a τ)] at this

theorem le_sc (hB : BrgRow) (hb : Φ.b ≠ 0) (t : ℂ) : RegK Φ K₀ ≤ RegK (rescaleFamily Φ (sc Φ p) t) K₀ := by
  refine regK_le _ (fun c hc => (hB _ _ _ (rescaleFamily Φ (sc Φ p) t) hb _).2 ⟨_, algebraMap_mem _ ⟨c, hc⟩, fun _ => rfl⟩) (fun i => ?_) ?_ ?_
  · refine mem_eq (mul_mem (natCast_mem _ p) (twistedConjugate_mem (Φ := rescaleFamily Φ (sc Φ p) t) i)) fun τ => ?_
    show Φ.y τ i = p * ((p : ℂ)⁻¹ * (Φ.y τ i - 0))
    rw [mul_inv_cancel_left₀ p_ne, sub_zero]
  · exact mem_eq (a_mem (Φ := rescaleFamily Φ (sc Φ p) t)) fun τ => (one_mul _).symm
  · exact mem_eq (inv_denominator_mem_regular (Φ := rescaleFamily Φ (sc Φ p) t) hb) fun τ => congrArg Inv.inv (RingHom.congr_fun (aeval_dil (p := p) _) _).symm

theorem good_sc (h : MumfordTateTateForms.LG.Std Φ K₀ l) (z : Φ.T) (h1 : ¬p ∣ Φ.b) (h2 : ∀ i, (p : ℂ)⁻¹ * Φ.y z i ∈ W io)
    (h3 : ‖io (MvPolynomial.aeval (Φ.y z) Φ.d)‖ = 1) : (rescaleFamily Φ (sc Φ p) (1 : ℕ)).Good io z := by
  refine ⟨h1, fun i => ?_, (congrArg (‖io ·‖) (RingHom.congr_fun (aeval_dil (p := p) _) _)).trans h3, 0, fun d i j => ?_⟩
  · have := h2 i
    rwa [← sub_zero (Φ.y z i)] at this
  · have e : (rescaleFamily Φ (sc Φ p) (1 : ℕ)).per = Φ.per := by
      funext τ; ext i j
      rw [period_rescale]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [dg, Fin.addCases_left, Fin.addCases_right, Nat.cast_one, inv_one, one_mul]
    obtain ⟨f, hf, ef⟩ := flat h d i j
    have k : f z ∈ W io := pt_W h z h1 (fun i => by simpa [p_ne (p := p)] using mul_mem (natCast_mem _ p) (h2 i)) h3 hf
    rw [pow_zero, e, ← mem_W]
    convert mul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => fact_W (d i)) k using 1
    refine (tc_smul ((fun y => (Φ.per y * (Φ.per z)⁻¹) i j) ∘ Φ.sec z) p d).trans ?_
    rw [ef, Finset.prod_div_distrib, Nat.cast_prod, ← mul_assoc,
      div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (d i).factorial_ne_zero)]
    rfl

theorem reg_bdd {w} (ha : ∀ τ ∈ Ovr Φ w, Φ.a τ ∈ W io) {f} (hf : f ∈ Φ.Reg) : ∃ k : ℕ, ∀ τ ∈ Ovr Φ w, (p : ℂ) ^ k * f τ ∈ W io := by
  have hp : ∀ k, (p : ℂ) ^ k ∈ W io := fun k => pow_mem (natCast_mem _ _) k
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨0, fun τ h => mul_mem (hp 0) (ha τ h)⟩
    · exact (pow_W (MvPolynomial.aeval (Φ.y w) Φ.d)⁻¹).imp fun k e τ h => by simpa only [h.2] using e
    · exact (pow_W (Φ.y w i)).imp fun k e τ h => by simpa only [h.2] using e
  | algebraMap r => exact (pow_W r.1).imp fun k e τ h => e
  | add x y _ _ hx hy =>
    obtain ⟨k, hx⟩ := hx
    obtain ⟨k', hy⟩ := hy
    refine ⟨k + k', fun τ h => ?_⟩
    convert add_mem (mul_mem (hp k') (hx τ h)) (mul_mem (hp k) (hy τ h)) using 1
    rw [Pi.add_apply]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨k, hx⟩ := hx
    obtain ⟨k', hy⟩ := hy
    refine ⟨k + k', fun τ h => ?_⟩
    convert mul_mem (hx τ h) (hy τ h) using 1
    rw [Pi.mul_apply]; ring

end MumfordTateTateForms.LG.LevelRing.L

namespace MumfordTateTateForms.LG.LevelRing
open L
theorem scaleRow_of (hF : FieldRow) (hL : LawRow) (hB : BrgRow) (hSh : MinimalPolynomialRootsAreSheets) (hK : KleinRow) (hA : ApartRow) : ScaleRow := by
  rintro g p _ io Ω l p2 hl - hlp ⟨K₀, n, Φ, Z, w, hS, hb, hw, hZ, ⟨s1, s2⟩, hΦ⟩
  have pp : p.Prime := Fact.out
  obtain ⟨R, r1, r2, r3⟩ := rel_fin s1
  obtain ⟨R', j1, j2, j3⟩ := jet_fin (fam_jet hΦ).2
  haveI := j2.to_subtype
  choose k hk using fun f : R' => reg_bdd (io := io.toRingHom) (fun τ h => (s2 τ h).1) (j1 f.2)
  obtain ⟨M, hM⟩ := (Set.finite_range k).bddAbove
  obtain ⟨N, hN, K₁, Y, ad, eb, es, y1, y2, y3⟩ := model (io := io.toRingHom) hSh ((hF.1 p).2 io) hS hb.pre hw s2
    (F := R ∪ (fun f => ((p ^ M : ℕ) : Fn n) * f) '' R') (r2.union (j2.image _)) (by
      rintro f (h | ⟨f, h, rfl⟩)
      · exact r1 h
      · refine ⟨mul_mem (natCast_mem _ _) (j1 h), fun τ hτ => ?_⟩
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hM ⟨⟨f, h⟩, rfl⟩)
        convert mul_mem (pow_mem (natCast_mem _ p) r) (hk ⟨f, h⟩ τ hτ) using 1
        simp only [Pi.mul_apply, Pi.natCast_apply, Nat.cast_pow, Pi.pow_apply]
        rw [hr]; ring) (M * 3) (mul_ne_zero two_ne_zero hl.ne_zero)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨a1, a2, a3⟩ := fam_resc hB (hK hL) hA ad (t := p ^ M) (q := p ^ q) (pow_ne_zero M pp.ne_zero)
    (by rw [es]; push_cast; ring) (by rw [eb]) hS hb r3 j3 (fun f h => y3 _ f (.inl h)) fun f h => y3 _ _ (.inr ⟨f, h, rfl⟩)
  have st : MumfordTateTateForms.LG.Std _ K₁ l := ⟨a3, le_rfl, a1.fin⟩
  obtain ⟨b1, -, b3⟩ := fam_resc hB (hK hL) hA (adm_sc (p := p) a1.fin a2) (t := 1) (q := p) one_ne_zero
    (by simp [sc]) a2.b_dvd.2.2.1 a1 a2 (fam_jet a3).1 (fam_jet a3).2 (fun f h => le_sc hB ad.b_ne _ (reg_mem st ⟨f, h⟩))
    fun f h => le_sc hB ad.b_ne _ (mul_mem (natCast_mem _ 1) (reg_mem st ⟨f, h⟩))
  refine ⟨K₁, n, _, Z, w, b1, b3, hw, hZ, good_sc st ⟨w, hw⟩ (fun h : p ∣ Y.b => ?_) y1 y2⟩
  rw [eb, pp.dvd_mul, Nat.prime_dvd_prime_iff_eq pp Nat.prime_two, Nat.prime_dvd_prime_iff_eq pp hl] at h
  exact h.elim p2 hlp.symm

end MumfordTateTateForms.LG.LevelRing
