import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.GaussSmallDiscPolynomials

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.L
open Raw
variable {p : ℕ} [Fact p.Prime] {io : ℂ →+* ℂ_[p]} {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ}

theorem etale_lift {R₀ R : Type} [CommRing R₀] [CommRing R] (f : R₀ →+* R) (hf : Function.Injective f) {κ κ' D : R} {A B U : R[X]}
    (hκ : κ * κ' = 1) (mκ : κ ∈ f.range) (hm : A.Monic) (hB : B.natDegree ≤ A.natDegree) (e : U * A + B * A.derivative = C D)
    (mA : ∀ k, κ * A.coeff k ∈ f.range) (mB : ∀ k, κ * B.coeff k ∈ f.range) (mD : κ * D ∈ f.range) :
    ∃ (r : ℕ) (d : R₀) (A₀ u w : R₀[X]), f d = κ ^ (r + 2) * D ∧ A₀.Monic ∧ u * A₀ + w * A₀.derivative = C d ∧ A₀.map f = A.scaleRoots κ := by
  have hc : ∀ (B : R[X]) e k, B.natDegree ≤ e → (C κ ^ e * B.comp (C κ' * X)).coeff k = B.coeff k * κ ^ (e - k) := by
    intro B e k h
    rw [← C_pow, coeff_C_mul, comp_C_mul_X_coeff]
    rcases le_or_gt k e with u | u
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le u
      have : κ ^ k * κ' ^ k = 1 := by rw [← mul_pow, hκ, one_pow]
      rw [Nat.add_sub_cancel_left]
      linear_combination B.coeff k * κ ^ r * this
    · simp [coeff_eq_zero_of_natDegree_lt (h.trans_lt u)]
  have hl : ∀ (x : R) r, 0 < r → κ * x ∈ f.range → x * κ ^ r ∈ f.range := fun x r h k => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
    convert mul_mem k (pow_mem mκ r) using 1; ring
  set δ := A.natDegree
  have eA : A.scaleRoots κ = C κ ^ δ * A.comp (C κ' * X) := Polynomial.ext fun k => by rw [hc _ _ _ le_rfl, coeff_scaleRoots]
  obtain ⟨A₀, e0, -, m0⟩ := lifts_and_natDegree_eq_and_monic (f := f) ((lifts_iff_coeff_lifts (A.scaleRoots κ)).2 fun k => by
    rw [coeff_scaleRoots]
    rcases lt_trichotomy k δ with u | rfl | u
    · exact hl _ _ (Nat.sub_pos_of_lt u) (mA k)
    · exact ⟨1, by simp [δ, hm.leadingCoeff]⟩
    · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt u]⟩) ((monic_scaleRoots_iff κ).2 hm)
  obtain ⟨w, ew⟩ := (mem_map_range f (p := C κ ^ (δ + 3) * B.comp (C κ' * X))).2 fun k => by
    rw [hc _ _ _ (by omega)]
    rcases le_or_gt k δ with u | u
    · exact hl _ _ (by omega) (mB k)
    · simp [coeff_eq_zero_of_natDegree_lt (hB.trans_lt u)]
  obtain ⟨d, ed⟩ := hl D (2 * δ + 2) (by omega) mD
  rw [coe_mapRingHom] at ew
  have e1 := congrArg (·.comp (C κ' * X)) e
  simp only [add_comp, mul_comp, C_comp] at e1
  have e2 : (C κ : R[X]) * C κ' = 1 := by rw [← C_mul, hκ, C_1]
  obtain ⟨u, eu⟩ : A₀ ∣ C d - w * A₀.derivative := by
    rw [← map_dvd_map f hf m0, Polynomial.map_sub, Polynomial.map_mul, ← derivative_map, e0, ew, map_C, ed, eA]
    refine ⟨C κ ^ (δ + 2) * U.comp (C κ' * X), ?_⟩
    rw [← C_pow (n := δ), derivative_C_mul, derivative_comp, derivative_C_mul_X, C_mul, C_pow, C_pow, ← e1]
    linear_combination -(C κ ^ (2 * δ + 2) * B.comp (C κ' * X) * A.derivative.comp (C κ' * X)) * e2
  exact ⟨2 * δ, d, A₀, u, w, by rw [ed, mul_comm], m0, by linear_combination -eu, e0⟩

theorem eval_map {S σ : Type} [CommRing S] [Algebra S ℂ] (x : σ → ℂ) :
    (MvPolynomial.eval x).comp (MvPolynomial.map (algebraMap S ℂ)) = (MvPolynomial.aeval x).toRingHom :=
  RingHom.ext fun Q => (MvPolynomial.eval_map _ _ Q).trans (MvPolynomial.aeval_def _ _).symm

structure Eqn (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) (γ : ℂ) (A : (MP (Fin n) ℂ)[X]) (D : MP (Fin n) ℂ) : Prop where
  mon : A.Monic ∧ (∀ k, A.coeff k ∈ PW _ (sr K)) ∧ D ∈ PW _ (sr K)
  D_eq : ∀ x, MvPolynomial.eval x D = γ * MvPolynomial.aeval x Φ.d
  root : ∀ w ∈ Φ.T, (A.map (MvPolynomial.eval (Φ.y w))).Separable ∧
    ∀ t, A.eval₂ (MvPolynomial.eval (Φ.y w)) t = 0 ↔ ∃ τ ∈ Φ.T, Φ.y τ = Φ.y w ∧ Φ.a τ = t
  reg : ∀ f ∈ Φ.Reg, ∃ (m : ℕ) (B : (MP (Fin n) ℂ)[X]), B.degree < A.degree ∧ (∀ k, B.coeff k ∈ PW _ (sr K)) ∧
    ∀ τ ∈ Φ.T, MvPolynomial.eval (Φ.y τ) D ^ m * f τ = B.eval₂ (MvPolynomial.eval (Φ.y τ)) (Φ.a τ)
  bez : ∃ U B, B.degree < A.degree ∧ (∀ k, B.coeff k ∈ PW _ (sr K)) ∧ U * A + B * A.derivative = C D

theorem eqn (hSh : MinimalPolynomialRootsAreSheets) (hS : Std Φ Z c) (hP : Pre Φ) {K : IntermediateField ℚ ℂ} (le : K₀ ≤ K) {γ : ℂ} (hγ : γ ∈ K) :
    ∃ A D, Eqn Φ K γ A D := by
  obtain ⟨A, hm, h1, h2, h3⟩ := hSh _ _ _ Φ Z c hS hP
  let ι : MP (Fin n) K₀ →+* MP (Fin n) ℂ := MvPolynomial.map (algebraMap K₀ ℂ)
  have hι : Function.Injective ι := MvPolynomial.map_injective _ (algebraMap K₀ ℂ).injective
  have mι : ∀ Q, ι Q ∈ PW _ (sr K) := fun Q => mem_coeffSubring_iff.2 fun d => by
    rw [MvPolynomial.coeff_map]; exact le (Q.coeff d).2
  let j₀ : IntegersAwayFrom₂ K₀ Φ.b →+* K₀ := (IntegersAwayFrom₂ K₀ Φ.b).subtype.codRestrict K₀ fun x => mem_field_of_mem_localizedIntegers₂ x.2
  let j : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b) →+* MP (Fin n) K₀ := MvPolynomial.map j₀
  have hj : ι.comp j = MvPolynomial.map (algebraMap (IntegersAwayFrom₂ K₀ Φ.b) ℂ) := RingHom.ext fun Q => MvPolynomial.map_map _ _ Q
  have hD : ∀ x, MvPolynomial.eval x (MvPolynomial.C γ * ι (j Φ.d)) = γ * MvPolynomial.aeval x Φ.d := fun x => by
    rw [map_mul, MvPolynomial.eval_C, ← ι.comp_apply, hj, ← RingHom.comp_apply, eval_map]; rfl
  have hB : ∀ (m : ℕ) (B : (MP (Fin n) K₀)[X]), B.degree < A.degree → (C (MvPolynomial.C γ ^ m) * B.map ι).degree < (A.map ι).degree ∧
      ∀ k, (C (MvPolynomial.C γ ^ m) * B.map ι).coeff k ∈ PW _ (sr K) := fun m B h => by
    refine ⟨?_, fun k => ?_⟩
    · rw [hm.degree_map, ← smul_eq_C_mul]
      exact ((degree_smul_le _ _).trans degree_map_le).trans_lt h
    · rw [coeff_C_mul, coeff_map]
      exact mul_mem (pow_mem (C_mem_coeffSubring₂ hγ) m) (mι _)
  refine ⟨A.map ι, _, ⟨hm.map ι, fun k => by rw [coeff_map]; exact mι _, mul_mem (C_mem_coeffSubring₂ hγ) (mι _)⟩, hD, fun w hw => ?_, fun f hf => ?_, ?_⟩
  · simp only [Polynomial.map_map, eval₂_map, ι, eval_map]
    exact h2 _ (hP.dom.2.2 w hw).1
  · obtain ⟨m, B, k, e⟩ := h3 f hf
    refine ⟨m, _, (hB m B k).1, (hB m B k).2, fun τ hτ => ?_⟩
    rw [hD, eval₂_mul, eval₂_C, eval₂_map, eval_map, ← e τ hτ, map_pow, MvPolynomial.eval_C]; ring
  · obtain ⟨A', u, w, -, e, k⟩ := hP.etale
    obtain ⟨Q, eQ⟩ : A ∣ A'.map j := by
      rw [← map_dvd_map ι hι hm, ← h1]
      intro τ hτ
      rw [Polynomial.map_map, hj, eval₂_map, eval_map]
      exact k τ hτ
    have e1 := congrArg (Polynomial.map j) e
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, eQ, derivative_mul, map_C] at e1
    have e2 := modByMonic_add_div (w.map j * Q) A
    have e3 : (u.map j * Q + w.map j * Q.derivative + (w.map j * Q /ₘ A) * A.derivative) * A + (w.map j * Q %ₘ A) * A.derivative
        = C (j Φ.d) := by linear_combination e1 + A.derivative * e2
    have e4 := congrArg (Polynomial.map ι) e3
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul _ (q := A.derivative), ← derivative_map, map_C] at e4
    have k1 := hB 1 _ (degree_modByMonic_lt (w.map j * Q) hm)
    refine ⟨C (MvPolynomial.C γ) * (u.map j * Q + w.map j * Q.derivative + (w.map j * Q /ₘ A) * A.derivative).map ι, _, k1.1, k1.2, ?_⟩
    rw [C_mul, ← e4, pow_one, mul_add, mul_assoc, mul_assoc]

theorem unit_scale (hD : Dense (io '' Qb)) {x : ℂ} (hx : x ≠ 0) : ∃ γ ∈ Qb, ‖io (γ * x)‖ = 1 := by
  obtain ⟨γ, h, e⟩ := near hD x⁻¹ (inv_ne_zero hx)
  refine ⟨γ, h, ?_⟩
  have : γ * x = 1 + -(x⁻¹⁻¹ * (x⁻¹ - γ)) := by field_simp; ring
  rw [this, map_add, map_one, map_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one, norm_neg]; exact e.ne'),
    norm_one, norm_neg, max_eq_left e.le]

theorem eqn_int {K γ A D} (E : Eqn Φ K γ A D) {w} (hw : w ∈ Φ.T) (h1 : ‖io (MvPolynomial.eval (Φ.y w) D)‖ = 1)
    (ha : ∀ τ ∈ Ovr Φ w, ‖io (Φ.a τ)‖ ≤ 1 ∧ ∀ τ' ∈ Ovr Φ w, Φ.a τ = Φ.a τ' ∨ ‖io (Φ.a τ - Φ.a τ')‖ = 1) :
    (∀ k, MvPolynomial.eval (Φ.y w) (A.coeff k) ∈ W io) ∧ ∀ B : (MP (Fin n) ℂ)[X], B.degree < A.degree →
      ((∃ U, U * A + B * A.derivative = C D) ∨ ∀ τ ∈ Ovr Φ w, B.eval₂ (MvPolynomial.eval (Φ.y τ)) (Φ.a τ) ∈ W io) →
      ∀ k, MvPolynomial.eval (Φ.y w) (B.coeff k) ∈ W io := by
  obtain ⟨hs, hr⟩ := E.root w hw
  simp only [eval₂_eq_eval_map] at hr
  obtain ⟨s1, s2, s3⟩ := sheets_integral (W io) (E.mon.1.map _) hs (fun a h => by
    obtain ⟨τ, k1, k2, rfl⟩ := (hr a).1 h
    exact (ha τ ⟨k1, k2⟩).1) fun a a' h h' => by
    obtain ⟨τ, k1, k2, rfl⟩ := (hr a).1 h
    obtain ⟨τ', k3, k4, rfl⟩ := (hr a').1 h'
    rcases (ha τ ⟨k1, k2⟩).2 τ' ⟨k3, k4⟩ with e | e
    · rw [e, sub_self, inv_zero]; exact zero_mem _
    · rw [mem_W, map_inv₀, norm_inv, e, inv_one]
  refine ⟨fun k => by simpa only [coeff_map] using s3 k, fun B hB h k => ?_⟩
  rw [← coeff_map]
  refine s2 _ (by rw [E.mon.1.degree_map]; exact degree_map_le.trans_lt hB) (fun a h0 => ?_) k
  rcases h with ⟨U, e⟩ | h
  · have := congrArg (fun Q => (Polynomial.map (MvPolynomial.eval (Φ.y w)) Q).eval a) e
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, h0, mul_zero, zero_add, map_C, eval_C, ← derivative_map] at this
    have h2 : MvPolynomial.eval (Φ.y w) D ≠ 0 := fun u => by simp [u] at h1
    rw [eq_div_of_mul_eq (right_ne_zero_of_mul (this.trans_ne h2)) this, div_eq_mul_inv]
    exact mul_mem h1.le (s1 a h0)
  · obtain ⟨τ, k1, k2, rfl⟩ := (hr a).1 h0
    have := h τ ⟨k1, k2⟩
    rwa [k2, eval₂_eq_eval_map] at this

theorem model (hSh : MinimalPolynomialRootsAreSheets) (hD : Dense (io '' Qb)) (hS : Std Φ Z c) (hP : Pre Φ) {w} (hw : w ∈ Φ.T)
    (ha : ∀ τ ∈ Ovr Φ w, ‖io (Φ.a τ)‖ ≤ 1 ∧ ∀ τ' ∈ Ovr Φ w, Φ.a τ = Φ.a τ' ∨ ‖io (Φ.a τ - Φ.a τ')‖ = 1)
    {F : Set (Fn n)} (hF : F.Finite) (hf : ∀ f ∈ F, f ∈ Φ.Reg ∧ ∀ τ ∈ Ovr Φ w, f τ ∈ W io) (N₀ : ℕ) {b : ℕ} (hb : b ≠ 0) :
    ∃ N ≥ N₀, ∃ (K₁ : _) (Y : Sc K₁ n), Adm Φ Y ∧ Y.b = b ∧ Y.s = p ^ N ∧ (∀ i, (p : ℂ)⁻¹ * (Y.s⁻¹ • (Φ.y w - Y.y₀)) i ∈ W io) ∧
      ‖io (MvPolynomial.aeval (Y.s⁻¹ • (Φ.y w - Y.y₀)) Y.d)‖ = 1 ∧ ∀ t, ∀ f ∈ F, (fun τ => f τ.1) ∈ RegK (rescaleFamily Φ Y t) K₁ := by
  haveI := hS.fin
  haveI := hF.to_subtype
  obtain ⟨γ, hγ, nγ⟩ := unit_scale hD (hP.dom.2.2 w hw).1
  have γ0 : γ ≠ 0 := fun u => by simp [u] at nγ
  obtain ⟨K, le, fin, mγ⟩ := adj_fin K₀ (fun _ : Unit => γ) fun _ => hγ
  obtain ⟨A, D, E⟩ := eqn hSh hS hP le (mγ ())
  rw [← E.D_eq] at nγ
  obtain ⟨i1, i2⟩ := eqn_int E hw nγ ha
  obtain ⟨U, B, b1, b2, b3⟩ := E.bez
  choose m Bf f1 f2 f3 using fun f : F => E.reg f.1 (hf f.1 f.2).1
  obtain ⟨N, hN, K₁, le₁, fin₁, y₀, κ, c1, c2, c3, c4⟩ := coords hD K (Φ.y w)
    (S := insert D (Set.range A.coeff ∪ (Set.range B.coeff ∪ ⋃ f, Set.range (Bf f).coeff)))
    (((finite_range_coeff A).union ((finite_range_coeff B).union (Set.finite_iUnion fun f => finite_range_coeff _))).insert D) (by
      rintro Q (rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | h)
      · exact ⟨E.mon.2.2, nγ.le⟩
      · exact ⟨E.mon.2.1 k, i1 k⟩
      · exact ⟨b2 k, i2 B b1 (.inl ⟨U, b3⟩) k⟩
      · obtain ⟨f, k, rfl⟩ := Set.mem_iUnion.1 h
        refine ⟨f2 f k, i2 _ (f1 f) (.inr fun τ hτ => ?_) k⟩
        rw [← f3 f τ hτ.1, hτ.2]
        exact mul_mem (pow_mem nγ.le _) ((hf f.1 f.2).2 τ hτ)) N₀
  have κ0 : κ ≠ 0 := fun u => by simp [u] at c3
  have s0 : (p : ℂ) ^ N ≠ 0 := pow_ne_zero N p_ne
  let σ := (sb y₀ ((p : ℂ) ^ N)).toRingHom
  have hσ : ∀ y, (MvPolynomial.eval (((p : ℂ) ^ N)⁻¹ • (y - y₀))).comp σ = MvPolynomial.eval y := fun y => RingHom.ext (eval_affineSubst y₀ y s0)
  have up := coeffSubring_mono (σ := Fin n) (integersAway_one_le (K := K₁) b)
  obtain ⟨r, d, A₀, u, w', e1, e2, e3, e4⟩ := etale_lift (MvPolynomial.map (σ := Fin n) (IntegersAwayFrom₂ K₁ b).subtype)
    (MvPolynomial.map_injective _ Subtype.val_injective) (κ := MvPolynomial.C κ) (κ' := MvPolynomial.C κ⁻¹) (D := σ D)
    (A := A.map σ) (B := B.map σ) (U := U.map σ) (by rw [← map_mul, mul_inv_cancel₀ κ0, map_one]) (up (C_mem_coeffSubring₂ c2)) (E.mon.1.map σ)
    (by rw [E.mon.1.natDegree_map]; exact natDegree_map_le.trans (natDegree_le_natDegree b1.le))
    (by rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, b3, map_C])
    (fun k => by rw [coeff_map]; exact up (c4 _ (.inr (.inl ⟨k, rfl⟩))))
    (fun k => by rw [coeff_map]; exact up (c4 _ (.inr (.inr (.inl ⟨k, rfl⟩))))) (up (c4 _ (.inl rfl)))
  have ed : ∀ y, MvPolynomial.aeval (((p : ℂ) ^ N)⁻¹ • (y - y₀)) d = κ ^ (r + 2) * MvPolynomial.eval y D := fun y => by
    have := congrArg (MvPolynomial.eval (((p : ℂ) ^ N)⁻¹ • (y - y₀))) e1
    rw [map_mul, map_pow, MvPolynomial.eval_C, ← RingHom.comp_apply _ σ, hσ] at this
    exact (RingHom.congr_fun (eval_map _) d).symm.trans this
  have mκ := (mem_localizedIntegers_one_iff.1 c2).1
  let Y : Sc K₁ n := ⟨b, d, y₀, p ^ N, κ⟩
  refine ⟨N, hN, K₁, Y, ⟨le.trans le₁, fin₁, hb, ⟨fun i => (c1 i).1, pow_mem (natCast_mem _ _) _, mκ⟩, ⟨s0, κ0⟩,
    ⟨κ ^ (r + 2) * γ, mul_mem (pow_mem mκ _) (le₁ (mγ ())), mul_ne_zero (pow_ne_zero _ κ0) γ0, fun τ =>
      (ed _).trans (by rw [E.D_eq, mul_assoc])⟩, A₀, u, w', e2, e3, fun τ hτ => ?_⟩, rfl, rfl, fun i => ?_, ?_, fun t f k => ?_⟩
  · have h0 := ((E.root τ hτ).2 _).2 ⟨τ, hτ, rfl, rfl⟩
    rw [← hσ, ← eval₂_map] at h0
    have := scaleRoots_eval₂_eq_zero (s := MvPolynomial.C κ) _ h0
    rw [← e4, eval₂_map, MvPolynomial.eval_C] at this
    rw [← eval_map]
    exact this
  · convert (c1 i).2 using 1
    rw [pow_succ', mul_inv, mul_assoc]; rfl
  · exact (congrArg (‖io ·‖) (ed _)).trans (by simp only [map_mul, map_pow, norm_mul, norm_pow, c3, nγ, one_pow, one_mul])
  · let R : Subring (BaseFunction Φ) := RegK (rescaleFamily Φ Y t) K₁
    have r0 : ∀ a ∈ IntegersAwayFrom₂ K₁ 1, cst Φ a ∈ R := fun a k => pol_le (cst_pol (Φ := rescaleFamily Φ Y t) k)
    have r1 : ∀ Q, MvPolynomial.C κ * σ Q ∈ PW _ (IntegersAwayFrom₂ K₁ 1) → (fun τ : Φ.T => κ * MvPolynomial.eval (Φ.y τ) Q) ∈ R := fun Q k =>
      mem_eq (aeval_mem_of_mem_coeffSubring R r0 (twistedConjugate_mem (Φ := rescaleFamily Φ Y t)) k) fun τ => by
        refine Eq.trans ?_ (MvPolynomial.comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ : Φ.T => ℂ) τ) _).symm
        rw [← hσ, MvPolynomial.aeval_eq_eval, map_mul, MvPolynomial.eval_C]; rfl
    have D0 : ∀ τ : Φ.T, MvPolynomial.eval (Φ.y τ) D ≠ 0 := fun τ => by
      rw [E.D_eq]; exact mul_ne_zero γ0 (hP.dom.2.2 τ τ.2).1
    have r2 : (fun τ : Φ.T => (κ ^ (r + 2) * MvPolynomial.eval (Φ.y τ) D)⁻¹) ∈ R :=
      mem_eq (inv_denominator_mem_regular (Φ := rescaleFamily Φ Y t) hb) fun τ => congrArg Inv.inv (ed _).symm
    have r3 : cst Φ κ⁻¹ ∈ R := mem_eq (mul_mem (mul_mem (r0 _ (pow_mem c2 r)) (r1 D (c4 _ (.inl rfl)))) r2) fun τ => by
      have := D0 τ
      simp only [Pi.mul_apply, constFunction_apply_eq]; field_simp; ring
    have r4 : (fun τ : Φ.T => Φ.a τ) ∈ R := mem_eq (mul_mem r3 (a_mem (Φ := rescaleFamily Φ Y t))) fun τ => (inv_mul_cancel_left₀ κ0 _).symm
    refine mem_eq (A := R) (mul_mem (pow_mem (mul_mem (r0 _ (pow_mem c2 (r + 2))) r2) (m ⟨f, k⟩))
      (sum_mem (t := Finset.range ((Bf ⟨f, k⟩).natDegree + 1)) fun i _ => mul_mem (mul_mem r3
        (r1 _ (c4 _ (.inr (.inr (.inr (Set.mem_iUnion.2 ⟨⟨f, k⟩, i, rfl⟩))))))) (pow_mem r4 i))) fun τ => ?_
    have := f3 ⟨f, k⟩ τ τ.2
    rw [eval₂_eq_sum_range] at this
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, constFunction_apply_eq, inv_mul_cancel_left₀ κ0, mul_inv,
      mul_inv_cancel_left₀ (pow_ne_zero (r + 2) κ0)]
    rw [← this, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (D0 τ))]

end MumfordTateTateForms.LG.LevelRing.L
