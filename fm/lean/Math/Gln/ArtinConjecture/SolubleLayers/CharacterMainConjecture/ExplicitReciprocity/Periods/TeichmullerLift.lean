import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.CanonicalTopology
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.CompleteDiscreteValuationRing
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Filter Topology PadicHodge PadicHodge.G
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {R : Subring ℂ_[p]} {x : X} {ρ : ℝ}
namespace ReciprocityPeriods

theorem ainfToDeRham_eq_aD : ainfToDeRham p = aD p := rfl

theorem ker_eq : (kerP p).map (algebraMap (AinfP p) (BdRPlus p)) = .span {xiBdRPlus p} := by
  rw [G.kerP_eq, Ideal.map_span, Set.image_singleton]; rfl

theorem hasTheta_iff {b : BdRPlus p} {c : ℂ_[p]} : HasTheta b c ↔ thD p b = c := by
  simp only [HasTheta, ker_eq, Ideal.mem_span_singleton, ← thetaBdR_eq_zero_iff_xi_dvd, ainfToDeRham_eq_aD, RingHom.map_sub, RingHom.map_mul, RingHom.map_pow,
    map_natCast, thetaBdR_ainfToBdRPlus, sub_eq_zero]
  refine ⟨fun ⟨m, r, a, b⟩ => mul_left_cancel₀ (pow_ne_zero m p_ne_zero) (b.trans a), ?_⟩
  rintro rfl
  obtain ⟨m, r, d, h⟩ := D_bdd b 1
  have h := congrArg (thD p) h
  rw [pow_one, map_add, map_mul, map_mul, thetaBdR_xi, zero_mul, add_zero, map_pow, map_natCast, thetaBdR_ainfToBdRPlus] at h
  exact ⟨m, r, h.symm, h⟩

theorem isTilt_iff {y : Fl p} {r : ℕ → ℂ_[p]} : IsTilt y r ↔ ∀ n, ((rt n y).untilt : ℂ_[p]) = r n :=
  ⟨fun h n => h n _ (tiltRoot_pow₂ n y), fun h n z e => by rw [← h, ← e, tiltRoot_apply_pow]⟩

theorem exists_isTilt {r : ℕ → ℂ_[p]} (h : ∀ n, r (n + 1) ^ p = r n) (l : ‖r 0‖ ≤ 1) : ∃ y : Fl p, IsTilt y r := by
  have l : ∀ n, r n ∈ 𝓞_ℂ_[p] := fun n => by
    rw [mem_padicComplexInt_iff_norm_le_one₃]
    induction n with
    | zero => exact l
    | succ n ih => rwa [← h, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero] at ih
  obtain ⟨y, hy⟩ := ex_seq (fun n => ⟨r n, l n⟩) fun n => Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact h n)
  exact ⟨y, isTilt_iff.2 fun n => by rw [hy]⟩

variable (p K) in
def AlgebraicUnramifiedField : Subring (PadicAlgCl p) := (CompletedUnramifiedField p K).comap (algebraMap (PadicAlgCl p) ℂ_[p])

theorem approx_Wf {c : ℂ_[p]} (h : c ∈ CompletedUnramifiedField p K) {ε : ℝ} (e : 0 < ε) : ∃ a ∈ AlgebraicUnramifiedField p K, ‖c - algebraMap _ _ a‖ < ε := by
  obtain ⟨b, hb, d⟩ := Metric.mem_closure_iff.1 h ε e
  obtain ⟨a, rfl⟩ : b ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).range := by
    refine Subring.closure_le.2 (fun x hx => exists_padicAlgClosure_coe_eq_of_isIntegral ?_) hb
    obtain ⟨τ, a, rfl⟩ | ⟨n, n0, h⟩ := hx
    · exact ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a).map τ).tower_top
    · exact ⟨Polynomial.X ^ p ^ n - Polynomial.X, Polynomial.monic_X_pow_sub (by
        rw [Polynomial.degree_X]; exact_mod_cast Nat.one_lt_pow n0.ne' hp.out.one_lt), by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, h, sub_self]⟩
  exact ⟨a, Subring.mem_comap.2 (Subring.le_topologicalClosure _ hb), by rwa [← dist_eq_norm]⟩

theorem small_finite (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] (k m : ℕ) {π : PadicAlgCl p} (l : ‖π‖ < 1) :
    ∃ n : ℕ, ∀ a ∈ L, ‖a‖ ≤ ‖π‖ ^ n → fD p a ∈ U k m := by
  obtain ⟨ε, e, h⟩ := Metric.eventually_nhds_iff.1 (tendsto_zero.1
    (((algClosureToBdRPlusAlgHom (p := p)).comp L.val).toLinearMap.continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)) k m)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e l
  exact ⟨n, fun a ha l => @h ⟨a, ha⟩ (by rw [dist_zero_right]; exact l.trans_lt hn)⟩

variable (p K) in
theorem exists_fD_mem_U_of_norm_le (k m : ℕ) : ∃ ε > 0, ∀ c ∈ AlgebraicUnramifiedField p K, ‖c‖ ≤ ε → fD p c ∈ U k m := by
  obtain ⟨π, πW, π0, π1, mx⟩ : ∃ π ∈ AlgebraicUnramifiedField p K, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ a ∈ AlgebraicUnramifiedField p K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖ := by
    obtain ⟨w, w0, w1, m, h⟩ := LF.exists_unif_Wf p K
    rw [← norm_pos_iff] at w0
    obtain ⟨π, πW, e⟩ := approx_Wf (c := w) (K := K) (by simpa using m 1) w0
    have e := LF.norm_eq_of_near e
    rw [norm_algebraMap'] at e
    refine ⟨π, πW, e ▸ w0, e ▸ w1, fun a ha l => ?_⟩
    obtain rfl | a0 := eq_or_ne a 0
    · simp
    obtain ⟨j, hj⟩ := h _ (Subring.mem_comap.1 ha) ((map_ne_zero _).2 a0)
    rw [norm_algebraMap'] at hj
    rw [hj, zpow_lt_one_iff_right_of_lt_one₀ w0 w1] at l
    simpa only [hj, e, zpow_one] using zpow_le_zpow_right_of_le_one₀ w0 w1.le (show 1 ≤ j from l)
  have ex : ∀ c, ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧ π ∈ L ∧ c ∈ L := fun c =>
    ⟨.adjoin _ {π, c}, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
      IntermediateField.subset_adjoin _ _ (by simp), IntermediateField.subset_adjoin _ _ (by simp)⟩
  obtain ⟨E, _, πE, -⟩ := ex 0
  obtain ⟨n, hn⟩ := small_finite E k m π1
  refine ⟨_, pow_pos π0 n, fun c cW l => ?_⟩
  obtain ⟨L, _, πL, cL⟩ := ex c
  obtain ⟨N, hN⟩ := small_finite L k m π1
  have dig : ∀ a ∈ L, ‖a‖ ≤ 1 → ∃ t ∈ L, ‖a - t‖ < 1 ∧ ∃ f > 0, t ^ p ^ f = t := fun a ha l => by
    let _ : NormedAlgebra ℚ_[p] L := { norm_smul_le := fun a x => norm_smul_le a x.1 }
    obtain ⟨V⟩ : Nonempty (Unif p L) := inferInstance
    obtain ⟨t, ⟨e, h⟩, -⟩ := V.existsUnique_digit (a := ⟨a, ha⟩) l
    exact ⟨t, t.2, h, V.f, V.f_pos, by exact_mod_cast e⟩
  suffices ∀ d i, n ≤ i → N ≤ i + d → ∀ c ∈ AlgebraicUnramifiedField p K, c ∈ L → ‖c‖ ≤ ‖π‖ ^ i → fD p c ∈ U k m from this N n le_rfl le_add_self c cW cL l
  intro d
  induction d with
  | zero => exact fun i _ h c _ cL l => hN c cL (l.trans (pow_le_pow_of_le_one π0.le π1.le h))
  | succ d ih =>
  intro i ni Ni c cW cL l
  obtain ⟨t, tL, lt, f, f0, e⟩ := dig (c / π ^ i) (div_mem cL (pow_mem πL i)) (by rwa [norm_div, norm_pow, div_le_one (pow_pos π0 i)])
  have tW : t ∈ AlgebraicUnramifiedField p K := Subring.mem_comap.2 (Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨f, f0, by rw [← map_pow, e]⟩)))
  have iW : π⁻¹ ∈ AlgebraicUnramifiedField p K := Subring.mem_comap.2 (by rw [map_inv₀]; exact LF.inv_mem_Wf πW)
  have le := mx _ (sub_mem (by rw [div_eq_mul_inv, ← inv_pow]; exact mul_mem cW (pow_mem iW i)) tW) lt
  rw [div_sub' (pow_ne_zero i (norm_pos_iff.1 π0)), norm_div, norm_pow, div_le_iff₀ (pow_pos π0 i), ← pow_succ'] at le
  obtain ⟨y, -, hy⟩ := fD_digit_eq_teichmuller f0 e
  rw [← sub_add_cancel c (π ^ i * t), map_add, map_mul, hy]
  exact add_mem (ih (i + 1) (by omega) (by omega) _ (sub_mem cW (mul_mem (pow_mem πW i) tW)) (sub_mem cL (mul_mem (pow_mem πL i) tL)) le)
    (mul_aD_mem_U (hn _ (pow_mem πE i) (by rw [norm_pow]; exact pow_le_pow_of_le_one π0.le π1.le ni)) _)

variable (p K) in
theorem small_term (k m : ℕ) : ∃ ε > 0, ∀ c ∈ AlgebraicUnramifiedField p K, ∀ y : Fl p, ‖c‖ * nF y ≤ ε → fD p c * aD p (tm y) ∈ U k m := by
  obtain ⟨ε, e, h⟩ := exists_fD_mem_U_of_norm_le p K k (m + k)
  refine ⟨_, mul_pos e (norm_p_padicComplex_pos (p := p)), fun c hc y l => ?_⟩
  obtain rfl | y0 := eq_or_ne y 0
  · rw [tm, WittVector.teichmuller_zero, map_zero, mul_zero]; exact zero_mem _
  obtain ⟨j, a, b⟩ := exists_nat_pow_near_of_lt_one (tiltNorm_pos y0) (tiltNorm_le_one₃ y) (norm_p_padicComplex_pos (p := p)) norm_p_lt
  have := U_mul (h (c * p ^ j) (mul_mem hc (pow_mem (natCast_mem _ p) j)) (le_of_mul_le_mul_right (le_trans (by
    rw [norm_mul, norm_pow, ← norm_algebraMap' ℂ_[p] (p : PadicAlgCl p), map_natCast, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left a.le (norm_nonneg _)) l) norm_p_padicComplex_pos)) (pow_mul_teichmuller_mem_U b k)
  rw [show fD p (c * p ^ j) * (p ^ k * aD p (tm y)) = p ^ j * (p ^ k * (fD p c * aD p (tm y))) by
    rw [map_mul, map_pow, map_natCast]; ring] at this
  exact U_cancel (U_cancel this)

variable (D R) in
def cst : R →+* D.holIn R := (Pi.constRingHom X ℂ_[p]).restrict R (D.holIn R) fun _ => Disc.const_mem

@[simp] theorem cst_apply (c : R) : (cst D R c).1 x = c := rfl

def Cont (ρ : ℝ) (ev : D.holIn R →+* BdRPlus p) : Prop :=
  ∀ k m, ∃ ε > 0, ∀ f : D.holIn R, (∀ y, D.rad y ≤ ρ → ‖f.1 y‖ ≤ ε) → ev f ∈ U k m

theorem Cont.tendsto {ev : D.holIn R →+* BdRPlus p} (c : Cont ρ ev) {α : Type} {l : Filter α} {g : α → D.holIn R} {f : D.holIn R}
    (h : ∀ ε > 0, ∀ᶠ a in l, ∀ y, D.rad y ≤ ρ → ‖(g a).1 y - f.1 y‖ ≤ ε) : Tendsto (fun a => ev (g a)) l (𝓝 (ev f)) :=
  tendsto_sub_nhds_zero_iff.1 <| tendsto_zero.2 fun k m =>
    let ⟨ε, e, c⟩ := c k m
    (h ε e).mono fun a h => by rw [← map_sub]; exact c _ h

theorem Cont.teich {ev : D.holIn R →+* BdRPlus p} (c : Cont ρ ev) (l : ρ < 1) (t : ∀ f, thD p (ev f) = f.1 x)
    (f : ℕ → D.holIn R) (y : Fl p) (hf : ∀ n, f (n + 1) ^ p = f n) (hy : IsTilt y fun n => (f n).1 x) : ev (f 0) = aD p (tm y) := by
  refine eq_teichmuller_of_tendsto (b := fun n => ev (f n)) (fun n => by rw [← map_pow, hf]) (fun n => by rw [t, isTilt_iff.1 hy]) ?_
  obtain ⟨B, hB⟩ := Disc.exists_bound (Disc.mem_hol (f 0).2) l
  have b : ∀ n y, D.rad y ≤ ρ → ‖(f n).1 y‖ ≤ max 1 B := fun n y h => by
    induction n with
    | zero => exact le_max_of_le_right (hB y h)
    | succ n ih =>
      rw [← hf, SubmonoidClass.coe_pow, Pi.pow_apply, norm_pow] at ih
      exact (le_total _ 1).elim le_max_of_le_left fun h => (le_self_pow₀ h hp.out.ne_zero).trans ih
  have := c.tendsto (g := fun n : ℕ => p ^ n * f n) (f := 0) (l := atTop) fun ε e =>
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt (p := p))).mul_const (max 1 B)).eventually_le_const
      (u := ε) (by rwa [zero_mul])).mono fun n h y hy => by
        simpa using (mul_le_mul_of_nonneg_left (b n y hy) (by positivity)).trans h
  simpa only [RingHom.map_mul, RingHom.map_pow, map_natCast, RingHom.map_zero] using this

variable (p K) in
def toW : AlgebraicUnramifiedField p K →+* CompletedUnramifiedField p K := (algebraMap (PadicAlgCl p) ℂ_[p]).restrict _ _ fun _ h => h

theorem Cont.const {ev : D.holIn (CompletedUnramifiedField p K) →+* BdRPlus p} (c : Cont ρ ev) (t : ∀ f, thD p (ev f) = f.1 x) (a : AlgebraicUnramifiedField p K) :
    ev (cst D _ (toW p K a)) = fD p a := by
  let s : ℚ_[p] →+* AlgebraicUnramifiedField p K := (algebraMap ℚ_[p] (PadicAlgCl p)).codRestrict _ fun a => Subring.mem_comap.2 (by
    rw [← IsScalarTower.algebraMap_apply, ← (IsAlgClosed.lift : Emb p K).commutes]; exact LF.emb_mem_Wf _ _)
  let g := ev.comp ((cst D _).comp (toW p K))
  have ct : Continuous (g.comp s) := continuous_iff_continuousAt.2 fun a => c.tendsto fun ε e =>
    (Metric.tendsto_nhds.1 (((continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp (continuous_algebraMap ℚ_[p] _)).tendsto a) ε e).mono
      fun b h _ _ => by rw [dist_eq_norm] at h; exact h.le
  have e : g.comp s = qD p := DFunLike.coe_injective ((Padic.denseRange_ratCast p).equalizer ct continuous_deRhamMap
    (congrArg DFunLike.coe (RingHom.ext_rat ((g.comp s).comp (Rat.castHom _)) ((qD p).comp (Rat.castHom _)))))
  obtain ⟨P, m, h⟩ := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a.1
  have z : P.eval₂ s a = 0 := Subtype.ext ((P.hom_eval₂ s (AlgebraicUnramifiedField p K).subtype a).trans h)
  have z := congrArg g z
  rw [P.hom_eval₂, e, map_zero] at z
  exact int_inj ⟨P, m, z⟩ (isIntegral_algClosureToBdRPlus _) (by rw [t, thetaBdR_algClosureToBdRPlus]; rfl)

theorem mon_root (a : ι → PInvertedNaturals p) (n : ℕ) : D.mon (ppow p (-(n + 1 : ℕ)) • a) ^ p = D.mon (ppow p (-n) • a) := by
  have : p • ppow p (-(n + 1 : ℕ)) = ppow p (-n) := Subtype.ext <| by
    change p • (p : ℚ) ^ (-(n + 1 : ℕ) : ℤ) = (p : ℚ) ^ (-n : ℤ)
    rw [nsmul_eq_mul, ← zpow_one_add₀ (NeZero.ne _)]; congr 1; omega
  ext x
  simp only [Pi.pow_apply, Disc.mon, ← Finset.prod_pow, ← AddChar.map_nsmul_eq_pow, Pi.smul_apply, smul_eq_mul, ← smul_mul_assoc, this]

theorem ppow_nil : ppow p (-(0 : ℕ)) = 1 := Subtype.ext (zpow_zero (p : ℚ))

variable (D x) in
theorem exists_monTilt : ∃ y : Multiplicative (ι → PInvertedNaturals p) →* Fl p, ∀ a, IsTilt (y (.ofAdd a)) fun n => D.mon (ppow p (-n) • a) x := by
  choose y h using fun a => exists_isTilt (r := fun n => D.mon (ppow p (-n) • a) x) (fun n => congrFun (mon_root a n) x)
    ((Disc.mem_int.1 (Disc.mon_mem _)).2 x)
  have e := fun a => isTilt_iff.1 (h a)
  refine ⟨⟨⟨fun a => y a.toAdd, tilt_ext_untilt_rt fun n => Subtype.ext ?_⟩, fun a b => tilt_ext_untilt_rt fun n => Subtype.ext ?_⟩, h⟩
  · simp [e, Ser.mon_zero]
  · simp [e, Ser.mon_add]

variable (D K) in
def ofPoly : AddMonoidAlgebra (AlgebraicUnramifiedField p K) (ι → PInvertedNaturals p) →+* D.holIn (CompletedUnramifiedField p K) :=
  AddMonoidAlgebra.liftNCRingHom ((cst D _).comp (toW p K))
    ⟨⟨fun a => ⟨D.mon a.toAdd, Disc.mon_mem _⟩, Subtype.ext Ser.mon_zero⟩, fun _ _ => Subtype.ext (Ser.mon_add _ _)⟩ fun _ _ => .all _ _

theorem ofPoly_single (a : ι → PInvertedNaturals p) (c : AlgebraicUnramifiedField p K) : ofPoly K D (.single a c) = cst D _ (toW p K c) * ⟨D.mon a, Disc.mon_mem a⟩ :=
  AddMonoidAlgebra.liftNCRingHom_single ..

theorem ofPoly_single_apply (a : ι → PInvertedNaturals p) (c : AlgebraicUnramifiedField p K) : (ofPoly K D (.single a c)).1 x = algebraMap (PadicAlgCl p) ℂ_[p] c.1 * D.mon a x := by
  rw [ofPoly_single]; rfl

theorem ofPoly_dense (f : D.holIn (CompletedUnramifiedField p K)) (l : ρ < 1) {ε : ℝ} (e : 0 < ε) : ∃ P, ∀ y, D.rad y ≤ ρ → ‖f.1 y - (ofPoly K D P).1 y‖ ≤ ε := by
  obtain ⟨g, hg, h⟩ := Disc.mem_holIn.1 f.2 ρ l ε e
  obtain ⟨P, hP⟩ : ∃ P, ∀ y, ‖g y - (ofPoly K D P).1 y‖ ≤ ε := by
    refine Ser.poly_ind (P := fun g => ∃ P, ∀ y, ‖g y - (ofPoly K D P).1 y‖ ≤ ε) (fun r hr a => ?_) (fun f g ⟨P, a⟩ ⟨Q, b⟩ => ⟨P + Q, fun y => ?_⟩) hg
    · obtain ⟨c, hc, l⟩ := approx_Wf hr e
      refine ⟨.single a ⟨c, hc⟩, fun y => ?_⟩
      rw [ofPoly_single_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((Disc.mem_int.1 (Disc.mon_mem _)).2 y)).trans l.le
    · rw [map_add, Subring.coe_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact Ser.add_le' (a y) (b y)
  exact ⟨P, fun y hy => by rw [← sub_add_sub_cancel _ (g y)]; exact Ser.add_le' (h y hy) (hP y)⟩

theorem exists_seq (f : D.holIn (CompletedUnramifiedField p K)) (l : ρ < 1) :
    ∃ P : ℕ → _, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y, D.rad y ≤ ρ → ‖(ofPoly K D (P n)).1 y - f.1 y‖ ≤ ε := by
  choose P h using fun n : ℕ => ofPoly_dense f l (Nat.one_div_pos_of_nat (n := n))
  exact ⟨P, fun ε e => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e).mono fun n l y hy =>
    (norm_sub_rev _ _).trans_le ((h n y hy).trans l)⟩

theorem Cont.mono {ev : D.holIn R →+* BdRPlus p} (c : Cont ρ ev) {ρ' : ℝ} (l : ρ ≤ ρ') : Cont ρ' ev := fun k m =>
  (c k m).imp fun _ h => ⟨h.1, fun f b => h.2 f fun y hy => b y (hy.trans l)⟩

theorem Cont.unique {ev ev' : D.holIn (CompletedUnramifiedField p K) →+* BdRPlus p} (c : Cont ρ ev) (c' : Cont ρ ev') (l : ρ < 1)
    (t : ∀ f, thD p (ev f) = f.1 x) (t' : ∀ f, thD p (ev' f) = f.1 x) : ev = ev' := RingHom.ext fun f => by
  obtain ⟨P, h⟩ := exists_seq f l
  refine tendsto_nhds_unique ((c.tendsto h).congr fun n => ?_) (c'.tendsto h)
  induction P n using AddMonoidAlgebra.induction_linear with
  | zero => simp only [RingHom.map_zero]
  | add _ _ a b => simp only [RingHom.map_add, a, b]
  | single a r =>
    obtain ⟨y, hy⟩ := exists_monTilt D x
    let g (n : ℕ) : D.holIn (CompletedUnramifiedField p K) := ⟨_, Disc.mon_mem (ppow p (-n) • a)⟩
    have hg : ∀ n, g (n + 1) ^ p = g n := fun n => Subtype.ext (mon_root a n)
    have e := (c.teich l t g _ hg (hy a)).trans (c'.teich l t' g _ hg (hy a)).symm
    simp only [g, ppow_nil, one_smul] at e
    rw [ofPoly_single, map_mul, map_mul, c.const t, c'.const t', e]

theorem extend_sup {A H : Type} [CommRing A] [CommRing H] (v : H →+* (X → ℂ_[p])) (Z : X → Prop) (i : A →+* H) (e : A →+* BdRPlus p)
    (b : ∀ f, ∃ B, ∀ y, Z y → ‖v f y‖ ≤ B) (d : ∀ f, ∀ ε > 0, ∃ a, ∀ y, Z y → ‖v f y - v (i a) y‖ ≤ ε)
    (h : ∀ k m, ∃ ε > 0, ∀ a, (∀ y, Z y → ‖v (i a) y‖ ≤ ε) → e a ∈ U k m) :
    ∃ g : H →+* BdRPlus p, (∀ k m, ∃ ε > 0, ∀ f, (∀ y, Z y → ‖v f y‖ ≤ ε) → g f ∈ U k m) ∧ ∀ a, g (i a) = e a := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  choose B hB using b
  let w : H →+* BoundedContinuousFunction (Subtype Z) ℂ_[p] := .mk'
    ⟨⟨fun f => .ofNormedAddCommGroupDiscrete (fun y => v f y) (B f) fun y => hB f y y.2, by ext; simp⟩, fun _ _ => by ext; simp⟩
    fun _ _ => by ext; simp
  let _ := SeminormedRing.induced H _ w
  have n : ∀ (f : H), ∀ ε > 0, ‖f‖ ≤ ε ↔ ∀ y, Z y → ‖v f y‖ ≤ ε := fun f ε e => ((w f).norm_le e.le).trans Subtype.forall
  obtain ⟨g, c, e⟩ := extend i e (Metric.denseRange_iff.2 fun f ε e => (d f _ (half_pos e)).imp fun a h =>
    lt_of_le_of_lt (by rwa [dist_eq_norm, n _ _ (half_pos e), map_sub]) (half_lt_self e))
    fun k m => (h k m).imp fun ε h => ⟨h.1, fun a l => h.2 a ((n _ _ h.1).1 l)⟩
  exact ⟨g, fun k m => (Metric.nhds_basis_closedBall.eventually_iff.1 (tendsto_zero.1 (c.tendsto' 0 0 g.map_zero) k m)).imp fun ε h =>
    ⟨h.1, fun f l => h.2 (mem_closedBall_zero_iff.2 ((n _ _ h.1).2 l))⟩, e⟩

variable (K D x) in
theorem exists_lift : ∃ ev : D.holIn (CompletedUnramifiedField p K) →+* BdRPlus p, Cont (D.rad x) ev ∧ ∀ f, thD p (ev f) = f.1 x := by
  obtain ⟨y, hy⟩ := exists_monTilt D x
  have u : ∀ a, ((y (.ofAdd a)).untilt : ℂ_[p]) = D.mon a x := fun a => by simpa only [tiltRoot_zero, ppow_nil, one_smul] using isTilt_iff.1 (hy a) 0
  obtain ⟨e, he⟩ : ∃ e : AddMonoidAlgebra (AlgebraicUnramifiedField p K) (ι → PInvertedNaturals p) →+* BdRPlus p, ∀ a c, e (.single a c) = fD p c.1 * aD p (tm (y (.ofAdd a))) :=
    ⟨AddMonoidAlgebra.liftNCRingHom ((fD p).comp (AlgebraicUnramifiedField p K).subtype) ((aD p).toMonoidHom.comp ((WittVector.teichmuller p).comp y)) fun _ _ => .all _ _,
      fun _ _ => AddMonoidAlgebra.liftNCRingHom_single ..⟩
  obtain ⟨g, c, hg⟩ : ∃ g, Cont (D.rad x) g ∧ ∀ P, g (ofPoly K D P) = e P := by
    refine extend_sup (D.holIn (CompletedUnramifiedField p K)).subtype (D.rad · ≤ D.rad x) (ofPoly K D) e (fun f => Disc.exists_bound (Disc.mem_hol f.2) (D.rad_lt x))
      (fun f _ => ofPoly_dense f (D.rad_lt x)) fun k m => (small_term p K k m).imp fun ε h => ⟨h.1, fun P l => ?_⟩
    obtain ⟨s, c, rfl⟩ : ∃ (s : Finset _) (c : _ → AlgebraicUnramifiedField p K), ∑ a ∈ s, .single a (c a) = P := ⟨_, _, P.sum_coeff_single⟩
    rw [map_sum]
    refine sum_mem fun a ha => ?_
    rw [he]
    refine h.2 _ (c a).2 _ ?_
    rw [nF, u, ← norm_algebraMap' ℂ_[p] (c a).1, ← norm_mul]
    refine Ser.term_le (c := fun a => algebraMap (PadicAlgCl p) ℂ_[p] (c a).1) (s.erase a) a (Finset.notMem_erase _ _) (fun z hz => ?_) le_rfl
    rw [Finset.add_sum_erase s (fun a => algebraMap (PadicAlgCl p) ℂ_[p] (c a).1 * D.mon a z) ha]
    have := l z hz
    rw [map_sum, map_sum] at this
    simpa only [Finset.sum_apply, Subring.subtype_apply, ofPoly_single_apply] using this
  refine ⟨g, c, fun f => ?_⟩
  obtain ⟨P, h⟩ := exists_seq f (D.rad_lt x)
  refine tendsto_nhds_unique (f := fun n => (ofPoly K D (P n)).1 x) (((continuous_theta_deRham.tendsto _).comp (c.tendsto h)).congr fun n => ?_)
    (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (h ε e).mono fun n h => mem_closedBall_iff_norm.2 (h x le_rfl))
  rw [Function.comp_apply, hg]
  induction P n using AddMonoidAlgebra.induction_linear with
  | zero => simp only [RingHom.map_zero]; rfl
  | add _ _ a b => simp only [RingHom.map_add, a, b]; rfl
  | single a r => rw [he, map_mul, thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, u, ofPoly_single_apply, PadicComplex.coe_eq]

end ReciprocityPeriods

namespace Disc
open ReciprocityPeriods

@[irreducible] def lift (D : Disc p ι X) (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (x : X) :
    D.holIn (CompletedUnramifiedField p K) →+* BdRPlus p := (exists_lift K D x).choose

theorem lift_cont : ReciprocityPeriods.Cont (D.rad x) (D.lift K x) := by unfold lift; exact (exists_lift K D x).choose_spec.1
theorem theta_lift_eq (f : D.holIn (CompletedUnramifiedField p K)) : thD p (D.lift K x f) = f.1 x := by unfold lift; exact (exists_lift K D x).choose_spec.2 f
theorem lift_teich (f : ℕ → D.holIn (CompletedUnramifiedField p K)) (y : Fl p) (hf : ∀ n, f (n + 1) ^ p = f n) (hy : IsTilt y fun n => (f n).1 x) :
    D.lift K x (f 0) = aD p (tm y) := lift_cont.teich (D.rad_lt x) theta_lift_eq f y hf hy
theorem lift_const (a : PadicAlgCl p) (h : (a : ℂ_[p]) ∈ CompletedUnramifiedField p K) : D.lift K x ⟨_, const_mem h⟩ = fD p a := lift_cont.const theta_lift_eq ⟨a, h⟩

theorem eq_lift {ev : D.holIn (CompletedUnramifiedField p K) →+* BdRPlus p} (c : ReciprocityPeriods.Cont ρ ev) (l : ρ < 1) (t : ∀ f, thD p (ev f) = f.1 x) : ev = D.lift K x :=
  (c.mono (le_max_left _ _)).unique (lift_cont.mono (le_max_right _ _)) (max_lt l (D.rad_lt x)) t theta_lift_eq

theorem lift_comp {E : Disc p κ Y} {φ : X → Y} (h : D.IsMor E (CompletedUnramifiedField p K) φ) (f : E.holIn (CompletedUnramifiedField p K)) : D.lift K x (h.hom f) = E.lift K (φ x) f := by
  obtain ⟨ρ, l, hρ⟩ := h.rad_le (D.rad_lt x)
  rw [← eq_lift (ev := (D.lift K x).comp h.hom) (x := φ x) (fun k m => (lift_cont (D := D) (K := K) (x := x) k m).imp fun ε c =>
    ⟨c.1, fun f b => c.2 (h.hom f) fun y hy => b _ (hρ y hy)⟩) l fun f => theta_lift_eq (h.hom f), RingHom.comp_apply]

theorem isLift_lift : D.IsLift (CompletedUnramifiedField p K) x (D.lift K x) := by
  refine ⟨fun f => hasTheta_iff.2 (theta_lift_eq f), lift_teich, fun ρ l k => ?_⟩
  obtain ⟨ε, e, h⟩ := (lift_cont (K := K)).mono l.le k 0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one e (PadicHodge.norm_p_lt (p := p))
  refine ⟨m, fun f b => ?_⟩
  obtain ⟨r, d, e⟩ := h (p ^ m * f) fun y hy => by simpa using (mul_le_of_le_one_right (by positivity) (b y hy)).trans hm.le
  rw [map_mul, map_pow, map_natCast] at e
  exact ⟨r, by rw [ReciprocityPeriods.ker_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, e, ainfToDeRham_eq_aD]; exact ⟨d, by ring⟩⟩

theorem IsLift.eq {ev : D.holIn (CompletedUnramifiedField p K) →+* BdRPlus p} (h : D.IsLift (CompletedUnramifiedField p K) x ev) : ev = D.lift K x := by
  obtain ⟨ρ, a, l⟩ := exists_between (D.rad_lt x)
  refine eq_lift (fun k m => ?_) l fun f => hasTheta_iff.1 (h.theta f)
  obtain ⟨n, hn⟩ := h.cont ρ a k
  have pos := pow_pos (norm_p_padicComplex_pos (p := p)) (m + n)
  have u : IsUnit (p : CompletedUnramifiedField p K) := .of_mul_eq_one ⟨_, LF.inv_mem_Wf (natCast_mem _ p)⟩ (Subtype.ext (mul_inv_cancel₀ p_ne_zero))
  refine ⟨_, pos, fun f b => ?_⟩
  obtain ⟨g, rfl⟩ := ((u.map (ReciprocityPeriods.cst D _)).pow (m + n)).dvd (a := f)
  obtain ⟨r, h⟩ := hn g fun y hy => (mul_le_iff_le_one_right pos).1 (by simpa using b y hy)
  rw [ReciprocityPeriods.ker_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ainfToDeRham_eq_aD] at h
  obtain ⟨d, e⟩ := h
  exact ⟨r, p ^ m * d, by rw [map_mul, map_pow, map_natCast, map_natCast]; linear_combination p ^ m * e⟩

end Disc
end ArtinSoluble.C.Rec
