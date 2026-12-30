import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Nullstellensatz.OpenPolydisc
noncomputable section
namespace ArtinSoluble.C.Rec.Null
open MvPolynomial IsLocalRing Filter Topology Disc IsUltrametricDist
variable {p : ℕ} [hp : Fact p.Prime] {ι σ τ Y : Type} [Fintype ι] {D : Disc p ι Y} {R : Subring ℂ_[p]}

variable (D R) in
def cst : R →+* D.holIn R := ((Pi.constRingHom Y _).comp R.subtype).codRestrict _ fun c => const_mem c.2
variable (D R) in
def atPt (x : Y) : D.holIn R →+* ℂ_[p] := (Pi.evalRingHom _ x).comp (D.holIn R).subtype
variable (D R) in
def ev (n : ℕ) : MvPolynomial ι R →+* D.holIn R := eval₂Hom (cst D R) fun i => D.var R i (ppow p (-n))

theorem ev_apply (n : ℕ) (F) (x : Y) : (ev D R n F).1 x = eval₂ R.subtype (fun i => D.T x i (ppow p (-n))) F :=
  eval₂_comp_left (atPt D R x) _ _ _

theorem const_poly {c : ℂ_[p]} (h : c ∈ R) : (fun _ => c) ∈ D.poly R := Subring.subset_closure (.inl ⟨c, h, rfl⟩)
theorem T_poly (i a) : (fun x => D.T x i a) ∈ D.poly R := by
  classical
  refine Subring.subset_closure (.inr ⟨Pi.single i a, funext fun x => ?_⟩)
  rw [mon, Fintype.prod_eq_single i fun j h => by simp [h], Pi.single_eq_same]

theorem eventually_ev {f} (hf : f ∈ D.poly R) : ∀ᶠ n in atTop, f ∈ ((D.holIn R).subtype.comp (ev D R n)).range := by
  induction hf using Subring.closure_induction with
  | zero => exact .of_forall fun _ => zero_mem _
  | one => exact .of_forall fun _ => one_mem _
  | add _ _ _ _ a b => filter_upwards [a, b] with _ using add_mem
  | mul _ _ _ _ a b => filter_upwards [a, b] with _ using mul_mem
  | neg _ _ a => filter_upwards [a] with _ using neg_mem
  | mem f h =>
    obtain ⟨c, h, rfl⟩ | ⟨a, rfl⟩ := h
    · exact .of_forall fun n => ⟨.C ⟨c, h⟩, funext fun x => by simp [ev_apply]⟩
    have (i : ι) : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, a i = m • ppow p (-n) := by
      obtain ⟨k, m, h⟩ := (a i).2
      filter_upwards [eventually_ge_atTop k] with n hn
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
      have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      refine ⟨m * p ^ l, Subtype.ext ?_⟩
      change _ = (m * p ^ l) • (p : ℚ) ^ (-(k + l : ℕ) : ℤ)
      rw [zpow_neg, zpow_natCast, nsmul_eq_mul]; push_cast; rw [← h]; field_simp; ring
    filter_upwards [eventually_all.2 this] with n h
    choose m hm using h
    exact ⟨∏ i, X i ^ m i, funext fun x => (ev_apply ..).trans (by
      simp only [mon, hm, AddChar.map_nsmul_eq_pow, eval₂_prod, eval₂_pow, eval₂_X])⟩

theorem ppow_pos (n : ℤ) : (0 : ℝ) < ((ppow p n : ℚ) : ℝ) := Rat.cast_pos.2 (zpow_pos (Nat.cast_pos.2 hp.out.pos) n)

theorem exists_pt (D : Disc p ι Y) (n : ℕ) (a : ι → ℂ_[p]) (h : ∀ i, ‖a i‖ < 1) : ∃ x, ∀ i, D.T x i (ppow p (-n)) = a i := by
  choose r hr using fun z : ℂ_[p] => IsAlgClosed.exists_pow_nat_eq z hp.out.pos
  choose t ht using fun i => (existsUnique_addChar (fun n => r^[n] (a i)) fun n => by rw [Function.iterate_succ_apply', hr]).exists
  have h1 i : t i 1 = a i := (congrArg _ (Subtype.ext (by simp [ppow]))).trans (ht i 0)
  obtain ⟨x, hx⟩ := D.surj (fun i => (t i).compAddMonoidHom (.mulLeft (ppow p n))) fun i => by
    change ‖t i (_ * 1)‖ < 1
    rw [mul_one, norm_addChar, h1]; exact Real.rpow_lt_one (norm_nonneg _) (h i) (ppow_pos _)
  refine ⟨x, fun i => ?_⟩
  rw [hx, ← h1]
  exact congrArg (t i) (Subtype.ext (by simp [ppow, hp.out.ne_zero]))

theorem dvd_of_le [IsRingOfIntegersOfClosed R] {a b : R} (h : ‖a.1‖ ≤ ‖b.1‖) : b ∣ a :=
  ⟨⟨_, IsRingOfIntegersOfClosed.div _ a.2 _ b.2 h⟩, Subtype.ext (mul_div_cancel_of_imp' fun e => by simpa [e] using h).symm⟩

theorem unit_iff [IsRingOfIntegersOfClosed R] {a : R} : IsUnit a ↔ 1 ≤ ‖a.1‖ := by
  refine ⟨fun u => ?_, fun h => isUnit_of_dvd_one (dvd_of_le (by simpa))⟩
  obtain ⟨b, h⟩ := u.exists_right_inv
  exact le_trans (by simpa using (congrArg (‖·.1‖) h).ge) (mul_le_of_le_one_right (norm_nonneg a.1) (IsRingOfIntegersOfClosed.le b.2))

local instance [IsRingOfIntegersOfClosed R] : ValuationRing R :=
  ValuationRing.iff_dvd_total.2 ⟨fun _ _ => (le_total _ _).imp dvd_of_le dvd_of_le⟩

theorem splits_of_monic_integers (P : Polynomial (padicComplexIntegers₄ p)) (m : P.Monic) : P.Splits :=
  splits (O := ValuationSubring.ofSubring (padicComplexIntegers₄ p) fun x => (le_total ‖x‖ 1).imp_right fun h => by
    simpa using inv_le_one_of_one_le₀ h) ℂ_[p] P m

theorem rel [IsRingOfIntegersOfClosed R] [Finite τ] (u v : τ → D.holIn R) (hu : ∀ k, (u k).1 ∈ D.poly R) (hv : ∀ k, (v k).1 ∈ D.poly R)
    (h : ∀ x (z : τ → ℂ_[p]), (∀ k, ‖z k‖ < 1) → ¬ ∀ k, (u k).1 x = (v k).1 x * z k) :
    ∃ (n : ℤ) (F : MvPolynomial (ι ⊕ τ) R), constantCoeff F = 1 ∧ ∀ (V : Type) [CommRing V] [IsDomain V]
      (φ : D.holIn R →+* V) (z : τ → V), (∀ k, φ (v k) ≠ 0) → (∀ k, φ (u k) = φ (v k) * z k) →
        eval₂ (φ.comp (cst D R)) (Sum.elim (fun i => φ (D.var R i (ppow p n))) z) F = 0 := by
  obtain ⟨n, hu, hv⟩ := ((eventually_all.2 fun k => eventually_ev (hu k)).and (eventually_all.2 fun k => eventually_ev (hv k))).exists
  choose U hU using hu
  choose W hW using hv
  simp only [RingHom.comp_apply, Subring.subtype_apply, Subtype.coe_inj] at hU hW
  simp only [← hU, ← hW] at h ⊢
  let _ := (Subring.inclusion (IsRingOfIntegersOfClosed.le (R := R))).toAlgebra
  have : IsLocalHom (algebraMap R (padicComplexIntegers₄ p)) := ⟨fun a h => by
    rw [unit_iff] at h ⊢; rwa [RingHom.algebraMap_toAlgebra, Subring.coe_inclusion] at h⟩
  have lt {a} (h : a ∈ maximalIdeal (padicComplexIntegers₄ p)) : ‖a.1‖ < 1 := not_le.1 fun e => h (unit_iff.2 e)
  obtain ⟨F, h1, hF⟩ := exists_rel (splits_of_monic_integers (p := p)) U W fun a z ha hz => by
    obtain ⟨x, hx⟩ := exists_pt D n (fun i => (a i).1) fun i => lt (ha i)
    have e (G) : (ev D R n G).1 x = (aeval a G).1 := by
      rw [ev_apply, aeval_def, ← Subring.subtype_apply, eval₂_comp_left]
      exact congrArg₂ (eval₂ · · G) (RingHom.ext fun _ => rfl) (funext hx)
    by_contra! H
    exact h x (fun k => (z k).1) (fun k => lt (hz k)) fun k => by
      rw [e, e, H, Subring.coe_mul]
  refine ⟨-n, F, h1, fun V _ _ φ z a b => ?_⟩
  have e1 : (ev D R n).comp MvPolynomial.C = cst D R := eval₂Hom_comp_C _ _
  have e2 : φ.comp (ev D R n) ∘ X = fun i => φ (D.var R i (ppow p (-n))) := funext fun i => congrArg φ (eval₂Hom_X' _ _ _)
  rw [← e1, ← e2, ← RingHom.comp_assoc]
  exact hF V (φ.comp (ev D R n)) z a b

theorem eventually_int {f} (hf : f ∈ D.poly ⊤) : ∀ᶠ c : ℂ_[p] in 𝓝 0, c • f ∈ D.poly (padicComplexIntegers₄ p) := by
  have hc (a : ℂ_[p]) : Tendsto (· * a) (𝓝 0) (𝓝 0) := (continuous_mul_const a).tendsto' _ _ (zero_mul _)
  have : f ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ_[p] ((D.poly (padicComplexIntegers₄ p)).toSubmonoid : Set (Y → ℂ_[p]))) := by
    refine (Subring.closure_le (t := (Algebra.adjoin ℂ_[p] _).toSubring)).2 ?_ hf
    rintro _ (⟨c, -, rfl⟩ | h)
    exacts [Subalgebra.algebraMap_mem _ c, Algebra.subset_adjoin (Subring.subset_closure (.inr h))]
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at this
  clear hf
  induction this using Submodule.span_induction with
  | mem f h =>
    filter_upwards [Metric.closedBall_mem_nhds 0 one_pos] with c hc
    exact mul_mem (const_poly (c := c) (by simpa using hc)) h
  | zero => simp
  | add _ _ _ _ a b => filter_upwards [a, b] with _; rw [smul_add]; exact add_mem
  | smul c _ _ a => simpa only [smul_smul] using (hc c).eventually a

theorem rel_top [Finite τ] (u v : τ → Y → ℂ_[p]) (hu : ∀ k, u k ∈ D.poly ⊤) (hv : ∀ k, v k ∈ D.poly ⊤)
    (h : ∀ x, ¬ ∀ k, ‖u k x‖ ≤ ‖v k x‖) :
    ∃ (n : ℤ) (F : MvPolynomial (ι ⊕ τ) (padicComplexIntegers₄ p)), constantCoeff F = 1 ∧ ∀ x, (∀ k, v k x ≠ 0) →
      eval₂ (padicComplexIntegers₄ p).subtype (Sum.elim (fun i => D.T x i (ppow p n)) fun k => u k x / v k x) F = 0 := by
  obtain ⟨c, hc, (c0 : c ≠ 0)⟩ := (((eventually_all.2 fun k => (eventually_int (hu k)).and (eventually_int (hv k))).filter_mono
    nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := {0}ᶜ))).exists
  obtain ⟨n, F, h1, hF⟩ := rel (fun k => ⟨_, poly_le (hc k).1⟩) (fun k => ⟨_, poly_le (hc k).2⟩) (fun k => (hc k).1)
    (fun k => (hc k).2) fun x z hz e => h x fun k => by
      rw [show u k x = v k x * z k by simpa [mul_assoc, c0] using e k, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hz k).le
  exact ⟨n, F, h1, fun x hx => hF _ (atPt D _ x) _ (fun k => mul_ne_zero c0 (hx k)) fun k => by
    change c * u k x = c * v k x * _
    rw [mul_assoc, mul_div_cancel₀ _ (hx k)]⟩

theorem exists_norm {a b : ℝ} (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1) : ∃ c : ℂ_[p], c ≠ 0 ∧ a < ‖c‖ ∧ ‖c‖ < b := by
  have b0 := ha.trans_lt h
  obtain ⟨w, w0, w1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one w0 ((div_lt_one b0).2 h)
  have n0 : n ≠ 0 := by rintro rfl; linarith
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (Nat.pos_of_ne_zero n0)
  rw [norm_pow] at hn w1
  have h1 := lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) hn
  have z0 := (div_nonneg ha b0.le).trans_lt h1
  obtain ⟨k, h2, h3⟩ := exists_nat_pow_near_of_lt_one b0 hb z0 ((pow_lt_one_iff_of_nonneg z0.le n0).1 w1)
  rw [div_lt_iff₀ b0] at h1
  exact ⟨z ^ (k + 1), pow_ne_zero _ (norm_pos_iff.1 z0), by rw [norm_pow, pow_succ]; nlinarith, by rwa [norm_pow]⟩

def QuotientSeminormLe (I : Submodule D.hol (Y → ℂ_[p])) (ρ : ℝ) (g : Y → ℂ_[p]) (r : ℝ) : Prop :=
  g ∈ D.hol ∧ ∃ h ∈ D.hol, g - h ∈ I ∧ ∀ x, D.rad x ≤ ρ → ‖h x‖ ≤ r

variable {I : Submodule D.hol (Y → ℂ_[p])} {ρ r s θ : ℝ} {g h w : Y → ℂ_[p]}

theorem QuotientSeminormLe.of (hg : g ∈ D.hol) (h : ∀ x, D.rad x ≤ ρ → ‖g x‖ ≤ r) : QuotientSeminormLe I ρ g r := ⟨hg, g, hg, by simp, h⟩
theorem QuotientSeminormLe.const (c : ℂ_[p]) : QuotientSeminormLe I ρ (fun _ => c) ‖c‖ := .of (const_mem trivial) fun _ _ => le_rfl
theorem QuotientSeminormLe.mono : QuotientSeminormLe I ρ g r → r ≤ s → QuotientSeminormLe I ρ g s := fun ⟨a, k, b, c, d⟩ h => ⟨a, k, b, c, fun x hx => (d x hx).trans h⟩
theorem QuotientSeminormLe.congr (a : QuotientSeminormLe I ρ g r) (e : ∀ x, g x = h x) : QuotientSeminormLe I ρ h r := funext e ▸ a
theorem QuotientSeminormLe.add : QuotientSeminormLe I ρ g r → QuotientSeminormLe I ρ h r → QuotientSeminormLe I ρ (g + h) r := fun ⟨a, k, b, c, d⟩ ⟨a', k', b', c', d'⟩ =>
  ⟨add_mem a a', _, add_mem b b', add_sub_add_comm g h k k' ▸ add_mem c c', fun x hx =>
    (norm_add_le_max _ _).trans (max_le (d x hx) (d' x hx))⟩
theorem QuotientSeminormLe.mul : QuotientSeminormLe I ρ g r → QuotientSeminormLe I ρ h s → QuotientSeminormLe I ρ (g * h) (r * s) := fun ⟨a, k, b, c, d⟩ ⟨a', k', b', c', d'⟩ =>
  ⟨mul_mem a a', _, mul_mem b b', by
    rw [show g * h - k * k' = g * (h - k') + k' * (g - k) by ring]
    exact add_mem (I.smul_mem ⟨g, a⟩ c') (I.smul_mem ⟨k', b'⟩ c), fun x hx => norm_mul_le_of_le (d x hx) (d' x hx)⟩
theorem QuotientSeminormLe.div (a : QuotientSeminormLe I ρ g r) (c : ℂ_[p]) : QuotientSeminormLe I ρ (fun x => g x / c) (r / ‖c‖) := by
  simp only [div_eq_mul_inv, ← norm_inv]; exact a.mul (.const _)

theorem QuotientSeminormLe.bounded (h1 : ρ < 1) (θ0 : 0 < θ) (θ1 : θ < 1) (hw : w ∈ D.hol) (z : Y → τ → ℂ_[p])
    (hz : ∀ k, QuotientSeminormLe I ρ (z · k) θ ∨ ∃ c, ‖c‖ ≤ θ ∧ ∀ x, z x k = c / w x) {F : MvPolynomial τ (padicComplexIntegers₄ p)}
    (F1 : constantCoeff F = 1) (hF : ∀ x, w x ≠ 0 → eval₂ (padicComplexIntegers₄ p).subtype (z x) F = 0) : ∃ B, ∀ n, QuotientSeminormLe I ρ (w ^ n) B := by
  have key (F : MvPolynomial τ (padicComplexIntegers₄ p)) : ∀ᶠ n in atTop, ∀ B ≥ 0, (∀ k ≤ n, QuotientSeminormLe I ρ (w ^ k) B) →
      QuotientSeminormLe I ρ (fun x => w x ^ n * (eval₂ (padicComplexIntegers₄ p).subtype (z x) F - (constantCoeff F).1)) (B * θ) := by
    induction F using MvPolynomial.induction_on with
    | C c => exact .of_forall fun n B h _ => by simpa using (QuotientSeminormLe.const 0).mono (by rw [norm_zero]; positivity)
    | add F G a b =>
      filter_upwards [a, b] with n a b B h k
      exact ((a B h k).add (b B h k)).congr fun x => by simp; ring
    | mul_X F i a =>
      have b : ∀ᶠ n in atTop, ∀ B ≥ 0, (∀ k ≤ n, QuotientSeminormLe I ρ (w ^ k) B) →
          QuotientSeminormLe I ρ (fun x => w x ^ n * eval₂ (padicComplexIntegers₄ p).subtype (z x) F) B := a.mono fun n a B h k =>
        (((a B h k).mono (mul_le_of_le_one_right h θ1.le)).add (((k n le_rfl).mul (.const (constantCoeff F).1)).mono
          (mul_le_of_le_one_right h (constantCoeff F).2))).congr fun x => by simp; ring
      obtain l | ⟨c, hc, e⟩ := hz i
      · exact b.mono fun n b B h k => ((b B h k).mul l).congr fun x => by simp; ring
      rw [← map_add_atTop_eq_nat 1, eventually_map]
      filter_upwards [b, eventually_ne_atTop 0] with n b n0 B h k
      refine ((b B h fun j _ => k j (by omega)).mul ((QuotientSeminormLe.const c).mono hc)).congr fun x => ?_
      by_cases hx : w x = 0
      · simp [hx, n0]
      · simp [e]; field_simp; ring
  obtain ⟨m, hm⟩ := eventually_atTop.1 (key (-F))
  have bd (n : ℕ) : ∀ᶠ B in atTop, QuotientSeminormLe I ρ (w ^ n) B := by
    obtain ⟨B, h⟩ := exists_bound (pow_mem hw n) h1
    exact (eventually_ge_atTop B).mono fun _ => (QuotientSeminormLe.of (pow_mem hw n) h).mono
  obtain ⟨B, B0, hB⟩ := ((eventually_gt_atTop 0).and ((Set.finite_Iic m).eventually_all.2 fun n _ => bd n)).exists
  refine ⟨B, fun n => ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih =>
  obtain hn | hn := le_or_gt n m
  · exact hB n hn
  have θi := (one_lt_inv₀ θ0).2 θ1
  obtain ⟨j, hj⟩ := (((tendsto_pow_atTop_atTop_of_one_lt θi).const_mul_atTop B0).eventually (bd n)).exists
  induction j with
  | zero => simpa using hj
  | succ j ij =>
    refine ij (((hm n hn.le (B * θ⁻¹ ^ (j + 1)) (by positivity) fun k hk => ?_).congr fun x => ?_).mono ?_)
    · obtain rfl | hk := hk.eq_or_lt
      exacts [hj, (ih k hk).mono (le_mul_of_one_le_right B0.le (one_le_pow₀ θi.le))]
    · by_cases hx : w x = 0
      · simp [hx, show n ≠ 0 by omega]
      · simp [hF x hx, F1]
    · rw [pow_succ, mul_assoc, inv_mul_cancel_right₀ θ0.ne']

theorem QuotientSeminormLe.add_pow (a : ∀ n, QuotientSeminormLe I ρ (w ^ n) r) (b : QuotientSeminormLe I ρ g 1) (n k : ℕ) : QuotientSeminormLe I ρ ((w + g) ^ n * w ^ k) r := by
  induction n generalizing k with
  | zero => simpa using a k
  | succ n ih => exact ((ih (k + 1)).add (((ih k).mul b).mono (mul_one r).le)).congr (congrFun (by ring))

end ArtinSoluble.C.Rec.Null
