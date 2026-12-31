import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField Multiplicative
open ProPGrothendieck.CurveTowers.F (IsSmoothWithCoordinate s0_holds kummerNormalForm_of st_of et_of kummerBound_le)
open ProPGrothendieck.CurveTowers.T.L (section12_lemma2 section12_lemma19 LocalGaloisTower)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition f1_n1 f1_n2)
open AbsoluteGrothendieck.L0 (Qb)

theorem pow_le_mul_max_pow_of_inv_mul_pow_le {p : ℕ} (hp : 1 ≤ p) {a a' Z : ℝ} (a0 : 0 ≤ a)
    (h : ((p : ℝ)⁻¹ * a') ^ p ≤ a * max ((p : ℝ)⁻¹ * Z) ((p : ℝ)⁻¹ * a) ^ (p - 1)) :
    a' ^ p ≤ p * max a Z ^ p := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have P0 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have q0 : (0 : ℝ) < (((r + 1 : ℕ) : ℝ))⁻¹ := inv_pos.2 P0
  rw [Nat.add_sub_cancel, ← mul_max_of_nonneg _ _ q0.le, max_comm, mul_pow, mul_pow] at h
  have m0 : 0 ≤ max a Z := a0.trans (le_max_left _ _)
  have h1 : a * max a Z ^ r ≤ max a Z ^ (r + 1) := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg m0 r)
  have h2 : (((r + 1 : ℕ) : ℝ))⁻¹ ^ r * ((((r + 1 : ℕ) : ℝ))⁻¹ * a' ^ (r + 1))
      ≤ (((r + 1 : ℕ) : ℝ))⁻¹ ^ r * max a Z ^ (r + 1) := by
    calc _ = (((r + 1 : ℕ) : ℝ))⁻¹ ^ (r + 1) * a' ^ (r + 1) := by ring
      _ ≤ a * ((((r + 1 : ℕ) : ℝ))⁻¹ ^ r * max a Z ^ r) := h
      _ = (((r + 1 : ℕ) : ℝ))⁻¹ ^ r * (a * max a Z ^ r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg q0.le r)
  have h3 := le_of_mul_le_mul_left h2 (pow_pos q0 r)
  rwa [inv_mul_le_iff₀ P0] at h3

variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q}
  {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK}

theorem valuation_derivation_eq_of_smooth_parameters (nv : NormalizedValueCondition p v) {L : IntermediateField (Qb p) T.KK} {s s' : T.KK} (h : IsSmoothWithCoordinate v D L s)
    (h' : IsSmoothWithCoordinate v D L s') : v (D s') = v (D s) :=
  (((s0_holds p T.KK v D L Y.odd nv.1 nv.2 s h).2 s' h'.1.1).2.1 h'.1.2.1).1 h'.1

theorem sz_step (nv : NormalizedValueCondition p v) (hi : ∀ d a, v (T.af d a) = v a) {V : Subgroup Y.Q}
    (oV : IsOpen (V : Set Y.Q)) {d : Y.Q} (hn : d ∈ Subgroup.normalizer (V : Set Y.Q))
    (hd : d ^ p ∈ V) {ζ' : Qb p} (hζ : IsPrimitiveRoot ζ' p) {y : T.KK}
    (yV : y ∈ fx (Qb p) T.af V) (y0 : y ≠ 0) (e : T.af d y = ζ' • y)
    (yU : y ^ p ∈ fx (Qb p) T.af (Subgroup.zpowers d ⊔ V)) {s s' : T.KK}
    (sU : IsSmoothWithCoordinate v D (fx (Qb p) T.af (Subgroup.zpowers d ⊔ V)) s) (sV : IsSmoothWithCoordinate v D (fx (Qb p) T.af V) s')
    {B : ℝ} (hB : v (p * D y / y) ≤ B) :
    (v (p : T.KK) * v (D s')) ^ p ≤ v (D s) * max B (v (p : T.KK) * v (D s)) ^ (p - 1) := by
  have s0 := s0_holds
  have nd := kummerNormalForm_of s0
  have st := st_of s0
  have et := et_of s0
  obtain ⟨q0, q1⟩ := H.val_prime_pos_and_lt_one nv
  obtain ⟨hv, hc⟩ := nv
  have sm : ∀ (c : Qb p) a, v (c • a) = ‖c‖ * v a := fun c a => by
    rw [Algebra.smul_def, map_mul, hc]
  have p1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.1.one_le
  have dL : ∀ z ∈ fx (Qb p) T.af (Subgroup.zpowers d ⊔ V), T.af d z = z := fun z h =>
    (section12_lemma19 T _ _).1 h _ ((le_sup_left : Subgroup.zpowers d ≤ _) (Subgroup.mem_zpowers d))
  have le : fx (Qb p) T.af (Subgroup.zpowers d ⊔ V) ≤ fx (Qb p) T.af V := fun z h =>
    (section12_lemma19 T _ _).2 fun x o => (section12_lemma19 T _ _).1 h x ((le_sup_right : V ≤ _) o)
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ :=
    nd p T.KK v D _ Y.odd hv hc s ζ' sU hζ (y ^ p) yU (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have w0 : y / g ≠ 0 := div_ne_zero y0 g0
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by
    rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 : T.af d (y / g) = ζ' • (y / g) := by rw [map_div₀, e, dL g hg, smul_div_assoc]
  have e4 := section12_lemma2 T oV hn hd hζ (div_mem yV (le hg)) w0 e3
  let σ : T.KK ≃ₐ[fx (Qb p) T.af (Subgroup.zpowers d ⊔ V)] T.KK :=
    AlgEquiv.ofRingEquiv (f := T.af d) fun m => dL _ m.2
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · have sm' := et p T.KK v D _ Y.odd hv hc s ζ' G (y / g) σ sU hζ hG vG e2 e3 (hi _)
    rw [e4] at sm'
    rw [valuation_derivation_eq_of_smooth_parameters ⟨hv, hc⟩ sm' sV]
    have := f1_n1 (p - 1) (v.nonneg (D s)) q0.le q1.le (le_max_right B (v (p : T.KK) * v (D s)))
    rwa [p1] at this
  · have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
    have smG : IsSmoothWithCoordinate v D (fx (Qb p) T.af (Subgroup.zpowers d ⊔ V)) G :=
      ((s0 p T.KK v D _ Y.odd hv hc s sU).2 G hG).2.2 h3
    obtain ⟨b1, -, b3, -⟩ := st p T.KK v D _ Y.odd hv hc ζ' η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _
      ⟨hζ, h1, h2, smG, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩
      e4.symm rfl
    rw [valuation_derivation_eq_of_smooth_parameters ⟨hv, hc⟩ sU smG, valuation_derivation_eq_of_smooth_parameters ⟨hv, hc⟩ sV b1] at b3
    have e5 : v (p : T.KK) * v (D s') = v (D s) * ‖η‖ ^ (p - 1) := by
      rw [b3]; field_simp
    have c1 : (p * D (y / g) / (y / g)) * (y / g) ^ p = η ^ p • D G := by
      have h := congrArg D e2
      rw [D.leibniz_pow, map_add, D.map_one_eq_zero, zero_add, D.map_smul] at h
      have hw : (y / g) ^ p = (y / g) ^ (p - 1) * (y / g) := by rw [← pow_succ, p1]
      rw [← h, hw]
      simp only [smul_eq_mul, nsmul_eq_mul]
      field_simp
    have c2 : v ((y / g) ^ p) ≤ 1 := by
      rw [e2]
      refine (hv _ _).trans (max_le v.map_one.le ?_)
      rw [sm, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ η0.le h2) (v.nonneg _) vG
    have c3 : ‖η‖ ^ p * v (D s) ≤ v (p * D (y / g) / (y / g)) := by
      have h := congrArg v c1
      rw [map_mul, sm, norm_pow, valuation_derivation_eq_of_smooth_parameters ⟨hv, hc⟩ sU smG] at h
      rw [← h]
      exact mul_le_of_le_one_right (v.nonneg _) c2
    have c4 : p * D (y / g) / (y / g) = p * D y / y - p * D g / g := by
      rw [D.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have c6 : v (p * D g / g) ≤ v (p : T.KK) * v (D s) :=
      (kummerBound_le sU hg g0 _).trans_eq (map_mul _ _ _)
    have c7 : v (p * D (y / g) / (y / g)) ≤ max B (v (p : T.KK) * v (D s)) := by
      rw [c4, sub_eq_add_neg]
      exact (hv _ _).trans (max_le_max hB (by rwa [v.map_neg]))
    have c8 : ‖η‖ ^ (p - 1 + 1) * v (D s) ≤ max B (v (p : T.KK) * v (D s)) := by
      rw [p1]; exact c3.trans c7
    have := f1_n2 (p - 1) (v.nonneg (D s)) η0.le c8
    rw [p1] at this
    rw [e5]; exact this
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
