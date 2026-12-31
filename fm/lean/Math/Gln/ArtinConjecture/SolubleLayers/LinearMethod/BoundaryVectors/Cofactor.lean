import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.HolomorphicSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.WeilPairing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.CofactorAlgebra
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Remainder
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] (𝔈 : Curve p) {ι : Type} [Fintype ι] [DecidableEq ι] {ω : Q2 p} {o : ι}
  {γ : ι → Matrix ι ι (Q2 p)} {t : ℝ}
  {R : Type} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R]

theorem IsThin.exists_cof (h : IsThin ω o γ) (j : Z2 p →+* R) (hj : ∀ z, ‖j z‖ ≤ 1) (T : Rˣ) (h0 : 0 < t) (h1 : t < 1)
    (hT : ‖(T : R)‖ ≤ t) (hT' : ‖((T⁻¹ : Rˣ) : R)‖ ≤ t⁻¹) (hp : ‖(p : R)‖ ≤ t ^ p ^ 3) {ρ} (eρ : ρ = radii p ι (t ^ (3 / 4 : ℝ))) :
    ∃ c, Symbol.IsCof (BanachLaurentSeries.reg R ρ) (fun i => ofInt (𝔈.disc _) ρ j (WeilPairingCoordinate 𝔈 ω γ i) - centre o (BanachLaurentSeries.const ρ T.1) i) c ∧
      ∀ i k, ‖c i k‖ ≤ (t ^ p ^ 3)⁻¹ := by
  have p7 := h.seven
  have p0 : p ≠ 0 := by omega
  have hρ : IsRad ρ := eρ ▸ isRad_radii (by positivity) (Real.rpow_lt_one h0.le h1 (by norm_num))
  have p1 : ‖(p : R)‖ < 1 := hp.trans_lt (pow_lt_one₀ h0.le h1 (NeZero.ne _))
  obtain ⟨r, r0, r1, rfl⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ (4 * (p + 1)) = t :=
    ⟨_, by positivity, Real.rpow_lt_one h0.le h1 (by positivity), Real.rpow_inv_natCast_pow h0.le (by positivity)⟩
  have ρe (i) : ρ i = r ^ (Sum.elim (fun _ => 3 * p) (fun _ => 3) i : ℝ) := by
    rcases i with i | i <;> simp only [eρ, radii, Sum.elim_inl, Sum.elim_inr, ← Real.rpow_natCast, ← Real.rpow_mul r0.le] <;>
      exact congrArg _ (by push_cast; field_simp)
  obtain ⟨w, w1, w2⟩ : ∃ w : Z2 p, inc w = unramifiedQuadraticInclusion ω ∧ w ^ (p - 1) = -1 := by
    have e : ω.1 ^ (p - 1) = -1 := congrArg Subtype.val h.pow
    exact ⟨⟨ω, ω.2, (pow_le_one_iff_of_nonneg (norm_nonneg ω.1) (n := p - 1) (by omega)).1 (by rw [← norm_pow, e]; simp)⟩, rfl, Subtype.ext e⟩
  obtain ⟨d, hd⟩ : ∃ d : Z2 p, 2 * d = 1 := by
    have : ‖((2 : ℕ) : PadicAlgCl p)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff, Nat.coprime_primes Fact.out Nat.prime_two]; omega
    exact ⟨⟨((2 : ℕ) : PadicAlgCl p)⁻¹, inv_mem (natCast_mem _ _), by rw [norm_inv, this, inv_one]⟩, Subtype.ext (mul_inv_cancel₀ (by simp : ((2 : ℕ) : PadicAlgCl p) ≠ 0))⟩
  obtain ⟨Φ, hΦ⟩ := hρ.exists_ofInt (𝔈.disc _) hj p1
  let m (i : ι ⊕ ι) (a : ℚ) : BanachLaurentSeries R ρ := BanachLaurentSeries.single ρ (Pi.single i a) 1
  have mm (i a b) : m i a * m i b = m i (a + b) := by simp [m, BanachLaurentSeries.single_mul, Pi.single_add]
  have m0 (i) : m i 0 = 1 := by simp [m]
  have mp (i a) (n : ℕ) : m i a ^ n = m i (n * a) := by induction n with
    | zero => simp [m0]
    | succ n ih => simp [pow_succ, ih, mm, add_mul]
  have mn (i a) : ‖m i a‖ = ρ i ^ (a : ℝ) := by
    rw [BanachLaurentSeries.norm_single, radiusWeight_eq_prod ρ hρ.pos, Fintype.prod_eq_single i] <;> simp +contextual
  have mS (i k) {a} (c : k = i → 0 ≤ a) : m i a ∈ BanachLaurentSeries.reg R ρ k := BanachLaurentSeries.single_mem (by by_cases e : k = i <;> simp [e, c]) _
  have (i) (e : ℤ) : ∃ V : (𝔈.disc (ι ⊕ ι)).holIn (W2 p), Φ V = m i (p ^ e) ∧ ∀ x, V.1 x = 𝔈.D.T (x i) () (ppow p e) :=
    ⟨⟨_, Disc.mon_mem (Pi.single i (ppow p e))⟩, by
      rw [hΦ, hρ.ofInt_mon hj p1]
      exact congrArg (BanachLaurentSeries.single ρ · 1) (funext fun k => by by_cases c : k = i <;> simp [rat, c, ppow]), congrFun (Div.mon_single _ _)⟩
  choose V V1 V2 using this
  have est (f : (𝔈.disc (ι ⊕ ι)).holIn (W2 p)) (H : ∀ t : ℝ, 0 < t → t < 1 → ∀ x ∈ box (𝔈.disc _) (radii p ι t), ‖f.1 x‖ ≤ max (p : ℝ)⁻¹ (t ^ 2)) :
      ‖Φ f‖ ≤ r ^ (6 * (p + 1)) := by
    rw [hΦ]
    refine (hρ.norm_ofInt_le hj p1 f.2 (by positivity) fun s hs x hx => ?_).trans (max_le (hp.trans ?_) le_rfl)
    · refine (H (r ^ (3 * (p + 1) * s)) (by positivity) (Real.rpow_lt_one r0.le r1 (by positivity)) x fun i => (hx i).trans_eq ?_).trans_eq (congrArg _ ?_)
      rcases i with i | i
      all_goals
        simp only [ρe, radii, Sum.elim_inl, Sum.elim_inr, ← Real.rpow_natCast, ← Real.rpow_mul r0.le]
        exact congrArg _ (by push_cast; field_simp <;> ring)
    · rw [← pow_mul]; exact pow_le_pow_of_le_one r0.le r1.le (by nlinarith only [Nat.pow_le_pow_left p7 3])
  have (e : ℤ) (l) : ∃ M : (𝔈.disc (ι ⊕ ι)).holIn (W2 p), Φ M = thin o (fun i => m (.inl i) (p ^ (-e))) (fun i => m (.inr i) (p ^ e)) l ∧
      ∀ x, M.1 x = thin o (fun i => 𝔈.D.T (x (.inl i)) () (ppow p (-e))) (fun i => 𝔈.D.T (x (.inr i)) () (ppow p e)) l :=
    ⟨thin o (fun i => V (.inl i) (-e)) (fun i => V (.inr i) e) l, by simp only [BoundaryCofactorAlgebra.map_thin, V1], fun x => by
      simp only [← V2, thin]; split_ifs <;> rfl⟩
  choose M M1 M2 using this
  have cm := BanachLaurentSeries.const_mem (R := R) (ρ := ρ)
  refine BoundaryCofactorAlgebra.exists_cof _ BanachLaurentSeries.isClosed_reg r0 r1 (T' := BanachLaurentSeries.const ρ T⁻¹.1) (ω := BanachLaurentSeries.const ρ (j w)) (h := BanachLaurentSeries.const ρ (j d))
    (ξ := fun i => m (.inl i) (p : ℚ)⁻¹) (y := fun i => m (.inr i) 1) (z := fun i => m i (-(p * p)))
    (fun k => ⟨cm _ _, cm _ _, cm _ _, cm _ _, fun _ => mS _ _ (by simp), fun _ => mS _ _ (by simp)⟩)
    (fun i => hρ.ofInt_mem hj p1 (weil_mem 𝔈 _)) (fun i k c => mS _ _ fun e => (c e).elim) (by simp [hj]) (by simp [hj])
    (fun i => hρ.norm_ofInt_le_one hj p1 (weil_mem 𝔈 _)) (by rw [← map_mul, T.inv_mul, map_one]) (by rw [← map_pow, ← map_pow, w2]; simp)
    (by simpa [map_ofNat] using congrArg (fun x => BanachLaurentSeries.const ρ (j x)) hd) (by simpa) (by simpa)
    (by rwa [← map_natCast (BanachLaurentSeries.const (R := R) ρ), BanachLaurentSeries.norm_const]) (fun i => ?_) (fun i => ?_)
    (fun i => ⟨by simp [mp, mm, m0, p0], ?_⟩) (fun i => ⟨by simp [mp, mm, m0], ?_⟩) (fun l => ?_) fun l => ?_
  iterate 4
    simp only [mn, ρe, Sum.elim_inl, Sum.elim_inr, ← Real.rpow_natCast, ← Real.rpow_mul r0.le, ← Real.rpow_neg r0.le]
    exact (congrArg _ (by push_cast; field_simp)).le
  · have := est (⟨WeilPairingCoordinate 𝔈 ω γ (.inl l), weil_mem 𝔈 _⟩ - 1 - (M 0 l + M 1 l)) fun t a b x hx => by
      have := (h.norm_weilPairing_sub_dominant_terms_le 𝔈 a b hx l).1
      simp only [← M2] at this; exact this
    rw [Φ.map_sub, Φ.map_sub, Φ.map_add, Φ.map_one, M1, M1, hΦ] at this
    simpa [mp, p0] using this
  · have := est (⟨WeilPairingCoordinate 𝔈 ω γ (.inr l), weil_mem 𝔈 _⟩ - 1 - ⟨fun _ => inc w, Disc.const_mem ⟨w, w.2, rfl⟩⟩ * (M 0 l - M 1 l)) fun t a b x hx => by
      have := (h.norm_weilPairing_sub_dominant_terms_le 𝔈 a b hx l).2
      simp only [← M2, ← w1] at this; exact this
    rw [Φ.map_sub, Φ.map_sub, Φ.map_mul, Φ.map_sub, Φ.map_one, M1, M1, hΦ, hΦ] at this
    simpa [mp, p0, hρ.ofInt_const hj p1] using this

theorem IsThin.exists_kernel (h : IsThin ω o γ) (j : Z2 p →+* R) (hj : ∀ z, ‖j z‖ ≤ 1) (T : Rˣ) (h0 : 0 < t) (h1 : t < 1)
    (hT : ‖(T : R)‖ ≤ t) (hT' : ‖((T⁻¹ : Rˣ) : R)‖ ≤ t⁻¹) (hp : ‖(p : R)‖ ≤ t ^ p ^ 3) {g}
    (hg : g ∈ (𝔈.disc (ι ⊕ ι)).holIn (W2 p)) :
    ∃ κ : (ι ⊕ ι →₀ ℕ) → Pole p (ι ⊕ ι) → R, (∀ m, Null (κ m)) ∧
      (∀ m a, ‖κ m a‖ ≤ (t ^ p ^ 3)⁻¹ ^ (Fintype.card (ι ⊕ ι) + m.degree)) ∧
      ∀ (φ : R →+* ℂ_[p]) (s : ℝ), 0 < s → (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) → φ.comp j = inc →
        IsWeilKernel 𝔈 ω o γ (φ T) g fun m a => φ (κ m a) := by
  obtain ⟨c, c1, c2⟩ := h.exists_cof 𝔈 j hj T h0 h1 hT hT' hp rfl
  have rad {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : IsRad (radii p ι (t ^ (3 / 4 : ℝ))) := isRad_radii (by positivity) (Real.rpow_lt_one h0.le h1 (by norm_num))
  have ρ := rad h0 h1
  have p1 : ‖(p : R)‖ < 1 := hp.trans_lt (pow_lt_one₀ h0.le h1 (NeZero.ne _))
  use fun m a => BanachLaurentSeries.pp a (ofInt (𝔈.disc (ι ⊕ ι)) (radii p ι (t ^ (3 / 4 : ℝ))) j g * Symbol.kap c m)
  have g1 := ρ.norm_ofInt_le_one hj p1 hg
  have k1 := BoundaryCofactorAlgebra.norm_kap (B := (t ^ p ^ 3)⁻¹) (by positivity) c2
  refine ⟨fun m => ρ.null_principalPart _, fun m a => ?_, fun φ s hs hφ e => ?_⟩
  · have := norm_mul_le_of_le g1 (k1 m)
    rw [one_mul] at this
    exact (ρ.norm_principalPart_le a _).trans this
  have nT : ‖φ T‖ = t ^ s := le_antisymm ((hφ _).trans (by gcongr)) (by
    have := (hφ _).trans (Real.rpow_le_rpow (norm_nonneg _) hT' hs.le)
    rwa [map_units_inv, norm_inv, Real.inv_rpow h0.le, inv_le_inv₀ (norm_pos_iff.2 (T.isUnit.map φ).ne_zero) (by positivity)] at this)
  rw [IsWeilKernel, nT]
  have ρ' := rad (by positivity) (Real.rpow_lt_one h0.le h1 hs)
  obtain ⟨Φ, Φ1, Φ2⟩ := BanachLaurentSeries.exists_map (ρ' := radii p ι ((t ^ s) ^ (3 / 4 : ℝ))) ρ.pos φ hs hφ (by
    rintro (_ | _) <;> simp only [radii, Sum.elim_inl, Sum.elim_inr, ← Real.rpow_mul h0.le] <;> ring_nf)
  have fn {f} (hf : f ∈ (𝔈.disc (ι ⊕ ι)).holIn (W2 p)) : Φ (ofInt (𝔈.disc _) _ j f) = ofFun (𝔈.disc _) _ f := BanachLaurentSeries.ext fun a => by
    rw [Φ2, ρ.coeff_ofInt hj p1 hf, ρ'.coeff_ofFun (Disc.mem_hol hf), ← φ.comp_apply, e]
    obtain ⟨x, m, k⟩ : extend rat ((𝔈.disc _).coeff f) 0 a ∈ W2 p := by
      unfold extend; split_ifs
      exacts [Disc.coeff_mem IsRingOfIntegersOfClosed.closed hf _, zero_mem _]
    exact invFun_eq ⟨⟨x, m⟩, k⟩
  have c3 := c1.map (S := BanachLaurentSeries.reg ℂ_[p] _) Φ fun k x hx a ha => by rw [Φ2, hx a ha, map_zero]
  refine ⟨c.map Φ, (congrArg (fun u => Symbol.IsCof (BanachLaurentSeries.reg ℂ_[p] _) u (c.map Φ)) (funext fun i => ?_)).mp c3,
    fun i k => (Φ1 _).trans ((Real.rpow_le_rpow (norm_nonneg _) (c2 i k) hs.le).trans_eq ?_), fun m a => ?_⟩
  · obtain ⟨F, hF⟩ := ρ'.exists_ofFun (𝔈.disc _)
    have w : WeilPairingCoordinate 𝔈 ω γ i ∈ _ := weil_mem 𝔈 _
    have := map_sub F ⟨_, Disc.mem_hol w⟩ ⟨fun _ => centre o (φ T) i, Disc.const_mem trivial⟩
    rw [hF, hF, hF] at this
    refine Eq.trans ?_ this.symm
    have : Φ (BanachLaurentSeries.const _ T.1) = BanachLaurentSeries.const _ (φ T) := BanachLaurentSeries.ext fun a => by simp [Φ2, BanachLaurentSeries.const_eq, apply_ite φ]
    simp only [comp, map_sub, fn w, ρ'.ofFun_const, centre]
    split_ifs <;> simp [this]
  · rw [Real.inv_rpow (by positivity), Real.rpow_pow_comm h0.le]
  · rw [← fn hg, ← BoundaryCofactorAlgebra.map_kap, ← map_mul, Φ2]

end ArtinSoluble.L.Vec
