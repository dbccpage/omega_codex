import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_eq_primitiveRoot_pow_mul_of_pow_eq₃ {F : Type*} [Field F] {ζ A B : F} {n : ℕ} (hn : n ≠ 0) (hζ : IsPrimitiveRoot ζ n) (hB : B ≠ 0) (h : A ^ n = B ^ n) :
    ∃ b : ℕ, A = ζ ^ b * B := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one (ξ := A / B) (by rw [div_pow, h, div_self (pow_ne_zero _ hB)])
  exact ⟨b, by rw [hb, div_mul_cancel₀ _ hB]⟩

theorem algEquiv_pow_apply_eq_pow_mul₂ {K F : Type*} [Field K] [Field F] [Algebra K F] (g : F ≃ₐ[K] F) {η A : F} (hη : g η = η) (h : g A = η * A) (a : ℕ) :
    (g ^ a) A = η ^ a * A := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hη, h]; ring

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u : F}

theorem galois_fixes_coordinate (γ : GaloisGroupOverLine k u) : γ u = u := γ.commutes ⟨u, mem_adjoin_simple_self k u⟩

theorem galois_fixes_algebraMap_of_mem (γ : GaloisGroupOverLine k u) {c : Qb p} (hc : c ∈ k) : γ (algebraMap _ F c) = algebraMap _ F c :=
  γ.commutes ⟨_, (k⟮u⟯).algebraMap_mem ⟨c, hc⟩⟩

theorem sq_mem_inertiaSetOfConstants {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {s : GaloisGroupOverLine k u} (hs : s ∈ InertiaSetOfConstants π) : s ^ 2 ∈ InertiaSetOfConstants π := by
  intro c hc
  have h1 := hs c hc
  have h2 : ‖π s c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (π s c - c) c
    rw [sub_add_cancel] at this
    exact this.trans (max_le h1.le hc)
  have := IsUltrametricDist.norm_add_le_max (π s (π s c) - π s c) (π s c - c)
  rw [sub_add_sub_cancel] at this
  rw [sq, map_mul, AlgEquiv.mul_apply]
  exact this.trans_lt (max_lt (hs _ h2) h1)

theorem galois_exists_exponents_fixing_disc_data {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {N n : ℕ} (hn : Odd n) {ζ Y ρ : F} {z : Fin (N + 1) → Qb p} {f : Qb p → F}
    (hζ : IsPrimitiveRoot ζ n) (hζk : ∀ γ : GaloisGroupOverLine k u, γ ζ = ζ)
    (hY0 : Y ≠ 0) (hd : π d = 1) (hdY : d Y = ζ * Y) (hdρ : d ρ = ρ) (hf : ∀ (γ : GaloisGroupOverLine k u) a, γ (f a) = f (π γ a)) (hY : Y ^ n = f (z 0))
    (hρ : ∀ γ : GaloisGroupOverLine k u, π γ (z 0) = z 0 → γ (ρ ^ 2) = ρ ^ 2)
    (h : ∀ i j, (∃ s ∈ InertiaSetOfConstants π, π s (z i) = z j) ∧ (i ≠ j → ∃ s ∈ InertiaSetOfConstants π, (∀ t, π s (z t) = z t) ∧
      ∃ w : F, w ^ n = f (z j) / f (z i) ∧ s (w ^ (N + 1)) ≠ w ^ (N + 1))) :
    ∃ γ : Fin (N + 1) → InertiaSetOfConstants π, ∀ i j, i ≠ j → ∃ σ ∈ InertiaSetOfConstants π, ∃ a : Fin (N + 1) → ℕ, ¬ a i ≡ a j [MOD n] ∧
      ∀ s δ, δ = d ^ a s * (γ s * σ ^ (N + 1) * (γ s).1⁻¹) → π δ (z 0) = z 0 ∧ δ ρ = ρ ∧ δ Y = Y := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  choose γ hγ hγz using fun i => (h i 0).1
  refine ⟨fun i => ⟨γ i, hγ i⟩, fun i j hij => ?_⟩
  obtain ⟨s, hs, hsz, w, hw, hsw⟩ := (h i j).2 hij
  have hinv : ∀ t, π (γ t)⁻¹ (z 0) = z t := fun t => by
    rw [← hγz t, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
  have hsb : ∀ (b : ℕ) t, π (s ^ b) (z t) = z t := fun b t => by
    simpa using algEquiv_pow_apply_eq_pow_mul₂ (π s) (map_one _) (by rw [one_mul]; exact hsz t) b
  have hz : ∀ (b : ℕ) t, π (γ t * s ^ b * (γ t)⁻¹) (z 0) = z 0 := fun b t => by
    rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hinv, hsb, hγz]
  have ha : ∀ t, ∃ a : ℕ, Y = ζ ^ a * (γ t * s ^ (2 * (N + 1)) * (γ t)⁻¹) Y := fun t =>
    exists_eq_primitiveRoot_pow_mul_of_pow_eq₃ hn0 hζ ((map_ne_zero _).2 hY0) (by rw [← map_pow, hY, hf, hz])
  choose a ha using ha
  refine ⟨s ^ 2, sq_mem_inertiaSetOfConstants hs, a, fun hc => hsw ?_, ?_⟩
  · have h1 : ζ ^ a i = ζ ^ a j := by
      rw [pow_eq_pow_mod _ hζ.pow_eq_one, hc, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    have h2 : ∀ t, (γ t)⁻¹ Y = ζ ^ a t * (s ^ (2 * (N + 1))) ((γ t)⁻¹ Y) := fun t => by
      have := congrArg ((γ t)⁻¹ : GaloisGroupOverLine k u) (ha t)
      rwa [map_mul, map_pow, hζk, ← AlgEquiv.mul_apply _ (_ * _), mul_assoc, inv_mul_cancel_left, AlgEquiv.mul_apply] at this
    have hB : (γ j)⁻¹ Y / (γ i)⁻¹ Y ≠ 0 := div_ne_zero ((map_ne_zero _).2 hY0) ((map_ne_zero _).2 hY0)
    obtain ⟨b, hb⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq₃ (A := w) hn0 hζ hB (by rw [hw, div_pow, ← map_pow, ← map_pow, hY, hf, hf, hinv, hinv])
    have hw0 : w ≠ 0 := by rw [hb]; exact mul_ne_zero (pow_ne_zero _ hζ0) hB
    have h3 : (s ^ (2 * (N + 1))) w = w := by
      rw [hb, map_mul, map_pow, hζk, map_div₀]
      conv_rhs => rw [h2 i, h2 j, h1, mul_div_mul_left _ _ (pow_ne_zero _ hζ0)]
    obtain ⟨e, he⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq₃ (A := s w) hn0 hζ hw0 (by rw [← map_pow, hw, map_div₀, hf, hf, hsz, hsz])
    rw [algEquiv_pow_apply_eq_pow_mul₂ s (by rw [map_pow, hζk]) he, mul_eq_right₀ hw0, ← pow_mul, hζ.pow_eq_one_iff_dvd, mul_left_comm] at h3
    have h4 := (Nat.coprime_two_right.2 hn).dvd_of_dvd_mul_left h3
    rw [map_pow, he, mul_pow, ← pow_mul, (hζ.pow_eq_one_iff_dvd _).2 h4, one_mul]
  · rintro t δ rfl
    simp only [← pow_mul]
    refine ⟨by rw [map_mul, map_pow, hd, one_pow, one_mul, hz], ?_, ?_⟩
    · have h1 := hρ _ (hz (N + 1) t)
      have h2 : (γ t * s ^ (2 * (N + 1)) * (γ t)⁻¹) ρ = ρ := by
        rw [mul_comm 2, pow_mul, ← conj_pow, sq, AlgEquiv.mul_apply]
        rw [map_pow] at h1
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
        · rw [h2, h2]
        · rw [h2, map_neg, h2, neg_neg]
      rw [AlgEquiv.mul_apply, h2]
      simpa using algEquiv_pow_apply_eq_pow_mul₂ d (map_one _) (by rw [one_mul]; exact hdρ) (a t)
    · have h1 := congrArg (d ^ a t) (ha t)
      rw [algEquiv_pow_apply_eq_pow_mul₂ d (hζk d) hdY, map_mul, map_pow, hζk] at h1
      exact (mul_left_cancel₀ (pow_ne_zero _ hζ0) h1).symm

end ProPGrothendieck.AbsoluteGenusZero.N
