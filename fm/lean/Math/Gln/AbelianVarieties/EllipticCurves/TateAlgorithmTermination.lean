import Gln.AbelianVarieties.EllipticCurves.ExtensionFieldPoints

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

def Scales {A : Type*} [CommRing A] (u r s t : A) (V W : WeierstrassCurve A) : Prop :=
  u * W.a₁ = V.a₁ + 2 * s ∧ u ^ 2 * W.a₂ = V.a₂ - s * V.a₁ + 3 * r - s ^ 2 ∧
  u ^ 3 * W.a₃ = V.a₃ + r * V.a₁ + 2 * t ∧
  u ^ 4 * W.a₄ = V.a₄ - s * V.a₃ + 2 * r * V.a₂ - (t + r * s) * V.a₁ + 3 * r ^ 2 - 2 * s * t ∧
  u ^ 6 * W.a₆ = V.a₆ + r * V.a₄ + r ^ 2 * V.a₂ + r ^ 3 - t * V.a₃ - t ^ 2 - r * t * V.a₁

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma smul_a (γ : VariableChange R) (V : WeierstrassCurve R) :
    Scales ↑γ.u γ.r γ.s γ.t V (γ • V) := by
  simp [Scales, variableChange_def, ← mul_assoc, ← mul_pow]

lemma isLocalHom_of (hπ : Irreducible π) {A : Type*} [CommRing A] {f : R →+* A}
    (h : ¬IsUnit (f π)) : IsLocalHom f :=
  ⟨fun _ ha => by_contra fun h' => h (isUnit_of_dvd_unit
    (map_dvd f (Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ h'))) ha)⟩

lemma dvd_iff_residue (hπ : Irreducible π) {r : R} : π ∣ r ↔ residue R r = 0 := by
  rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]

lemma exists_shear [PerfectField (ResidueField R)] (hπ : Irreducible π) (h : π ∣ V.b₂) :
    ∃ s : R, π ∣ V.a₁ + 2 * s ∧ π ∣ V.a₂ - s * V.a₁ - s ^ 2 := by
  simp only [dvd_iff_residue hπ, b₂, map_add, map_sub, map_mul, map_pow, map_ofNat] at h ⊢
  refine (residue_surjective.exists (p := fun s => _ + 2 * s = 0 ∧ _ - s * _ - s ^ 2 = 0)).1 ?_
  by_cases h2 : (2 : ResidueField R) = 0
  · obtain ⟨s, hs⟩ := exists_pow_eq Nat.prime_two h2 (residue R V.a₂)
    have : residue R V.a₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by grind)
    exact ⟨s, by grind⟩
  obtain ⟨s, hs⟩ := mul_left_surjective₀ h2 (-residue R V.a₁)
  exact ⟨s, by grind, mul_left_cancel₀ (pow_ne_zero 2 h2) (by grind)⟩

lemma exists_double_root [PerfectField (ResidueField R)] (hπ : Irreducible π) {a b c d : R}
    (h0 : ¬π ∣ a ∨ ¬π ∣ b) (h : ¬(redPoly a b c d).Separable) : ∃ z e f : R,
      a * z ^ 3 + b * z ^ 2 + c * z + d = π * e ∧ 3 * a * z ^ 2 + 2 * b * z + c = π * f := by
  have p0 : redPoly a b c d ≠ 0 := fun e => h0.elim
    (· ((dvd_iff_residue hπ).2 (by simpa [redPoly, coeff_X] using congrArg (coeff · 3) e)))
    (· ((dvd_iff_residue hπ).2 (by simpa [redPoly, coeff_X] using congrArg (coeff · 2) e)))
  rw [PerfectField.separable_iff_squarefree, squarefree_iff_irreducible_sq_not_dvd_of_ne_zero p0]
    at h
  push Not at h
  obtain ⟨g, hg, hd⟩ := h
  have d3 : (redPoly a b c d).natDegree ≤ 3 := natDegree_map_le.trans (by compute_degree)
  have := natDegree_mul hg.ne_zero hg.ne_zero ▸ natDegree_le_of_dvd hd p0
  obtain ⟨z, hz⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).2
    (show g.natDegree = 1 by have := hg.natDegree_pos; omega))
  obtain ⟨z, rfl⟩ := residue_surjective z
  obtain ⟨k, hk⟩ := hd
  obtain ⟨e, he⟩ := (dvd_iff_residue hπ (r := a * z ^ 3 + b * z ^ 2 + c * z + d)).2
    (by simpa [redPoly, hz.eq_zero] using congrArg (eval (residue R z)) hk)
  obtain ⟨f, hf⟩ := (dvd_iff_residue hπ (r := 3 * a * z ^ 2 + 2 * b * z + c)).2 (by
    have := congrArg (fun p => eval (residue R z) (derivative p)) hk
    simp [redPoly, hz.eq_zero, map_ofNat] at this ⊢
    linear_combination this)
  exact ⟨z, e, f, he, hf⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma dvd_Δ {d : R} (h₃ : d ∣ V.a₃) (h₄ : d ∣ V.a₄) (h₆ : d ∣ V.a₆) : d ∣ V.Δ := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at *
  simp [Δ, b₂, b₄, b₆, b₈, *]

lemma dvd_b₈_iff (hπ : Irreducible π) {a₁ a₂ a₃ a₄ a₆ : R} :
    π ^ 3 ∣ b₈ ⟨π * a₁, π * a₂, π * a₃, π * a₄, π ^ 2 * a₆⟩ ↔ π ∣ a₄ := by
  rw [show b₈ _ = π ^ 3 * (π * a₁ ^ 2 * a₆ + 4 * a₂ * a₆ - a₁ * a₃ * a₄ + a₂ * a₃ ^ 2) -
      π ^ 2 * a₄ ^ 2 by simp only [b₈]; ring, dvd_sub_right (dvd_mul_right ..), pow_succ π 2,
    mul_dvd_mul_iff_left (pow_ne_zero 2 hπ.ne_zero), hπ.prime.dvd_pow_iff_dvd two_ne_zero]

variable (π V) in
def Stops (n : ℕ) : Prop := ¬π ^ n ∣ V.Δ → ∃ T c, Tate π V T c

lemma Stops.shift {n} (r s t : R) {V'} (h : Stops π V' n)
    (e : (⟨1, r, s, t⟩ : VariableChange R) • V = V') : Stops π V n := fun hV =>
  have ⟨T, c, h⟩ := h (by simpa [← e, variableChange_Δ])
  ⟨T, c, .change _ _ _ _ (e ▸ h)⟩

section
variable [PerfectField (ResidueField R)] (hπ : Irreducible π) {n : ℕ}
include hπ

lemma stops_y {k a₁ a₂ a₃ a₄ a₆} (hs : ¬(redPoly 0 1 a₃ (-a₆)).Separable) (h : ∀ a₃ a₄ a₆,
    Stops π ⟨π * a₁, a₂, π ^ (k + 3) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 5) * a₆⟩ n) :
    Stops π ⟨π * a₁, a₂, π ^ (k + 2) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 4) * a₆⟩ n := by
  obtain ⟨z, e, f, he, hf⟩ := exists_double_root hπ (.inr hπ.not_dvd_one) hs
  refine (h f (a₄ - z * a₁) (-e)).shift 0 0 (π ^ (k + 2) * z) ?_
  ext <;> simp [variableChange_def]
  exacts [by linear_combination π ^ (k + 2) * hf, by ring,
    by linear_combination -π ^ (2 * k + 4) * he]

omit [PerfectField (ResidueField R)] hπ in
lemma stops_x {k a₁ a₂ a₃ a₄ a₆ z e f} (he : π ^ k * z ^ 3 + a₂ * z ^ 2 + a₄ * z + a₆ = π * e)
    (hf : 3 * π ^ k * z ^ 2 + 2 * a₂ * z + a₄ = π * f) (h : ∀ a₃, Stops π ⟨π * a₁,
      π * (a₂ + 3 * π ^ k * z), π ^ (k + 2) * a₃, π ^ (k + 3) * f, π ^ (2 * k + 4) * e⟩ n) :
    Stops π ⟨π * a₁, π * a₂, π ^ (k + 2) * a₃, π ^ (k + 2) * a₄, π ^ (2 * k + 3) * a₆⟩ n := by
  refine (h (a₃ + z * a₁)).shift (π ^ (k + 1) * z) 0 0 ?_
  ext <;> simp [variableChange_def]
  exacts [by ring, by ring, by linear_combination π ^ (k + 2) * hf,
    by linear_combination π ^ (2 * k + 3) * he]

lemma stops_star (m : ℕ) : ∀ k a₁ a₂ a₃ a₄ a₆, n ≤ k + m → ¬π ∣ a₂ →
    Stops π ⟨π * a₁, π * a₂, π ^ (k + 2) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 4) * a₆⟩ n := by
  induction m with
  | zero =>
    refine fun k _ _ _ _ _ hk _ h => (h (dvd_Δ ?_ ?_ ?_)).elim <;>
      exact (pow_dvd_pow π (by omega)).mul_right _
  | succ m ih =>
    intro k a₁ a₂ a₃ a₄ a₆ hk h₂
    refine (em _).elim (fun h _ => ⟨_, _, .starOdd _ _ _ _ _ _ h₂ h⟩) fun h =>
      stops_y hπ h fun a₃ a₄ a₆ => (em _).elim (fun h _ => ⟨_, _, .starEven _ _ _ _ _ _ h₂ h⟩) fun h => ?_
    obtain ⟨z, e, f, he, hf⟩ := exists_double_root hπ (.inr h₂) h
    exact stops_x (k := k + 1) (z := z) (e := e + π ^ k * z ^ 3) (f := f + 3 * π ^ k * z ^ 2)
      (by linear_combination he) (by linear_combination hf) fun _ => ih _ _ _ _ _ _ (by omega)
        fun ⟨c, hc⟩ => h₂ ⟨c - 3 * π ^ k * z, by linear_combination hc⟩

lemma stops_six (ih : ∀ V, Stops π V n) (a₁ a₂ a₃ a₄ a₆) :
    Stops π ⟨π * a₁, π * a₂, π ^ 2 * a₃, π ^ 2 * a₄, π ^ 3 * a₆⟩ (n + 1) := by
  refine (em _).elim (fun h _ => ⟨_, _, .star0 _ _ _ _ _ h⟩) fun h => ?_
  obtain ⟨z, e, f, he, hf⟩ := exists_double_root hπ (.inl hπ.not_dvd_one) h
  refine stops_x (k := 0) (z := z) (by rwa [pow_zero]) (by rwa [pow_zero]) fun a₃ =>
    (em _).elim (fun ⟨a₂, h⟩ => ?_) (stops_star hπ _ 0 _ _ _ _ _ (zero_add _).ge)
  rw [h, ← mul_assoc, ← sq]
  refine (em _).elim (fun h _ => ⟨_, _, .fourStar _ _ _ _ _ h⟩) fun h =>
    stops_y (k := 0) hπ h fun a₃ a₄ a₆ hΔ => ?_
  by_cases! h₄ : ¬π ∣ a₄
  · exact ⟨_, _, .threeStar _ _ _ _ _ h₄⟩
  obtain ⟨a₄, rfl⟩ := h₄
  rw [← mul_assoc, ← pow_succ] at hΔ ⊢
  by_cases! h₆ : ¬π ∣ a₆
  · exact ⟨_, _, .twoStar _ _ _ _ _ h₆⟩
  obtain ⟨a₆, rfl⟩ := h₆
  rw [← mul_assoc, ← pow_succ] at hΔ ⊢
  obtain ⟨T, c, h⟩ := ih ⟨a₁, a₂, a₃, a₄, a₆⟩ fun ⟨c, hc⟩ => hΔ ⟨π ^ 11 * c, by
    simp only [Δ, b₂, b₄, b₆, b₈] at hc ⊢
    linear_combination π ^ 12 * hc⟩
  exact ⟨T, c, .rescale _ _ _ _ _ _ _ h⟩

lemma stops_three (ih : ∀ V, Stops π V n) (a₁ a₂ a₃ a₄ a₆) :
    Stops π ⟨π * a₁, π * a₂, π * a₃, π * a₄, π * a₆⟩ (n + 1) := by
  have hb (a₄ a₆) : π ∣ b₂ ⟨π * a₁, π * a₂, π * a₃, a₄, a₆⟩ :=
    ⟨π * a₁ ^ 2 + 4 * a₂, by simp only [b₂]; ring⟩
  refine (em _).elim (fun h₆ => ?_) fun h _ =>
    ⟨_, _, .two _ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ (hb _ _) h⟩
  refine (em _).elim (fun h₈ => ?_) fun h _ => ⟨_, _, .three _ ⟨_, rfl⟩ ⟨_, rfl⟩ h₆ (hb _ _) h⟩
  obtain ⟨a₆, h₆ : π * _ = _⟩ := h₆
  rw [h₆] at h₈ ⊢
  refine (em _).elim (fun ⟨d, hd⟩ => ?_) fun h _ =>
    ⟨_, _, .four _ _ _ rfl ⟨_, rfl⟩ rfl (hb _ _) h₈ h⟩
  simp only [b₆] at hd
  obtain ⟨a₄, rfl⟩ := (dvd_b₈_iff hπ).1 h₈
  obtain ⟨s, ⟨f, hf⟩, e, he⟩ := exists_shear (V := ⟨a₃, a₆, 0, 0, 0⟩) hπ
    ⟨d, mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) (by simp only [b₂]; linear_combination hd)⟩
  refine (stops_six hπ ih a₁ a₂ f (a₄ - s * a₁) e).shift 0 0 (π * s) ?_
  ext <;> simp [variableChange_def]
  exacts [by linear_combination π * hf, by ring, by linear_combination π ^ 2 * he]

lemma stops (n : ℕ) : ∀ V, Stops π V n := by
  induction n with
  | zero => exact fun V h => (h (by simp)).elim
  | succ n ih =>
    suffices h : ∀ V : WeierstrassCurve R, π ∣ V.a₃ → π ∣ V.a₄ → π ∣ V.a₆ → Stops π V (n + 1) by
      refine fun V => (em _).elim (fun hΔ => ?_) fun h _ => ⟨_, _, .good _ h⟩
      obtain ⟨x, y, he, hs⟩ := exists_singular (W := V.map (residue R))
        (by rwa [map_Δ, ← dvd_iff_residue hπ])
      obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (residue_surjective x) (residue_surjective y)
      simp only [Affine.nonsingular_iff', he, true_and, not_or, not_not] at hs
      rw [Affine.equation_iff] at he
      refine (h _ ?_ ?_ ?_).shift x 0 y rfl <;>
        simp [dvd_iff_residue hπ, variableChange_def, map_ofNat] at he hs ⊢
      exacts [by linear_combination hs.2, by linear_combination -hs.1, by linear_combination -he]
    intro V h₃ h₄ h₆
    refine (em _).elim (fun hb => ?_) fun hb hΔ => ⟨_, _, .mult V _ h₃ h₄ h₆ hb
      (pow_multiplicity_dvd _ _) (FiniteMultiplicity.not_pow_dvd_of_multiplicity_lt ⟨n, hΔ⟩
        (Nat.lt_succ_self _))⟩
    obtain ⟨s, ⟨a₁, h₁⟩, a₂, h₂⟩ := exists_shear hπ hb
    obtain ⟨⟨a₃, h₃⟩, ⟨a₄, h₄⟩, a₆, h₆⟩ := And.intro h₃ (And.intro h₄ h₆)
    refine (stops_three hπ ih a₁ a₂ a₃ (a₄ - s * a₃) a₆).shift 0 s 0 ?_
    ext <;> simp [variableChange_def, *]
    ring

end

theorem tate_exists [PerfectField (ResidueField R)] (hπ : Irreducible π) (h : V.Δ ≠ 0) :
    ∃ T c, Tate π V T c :=
  have ⟨_, h⟩ := FiniteMultiplicity.of_prime_left hπ.prime h
  stops hπ _ V h

end Map
