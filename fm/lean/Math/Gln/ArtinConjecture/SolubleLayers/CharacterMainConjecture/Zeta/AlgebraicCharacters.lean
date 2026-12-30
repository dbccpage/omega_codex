import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence

namespace ArtinSoluble.C
open Z Z.PadicHeckeCharacter
variable {p : ℕ} [Fact p.Prime] {B : Base p} {G G₁ : Subgroup GQ} {χ ψ : GQ → ℂ_[p]} {k l : GQ → ℤ} {t : Typ B}

variable (p) in
noncomputable def cyc (g : GQ) : ℂ_[p] := ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) • (1 : ℂ_[p])

theorem IsAlg.of_finite (hG : IsOpen (G : Set GQ)) (h : Z.IsChar G .univ χ) {n : ℕ} (hn : 0 < n)
    (e : ∀ g ∈ G, χ g ^ n = 1) : IsAlg B G χ 0 := by
  choose! ν hν using fun g m => exists_coe (z := χ g) (.of_pow hn (e g m ▸ isIntegral_one))
  have c : Z.IsChar G .univ ν := char_coe.1 (char_congr h fun g m => (hν g m).symm)
  refine isAlg_iff.2 ⟨hG, ν, c, hasSenWeights_of_log (f := fun _ => 0) hG (fun g m => ?_) fun g => by simpa using P.HasWt.zero, hν⟩
  exact (P.padicLogarithm_eq_zero_iff (char_norm hG c m)).2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, P.toPadicComplex₂.injective (by rw [map_pow, map_one, hν g m, e g m])⟩)

theorem IsAlg.congr (h : IsAlg B G χ k) (e : ∀ g ∈ G, χ g = ψ g) : IsAlg B G ψ k := by
  obtain ⟨o, ν, c, w, f⟩ := isAlg_iff.1 h
  exact isAlg_iff.2 ⟨o, ν, c, w, fun g m => (f g m).trans (e g m)⟩

theorem IsAlg.unique (h : IsAlg B G χ k) (h' : IsAlg B G χ l) : k = l := by
  obtain ⟨o, ν, -, w, e⟩ := isAlg_iff.1 h
  obtain ⟨-, μ, -, w', f⟩ := isAlg_iff.1 h'
  exact w.unique (hasSenWeights_of_log (f := fun g => P.padicLogarithm (μ g)) o (fun g m => by rw [P.toPadicComplex₂.injective ((e g m).trans (f g m).symm)]) w')

theorem IsAlg.mul (h : IsAlg B G χ k) (h' : IsAlg B G ψ l) : IsAlg B G (χ * ψ) (k + l) := by
  obtain ⟨o, ν, c, w, e⟩ := isAlg_iff.1 h
  obtain ⟨-, μ, c', w', f⟩ := isAlg_iff.1 h'
  exact isAlg_iff.2 ⟨o, ν * μ, char_mul c c', hasSenWeights_of_log (f := fun g => P.padicLogarithm (ν g) + P.padicLogarithm (μ g)) o
    (fun g m => P.padicLogarithm_mul₂ (char_norm o c m) (char_norm o c' m)) fun g => by simpa using (w g).add (w' g),
    fun g m => by simp only [Pi.mul_apply, map_mul, e g m, f g m]⟩

theorem IsAlg.zpow (h : IsAlg B G χ k) (n : ℤ) : IsAlg B G (χ ^ n) (n • k) := by
  obtain ⟨o, ν, c, w, e⟩ := isAlg_iff.1 h
  exact isAlg_iff.2 ⟨o, ν ^ n, char_zpow c n, hasSenWeights_of_log (f := fun g => n * P.padicLogarithm (ν g)) o
    (fun g m => P.padicLogarithm_zpow (char_norm o c m) n) fun g => by simpa using (w g).const_mul n,
    fun g m => by simp only [Pi.pow_apply, map_zpow₀, e g m]⟩

theorem IsAlg.res (h : IsAlg B G χ k) (le : G₁ ≤ G) (hG : IsOpen (G₁ : Set GQ)) : IsAlg B G₁ χ k := by
  obtain ⟨-, ν, c, w, e⟩ := isAlg_iff.1 h
  exact isAlg_iff.2 ⟨hG, ν, char_res c le, w, fun g m => e g (le m)⟩

theorem isAlg_cyc : IsAlg B ⊤ (cyc p) 1 := by
  obtain ⟨c, w⟩ := cyclotomic_isChar_and_hasSenWeights (G := ⊤) isOpen_univ B
  exact isAlg_iff.2 ⟨isOpen_univ, _, c, w, fun g _ => by 
    have : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) := ⟨fun a => uniformContinuous_const_smul (a : ℚ_[p])⟩
    rw [cy, Algebra.algebraMap_eq_smul_one (R := ℤ_[p])]; exact UniformSpace.Completion.coe_smul _ _⟩

theorem Typ.Good.exists_alg (h : t.Good) (hk : ∀ g, ∀ a ∈ t.k, k (g * a) = k g) {w : ℤ}
    (hw : ∀ g, k g + k (Qb.conj * g) = w) :
    ∃ χ, IsAlg B t.k χ k ∧ Z.IsChar t.k {v | v.char = p} χ ∧ ∀ g ∈ t.k, ‖χ g - 1‖ < 1 := by
  obtain ⟨ν, c, w, l⟩ := PadicHeckeCharacter.exists_alg (B := B) (G := t.k) t.k.isOpen h.cm hk hw
  refine ⟨fun g => P.toPadicComplex₂ (ν g), isAlg_iff.2 ⟨t.k.isOpen, ν, ⟨c.cont, c.one, c.mul, by simp⟩, w, fun _ _ => rfl⟩,
    char_coe.2 c, fun g _ => ?_⟩
  rw [← map_one P.toPadicComplex₂, ← map_sub, P.norm_toCp_eq]; exact l g

theorem Typ.Good.isEta (h : t.Good) : t.IsEta t.eta := by
  classical
  obtain ⟨χ, a, b, c⟩ := h.exists_alg (k := t.Φ.indicator 1) (w := 1)
    (fun g a ha => by simp [Set.indicator_apply, h.mul_mem g a ha])
    (fun g => by by_cases e : g ∈ t.Φ <;> simp [h.conj_mem, e])
  exact Classical.epsilon_spec (p := t.IsEta) ⟨χ, a, b, c⟩

end ArtinSoluble.C
