import Gln.ArtinConjecture.AllFields.EveryField.Operators.DifferentialsThirdKind.AdditionFormula
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.DifferentialsThirdKind
open PowerSeries Filter Topology PeriodPair ArtinSoluble.L.Op ArtinSoluble.L.Op.WeierstrassTaylor ArtinSoluble.L.Op.EllipticFunctions ArtinSoluble.L.Op.EllipticFunctions.Ser
variable {K F : Type} [Field K] [CharZero K] [Field F]

theorem eq_or_neg {T : Type} [AddCommGroup T] {a : F} {x y : T → F} (two : (2 : F) ≠ 0) (sm : a ^ 2 ≠ 4) (cv : ∀ u, y u ^ 2 = x u * (1 + a * x u + x u ^ 2))
    (add : ∀ z u, num a (x z) (y z) (x u) (y u) = (1 - x u * x z) ^ 2 * x (z + u)) {z u} (nx : x (-u) = x u) (ny : y (-u) = -y u) (e : x z = x u) :
    x (z + u) = 0 ∨ x (z + -u) = 0 := by
  unfold num at add
  have ne : 1 - x u * x u ≠ 0 := fun o => sm <| by
    have d := add u u
    rw [o] at d
    have : a = -2 * x u := mul_left_cancel₀ (pow_ne_zero 2 two) (by linear_combination d - 2 * cv u + 4 * (a + x u) * o)
    rw [this]; linear_combination -4 * o
  have a₁ := add z u
  have a₂ := add z (-u)
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [cv, cv, e] : y z ^ 2 = y u ^ 2)).symm.imp ?_ ?_ <;> intro h <;> apply mul_left_cancel₀ (pow_ne_zero 2 ne) <;>
    simp only [nx, ny, e, h] at a₁ a₂
  · linear_combination -a₁ - 2 * cv u
  · linear_combination -a₂ - 2 * cv u

theorem jets_mod {O : Type} [CommRing O] (i : O →+* K) (inj : Function.Injective i) (ρ : O →+* F) (p : ℕ) (p0 : (p + 1 : F) = 0) (two : (2 : F) ≠ 0)
    {a c : O} (uc : IsUnit c) {σ l : K⟦X⟧} (J : Jac (i a) σ) {S L : O⟦X⟧} (eS : S.map i = sb l σ) (eL : d⁄dX l = (C c * L).map i) (uL : IsUnit L) (L1 : L.map ρ = 1)
    {ξ η : ℕ → O} (cv : ∀ m, η m ^ 2 = ξ m * (1 + a * ξ m + ξ m ^ 2)) (many : ρ a ^ 2 ≠ 4 → Function.Injective fun m => ρ (ξ m))
    {G : ℕ → K⟦X⟧} (hG : ∀ m, C (i (ξ m)) * (σ * d⁄dX σ) + C (i (η m)) * σ ^ 2 = (1 - C (i (ξ m)) * σ ^ 2) * G m)
    {t : F⟦X⟧ →ₗ[F] F} {N : ℕ} (far : ∀ g, X ^ N ∣ g → t g = 0) (t1 : t 1 = 0)
    (H : ∀ m, (∃ g : O⟦X⟧, g.map i = sb l (G m - G 0)) →
      ∃ (w : O⟦X⟧) (e : K), w.map i = C (i c) * sb l (G m - G 0) + C e ∧ t (w.map ρ) = 0) (g) : t g = 0 := by
  have mi := PowerSeries.map_injective i inj
  have md {B : Type} [CommRing B] (f : O →+* B) (S : O⟦X⟧) : (d⁄dX S).map f = d⁄dX (S.map f) := by ext; simp [coeff_derivative]
  have mc {B : Type} [CommRing B] (f : O →+* B) (S : O⟦X⟧) : constantCoeff (S.map f) = f (constantCoeff S) := rfl
  have S0 : constantCoeff S = 0 := inj (by rw [← mc, eS]; simp [J.zero])
  have un := (uc.map C).mul uL
  obtain ⟨r, dS⟩ := un.dvd (a := d⁄dX S)
  have er : r.map i = sb l (d⁄dX σ) := (un.map (PowerSeries.map i)).mul_left_cancel (by rw [← map_mul, ← dS, md, eS, derivative_sb, eL, mul_comm])
  have sq : r ^ 2 = 1 + C a * S ^ 2 + S ^ 4 := mi (by simpa [er, eS] using J.sb_derivative_sq l)
  choose G' eG using fun m => (isUnit_iff_constantCoeff.2 (by simp [S0]) : IsUnit (1 - C (ξ m) * S ^ 2)).dvd (a := C (ξ m) * (S * r) + C (η m) * S ^ 2)
  have mG (m) : sb l (G m) = (G' m).map i := by
    have a := congr(sb l $(hG m))
    have b := congr(PowerSeries.map i $(eG m))
    simp only [map_add, map_mul, map_sub, map_pow, map_one, substitution_C, map_C, eS, er] at a b
    exact mul_left_cancel₀ (ne_of_const (by simp [J.zero])) (a.symm.trans b)
  have S0 : constantCoeff (S.map ρ) = 0 := by rw [mc, S0, map_zero]
  have sq : r.map ρ ^ 2 = 1 + C (ρ a) * S.map ρ ^ 2 + S.map ρ ^ 4 := by simpa using congr(PowerSeries.map ρ $sq)
  have dS : d⁄dX (S.map ρ) = r.map ρ * C (ρ c) := by rw [← md, dS, mul_comm]; simp [L1]
  have r0 : constantCoeff (r.map ρ) ≠ 0 := fun z => by simpa [z, S0] using congr(constantCoeff $sq)
  have c0 := (uc.map ρ).ne_zero
  refine jets (a := ρ a) (η := fun m => ρ (η m)) (G := fun m => (G' m).map ρ) (c := t ((G' 0).map ρ)) S0 (fun z => ?_) r0 (many (smooth p p0 two c0 S0 dS sq))
    (fun m => by simpa using congr(ρ $(cv m))) (fun m => by simpa using congr(PowerSeries.map ρ $(eG m))) far t1 (fun m => ?_) g
  · have := congr(coeff 0 $dS)
    rw [coeff_derivative, z] at this; simp [c0] at this; exact r0 this
  obtain ⟨w, e, ew, z⟩ := H m ⟨G' m - G' 0, by simp [mG]⟩
  have : (w - C c * (G' m - G' 0)).map i = C e := by simp [ew, mG]
  obtain ⟨e, rfl⟩ : ∃ e', i e' = e := ⟨_, (mc i _).symm.trans congr(constantCoeff $this) |>.trans (constantCoeff_C e)⟩
  rw [← map_C, mi.eq_iff, sub_eq_iff_eq_add] at this
  rw [this, map_add, map_mul, map_C, map_C, ← mul_one (C (ρ e)), ← smul_eq_C_mul, ← smul_eq_C_mul] at z
  simpa [t1, c0, sub_eq_zero] using z

end ArtinAllFields.EF.Op.DifferentialsThirdKind
