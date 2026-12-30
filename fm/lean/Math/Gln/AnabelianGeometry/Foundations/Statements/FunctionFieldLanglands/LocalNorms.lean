import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] (O : ValuationSubring K) (π : Kˣ) {Om : Type} [Field Om] (ψ : AddChar K Om) {k : ℕ}
abbrev κ := IsLocalRing.ResidueField O
def IsDivisibleByUniformizerPow (x : K) (n : ℤ) : Prop := x / (π : K) ^ n ∈ O
def Fr : Prop := Finite (κ O) ∧ O.valuation π < 1 ∧ (∀ x : K, x ≠ 0 → ∃ n : ℤ, O.valuation x = O.valuation π ^ n) ∧ CharZero Om ∧
  (∀ x ∈ O, ψ x = 1) ∧ ∃ x ∈ O, ψ (x / π) ≠ 1
def IntegralGeneralLinearSubgroup (k : ℕ) : Subgroup (GL (Fin k) K) := (GeneralLinearGroup.map O.subtype).range
def Up (n : GL (Fin k) K) : Prop := ∀ a b, b ≤ a → n.val a b = if a = b then 1 else 0
def sd (n : GL (Fin (k + 1)) K) : K := ∑ i : Fin k, n.val i.castSucc i.succ
def IsLeftWhittakerEquivariant (W : GL (Fin (k + 1)) K → Om) : Prop := ∀ n g, Up n → W (n * g) = ψ (sd n) * W g
def IsRightIntegralInvariant₄ (W : GL (Fin k) K → Om) : Prop := ∀ g, ∀ h ∈ IntegralGeneralLinearSubgroup O k, W (g * h) = W g
def pw (a : Fin k → ℤ) : GL (Fin k) K := ⟨diagonal fun i => (π : K) ^ a i, diagonal fun i => (π : K) ^ (-a i),
  by simp [diagonal_mul_diagonal, zpow_ne_zero], by simp [diagonal_mul_diagonal, zpow_ne_zero]⟩
def Int (h : GL (Fin k) K) : Prop := ∀ a b, h.val a b ∈ O
def Len (h : GL (Fin k) K) (n : ℕ) : Prop := Int O h ∧ O.valuation h.val.det = O.valuation π ^ n
def Zn (n : ℕ) (W : GL (Fin k) K → Om) (g : GL (Fin k) K) : Om := ∑ᶠ (c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k) (_ : Len O π (Quotient.out c) n), W (g * Quotient.out c)
def LocalHeckeOperator₄ (j : ℕ) (W : GL (Fin k) K → Om) (g : GL (Fin k) K) : Om :=
  ∑ᶠ (c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k) (_ : Len O π (Quotient.out c) j ∧ Int O (pw π 1 * (Quotient.out c)⁻¹)), W (g * Quotient.out c)
def IsLocalMirabolic (p : GL (Fin (k + 1)) K) : Prop := ∀ b, p.val (Fin.last k) b = if b = Fin.last k then 1 else 0
def InHoweSubgroup (m : ℕ) (h : GL (Fin k) K) : Prop := ∀ a b : Fin k, IsDivisibleByUniformizerPow O π ((h.val - 1) a b) (m + 2 * m * ((a : ℤ) - b))
def InProUnipotentIwahori (h : GL (Fin k) K) : Prop := ∀ a b : Fin k, IsDivisibleByUniformizerPow O π ((h.val - 1) a b) (if a < b then 0 else 1)
def psI (h : GL (Fin (k + 1)) K) : Om := ψ (sd h / π + (h.val - 1) (Fin.last k) 0 / π ^ 2)
def All (H : (K : Type) → [Field K] → ValuationSubring K → Kˣ → (Om : Type) → [Field Om] → AddChar K Om → ℕ → Prop) : Prop :=
  ∀ (K : Type) [Field K] (O : ValuationSubring K) (π : Kˣ) (Om : Type) [Field Om] (ψ : AddChar K Om) k, Fr O π ψ → H K O π Om ψ k
def IwasawaCartanDecomposition := All fun K _ O π _ _ _ k => ∀ g : GL (Fin k) K, (∃ n a, ∃ h ∈ IntegralGeneralLinearSubgroup O k, Up n ∧ g = n * pw π a * h) ∧ ∃ a, ∃ h ∈ IntegralGeneralLinearSubgroup O k, ∃ h' ∈ IntegralGeneralLinearSubgroup O k, Antitone a ∧ g = h * pw π a * h'
def ZMu := All fun K _ O π Om _ _ k => ∀ (W : GL (Fin k) K → Om) (n : ℕ) g, IsRightIntegralInvariant₄ O W → {c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k | Len O π (Quotient.out c) n}.Finite ∧
  ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (Nat.card (κ O) : Om) ^ j.choose 2 * LocalHeckeOperator₄ O π j (Zn O π (n - j) W) g = (if n = 0 then W g else 0) ∧
  ∀ i j, LocalHeckeOperator₄ O π i (LocalHeckeOperator₄ O π j W) g = LocalHeckeOperator₄ O π j (LocalHeckeOperator₄ O π i W) g
def Pieri := All fun K _ O π Om _ ψ k => ∀ W : GL (Fin (k + 1)) K → Om, IsLeftWhittakerEquivariant ψ W → IsRightIntegralInvariant₄ O W → ∀ a : Fin (k + 1) → ℤ, (¬ Antitone a → W (pw π a) = 0) ∧
  (Antitone a → ∀ j, LocalHeckeOperator₄ O π j W (pw π a) = ∑ I ∈ Finset.powersetCard j Finset.univ,
    (Nat.card (κ O) : Om) ^ (Finset.univ.filter fun x : Fin (k + 1) × Fin (k + 1) => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card * W (pw π (a + fun i => if i ∈ I then 1 else 0)))
def HoweSubgroupProperties := All fun K _ O π Om _ ψ k => ∀ m, 1 ≤ m → (∀ h h' : GL (Fin (k + 1)) K, InHoweSubgroup O π m h → InHoweSubgroup O π m h' → InHoweSubgroup O π m (h * h'⁻¹) ∧ ψ (sd (h * h')) = ψ (sd h) * ψ (sd h')) ∧
  (∀ h : GL (Fin (k + 1)) K, InHoweSubgroup O π m h → ∃ n b, Up n ∧ InHoweSubgroup O π m n ∧ h = n * b ∧ ψ (sd h) = ψ (sd n) ∧ ∀ i j, IsDivisibleByUniformizerPow O π ((b.val - 1) i j) m) ∧
  ∀ W : GL (Fin (k + 1)) K → Om, IsLeftWhittakerEquivariant ψ W → (∀ g h, IsLocalMirabolic h → InHoweSubgroup O π m h → W (g * h) = ψ (sd h) * W g) → ∀ p, IsLocalMirabolic p → W p ≠ 0 → ∃ n h, Up n ∧ InHoweSubgroup O π m h ∧ p = n * h
def IwL := All fun K _ O π Om _ ψ k => (∀ W : GL (Fin (k + 1)) K → Om, (∀ n g, Up n → W (n * g) = ψ (sd n / π) * W g) → (∀ g h, IsLocalMirabolic h → InProUnipotentIwahori O π h → W (g * h) = ψ (sd h / π) * W g) →
    ∀ p, IsLocalMirabolic p → W p ≠ 0 → ∃ n h, Up n ∧ InProUnipotentIwahori O π h ∧ p = n * h) ∧
  ∀ (g : GL (Fin (k + 1)) K) (j : ℕ), 0 < j → j ≤ k → ∃ u, Up u ∧ (∀ a b : Fin (k + 1), a ≠ b → u.val a b ≠ 0 → (a : ℕ) < j ∧ j ≤ b) ∧ InProUnipotentIwahori O π (g⁻¹ * u * g) ∧ psI π ψ (g⁻¹ * u * g) ≠ 1
def IsLowerResidueFunction (W : GL (Fin k) K → (Fin k → κ O) → Om) : Prop := (∀ g, W g 0 = 0) ∧ ∀ g (h : GL (Fin k) O) x,
  W (g * GeneralLinearGroup.map O.subtype h) x = W g ((h.val.map (IsLocalRing.residue O)).mulVec x)
def IsUpperResidueFunction (J : GL (Fin k) K → (Fin k → κ O) → Om) : Prop := (∀ g, J g 0 = 0) ∧ ∀ g (h : GL (Fin k) O) y,
  J (g * GeneralLinearGroup.map O.subtype h) (vecMul y (h.val.map (IsLocalRing.residue O))) = J g y
def IsResidueFunctionTransform (W J : GL (Fin (k + 1)) K → (Fin (k + 1) → κ O) → Om) : Prop := IsLowerResidueFunction O W ∧ IsUpperResidueFunction O J ∧
  ∀ g, J g (Pi.single (Fin.last k) 1) = W (g * pw π (Pi.single (Fin.last k) 1)) (Pi.single (Fin.last k) 1)
def Bar (ψb : AddChar (κ O) Om) : Prop := ∀ x : O, ψb (IsLocalRing.residue O x) = ψ ((x : K) / π)
def Chain := All fun K _ O π Om _ ψ k => (∀ W : GL (Fin (k + 1)) K → (Fin (k + 1) → κ O) → Om, IsLowerResidueFunction O W → ∃! J, IsResidueFunctionTransform O π W J) ∧
  ∀ ψb (W J : GL (Fin (k + 1)) K → (Fin (k + 1) → κ O) → Om), Bar O π ψ ψb → IsResidueFunctionTransform O π W J → (∀ x, IsLeftWhittakerEquivariant ψ fun g => W g x) → ∀ i : Fin k,
    ∑ᶠ y, ψb (y i.succ) * J (pw π fun b => if i.succ ≤ b then 1 else 0) y =
      (Nat.card (κ O) : Om) ^ (k - i) * W (pw π fun b => if i.castSucc ≤ b then 1 else 0) (Pi.single i.castSucc 1)
def LineStabilizerInvariantVanishing := All fun K _ O π Om _ _ k => ∀ (Φ : GL (Fin (k + 1)) K → Om) (e : ℕ → Om), IsRightIntegralInvariant₄ O Φ → e (k + 1) ≠ 0 → (∀ j g, LocalHeckeOperator₄ O π j Φ g = e j * Φ g) →
  (∀ g, ∀ h ∈ IntegralGeneralLinearSubgroup O (k + 1), (∀ a, a ≠ 0 → IsDivisibleByUniformizerPow O π (h.val a 0) 1) → Φ (h * g) = Φ g) →
  (∀ a : Fin (k + 1) → ℤ, a 0 = -1 → (∀ i, a i = 0 ∨ a i = -1) → Φ (pw π a) = 0) → Φ = 0
def RationalMatrixFunctionalEquation : Prop := ∀ (D : ℕ) (Rp Rm : ℕ → Matrix (Fin D) (Fin D) ℂ) (B : Matrix (Fin D) (Fin D) ℂ) (Pp Pm n d : Polynomial ℂ) (ρ : ℝ) (Np Nm : Polynomial (Matrix (Fin D) (Fin D) ℂ)),
  Rp 0 = 1 → Rm 0 = 1 → IsUnit B → (∀ i j, Commute (Rp i) (Rp j)) → n ≠ 0 → d ≠ 0 → Pp.eval 0 = 1 → Pm.eval 0 = 1 →
  ((Pp.map (algebraMap ℂ (Matrix (Fin D) (Fin D) ℂ)) : Polynomial (Matrix (Fin D) (Fin D) ℂ)) : PowerSeries (Matrix (Fin D) (Fin D) ℂ)) * PowerSeries.mk Rp = Np → ((Pm.map (algebraMap ℂ (Matrix (Fin D) (Fin D) ℂ)) : Polynomial (Matrix (Fin D) (Fin D) ℂ)) : PowerSeries (Matrix (Fin D) (Fin D) ℂ)) * PowerSeries.mk Rm = Nm →
  (∀ t, Pp.eval t = 0 → ρ < ‖t‖) → (∀ s, Pm.eval s = 0 → ρ⁻¹ < ‖s‖) → 0 < ρ →
  (∀ t : ℂ, t ≠ 0 → (n.eval t * Pm.eval t⁻¹) • Np.eval (algebraMap ℂ _ t) = (d.eval t * Pp.eval t * t) • (Nm.eval (algebraMap ℂ _ t⁻¹) * B)) →
  B ∈ Algebra.adjoin ℂ (Set.range Rp) ∧ (∀ i, Rm i ∈ Algebra.adjoin ℂ (Set.range Rp)) ∧
    ∃ N : Polynomial (Matrix (Fin D) (Fin D) ℂ), ((n.map (algebraMap ℂ (Matrix (Fin D) (Fin D) ℂ)) : Polynomial (Matrix (Fin D) (Fin D) ℂ)) : PowerSeries (Matrix (Fin D) (Fin D) ℂ)) * PowerSeries.mk Rp = N
def NoPole : Prop := ∀ (a : ℕ → ℝ) (β : Multiset ℂ) (I : PowerSeries ℂ) (q c C : ℝ) (d n₀ : ℕ), 1 ≤ d → 1 < q → 0 < c → (∀ n, 0 ≤ a n) → (∀ n, n₀ ≤ n → c * q ^ n ≤ a n) →
  I * (β.bind fun x => β.map fun y => 1 - PowerSeries.C (x * (starRingEnd ℂ) y) * PowerSeries.X ^ d).prod = PowerSeries.mk (fun n => (a n : ℂ)) →
  (∀ n, ‖PowerSeries.coeff n I‖ ≤ C * q ^ n) → ∀ x ∈ β, ‖x‖ ^ 2 < q ^ d
def Lat (φ : (Fin k → K) ≃+ (Fin k → K)) := {L : Submodule O (Fin k → K) // L.FG ∧ Submodule.span K (L : Set (Fin k → K)) = ⊤ ∧ ∀ x ∈ L, φ x ∈ L}
def mu (φ : (Fin k → K) ≃+ (Fin k → K)) (L' L : Lat O φ) : ℤ := if L'.1 ≤ L.1 ∧ ∀ x ∈ L.1, φ x ∈ L'.1 ∧ (π : K) • x ∈ L'.1 then
  (-1) ^ (Module.length O (L.1 ⧸ L'.1.submoduleOf L.1)).toNat * (Nat.card (κ O) : ℤ) ^ (Module.length O (L.1 ⧸ L'.1.submoduleOf L.1)).toNat.choose 2 else 0
def Mob := All fun K _ O π _ _ _ k => ∀ (si : K ≃+* K) (φ : (Fin (k + 1) → K) ≃+ (Fin (k + 1) → K)), (∀ x, si x ∈ O ↔ x ∈ O) → (∀ c x, φ (c • x) = si c • φ x) →
  (∀ L : Lat O φ, ∃ N, ∀ x ∈ L.1, (π : K)⁻¹ • φ^[N] x ∈ L.1) →
  (∀ L : Lat O φ, {L' | mu O π φ L' L ≠ 0}.Finite ∧ {L' | mu O π φ L L' ≠ 0}.Finite ∧ ∑ᶠ L', mu O π φ L' L = 0 ∧ ∑ᶠ L', mu O π φ L L' = 0) ∧
  ∀ L' M : Lat O φ, L'.1 ≤ M.1 → ∑ᶠ (L : Lat O φ) (_ : L.1 ≤ M.1), mu O π φ L' L = if L' = M then 1 else 0
def Nrm : Prop := ∀ (F F' R : Type) [Field F] [Field F'] [Finite F'] [Algebra F F'] [Ring R] [Algebra F R] [Module.Finite F R] (s : F' ≃ₐ[F] F'), Subgroup.zpowers s = ⊤ →
  let th := Algebra.TensorProduct.map (s : F' →ₐ[F] F') (AlgHom.id F R); let N := fun x => ((List.range (Module.finrank F F')).map fun i => th^[i] x).prod
  ((∀ x y : R, Commute x y) → (∀ g : Rˣ, ∃ e, N e = 1 ⊗ₜ (g : R)) ∧ ∀ e, N e = 1 → ∃ u, IsUnit u ∧ e * th u = u) ∧
  ∀ J : NonUnitalSubalgebra F R, (∀ x ∈ J, IsNilpotent x) → (∀ e, e - 1 ∈ J.toSubmodule.baseChange F' → N e = 1 → ∃ u, u - 1 ∈ J.toSubmodule.baseChange F' ∧ e * th u = u) ∧
    ((∀ x ∈ J, ∀ y ∈ J, Commute x y) → ∀ g ∈ J, ∃ e, e - 1 ∈ J.toSubmodule.baseChange F' ∧ N e = 1 ⊗ₜ (1 + g))
end PadicSections.G.FunctionFieldLanglands.Lo
