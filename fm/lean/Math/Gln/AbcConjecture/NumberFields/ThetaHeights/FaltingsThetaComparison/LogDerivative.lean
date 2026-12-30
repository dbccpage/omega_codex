module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Valuation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

def LogDerivBoundedOn {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (D : Derivation L' K' K') (F : IntermediateField L' K') (t : K') :
    Prop :=
  ∀ y ∈ F, y ≠ 0 → t * (y⁻¹ * D y) ∈ O

def LogDerivativeFiniteExtensionHenselian : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → (l : K') ∈ O → (l : K')⁻¹ ∉ O →
    ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) → (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∀ x : K', x ≠ 0 →
      (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O

def LogDerivativeFiniteExtensionOfHenselian : Prop :=
  LogDerivativeFiniteExtensionHenselian → LogDerivativeFiniteExtension

def LogDerivativeHenselianTower : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    ∃ (N : Type) (_ : Field N) (_ : Algebra L' N) (_ : Algebra K' N)
      (_ : IsScalarTower L' K' N) (ON : ValuationSubring N) (DN : Derivation L' N N)
      (T : IntermediateField L' N) (k : ℕ) (M : ℕ → IntermediateField L' N),
      ON.comap (algebraMap K' N) = O ∧
      (∀ z : K', DN (algebraMap K' N z) = algebraMap K' N (D z)) ∧
      F.map (IsScalarTower.toAlgHom L' K' N) ≤ T ∧
      ¬ l ∣ IntermediateField.relfinrank (F.map (IsScalarTower.toAlgHom L' K' N)) T ∧
      M 0 = T ∧
      (∀ i < k, M i ≤ M (i + 1) ∧ IntermediateField.relfinrank (M i) (M (i + 1)) = l) ∧
      M k = ⊤ ∧ k ≤ padicValNat l δ.factorial ∧
      (∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        ∀ y ∈ E, DN y ∈ E) ∧
      ∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        IsDiscreteValuationRing (ON.comap (algebraMap E N)) ∧
          HenselianLocalRing (ON.comap (algebraMap E N))

def LogDerivativeTameStep : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    LogDerivBoundedOn O D F ((l : K) ^ c) → LogDerivBoundedOn O D M ((l : K) ^ c)

def LogDerivativeWildStep : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    LogDerivBoundedOn O D F ((l : K) ^ c) → LogDerivBoundedOn O D M ((l : K) ^ (c + 1))

def LogDerivativeFiniteExtensionOf : Prop :=
  LogDerivativeFiniteExtensionOfHenselian → LogDerivativeHenselianTower →
    LogDerivativeTameStep → LogDerivativeWildStep → LogDerivativeFiniteExtension

private theorem logDerivativeFiniteExtensionHenselian_of_steps
    (hT : LogDerivativeHenselianTower) (hm : LogDerivativeTameStep)
    (hw : LogDerivativeWildStep) : LogDerivativeFiniteExtensionHenselian := by
  intro L' K' _ _ _ _ δ l hl F O hdvr hhen hfin hδ hlO hlO' D hDF hlog x hx
  obtain ⟨N, _, _, _, _, ON, DN, T, k, M, hON, hDN, hFT, hFTl, hM0, hMstep, hMk, hk, hDE, hE⟩ :=
    hT L' K' δ l hl F O hdvr hhen hfin hδ D hDF
  have hmem : ∀ z : K', algebraMap K' N z ∈ ON ↔ z ∈ O := by
    intro z; rw [← hON]; exact Iff.rfl
  have hcast : algebraMap K' N (l : K') = (l : N) := map_natCast _ _
  have hlN : (l : N) ∈ ON := hcast ▸ (hmem _).2 hlO
  have hlN' : (l : N)⁻¹ ∉ ON := by
    rw [← hcast, ← map_inv₀, hmem]; exact hlO'
  have hbase : LogDerivBoundedOn ON DN (F.map (IsScalarTower.toAlgHom L' K' N)) ((l : N) ^ 0) := by
    intro y hy hy0
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    rw [IsScalarTower.toAlgHom_apply] at hy0 ⊢
    have hz0 : z ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
    rw [pow_zero, one_mul, hDN, ← map_inv₀, ← map_mul, hmem]
    exact hlog z hz hz0
  have hF := hE _ le_rfl
  have htame := hm L' N l 0 hl _ T ON hFT hF.1 hF.2 hFTl hlN hlN' DN (hDE _ le_rfl) (hDE T hFT)
    hbase
  have hchain : ∀ i, i ≤ k → F.map (IsScalarTower.toAlgHom L' K' N) ≤ M i ∧
      LogDerivBoundedOn ON DN (M i) ((l : N) ^ i) := by
    intro i
    induction i with
    | zero => intro _; rw [hM0]; exact ⟨hFT, htame⟩
    | succ i ih =>
      intro hi
      obtain ⟨hle, hbd⟩ := ih (by omega)
      obtain ⟨hMM, hrank⟩ := hMstep i (by omega)
      have hMi := hE _ hle
      exact ⟨hle.trans hMM, hw L' N l i hl (M i) (M (i + 1)) ON hMM hMi.1 hMi.2 hrank hlN hlN'
        DN (hDE _ hle) (hDE _ (hle.trans hMM)) hbd⟩
  have hx' : algebraMap K' N x ≠ 0 := (map_ne_zero _).2 hx
  have htop := (hchain k le_rfl).2 (algebraMap K' N x) (by rw [hMk]; trivial) hx'
  rw [hDN, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at htop
  have hkE : k ≤ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) := by
    split_ifs with h
    · have h0 : padicValNat l δ.factorial = 0 :=
        padicValNat.eq_zero_of_not_dvd fun hd => by
          have := (Nat.Prime.dvd_factorial hl).1 hd; omega
      omega
    · omega
  rw [← Nat.sub_add_cancel hkE, pow_add, mul_assoc]
  exact O.mul_mem _ _ (O.pow_mem hlO _) htop

theorem logDerivativeFiniteExtensionOf_holds : LogDerivativeFiniteExtensionOf :=
  fun hred hT hm hw => hred (logDerivativeFiniteExtensionHenselian_of_steps hT hm hw)

def HenselianFiniteExtensionTrace : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (ON : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (ON.comap (algebraMap F N)) →
    HenselianLocalRing (ON.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E →
      IsDiscreteValuationRing (ON.comap (algebraMap E N)) ∧
        HenselianLocalRing (ON.comap (algebraMap E N))

def LogDerivativeHenselianTowerOf : Prop :=
  HenselianFiniteExtensionTrace → LogDerivativeHenselianTower

def HenselianExtensionExists : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L' K₁) (_ : Algebra K' K₁)
      (_ : IsScalarTower L' K' K₁) (O₁ : ValuationSubring K₁) (D₁ : Derivation L' K₁ K₁)
      (F₁ : IntermediateField L' K₁),
      O₁.comap (algebraMap K' K₁) = O ∧
      (∀ z : K', D₁ (algebraMap K' K₁ z) = algebraMap K' K₁ (D z)) ∧
      IsDiscreteValuationRing (O₁.comap (algebraMap F₁ K₁)) ∧
      HenselianLocalRing (O₁.comap (algebraMap F₁ K₁)) ∧ FiniteDimensional F₁ K₁ ∧
      Module.finrank F₁ K₁ ≤ Module.finrank F K' ∧ (∀ y ∈ F₁, D₁ y ∈ F₁) ∧
      ∀ y ∈ F₁, y ≠ 0 → y⁻¹ * D₁ y ∈ O₁

def LogDerivativeFiniteExtensionOfHenselianOf : Prop :=
  HenselianExtensionExists → LogDerivativeFiniteExtensionOfHenselian

def FiniteExtensionTraceDVR : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (ON : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (ON.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → IsDiscreteValuationRing (ON.comap (algebraMap E N))

def FiniteExtensionTraceHenselian : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (ON : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (ON.comap (algebraMap F N)) →
    HenselianLocalRing (ON.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → HenselianLocalRing (ON.comap (algebraMap E N))

theorem henselianFiniteExtensionTrace_of_halves (hD : FiniteExtensionTraceDVR)
    (hH : FiniteExtensionTraceHenselian) : HenselianFiniteExtensionTrace :=
  fun L' N _ _ _ _ F ON hfin hdvr hhen E hE =>
    ⟨hD L' N F ON hfin hdvr E hE, hH L' N F ON hfin hdvr hhen E hE⟩

def HenselianValuationSubringUnique : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Algebra.IsAlgebraic F Ω →
    ∀ W₁ W₂ : ValuationSubring Ω, HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
      W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) → W₁ = W₂

def FiniteExtensionTraceHenselianOf : Prop :=
  HenselianValuationSubringUnique → FiniteExtensionTraceHenselian

def HenselianClosureExists : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (M : Type) (_ : Field M) (_ : Algebra L' M) (_ : Algebra K' M)
      (_ : IsScalarTower L' K' M) (OM : ValuationSubring M) (E : IntermediateField L' M)
      (DE : Derivation L' E E),
      OM.comap (algebraMap K' M) = O ∧ F.map (IsScalarTower.toAlgHom L' K' M) ≤ E ∧
      (∀ (y : F) (hy : algebraMap K' M y ∈ E), ((DE ⟨_, hy⟩ : E) : M) = algebraMap K' M (D y)) ∧
      IsDiscreteValuationRing (OM.comap (algebraMap E M)) ∧
      HenselianLocalRing (OM.comap (algebraMap E M)) ∧
      ∀ y : E, y ≠ 0 → ((y⁻¹ * DE y : E) : M) ∈ OM

def HenselianExtensionExistsOf : Prop := HenselianClosureExists → HenselianExtensionExists

def HenselianIntegralSeparation : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (W₁ W₂ : ValuationSubring Ω),
    HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
    W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) →
    ∀ (p : Polynomial F) (y : Ω), p.Monic → (∀ i, p.coeff i ∈ W₁.comap (algebraMap F Ω)) →
      Polynomial.aeval y p = 0 → W₁.valuation y < 1 → W₂.valuation (1 + y) < 1 → False

def HenselianValuationSubringUniqueOf : Prop :=
  HenselianIntegralSeparation → HenselianValuationSubringUnique

end AbcNumberFields.ThetaHeights
