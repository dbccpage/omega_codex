import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.CrossedMaps

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def CuspCyclicClosure {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E} {n : ℕ}
    (c : Fin n → F) (i : Fin n) : Subgroup E :=
  (Subgroup.zpowers ((c i : F) : E)).topologicalClosure

def CuspClassCharacters {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : ℕ) (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (S : Set (ValuationSubring K)) (M : ℕ) :
    Prop :=
  (∀ (e : E) (i : Fin n), ∃ f ∈ π.ker, f * e ∈ Subgroup.normalizer (CuspCyclicClosure c i : Set E)) ∧
  ∃ (ch : Fin n → E → ZMod M) (w : E → ZMod M),
    (∀ i, ∀ a ∈ π.ker, ∀ b ∈ π.ker, ch i (a * b) = ch i a + ch i b) ∧
    (∀ i, ContinuousOn (ch i) (π.ker : Set E)) ∧
    (∀ i j : Fin n, i.1 ≠ 2 → j ≠ i → j.1 ≠ 2 → ch i (c j) = 0) ∧
    (∀ i j : Fin n, i.1 ≠ 2 → j.1 = 2 → ch i (c j) = 1) ∧
    (∀ (e : E) (ζ : HE.Cl K), ζ ^ M = 1 → π e ζ = ζ ^ (w e).val) ∧
    (∀ e : E, ∀ i : Fin n, i.1 ≠ 2 → ∀ f ∈ π.ker, ch i (e * f * e⁻¹) = w e * ch i f) ∧
    ∀ u ∈ closurePlacesOffSet S, ∀ (d : ℕ) (b : Fin n → Option (HR.kF (K := K) p)), HE.DegIs p u d → HR.PtNorm b →
      ∀ al : PrimeToPTowerGaloisGroup p b ≃ₜ* π.ker, MarkP π.ker c p b al →
      ∃ ζ : PrimeToPTowerField p b, IsPrimitiveRoot ζ M ∧ ∀ i : Fin n, i.1 ≠ 2 → ∀ y : PrimeToPTowerField p b,
        y ^ M = (tP p b - constInPrimeToPTower p b ((b i).getD 0))⁻¹ →
        ∀ σ : PrimeToPTowerGaloisGroup p b, σ y = ζ ^ (ch i ((al σ : π.ker) : E)).val * y

def CuspClassCharactersExist : Prop :=
  CofWith fun p K _ E _ _ _ π n c S => ∀ M : ℕ, 0 < M → M.Coprime p → CuspClassCharacters p π c S M

def CrossedMapProperties {K : Type} [Field K] (p : ℕ) (S : Set (ValuationSubring K)) (n d0 : ℕ)
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) : Prop :=
  ∀ x ∈ finiteCuspTriples n, ∀ D : ℕ, 0 < D → d0 ∣ D →
    (∀ g, ka x D g ^ (p ^ D - 1) = 1) ∧
    (∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ ∀ g, ∀ h ∈ N, ka x D (g * h) = ka x D g) ∧
    (∀ g h, ka x D (g * h) = ka x D g * g (ka x D h)) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ S → ∀ g, HE.InertAt g w → ka x D g = 1) ∧
    ∀ D' : ℕ, 0 < D' → D ∣ D' → ∀ g, ka x D' g ^ ((p ^ D' - 1) / (p ^ D - 1)) = ka x D g

def KummerCondition {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (d : ℕ)
    (b : Fin n → Option (HR.kF (K := K) p)) (al : PrimeToPTowerGaloisGroup p b ≃ₜ* π.ker)
    (σ : HR.kF (K := K) p ≃+* HR.kF (K := K) p) (d0 : ℕ)
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) : Prop :=
  ∀ D : ℕ, 0 < D → d0 ∣ D → d ∣ D → ∀ x ∈ finiteCuspTriples n,
    ∀ y : PrimeToPTowerField p b, y ^ (p ^ D - 1) = tP p b - constInPrimeToPTower p b ((b x.1).getD 0) → ∀ g : HE.GK K,
      ∀ e e' : E, π e = g → π e' = g → NormalizesCuspSubgroup π c x.2.1 e → NormalizesCuspSubgroup π c x.2.2 e' → ∀ τ : PrimeToPTowerGaloisGroup p b,
      ((al τ : π.ker) : E) = e * e'⁻¹ → ∀ ζ : HR.kF (K := K) p, τ y = constInPrimeToPTower p b ζ * y →
      ka x D g = ((σ ζ : HR.kF (K := K) p) : HE.Cl K)

def FrobeniusCondition {K : Type} [Field K] {n : ℕ} (p : ℕ) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    (b : Fin n → Option (HR.kF (K := K) p)) (σ : HR.kF (K := K) p ≃+* HR.kF (K := K) p) (d0 : ℕ)
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) : Prop :=
  ∀ D : ℕ, 0 < D → d0 ∣ D → d ∣ D → ∀ x ∈ finiteCuspTriples n,
    ∀ g, HE.Fr p g u D → ka x D g = ((σ (xOf b x) : HR.kF (K := K) p) : HE.Cl K)

def RootsOfUnityAligned {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p : ℕ) (π : E →* HE.GK K) (b0 : Fin n → Option (HR.kF (K := K) p))
    (al0 : PrimeToPTowerGaloisGroup p b0 ≃ₜ* π.ker) (b : Fin n → Option (HR.kF (K := K) p)) (al : PrimeToPTowerGaloisGroup p b ≃ₜ* π.ker)
    (si : HR.kF (K := K) p ≃+* HR.kF (K := K) p) : Prop :=
  ∀ M : ℕ, 0 < M → M.Coprime p → ∀ i : Fin n, i.1 ≠ 2 → ∀ (f : π.ker) (y : PrimeToPTowerField p b) (y0 : PrimeToPTowerField p b0),
    y ^ M = tP p b - constInPrimeToPTower p b ((b i).getD 0) → y0 ^ M = tP p b0 - constInPrimeToPTower p b0 ((b0 i).getD 0) →
    ∀ ze ze0 : HR.kF (K := K) p, al.symm f y = constInPrimeToPTower p b ze * y → al0.symm f y0 = constInPrimeToPTower p b0 ze0 * y0 →
      ze0 = si ze

def KummerConditionBaseExists : Prop :=
  CofWith fun p K _ E _ _ _ π n c S => (∀ M : ℕ, 0 < M → M.Coprime p → CuspClassCharacters p π c S M) →
    ∃ u0 ∈ closurePlacesOffSet S, ∃ d0 b0 al0, IsDatumWithMarking p π c u0 d0 b0 al0 ∧ ∃ ka, CrossedMapProperties p S n d0 ka ∧
      KummerCondition p π c d0 b0 al0 (RingEquiv.refl _) d0 ka

def RootsOfUnityAlignmentExists : Prop :=
  CofWith fun p K _ E _ _ _ π n c S => (∀ M : ℕ, 0 < M → M.Coprime p → CuspClassCharacters p π c S M) →
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0 al0, IsDatumWithMarking p π c u0 d0 b0 al0 → ∀ u ∈ closurePlacesOffSet S, ∀ d b al,
      IsDatumWithMarking p π c u d b al → ∃ si, RootsOfUnityAligned p π b0 al0 b al si

def KummerConditionTransport : Prop :=
  CofWith fun p K _ E _ _ _ π n c S => ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0 al0, IsDatumWithMarking p π c u0 d0 b0 al0 →
    ∀ ka, KummerCondition p π c d0 b0 al0 (RingEquiv.refl _) d0 ka → ∀ u ∈ closurePlacesOffSet S, ∀ d b al si,
      IsDatumWithMarking p π c u d b al → RootsOfUnityAligned p π b0 al0 b al si → KummerCondition p π c d b al si d0 ka

def FrobeniusConditionOfKummer : Prop :=
  CofWith fun p K _ E _ _ _ π n c S => (∀ M : ℕ, 0 < M → M.Coprime p → CuspClassCharacters p π c S M) →
    ∀ d0 ka, CrossedMapProperties p S n d0 ka → ∀ u ∈ closurePlacesOffSet S, ∀ d b al σ, IsDatumWithMarking p π c u d b al →
      KummerCondition p π c d b al σ d0 ka → FrobeniusCondition p u d b σ d0 ka

def CrossRatioFrobeniusPower : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F], (p : F) = 0 → ∀ (σ : F ≃+* F) (d : ℕ), 1 ≤ d →
    ∀ {n : ℕ} (b : Fin n → Option F), (∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) →
      ∃ j : ℕ, ∀ x ∈ finiteCuspTriples n, σ (xOf b x) = xOf b x ^ (p ^ j)

theorem natCast_char_eq_zero_in_constants {ka K : Type} [Field ka] [Field K] [Algebra ka K] (p : ℕ) [CharP ka p] :
    ((p : HR.kF (K := K) p) : HE.Cl K) = 0 := by
  have h : (p : HE.Cl K) = 0 := by
    rw [← map_natCast (algebraMap K (HE.Cl K)), ← map_natCast (algebraMap ka K),
      CharP.cast_eq_zero, map_zero, map_zero]
  exact (map_natCast (HR.kF (K := K) p).subtype p).trans h

theorem existsDatumAndCrossedMaps_of_crossRatioFrobeniusPower (hA : CuspClassCharactersExist) (hK0s : KummerConditionBaseExists) (hZ : RootsOfUnityAlignmentExists) (hT : KummerConditionTransport)
    (hV : FrobeniusConditionOfKummer) (hFin : CrossRatioFrobeniusPower) : ExistsDatumAndCrossedMaps := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu
  have hAo := hA p n hp hn ka' K hK E π hπ hπs c S hS hInn hu
  obtain ⟨u0, hu0, d0, b0, al0, hD0, ka, hP, hK0⟩ :=
    hK0s p n hp hn ka' K hK E π hπ hπs c S hS hInn hu hAo
  have hF : ∀ u ∈ closurePlacesOffSet S, ∀ d b al, IsDatumWithMarking p π c u d b al → ∃ σ, KummerCondition p π c d b al σ d0 ka ∧
      FrobeniusCondition p u d b σ d0 ka := fun u hu' d b al h => by
    obtain ⟨si, hsi⟩ := hZ p n hp hn ka' K hK E π hπ hπs c S hS hInn hu hAo u0 hu0 d0 b0 al0 hD0
      u hu' d b al h
    have hk := hT p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 al0 hD0 ka hK0
      u hu' d b al si h hsi
    exact ⟨si, hk, hV p n hp hn ka' K hK E π hπ hπs c S hS hInn hu hAo d0 ka hP u hu' d b al si h hk⟩
  have h0 : (p : HR.kF (K := K) p) = 0 := Subtype.ext (natCast_char_eq_zero_in_constants (ka := ka') (K := K) p)
  refine ⟨u0, hu0, d0, b0, (datum_iff_isDatumWithMarking p π c u0 d0 b0).2 ⟨al0, hD0⟩, ka, ⟨hP, ?_⟩, ?_⟩
  · intro u hu' d b hb D hD hd0 hd
    obtain ⟨al, hal⟩ := (datum_iff_isDatumWithMarking p π c u d b).1 hb
    by_cases h : u = u0 ∧ d = d0 ∧ b = b0
    · obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨0, fun _ _ _ => rfl, fun x hx g hg => ?_⟩
      have := hV p n hp hn ka' K hK E π hπ hπs c S hS hInn hu hAo d ka hP u hu' d b al0
        (RingEquiv.refl _) hD0 hK0 D hD hd0 hd x hx g hg
      simpa using this
    · obtain ⟨σ, -, hf⟩ := hF u hu' d b al hal
      obtain ⟨-, -, hfix, -, -, -, -, e, hFr, -⟩ := hal
      obtain ⟨j, hj⟩ := hFin p hp (HR.kF (K := K) p) h0 σ d hFr.1 b hfix
      refine ⟨j, fun a1 a2 a3 => absurd ⟨a1, a2, a3⟩ h, fun x hx g hg => ?_⟩
      rw [hf D hD hd0 hd x hx g hg, hj x hx]
      simp
  · intro u hu' d b al hal
    obtain ⟨σ, hk, hf⟩ := hF u hu' d b al hal
    exact ⟨σ, fun D hD hd0 hd x hx =>
      ⟨hf D hD hd0 hd x hx, fun y hy g _ => hk D hD hd0 hd x hx y hy g⟩⟩

end GenusZeroPrimeToP
end G
end PadicSections
