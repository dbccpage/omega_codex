import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.KummerFamily

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

def S2Base (S Si : Set (ValuationSubring K)) {t : ℕ} (h : Fin t → K) : Prop :=
  Si.Finite ∧ S ⊆ Si ∧ (∀ i, h i ≠ 0) ∧
    ∀ s : ValuationSubring K, s ≠ ⊤ → s ∉ Si → ∀ i, s.valuation (h i) = 1

def S2A (p l : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) : Prop :=
  ∃ g' : ℕ, 1 ≤ g' ∧ ¬ p ∣ g' ∧ ∃ (Si : Set (ValuationSubring K)) (t : ℕ) (h : Fin t → K),
    S2Base S Si h ∧ ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n,
    ∃ (ga : (HR.kF (K := K) p)ˣ) (e : Fin t → ℤ), ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ d : ℕ, HE.DegIs p u d →
      d ∣ orderOf (p : ZMod (l ^ b)) →
      u.valuation (((GenusZeroPrimeToP.xOf (bU u) x : HR.kF (K := K) p) : HE.Cl K) ^ g' -
        ((ga : HR.kF (K := K) p) : HE.Cl K) * ∏ i, algebraMap K (HE.Cl K) (h i) ^ e i) < 1

def S2K (p l : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (kl : KummerFamily K n) : Prop :=
  ∃ (Si : Set (ValuationSubring K)) (t : ℕ) (h : Fin t → K), S2Base S Si h ∧
    ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ c : ℕ, ∃ (ga' : (HR.kF (K := K) p)ˣ) (e' : Fin t → ℤ) (w : HE.Cl K), w ≠ 0 ∧
      w ^ (l ^ c) = ((ga' : HR.kF (K := K) p) : HE.Cl K) * ∏ i, algebraMap K (HE.Cl K) (h i) ^ e' i ∧
      ∀ g : HE.GK K, kl x c g = g w / w

theorem kv_of_approximation_of_kummer {p l : ℕ} {S : Set (ValuationSubring K)} {n : ℕ} {bU : PointsAtPlaces p K n}
    {kl : KummerFamily K n} (hA : S2A p l S bU) (hK : S2K p l S kl) : KummerApproximationProperty p l S bU kl := by
  obtain ⟨g', hg1, hgp, Si1, t1, h1, ⟨hf1, hs1, hn1, hv1⟩, b0, hA⟩ := hA
  obtain ⟨Si2, t2, h2, ⟨hf2, hs2, hn2, hv2⟩, hK⟩ := hK
  refine ⟨g', hg1, hgp, Si1 ∪ Si2, hf1.union hf2, hs1.trans Set.subset_union_left, t1 + t2,
    Fin.append h1 h2, ?_, ?_, b0, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hn1 i
    · simpa using hn2 i
  · intro s hs hsi i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hv1 s hs (fun h => hsi (Or.inl h)) i
    · simpa using hv2 s hs (fun h => hsi (Or.inr h)) i
  · intro b hb x hx
    refine ⟨?_, fun c => ?_⟩
    · obtain ⟨ga, e, he⟩ := hA b hb x hx
      refine ⟨ga, Fin.append e 0, fun u hu d hd hdo => ?_⟩
      have hu1 : u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si1 := ⟨hu.1, fun h => hu.2 (Or.inl h)⟩
      rw [Fin.prod_univ_add]
      simpa using he u hu1 d hd hdo
    · obtain ⟨ga', e', w, hw, hw', hk⟩ := hK x hx c
      refine ⟨ga', Fin.append 0 e', w, hw, ?_, hk⟩
      rw [Fin.prod_univ_add]
      simpa using hw'

def ApproximationClauseStatement (RP : RepresentationClauseType) : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → RP p l K S n bU → S2A p l S bU

def KummerClauseStatement (RP : RepresentationClauseType) : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → RP p l K S n bU → S2K p l S kl

theorem twoAdicTowerPoints_of_approximation_of_kummer (RP : RepresentationClauseType) (hA : ApproximationClauseStatement RP) (hK : KummerClauseStatement RP) : S2 RP := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hKf hC S hS bU kl hB hk hR
  exact kv_of_approximation_of_kummer (hA p l n hp hl hpl hn ka K hKf hC S hS bU kl hB hk hR)
    (hK p l n hp hl hpl hn ka K hKf hC S hS bU kl hB hk hR)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
