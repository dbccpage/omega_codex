import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.Statement

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def PlaceOffFiniteSetExists : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ T : Set (ValuationSubring K), T.Finite →
    ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ T

def NrLResP {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p l : ℕ) (π : E →* HE.GK K) (b : Fin n → Option (HR.kF (K := K) p))
    (al : PrimeToPTowerGaloisGroup p b ≃ₜ* π.ker) (hle : HR.MarkedLineTower l b ≤ PrimeToPTowerField p b) (q : π.ker →* HR.MarkedLineGaloisGroup l b) : Prop :=
  ∀ (τ : PrimeToPTowerGaloisGroup p b) (x : HR.MarkedLineTower l b),
    ((q (al τ) x : HR.MarkedLineTower l b) : AlgebraicClosure (RatFunc (HR.kF (K := K) p))) =
      ((τ ⟨x.1, hle x.2⟩ : PrimeToPTowerField p b) : AlgebraicClosure (RatFunc (HR.kF (K := K) p)))

def RestrictionIsProLQuotient : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K), Continuous π → Function.Surjective π → ∀ (n : ℕ) (c : Fin n → π.ker)
    (u : ValuationSubring (HE.Cl K)) (d : ℕ) (b : Fin n → Option (HR.kF (K := K) p))
    (al : PrimeToPTowerGaloisGroup p b ≃ₜ* π.ker), IsDatumWithMarking p π c u d b al → ∀ l : ℕ, l.Prime → l ≠ p →
    ∃ hle : HR.MarkedLineTower l b ≤ PrimeToPTowerField p b, ∃ q : π.ker →* HR.MarkedLineGaloisGroup l b, NrLResP p l π b al hle q ∧
      Continuous q ∧ Function.Surjective q ∧
      q.ker = ⨅ (N : Subgroup π.ker) (_ : IsOpen (N : Set π.ker)) (_ : N.Normal)
        (_ : ∃ m : ℕ, N.index = l ^ m), N ∧
      (∀ i, ∃ W : towerPlace (HR.kF (K := K) p) (RatFunc (HR.kF (K := K) p))
          (AlgebraicClosure (RatFunc (HR.kF (K := K) p))) l (HR.ptS b),
        twOverSet (HR.kF (K := K) p) (RatFunc (HR.kF (K := K) p)) {V | HR.OverPt (b i) V} _ W.1 ∧
        (Subgroup.zpowers (c i)).topologicalClosure.map q = twStab W) ∧
      ∃ (e : E) (ghb : HR.MarkedLineTower l b ≃+* HR.MarkedLineTower l b), HE.Fr p (π e) u d ∧ HR.FixesLineCoordinate l b ghb ∧
        HR.ActsAsPowOnConstants l b (p ^ d) ghb ∧ ∀ f : π.ker,
          twIsConj ghb (q f) (q ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩)

def TowerReductionOffFinite : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (n : ℕ), 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ l : ℕ, l.Prime → l ≠ p → ∀ a : Fin n → Option (HE.Cl K), HR.PtNorm a →
    (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) →
  ∃ T : Set (ValuationSubring K), T.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ T →
  ∀ b : Fin n → Option (HR.kF (K := K) p), HR.PtNorm b →
  ∀ τ : HR.kF (K := K) p ≃+* HR.kF (K := K) p, (∀ i, RedEq p u (a i) ((b i).map τ)) →
  ∃ ρ : HR.MarkedLineGaloisGroup l a ≃ₜ* HR.MarkedLineGaloisGroup l b,
    (∀ i (Wb : towerPlace (HR.kF (K := K) p) (RatFunc (HR.kF (K := K) p))
        (AlgebraicClosure (RatFunc (HR.kF (K := K) p))) l (HR.ptS b)),
      twOverSet (HR.kF (K := K) p) (RatFunc (HR.kF (K := K) p)) {V | HR.OverPt (b i) V} _ Wb.1 →
      ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a),
        twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a i) V} _ W.1 ∧
        (twStab Wb).map ρ.symm.toMulEquiv.toMonoidHom = twStab W) ∧
    (∀ (g : HE.GK K) (d : ℕ), HE.Fr p g u d → ∀ ghb : HR.MarkedLineTower l b ≃+* HR.MarkedLineTower l b,
      HR.FixesLineCoordinate l b ghb → HR.ActsAsPowOnConstants l b (p ^ d) ghb →
      ∃ gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a gh ∧
        (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) ∧
        ∀ s s' : HR.MarkedLineGaloisGroup l b, twIsConj ghb s s' → twIsConj gh (ρ.symm s) (ρ.symm s')) ∧
    ∀ (i : Fin n) (cc : ℕ) (y : HR.MarkedLineTower l a), y ^ (l ^ cc) = HR.tM l a - HR.cM l a ((a i).getD 0) →
      ∃ yb : HR.MarkedLineTower l b, yb ^ (l ^ cc) = HR.tM l b - HR.cM l b ((b i).getD 0) ∧
        ∀ (s : HR.MarkedLineGaloisGroup l a) (ze : HE.Cl K), s y = HR.cM l a ze * y →
          ∃ ζ : HR.kF (K := K) p, (ζ : HE.Cl K) = ze ∧ ρ s yb = HR.cM l b (τ.symm ζ) * yb

def KummerClassNormalization : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p → ∃ T : Set (ValuationSubring K), T.Finite ∧
    ∀ u ∈ closurePlacesOffSet S, HE.below u ∉ T → ∀ (d : ℕ) (b : Fin n → Option (HR.kF (K := K) p))
      (al : PrimeToPTowerGaloisGroup p b ≃ₜ* π.ker), IsDatumWithMarking p π c u d b al →
    ∃ τ : HR.kF (K := K) p ≃+* HR.kF (K := K) p, (∀ i, RedEq p u (a i) ((b i).map τ)) ∧
    ∀ (hle : HR.MarkedLineTower l b ≤ PrimeToPTowerField p b) (q : π.ker →* HR.MarkedLineGaloisGroup l b), NrLResP p l π b al hle q →
    ∀ x ∈ finiteCuspTriples n, ∀ (cc : ℕ) (yb : HR.MarkedLineTower l b),
      yb ^ (l ^ cc) = HR.tM l b - HR.cM l b ((b x.1).getD 0) →
    ∀ g : HE.GK K, FixesConstants₂ p g → ∀ e e' : E, π e = g → π e' = g → NormalizesCuspSubgroup π c x.2.1 e →
      NormalizesCuspSubgroup π c x.2.2 e' → ∀ f : π.ker, (f : E) = e * e'⁻¹ → ∀ ζ : HR.kF (K := K) p,
      q f yb = HR.cM l b (τ.symm ζ) * yb → ∀ r : HE.Cl K, r ^ (l ^ cc) = xOf a x →
      g r = (ζ : HE.Cl K) * r

theorem proLSpecialization_of_reduction (hU : PlaceOffFiniteSetExists) (hQ : RestrictionIsProLQuotient) (hR : TowerReductionOffFinite) (hN : KummerClassNormalization) :
    ProLSpecialization := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg
    a ha hx l hl hlp
  obtain ⟨TN, hTN, hNu⟩ :=
    hN p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl hlp
  obtain ⟨TR, hTR, hRu⟩ := hR p hp n hn ka' K hK l hl hlp a ha.1 ha.2.1
  obtain ⟨u1, hu1t, hu1⟩ := hU p hp ka' K hK (S ∪ TN ∪ TR) ((hS.union hTN).union hTR)
  have hu1S : u1 ∈ closurePlacesOffSet S := ⟨hu1t, fun h => hu1 (Or.inl (Or.inl h))⟩
  obtain ⟨d1, b1, hD1⟩ := hu u1 hu1S
  obtain ⟨al1, hA1⟩ := (datum_iff_isDatumWithMarking p π c u1 d1 b1).1 hD1
  obtain ⟨τ, hτ, hNq⟩ := hNu u1 hu1S (fun h => hu1 (Or.inl (Or.inr h))) d1 b1 al1 hA1
  obtain ⟨hle, q, hres, hqc, hqs, hqk, hqi, e1, ghb, hFr, hFT, hPK, hconj⟩ :=
    hQ p hp ka' K hK E π hπ hπs n c u1 d1 b1 al1 hA1 l hl hlp
  obtain ⟨ρ, hρi, hρF, hρK⟩ := hRu u1 hu1t (fun h => hu1 (Or.inr h)) b1 hA1.2.1 τ hτ
  refine ⟨ρ.symm.toMulEquiv.toMonoidHom.comp q, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨u1, d1, e1, hu1S, hFr.1, hFr, ?_⟩⟩
  · exact ρ.symm.continuous.comp hqc
  · exact ρ.symm.surjective.comp hqs
  · rw [← hqk]; ext f; simp [MonoidHom.mem_ker]
  · intro i
    obtain ⟨Wb, hWb, hZ⟩ := hqi i
    obtain ⟨W, hW, hS'⟩ := hρi i Wb hWb
    exact ⟨W, hW, by rw [← Subgroup.map_map, hZ, hS']⟩
  · intro x hx cc y hy g hg e e' he he' hz hz' f hf ze hze r hr
    obtain ⟨yb, hyb, hK'⟩ := hρK x.1 cc y hy
    obtain ⟨ζ, hζ, hq⟩ := hK' _ ze hze
    have hq' : q f yb = HR.cM l b1 (τ.symm ζ) * yb := by
      convert hq using 3; exact (ρ.apply_symm_apply (q f)).symm
    rw [← hζ]
    exact hNq hle q hres x hx cc yb hyb g hg e e' he he' hz hz' f hf ζ hq' r hr
  · obtain ⟨gh, hgT, hgc, hgconj⟩ := hρF (π e1) d1 hFr ghb hFT hPK
    exact ⟨gh, hgT, hgc, fun f => hgconj _ _ (hconj f)⟩

end GenusZeroPrimeToP
end G
end PadicSections
