import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR SpecialisationDatum

def CanonicalGeneratorKummerCriterion : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (l : ℕ) (S : Set (HPlace k (RatFunc k)))
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) (V : HPlace k (RatFunc k)),
    W.1.comap (algebraMap (RatFunc k) _) = V.1 → ∀ s : RatFunc k, IsUnif V s →
    ∀ (b : ℕ) (y0 : twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S),
    y0 ^ (l ^ b) = algebraMap (RatFunc k) _ s →
    ∀ (ze : k) (si : towerGaloisGroup₂ k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S), ze ^ (l ^ b) = 1 →
      (FrattiniFrame.IsCanonicalGeneratorAtLevel l b ze W si ↔
        si ∈ twStab W ∧ si y0 = algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) ze) * y0)

def TowerRootOfUnityIsConstant : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (l : ℕ) (S : Set (HPlace k (RatFunc k)))
    (x : twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) (N : ℕ), 1 ≤ N → x ^ N = 1 →
    ∃ c : k, x = algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) c)

def RootOfUnityResidueInjective : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → Good p l u a → ∀ (b : ℕ) (x y : HE.Cl K) (hx : x ∈ u) (hy : y ∈ u),
    x ^ (l ^ b) = 1 → y ^ (l ^ b) = 1 → res u x hx = res u y hy → x = y

def ExistsCompatibleKummerRoots : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a))),
    Over l a (a i) W → Over l (abar u a) (abar u a i) Wb → ∀ b : ℕ,
    ∃ (s : RatFunc (HE.Cl K)) (y0 : MarkedLineTower l a) (hy : y0 ∈ D.w) (sb : RatFunc (ClosureResidueField u)) (yb : MarkedLineTower l (abar u a)),
      (∀ V : HPlace (HE.Cl K) (RatFunc (HE.Cl K)), W.1.comap (algebraMap _ _) = V.1 → IsUnif V s) ∧
      y0 ^ (l ^ b) = algebraMap _ _ s ∧
      (∀ Vb : HPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)), Wb.1.comap (algebraMap _ _) = Vb.1 → IsUnif Vb sb) ∧
      yb ^ (l ^ b) = algebraMap _ _ sb ∧
      (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j (IsLocalRing.residue D.w ⟨y0, hy⟩)

theorem ne_zero_of_isUnif₉ {k F : Type} [Field k] [Field F] [Algebra k F] (V : HPlace k F) (s : F)
    (hs : IsUnif V s) : s ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ : ∃ x, x ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun x _ => h x)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
  have h1 : V.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.mp ((ValuationSubring.valuation_le_one_iff V.1 x).not.mpr hx))
  have := hs.2 _ h1
  rw [map_zero] at this
  exact inv_ne_zero hx0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))

theorem cM_mem_of_mem {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    {u : ValuationSubring (HE.Cl K)} (D : Dat l a u) (c : HE.Cl K) (hc : c ∈ u) : cM l a c ∈ D.w := by
  have h : algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c ∈ D.Ot := by
    have := (D.gauss (Polynomial.C c)).2 (fun m => by
      rw [Polynomial.coeff_C]
      split_ifs
      · exact hc
      · exact u.zero_mem)
    rwa [RatFunc.algebraMap_C] at this
  rw [← D.wOver] at h
  exact h

theorem key_specialisation_kummer_root {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    {u : ValuationSubring (HE.Cl K)} (D : Dat l a u) (si : MarkedLineGaloisGroup l a) (y0 : MarkedLineTower l a) (hy : y0 ∈ D.w)
    (yb : MarkedLineTower l (abar u a))
    (hj : (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j (IsLocalRing.residue D.w ⟨y0, hy⟩))
    (om : HE.Cl K) (hom : om ∈ u) (h : si y0 = cM l a om * y0) :
    D.sp si yb = cM l (abar u a) (res u om hom) * yb := by
  have hcw := cM_mem_of_mem D om hom
  have hc := D.comp si y0 hy yb hj
  apply Subtype.ext
  rw [hc]
  have he : (⟨si y0, (D.keep si y0).2 hy⟩ : D.w) = ⟨cM l a om, hcw⟩ * ⟨y0, hy⟩ :=
    Subtype.ext h
  rw [he, map_mul, map_mul, D.jC om hom hcw, ← hj]
  rfl

theorem mem_valuationSubring_of_pow_eq_one₃ {F : Type} [Field F] (u : ValuationSubring F) (c : F) (N : ℕ)
    (hN : N ≠ 0) (h : c ^ N = 1) : c ∈ u := by
  by_contra hc
  have h1 : 1 < u.valuation c := not_le.mp ((u.valuation_le_one_iff c).not.mpr hc)
  have := one_lt_pow₀ h1 hN
  rw [← map_pow, h, map_one] at this
  exact lt_irrefl _ this

theorem canonicalGeneratorsCorrespond_of (hK : CanonicalGeneratorKummerCriterion) (hC : TowerRootOfUnityIsConstant) (hR : RootOfUnityResidueInjective)
    (hRt : ExistsCompatibleKummerRoots) : CanonicalGeneratorsCorrespond := by
  intro K _ p l n a u hl hn ha hu D i W Wb hW hWb heq b ze hz si hze
  obtain ⟨s, y0, hy, sb, yb, hs, hy0, hsb, hyb, hj⟩ := hRt K p l n a u hl hn ha hu D i W Wb hW hWb b
  obtain ⟨V, -, hV⟩ := hW
  obtain ⟨Vb, -, hVb⟩ := hWb
  have : IsAlgClosed (ClosureResidueField u) := GrdNineADropBasic_res_algClosed u
  have hzb : res u ze hz ^ (l ^ b) = 1 := by
    rw [res, ← map_pow]
    have : (⟨ze, hz⟩ : u) ^ (l ^ b) = 1 := Subtype.ext (by simpa using hze)
    rw [this, map_one]
  rw [hK _ l _ W V hV s (hs V hV) b y0 hy0 ze si hze,
    hK _ l _ Wb Vb hVb sb (hsb Vb hVb) b yb hyb (res u ze hz) (D.sp si) hzb]
  have hst : si ∈ twStab W ↔ D.sp si ∈ twStab Wb := by
    rw [← heq]
    constructor
    · intro h
      exact ⟨si, h, rfl⟩
    · rintro ⟨t, ht, htt⟩
      have : t = si := D.sp.injective htt
      exact this ▸ ht
  have hyp525 : y0 ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy0
    exact ne_zero_of_isUnif₉ V s (hs V hV)
      ((algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).injective (by rw [← hy0, map_zero]))
  have hybne : yb ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hyb
    exact ne_zero_of_isUnif₉ Vb sb (hsb Vb hVb)
      ((algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a))).injective (by rw [← hyb, map_zero]))
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hst.1 h1, key_specialisation_kummer_root D si y0 hy yb hj ze hz h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hst.2 h1, ?_⟩
    have hx : (si y0 * y0⁻¹) ^ (l ^ b) = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hy0, AlgEquiv.commutes, mul_inv_cancel₀]
      rw [← hy0]
      exact pow_ne_zero _ hyp525
    obtain ⟨c, hc⟩ := hC _ l _ _ (l ^ b) (Nat.one_le_pow _ _ hl.pos) hx
    have hsi : si y0 = cM l a c * y0 := by
      rw [cM, ← hc, mul_assoc, inv_mul_cancel₀ hyp525, mul_one]
    have hcN : c ^ (l ^ b) = 1 := by
      apply (algebraMap (HE.Cl K) (RatFunc (HE.Cl K))).injective
      apply (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).injective
      rw [map_pow, map_pow, ← hc, hx, map_one, map_one]
    have hcu := mem_valuationSubring_of_pow_eq_one₃ u c _ (pow_ne_zero _ hl.ne_zero) hcN
    have h3 := key_specialisation_kummer_root D si y0 hy yb hj c hcu hsi
    have h4 : cM l (abar u a) (res u c hcu) = cM l (abar u a) (res u ze hz) :=
      mul_right_cancel₀ hybne (h3.symm.trans h2)
    have h5 : res u c hcu = res u ze hz :=
      (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u))).injective
        ((algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a))).injective h4)
    have h6 := hR K p l n a u hl hu b c ze hcu hz hcN hze h5
    rw [hsi, h6]
    rfl

end G
end PadicSections
