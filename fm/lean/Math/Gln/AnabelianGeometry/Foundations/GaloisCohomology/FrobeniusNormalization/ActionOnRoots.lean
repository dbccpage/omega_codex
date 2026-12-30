import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.ValuationOfConstantDifference

noncomputable section

namespace PadicSections
namespace G
namespace TameActionUniqueness

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

def Act (g : GK K) (p : ℕ) (F1 : Finset (Cl K)) (nf : Cl K → ℤ) : Prop :=
  ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : Cl K, IsPrimitiveRoot ze N ∧
    ∀ f ∈ F1, f ≠ 0 → ∀ w : Cl K, w ^ N = f → g w = ze ^ nf f * w

theorem act_one {g : GK K} {F1 : Finset (Cl K)} {nf : Cl K → ℤ} (h : Act g p F1 nf) {f : Cl K}
    (hf : f ∈ F1) (hf0 : f ≠ 0) {n : ℤ} (hn : nf f = n) :
    ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : Cl K, IsPrimitiveRoot ze N ∧
      ∀ w : Cl K, w ^ N = f → g w = ze ^ n * w := by
  intro N hN hc
  obtain ⟨ze, hze, h1⟩ := h N hN hc
  exact ⟨ze, hze, fun w hw => hn ▸ h1 f hf hf0 w hw⟩

theorem uniq_core (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] [Fact p.Prime]
    [CharP (Cl K) p] (hO : OmAx l D) {io : D.Om → Cl K} {ch : ℕ → ℕ → D.Om → GK K → Cl K}
    (hKo : EmbeddingWithCharacters p l D io ch) {M : ℕ}
    (hS2 : ∀ b, 1 ≤ b → ∀ x ∈ D.Omm M, x ≠ 0 → KummerClassVanishes p l D M x →
      ∀ g ∈ barPart (K := K) p (D.Km M).fixingSubgroup,
        ch M b x g ^ ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1)) = 1)
    {sw sw' : Cl K → Cl K} (hau : IsInverseConstantAutPair p sw sw') {yw : Cl K} (hyw : yw ∉ kSet (K := K) p)
    {x1 x2 : D.Om} (hx1M : x1 ∈ D.Omm M) (hx2M : x2 ∈ D.Omm M) (hx10 : x1 ≠ 0) (hx20 : x2 ≠ 0)
    {a a' : Cl K} (ha : a ∈ kSet (K := K) p) (ha' : a' ∈ kSet (K := K) p) (hne : a ≠ a')
    {m1 m2 C1 C2 : ℕ} {U1 U2 : Set (GK K)} (hm1 : m1 ≤ M) (hm2 : m2 ≤ M)
    (hxm1 : x1 ∈ D.Omm m1) (hxm2 : x2 ∈ D.Omm m2) (hC1 : Nat.Coprime C1 l)
    (hC2 : Nat.Coprime C2 l) (hU1 : IsOpen U1) (h1U1 : (1 : GK K) ∈ U1) (hU2 : IsOpen U2)
    (h1U2 : (1 : GK K) ∈ U2)
    (hA1 : ∀ b, 1 ≤ b → ∀ g ∈ U1, g ∈ barPart (K := K) p ⊤ → g ∈ GLa l D m1 b →
      ∀ w : Cl K, w ^ (Qb l D b - 1) = yw - a → ch m1 b x1 g ^ C1 = sw (g w / w) ^ C1)
    (hA2 : ∀ b, 1 ≤ b → ∀ g ∈ U2, g ∈ barPart (K := K) p ⊤ → g ∈ GLa l D m2 b →
      ∀ w : Cl K, w ^ (Qb l D b - 1) = yw - a' → ch m2 b x2 g ^ C2 = sw (g w / w) ^ C2)
    {v : Cl K → ℚ} (hvpos : 0 < v (yw - a))
    (hvm : ∀ a b : Cl K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b)
    (hvu : ∀ a b : Cl K, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (v a) (v b) ≤ v (a + b))
    (hvc : ∀ a ∈ kSet (K := K) p, a ≠ 0 → v a = 0)
    (hvact : ∀ F1 : Finset (Cl K), ∀ U : Set (GK K), IsOpen U → (1 : GK K) ∈ U →
      ∃ g ∈ U, (∀ a ∈ kSet (K := K) p, g a = a) ∧ ∃ (Mg : ℕ) (nf : Cl K → ℤ), 0 < Mg ∧
        (∀ f ∈ F1, f ≠ 0 → (nf f : ℚ) = Mg * v f) ∧ Act g p F1 nf)
    {A : D.Om} (hA : A ∈ D.Omm M) (hA0 : A ≠ 0) (hz1 : KummerClassVanishes p l D M (A / x1))
    (hz2 : KummerClassVanishes p l D M (A / x2)) : False := by
  classical
  have hQ : ∀ b, 1 ≤ b → 0 < Qb l D b - 1 := fun b _ => (TameCharacterTriviality.Qb_sub_one_pos_coprime_dvd hp hl hpl hO b).1
  have hUo : IsOpen (U1 ∩ U2 ∩ ((D.Km M).fixingSubgroup : Set (GK K))) :=
    (hU1.inter hU2).inter (TwistLevelRaising.open_fix hO M)
  obtain ⟨g, ⟨⟨hg1, hg2⟩, hgM⟩, hgc, Mg, nf, hMg, hnf, hact⟩ :=
    hvact {yw - a, yw - a'} _ hUo ⟨⟨h1U1, h1U2⟩, Subgroup.one_mem _⟩
  have hf1 : yw - a ≠ 0 := fun h' => hyw (by rw [sub_eq_zero.1 h']; exact ha)
  have hf2 : yw - a' ≠ 0 := fun h' => hyw (by rw [sub_eq_zero.1 h']; exact ha')
  have hv2 : v (yw - a') = 0 := ValuationAtOtherZero.val_other hvm hvu hvc hyw ha ha' hne hvpos
  have hn1 : nf (yw - a) ≠ 0 := by
    intro h0
    have := hnf _ (by simp) hf1
    rw [h0, Int.cast_zero] at this
    have hM : (0 : ℚ) < Mg := by exact_mod_cast hMg
    nlinarith
  have hn2 : nf (yw - a') = 0 := by
    have := hnf _ (by simp) hf2
    rw [hv2, mul_zero] at this
    exact_mod_cast this
  have hgbar := (TwistLevelRaising.fix_mem hgc M hgM).2
  have hid1 := TwistLevelRaising.raise hl hpl hO hKo hQ hx10 hm1 hxm1 hA1 hg1 hgM hgc
  have hid2 := TwistLevelRaising.raise hl hpl hO hKo hQ hx20 hm2 hxm2 hA2 hg2 hgM hgc
  have hY := TameCharacterTriviality.triv hp hl hpl hO hau hf2
    (act_one hact (by simp) hf2 hn2) (fun b => ch M b x2 g) hid2
  refine PrimitiveRootIdentityExtension.core_contra hp hl hpl hO hau hf1 hn1 (act_one hact (by simp) hf1 rfl) hC1
    (fun b => ch M b x1 g) hid1 hC2 (fun b => ch M b x2 g) hY (fun b => ch M b (A / x1) g)
    (fun b => ch M b (A / x2) g) (fun b hb => hS2 b hb _ ((D.Omm M).div_mem hA hx1M) (div_ne_zero hA0 hx10) hz1 g hgbar)
    (fun b hb => hS2 b hb _ ((D.Omm M).div_mem hA hx2M) (div_ne_zero hA0 hx20) hz2 g hgbar)
    (fun b hb => ?_)
  have hgL := RootsOfConstants.mem_levelGroup_of_fix_constants (b := b) hl hpl hgM hgc
  have e1 := hKo.2.2.1 M b hb (A / x1) (le_sup_left (a := D.Omm M) ((D.Omm M).div_mem hA hx1M)) x1
    (le_sup_left (a := D.Omm M) hx1M) (div_ne_zero hA0 hx10) hx10 g hgL
  have e2 := hKo.2.2.1 M b hb (A / x2) (le_sup_left (a := D.Omm M) ((D.Omm M).div_mem hA hx2M)) x2
    (le_sup_left (a := D.Omm M) hx2M) (div_ne_zero hA0 hx20) hx20 g hgL
  rw [div_mul_cancel₀ A hx10] at e1
  rw [div_mul_cancel₀ A hx20] at e2
  exact e1.symm.trans e2

end TameActionUniqueness
end G
end PadicSections
