import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.ActionOnRoots

noncomputable section

namespace PadicSections
namespace G
namespace QuotientKummerNonvanishing

open HE TameActionUniqueness

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem not_kummer_vanishing_quotient (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] [Fact p.Prime]
    [CharP (Cl K) p] (hO : OmAx l D) {io : D.Om → Cl K} {ch : ℕ → ℕ → D.Om → GK K → Cl K}
    (hKo : EmbeddingWithCharacters p l D io ch) {M : ℕ}
    {sw sw' s0 s0' : Cl K → Cl K} (hau : IsInverseConstantAutPair p sw sw') (hau0 : IsInverseConstantAutPair p s0 s0') {yw y0 : Cl K}
    (hyw : yw ∉ kSet (K := K) p) (hy0 : y0 ∉ kSet (K := K) p)
    {x1 x0 z : D.Om} (hx1M : x1 ∈ D.Omm M) (hx0M : x0 ∈ D.Omm M) (hzM : z ∈ D.Omm M)
    (hx10 : x1 ≠ 0) (hx00 : x0 ≠ 0) (hz0 : z ≠ 0) (hzx : z * x0 = x1)
    {a a0 : Cl K} (ha : a ∈ kSet (K := K) p) (ha0 : a0 ∈ kSet (K := K) p)
    {m1 m0 C1 C0 : ℕ} {U1 U0 : Set (GK K)} (hm1 : m1 ≤ M) (hm0 : m0 ≤ M)
    (hxm1 : x1 ∈ D.Omm m1) (hxm0 : x0 ∈ D.Omm m0) (hC1 : Nat.Coprime C1 l)
    (hC0 : Nat.Coprime C0 l) (hU1 : IsOpen U1) (h1U1 : (1 : GK K) ∈ U1) (hU0 : IsOpen U0)
    (h1U0 : (1 : GK K) ∈ U0)
    (hA1 : ∀ b, 1 ≤ b → ∀ g ∈ U1, g ∈ barPart (K := K) p ⊤ → g ∈ GLa l D m1 b →
      ∀ w : Cl K, w ^ (Qb l D b - 1) = yw - a → ch m1 b x1 g ^ C1 = sw (g w / w) ^ C1)
    (hA0 : ∀ b, 1 ≤ b → ∀ g ∈ U0, g ∈ barPart (K := K) p ⊤ → g ∈ GLa l D m0 b →
      ∀ w : Cl K, w ^ (Qb l D b - 1) = y0 - a0 → ch m0 b x0 g ^ C0 = s0 (g w / w) ^ C0)
    {v : Cl K → ℚ} (hvpos : 0 < v (yw - a)) (hv0 : v (y0 - a0) = 0)
    (hvact : ∀ F1 : Finset (Cl K), ∀ U : Set (GK K), IsOpen U → (1 : GK K) ∈ U →
      ∃ g ∈ U, (∀ a ∈ kSet (K := K) p, g a = a) ∧ ∃ (Mg : ℕ) (nf : Cl K → ℤ), 0 < Mg ∧
        (∀ f ∈ F1, f ≠ 0 → (nf f : ℚ) = Mg * v f) ∧ Act g p F1 nf)
    (hZ : ∀ g ∈ barPart (K := K) p (D.Km M).fixingSubgroup, ∀ b, 1 ≤ b →
      ch M b z g ^ ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1)) = 1) : False := by
  classical
  have hQ : ∀ b, 1 ≤ b → 0 < Qb l D b - 1 := fun b _ => (TameCharacterTriviality.Qb_sub_one_pos_coprime_dvd hp hl hpl hO b).1
  have hUo : IsOpen (U1 ∩ U0 ∩ ((D.Km M).fixingSubgroup : Set (GK K))) :=
    (hU1.inter hU0).inter (TwistLevelRaising.open_fix hO M)
  obtain ⟨g, ⟨⟨hg1, hg0⟩, hgM⟩, hgc, Mg, nf, hMg, hnf, hact⟩ :=
    hvact {yw - a, y0 - a0} _ hUo ⟨⟨h1U1, h1U0⟩, Subgroup.one_mem _⟩
  have hf1 : yw - a ≠ 0 := fun h' => hyw (by rw [sub_eq_zero.1 h']; exact ha)
  have hf0 : y0 - a0 ≠ 0 := fun h' => hy0 (by rw [sub_eq_zero.1 h']; exact ha0)
  have hn1 : nf (yw - a) ≠ 0 := by
    intro h0
    have := hnf _ (by simp) hf1
    rw [h0, Int.cast_zero] at this
    have hM : (0 : ℚ) < Mg := by exact_mod_cast hMg
    nlinarith
  have hn0 : nf (y0 - a0) = 0 := by
    have := hnf _ (by simp) hf0
    rw [hv0, mul_zero] at this
    exact_mod_cast this
  have hgbar := (TwistLevelRaising.fix_mem hgc M hgM).2
  have hid1 := TwistLevelRaising.raise hl hpl hO hKo hQ hx10 hm1 hxm1 hA1 hg1 hgM hgc
  have hid0 := TwistLevelRaising.raise hl hpl hO hKo hQ hx00 hm0 hxm0 hA0 hg0 hgM hgc
  have hY := TameCharacterTriviality.triv hp hl hpl hO hau0 hf0
    (act_one hact (by simp) hf0 hn0) (fun b => ch M b x0 g) hid0
  refine PrimitiveRootIdentityExtension.core_contra hp hl hpl hO hau hf1 hn1 (act_one hact (by simp) hf1 rfl) hC1
    (fun b => ch M b x1 g) hid1 hC0 (fun b => ch M b x0 g) hY (fun _ => 1)
    (fun b => ch M b z g) (fun b _ => one_pow _) (fun b hb => hZ g hgbar b hb) (fun b hb => ?_)
  have hgL := RootsOfConstants.mem_levelGroup_of_fix_constants (b := b) hl hpl hgM hgc
  have e1 := hKo.2.2.1 M b hb z (le_sup_left (a := D.Omm M) hzM) x0
    (le_sup_left (a := D.Omm M) hx0M) hz0 hx00 g hgL
  rw [hzx] at e1
  simp only [one_mul]
  exact e1

end QuotientKummerNonvanishing
end G
end PadicSections
