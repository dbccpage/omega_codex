import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.GoodValuation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.PrimeField
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ProfinitePowers

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K]

def elementFixedSubfield (D : Datum K) (c : GK K) : Subfield D.Om where
  carrier := {x | c • x = x}
  zero_mem' := smul_zero c
  one_mem' := smul_one c
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_add, ha, hb]
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_mul', ha, hb]
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_neg, ha]
  inv_mem' := fun x hx => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_inv'', hx]

theorem constantEmbedding_map_pow {p : ℕ} {D : Datum K} {io : D.Om → Cl K} (hio : IsEquivariantConstantEmbedding p D io) {x : D.Om}
    (hx : x ∈ algebraicConstants p D) (k : ℕ) : io (x ^ k) = (io x) ^ k := by
  have hmem : ∀ j : ℕ, x ^ j ∈ algebraicConstants p D := by
    intro j
    obtain ⟨n, hn, h⟩ := hx
    exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩
  induction k with
  | zero => simpa using hio.2.2.1
  | succ k ih => rw [pow_succ, (hio.2.2.2.1 _ (hmem k) _ hx).2, ih, pow_succ]

theorem monoid_pow_eq_pow_mod_of_pow_eq_one {M : Type} [Monoid M] (x : M) (n k : ℕ) (h : x ^ n = 1) :
    x ^ k = x ^ (k % n) := by
  conv_lhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, h, one_pow, one_mul]

theorem mem_algebraicConstants_of_pow_eq_one {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) {D : Datum K}
    (b : ℕ) {z : D.Om} (hz : z ^ (l ^ b) = 1) : z ∈ algebraicConstants p D := by
  have hcop : p.Coprime (l ^ b) := Nat.Coprime.pow_right b ((Nat.coprime_primes hp hl).2 hpl)
  have hpos : 0 < l ^ b := pow_pos hl.pos b
  refine ⟨Nat.totient (l ^ b), Nat.totient_pos.2 hpos, ?_⟩
  have hmod : p ^ Nat.totient (l ^ b) % l ^ b = 1 % l ^ b := Nat.ModEq.pow_totient hcop
  rw [monoid_pow_eq_pow_mod_of_pow_eq_one z (l ^ b) _ hz, hmod, ← monoid_pow_eq_pow_mod_of_pow_eq_one z (l ^ b) 1 hz, pow_one]

theorem levelGroup_fixes_generator_and_constants {p l : ℕ} [hp : Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l) {ka : Type}
    [Field ka] [CharP ka p] [Algebra ka K] (D : Datum K) (hR : DensityEvaluationRootConditions p l D)
    {io : D.Om → Cl K} {ch : ℕ → ℕ → D.Om → GK K → Cl K} (hKo : EmbeddingWithCharacters p l D io ch) {m : ℕ}
    {t : D.Om} (ht : t ∈ D.Omm m) {H : Subgroup (GK K)} {k0 : Set D.Om}
    (hL : CIsLevel (p := p) (l := l) D m H k0) :
    ∀ c ∈ H, c • t = t ∧ ∀ z ∈ k0, c • z = z := by
  obtain ⟨-, -, -, -, -, -, hKmono, -, hfix9, -⟩ := hR.2.1
  intro c hc
  rcases hL with ⟨m', b, hmm, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hc' : c ∈ (D.Km m').fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone le_sup_left hc
    have hcm : c ∈ (D.Km m).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone (hKmono hmm) hc'
    refine ⟨hfix9 m c hcm t ht, ?_⟩
    intro z hz
    have hLf : LevelCompositumField l D m' b ≤ elementFixedSubfield D c := by
      unfold LevelCompositumField
      refine sup_le ?_ ?_
      · intro x hx
        exact hfix9 m' c hc' x hx
      · unfold rootsField
        rw [Subfield.closure_le]
        intro ζ hζ
        have hζ' : ζ ^ (l ^ b) = 1 := hζ
        have hζk := mem_algebraicConstants_of_pow_eq_one hp.out hl hpl (D := D) b hζ'
        have hio := hKo.1
        have h1 : io (c • ζ) = c (io ζ) := hio.2.2.2.2 c ζ hζk
        have hr : io ζ ∈ adjRoots (K := K) l b := IntermediateField.subset_adjoin _ _
          (show (io ζ) ^ (l ^ b) = 1 by rw [← constantEmbedding_map_pow hio hζk, hζ', hio.2.2.1])
        have h2 : c (io ζ) = io ζ :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).1 hc _
            ((le_sup_right : adjRoots (K := K) l b ≤ D.Km m' ⊔ adjRoots (K := K) l b) hr)
        exact hio.1 (GoodEvaluation.kOm_smul hζk c) hζk (h1.trans h2)
    exact hLf hz.1
  · refine ⟨hfix9 m c hc t ht, ?_⟩
    intro z hz
    have hch : (p : D.Om) = 0 := datum_natCast_char_eq_zero (ka := ka) D hR
    haveI : CharP D.Om p := (CharP.charP_iff_prime_eq_zero hp.out).2 hch
    obtain ⟨n, rfl⟩ := exists_natCast_of_pow_char_eq p z hz
    show (MulSemiringAction.toRingHom (GK K) D.Om c) (n : D.Om) = n
    exact map_natCast _ n

end HE
end G
end PadicSections

end
