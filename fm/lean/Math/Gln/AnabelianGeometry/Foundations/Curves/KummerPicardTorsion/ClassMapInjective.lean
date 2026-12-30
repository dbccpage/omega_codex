import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.ClassMap

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B HE

variable {K : Type} [Field K] {L : Subfield (Cl K)} {k : Type} [Field k] [Algebra k L]

structure KummerClassHypotheses (k : Type) [Field k] [Algebra k L] (p n : ℕ) (S : Subfield (Cl K)) : Prop where
  hp : p.Prime
  hn : 1 ≤ n
  hpn : ¬ p ∣ n
  hSL : S ≤ L
  hS : ∀ c : Cl K, (∃ t : ℕ, 1 ≤ t ∧ c ^ (p ^ t) = c) → c ∈ S
  hSf : ∀ c ∈ S, ∃ t : ℕ, 1 ≤ t ∧ c ^ (p ^ t) = c
  div0 : ∀ f : L, f ≠ 0 → ∃ D : HDiv k L, IsDivOf k L f D ∧ D ∈ DegreeZeroDivisors k L
  uniq : ∀ (f : L) (D D' : HDiv k L), f ≠ 0 → IsDivOf k L f D → IsDivOf k L f D' → D = D'
  fix : ∀ β : Cl K, (∀ g ∈ GeometricGroupOfSubfield L, g β = β) → β ^ n ∈ L → β ∈ L
  const : ∀ q : L, q ≠ 0 → IsDivOf k L q 0 → (q : Cl K) ∈ S
  kummer₄ : ∀ χ : GK K → Cl K, IsUnramifiedGeometricCharacter n L χ →
    ∃ f : L, f ≠ 0 ∧ ∃ α : Cl K, α ^ n = (f : Cl K) ∧ ∀ g ∈ GeometricGroupOfSubfield L, g α = χ g * α
  unr : ∀ f : L, f ≠ 0 → ∀ α : Cl K, α ^ n = (f : Cl K) →
    ((∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ g ∈ GeometricGroupOfSubfield L, InertAt g w → g α = α) ↔
      ∃ D : HDiv k L, IsDivOf k L f (n • D))

variable {p n : ℕ} {S : Subfield (Cl K)}

theorem KummerClassHypotheses.hdiv (H : KummerClassHypotheses (L := L) k p n S) :
    ∀ f : L, f ≠ 0 → ∃ D : HDiv k L, IsDivOf k L f D := by
  intro f hf
  obtain ⟨D, h, -⟩ := H.div0 f hf
  exact ⟨D, h⟩

theorem KummerClassHypotheses.rep_ex (H : KummerClassHypotheses (L := L) k p n S) {χ : GK K → Cl K} (hχ : IsUnramifiedGeometricCharacter n L χ) :
    ∃ (f : L) (α : Cl K) (D : HDiv k L), IsCharKummerDatum k n χ f α D ∧ D ∈ DegreeZeroDivisors k L := by
  obtain ⟨f, hf, α, hα, hg⟩ := H.kummer₄ χ hχ
  have hin : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ g ∈ GeometricGroupOfSubfield L, InertAt g w → g α = α := by
    intro w hw g hgL hi
    rw [hg g hgL, hχ.2.2.2 w hw g hgL hi, one_mul]
  obtain ⟨D, hD⟩ := (H.unr f hf α hα).mp hin
  have hr : IsCharKummerDatum k n χ f α D := ⟨hf, hα, hg, hD⟩
  exact ⟨f, α, D, hr, isCharKummerDatum_div0 H.hn H.div0 H.uniq hr⟩

theorem KummerClassHypotheses.tors (H : KummerClassHypotheses (L := L) k p n S) {χ : GK K → Cl K} (hχ : IsUnramifiedGeometricCharacter n L χ) :
    n • KummerDivisorClass (L := L) k n χ = 0 := by
  obtain ⟨f, α, D, hr, hD⟩ := H.rep_ex hχ
  rw [kummerDivisorClass_spec H.hn H.hdiv H.uniq H.fix hr hD, ← QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact ⟨f, hr.1, by simpa using hr.2.2.2⟩

theorem KummerClassHypotheses.add (H : KummerClassHypotheses (L := L) k p n S) {χ χ' : GK K → Cl K} (hχ : IsUnramifiedGeometricCharacter n L χ)
    (hχ' : IsUnramifiedGeometricCharacter n L χ') :
    KummerDivisorClass (L := L) k n (fun g => χ g * χ' g) = KummerDivisorClass (L := L) k n χ + KummerDivisorClass (L := L) k n χ' := by
  obtain ⟨f, α, D, hr, hD⟩ := H.rep_ex hχ
  obtain ⟨f', α', D', hr', hD'⟩ := H.rep_ex hχ'
  have hr2 : IsCharKummerDatum k n (fun g => χ g * χ' g) (f * f') (α * α') (D + D') := by
    refine ⟨mul_ne_zero hr.1 hr'.1, ?_, ?_, ?_⟩
    · rw [mul_pow, hr.2.1, hr'.2.1]; simp
    · intro g hg
      rw [map_mul, hr.2.2.1 g hg, hr'.2.2.1 g hg]; ring
    · rw [smul_add]; exact isDivOf_mul_add₆ hr.2.2.2 hr'.2.2.2
  rw [kummerDivisorClass_spec H.hn H.hdiv H.uniq H.fix hr2 (add_mem hD hD'),
    kummerDivisorClass_spec H.hn H.hdiv H.uniq H.fix hr hD, kummerDivisorClass_spec H.hn H.hdiv H.uniq H.fix hr' hD',
    ← QuotientAddGroup.mk_add]
  rfl

theorem KummerClassHypotheses.iff (H : KummerClassHypotheses (L := L) k p n S) {χ χ' : GK K → Cl K} (hχ : IsUnramifiedGeometricCharacter n L χ)
    (hχ' : IsUnramifiedGeometricCharacter n L χ') :
    KummerDivisorClass (L := L) k n χ = KummerDivisorClass (L := L) k n χ' ↔ ∀ g ∈ GeometricGroupOfSubfield L, χ g = χ' g := by
  obtain ⟨f, α, D, hr, hD⟩ := H.rep_ex hχ
  obtain ⟨f', α', D', hr', hD'⟩ := H.rep_ex hχ'
  rw [kummerDivisorClass_spec H.hn H.hdiv H.uniq H.fix hr hD, kummerDivisorClass_spec H.hn H.hdiv H.uniq H.fix hr' hD',
    pic0_mk_eq_mk_iff_sub_mem_prin]
  constructor
  · intro hP
    exact isCharKummerDatum_agree H.hp H.hn H.hpn S H.hSL H.hS H.hSf H.const hr hr' hP
  · intro hag
    exact isCharKummerDatum_wd H.hn H.hdiv H.uniq H.fix hr hr' hag

end G
end PadicSections

end
