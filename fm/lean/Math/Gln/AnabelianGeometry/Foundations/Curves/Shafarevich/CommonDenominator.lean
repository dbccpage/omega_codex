import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.UnitAlmostEverywhere

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V IsLocalRing

variable {E L : Type} [Field E] [Field L] [Algebra E L] {T : Finset L}
variable {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (ResidueField O) Fb]

theorem red_mul (G : GoodRed E O L Fb) {a b : L} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [Defs_red_mem G (MulMemClass.mul_mem ha hb), Defs_red_mem G ha, Defs_red_mem G hb, ← map_mul]
  rfl

theorem red_sum (D : DegreeOnePlaceMulTable E L T) (G : GoodRed E O L Fb) (hx : D.x ∈ G.A) (hom : ∀ i, D.om i ∈ G.A)
    (c : ℕ × Fin (D.m + 1) →₀ E) (hc : ∀ a, c a ∈ O) :
    (c.sum fun a r => r • mono D a) ∈ G.A ∧ G.red (c.sum fun a r => r • mono D a) =
      ∑ a ∈ c.support, algebraMap (ResidueField O) Fb (residue O ⟨c a, hc a⟩) *
        (G.red D.x ^ a.1 * G.red (D.om a.2)) := by
  have hm : ∀ a : ℕ × Fin (D.m + 1), mono D a ∈ G.A := fun a => MulMemClass.mul_mem (pow_mem hx _) (hom _)
  let ca : ℕ × Fin (D.m + 1) → G.A := fun a => ⟨algebraMap E L (c a), (G.int_iff _).2 (hc a)⟩
  let ma : ℕ × Fin (D.m + 1) → G.A := fun a => ⟨mono D a, hm a⟩
  let s' : G.A := ∑ a ∈ c.support, ca a * ma a
  have hs : (s' : L) = c.sum fun a r => r • mono D a := by
    simp only [s', Finsupp.sum, Algebra.smul_def]
    push_cast [ca, ma]
    rfl
  have hres : G.res s' = ∑ a ∈ c.support, algebraMap (ResidueField O) Fb (residue O ⟨c a, hc a⟩) *
      (G.red D.x ^ a.1 * G.red (D.om a.2)) := by
    simp only [s', map_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    · exact G.res_const (c a) (hc a)
    · have : ma a = ⟨D.x, hx⟩ ^ a.1 * ⟨D.om a.2, hom a.2⟩ := Subtype.ext (by simp [ma, mono])
      rw [this, map_mul, map_pow, Defs_red_mem G hx, Defs_red_mem G (hom a.2)]
  refine ⟨hs ▸ s'.2, ?_⟩
  rw [← hs, Defs_red_mem G s'.2]
  exact hres

theorem prod_mem (D : DegreeOnePlaceMulTable E L T) {ι : Type} (s : Finset ι) (g : ι → L) (h : ∀ i ∈ s, g i ∈ MonomialSpanSubmodule D) :
    ∏ i ∈ s, g i ∈ MonomialSpanSubmodule D := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simpa using one_mem D) ?_
  intro a s ha ih h
  rw [Finset.prod_insert ha]
  exact mul_mem D (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem common_den (D : DegreeOnePlaceMulTable E L T) {r : ℕ} (f : Fin r → L) (hf : ∀ i, f i ≠ 0) :
    ∃ q ∈ MonomialSpanSubmodule D, q ≠ 0 ∧ ∀ i, f i * q ∈ MonomialSpanSubmodule D := by
  classical
  choose rr hrr ss hss hfe using fun i => quot D (f i)
  have hs0 : ∀ i, ss i ≠ 0 := fun i h => hf i (by rw [hfe i, h, div_zero])
  refine ⟨∏ i, ss i, prod_mem D _ _ fun i _ => hss i, Finset.prod_ne_zero_iff.2 fun i _ => hs0 i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hfe i, ← mul_assoc, div_mul_cancel₀ _ (hs0 i)]
  exact mul_mem D (hrr i) (prod_mem D _ _ fun j _ => hss j)

end PadicSections.G.ReductionWithoutDefect
