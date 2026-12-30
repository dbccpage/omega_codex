import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.FixedInfinitePlace

set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data NumberField ArtinGaloisProofs.b1_omega

noncomputable section
namespace ArtinGaloisProofs.FixedInfinitePlace

def resE (K : Fld) (g : AbsGaloisRat) (h1 : ∀ x ∈ K, g x ∈ K) (h2 : ∀ x ∈ K, g (g x) = x) : K ≃+* K where
  toFun x := ⟨g x, h1 x x.2⟩
  invFun x := ⟨g x, h1 x x.2⟩
  left_inv x := Subtype.ext (h2 x x.2)
  right_inv x := Subtype.ext (h2 x x.2)
  map_mul' x y := Subtype.ext (map_mul g (x : Qb) y)
  map_add' x y := Subtype.ext (map_add g (x : Qb) y)

lemma nrK {K : Fld} (φ : K →+* ℂ) {z : Qb} (hz : z ∈ K) (h : z ^ 2 + z + 1 = 0) :
    star (φ ⟨z, hz⟩) ≠ φ ⟨z, hz⟩ := by
  have h0 : (⟨z, hz⟩ : K) ^ 2 + ⟨z, hz⟩ + 1 = 0 := Subtype.ext (by simpa using h)
  refine nr_quad ?_
  rw [← map_pow, ← map_one φ, ← map_add, ← map_add, h0, map_zero]

lemma star_embedding_sqrt_ne_of_neg {K : Fld} (φ : K →+* ℂ) {a : ℚ} (ha : a < 0) (hz : ArtinGalois.Data.sq a ∈ K) :
    star (φ ⟨ArtinGalois.Data.sq a, hz⟩) ≠ φ ⟨ArtinGalois.Data.sq a, hz⟩ := by
  have h0 : (⟨ArtinGalois.Data.sq a, hz⟩ : K) ^ 2 = algebraMap ℚ K a := Subtype.ext (by
    rw [IntermediateField.coe_pow]; exact sq_spec a)
  refine nr_neg ha ?_
  rw [← map_pow, h0]
  exact eq_ratCast (φ.comp (algebraMap ℚ K)) a

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

lemma cc_gal (d9 : I9 d8) {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsComplexConjugationElement g) : g ∈ Gal d9.F :=
  mem_Gal.2 ((F_facts d9).2.1 g hg)

lemma K_stab (d9 : I9 d8) : Stab d9.F d9.K := by
  have hQ := (F_facts d9).2.2.2
  have hL : Stab d9.F d1.L := fun g hg x hx => d1.gal g (Gal_anti hQ hg) x hx
  have hF : Stab d9.F d9.F := fun g hg x hx => by rw [mem_Gal.mp hg x hx]; exact hx
  unfold I9.K Kf
  exact Stab_sup (Stab_sup (Stab_sup hL (Stab_k _)) hF) (Stab_cyc _ p)

lemma K_le (d9 : I9 d8) {P : Fld} (hL : d1.L ≤ P) (hk : d2.k ≤ P) (hF : d9.F ≤ P) (hc : cyc p ≤ P) :
    d9.K ≤ P := by
  unfold I9.K Kf; exact sup_le (sup_le (sup_le hL hk) hF) hc

lemma L_le_K (d9 : I9 d8) : d1.L ≤ d9.K := by
  unfold I9.K Kf; exact le_sup_left.trans (le_sup_left.trans le_sup_left)

lemma k_le_K (d9 : I9 d8) : d2.k ≤ d9.K := by
  unfold I9.K Kf; exact le_sup_right.trans (le_sup_left.trans le_sup_left)

lemma fd_K (d9 : I9 d8) : FiniteDimensional ℚ d9.K := by
  have := (F_facts d9).1
  have : FiniteDimensional ℚ d1.L := d1.fdL
  have : FiniteDimensional ℚ (cyc p) := fd_cyc p (Fact.out : p.Prime).pos
  unfold I9.K Kf; infer_instance

lemma s1_mem : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d2.k := by
  unfold I2.k I2.E
  exact (le_sup_left.trans le_sup_left : sqrtF (-(d2.q1 : ℚ)) ≤ _)
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

lemma q1_neg : (-(d2.q1 : ℚ)) < 0 := neg_neg_of_pos (by exact_mod_cast d2.prime.1.pos)

lemma cc_agree {g h : AbsGaloisRat} (hg : RegularReciprocity.St.IsComplexConjugationElement g) (hh : RegularReciprocity.St.IsComplexConjugationElement h) : ∀ x ∈ d2.k ⊔ cyc p, g x = h x := by
  intro x hx
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq2 : (-(d2.q2 : ℚ)) < 0 := neg_neg_of_pos (by exact_mod_cast d2.prime.2.1.pos)
  have hl : 0 < (d2.l1 : ℚ) * d2.l2 :=
    mul_pos (by exact_mod_cast d2.prime.2.2.1.pos) (by exact_mod_cast d2.prime.2.2.2.pos)
  have : d2.k ⊔ cyc p ≤ eqF g h := by
    refine sup_le ?_ (cyclotomic_le_equalizerField fun z hz => by rw [cc_root hg hp hz, cc_root hh hp hz])
    unfold I2.k I2.E
    refine sup_le (sup_le (sqrtField_le_equalizerField ?_) (sqrtField_le_equalizerField ?_)) (sqrtField_le_equalizerField ?_)
    · rw [cc_neg hg q1_neg, cc_neg hh q1_neg]
    · rw [cc_neg hg hq2, cc_neg hh hq2]
    · rw [cc_pos hg hl, cc_pos hh hl]
  exact mem_equalizerField_iff.1 (this hx)

end data
end ArtinGaloisProofs.FixedInfinitePlace
