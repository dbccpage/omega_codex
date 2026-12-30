import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.CyclotomicFixed
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.Monotone
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep

set_option autoImplicit false

open scoped Matrix Classical Pointwise
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton IntermediateField

namespace ArtinGaloisProofs.B3setup
open ArtinGaloisProofs.EvenDegree (gmem mem_gal_sup_iff_and mem_gal_of_le_of_mem_gal fd_of_le)

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem finiteDimensional_sqrtField (a : ℚ) : FiniteDimensional ℚ (sqrtF a) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) _)

theorem fd_k (d2 : I2 d1) : FiniteDimensional ℚ d2.k := by
  have := finiteDimensional_sqrtField (-(d2.q1 : ℚ))
  have := finiteDimensional_sqrtField (-(d2.q2 : ℚ))
  have := finiteDimensional_sqrtField ((d2.l1 : ℚ) * d2.l2)
  unfold I2.k I2.E
  infer_instance

theorem fd_k' (d2 : I2 d1) : FiniteDimensional ℚ d2.k' := by
  have := fd_k d2
  have := finiteDimensional_sqrtField (d2.l1 : ℚ)
  unfold I2.k'
  infer_instance

theorem fd_base (_d9 : I9 d8) : FiniteDimensional ℚ (d7.frakKPlus ⊔ d1.Q' : Fld) := by
  have := ArtinGaloisProofs.InducedHodgeTateWeightStep.finiteDimensional_extensionField d7
  have := d1.fdQ
  exact fd_of_le (F := d7.kk ⊔ d1.Q') (sup_le_sup_right le_sup_right _)

theorem fd_F (d9 : I9 d8) : FiniteDimensional ℚ d9.F :=
  (ArtinGaloisProofs.EvenDegree.tower_props d9.tower (fd_base d9) d9.m le_rfl).2

theorem base_le (d9 : I9 d8) : d7.frakKPlus ⊔ d1.Q' ≤ d9.F :=
  (ArtinGaloisProofs.EvenDegree.tower_props d9.tower (fd_base d9) d9.m le_rfl).1

theorem kPlus_le_F_deformation (d9 : I9 d8) : d2.kp ≤ d9.F :=
  (d7.st2.1.1.trans le_sup_left).trans (le_sup_left.trans (base_le d9))

theorem Q_le_F (d9 : I9 d8) : d1.Q' ≤ d9.F := le_sup_right.trans (base_le d9)

theorem kF_le_sup {F : Fld} : kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F ≤ d2.k ⊔ F :=
  sup_le le_sup_right ((IntermediateField.adjoin_simple_le_iff).2
    ((le_sup_left : d2.k ≤ d2.k ⊔ F) ((show d2.E ≤ d2.k from le_sup_left.trans le_sup_left) (sq_mem _))))

theorem sup_le_kF {F : Fld} (h : d2.kp ≤ F) : d2.k ⊔ F ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F := by
  have hE : sqrtF (-(d2.q1 : ℚ)) ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F := le_sup_right
  have hp : sqrtF ((d2.q1 : ℚ) * d2.q2) ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F :=
    (le_sup_left.trans h).trans le_sup_left
  refine sup_le (sup_le (sup_le hE ?_) ((le_sup_right.trans h).trans le_sup_left)) le_sup_left
  have h2 := ArtinGaloisProofs.RelativeIndexOrder.sqrtField_mul_le hE hp
  have hq : (d2.q1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d2.prime.1.ne_zero
  rw [show -(d2.q1 : ℚ) * ((d2.q1 : ℚ) * d2.q2) = (d2.q1 : ℚ) ^ 2 * -(d2.q2 : ℚ) by ring] at h2
  refine IntermediateField.adjoin_simple_le_iff.2 ?_
  have hm : ArtinGalois.Data.sq ((d2.q1 : ℚ) ^ 2 * -(d2.q2 : ℚ)) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F := h2 (sq_mem _)
  set K := kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F
  set u := (algebraMap ℚ Qb) (d2.q1 : ℚ) with hu
  have hu0 : u ≠ 0 := by rw [hu]; exact (map_ne_zero _).2 hq
  have huK : u ∈ K := K.algebraMap_mem _
  have he : (ArtinGalois.Data.sq ((d2.q1 : ℚ) ^ 2 * -(d2.q2 : ℚ))) ^ 2 = (u * ArtinGalois.Data.sq (-(d2.q2 : ℚ))) ^ 2 := by
    rw [mul_pow, ArtinGaloisProofs.InertPrimePairs.sq_sq, ArtinGaloisProofs.InertPrimePairs.sq_sq, map_mul, map_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 he with e | e <;> rw [e] at hm
  · simpa [hu0] using mul_mem (inv_mem huK) hm
  · simpa [hu0] using mul_mem (inv_mem huK) (neg_mem hm)

theorem kF_eq_sup (d9 : I9 d8) : kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F = d2.k ⊔ d9.F :=
  le_antisymm kF_le_sup (sup_le_kF (kPlus_le_F_deformation d9))

theorem k'F_le {F : Fld} : compositumField (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) F ≤ d2.k' ⊔ F := by
  refine sup_le le_sup_right (IntermediateField.adjoin_le_iff.2 ?_)
  rintro x hx
  rcases hx with rfl | rfl
  · exact (le_sup_left : d2.k' ≤ d2.k' ⊔ F) ((show d2.E ≤ d2.k' from le_sup_left.trans (le_sup_left.trans le_sup_left)) (sq_mem _))
  · exact (le_sup_left : d2.k' ≤ d2.k' ⊔ F) ((show sqrtF (d2.l1 : ℚ) ≤ d2.k' from le_sup_right) (sq_mem _))

set_option maxHeartbeats 800000 in
theorem weightsAdmissible (h7 : 7 ≤ p) (d9 : I9 d8) (hcl : d9.Claims) (d10 : AuxiliaryFieldDatum d9) :
    AuxiliaryFieldConditions₂ p (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d9.F (d1.L ⊔ d2.k ⊔ d10.Ω) := by
  obtain ⟨hFΩ, hst, -, -, hint, hcyc⟩ := d10.hΩ
  have hstk : Stable (Gal d9.F) d2.k := ((stable_sqrtField _ _).sup (stable_sqrtField _ _)).sup (stable_sqrtField _ _)
  have hstL : Stable (Gal d9.F) d1.L := fun g hg => d1.gal g (mem_gal_of_le_of_mem_gal (Q_le_F d9) hg)
  have := fd_F d9
  have : FiniteDimensional ℚ d1.L := d1.fdL
  have := fd_k d2
  have := finiteDimensional_Mt₃ d6
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := fd_cyc p
  have : FiniteDimensional ℚ (d9.K ⊔ d6.Mt : Fld) := by
    show FiniteDimensional ℚ (d1.L ⊔ d2.k ⊔ d9.F ⊔ DworkFamily.St.cyc p ⊔ d6.Mt : Fld)
    infer_instance
  have hFK : d9.F ≤ d9.K ⊔ d6.Mt := (le_sup_right.trans le_sup_left).trans le_sup_left
  have key : ∀ σ ∈ Gal d9.F, (∀ x ∈ d1.L, σ x = x) → (∀ x ∈ d2.k, σ x = x) →
      ∃ a ∈ Gal (d1.L ⊔ d2.k ⊔ d10.Ω), ∀ x ∈ d9.K ⊔ d6.Mt, a x = σ x := by
    intro σ hσ hL hk
    obtain ⟨a, ha, hax⟩ := agree hFK hFΩ hst hint hσ
    refine ⟨a, mem_gal_sup_iff_and.2 ⟨mem_gal_sup_iff_and.2 ⟨gmem.2 fun x hx => ?_, gmem.2 fun x hx => ?_⟩, ha⟩, hax⟩
    · rw [hax x ((le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)) : d1.L ≤ d9.K ⊔ d6.Mt) hx), hL x hx]
    · rw [hax x ((le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)) : d2.k ≤ d9.K ⊔ d6.Mt) hx), hk x hx]
  have hcycK : DworkFamily.St.cyc p ≤ d9.K ⊔ d6.Mt := le_sup_right.trans le_sup_left
  have hsK : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d9.K ⊔ d6.Mt := (le_sup_right : d6.Mt ≤ _) (sqrt_mem_Mt d6)
  refine ⟨galOver_of (hFΩ.trans le_sup_right) ((hstL.sup hstk).sup hst), kF_le_sup.trans (sup_le (le_sup_right.trans le_sup_left) (hFΩ.trans le_sup_right)),
    fun m g hg => ?_, ?_, ?_⟩
  · obtain ⟨hgW, hgc⟩ := mem_gal_sup_iff_and.1 hg
    exact cyc_fix h7 (fd_F d9) hFΩ (fun F' h1 h2 h3 => (hcyc F' h1 h2 h3).1) (mem_gal_of_le_of_mem_gal le_sup_right hgW) hgc m
  · obtain ⟨σ4, hσ4, -, hω⟩ := d6.onto 0 (-1) (Or.inr rfl)
    obtain ⟨g, hg, gL, gk, gc, gM⟩ := hcl.2.1 1 (one_mem _) 1 1 (one_mem _) σ4 hσ4
    obtain ⟨a, ha, hax⟩ := key g hg gL gk
    refine ⟨a, mem_gal_of_le_of_mem_gal (hFΩ.trans le_sup_right) ha, mem_gal_sup_iff_and.2 ⟨ha, gmem.2 fun x hx => ?_⟩, ?_⟩
    · rw [hax x (hcycK hx)]; exact gc x hx
    · rw [hax _ hsK, gM _ (sqrt_mem_Mt d6)]
      intro e
      rw [show d2.ω σ4 = 1 from if_pos e] at hω
      omega
  · obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
    have hmv : ∃ σ3 : AbsGaloisRat, σ3 ζ ≠ ζ := by
      by_contra hall
      push Not at hall
      have : ζ ∈ (⊥ : IntermediateField ℚ Qb) := (InfiniteGalois.mem_bot_iff_fixed ζ).2 hall
      rw [IntermediateField.mem_bot] at this
      obtain ⟨q, hq⟩ := this
      have h1 : q ^ p = 1 := (algebraMap ℚ Qb).injective (by rw [map_pow, hq, hζ.pow_eq_one, map_one])
      have h2 : q = 1 := by
        rcases Nat.even_or_odd p with he | ho
        · exact absurd ((Fact.out : p.Prime).even_iff.1 he) (by omega)
        · exact ho.pow_injective (show q ^ p = 1 ^ p by rw [h1, one_pow])
      exact hζ.ne_one (by omega) (by rw [← hq, h2, map_one])
    obtain ⟨σ3, hσ3⟩ := hmv
    obtain ⟨g, hg, gL, gk, gc, gM⟩ := hcl.2.1 1 (one_mem _) σ3 1 (one_mem _) 1 (one_mem _)
    obtain ⟨a, ha, hax⟩ := key g hg gL gk
    refine ⟨a, ha, ?_, fun hc => hσ3 ?_⟩
    · rw [hax _ hsK, gM _ (sqrt_mem_Mt d6)]; rfl
    · have h3 := gmem.1 hc ζ (mem_cyc hζ.pow_eq_one)
      rw [hax _ (hcycK (mem_cyc hζ.pow_eq_one)), gc _ (mem_cyc hζ.pow_eq_one)] at h3
      exact h3

end ArtinGaloisProofs.B3setup
