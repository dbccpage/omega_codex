import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.DiscConvergence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscExponential

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
  AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries Finsupp Filter Topology

noncomputable section

variable {p : ℕ} [hpF : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def componentOfRepresentative (b : padicRationalSpace p S.h) (x : S.Ainf) : S.PS :=
  aedeca_psi S b (Ideal.Quotient.mk_surjective x).choose

theorem componentOfRepresentative_mk (b : padicRationalSpace p S.h) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    componentOfRepresentative S b (Ideal.Quotient.mk _ y) = aedeca_psi S b y := by
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (Ideal.span S.rel) y)).choose_spec
  rw [Ideal.Quotient.eq] at h
  have := aedeca_psi_ideal S b h
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem componentOfRepresentative_le (b : padicRationalSpace p S.h) {x : S.Ainf} (hx : (tateRepresentatives S x).Nonempty) :
    S.gauss (componentOfRepresentative S b x) ≤ S.qnorm x := by
  obtain ⟨y0, hy0⟩ := hx
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ y = x} := ⟨⟨y0, hy0⟩⟩
  refine le_ciInf fun y => ?_
  obtain ⟨y1, hy1, hyx⟩ := y
  have h1 : componentOfRepresentative S b x = aedeca_psi S b y1 := by rw [← hyx, componentOfRepresentative_mk]
  rw [h1]
  exact aedeca_psi_gauss_le S b hy1

theorem exp_OP {t : padicRationalSpace p S.h} (ht : t ∈ S.T) : S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra ⊤ :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_exp_mem (S.lin t) (fun _ => Subfield.mem_top _)
    (fun j => lt_of_le_of_lt (gnorm_term_le S t j) ht)

theorem ainfExpMapScaled_eq_sum_components (hM : IsUnit (multLeafLinMatrix S hgh).det) {n : ℕ}
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {N : ℕ} (a : Fin N → padicRationalSpace p S.h)
    (f : Fin N → S.PS) (h : ∀ i, a i ∈ S.lat n ∧ f i ∈ S.PolydiscTateAlgebra ⊤) :
    ∃ B : Finset (padicRationalSpace p S.h), (∀ b ∈ B, b ∈ S.lat n) ∧
      ainfExpMapScaled S hgh n (∑ i, S.mono (a i) (f i)) =
        ∑ b ∈ B, subst (scaledLogFamily S hgh n) (componentOfRepresentative S b (∑ i, S.mono (a i) (f i))) *
          multLeafGroupElement S hgh ((p : ℚ_[p]) ^ n • b) ∧
      ∀ b ∈ B, componentOfRepresentative S b (∑ i, S.mono (a i) (f i)) ∈ S.PolydiscTateAlgebra ⊤ := by
  classical
  set H := AddSubgroup.closure S.T with hH
  have hHT : ∀ t, t ∈ H → t ∈ S.T := fun t ht => (mem_closure_T S).mp ht
  have hne : ∀ i, (Finset.univ.filter fun j => a j - a i ∈ H).Nonempty :=
    fun i => ⟨i, by simp [H.zero_mem]⟩
  let jm : Fin N → Fin N := fun i => (Finset.univ.filter fun j => a j - a i ∈ H).min' (hne i)
  have hjm : ∀ i, a (jm i) - a i ∈ H := fun i => by
    have := Finset.min'_mem _ (hne i)
    simpa using this
  let bf : Fin N → padicRationalSpace p S.h := fun i => a (jm i)
  have key1 : ∀ i, a i - bf i ∈ H := fun i => by
    have := H.neg_mem (hjm i)
    rwa [neg_sub] at this
  have key2 : ∀ i i', a i - bf i' ∈ H ↔ bf i = bf i' := by
    intro i i'
    constructor
    · intro hii
      have hii' : a i - a i' ∈ H := by
        have h1 := H.add_mem hii (H.neg_mem (key1 i'))
        have : a i - bf i' + -(a i' - bf i') = a i - a i' := by abel
        rwa [this] at h1
      have hset : (Finset.univ.filter fun j => a j - a i ∈ H) =
          (Finset.univ.filter fun j => a j - a i' ∈ H) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          have := H.add_mem hj hii'
          have e : a j - a i + (a i - a i') = a j - a i' := by abel
          rwa [e] at this
        · intro hj
          have := H.sub_mem hj hii'
          have e : a j - a i' - (a i - a i') = a j - a i := by abel
          rwa [e] at this
      show a (jm i) = a (jm i')
      simp only [jm, hset]
    · intro he
      rw [← he]
      exact key1 i
  refine ⟨Finset.univ.image bf, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact (h (jm i)).1
  · have hx : (∑ i, S.mono (a i) (f i)) =
        Ideal.Quotient.mk _ (∑ i, AddMonoidAlgebra.single (a i) (f i)) := by
      rw [map_sum]; rfl
    have hpsi : ∀ b, componentOfRepresentative S b (∑ i, S.mono (a i) (f i)) =
        ∑ i, if a i - b ∈ H then f i * S.expLin (S.lin (a i - b)) else 0 := by
      intro b
      rw [hx, componentOfRepresentative_mk, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aedeca_psi_single]
    have hL : ainfExpMapScaled S hgh n (∑ i, S.mono (a i) (f i)) =
        ∑ i, subst (scaledLogFamily S hgh n) (f i * S.expLin (S.lin (a i - bf i))) *
          multLeafGroupElement S hgh ((p : ℚ_[p]) ^ n • bf i) := by
      rw [ainfExpMapScaled_eq_restrictionRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ainfExpMapScaled_eq_restrictionRingHom]
      have e : a i = bf i + (a i - bf i) := by abel
      rw [e, mono_add_T S (hHT _ (key1 i)), ← e,
        k_mono_lat S hgh hM n (h (jm i)).1]
    rw [hL]
    simp_rw [hpsi]
    have hR : ∀ b ∈ Finset.univ.image bf,
        subst (scaledLogFamily S hgh n)
          (∑ i, if a i - b ∈ H then f i * S.expLin (S.lin (a i - b)) else 0) *
          multLeafGroupElement S hgh ((p : ℚ_[p]) ^ n • b) =
        ∑ i, if bf i = b then subst (scaledLogFamily S hgh n) (f i * S.expLin (S.lin (a i - b))) *
          multLeafGroupElement S hgh ((p : ℚ_[p]) ^ n • b) else 0 := by
      intro b hb
      obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hb
      rw [← coe_substAlgHom (hasSubst_scaledLogFamily S hgh n), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hc : a i - bf i0 ∈ H
      · rw [if_pos hc, if_pos ((key2 i i0).mp hc)]
      · rw [if_neg hc, if_neg (fun he => hc ((key2 i i0).mpr he)), map_zero, zero_mul]
    rw [Finset.sum_congr rfl hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq (Finset.univ.image bf) (bf i), if_pos (Finset.mem_image_of_mem bf
      (Finset.mem_univ i))]
  · intro b _
    have hx : (∑ i, S.mono (a i) (f i)) =
        Ideal.Quotient.mk _ (∑ i, AddMonoidAlgebra.single (a i) (f i)) := by
      rw [map_sum]; rfl
    rw [hx, componentOfRepresentative_mk, map_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [aedeca_psi_single]
    split_ifs with hc
    · exact Subring.mul_mem _ (h i).2 (exp_OP S (hHT _ hc))
    · exact Subring.zero_mem _

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
