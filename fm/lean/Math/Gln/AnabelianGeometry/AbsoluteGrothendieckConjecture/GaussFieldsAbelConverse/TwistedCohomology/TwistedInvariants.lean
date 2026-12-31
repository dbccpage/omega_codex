import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.PowerSeriesLift.TateBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.TateBound

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem rankOneBaseCp_iota (a : ℤ_[p]) : (rankOneBaseCp p).ι a = zc p a := AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_iota a

theorem mem_of_forall_isometricAutFixing_fixed (S : gaussFieldSetting p CC) (c : CC) (hc : ∀ τ : isometricAutFixing S.FF, τ.1 c = c) :
    c ∈ S.FF := by
  obtain ⟨x, hx, hn⟩ := axLemmaBaseField_holds S c 0 (fun σ => by rw [hc σ, sub_self, norm_zero])
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hn
  rwa [hn]

theorem eq_zero_of_tateTwist_invariant (hp3 : 3 ≤ p) (V : Subgroup (padicInertiaSubgroup p)) (hV : IsOpen (V : Set (padicInertiaSubgroup p)))
    {m : ℤ} (hm : m ≠ 0) (z : ℂ_[p])
    (hz : ∀ u ∈ V, zc p ((inertiaCyclotomicChar p u ^ m : ℤ_[p]ˣ) : ℤ_[p]) * u • z = z) : z = 0 := by
  obtain ⟨cT, h⟩ := AbsoluteGrothendieck.AbelRelationTateTwists.U.tate_bound_cyclotomic_twist_of_ne_zero hp3 hm V hV
  have := h 0 z 0 (fun σ hσ _ => by rw [rankOneBaseCp_iota, hz σ hσ, sub_self, norm_zero])
  rwa [mul_zero, norm_le_zero_iff] at this

omit [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] in
theorem continuous_isometricAutFixing₃ {K : Subfield CC} (σ : isometricAutFixing K) : Continuous σ.1 :=
  (AddMonoidHomClass.isometry_of_norm σ.1 σ.2.1).continuous

omit [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] in
theorem coord_const_mul_aut {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) {res : isometricAutFixing A.H →* A.U} (hres : IsRes A res)
    {I : Type} {b : I → CC} {co : I → CC → CC} {M : ℝ} (hC : Coords A b co M)
    (σ : isometricAutFixing A.H) (t : ℂ_[p]) {f : CC} (hf : f ∈ S.FF) (i : I) :
    co i (A.io t * σ.1 f) = A.io t * σ.1 (co i f) := by
  obtain ⟨h1, h2, -⟩ := hC.2.1 f hf
  have h3 : HasSum (fun i => A.io t * σ.1 (co i f) * b i) (A.io t * σ.1 f) := by
    have h4 := (h2.map σ.1.toAddMonoidHom (continuous_isometricAutFixing₃ σ)).mul_left (A.io t)
    refine h4.congr_fun ?_ |> fun h => h
    intro i
    change A.io t * σ.1 (co i f) * b i = A.io t * σ.1 (co i f * b i)
    rw [map_mul, σ.2.2 _ (hC.1 i).1, mul_assoc]
  refine (hC.2.2 _ _ (fun i => ?_) h3 i).symm
  obtain ⟨z, hz⟩ := (A.memIffMemRangeEmbedding _).1 (h1 i).1
  rw [← hz, hres, ← map_mul]
  exact (A.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩

def restrictionImageSubgroup {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) (res : isometricAutFixing A.H →* A.U)
    (V : Subgroup (padicInertiaSubgroup p)) : Subgroup (padicInertiaSubgroup p) := V ⊓ (A.U.subtype.comp res).range

theorem axFixedFieldsTwistedInvariants_of_restriction (hR : RestrictionStatement) (hT : CompletedExtensionIsCZero) : AxFixedFieldsTwistedInvariants := by
  intro p _ CC _ _ _ _ _ S A res hp3 hres
  obtain ⟨-, hzp, hcl, hden, hall⟩ := hR p CC S A
  obtain ⟨hst, hker, hop, -, -, -⟩ := hall res hres
  obtain ⟨I, b, co, M, hC⟩ := hT p CC S A
  have hinc : ∀ τ : isometricAutFixing S.FF, res (inc A τ) = 1 := fun τ => (hker _).2 fun a ha => τ.2.2 a ha
  refine ⟨mem_of_forall_isometricAutFixing_fixed S, fun c hc => ?_, fun V hV => ?_⟩
  · have hd : Dense {s : CC | IsAlgebraic A.H s} := by
      rw [dense_iff_closure_eq, ← Set.univ_subset_iff, ← hden]
      exact closure_mono fun s hs => isAlgebraic_of_isAlgebraicOverSubfield_of_le A.H A.H le_rfl hs
    obtain ⟨y, hy, hn⟩ := ax_lemma_of_dense_algebraic (p := p) A.H hcl S.norm_p hd c 0 (fun σ h1 h2 => by
      have := hc ⟨σ, h1, h2⟩
      change σ c = c at this
      rw [this, sub_self, norm_zero])
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hn
    rwa [hn]
  have hV' : IsOpen (restrictionImageSubgroup A res V : Set (padicInertiaSubgroup p)) := hV.inter hop
  refine ⟨fun m c hm hc => ?_, fun l c hl hadd hc => ?_⟩
  · have hcF : c ∈ S.FF := mem_of_forall_isometricAutFixing_fixed S c fun τ => by
      have := hc (inc A τ) (by rw [hinc]; exact V.one_mem)
      rw [hinc] at this
      simpa [inc] using this
    obtain ⟨h1, h2, -⟩ := hC.2.1 c hcF
    have h0 : ∀ i, co i c = 0 := fun i => by
      obtain ⟨z, hz⟩ := (A.memIffMemRangeEmbedding _).1 (h1 i).1
      have : z = 0 := eq_zero_of_tateTwist_invariant hp3 _ hV' hm z (by
        rintro u ⟨hu, σ, rfl⟩
        apply A.io.injective
        have e := coord_const_mul_aut A hres hC σ
          (zc p ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) ^ m : ℤ_[p]ˣ) : ℤ_[p])) hcF i
        rw [← hzp, hc σ hu, ← hz, hres, hzp, ← map_mul] at e
        exact e.symm)
      rw [← hz, this, map_zero]
    simp only [h0, zero_mul] at h2
    exact h2.unique hasSum_zero
  · have hl1 : l 1 = 0 := by
      have := hadd 1 V.one_mem 1 V.one_mem
      rw [mul_one] at this
      linear_combination -this
    have hcF : c ∈ S.FF := mem_of_forall_isometricAutFixing_fixed S c fun τ => by
      have := hc (inc A τ) (by rw [hinc]; exact V.one_mem)
      rw [hinc] at this
      simpa [inc, hl1, sub_eq_zero] using this
    obtain ⟨h1, h2, -⟩ := hC.2.1 1 S.FF.one_mem
    obtain ⟨i, hi⟩ : ∃ i, co i 1 ≠ 0 := by
      by_contra hn
      push Not at hn
      simp only [hn, zero_mul] at h2
      exact one_ne_zero (h2.unique hasSum_zero)
    obtain ⟨a, ha⟩ := (A.memIffMemRangeEmbedding _).1 (h1 i).1
    obtain ⟨h3, h4, -⟩ := hC.2.1 c hcF
    obtain ⟨z, hz⟩ := (A.memIffMemRangeEmbedding _).1 (h3 i).1
    have ha0 : a ≠ 0 := fun h => hi (by rw [← ha, h, map_zero])
    have key : ∀ u ∈ restrictionImageSubgroup A res V, u • (z / a) - z / a = (rankOneBaseCp p).ι (l u) := by
      rintro u ⟨hu, σ, rfl⟩
      have e1 := coord_const_mul_aut A hres hC σ 1 S.FF.one_mem i
      have e2 := coord_const_mul_aut A hres hC σ 1 hcF i
      simp only [map_one, one_mul] at e1 e2
      have e3 : co i (σ.1 c) = co i c + A.io (zc p (l (res σ))) * co i 1 := by
        refine (hC.2.2 _ (fun i => co i c + A.io (zc p (l (res σ))) * co i 1) (fun i => ?_)
          ?_ i).symm
        · exact S.C'.add_mem (h3 i).1 (S.C'.mul_mem ((A.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩) (h1 i).1)
        · have e4 : σ.1 c = c + A.io (zc p (l (res σ))) * 1 := by
            rw [← hzp, ← hc σ hu]; ring
          rw [e4]
          simpa only [add_mul, mul_assoc] using h4.add (h2.mul_left _)
      apply A.io.injective
      change A.io ((res σ : padicInertiaSubgroup p) • (z / a) - z / a) = A.io ((rankOneBaseCp p).ι (l (res σ)))
      have hia : A.io a ≠ 0 := by rwa [ha]
      rw [map_sub, ← hres, map_div₀, map_div₀, rankOneBaseCp_iota, hz, ha, ← e1, ← e2, e3]
      field_simp
      ring
    intro σ hσ
    exact AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.hom_eq_zero_of_coboundary_holds p (restrictionImageSubgroup A res V) l (z / a) hV'
      (hl.mono fun u hu => hu.1) (fun u hu u' hu' => hadd u hu.1 u' hu'.1) key _ ⟨hσ, σ, rfl⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
