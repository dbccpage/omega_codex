import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.WedgeRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.TorsorsToCurve.Main

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.OneFormCoordinates AbsoluteGrothendieck.GaussFields.TorsorsToCurve AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem euler_sum_mul_eta_eq_zero (hEta : EtaFormProperties) (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε)
    {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) {h : ℕ} (Q : Fin h → isometricAutFixing S.FF → ℤ_[p])
    (hQ : ∀ i, Hom S.FF (Q i)) (b : Fin h → CC) (hb : ∀ i, b i ∈ S.FF) (x' : CC)
    (hx : ∀ τ : isometricAutFixing S.FF, ∑ i, b i * S.zp (Q i τ) = τ.1 x' - x') (j : Fin S.g) :
    ∑ i, b i * eta S ε D (Q i) j = 0 := by
  obtain ⟨r, κ, hK⟩ := exists_isKummerData_of_compatibleRoots S hε
  have hE := (hEta p CC S ε r κ D hK hD).1
  choose u hu using fun i => (hE (Q i) (hQ i)).2.2.2.1
  have hmem := fun i => (hE (Q i) (hQ i)).2.2.1
  obtain ⟨c, hc⟩ := hyodoKummerIndependenceUniform_thm p S.F.natDegree ‖S.de‖
  have hB := hc CC S rfl rfl ε r κ hK (fun j => ∑ i, b i * eta S ε D (Q i) j)
    (x' - ∑ i, b i * u i)
  have key : ∀ σ : isometricAutFixing S.FF, ∑ j, (∑ i, b i * eta S ε D (Q i) j) * S.zp (κ j σ) -
      (σ.1 (x' - ∑ i, b i * u i) - (x' - ∑ i, b i * u i)) = 0 := by
    intro σ
    have e1 : σ.1 (∑ i, b i * u i) = ∑ i, b i * σ.1 (u i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, σ.2.2 _ (hb i)]
    have e2 : ∑ j, (∑ i, b i * eta S ε D (Q i) j) * S.zp (κ j σ) =
        ∑ i, b i * ∑ j, eta S ε D (Q i) j * S.zp (κ j σ) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have e3 : ∑ i, b i * ∑ j, eta S ε D (Q i) j * S.zp (κ j σ) =
        ∑ i, b i * S.zp (Q i σ) - (∑ i, b i * σ.1 (u i) - ∑ i, b i * u i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (-(b i)) * hu i σ
    rw [map_sub, e1, e2, e3, hx σ]
    ring
  have hle : ∀ k : ℕ, ‖∑ i, b i * eta S ε D (Q i) j‖ ≤ (p : ℝ) ^ (c - k) := fun k =>
    hB k (fun j => S.FF.sum_mem fun i _ => S.FF.mul_mem (hb i) (hmem i j))
      (fun σ => by rw [key σ, norm_zero]; exact zero_le_prime_rpow_neg k) j
  exact norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_prime_rpow_sub_natCast_zero (p := p) c) hle)

theorem abelRelationGivesCurve_of_descentTheorem (hEta : EtaFormProperties) (hR : RestrictionStatement) (hA : AxFixedFieldsTwistedInvariants) (hDe : DescentTheorem)
    (hKx : OpenFixedFieldExists) : AbelRelationGivesCurve := by
  intro p _ CC _ _ _ _ _ S A K _ _ _ _ iK d HH _ _ _ _ D' hg D j res ε I _ h ρ w P hp3 hK hD'
    hF hres hε hcl
  obtain ⟨hD, -, -, hJ2, hH, hJ3⟩ := hF
  have hyH : ∀ k : Fin (d + 1), S.y (Fin.cast hg.symm k) ∈ A.H := fun k => (hH _).2 ⟨_, hJ2 k⟩
  have hDs := fun i => hDe p CC S A res ε D (h i) (ρ i) (P i) hp3 hres hε hD (hcl i).2.1
  have hex : ∀ (i : I) (a k : Fin (d + 1)), ∃ e : HH, j e =
      weightedEtaCoeff A ε D (P i) (w i (Fin.cast hg.symm a)) (Fin.cast hg.symm k) /
        S.y (Fin.cast hg.symm k) := fun i a k =>
    (hH _).1 (A.H.div_mem ((hDs i).2.2.1 _ ((hcl i).1 _) _) (hyH k))
  choose E hE using hex
  refine ⟨E, hE, fun m Γ _ x h3 h4 h5 => ?_⟩
  obtain ⟨r, κ, hKd⟩ := exists_isKummerData_of_compatibleRoots S hε
  have hEt := (hEta p CC S ε r κ D hKd hD).1
  have hfeed : ∀ i, (∀ a k, E i a k = 0) ∨ closedFormMatrixHypotheses D' (extensionVar K d HH) (E i) := by
    intro i
    by_cases h0 : ∀ a k, E i a k = 0
    · exact Or.inl h0
    right
    push Not at h0
    have hHom := (hDs i).1
    have hwC : ∀ a l, A.io (w i a l) ∈ S.C' := fun a l => (A.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩
    obtain ⟨x', hx'⟩ := (hcl i).2.2.1
    obtain ⟨D'', θ, E', hD'', hθ, hE', -, hclo, hsum, hwedge, -, -⟩ :=
      logDerivLimitClosedForm_of S D hD (fun a l => A.io (w i a l)) (fun l => eta S ε D (geometricComponent A (P i) l)) hwC
        (fun l => (hEt _ (hHom l)).2.2.1) (fun l => (hEt _ (hHom l)).2.2.2.2.1)
        (fun k => euler_sum_mul_eta_eq_zero hEta S hε hD (geometricComponent A (P i)) hHom
          (fun l => ∑ a, S.y a * A.io (w i a l))
          (fun l => S.FF.sum_mem fun a _ => S.FF.mul_mem (gaussVariable_mem_FF S a)
            (constants_mem_FF S _ (hwC a l))) x' hx' k)
        (fun l l' k k' => eta_geometricComponent_wedge_eq hEta hR hA hDe A hp3 hres hε hD (hcl i).2.1 (hcl i).2.2.2
          l l' k k') d hg
    have hjE : ∀ a k, j (E i a k) = ((E' a k : S.FF) : CC) :=
      fun a k => (hE i a k).trans (hE' a k).symm
    have hjD : ∀ k (z : HH) (e : S.FF), j z = e → j (D' k z) = ((D'' k e : S.FF) : CC) := by
      intro k z e hz
      rw [hJ3, hz, hD'']
    have hinj : Function.Injective j := j.injective
    refine ⟨?_, ?_, ?_, h0⟩
    · intro a k l
      apply hinj
      rw [hjD l _ _ (hjE a k), hjD k _ _ (hjE a l), hclo a k l]
    · intro k
      apply hinj
      have h1 := congrArg (fun z : S.FF => (z : CC)) (hsum k)
      simp only [map_sum, map_mul, map_zero, hJ2, hjE, ← hθ]
      exact_mod_cast h1
    · intro a b k l
      apply hinj
      have h1 := congrArg (fun z : S.FF => (z : CC)) (hwedge a b k l)
      simp only [map_mul, hjE]
      exact_mod_cast h1
  obtain ⟨yv, ρ', hdat⟩ := rankOneDataOfClosedForms_thm K d HH D' I m E Γ x hD' hfeed h3 h4 h5
  exact ⟨yv, ρ', hdat,
    abAB_whole_thm K ((hKx p A.U A.U_open).1 K iK hK) d HH D' I m E yv ρ' Γ x hdat⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
