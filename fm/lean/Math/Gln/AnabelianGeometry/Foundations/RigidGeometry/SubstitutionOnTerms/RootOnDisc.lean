import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnTerms.TransportedFactorization
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnTerms.EvaluationComposition
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnTerms.DiscSurjectivity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.Main
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section O6fG0

theorem sum_mapDomain_sub_mapDomain {α M : Type} [AddCommGroup M] (s : α →₀ ℤ) (φ1 φ0 : α → α) (H : α → M) :
    (s.mapDomain φ1 - s.mapDomain φ0).sum (fun q m => m • H q) = s.sum (fun q m => m • (H (φ1 q) - H (φ0 q))) := by
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _),
    Finsupp.sum_mapDomain_index (h := fun q m => m • H q) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _),
    Finsupp.sum_mapDomain_index (h := fun q m => m • H q) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _),
    ← Finsupp.sum_sub]
  simp only [smul_sub]

theorem forall_mem_support_mapDomain_sub {α : Type} (s : α →₀ ℤ) (φ1 φ0 : α → α) (Q : α → Prop) (h1 : ∀ q, Q (φ1 q)) (h0 : ∀ q, Q (φ0 q)) :
    ∀ q ∈ (s.mapDomain φ1 - s.mapDomain φ0).support, Q q := by
  intro q hq
  rcases Finset.mem_union.1 (Finsupp.support_sub hq) with hq | hq
  · obtain ⟨q0, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq); exact h1 q0
  · obtain ⟨q0, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq); exact h0 q0

theorem coeff_neg_eq_zero_of_polarCoeff_eq_zero {r : ℕ} {T K : Type} [NormedCommRing T] [NormedCommRing K] {L : Lr r T K} {x : K}
    (h : po (L.co x) = 0) (d : Fin (r + 1)) (n : ℤ) (hn : n < 0) : L.co x d n = 0 := by
  have := congrFun h (d, (-n - 1).toNat)
  simp only [po, Pi.zero_apply] at this
  have hk : (((-n - 1).toNat : ℕ) : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
  rwa [hk, show -(-n - 1 + 1) = n by ring] at this

end O6fG0

section O6fG
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

def SubstitutionDiscRoot (S : Sv P r) (π : Equiv.Perm (Fin (r + 1))) (U : S.Kˣ) (j : Fin (r + 1)) (w : ℂ_[l]) : ℂ_[l] :=
  if ‖w‖ < 1 then Classical.epsilon (fun x : ℂ_[l] => ‖x‖ < 1 ∧ S.C.ev (U : S.K) (π.symm j) x = w) else 0

def SubstitutionPreimagePoint (S : Sv P r) (π : Equiv.Perm (Fin (r + 1))) (U : S.Kˣ) (q : Fin (r + 1) × ℂ_[l]) : Fin (r + 1) × ℂ_[l] :=
  (π.symm q.1, SubstitutionDiscRoot S π U q.1 q.2)

def SubstitutionPreimageOrigin (S : Sv P r) (π : Equiv.Perm (Fin (r + 1))) (U : S.Kˣ) (q : Fin (r + 1) × ℂ_[l]) : Fin (r + 1) × ℂ_[l] :=
  (π.symm q.1, SubstitutionDiscRoot S π U q.1 0)

theorem substitutionDiscRoot_spec (ζ : S.K →+* S.K) (π : Equiv.Perm (Fin (r + 1))) (U : S.Kˣ) (hU : IsSubstitutionDatum (C := S.C) ζ π U)
    (j : Fin (r + 1)) (w : ℂ_[l]) :
    ‖SubstitutionDiscRoot S π U j w‖ < 1 ∧ (‖w‖ < 1 → S.C.ev (U : S.K) (π.symm j) (SubstitutionDiscRoot S π U j w) = w) := by
  unfold SubstitutionDiscRoot
  split_ifs with hw
  · have hex : ∃ x : ℂ_[l], ‖x‖ < 1 ∧ S.C.ev (U : S.K) (π.symm j) x = w := by
      obtain ⟨x, hx, hx2⟩ := exists_root_tsum_eq_in_unit_disc (u := S.C.co (U : S.K) (π.symm j)) (hU.2.2.1 _) (hU.2.1 _).1 (hU.2.1 _).2 hw
      exact ⟨x, hx, hx2⟩
    have := Classical.epsilon_spec hex
    exact ⟨this.1, fun _ => this.2⟩
  · exact ⟨by simp, fun h => absurd h hw⟩

theorem substitutionRoot_Is (hN4 : N4) (T : Tm E S S') (ζ : S.K ≃+* S.K) (h : ∀ t, ‖ζ t‖ ≤ ‖t‖) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖)
    (hc : ∀ c, ζ (S.C.c c) = S.C.c c) (hA : ∀ x ∈ S.C.A, ζ.symm x ∈ S.C.A) (hB : ∀ x ∈ S.C.B, ζ.symm x ∈ S.C.B)
    (hRk : ∀ x, S.CoverSeriesCondition x → S.CoverSeriesCondition (ζ.symm x)) (hmo : S.C.toCe.IsContractingMorphism S.C.toCe ζ.toRingHom)
    (π : Equiv.Perm (Fin (r + 1))) (U : S.Kˣ) (hU : IsSubstitutionDatum (C := S.C) ζ.toRingHom π U) (s' : Module.End ℚ_[l] S.Z)
    (hs1 : ∀ z n u, U1 u → S.at z n = S.C.toCe.cl u → S.at (s' z) n = S.C.toCe.cl (ζ u))
    (J : CoverHom E S) (J' : E.toSv.Z →ₗ[ℚ_[l]] S'.Z) (hIs : T.ComputesComposite J J') :
    (TransportedTerm T ζ h' hc hA hB hRk).ComputesComposite (J ∘ₗ s') J' := by
  obtain ⟨hUp, p, ⟨δ, hδ, hR⟩, hCo⟩ := hIs
  obtain ⟨ψ, -, hψ1, hψ2, -⟩ := exists_induced_map_on_classes hN4 S ζ hmo
  refine ⟨hUp, fun j w => p (π.symm j) (SubstitutionDiscRoot S π U j w), ⟨δ, hδ, fun z n s hs hzs => ?_⟩, fun j w hw => ?_⟩
  · have hsupp := forall_mem_support_mapDomain_sub s (SubstitutionPreimagePoint S π U) (SubstitutionPreimageOrigin S π U) (fun q => ‖q.2‖ < 1)
      (fun q => (substitutionDiscRoot_spec _ π U hU q.1 q.2).1) (fun q => (substitutionDiscRoot_spec _ π U hU q.1 0).1)
    have hat : S.at (s' z) n = ψ (S.at z n) := by
      obtain ⟨z0, -, hz0, -, hg⟩ := (((oneUnitNormalForm_holds S.K S.C.toCe).2.2 1 zero_le_one).1 (S.at z n)).1 (z.1 n).2
      have hu : U1 (1 + z0) := by unfold U1; rwa [add_sub_cancel_left]
      rw [hs1 z n (1 + z0) hu hg, hg, hψ1 _ (principalUnit_isUnit S.C.toCe hu)]
    have hdv : S.dv (s.mapDomain (SubstitutionPreimagePoint S π U) - s.mapDomain (SubstitutionPreimageOrigin S π U)) = ψ (S.dv s) := by
      unfold Sv.dv
      rw [sum_mapDomain_sub_mapDomain, map_finsuppSum]
      refine Finsupp.sum_congr (fun q hq => ?_)
      rw [map_zsmul]
      congr 1
      have hq1 := hs q hq
      obtain ⟨hr1, hr1e⟩ := substitutionDiscRoot_spec _ π U hU q.1 q.2
      obtain ⟨hr0, hr0e⟩ := substitutionDiscRoot_spec _ π U hU q.1 0
      have hpi : π (π.symm q.1) = q.1 := π.apply_symm_apply _
      have hcl := unitClass_substitution_point S.C ζ.toRingHom π U hU.2.2.2 hpi (hU.2.2.1 _) (hU.1 _) (hU.2.1 _).1 (hU.2.1 _).2 hr1 hr0
        (hr0e (by simp))
      rw [hr1e hq1] at hcl
      simp only [SubstitutionPreimagePoint, SubstitutionPreimageOrigin]
      rw [hψ1 _ (principalUnit_isUnit S.C.toCe (principalUnit_point_of_norm_lt_one S.C.toLr q.1 hq1))]
      exact hcl.symm
    have key : S.at (s' z) n - S.dv (s.mapDomain (SubstitutionPreimagePoint S π U) - s.mapDomain (SubstitutionPreimageOrigin S π U)) ∈ S.C.toCe.G ρ := by
      rw [hat, hdv, ← map_sub]; exact hψ2 ρ _ hzs
    have h2 := hR (s' z) n _ hsupp key
    rw [sum_mapDomain_sub_mapDomain] at h2
    have hsum : (s.sum fun q m => m • ((p (SubstitutionPreimagePoint S π U q).1 (SubstitutionPreimagePoint S π U q).2 - p (SubstitutionPreimagePoint S π U q).1 0) -
        (p (SubstitutionPreimageOrigin S π U q).1 (SubstitutionPreimageOrigin S π U q).2 - p (SubstitutionPreimageOrigin S π U q).1 0))) =
        s.sum fun q m => m • (p (π.symm q.1) (SubstitutionDiscRoot S π U q.1 q.2) - p (π.symm q.1) (SubstitutionDiscRoot S π U q.1 0)) := by
      refine Finsupp.sum_congr (fun q _ => ?_)
      simp only [SubstitutionPreimagePoint, SubstitutionPreimageOrigin]
      congr 1
      abel
    rw [hsum] at h2
    exact h2
  · obtain ⟨hr, hre⟩ := substitutionDiscRoot_spec _ π U hU j w
    have hpi : π (π.symm j) = j := π.apply_symm_apply j
    have hC := hCo (π.symm j) (SubstitutionDiscRoot S π U j w) hr
    have hev : ∀ g ∈ S.C.B, S.CoverSeriesCondition g → S.C.ev (ζ.symm g) j w = S.C.ev g (π.symm j) (SubstitutionDiscRoot S π U j w) := by
      intro g hgB hgR
      have hpo := ((S.C.ft _).2.1).1 (hB g hgB)
      have hreg : ∀ n, n < 0 → S.C.co (ζ.symm g) (π (π.symm j)) n = 0 := fun n hn => coeff_neg_eq_zero_of_polarCoeff_eq_zero hpo _ n hn
      have hbd : ∀ n, ‖S.C.co (ζ.symm g) (π (π.symm j)) n‖ ≤ 1 := fun n =>
        (norm_laurentCoeff_le₂ S.C.toLr _ _ n).trans (hRk g hgR).1
      have hcmp := discEval_substitution S.C.toLr ζ.toRingHom π U hU.2.2.2 hU.1 hU.2.2.1 (fun j => (hU.2.1 j).1) (π.symm j) hreg hbd hr
      have e : ζ.toRingHom (ζ.symm g) = g := ζ.apply_symm_apply g
      rw [hre hw, hpi, e] at hcmp
      exact hcmp.symm
    obtain ⟨-, -, -, h4, -, h6, -, -⟩ := T.sh
    show HasAffineCoordinates₂ (p (π.symm j) (SubstitutionDiscRoot S π U j w)) (S.C.ev (ζ.symm (T.p 1).1) j w) (S.C.ev (ζ.symm (T.p 1).2) j w)
    rw [hev _ h4 (T.on 1).1, hev _ h6 (T.on 1).2.1]
    exact hC

end O6fG
end PadicSections.G.LocalCurveModels
