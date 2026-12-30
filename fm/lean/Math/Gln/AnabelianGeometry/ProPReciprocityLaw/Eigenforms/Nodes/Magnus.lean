import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.ScalarCommutatorsSet
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.SubdiscDomain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.IndependentCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.OpenCurveAbove
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.HomomorphismsDetectCusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Library
open ProPGrothendieck ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [T2Space Q] [TotallyDisconnectedSpace Q] {F : SenTheoryCharts.ClosedCurveField p} {C : HyperbolicCurves.Cu F Q} {r : ℕ} {x : Fin (r + 1) → Q} (odd : p ≠ 2)
include odd

theorem eq_zero_of_mul_eq_zero (hr : 1 ≤ r) (free : HyperbolicCurves.Fr p ⊤ x) (curve : C.IsProPGroupOfCurve₂) :
    ∀ φ ∈ HyperbolicCurves.AnalyticFunctionAlgebra₂ p ⊤, ∀ φ' ∈ HyperbolicCurves.AnalyticFunctionAlgebra₂ p ⊤, (∃ ψ, C.KillsWeightOneKernel ψ ∧ φ ψ ≠ 0) → (∀ ψ, C.KillsWeightOneKernel ψ → φ ψ * φ' ψ = 0) →
      ∀ ψ, C.KillsWeightOneKernel ψ → φ' ψ = 0 := by
  rintro φ hφ φ' hφ' ⟨ξ, hξ, ne⟩ zero
  have dense := openSubdiscAnalyticVanishing_holds p F odd Q C ⊤ r x hr free rfl curve
  obtain ⟨l, hl⟩ := (dense φ hφ).2.2
  obtain ⟨Ψ, hΨ, germ⟩ := z3_psi odd hl.1
  obtain ⟨analytic, germs⟩ := (ringLawsAndGerms_holds p Q ⊤ r x odd hr free).2 l hl.1
  obtain ⟨f, hf, -⟩ := ((germs _ φ (analytic φ hφ)).2.2 _ tr_trivialGroupCharacter).1
  obtain ⟨f', hf', -⟩ := ((germs _ φ' (analytic φ' hφ')).2.2 _ tr_trivialGroupCharacter).1
  have : f * f' = 0 := seriesOnDisc_fst_eq (mul_mem (germ _ _ hf) (germ _ _ hf')) (zero_mem _) fun z hz =>
    zero _ fun u hu => by rw [hΨ z hz, (hl.2 u).2 hu, mul_zero, NormedSpace.exp_zero]
  obtain rfl | rfl := mul_eq_zero.1 this
  · exact (ne ((dense φ hφ).1 l _ hl tr_trivialGroupCharacter (fun _ _ => rfl) hf ξ hξ)).elim
  · exact (dense φ' hφ').1 l _ hl tr_trivialGroupCharacter (fun _ _ => rfl) hf'

theorem exists_basis (hr : 1 ≤ r) (free : HyperbolicCurves.Fr p ⊤ x) (ok : C.IsAdmissibleRankSixCurveGroup) :
    ∃ x : Fin (r + 1) → Q, HyperbolicCurves.Fr p ⊤ x ∧ ∃ ψ, C.KillsWeightOneKernel ψ ∧ ψ.1 (x 0) ≠ 1 := by
  obtain ⟨l, hl⟩ := (openSubdiscAnalyticVanishing_holds p F odd Q C ⊤ r x hr free rfl ok.1 0 (zero_mem _)).2.2
  obtain ⟨i, hi⟩ := (le_and_fo_ne_zero_of_rk_free odd hr free ok.1 ok.2.2).2 l hl
  obtain ⟨Ψ, hΨ, -⟩ := z3_psi odd hl.1
  obtain ⟨z, pos, hz⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  refine ⟨_, z3_perm free (Equiv.swap 0 i), Ψ z,
    fun u hu => by rw [hΨ z hz, (hl.2 u).2 hu, mul_zero, NormedSpace.exp_zero], fun one => ?_⟩
  rw [Function.comp_apply, Equiv.swap_apply_left] at one
  have h := ((ex_holds₂ p ℂ_[p] odd norm_one.le).1 _ 0 (norm_mul_line_le_inv hl.1 hz (u := x i) trivial) (by simp)).2.1
  rw [NormedSpace.exp_zero, ← hΨ z hz, one, sub_self, norm_zero, sub_zero, eq_comm, norm_eq_zero] at h
  exact mul_ne_zero (norm_pos_iff.1 pos) hi h

theorem commutatorsSpan_of_general (hr : 1 ≤ r) (free : HyperbolicCurves.Fr p ⊤ x) (curve : C.IsProPGroupOfCurve₂) {T : Subgroup (MulAut Q)}
    (torelli : ∀ κ ∈ T, HyperbolicCurves.IsTrivialOnHoms p ⊤ κ) (span : C.HoldsGenericallyOnSubdisc (HyperbolicCurves.AutomorphismSetConditionAt ⊤ x (⁅T, T⁆ : Subgroup (MulAut Q)))) :
    CommutatorsSpan p x T := by
  have H := z3_H C odd hr free
  have fox {t : Character p Q} (ht : IsOpen (t.ker : Set Q)) :
      AreFoxDerivatives x t fun k => ec ⊤ x (point ht).1 (Pi.single k 1) := fun k =>
    have h := H.U.2 _ (Pi.single k 1) (point ht).2.1
    ⟨(isCocycle_iff ht).2 h.1, h.2.1⟩
  have fixes : ∀ κ ∈ T, ∀ t : Character p Q, IsOpen (t.ker : Set Q) → ∀ y, t (κ y) = t y := fun κ hκ t ht y =>
    Units.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective (congrFun (character_comp_of_isTrivialOnHoms H (torelli κ hκ) (point ht)) y))
  obtain ⟨δ, hδ, ⟨ψ, hψ, ne⟩, span⟩ := span
  obtain ⟨ζ, torsion, hζ, ne⟩ : ∃ ζ, HyperbolicCurves.Tr ζ ∧ C.KillsWeightOneKernel ζ ∧ δ ζ ≠ 0 := by
    by_contra! h
    exact ne ((openSubdiscAnalyticVanishing_holds p F odd Q C ⊤ r x hr free rfl curve δ hδ).2.1 h ψ hψ)
  obtain ⟨t, ht, rfl⟩ := exists_point_eq torsion
  obtain ⟨first, span⟩ := span _ hζ ne
  refine ⟨dense_closure_basis free, fun _ ht => ⟨_, fox ht⟩, fixes, t, _, ht, mt (point_eq_one ht).2 first, fox ht,
    top_unique (span.ge.trans (Submodule.span_mono ?_))⟩
  rintro _ ⟨κ, hκ, rfl⟩
  have mem := Subgroup.commutator_le_self T hκ
  refine ⟨κ⁻¹, inv_mem hκ, Matrix.ext fun i j => ?_⟩
  simp only [magnusMatrix, HyperbolicCurves.mx, Matrix.of_apply, character_comp_of_isTrivialOnHoms H (torelli κ mem), map_mul, map_inv]
  refine (apply_commutator (fox ht j.succ).1 _ _).trans ?_
  rw [fixes _ (inv_mem mem) t ht, fixes _ (inv_mem mem) t ht]
  rfl

theorem exists_commutatorsSpan (curve : C.IsProPGroupOfCurve₂) {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1 + 1) → Q}
    (marking : C.IsCuspMarking ⊤ a b y) (hn : 1 ≤ n) (large : 5 ≤ g + n) {R : F.Au → Prop} (hR : HyperbolicCurves.HoldsNearIdentity₃ F R) :
    ∃ (x : Fin (g + g + n + 1) → Q) (T : Subgroup (MulAut Q)), CommutatorsSpan p x T ∧
      ∀ κ ∈ T, ∃ s, R s ∧ C.IsCompatibleAutomorphismPair s κ := by
  have hr : 1 ≤ g + g + n := by omega
  have ok : C.IsAdmissibleRankSixCurveGroup := by
    obtain ⟨M, _, k, G, hJ, hI⟩ := id curve
    obtain ⟨-, ⟨L, hL, genus⟩, W, _, hW, unique⟩ := id marking
    obtain rfl : L = M := SetLike.coe_injective (hL.trans (coe_field_eq_fibreSums_top G hJ).symm)
    obtain ⟨h₁, h₂, h₃, f, independent, hf⟩ := exists_six_independent_forms_with_cusps odd hJ hL genus (fun i => (hW i).1) unique (.inl (by omega))
    obtain ⟨rank, zeros⟩ := rank_six_and_three_le_card_zeros odd independent hf curve
    exact ⟨curve, ⟨h₁, h₂, h₃, zeros, homomorphisms_detect_cusps odd G hJ hI marking hr⟩, rank⟩
  obtain ⟨x, free, first⟩ := exists_basis odd hr marking.1.1 ok
  have notScalar := nonscalarForPuncturedCurve_holds p F odd Q C ⊤ _ x hr free rfl curve (admissibleCurveCondition_holds p F odd Q C ok) g (n + 1) a b y marking
    (by omega) (by omega) Q C curve
  obtain ⟨-, unique, acts, -⟩ := galoisActionAndLayers_holds p F odd Q C curve
  obtain ⟨S, finite, hS⟩ := nearOne_and (nearOne_and (forAllCurveGroups_inf_kernel odd curve Q C curve) (acts ⊤).1) hR
  choose κ' hκ _ using fun s : F.PointwiseFixingSubgroup S => (hS s s.2).1.2
  obtain ⟨κ, rfl⟩ : ∃ k : F.PointwiseFixingSubgroup S →* MulAut Q, ⇑k = κ' :=
    ⟨.mk' κ' fun a b => unique _ _ _ (hκ _) (galoisAction_mul (hκ a) (hκ b)), rfl⟩
  let D := (C.HomTrivialGaloisSubgroup ⊓ C.HomTrivialGaloisSubgroup).subgroupOf (F.PointwiseFixingSubgroup S)
  have normal : D.Normal := ⟨fun g hg s => ((hS s s.2).1.1.2 g).1 hg⟩
  have torelli : ∀ k ∈ D.map κ, HyperbolicCurves.IsTrivialOnHoms p ⊤ k := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hS s s.2).1.1.1 hs _ (hκ s)
  have dichotomy (E) (le : E ≤ D) (hE : E.Normal) : (∀ g ∈ E.map κ, C.ActsByScalarsOnSubdisc g) ∨ C.HoldsGenericallyOnSubdisc (HyperbolicCurves.AutomorphismSetConditionAt ⊤ x (E.map κ)) := by
    refine openSubdiscAutomorphismSubgroup_of_admissible admissibleCurveCondition_holds openSubdiscAnalyticVanishing_holds p F odd Q C ⊤ _ x hr free rfl curve ok _ first
      (fun k hk => torelli k (Subgroup.map_mono le hk)) ⟨S, finite, ?_⟩
    rintro s hs k hk _ ⟨u, hu, rfl⟩
    exact ⟨1, trivial, _, hE.1 u hu ⟨s, hs⟩, by
      rw [unique _ _ _ hk (hκ ⟨s, hs⟩), map_one, one_mul, map_mul, map_mul, map_inv]⟩
  have moves (N : OpenSubgroup Q) : ¬∀ g ∈ (D.map κ : Set _), (∀ u, u⁻¹ * g u ∈ N) → C.ActsByScalarsOnSubdisc g := fun h =>
    notScalar (nearOne_mono (nearOne_and (acts N).1 (R' := (· ∈ F.PointwiseFixingSubgroup S)) ⟨S, finite, fun _ => id⟩)
      fun s ⟨⟨k, hk, small⟩, hs⟩ mem k' hk' => unique _ _ _ hk hk' ▸ h k ⟨⟨s, hs⟩, mem, unique _ _ _ (hκ _) hk⟩ small)
  have commutators := dichotomy ⁅D, D⁆ (Subgroup.commutator_le_left _ _) inferInstance
  rw [Subgroup.map_commutator] at commutators
  refine ⟨x, D.map κ, commutatorsSpan_of_general odd hr free curve torelli
    (commutators.resolve_left fun scalar => ?_), ?_⟩
  · exact (sd_near_one_of_set_commutators_scalar (z3_H C odd hr free) hr (eq_zero_of_mul_eq_zero odd hr free curve) torelli
      ((dichotomy D le_rfl normal).resolve_left fun h => moves ⊤ fun g hg _ => h g hg)
      fun _ h _ h' => scalar _ (Subgroup.commutator_mem_commutator h h')).elim moves
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨s, (hS s s.2).2, hκ s⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Library
