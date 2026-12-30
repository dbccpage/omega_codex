import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.Approximation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Residues
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem LtL_OPb_of (hPt : TermOnPointDivisorFormula) (hPT : Patching₃) (hBS : CorrespondenceStatementB) (hD2 : D2) (hN2 : N2) : PatchingGivesCorrespondence := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X F' _ _ M' τ' X' W m T α w K K' hA hS hI
  have : IsAlgClosed Ω := isAlgClosed_baseField b
  have : CharZero Ω := RingHom.charZero b.j
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) P.ul.2.2.1
  obtain ⟨m₀, m', c, g, N₀, hN₀, Z, hZ, hD⟩ := hPT l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' W m T α w hA hS
  obtain ⟨φ, x₀, hCr, hev⟩ := hBS Ω F F' m₀ m' c g M.ff.1 M'.ff.1
  choose D hD using hD
  choose δi hδi1 hδi using fun i => hPt l f r r' k ρ R Ω κ P b a ε E S S' (T i) (K i) (K' i) (hI i)
  obtain ⟨δ, hρδ, hδ1, hδδ⟩ : ∃ δ, ρ ≤ δ ∧ δ < 1 ∧ ∀ i, δi i ≤ δ := by
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with he | hne
    · exact ⟨ρ, le_rfl, hρ1, fun i => absurd (Finset.mem_univ i) (by simp [he])⟩
    · exact ⟨max ρ (Finset.univ.sup' hne δi), le_max_left _ _, max_lt hρ1 ((Finset.sup'_lt_iff hne).2 fun i _ => hδi1 i),
        fun i => le_max_of_le_right (Finset.le_sup' δi (Finset.mem_univ i))⟩
  obtain ⟨T0, hT0f, hT0⟩ := exists_finite_avoiding_places_and_points X _ (Filter.eventually_cofinite.1 hev) Z hZ
  have hg : ∀ j, ∀ z ∉ T0, ∀ z' ∉ T0, ‖b.j z‖ < 1 → ‖b.j z'‖ < 1 → ∃ h : φ (df (X.Q j z) (X.Q j z')) ∈ M'.SameDiscClasses,
      X'.io ⟨_, h⟩ - N₀ • ∑ i, ((T i).ep j (b.j z) - (T i).ep j (b.j z')) ∈ S'.C.toCe.G ρ := by
    intro j z hz z' hz' hs hs'
    obtain ⟨hzZ, hzB⟩ := hT0 j z hs hz
    obtain ⟨hz'Z, hz'B⟩ := hT0 j z' hs' hz'
    obtain ⟨hB1, hP, happ⟩ := hD j z hzZ z' hz'Z hs hs'
    have hB2 := (hD j z' hz'Z z hzZ hs' hs).1
    have e1 := (not_not.1 hzB) _ hB1
    have e2 := (not_not.1 hz'B) _ hB2
    have hφe : φ (df (X.Q j z) (X.Q j z')) = QuotientAddGroup.mk (D j z - D j z') := by
      unfold df
      simp only [QuotientAddGroup.mk_sub, map_sub]
      rw [e1, e2]
      abel
    have hφ : φ (df (X.Q j z) (X.Q j z')) ∈ M'.SameDiscClasses := by rw [hφe]; exact hP
    refine ⟨hφ, ?_⟩
    rw [show (⟨φ (df (X.Q j z) (X.Q j z')), hφ⟩ : M'.SameDiscClasses) = ⟨_, hP⟩ from Subtype.ext hφe]
    exact happ
  have key := LtL_OPb_key X X' T φ N₀ T0 ρ hg
  refine ⟨φ, -N₀, neg_ne_zero.mpr hN₀, hCr, fun y z hy _ => ?_⟩
  have hT := (hD2 l Ω κ F b M k r S.D S.K τ S.C X).2.2 T0 hT0f
  have hPn : ∀ n, φ (y n) ∈ M'.SameDiscClasses ∧ ∀ h, S'.at (-N₀ • ∑ i, K' i (K i z)) n - X'.io ⟨φ (y n), h⟩ ∈ S'.C.toCe.G δ := by
    intro n
    obtain ⟨hyn, hzn⟩ := hy n
    obtain ⟨hx, hφ, s, hs, hio, hap⟩ := key (y n) (hT (y n) hyn)
    refine ⟨hφ, fun h => ?_⟩
    have hzs : S.at z n = S.dv s := hzn.trans hio
    have e : S'.at (-N₀ • ∑ i, K' i (K i z)) n - X'.io ⟨φ (y n), h⟩ =
        -(N₀ • ∑ i, (S'.at (K' i (K i z)) n + (s.sum fun q m => m • (T i).ep q.1 q.2))) -
          (X'.io ⟨φ (y n), hφ⟩ - N₀ • ∑ i, (s.sum fun q m => m • (T i).ep q.1 q.2)) := by
      rw [levelComponent_zsmul_sum, Finset.sum_add_distrib, smul_add, neg_smul]
      abel
    rw [e]
    exact sub_mem (neg_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.sum_mem _ fun i _ =>
      unitFiltration_mono _ (hδδ i) (hδi i z n s hs hzs)) _)) (unitFiltration_mono _ hρδ hap)
  unfold ModelInDiscsAtInfinity.PicardSequenceMapsTo
  intro n
  refine ⟨(hPn n).1, ?_⟩
  refine levelComponent_eq_of_sub_mem_filtration hN2 S'.C.toCe (laurentRing_norm_prime_lt_one S'.C) (hρ0.trans hρδ) hδ1 (fun n => X'.io ⟨φ (y n), (hPn n).1⟩)
    (fun n => ?_) _ (fun n => (hPn n).2 _) n
  show l • X'.io _ = X'.io _
  rw [← map_nsmul]
  congr 1
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, ← map_nsmul, prime_nsmul_picardSystem_succ X hy n]

end PadicSections.G.LocalCurveModels
