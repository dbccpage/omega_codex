import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.NoCuspsTraceFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.MalnormalStabilizers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.CuspGroupLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Main
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.SuccessiveRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.CentreFree

noncomputable section
namespace PadicSections
namespace G
namespace CuspGroupTorsion
open B MultiplicityOne₂

theorem tors {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} (S : Set (HPlace k L)) (hT : twTowHyp k L A l S) :
    ∀ (g : towerGaloisGroup₂ k L A l S) (a : ℕ), g ^ (l ^ a) = 1 → g = 1 := by
  obtain ⟨hk, -, hF, -, -, hl, hlk, hS⟩ := id hT
  haveI := hk
  obtain ⟨x, hx⟩ := fontaineMazurCompatibleSystem₂_avoid hF hS.1.toFinset
  have hx' : x ∉ S := by simpa using hx
  obtain ⟨z, hz⟩ := exists_twRoots l hl hlk
  obtain ⟨W, hW⟩ := exists_towerPlace_comap_eq (A := A) (l := l) (insert x S) x
  haveI := hS.1.fintype
  let eq := (Fintype.equivFin S).symm
  choose Wc0 hWc0 using fun V : HPlace k L => exists_towerPlace_comap_eq (A := A) (l := l) (insert x S) V
  have h1 : ∀ i, ∃ V ∈ S, (Wc0 (eq i).1).1.comap (algebraMap L _) = V.1 :=
    fun i => ⟨(eq i).1, (eq i).2, hWc0 _⟩
  have h2 : ∀ V ∈ S, ∃! i, (Wc0 (eq i).1).1.comap (algebraMap L _) = V.1 := by
    intro V hV
    refine ⟨eq.symm ⟨V, hV⟩, by simp [hWc0], fun j hj => ?_⟩
    have hj' : ((eq j).1 : HPlace k L).1 = V.1 := (hWc0 _).symm.trans hj
    have : eq j = ⟨V, hV⟩ := Subtype.ext (Subtype.ext hj')
    rw [← this, Equiv.symm_apply_apply]
  obtain ⟨D, e, hr, eb, -, -, -, -, -, -, -, -, -, hrk⟩ :=
    twDatumC_final k L A l S x hT hx' z hz W hW _ _ h1 h2
  intro g a hg
  have h3 : (eb.symm g) ^ (l ^ a) = 1 := by rw [← map_pow, hg, map_one]
  have h4 := cgBlockA_tors D hl hrk _ a h3
  have h5 := congrArg eb h4
  rwa [ContinuousMulEquiv.apply_symm_apply, map_one] at h5

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cuspGroupProcyclic_holds : CuspGroupProcyclic := by
  intro l _ C S hS y hy W hW
  obtain ⟨hk, hp, hci, hlk, hF, hA, halg⟩ := C.hyp
  have hl : l.Prime := Fact.out
  have hT : twTowHyp C.k C.L C.A l S := ⟨hk, hci, hF, hA, halg, hl, hlk, hS⟩
  refine ⟨?_, CuspGroupMalnormal.malnormal hT hy W hW⟩
  have hb : twBase C.k C.L C.A l := ⟨hk, hF, hA, halg, hl, hlk⟩
  haveI := hk
  obtain ⟨z, hz⟩ := exists_twRoots l hl hlk
  obtain ⟨⟨si, hsi, -⟩, hcl⟩ := canonical_inertia_generators C.k C.L C.A l S hb z hz W
  have hst := hcl si hsi
  obtain ⟨-, hcomp, htd, hidx⟩ := galois_towerGroup_isProL C.k C.L C.A l S hb
  haveI := hcomp
  haveI := htd
  haveI : T2Space (towerGaloisGroup₂ C.k C.L C.A l S) := t2Space_tower_galois_group C.k C.L C.A l S halg
  have hpro : ∀ U : Set (towerGaloisGroup₂ C.k C.L C.A l S), IsOpen U → (1 : towerGaloisGroup₂ C.k C.L C.A l S) ∈ U →
      ∃ N : Subgroup (towerGaloisGroup₂ C.k C.L C.A l S), N.Normal ∧ (N : Set _) ⊆ U ∧ ∃ a : ℕ, N.index = l ^ a := by
    intro U hU h1
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
    exact ⟨H.toOpenSubgroup.toSubgroup, H.isNormal', hH,
      hidx _ H.isNormal' H.toOpenSubgroup.isOpen'⟩
  have hne : si ≠ 1 := by
    intro h
    apply (twSep_final C.k C.L C.A l S hT).1 W ⟨y, hy, hW⟩
    rw [hst, h, Subgroup.zpowers_one_eq_bot, eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    have : x ∈ closure ((⊥ : Subgroup (towerGaloisGroup₂ C.k C.L C.A l S)) : Set _) := hx
    rwa [Subgroup.coe_bot, closure_singleton] at this
  have hg : ∀ a : ℕ, si ^ (l ^ a) ≠ 1 := fun a h => hne (tors S hT si a h)
  rw [hst]
  exact PadicIntIsomorphism.nonempty_padicInt_equiv_closure_zpowers hpro si hg

end CuspGroupTorsion
end G
end PadicSections
