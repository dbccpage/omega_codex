import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesSurjectivity.Generation
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc _root_.ArtinAllFieldsProofs.ChartPrincipalSeriesMap Topology
open _root_.ArtinAllFields.Top.PrincipalSeries₂ (MaximalCompactSubgroup mem_maximalCompactSubgroup_iff isCompact_maximalCompactSubgroup)

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

def SuppIn (S : Set (Pl K)) (x : GA K N) : Prop := ∀ v, v ∉ S → evG v x = 1

theorem SuppIn.part_eq {S : Set (Pl K)} {x : GA K N} (h : SuppIn S x) : part S x = x := ga_ext fun v => by
  rw [evalGL_part]; split_ifs with m
  · rfl
  · exact (h v m).symm

theorem SuppIn.mul {S : Set (Pl K)} {x y : GA K N} (hx : SuppIn S x) (hy : SuppIn S y) : SuppIn S (x * y) :=
  fun v hv => by rw [map_mul, hx v hv, hy v hv, one_mul]

theorem SuppIn.mono {S S' : Set (Pl K)} {x : GA K N} (hx : SuppIn S x) (h : S ⊆ S') : SuppIn S' x := fun v hv => hx v fun m => hv (h m)

theorem suppIn_one {S : Set (Pl K)} : SuppIn S (1 : GA K N) := fun _ _ => map_one _

variable (R) in
def T (g : ι → Gen K) (x : GA K N) : Module.End R (GA K N ⧸ iwQ p N g →₀ R) :=
  ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) x

theorem hecke_iwahoriLevel_hom_eq_operator (x : GA K N) (c : GA K N ⧸ iwQ p N g →₀ R) :
    (hk N R (iwQ p N g) x).hom c = T (p := p) R g x c := by
  have h : ∃ φ : perm R (iwQ p N g) ⟶ perm R (iwQ p N g), ⇑φ.hom = ⇑(ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) x) :=
    ⟨Rep.ofHom ⟨ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) x, fun a => LinearMap.ext fun c => ArtinAllFields.Loc.hecke_mapDomain_smul _ _ x a c⟩, rfl⟩
  rw [_root_.ArtinAllFields.EF.Sh.hk, lin, dif_pos h]
  exact congrFun h.choose_spec c

variable (hc : IsChart p g η I)
include hc

theorem fin_orbit {x : GA K N} (hx : SuppIn (pQ g) x) :
    (MulAction.orbit (iwQ p N g) (x : GA K N ⧸ iwQ p N g)).Finite := by
  have op : IsOpen (iwQ p N g : Set (GA K N)) := Subgroup.isOpen_of_mem_nhds _ (eventually_mem_iwahoriLevel_nhds_one hc)
  have := QuotientGroup.discreteTopology op
  refine (((isCompact_maximalCompactSubgroup (N := N) (K := K)).image (continuous_id.mul continuous_const)).image
    (QuotientGroup.continuous_mk (N := iwQ p N g))).finite_of_discrete.subset ?_ (s := (QuotientGroup.mk '' ((fun k => k * x) '' (MaximalCompactSubgroup N K : Set (GA K N)))))
  rintro _ ⟨⟨k, hk⟩, rfl⟩
  refine ⟨part (pQ g) k * x, ⟨part (pQ g) k, mem_maximalCompactSubgroup_iff.2 fun v => ?_, rfl⟩, ?_⟩
  · change evG v (part (pQ g) k) ∈ _
    rw [evalGL_part]; split_ifs with m
    · obtain ⟨j, rfl⟩ := m; exact ArtinAllFields.Loc.iwahori_le_maxCompact (tame hc j) (mem_iwahoriLevel_iff_localMatrix.1 hk j)
    · exact one_mem _
  · refine QuotientGroup.eq.2 (mem_iwahoriLevel_iff_localMatrix.2 fun j => ?_)
    simp

theorem T_mul {S S' : Set (Pl K)} (hS : S ⊆ pQ g) (hS' : S' ⊆ pQ g) (d : Disjoint S S') {x y : GA K N} (hx : SuppIn S x) (hy : SuppIn S' y) :
    T (p := p) R g (x * y) = T R g y * T R g x := by
  refine (ArtinAllFields.Loc.IwahoriSchwartzHecke.hecke_comp_hecke (fin_orbit hc (hx.mono hS)) (fin_orbit hc (hy.mono hS'))
    (fin_orbit hc ((hx.mono hS).mul (hy.mono hS'))) (fun b hb => ?_) (fun a ha b hb c hcm e => ?_)).symm
  · have hp : ∀ T' : Set (Pl K), part T' b ∈ iwQ p N g := fun T' => mem_iwahoriLevel_iff_localMatrix.2 fun j => by
      rw [evalGL_part]; split_ifs
      · exact mem_iwahoriLevel_iff_localMatrix.1 hb j
      · exact one_mem _
    refine ⟨part Sᶜ b, hp _, part S b, hp _, ga_ext fun v => ?_⟩
    simp only [map_mul, evalGL_part, Set.mem_compl_iff]
    by_cases m : v ∈ S
    · simp [m, hy v (Set.disjoint_left.1 d m)]
    · simp [m, hx v m]
  · refine mem_iwahoriLevel_iff_localMatrix.2 fun j => ?_
    have ej := congrArg (evG (g j).w) e
    simp only [map_mul, map_inv] at ej ⊢
    have a' := mem_iwahoriLevel_iff_localMatrix.1 ha j
    have b' := mem_iwahoriLevel_iff_localMatrix.1 hb j
    have c' := mem_iwahoriLevel_iff_localMatrix.1 hcm j
    by_cases m : (g j).w ∈ S
    · rw [hy _ (Set.disjoint_left.1 d m), mul_one, mul_one] at ej
      have : (evG (g j).w x)⁻¹ * evG (g j).w a * evG (g j).w x = (evG (g j).w b * evG (g j).w c)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by conv_lhs => rw [show ∀ u w : GL (Fin N) ((g j).w.adicCompletion K),
          (evG (g j).w x)⁻¹ * u * evG (g j).w x * w = (evG (g j).w x)⁻¹ * (u * evG (g j).w x * w) from fun _ _ => by group,
          ← mul_assoc _ (evG (g j).w b), ← ej, inv_mul_cancel])
      rw [this]; exact inv_mem (mul_mem b' c')
    · rw [hx _ m]; simpa using a'

theorem T_comm {S S' : Set (Pl K)} (hS : S ⊆ pQ g) (hS' : S' ⊆ pQ g) (d : Disjoint S S') {x y : GA K N} (hx : SuppIn S x) (hy : SuppIn S' y) :
    Commute (T (p := p) R g x) (T R g y) := by
  have e : x * y = y * x := ga_ext fun v => by
    rw [map_mul, map_mul]
    by_cases m : v ∈ S
    · rw [hy v (Set.disjoint_left.1 d m), one_mul, mul_one]
    · rw [hx v m, one_mul, mul_one]
  rw [commute_iff_eq, ← T_mul hc hS' hS d.symm hy hx, ← e, T_mul hc hS hS' d hx hy]

theorem T_one : T (p := p) (N := N) R g (1 : GA K N) = 1 :=
  LinearMap.ext fun c => by rw [← hecke_iwahoriLevel_hom_eq_operator, ArtinAllFieldsProofs.ChartLocalHeckeOperators.hecke_eq_id_of_mem (one_mem _)]; rfl

end ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
