import Gln.GaussianModel.ArthurParameters.Trace.Limit.PureClassesInChart
import Gln.GaussianModel.ArthurParameters.TraceBound.ChernCycle
import Gln.GaussianModel.ArthurParameters.TraceBound.ChartOverlap
import Gln.GaussianModel.ArthurParameters.Trace.Limit.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier
open scoped MatrixGroups LaurentSeries
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground} {D : List C.Node}
  {𝔖 : Setup G 𝔊 (D ++ D.reverse)} [𝔖.Wide] {E : Embedding 𝔖} {M : E.Moduli} {ξ : (ι → ℤ) × ℤ →+ ℤ} {h : G.Contracts ξ} (A : M.Atlas (sides 𝔊 D h))
  {H : Type} [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ 𝔖.Γ H}

theorem test_ringChar (c) : test M.cover ρ (p := 𝔊.p) c = @test _ _ _ _ _ _ _ _ M.cover ρ _ (ringChar.charP _) _ c := by
  congr 1; exact (ringChar.eq ..).symm

open Variety Cut Limit.Pure in
theorem against_apart [M.cover.Smooth] {x y c} (m : y ∈ M.cover.Z) (d : x ∈ M.cover.dom ρ c) (no : ∀ z ≥ x, ¬y ≤ z) : M.cover.against ρ y (M.cover.cyc ρ x (c x)) = 0 := by
  rw [cyc_eq 𝔊.p d, aeval_of _ (sheaf_on Covering.isUpperSet_dom d), map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have o : ((M.X.frobenius 𝔊.p j).pull x.sheaf).IsCoherentSupportedIn (.Ici x) := ⟨x.over.on.1.pull _, fun _ m => x.over.on.2 (by simpa using Map.supp_pull_subset _ x.sheaf m)⟩
  rw [map_smul, against_of (m := 0) m (o.mono (Covering.isUpperSet_dom.Ici_subset d)) fun z m l => (no z (o.2 m) l).elim]; simp

theorem against_cycle {i N} (pr : Limit.Precise (sides 𝔊 D h i).F N) (le : N ≤ 𝔊.p ^ (𝔊.F₀.f - 1)) (c : 𝔖.Site) {y} {B : Satake.Mat (half D i) (half D i)}
    (probe : Limit.HasClassOfMorphism (sides 𝔊 D h i).F y B) {x : Satake.Mat (half D i).reverse (half D i).reverse} (hom : Satake.IsHom (Satake.H _) (Satake.H _) 0 x) {z}
    (o : z ∈ on ((sides 𝔊 D h !i).F.cone.B.zeros (sides 𝔊 D h !i).F.cone.core)) (dim : ∀ y ∈ z.support, y.dim = (half D i).length)
    (cls : HasClass (push (sides 𝔊 D h !i).F.map.pt z) (Satake.correspondenceCycle x _)) (f : equivariant (base 𝔊) (inclusion 𝔖) ρ) {a : Chamber G (base 𝔊) → ℂ}
    (ha : ∀ v, a v = Satake.ch 𝔊.q (G.pos (base 𝔊) (c.γ.1⁻¹ * v.out.1))⁻¹ _ 0 (x * Satake.dual B)) (walk : ∀ v, a v ≠ 0 → G.Walk (base 𝔊) (half D i) c.γ.1 v.out.1) {v}
    (hv : (M.chart (sides 𝔊 D h i) c.γ (A.t i)).pt ((sides 𝔊 D h i).F.cone.point y) = v) :
    haveI : M.cover.Smooth := ⟨M.cover_I ▸ M.smooth⟩
    M.cover.against ρ v (cycle M (sides 𝔊 D h !i) ρ (A.t !i) (f.1 ·.γ) z) =
      ((sides 𝔊 D h !i).F.q ^ (half D i).length : ℂ)⁻¹ • ρ (M.sheetAt c.γ v) (∑ᶠ v, a v • f.1 v) := by
  have : M.cover.Smooth := ⟨M.cover_I ▸ M.smooth⟩
  have roomy := 𝔖.roomy
  have len : (half D i).length ≤ (D ++ D.reverse).length := by cases i <;> simp [half]
  have core : v ∈ (M.chart (sides 𝔊 D h i) c.γ (A.t i)).core := ⟨_, Ideal.span_le.2 (Set.range_subset_iff.2 probe.1), hv⟩
  let W (d : 𝔖.Site) (δ : 𝔖.Γ) := G.Walk (𝔊.disc 𝔊.k) (half D i) (𝔊.const _ c.γ.1) (𝔊.const _ δ.1 * 𝔊.const _ d.γ.1)
  have W_iff {d δ} : W d δ ↔ ∃ μ, (G.chain (𝔊.disc 𝔊.k) (half D i) μ (half D i).length)⁻¹ * 𝔊.const _ (c.γ.1⁻¹ * δ.1 * d.γ.1) ∈ G.I (𝔊.disc 𝔊.k) := by
    simp [W, walk_iff, mul_assoc]
  obtain ⟨δ, unique⟩ : ∃ δ : _ → 𝔖.Γ, ∀ {d ε}, W d ε → ε = δ d := ⟨fun d => Classical.epsilon (W d), fun {d ε} p =>
    Subtype.ext (𝔖.eq_of_joined c.γ.2 ε.2 (Subtype.prop _) (p.joined le_rfl) (Walk.joined (Classical.epsilon_spec (p := W d) ⟨ε, p⟩) le_rfl) (by omega))⟩
  have near {d ε} (ne : a (QuotientGroup.mk (inclusion 𝔖 ε * Setup.Site.γ d)) ≠ 0) : W d ε := walk_iff.2 <| by
    obtain ⟨μ, m⟩ := walk_iff.1 (walk _ ne)
    have := mul_mem (hom_base.maps.mem_group G m : 𝔊.const 𝔊.k _ ∈ G.I (𝔊.disc 𝔊.k)) (chamber_eq_iff.1 (QuotientGroup.out_eq' (QuotientGroup.mk (inclusion 𝔖 ε * d.γ) : Chamber G (base 𝔊))))
    exact ⟨μ.map (algebraMap _ _), by simpa [Ground.const, hom_base.chain, mul_assoc] using! this⟩
  rw [finsum_eq_sum_of_support_subset _ (s := .map ⟨_, bijective_sites.1.comp (f := fun d => (δ d, d)) fun _ _ e => congr($e.2)⟩ .univ) fun v ne => by
      obtain ⟨⟨ε, d⟩, rfl⟩ := (bijective_sites (𝔖 := 𝔖)).2 v
      obtain rfl : ε = δ d := unique (near (left_ne_zero_of_smul ne))
      exact Finset.mem_map_of_mem _ (Finset.mem_univ d),
    Finset.sum_map, cycle_apply, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have dom := core_dom M (sides 𝔊 D h !i) ρ (A.t !i) d.γ (f.1 d.γ)
  have t := Limit.transports A.carrier (i := i) c
  have up {z} (l : v ≤ z) := Variety.Point.mem_of_isClosed (Cut.Chart.isClosed_core _) core l
  rw [Function.Embedding.coeFn_mk, Function.comp_apply, f.2, map_smul, smul_smul, inv_mul_eq_div]
  subst hv
  by_cases p : W d (δ d)
  · have mem := (c.γ⁻¹ * inclusion 𝔖 (δ d) * d.γ).2
    obtain ⟨g, close, fix, pos, r, reach⟩ := exists_fixed_gallery mem (W_iff.1 p).choose_spec (mul_left_comm .. |>.trans_lt (𝔖.lt (by omega)))
    replace close := close.mono (Nat.mul_le_mul_left _ len)
    rw [test_ringChar]
    refine (((opposite_sides h i).overlap fix reach M (A.t i) (A.t !i) (γ := c.γ) (γ' := d.γ) (δ := δ d) close le).against pr (Limit.isSite A.carrier (i := i) c) t
      (Limit.transports A.carrier (i := !i) d) probe hom o dim cls ρ
      (m := ρ (M.sheetAt c.γ ((M.chart (sides 𝔊 D h i) c.γ (A.t i)).pt ((sides 𝔊 D h i).F.cone.point y))) (ρ (δ d) (f.1 d.γ))) dom fun v m l => ?_).trans
      (congrArg₂ HSMul.hSMul (congrArg₂ HDiv.hDiv ?_ rfl) rfl)
    · rw [← M.sheet_overlap _ _ (γ := c.γ) (γ' := d.γ) (δ := δ d) close (up l) m,
        ← M.move_sheetAt (M.exists_touches ⟨M.core_subset core, subset_lowerClosure core⟩).choose_spec l]
      simp
    rw [ha]
    refine congrArg₂ (Satake.ch · ·⁻¹ _ 0 _) (opposite_sides h i).mul_q (pos.trans ((hom_base.maps.pos G (G.points_le_scheme mem)).trans (InCell.pos_eq ?_).symm))
    obtain ⟨u, p, v, q, e⟩ := G.inCell_pos (base 𝔊) (G.points_le_scheme mem)
    exact ⟨u, p, _, mul_mem q (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (↑(inclusion 𝔖 (δ d) * d.γ) : Chamber G (base 𝔊))).symm)),
      by rw [← mul_assoc, ← e]; simp [mul_assoc]⟩
  rw [show a (inclusion 𝔖 (δ d, d).1 • ((δ d, d).2.γ : Chamber G (base 𝔊))) = 0 from not_not.1 (mt near p), zero_div, zero_smul, test, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finset.sum_eq_zero fun x m => ?_
  replace m : x ∈ (M.chart (sides 𝔊 D h !i) d.γ (A.t !i)).core := (isMap_chart _).push_on (Set.mapsTo_image ..) o m
  refine (map_smul ..).trans (smul_eq_zero_of_right _ (against_apart (M.core_subset core) (dom m) fun z l l' => ?_))
  obtain ⟨ε, q⟩ := M.exists_gallery (up l') (Variety.Point.mem_of_isClosed (Cut.Chart.isClosed_core _) m l)
  exact (p (unique (W_iff.2 q) ▸ W_iff.2 q)).elim

end ArthurParameters.Bound
