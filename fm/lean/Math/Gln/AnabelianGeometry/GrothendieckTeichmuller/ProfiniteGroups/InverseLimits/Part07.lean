import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

section
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P]

theorem profinitePow_of_int (g : P) (n : Multiplicative ℤ) : zp g (Hat.of n) = g ^ (Multiplicative.toAdd n) := by
  rw [zp, Hat.lift_of, zpowersHom_apply]

theorem continuous_profinitePow_exponent (g : P) : Continuous (zp g) := (Hat.lift (zpowersHom P g)).continuous

theorem profinitePow_inv_mul_mem_openNormal (U : OpenNormalSubgroup P) (g g' : P) (h : g⁻¹ * g' ∈ U) (k : ProfiniteInt₃) :
    (zp g k)⁻¹ * zp g' k ∈ U := by
  have hc : IsClosed {k : ProfiniteInt₃ | (zp g k)⁻¹ * zp g' k ∈ U} :=
    (U.toOpenSubgroup.isClosed).preimage (((continuous_profinitePow_exponent g).inv).mul (continuous_profinitePow_exponent g'))
  have hd : ∀ n, (zp g (Hat.of n))⁻¹ * zp g' (Hat.of n) ∈ U := by
    intro n
    rw [profinitePow_of_int, profinitePow_of_int]
    have e : (QuotientGroup.mk g : P ⧸ U.toSubgroup) = QuotientGroup.mk g' := QuotientGroup.eq.2 h
    have e2 : (QuotientGroup.mk (g ^ Multiplicative.toAdd n) : P ⧸ U.toSubgroup) =
        QuotientGroup.mk (g' ^ Multiplicative.toAdd n) := by
      rw [QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, e]
    exact QuotientGroup.eq.1 e2
  have hs : closure (Set.range (Hat.of : Multiplicative ℤ → ProfiniteInt₃)) ⊆
      {k : ProfiniteInt₃ | (zp g k)⁻¹ * zp g' k ∈ U} :=
    hc.closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; exact hd n)
  exact hs (by rw [Hat.dense.closure_range]; trivial)

theorem continuous_profinitePow_base (k : ProfiniteInt₃) : Continuous fun g : P => zp g k := by
  rw [continuous_iff_continuousAt]
  intro g0 W hW
  have hV : (fun x => zp g0 k * x) ⁻¹' W ∈ nhds (1 : P) := by
    apply (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    simpa using hW
  obtain ⟨V, hV1, hVo, h1⟩ := mem_nhds_iff.1 hV
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo h1
  have hO : {g | g0⁻¹ * g ∈ U} ∈ nhds g0 := by
    apply IsOpen.mem_nhds
    · exact U.toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_id)
    · simp only [Set.mem_ofPred_eq, inv_mul_cancel]; exact U.one_mem
  apply Filter.mem_map.2
  apply Filter.mem_of_superset hO
  intro g hg
  have := hV1 (hU (profinitePow_inv_mul_mem_openNormal U g0 g hg k))
  simpa using this

theorem profinitePow_oddPow_int (g : P) (n n' : Multiplicative ℤ) :
    zp (lp g (Hat.of n')) (Hat.of n) = zp g (lp (Hat.of n) (Hat.of n')) := by
  simp only [lp, profinitePow_of_int, ← map_zpow, ← map_mul]
  simp only [toAdd_mul, toAdd_zpow, smul_eq_mul]
  simp only [← zpow_add, ← zpow_add_one, ← zpow_mul]
  congr 1; ring
end

theorem profinitePow_oddPow (m k : ProfiniteInt₃) (H : ProfiniteGrp.{0}) (g : H) : zp (lp g m) k = zp g (lp k m) := by
  have hm : ∀ n : Multiplicative ℤ, ∀ m : ProfiniteInt₃, zp (lp g m) (Hat.of n) = zp g (lp (Hat.of n) m) := by
    intro n
    have := Hat.ext (f := fun m => zp (lp g m) (Hat.of n)) (g := fun m => zp g (lp (Hat.of n) m))
      (by unfold lp; exact (continuous_profinitePow_base _).comp (((continuous_profinitePow_exponent g).mul (continuous_profinitePow_exponent g)).mul continuous_const))
      (by unfold lp; exact (continuous_profinitePow_exponent g).comp (((continuous_profinitePow_exponent _).mul (continuous_profinitePow_exponent _)).mul continuous_const))
      (fun n' => profinitePow_oddPow_int g n n')
    exact fun m => congrFun this m
  have := Hat.ext (f := fun k => zp (lp g m) k) (g := fun k => zp g (lp k m)) (continuous_profinitePow_exponent _)
    (by unfold lp; exact (continuous_profinitePow_exponent g).comp (((continuous_profinitePow_base m).mul (continuous_profinitePow_base m)).mul continuous_id))
    (fun n => hm n m)
  exact congrFun this k

theorem profinitePow_ofAdd_one (H : ProfiniteGrp.{0}) (g : H) : zp g (Hat.of (Multiplicative.ofAdd (1 : ℤ))) = g := by
  rw [profinitePow_of_int, toAdd_ofAdd, zpow_one]

end PadicSections.GrothendieckTeichmullerTheory
