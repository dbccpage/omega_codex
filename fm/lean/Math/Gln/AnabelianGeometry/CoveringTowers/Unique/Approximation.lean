import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover
import Gln.AnabelianGeometry.CoveringTowers.Surface.InfiniteIndex
import Gln.AnabelianGeometry.CoveringTowers.Unique.Serre

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open Filter Topology

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem Lift.continuous_monoidHom (h : Standing ρ X) {L L' : Lift X}
    (φ : L.level.group →* L'.level.group) (hφ : ∀ a, L'.down.hom (φ a) = L.down.hom a) :
    Continuous φ := by
  have hproj (a) : L'.level.proj (φ a) = L.level.proj a := by
    rw [← L'.down.proj_hom, hφ, L.down.proj_hom]
  let ψ : L.level.kernel →* L'.level.kernel :=
    (φ.comp L.level.kernel.subtype).codRestrict _ fun a => (hproj a).trans a.2
  have hψ : Continuous ψ := IsProP.continuous_monoidHom p ψ
  have hsurj : Function.Surjective ψ := by
    refine IsProP.surjective_of_surjective_mod_proPFrattini p ⟨ψ, hψ⟩ fun b => ?_
    obtain ⟨a, ha⟩ := L.down.surjective (L'.down.hom b)
    refine ⟨⟨a, L.down.apply_mem_kernel.1 (ha ▸ L'.down.apply_mem_kernel.2 b.2)⟩, ?_⟩
    have hk : (φ a)⁻¹ * b ∈ derived L'.level.kernel k := L'.ker_down.le (by simp [hφ, ha])
    rw [← Subgroup.mem_map_iff_mem L'.level.kernel.subtype_injective,
      map_proPFrattini ⟨L'.level.kernel.subtype, continuous_subtype_val⟩, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
    exact derived_one_le_proPFrattini _ (derived_antitone L'.level.isClosed_kernel h.depth hk)
  have hgraph : Function.graph φ = {z | L'.level.proj z.2 = L.level.proj z.1} ∩
      ⋂ x : L.level.kernel, {z | φ (z.1 * x.1 * z.1⁻¹) = z.2 * φ x * z.2⁻¹} := by
    ext ⟨a, b⟩
    simp only [Function.mem_graph, Set.mem_inter_iff, Set.mem_iInter, map_mul, map_inv]
    refine ⟨by rintro rfl; exact ⟨hproj a, fun _ => rfl⟩, fun ⟨(h₁ : _ = _), h₂⟩ => ?_⟩
    refine inv_mul_eq_one.1 (L'.level.eq_one_of_forall_commute h.genus (Nat.succ_le_succ h.depth)
      (by simp [hproj, h₁]) fun y hy => ?_)
    obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    obtain rfl : φ x = y := congrArg Subtype.val hx
    simpa [commute_iff_eq, mul_assoc] using congrArg ((φ a)⁻¹ * · * b) (h₂ x)
  refine continuous_of_isClosed_graph (hgraph ▸ ?_)
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun x => ?_)
  have hx : Continuous fun a => MulAut.conjNormal a x :=
    continuous_induced_rng.2 (IsTopologicalGroup.continuous_conj' x.1)
  exact isClosed_eq (hψ.comp hx).subtype_val.fst' (by fun_prop)

theorem Lift.isomorphic_of_approximations (h : Standing ρ X) (L L' : Lift X)
    (H : ∀ N : Cover X, N.subgroup.Normal → ∃ φ : L.level.group → L'.level.group,
      (∀ a, L'.down.hom (φ a) * (L.down.hom a)⁻¹ ∈ derived N.subgroup 1) ∧
      ∀ a b, φ a * φ b * (φ (a * b))⁻¹ ∈ derived (N.subgroup.comap L'.down.hom.toMonoidHom) 2) :
    L.Isomorphic L' := by
  choose f hover hmul using fun n => H (.frattini X n) inferInstance
  obtain ⟨φ, -, hφ⟩ := isCompact_univ.ultrafilter_le_nhds ((Ultrafilter.of atTop).map f) (by simp)
  have hlim := tendsto_pi_nhds.1 (show Tendsto f (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 φ) from hφ)
  have h₁ (a) : L'.down.hom (φ a) = L.down.hom a := by
    refine mul_inv_eq_one.1 (tendsto_nhds_unique
      ((((map_continuous L'.down.hom).tendsto _).comp (hlim a)).mul_const _) fun s hs => ?_)
    obtain ⟨m, hm⟩ := Cover.exists_derived_frattini_subset hs
    exact Ultrafilter.of_le atTop <| mem_atTop_sets.2 ⟨m, fun n hn =>
      hm (derived_mono (Cover.frattini_antitone hn) 1 (hover n a))⟩
  have h₂ (a b) : φ a * φ b = φ (a * b) := by
    refine mul_inv_eq_one.1 (tendsto_nhds_unique
      (((hlim a).mul (hlim b)).mul (hlim (a * b)).inv) fun s hs => ?_)
    obtain ⟨m, hm⟩ := L'.exists_derived_frattini_subset h.depth hs
    exact Ultrafilter.of_le atTop <| mem_atTop_sets.2 ⟨m, fun n hn =>
      hm (derived_mono (Subgroup.comap_mono (Cover.frattini_antitone hn)) 2 (hmul n a b))⟩
  exact isomorphic_of_hom h.depth
    ⟨.mk' φ fun a b => (h₂ a b).symm, continuous_monoidHom h _ h₁⟩ h₁

end MainClauses.AnabelianReciprocity.Tower
