import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.PreimageOfOpenSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.HeisenbergGroupDegree

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CurveGroupType
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

theorem openSubgroupIsSurfaceGroup_of_hasType (hA : CurveGroupType.OpenSubgroupHasType) : OpenSubgroupIsSurfaceGroup := by
  intro F _ _ _ _ _ _ g α β U hg hP hU
  obtain ⟨Ft, _, _, _, _, _, _, e, he⟩ := exists_isFreeProfiniteOn (Fin g ⊕ Fin g)
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin g → Ft, e = Sum.elim a b :=
    ⟨fun i => e (Sum.inl i), fun i => e (Sum.inr i), by funext i; cases i <;> rfl⟩
  have ht := one_cusp_presentation_of_isFreeProfiniteOn he
  obtain ⟨r, ⟨hr, h2⟩, -⟩ := he F (Sum.elim α β)
  have ha : ∀ i, r (a i) = α i := fun i => h2 (Sum.inl i)
  have hb : ∀ i, r (b i) = β i := fun i => h2 (Sum.inr i)
  have hx : r (rel a b (Fin.elim0 : Fin 0 → Ft))⁻¹ = 1 := by
    rw [map_inv, inv_eq_one, ProLQuotients.gr_map_rel, ← hP.1]
    simp only [ha, hb, rel, List.ofFn_zero]
  generalize (rel a b (Fin.elim0 : Fin 0 → Ft))⁻¹ = x at ht hx
  have hK := kill_cusps_of_map_generators ht hP r hr ha hb fun _ => hx
  have hV : IsOpen (U.comap r : Set Ft) := hU.preimage hr
  have : Finite (Ft ⧸ U.comap r) := Subgroup.quotient_finite_of_isOpen _ hV
  have hi : (U.comap r).index = U.index := Subgroup.index_comap_of_surjective U hK.2.1
  obtain ⟨tb, htb⟩ := exists_unique_coset_representatives (U.comap r) (0 + U.index) (by rw [hi, zero_add])
  obtain ⟨g1, a1, b1, y, hC, hQ, hn⟩ := hA Ft g 1 a b _ (U.comap r) _ _ tb le_rfl ht hV (cusp_list_comap_of_representatives r hr _ hx U tb htb)
  have hy : ∀ j, ∃ u : U.comap r, (y j : Ft) = u * (tb j * x * (tb j)⁻¹) * (u : Ft)⁻¹ := fun j => by
    obtain ⟨u, hu⟩ := hC j
    exact ⟨u, by rw [hu, cusp_comap_eq_conj r x _ hx]⟩
  obtain rfl : g1 = U.index * (g - 1) + 1 := by
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hi] at hn
    push_cast at hn
    have : (g1 : ℤ) = U.index * g' + 1 := by linarith
    rw [Nat.add_sub_cancel]
    exact_mod_cast this
  have hK2 := kill_subgroupComap_of_conj_classes r x hK U hU (Set.range fun c : Fin U.index => y (Fin.natAdd 0 c))
    (by
      rintro _ ⟨c, rfl⟩
      obtain ⟨u, hu⟩ := hy (Fin.natAdd 0 c)
      beta_reduce
      rw [hu]
      simp [hx])
    (fun f => by
      obtain ⟨j, hj, -⟩ := htb f
      obtain ⟨u, hu⟩ := hy j
      refine ⟨y j, ⟨Fin.cast (zero_add _) j, congrArg y (Fin.ext (by simp))⟩, ⟨_, hj⟩ * u⁻¹, ?_⟩
      simp only [hu, Subgroup.coe_mul, Subgroup.coe_inv]
      group)
  have : CompactSpace (U.comap r) := isCompact_iff_compactSpace.1 ((U.comap r).isClosed_of_isOpen hV).isCompact
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have hc := SurfaceGroupStructure.as_cap (U.comap r) U _ 0 U.index a1 b1 y _ hQ hK2
  refine ⟨_, _, by convert hc using 1, fun l _ m m' hm hm' => ?_⟩
  have z : ∀ {m : F → ℤ_[l]}, IsHom l ⊤ m → m 1 = 0 := fun {m} h => by simpa using h.2 1 trivial 1 trivial
  have ct : ∀ {m : F → ℤ_[l]}, IsHom l ⊤ m → Continuous m := fun {m} h => by simpa using h.1
  have := symplectic_sum_subgroup_eq_degree_mul (p := l) ht (a1 := fun i => a1 i) (b1 := fun i => b1 i) (y := fun j => y j)
    ((ProLQuotients.gr_map_rel (U.comap r).subtype a1 b1 y).symm.trans (by rw [hQ.1, map_one]))
    (fun j => by
      obtain ⟨u, hu⟩ := hy j
      exact ⟨u * tb j, by rw [hu]; group⟩)
    (L := fun f => m (r f)) (L' := fun f => m' (r f)) ((ct hm).comp hr) ((ct hm').comp hr)
    (fun s t => by rw [map_mul, hm.2 _ trivial _ trivial]) (fun s t => by rw [map_mul, hm'.2 _ trivial _ trivial])
    (by rw [hx, z hm]) (by rw [hx, z hm'])
  simp only [ha, hb, zero_add] at this
  exact this

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType
