import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.FormArray

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U Finset
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open scoped Classical
theorem x0_of (ks : SaturatedFamilies₂) (pn : PairingAndRestriction) (xp : ExistsExtensionSubgroup) (xe : CocycleLineStatement) : X0 := by
  intro p _ Y G cg a1 a2 a3 U₀ lo
  obtain ⟨U, l, lo, ex⟩ := xp p Y G cg a1 a2 a3 U₀ lo
  refine ⟨U, l, lo, fun O lO o => ?_⟩
  obtain ⟨L⟩ := fd_holds p Y O o
  obtain ⟨f1, -, -⟩ := u_as' kf_holds Y O O o o
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p O f1
  obtain ⟨m, pm⟩ := lo.2.1
  have s1 := (pm.1.2 O lO o).1.1
  have s2 : sat (pp (VertexKilledPerp G O)) = pp (VertexKilledPerp G O) := (u_as' ks Y O (uc p O) _ o (fun _ _ => rfl) fun ψ c => le_iInf₂ fun χ k => bc_le_pq k c (coboundaries_le_and_le_cocycles_of_sat_eq s1 (continuous_of_mul_eq_one k c)).2).1
  have b : ∀ ψ : Pt p O, Continuous ψ → TwistedCoboundaries ψ ≤ (VertexKilledPerp G O ⊓ pp (VertexKilledPerp G O)) ψ := fun ψ c => le_inf (coboundaries_le_and_le_cocycles_of_sat_eq s1 c).1 (coboundaries_le_and_le_cocycles_of_sat_eq s2 c).1
  have t := ((u_as' ks Y O (uc p O) _ o (fun _ _ => rfl) fun ψ c => (coboundaries_le_and_le_cocycles_of_sat_eq s1 c).1).2.2.2 _ s1 s2).2.1
  obtain ⟨f, cf, j, nf⟩ := exists_padicInt_hom_generator_ne_one L
  by_cases c : ∀ s ∈ sc (VertexKilledPerp G O ⊓ pp (VertexKilledPerp G O)), ∀ u, s u * (uc p O (L.x j) - 1) - s (L.x j) * (uc p O u - 1) = 0
  · refine holdsOffThinSubset_mono (Th_and_of_isDomain t (generic_apply_ne_one_of_padicInt_hom_ne_one cf nf)) fun ψ _ k q => le_antisymm (q.1.1.ge.trans ((sat_eq_vs_sc b ⟨ψ, k⟩).trans_le (valueSpan_le fun s m => mem_coboundaries_iff_exists_mul_sub_one.2 ⟨vl ⟨ψ, k⟩ (s (L.x j)) / (ψ (L.x j) - 1), fun u => ?_⟩))) (b ψ k)
    rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 q.2)]; exact sub_eq_zero.1 (congrArg (vl ⟨ψ, k⟩) (c s m u))
  push Not at c
  obtain ⟨s, ms, u, c⟩ := c
  have h : IsOpenAbelianQuotient O O := ⟨o, le_rfl, Subgroup.commutator_le.2 fun a m b n => mul_mem (mul_mem (mul_mem m n) (inv_mem m)) (inv_mem n)⟩
  obtain ⟨τ, -, ad, E⟩ := ex O lO O h L ∅ (by simp [IsVertexCommutatorSet])
  obtain ⟨⟨F, _, v, w⟩, k⟩ := prescribedProduct_holds p O f1 Unit ∅ 1 _ one_mem_finiteOrderCharacters_point rfl
  obtain ⟨Ψ, ⟨v, -⟩, ⟨E, e1⟩, e2⟩ := (v.and (w _ ((k () (by simp)).1 _ (Th_and_of_isDomain (Th_and_of_isDomain E (mem_sc_iff.1 ms).2) (th_vl_ne_zero c))))).exists
  have lc := component_character_mem_of_mem v ()
  replace e1 : vl (cp Ψ ()) ∘ s ∈ _ := e1 (cp Ψ ()).2
  have nb : vl (cp Ψ ()) ∘ s ∉ TwistedCoboundaries (cp Ψ ()).1 := fun q => (mem_coboundaries_iff_exists_mul_sub_one.1 q).elim fun a q => e2 (cp Ψ ()).2 (by
    change (vl (cp Ψ ()) ∘ s) u * ((cp Ψ ()).1 (L.x j) - 1) - (vl (cp Ψ ()) ∘ s) (L.x j) * ((cp Ψ ()).1 u - 1) = 0
    rw [q, q]; ring)
  obtain ⟨nz, E⟩ := E (cp Ψ ()) rfl lc
  obtain ⟨⟨y, ay, ry⟩, E⟩ := E _ e1 nb fun u => (triangular_cocycle_lemma_holds p O f1 _ lc).1 _
  obtain ⟨g, y, s', fm, eg, -⟩ := E y ay ry
  replace nb : vl (cp Ψ ()) ∘ g ∉ TwistedCoboundaries (cp Ψ ()).1 := eg ▸ nb
  obtain ⟨c, mc, nc⟩ := ((pn p Y O L).1 _ _ (cp Ψ ()).2 (invCharacter_mul_self _) _ (fm.1 _).1.1).2 nb
  exact (nc (((fm.1 _).2 _ (invCharacter_mul_self _) c mc).symm.trans (xe p Y O τ _ lc _ _ _ o (fun t m => (ad t m).2) nz (fm.1 _).1 nb
    (fun n => form_array_statement_of_pairingAndRestriction pn p Y G cg a1 a2 a3 U lo ex O lO L τ (Fin n) (fun _ => g) (fun _ => y) (fun _ => s') (fun _ => cp Ψ ()) ad fun _ => fm) _ (invCharacter_mul_self _) c mc))).elim
end ProPGrothendieck.SO.X
