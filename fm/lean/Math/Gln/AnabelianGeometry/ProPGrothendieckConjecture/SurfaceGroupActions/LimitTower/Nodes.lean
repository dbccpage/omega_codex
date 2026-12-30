import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.ConjugatePowerClosure

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Classical Topology
open scoped Matrix

theorem allTowerNodes_holds : allTowerNodes := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b F E _ _ _ _ _ _ _ _ j π κ _ _ _ hj hi _ _ _ hκ G _ r n x S hr hk ⟨i0, hi0⟩ hS hx hN
  have hfin : ∀ l, Finite (G l) := fun l => finite_of_surjective_of_isOpen_ker (hr.1 l).1 (hr.1 l).2
  have hord : ∀ l e q, orderOf (r l (κ e q)) = orderOf (r l q) := fun l e q => by
    refine orderOf_eq_orderOf_iff.2 fun m => ?_
    rw [← map_pow, ← map_pow, ← map_pow]
    refine ⟨fun h => ?_, hk l e _⟩
    simpa using hk l e⁻¹ _ h
  set y := x i0
  have key : ∀ l w e e', isPowerOfConjModKer (r l) w (κ e y) → isPowerOfConjModKer (r l) w (κ e' y) → isPowerOfConjModKer (r l) y (κ (e⁻¹ * e') y) := fun l w e e' h h' => by
    simpa using isPowerOfConjModKer_map (κ e⁻¹) (hk l _) (isPowerOfConjModKer_ord h h' (by rw [hord, hord]))
  let H : Subgroup E :=
    { carrier := {e | ∀ l, isPowerOfConjModKer (r l) y (κ e y)}
      one_mem' := fun l => by simpa using isPowerOfConjModKer_refl _ _
      mul_mem' := fun {e e'} h h' l => by simpa using isPowerOfConjModKer_trans (h l) (isPowerOfConjModKer_map (κ e) (hk l _) (h' l))
      inv_mem' := fun {e} h l => by simpa using key l y e 1 (h l) (by simpa using isPowerOfConjModKer_refl _ _) }
  have cov : ∀ e, ∃ i, ∀ l, isPowerOfConjModKer (r l) (x i) (κ e y) := fun e => by
    by_contra hc
    push Not at hc
    choose L hL using hc
    obtain ⟨l, hl⟩ := (eventually_all.2 fun i => eventually_ker_le_ker_of_cf hr (L i)).exists
    obtain ⟨l', h1, h2⟩ := (hS.and (hx l)).exists
    obtain ⟨i, h⟩ := h2 _ (h1.2 e _ (h1.1 i0))
    exact hL i (isPowerOfConjModKer_mono (hl i) h)
  choose c hc using cov
  have : Finite (E ⧸ H) := by
    refine Finite.of_injective (fun z => c z.out) fun z z' h => ?_
    have h : c z.out = c z'.out := h
    rw [← z.out_eq, ← z'.out_eq]
    exact QuotientGroup.eq.2 fun l => key l _ _ _ (hc _ l) (h ▸ hc _ l)
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcont : Continuous fun e => κ e y := by
    rw [(hj.isClosedEmbedding hi).isInducing.continuous_iff]
    have : (j ∘ fun e => κ e y) = fun e => e * j y * e⁻¹ := funext fun e => hκ e y
    rw [this]
    fun_prop
  have hcl : IsClosed (H : Set E) := by
    have : (H : Set E) = ⋂ l, (fun e => κ e y) ⁻¹' (r l ⁻¹' {w | ∃ u, w ∈ Subgroup.zpowers (r l (u * y * u⁻¹))}) := by
      ext e
      simp only [Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_iInter fun l => IsClosed.preimage hcont
      ⟨(IsLocallyConstant.iff_eventually_eq (r l)).2 (eventually_nhds_map_eq_of_isOpen_ker (hr.1 l).2) _ᶜ⟩
  obtain ⟨e, he, hq⟩ := hN y hi0 ⟨H, H.isOpen_of_isClosed_of_finiteIndex hcl⟩
  obtain ⟨u, hu⟩ := exists_mem_closure_zpowers_conj hr (y := y) (z := κ e y) he
  exact hq u ⟨_, hu, hκ e y⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
