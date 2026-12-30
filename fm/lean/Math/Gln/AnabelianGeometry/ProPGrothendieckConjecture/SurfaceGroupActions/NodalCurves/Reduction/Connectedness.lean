import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem con_fun {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {M : CoordinatisedFunctionField K} {P₀ Q : M.FunctionFieldPlace} (hne : Q ≠ P₀) :
    ∃ f : M.F, f ≠ 0 ∧ 1 ≤ ord Q f ∧ ∀ P, P ≠ P₀ → 0 ≤ ord P f := by
  obtain ⟨D, hD⟩ : ∃ D : Dv K M.F, D = Finsupp.single P₀ ((gen K M.F : ℤ) + 2) + Finsupp.single Q (-1) := ⟨_, rfl⟩
  have hdeg : deg D = gen K M.F + 1 := by rw [hD, deg_add, deg_single, deg_single]; ring
  have h1 := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.rr (k := K) (F := M.F) D).2.2.1
  have h2 : 1 ≤ dm K (LL D) := by
    have : (0 : ℤ) ≤ dm K (WW D) := Nat.cast_nonneg _
    omega
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ LL D, f ≠ 0 := by
    by_contra hc
    push Not at hc
    have hb : Submodule.span K (LL D) = ⊥ := Submodule.span_eq_bot.2 hc
    unfold dm at h2
    rw [hb] at h2
    simp at h2
  rcases hf with hf | hf
  · exact absurd hf hf0
  refine ⟨f, hf0, ?_, fun P hP => ?_⟩
  · have e := hf Q
    have hq : D Q = -1 := by
      rw [hD, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg (Ne.symm hne), if_pos rfl]; ring
    omega
  · have e := hf P
    have hq : D P ≤ 0 := by
      rw [hD, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg hP.symm]
      split_ifs <;> omega
    omega

theorem con_of_nrm_ga1_reg_chr_lrs : FunctionAndNormValues₂ → GaussValueGroupApproximation → RegionValuesAndResidues → CharacterMultisetStatement → LocalDegreeStatement → ConnectednessStatement := by
  intro hN hG hR hC hL K _ _ _ k _ _ _ O π hπ T B M Φ hT hE φ hφ v w hv
  by_contra hw
  have hρ : ∀ j, T.ρ j ≠ 0 := fun j => (hT.ne j).1
  have hR' := hR K k O π hπ T B hT
  have hC' := hC K k O π hπ T B M Φ hT hE
  have hu : ∀ x, ∃! w, In O π T w x := hR'.1
  have hsp : ∀ P : M.FunctionFieldPlace, ∃ δ, Φ.SpecializesToDirection P δ := by
    intro P
    obtain ⟨w', hw1, -⟩ := hu (CoordinatisedFunctionField.xp P)
    obtain ⟨j, ξ, hj⟩ := exists_rd_eq (π := π) (T := T) w'
    obtain ⟨δ, -, hδ⟩ := hC'.2.1 P j ξ (by rw [hj]; exact hw1)
    exact ⟨δ, hδ⟩
  have hdir : ∀ δ : Φ.GaussFamilyDirection, ∃ P : M.FunctionFieldPlace, Φ.SpecializesToDirection P δ := by
    intro δ
    obtain ⟨x, hx⟩ := (hR'.2 (Φ.dw δ)).1
    have h4 := (hC'.2.2 δ).2 x hx
    have hS : {ε : Φ.GaussFamilyDirection | Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ}.Finite :=
      (finite_dw_fibre Φ hN (Φ.dw δ)).subset fun ε h => h.2.1
    have e1 : (∑ᶠ (ε : Φ.GaussFamilyDirection) (_ : Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ), CoordinatisedFunctionField.e ε.2) = ∑ ε ∈ hS.toFinset, CoordinatisedFunctionField.e ε.2 :=
      finsum_mem_eq_finite_toFinset_sum _ hS
    have hpos : 0 < ∑ ε ∈ hS.toFinset, CoordinatisedFunctionField.e ε.2 :=
      Finset.sum_pos (fun ε _ => lt_of_lt_of_le one_pos ((hN k (Φ.F ε.1)).1 ε.2).2.1)
        ⟨δ, hS.mem_toFinset.2 ⟨rfl, ed_refl Φ δ⟩⟩
    by_contra hno
    push Not at hno
    have h0 : (∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ), CoordinatisedFunctionField.e P) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun P => by rw [finsum_eq_if, if_neg fun hp => hno P hp.2]
    rw [h4, e1] at h0
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨Q0, -⟩ := exists_place_over_point₄ hN (Φ.F v) none
  obtain ⟨W0, -⟩ := exists_place_over_point₄ hN (Φ.F w) none
  obtain ⟨Q, hQ⟩ := hdir ⟨v, Q0⟩
  obtain ⟨P₀, hP₀⟩ := hdir ⟨w, W0⟩
  have hP0A : ∀ δ, Φ.SpecializesToDirection P₀ δ → ¬ φ δ.1 := fun δ h hδ => hw (hφ δ ⟨w, W0⟩ (Fa.SpecializesToDirection.edge_of₂ hu h hP₀) hδ)
  have hne : Q ≠ P₀ := by
    rintro rfl
    exact hP0A _ hQ hv
  obtain ⟨f, hf0, hfQ, hfP⟩ := con_fun hne
  choose s hs using fun u => (hG K k O π hπ M T.I T.c T.ρ Φ hρ).2.1 u f hf0
  obtain ⟨g, hg⟩ : ∃ g : Φ.GaussFamilyDirection → ℤ, g = fun ε => ord ε.2 (Φ.r ε.1 (M.κ (s ε.1) * f)) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : M.FunctionFieldPlace → ℤ, h = fun P => ord P f := ⟨_, rfl⟩
  have hLR : ∀ δ, (∑ᶠ (P : M.FunctionFieldPlace) (_ : Φ.SpecializesToDirection P δ), h P) = ∑ᶠ (ε : Φ.GaussFamilyDirection) (_ : Φ.AreEdgeDirections ε δ), g ε := by
    intro δ; subst hg hh; exact hL K k O π hπ T B M Φ hT hE f s δ hs
  have hv0 : ∀ u : Φ.V, (∑ᶠ P : (Φ.F u).FunctionFieldPlace, g ⟨u, P⟩) = 0 := by
    intro u
    have hm : M.κ (s u) * f ∈ Φ.R u := ((Φ.R u).valuation_le_one_iff _).1 (hs u).le
    have hr : Φ.r u (M.κ (s u) * f) ≠ 0 := fun e => by
      have := ((Φ.rs u).ker _ hm).1 e
      rw [hs u] at this; exact lt_irrefl _ this
    subst hg
    exact ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.rr (k := k) (F := (Φ.F u).F) 0).2.2.2 _ hr).1
  have hfh : (Function.support h).Finite := by
    subst hh; exact ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.primitivePartOrderPPoint_holds (k := K) (F := M.F)).2.1 f).1
  have hfg : (Function.support g).Finite := by
    refine (Set.finite_iUnion fun u : Φ.V => ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.primitivePartOrderPPoint_holds (k := k) (F := (Φ.F u).F)).2.1
      (Φ.r u (M.κ (s u) * f))).1.image (Sigma.mk u)).subset ?_
    rintro ⟨u, P⟩ hP
    subst hg
    exact Set.mem_iUnion.2 ⟨u, P, hP, rfl⟩
  choose δP hδP using hsp
  obtain ⟨L, hLd⟩ : ∃ L : Set (Option (T.I × k)),
      L = Φ.dw '' Function.support g ∪ (fun P => Φ.dw (δP P)) '' Function.support h := ⟨_, rfl⟩
  have hLf : L.Finite := by rw [hLd]; exact (hfg.image _).union (hfh.image _)
  obtain ⟨W, hW⟩ : ∃ W : Finset Φ.GaussFamilyDirection, W = (finite_setOf_dw_mem Φ hN hLf).toFinset.filter (fun δ => φ δ.1) := ⟨_, rfl⟩
  have memW : ∀ δ, δ ∈ W ↔ Φ.dw δ ∈ L ∧ φ δ.1 := by
    intro δ; rw [hW, Finset.mem_filter, Set.Finite.mem_toFinset]; exact Iff.rfl
  obtain ⟨PW, hPW⟩ : ∃ PW : Finset M.FunctionFieldPlace, PW = hfh.toFinset.filter (fun P => φ (δP P).1) := ⟨_, rfl⟩
  have memPW : ∀ P, P ∈ PW ↔ h P ≠ 0 ∧ φ (δP P).1 := by
    intro P; rw [hPW, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
  have hδW : ∀ P ∈ PW, δP P ∈ W := by
    intro P hP
    refine (memW _).2 ⟨?_, ((memPW P).1 hP).2⟩
    rw [hLd]; exact Or.inr ⟨P, ((memPW P).1 hP).1, rfl⟩
  obtain ⟨cl, hcl⟩ : ∃ cl : Φ.GaussFamilyDirection → Set Φ.GaussFamilyDirection, cl = fun δ => {ε | Φ.AreEdgeDirections ε δ} := ⟨_, rfl⟩
  have hcls : ∀ δ ε, cl δ = cl ε ↔ Φ.AreEdgeDirections δ ε := by intro δ ε; subst hcl; exact ed_class_eq_iff
  have hA : ∑ P ∈ PW, h P = ∑ y ∈ W.image cl, ∑ P ∈ PW with cl (δP P) = y, h P :=
    (Finset.sum_fiberwise_of_maps_to (fun P hP => Finset.mem_image_of_mem cl (hδW P hP)) h).symm
  have hB : ∑ δ ∈ W, g δ = ∑ y ∈ W.image cl, ∑ δ ∈ W with cl δ = y, g δ :=
    (Finset.sum_fiberwise_of_maps_to (fun δ hδ => Finset.mem_image_of_mem cl hδ) g).symm
  have hCc : ∀ y ∈ W.image cl, ∑ P ∈ PW with cl (δP P) = y, h P = ∑ δ ∈ W with cl δ = y, g δ := by
    intro y hy
    obtain ⟨δ0, hδ0, rfl⟩ := Finset.mem_image.1 hy
    have hφ0 := ((memW δ0).1 hδ0).2
    have s1 : {P | Φ.SpecializesToDirection P δ0} ∩ Function.support h = ↑(PW.filter fun P => cl (δP P) = cl δ0) ∩ Function.support h := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_filter, Function.mem_support, hcls, memPW]
      constructor
      · rintro ⟨hs0, h0⟩
        have he := Fa.SpecializesToDirection.edge_of₂ hu (hδP P) hs0
        exact ⟨⟨⟨h0, hφ δ0 (δP P) he.symm hφ0⟩, he⟩, h0⟩
      · rintro ⟨⟨-, he⟩, h0⟩
        exact ⟨(hδP P).ed he, h0⟩
    have s2 : {ε | Φ.AreEdgeDirections ε δ0} ∩ Function.support g = ↑(W.filter fun δ => cl δ = cl δ0) ∩ Function.support g := by
      ext ε
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_filter, Function.mem_support, hcls, memW]
      constructor
      · rintro ⟨he, hg0⟩
        refine ⟨⟨⟨?_, hφ δ0 ε he.symm hφ0⟩, he⟩, hg0⟩
        rw [hLd]; exact Or.inl ⟨ε, hg0, rfl⟩
      · rintro ⟨⟨-, he⟩, hg0⟩
        exact ⟨he, hg0⟩
    have e1 : (∑ᶠ (P : M.FunctionFieldPlace) (_ : Φ.SpecializesToDirection P δ0), h P) = ∑ P ∈ PW with cl (δP P) = cl δ0, h P :=
      finsum_mem_eq_sum_of_inter_support_eq h s1
    have e2 : (∑ᶠ (ε : Φ.GaussFamilyDirection) (_ : Φ.AreEdgeDirections ε δ0), g ε) = ∑ δ ∈ W with cl δ = cl δ0, g δ :=
      finsum_mem_eq_sum_of_inter_support_eq g s2
    rw [← e1, ← e2]; exact hLR δ0
  have hD : ∑ δ ∈ W, g δ = 0 := by
    rw [← Finset.sum_fiberwise W Sigma.fst g]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu' : φ u
    · have hrg : ∀ x ∈ W.filter (fun δ : Φ.GaussFamilyDirection => δ.1 = u), x ∉ Set.range (fun P : (Φ.F u).FunctionFieldPlace => (⟨u, P⟩ : Φ.GaussFamilyDirection)) → g x = 0 := by
        rintro ⟨a, b⟩ hx hr
        have : a = u := (Finset.mem_filter.1 hx).2
        subst this
        exact absurd ⟨b, rfl⟩ hr
      have hinj : Function.Injective (fun P : (Φ.F u).FunctionFieldPlace => (⟨u, P⟩ : Φ.GaussFamilyDirection)) := fun a b e => eq_of_heq (Sigma.mk.inj e).2
      rw [← Finset.sum_preimage (fun P : (Φ.F u).FunctionFieldPlace => (⟨u, P⟩ : Φ.GaussFamilyDirection)) (W.filter fun δ : Φ.GaussFamilyDirection => δ.1 = u)
        (Set.injOn_of_injective hinj) g hrg, ← hv0 u]
      symm
      refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
      rw [Finset.mem_coe, Finset.mem_preimage, Finset.mem_filter, memW]
      refine ⟨⟨?_, hu'⟩, rfl⟩
      rw [hLd]; exact Or.inl ⟨⟨u, P⟩, hP, rfl⟩
    · refine Finset.sum_eq_zero fun δ hδ => absurd ((memW δ).1 (Finset.mem_filter.1 hδ).1).2 ?_
      rw [(Finset.mem_filter.1 hδ).2]; exact hu'
  have hnn : ∀ P ∈ PW, 0 ≤ h P := by
    intro P hP
    have hP' : P ≠ P₀ := by
      rintro rfl
      exact hP0A (δP P) (hδP P) ((memPW P).1 hP).2
    rw [hh]; exact hfP P hP'
  have hQ1 : 1 ≤ h Q := by rw [hh]; exact hfQ
  have hQPW : Q ∈ PW := (memPW Q).2 ⟨by omega, hφ ⟨v, Q0⟩ (δP Q) (Fa.SpecializesToDirection.edge_of₂ hu hQ (hδP Q)) hv⟩
  have hsum : h Q ≤ ∑ P ∈ PW, h P := Finset.single_le_sum hnn hQPW
  rw [hA, Finset.sum_congr rfl hCc, ← hB, hD] at hsum
  omega

end ProPGrothendieck.NodalCurveReduction
