import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerFromLinking.Rescaling
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingOverField.DerivationCocycles
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.GaloisRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerBlockLifting.LocalLifting
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerBlockLifting.UnramifiedCocycle
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockSelmerTransfer
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient ArtinAllFieldsProofs.TwoBlockLinking

section Blk
variable {n : ℕ} {R : Type} [CommRing R]

end Blk

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}

theorem selmer_fwd (h : IsBase A 𝔶) [𝔶.IsPrime] (C : Cut n) (X : Finset D.K.Prime) (S₀ : A.Level)
    (h₀ : core O n D S₀.1 ≤ 𝔶) :
    ∀ᶠ S in far A, ∀ (hs : sols O n S ≤ 𝔶) (T : D.K.Lev), S ≤ T → T.primes = S.primes ∪ X →
    ∀ {σ : Type} [Fintype σ] (v : σ → Place p), IsReps D.K.G T.set v →
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶) := adjointTwistRep (xRep h hs)
    let ρ₂ : ArtinSoluble.MatRep D.K.G (IxB C) (Kap 𝔶) := adjointBlockRep C (xRep h hs)
    let L := selmerLocalCondition (K := D.K.G) (A₀ := B₀) v ρ (pPlaces p) {w | w ∈ S₀.1 ∨ D.K.prime w ∈ X} {w | w ∉ S}
    ∀ d₁ ∈ Tan ((toKap 𝔶).comp (C.constituentSubMap O _)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)),
    ∀ d₂ ∈ Tan ((toKap 𝔶).comp (C.other O _)) (sols O C.k' S ∪ Set.range (toLoc O D.K C.k')),
    (∃ N : Submodule B₀ (Kap 𝔶), N.FG ∧ (∀ r, d₁ r ∈ N) ∧ ∀ r, d₂ r ∈ N) →
    hTwo C d₁ d₂ ∈ ArtinSoluble.MatRep.cocycles B₀ ρ₂ T.set ∧
      ∃ x₂ ∈ condL₂ v C ρ ρ₂ L, ∀ i, (x₂ i).1 = ArtinSoluble.Tate.loc (v i) (hTwo C d₁ d₂) := by
  filter_upwards [far_isLevel (A := A)] with S hSl
  intro hs T hST hT σ _ v hv B₀ ρ ρ₂ L d₁ hd₁ d₂ hd₂ hN
  obtain ⟨N, hNfg, hdN₁, hdN₂⟩ := hN
  haveI : IsCNL B₀ := isCNL_quotient_of_sols_le₂ hs
  haveI : IsLocalRing B₀ := IsCNL.isLocalRing
  haveI : IsNoetherianRing B₀ := IsCNL.isNoetherianRing
  let Xr := xRep h hs
  have hck : C.c + C.k ≤ n := by have := C.sum; cases h : C.first <;> simp [Cut.c, h] at * <;> omega
  have hck' : C.c' + C.k' ≤ n := by have := C.sum; cases h : C.first <;> simp [Cut.c', h] at * <;> omega
  let c₁ := tangentCocycle ((uS O D.K C.k).map ((toKap 𝔶).comp (C.constituentSubMap O _))) ((uS O D.K C.k).map d₁)
  let c₂ := tangentCocycle ((uS O D.K C.k').map ((toKap 𝔶).comp (C.other O _))) ((uS O D.K C.k').map d₂)
  haveI hmkl : IsLocalHom (Ideal.Quotient.mkₐ O 𝔶) := Summands₂.mk_local (Ideal.IsPrime.ne_top ‹_›)
  have hcore : ∀ r, Cond.Eqn O (Cond.diag { zero := .univ, modp := True }) (uS O D.K n).toLoc r → r ∈ 𝔶 := fun r e =>
    h₀ (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span e)))
  have ht𝔶 : ∀ j, (uS O D.K n).t j ∈ 𝔶 := fun j => hcore _ (Cond.Eqn.zero j (Set.mem_univ _))
  have hw𝔶 : (uS O D.K n).w ∈ 𝔶 := hcore _ Cond.Eqn.w
  have hker : ∀ r, toKap 𝔶 r = 0 → r ∈ 𝔶 := fun r e => by
    rw [ArtinAllFieldsProofs.BlockJoinCoordinates.toKap_eq] at e
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((IsFractionRing.injective B₀ (Kap 𝔶)) (e.trans (map_zero _).symm))
  have hP0n : ∀ j, (xk 𝔶).t j = 0 := fun j => by
    show toKap 𝔶 ((uS O D.K n).t j) = 0
    rw [ArtinAllFieldsProofs.BlockJoinCoordinates.toKap_eq, Ideal.Quotient.eq_zero_iff_mem.2 (ht𝔶 j), map_zero]
  have hdiag : ∀ g (i : Fin (n + 1)), ((xk 𝔶).x g).y i i * ((xk 𝔶).x g⁻¹).y i i = 1 := fun g i => by
    have e := congrArg (fun a : MatrixVectorAlgebra n (Kap 𝔶) => a.y i i) (show Xr g * Xr g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    have e' : (Xr g).y i i * (Xr g⁻¹).y i i = 1 := by simpa only [MatrixVectorAlgebra.mul_y, triangularAlgebraMul_zero_apply_diag, MatrixVectorAlgebra.one_y, Matrix.one_apply_eq] using e
    exact e'
  have GeneratingGradedModule : ∀ {m : ℕ} (c : ℕ) (ψ : 𝒰 O D.K m →ₐ[O] 𝒰 O D.K n) [IsLocalHom ψ]
      (_ : ∀ r ∈ sols O m S, ψ r ∈ 𝔶)
      (_ : ∀ g, solAlg ((uS O D.K m).map ((toKap 𝔶).comp ψ)) g = intervalBlock c m (Xr g))
      (_ : ∀ j, ((uS O D.K m).map ((toKap 𝔶).comp ψ)).t j = 0)
      (_ : ∀ w : WildPrime D.K, IsUnit (TriangularMonoid.of ((uS O D.K m).map ((toKap 𝔶).comp ψ)).t (((uS O D.K m).map ((toKap 𝔶).comp ψ)).j w)))
      (d : 𝒰 O D.K m →ₗ[O] Kap 𝔶) (_ : d ∈ Tan ((toKap 𝔶).comp ψ) (sols O m S ∪ Set.range (toLoc O D.K m)))
      (_ : ∀ r, d r ∈ N),
      (∀ g g', tangentCocycle ((uS O D.K m).map ((toKap 𝔶).comp ψ)) ((uS O D.K m).map d) (g * g') =
        tangentCocycle ((uS O D.K m).map ((toKap 𝔶).comp ψ)) ((uS O D.K m).map d) g + intervalBlock c m (Xr g) *
          tangentCocycle ((uS O D.K m).map ((toKap 𝔶).comp ψ)) ((uS O D.K m).map d) g' * Ring.inverse (intervalBlock c m (Xr g))) ∧
      (∀ g ∈ inertiaOff D.K.G S.set, tangentCocycle ((uS O D.K m).map ((toKap 𝔶).comp ψ)) ((uS O D.K m).map d) g = 0) ∧
      ((∀ (i l : Fin (m + 1)), IsCont B₀ fun g => (tangentCocycle ((uS O D.K m).map ((toKap 𝔶).comp ψ)) ((uS O D.K m).map d) g).y i l) ∧
        (∀ j, IsCont B₀ fun g => (tangentCocycle ((uS O D.K m).map ((toKap 𝔶).comp ψ)) ((uS O D.K m).map d) g).u j)) ∧
      ∀ w : WildPrime D.K, ∃ b : MatrixVectorAlgebra m (Kap 𝔶), ∀ g : Dec w.1,
        tangentCocycle ((uS O D.K m).map ((toKap 𝔶).comp ψ)) ((uS O D.K m).map d) g = intervalBlock c m (Xr g) * b * Ring.inverse (intervalBlock c m (Xr g)) - b := by
    intro m c ψ _ hψs hψP hψt hψj d hd hdN
    let φ : 𝒰 O D.K m →ₐ[O] B₀ := (Ideal.Quotient.mkₐ O 𝔶).comp ψ
    haveI : IsLocalHom φ := ⟨fun a ha => IsLocalHom.map_nonunit (f := ψ) a (IsLocalHom.map_nonunit (f := Ideal.Quotient.mkₐ O 𝔶) _ ha)⟩
    have e : (toK 𝔶).comp φ = (toKap 𝔶).comp ψ := AlgHom.ext fun _ => rfl
    have hφ : ∀ r ∈ sols O m S, φ r = 0 := fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 (hψs r hr)
    have hT := tanSol_of_tan φ S hφ (e.symm ▸ hd) hNfg hdN
    have hP := tanSol_of_tan φ S hφ (d := 0) (zero_mem _) hNfg (fun _ => zero_mem _)
    rw [e] at hT hP
    obtain ⟨-, -, hc, hu, hcy, hcu, hw⟩ := tangentCocycle_spec S hP hT hψt hψj
    simp only [hψP] at hc hw
    exact ⟨hc, hu, ⟨hcy, hcu⟩, hw⟩
  have hsols : ∀ {c m : ℕ}, c + m ≤ n → ∀ r ∈ sols O m S, subMap O D.K n c m r ∈ 𝔶 := fun hcm r hr =>
    sup_le hs (Ideal.span_le.2 (by rintro _ ⟨j, -, rfl⟩; exact ht𝔶 j)) (sols_le_summand hcm hr)
  have F₁ : (∀ g g', c₁ (g * g') = c₁ g + intervalBlock C.c C.k (Xr g) * c₁ g' * Ring.inverse (intervalBlock C.c C.k (Xr g))) ∧
      (∀ g ∈ inertiaOff D.K.G S.set, c₁ g = 0) ∧
      ((∀ (i l : Fin (C.k + 1)), IsCont B₀ fun g => (c₁ g).y i l) ∧ (∀ j, IsCont B₀ fun g => (c₁ g).u j)) ∧
      ∀ w : WildPrime D.K, ∃ b : MatrixVectorAlgebra C.k (Kap 𝔶), ∀ g : Dec w.1,
        c₁ g = intervalBlock C.c C.k (Xr g) * b * Ring.inverse (intervalBlock C.c C.k (Xr g)) - b := GeneratingGradedModule C.c (C.constituentSubMap O D.K) (fun r hr => hsols hck r hr)
    (fun g => by rw [map_comp_summand_eq_sub C (toKap 𝔶)]; exact solAlg_sub _ _ _ hck hP0n g fun i _ => hdiag g i)
    (fun j => by rw [map_comp_summand_eq_sub C (toKap 𝔶)]; show blockParameter₂ C.c C.k (xk 𝔶).t j = 0; unfold blockParameter₂; split_ifs <;> first | exact hP0n _ | rfl)
    (fun w => by
      rw [map_comp_summand_eq_sub C (toKap 𝔶), show ((xk 𝔶).sub C.c C.k).t = 0 from funext fun j => by
        show blockParameter₂ C.c C.k (xk 𝔶).t j = 0; unfold blockParameter₂; split_ifs <;> first | exact hP0n _ | rfl]
      exact ArtinAllFieldsProofs.BlockJoinCoordinates.isUnit_gt_of_near_one (toKap 𝔶).toRingHom (((uS O D.K n).j w).y.submatrix (sh C.c) (sh C.c))
        (fun i l => by
        have h1 := Summands₂.universalSolution_coord_mem (O := O) (D := D) (n := n) (.j w (.y (sh C.c i) (sh C.c l)))
        have h1' : ((uS O D.K n).j w).y (sh C.c i) (sh C.c l) - (1 : Mat n (𝒰 O D.K n)) (sh C.c i) (sh C.c l) ∈
            maximalIdeal (𝒰 O D.K n) := h1
        have h2 : (1 : Mat n (𝒰 O D.K n)) (sh C.c i) (sh C.c l) = (1 : Mat C.k (𝒰 O D.K n)) i l := by
          by_cases il : i = l
          · subst il; simp
          · rw [Matrix.one_apply_ne il, Matrix.one_apply_ne (fun e => il (Fin.ext (by
              have := ArtinAllFieldsProofs.BlockJoinCoordinates.sh_val hck i; have := ArtinAllFieldsProofs.BlockJoinCoordinates.sh_val hck l; rw [e] at *; omega)))]
        rw [h2] at h1'; exact h1') _)
    d₁ hd₁ hdN₁
  have F₂ : (∀ g g', c₂ (g * g') = c₂ g + intervalBlock C.c' C.k' (Xr g) * c₂ g' * Ring.inverse (intervalBlock C.c' C.k' (Xr g))) ∧
      (∀ g ∈ inertiaOff D.K.G S.set, c₂ g = 0) ∧
      ((∀ (i l : Fin (C.k' + 1)), IsCont B₀ fun g => (c₂ g).y i l) ∧ (∀ j, IsCont B₀ fun g => (c₂ g).u j)) ∧
      ∀ w : WildPrime D.K, ∃ b : MatrixVectorAlgebra C.k' (Kap 𝔶), ∀ g : Dec w.1,
        c₂ g = intervalBlock C.c' C.k' (Xr g) * b * Ring.inverse (intervalBlock C.c' C.k' (Xr g)) - b := GeneratingGradedModule C.c' (C.other O D.K) (fun r hr => by
      obtain ⟨s, hs'⟩ := Cut.other_sub C r
      rw [sub_eq_iff_eq_add] at hs'
      rw [hs']; exact add_mem (Ideal.mul_mem_right _ _ hw𝔶) (hsols hck' r hr))
    (fun g => by rw [map_other C (toKap 𝔶)]; exact solAlg_sub _ _ _ hck' hP0n g fun i _ => hdiag g i)
    (fun j => by rw [map_other C (toKap 𝔶)]; show blockParameter₂ C.c' C.k' (xk 𝔶).t j = 0; unfold blockParameter₂; split_ifs <;> first | exact hP0n _ | rfl)
    (fun w => by
      rw [map_other C (toKap 𝔶)]
      show IsUnit (TriangularMonoid.of ((xk 𝔶).sub C.c' C.k').t (((xk 𝔶).sub C.c' C.k').j w))
      rw [show ((xk 𝔶).sub C.c' C.k').t = 0 from funext fun j => by
        show blockParameter₂ C.c' C.k' (xk 𝔶).t j = 0; unfold blockParameter₂; split_ifs <;> first | exact hP0n _ | rfl]
      exact ArtinAllFieldsProofs.BlockJoinCoordinates.isUnit_gt_of_near_one (toKap 𝔶).toRingHom (((uS O D.K n).j w).y.submatrix (sh C.c') (sh C.c'))
        (fun i l => by
        have h1 := Summands₂.universalSolution_coord_mem (O := O) (D := D) (n := n) (.j w (.y (sh C.c' i) (sh C.c' l)))
        have h1' : ((uS O D.K n).j w).y (sh C.c' i) (sh C.c' l) - (1 : Mat n (𝒰 O D.K n)) (sh C.c' i) (sh C.c' l) ∈
            maximalIdeal (𝒰 O D.K n) := h1
        have h2 : (1 : Mat n (𝒰 O D.K n)) (sh C.c' i) (sh C.c' l) = (1 : Mat C.k' (𝒰 O D.K n)) i l := by
          by_cases il : i = l
          · subst il; simp
          · rw [Matrix.one_apply_ne il, Matrix.one_apply_ne (fun e => il (Fin.ext (by
              have := ArtinAllFieldsProofs.BlockJoinCoordinates.sh_val hck' i; have := ArtinAllFieldsProofs.BlockJoinCoordinates.sh_val hck' l; rw [e] at *; omega)))]
        rw [h2] at h1'; exact h1') _)
    d₂ hd₂ hdN₂
  let J : MatrixVectorAlgebra C.k (Kap 𝔶) → MatrixVectorAlgebra C.k' (Kap 𝔶) → IxB C → Kap 𝔶 := fun a₁ a₂ => twoBlockCoordMap C (coord (joinTwoBlocks C a₁ a₂, (0 : Kap 𝔶)))
  have hH : ∀ g, hTwo C d₁ d₂ g = J (c₁ g) (c₂ g) := fun g => rfl
  have hJadd : ∀ a₁ b₁ a₂ b₂, J (a₁ + b₁) (a₂ + b₂) = J a₁ a₂ + J b₁ b₂ := fun a₁ b₁ a₂ b₂ => by
    simp only [J, show joinTwoBlocks C (a₁ + b₁) (a₂ + b₂) = joinTwoBlocks C a₁ a₂ + joinTwoBlocks C b₁ b₂ from ArtinAllFieldsProofs.BlockJoinCoordinates.blockJoin_add C a₁ b₁ a₂ b₂]
    rw [← map_add, ← ArtinAllFieldsProofs.BlockJoinCoordinates.coord_add, Prod.mk_add_mk, add_zero]
  have hJsub : ∀ a₁ b₁ a₂ b₂, J (a₁ - b₁) (a₂ - b₂) = J a₁ a₂ - J b₁ b₂ := fun a₁ b₁ a₂ b₂ => by
    have := hJadd (a₁ - b₁) b₁ (a₂ - b₂) b₂
    rw [sub_add_cancel, sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have KA : ∀ x : MatrixVectorAlgebra n (Kap 𝔶), IsUnit x → ∀ a₁ a₂, twoBlockCoordMap C (coord (adL x (joinTwoBlocks C a₁ a₂, (0 : Kap 𝔶)))) =
      J (intervalBlock C.c C.k x * a₁ * Ring.inverse (intervalBlock C.c C.k x)) (intervalBlock C.c' C.k' x * a₂ * Ring.inverse (intervalBlock C.c' C.k' x)) := by
    intro x hx a₁ a₂
    show twoBlockCoordMap C (coord (x * joinTwoBlocks C a₁ a₂ * Ring.inverse x, (0 : Kap 𝔶))) = _
    rw [qB_coord_eq_iff_intervalBlock]
    refine ⟨?_, ?_⟩
    · show ArtinAllFieldsProofs.BlockJoinCoordinates.blk C.c C.k (x * ArtinAllFieldsProofs.BlockJoinCoordinates.jn C a₁ a₂ * Ring.inverse x) = _
      rw [ArtinAllFieldsProofs.BlockJoinCoordinates.blk_mul hck, ArtinAllFieldsProofs.BlockJoinCoordinates.blk_mul hck, ArtinAllFieldsProofs.BlockJoinCoordinates.blk_jn₁, ArtinAllFieldsProofs.BlockJoinCoordinates.blk_inv hck hx]
      rfl
    · show ArtinAllFieldsProofs.BlockJoinCoordinates.blk C.c' C.k' (x * ArtinAllFieldsProofs.BlockJoinCoordinates.jn C a₁ a₂ * Ring.inverse x) = _
      rw [ArtinAllFieldsProofs.BlockJoinCoordinates.blk_mul hck', ArtinAllFieldsProofs.BlockJoinCoordinates.blk_mul hck', ArtinAllFieldsProofs.BlockJoinCoordinates.blk_jn₂, ArtinAllFieldsProofs.BlockJoinCoordinates.blk_inv hck' hx,
        zero_smul, add_zero]
      rfl
  obtain ⟨-, -, -, -, hqe, -⟩ := seq_exact C (k := Kap 𝔶) Xr
  have hact : ∀ g a₁ a₂, ρ₂.lin g (J a₁ a₂) = J (intervalBlock C.c C.k (Xr g) * a₁ * Ring.inverse (intervalBlock C.c C.k (Xr g)))
      (intervalBlock C.c' C.k' (Xr g) * a₂ * Ring.inverse (intervalBlock C.c' C.k' (Xr g))) := by
    intro g a₁ a₂
    show (adjointBlockRep C Xr).lin g (twoBlockCoordMap C _) = _
    rw [← hqe, ArtinAllFieldsProofs.BlockJoinCoordinates.coordRep_lin_coord]
    exact KA _ (isUnit_rep Xr g) a₁ a₂
  have hmul : ∀ g g', hTwo C d₁ d₂ (g * g') = hTwo C d₁ d₂ g + ρ₂.lin g (hTwo C d₁ d₂ g') := by
    intro g g'
    rw [hH, hH, hH, hact, ← hJadd, ← F₁.1, ← F₂.1]
  have hunrS : ∀ g ∈ inertiaOff D.K.G S.set, hTwo C d₁ d₂ g = 0 := by
    intro g hg
    rw [hH, F₁.2.1 g hg, F₂.2.1 g hg]
    have e := hJsub 0 0 0 0
    rwa [sub_self, sub_self, sub_self] at e
  have hcont : IsCont B₀ (hTwo C d₁ d₂) := by
    refine IsCont.pi fun b => ?_
    rcases b with ⟨⟨i, l⟩, hil⟩ | ⟨j, hj⟩
    · show IsCont B₀ fun g => twoBlockCoordMap C (coord (joinTwoBlocks C (c₁ g) (c₂ g), (0 : Kap 𝔶))) (.inl ⟨(i, l), hil⟩)
      simp only [twoBlockCoordMap, coord, joinTwoBlocks, LinearMap.coe_mk, AddHom.coe_mk, MatrixVectorAlgebra.mk_y, Matrix.of_apply, ite_self, sub_zero]
      by_cases h1 : InCutBlock C i ∧ InCutBlock C l
      · simp only [h1, and_self, if_true]; exact F₁.2.2.1.1 _ _
      · by_cases h2 : ¬ InCutBlock C i ∧ ¬ InCutBlock C l
        · simp only [h1, h2, if_false, if_true]; exact F₂.2.2.1.1 _ _
        · simp only [h1, h2, if_false]; exact IsCont.const 0
    · show IsCont B₀ fun g => twoBlockCoordMap C (coord (joinTwoBlocks C (c₁ g) (c₂ g), (0 : Kap 𝔶))) (.inr ⟨j, hj⟩)
      simp only [twoBlockCoordMap, coord, joinTwoBlocks, LinearMap.coe_mk, AddHom.coe_mk, MatrixVectorAlgebra.mk_u]
      by_cases h1 : j.1 = C.edge
      · simp only [h1, if_true]; exact IsCont.const 0
      · simp only [h1, if_false]
        by_cases h2 : InCutBlock C j.castSucc
        · simp only [h2, if_true]
          by_cases h3 : j.1 - C.c < C.k
          · simp only [h3, dif_pos]; exact F₁.2.2.1.2 _
          · simp only [h3, dif_neg, not_false_eq_true]; exact IsCont.const 0
        · simp only [h2, if_false]
          by_cases h3 : j.1 - C.c' < C.k'
          · simp only [h3, dif_pos]; exact F₂.2.2.1.2 _
          · simp only [h3, dif_neg, not_false_eq_true]; exact IsCont.const 0
  have hcoc : hTwo C d₁ d₂ ∈ ArtinSoluble.MatRep.cocycles B₀ ρ₂ T.set :=
    ⟨hmul, hcont, fun g ⟨w, hw, hg⟩ => hunrS g ⟨w, fun hwS => hw (hST hwS), hg⟩⟩
  refine ⟨hcoc, ?_⟩
  have hlocZ : ∀ i, ArtinSoluble.Tate.loc (v i) (hTwo C d₁ d₂) ∈ ρ₂.localOneCocycles B₀ (v i) := fun i =>
    hcoc.transport (ArtinSoluble.Tate.toK) (continuous_inclusion fun _ h => h.2) (fun _ h => h.elim) LinearMap.id fun _ _ => rfl
  have hρrep := (isRep_adjoint_reps h C hs T hST).1
  have hcl : ∀ w : Place p, ArtinSoluble.MatRep.Cont B₀ (ρ.loc w) := fun w i j =>
    (hρrep.cont i j).comp (continuous_inclusion fun _ h => h.2)
  have hcocI : IsContCocycle B₀ ρ₂.lin (inertiaOff D.K.G T.set) (hTwo C d₁ d₂) := hcoc
  have hloc : ∀ i, ∃ x : ρ.localOneCocycles B₀ (v i), (v i ∈ pPlaces p → x.1 ∈ ρ.localOneCoboundaries (v i)) ∧
      (∀ g, x.1 g (.inr (.inr ())) = 0) ∧
      (v i ∉ S → ∀ g : ArtinSoluble.Tate.Loc D.K.G (v i), (g : 𝔾 p) ∈ (v i).I → x.1 g = 0) ∧
      ArtinSoluble.Tate.loc (v i) (hTwo C d₁ d₂) = fun g => twoBlockCoordMap C (x.1 g) := by
    intro i
    by_cases hiS : v i ∈ S
    · by_cases hw : v i ∈ pPlaces p
      ·
        have hPw : Gal.Wild (D.K.prime (v i)) := by
          show (D.K.prime (v i)).place ∈ pPlaces p
          rw [← D.K.mover_smul (v i)]; exact Place.smul_mem_pPlaces.2 hw
        obtain ⟨b₁, hb₁⟩ := F₁.2.2.2 ⟨D.K.prime (v i), hPw⟩
        obtain ⟨b₂, hb₂⟩ := F₂.2.2.2 ⟨D.K.prime (v i), hPw⟩
        have hz : ∀ d : D.K.G, d • (D.K.prime (v i)).place = (D.K.prime (v i)).place →
            hTwo C d₁ d₂ d = ρ₂.lin d (J b₁ b₂) - J b₁ b₂ := fun d hd => by
          have hdD : d ∈ Dec (D.K.prime (v i)) := Subgroup.mem_subgroupOf.2 (Place.mem_D.2 hd)
          rw [hH, show d = ((⟨d, hdD⟩ : Dec (D.K.prime (v i))) : D.K.G) from rfl, hb₁, hb₂, hJsub, hact]
        let m : D.K.G := ⟨D.K.mover (v i), D.K.mover_mem (v i)⟩
        have hmw : m⁻¹ • (D.K.prime (v i)).place = v i := by
          rw [← D.K.mover_smul (v i)]; exact inv_smul_smul m (v i)
        have hB : ArtinSoluble.Tate.loc (v i) (hTwo C d₁ d₂) ∈ ρ₂.localOneCoboundaries (v i) :=
          ⟨ρ₂.lin m⁻¹ (J b₁ b₂) - hTwo C d₁ d₂ m⁻¹, funext fun g => by
            rw [ArtinSoluble.cobd_apply]
            exact (ArtinSoluble.IsContCocycle.trivial_smul hcocI hz m⁻¹ (ArtinSoluble.Tate.toK g)
              (by rw [hmw]; exact Place.mem_D.1 g.2.1)).symm⟩
        obtain ⟨x, ⟨mm, rfl⟩, hxe⟩ := ArtinAllFieldsProofs.BlockJoinCoordinates.loc_lift_cob C Xr (v i) hB
        refine ⟨⟨ArtinSoluble.cobd (ρ.loc (v i)).lin mm, ?_⟩, fun _ => ⟨mm, rfl⟩, fun g => ?_, fun h' => (h' hiS).elim, hxe⟩
        · exact ArtinSoluble.IsContCocycle.cobd ((ArtinAllFieldsProofs.BlockJoinCoordinates.isCont_lin _ (hcl (v i)) mm)) (fun _ h' => h'.elim)
        · show (adjointTwistRep Xr).lin (ArtinSoluble.Tate.toK g) mm (.inr (.inr ())) - mm (.inr (.inr ())) = 0
          rw [ArtinAllFieldsProofs.BlockJoinCoordinates.coordRep_lin_twistCoord, sub_self]
      ·
        obtain ⟨j, hj⟩ := ArtinAllFieldsProofs.BlockJoinCoordinates.exists_tame_conj_place h hs hSl.1 hiS hw
        obtain ⟨x, hx0, -, hxe⟩ := ArtinAllFieldsProofs.BlockJoinCoordinates.loc_lift_sect C Xr (v i) j hj ⟨_, hlocZ i⟩
        exact ⟨x, fun h' => (hw h').elim, hx0, fun h' => (h' hiS).elim, hxe⟩
    ·
      have hwp : v i ∉ pPlaces p := fun h' => hiS (S.isLevel.pPlaces_subset h')
      obtain ⟨φ, hφ⟩ := Place.exists_isFrob D.K.K (v i)
      let φL : ArtinSoluble.Tate.Loc D.K.G (v i) := ⟨φ, hφ.mem_D, hφ.1⟩
      obtain ⟨ν, hνI, hνφ⟩ := Place.exists_unramChar D.K.K (v i)
      let I : Set (ArtinSoluble.Tate.Loc D.K.G (v i)) := {g | (g : 𝔾 p) ∈ (v i).I}
      have hD : ∀ H : Subgroup (ArtinSoluble.Tate.Loc D.K.G (v i)), IsClosed (H : Set (ArtinSoluble.Tate.Loc D.K.G (v i))) → (∀ g ∈ I, g ∈ H) → φL ∈ H →
          ∀ g, g ∈ H := by
        intro H hHc hHI hHφ g
        have hcl' : IsClosed ((((v i).D ⊓ D.K.G : Subgroup (𝔾 p))) : Set (𝔾 p)) :=
          (Place.isClosed_D (v i)).inter (OpenSubgroup.isClosed D.K.K)
        have hHc' : IsClosed ((H.map ((v i).D ⊓ D.K.G).subtype : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
          rw [Subgroup.coe_map]; exact hcl'.isClosedEmbedding_subtypeVal.isClosedMap (H : Set (ArtinSoluble.Tate.Loc D.K.G (v i))) hHc
        obtain ⟨g', hg', e⟩ := hφ.D_le hHc' (fun a ha => ⟨⟨a, (v i).I_le_D ha.1, ha.2⟩, hHI _ ha.1, rfl⟩)
          ⟨φL, hHφ, rfl⟩ ⟨g.2.1, g.2.2⟩
        rw [show g = g' from Subtype.ext e.symm]; exact hg'
      have hpk : ((p : ℕ) : Kap 𝔶) = 0 := by
        have hmem : algebraMap O (𝒰 O D.K n) (p : O) ∈ 𝔶 := hcore _ (Cond.Eqn.modp (p : O) trivial
          ((IsLocalRing.mem_maximalIdeal _).1 (IsScal.p_mem (p := p) (O := O))))
        rw [map_natCast] at hmem
        rw [← map_natCast (toKap 𝔶) p, ArtinAllFieldsProofs.BlockJoinCoordinates.toKap_eq, Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
      have hIρ : ∀ g ∈ I, (ρ.loc (v i)) g = 1 := fun g hg => by
        show adMat (Xr (ArtinSoluble.Tate.toK g)) = 1
        rw [xRep_unr h hs (v i) hiS _ (show ((ArtinSoluble.Tate.toK g : D.K.G) : 𝔾 p) ∈ (v i).I from hg), adMat_one]
      obtain ⟨x, hxc, hxI, hxφ⟩ := ArtinAllFieldsProofs.BlockJoinCoordinates.exists_unr_cocycle (A₀ := B₀) hpk (ρ.loc (v i)) (hcl (v i)) I φL hD hIρ
        ν.toMonoidHom ν.continuous hνI (hνφ φL hφ)
        (coord (joinTwoBlocks C (c₁ (ArtinSoluble.Tate.toK φL)) (c₂ (ArtinSoluble.Tate.toK φL)), (0 : Kap 𝔶)))
      have htw : ∀ g, x g (.inr (.inr ())) = 0 := by
        have a := ArtinSoluble.IsContCocycle.map hxc (π' := Representation.trivial (Kap 𝔶) (ArtinSoluble.Tate.Loc D.K.G (v i)) (Kap 𝔶))
          (LinearMap.proj (R := B₀) (φ := fun _ : EntryCentralTwistIndex n => Kap 𝔶) (.inr (.inr ())))
          (fun g v' => by
            show (adjointTwistRep Xr).lin (ArtinSoluble.Tate.toK g) v' (.inr (.inr ())) = v' (.inr (.inr ()))
            exact ArtinAllFieldsProofs.BlockJoinCoordinates.coordRep_lin_twistCoord _ _ _)
        exact ArtinAllFieldsProofs.BlockJoinCoordinates.cocycle_eq_zero a I φL hD (fun g hg => by simp [hxI g hg]) (by simp [hxφ, coord])
      refine ⟨⟨x, hxc⟩, fun h' => (hwp h').elim, htw, fun _ g hg => hxI g hg, ?_⟩
      have hq : IsContCocycle B₀ (ρ₂.loc (v i)).lin ∅ fun g => twoBlockCoordMap C (x g) :=
        ArtinSoluble.IsContCocycle.map hxc ((twoBlockCoordMap C).restrictScalars B₀) fun g v' => hqe (ArtinSoluble.Tate.toK g) v'
      have hdiff : IsContCocycle B₀ (ρ₂.loc (v i)).lin ∅ fun g => ArtinSoluble.Tate.loc (v i) (hTwo C d₁ d₂) g - twoBlockCoordMap C (x g) :=
        sub_mem (hlocZ i) hq
      funext g
      rw [← sub_eq_zero]
      refine ArtinAllFieldsProofs.BlockJoinCoordinates.cocycle_eq_zero hdiff I φL hD (fun g hg => ?_) ?_ g
      · show hTwo C d₁ d₂ (ArtinSoluble.Tate.toK g) - twoBlockCoordMap C (x g) = 0
        rw [hunrS _ ⟨v i, hiS, (show ((ArtinSoluble.Tate.toK g : D.K.G) : 𝔾 p) ∈ (v i).I from hg)⟩, hxI g hg, map_zero, sub_zero]
      · show hTwo C d₁ d₂ (ArtinSoluble.Tate.toK φL) - twoBlockCoordMap C (x φL) = 0
        rw [hxφ]; exact sub_eq_zero.2 rfl
  choose x hx using hloc
  refine ⟨fun i => ⟨ArtinSoluble.Tate.loc (v i) (hTwo C d₁ d₂), hlocZ i⟩,
    ⟨x, fun i => ⟨(hx i).1, fun _ g => (hx i).2.1 g, (hx i).2.2.1⟩, fun i => (hx i).2.2.2⟩, fun i => rfl⟩

end ArtinAllFieldsProofs.BlockSelmerTransfer
