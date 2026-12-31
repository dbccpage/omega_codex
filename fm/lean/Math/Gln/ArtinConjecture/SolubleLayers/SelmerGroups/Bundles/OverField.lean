import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.DimensionCount
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers

namespace ArtinSoluble.Bundle

open Matrix Lines MatRep Module

variable {p : ℕ} [Fact p.Prime] {ι σ ν A κ R : Type} [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype σ] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Field κ] [Algebra A κ] [CommRing R] [Algebra A R] {K : LimitField p} {ρ : MatRep K.toSubgroup ν κ} {E : ImagQuad p}
  {S Z Z₁ : Set (Place p)} {Q : ι → Marked p} {ℓ : ι → ν → κ} {h : K.toSubgroup → ν → κ}

theorem image_eq {ρ : MatRep K.toSubgroup ν R} {ℓ M} (hL : ρ.Lined A E S Z Q ℓ) (hM : ρ.IsGalMat A S Z Q ℓ 0 0 M) :
    ρ.lineSpace A S Z Q ℓ = M.image := by
  obtain ⟨c, h1, h2, h3, -⟩ := hL.exists_cocycleMap hM
  apply le_antisymm
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨x, v, hx, rfl⟩ := h3 k hk
    exact ⟨x, hx, by rw [map_add, hL.sf_coboundary_eq_zero, add_zero, h1 x hx]; rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨c x, h2 x hx, h1 x hx⟩

theorem lineSpace_anti {ρ : MatRep K.toSubgroup ν R} {ℓ} (h : Z₁ ⊆ Z) : ρ.lineSpace A S Z Q ℓ ≤ ρ.lineSpace A S Z₁ Q ℓ :=
  Submodule.map_mono fun _ a => ⟨a.1, fun z hz => a.2 z (h hz)⟩

theorem point_inj (hL : ρ.Lined A E S Z Q ℓ) (hk : ρ.Detects A S Q ℓ) (hh : h ∈ ρ.cocycles A (S ∪ primes K Q))
    (h0 : sf K Q ℓ h = 0) : h ∈ LinearMap.range (cobd ρ.lin) :=
  mem_range_iff.2 (hk h (mem_cocycles_of_s hL hh fun i => congrFun h0 (.inl i)) fun i => congrFun h0 (.inr i))

theorem finiteDimensional_selmerCocycles (hL : ρ.Lined A E S Z Q ℓ) (Z₁) : FiniteDimensional κ (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁) :=
  finiteDim hL.bal.le (level hL.bal.level Q) (hL.rep.mono Set.subset_union_left) inf_le_left

theorem finrank_selmer_add_finrank_coboundaries (hL : ρ.Lined A E S Z Q ℓ) (Z₁) : finrank κ (ρ.SelmerClasses A (S ∪ primes K Q) Z₁) +
    finrank κ (LinearMap.range (cobd ρ.lin)) = finrank κ (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁) := by
  have := finiteDimensional_selmerCocycles hL Z₁
  rw [← rank_nullity (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁) (LinearMap.range (cobd ρ.lin)).mkQ, Submodule.ker_mkQ,
    inf_eq_right.2 ((hL.rep.mono Set.subset_union_left).range_cobd_le Z₁)]; rfl

theorem finrank_lineSpace (hL : ρ.Lined A E S Z Q ℓ)
    (hk : ∀ h ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁, sf K Q ℓ h = 0 → h ∈ LinearMap.range (cobd ρ.lin)) :
    finrank κ (ρ.lineSpace A S Z₁ Q ℓ) = finrank κ (ρ.SelmerClasses A (S ∪ primes K Q) Z₁) := by
  have := finiteDimensional_selmerCocycles hL Z₁
  have a := rank_nullity (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁) (sf K Q ℓ)
  have b : ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁ ⊓ LinearMap.ker (sf K Q ℓ) = LinearMap.range (cobd ρ.lin) :=
    le_antisymm (fun h hh => hk h hh.1 hh.2) (le_inf ((hL.rep.mono Set.subset_union_left).range_cobd_le Z₁)
      (by rintro _ ⟨x, rfl⟩; exact hL.sf_coboundary_eq_zero x))
  rw [b, ← finrank_selmer_add_finrank_coboundaries hL] at a
  exact Nat.add_right_cancel a

theorem finrank_local (hρ : ρ.IsRep A S) {v : Place p} (h1 : localInv ρ.lin v = ⊥) (h2 : localInv (ρ.tate A).lin v = ⊥) :
    let r := (ρ.res (inf_le_right : v.D ⊓ K.toSubgroup ≤ _)).lin
    FiniteDimensional κ (classes r (contCocycles A r ∅)) ∧
      finrank κ (classes r (contCocycles A r ∅)) = Dual.pDeg K v * Fintype.card ν := by
  intro r
  obtain ⟨m, n, D, u, u', P, hu, hn⟩ := hρ.exists_presents_local v
  obtain ⟨e : _ ≃ₗ[κ] contCocycles A r ∅⟩ := presents_equiv P
  have := e.finiteDimensional
  refine ⟨Module.Finite.map _ _, ?_⟩
  have a := rank_nullity (contCocycles A r ∅) (LinearMap.range (cobd r)).mkQ
  have hle : LinearMap.range (cobd r) ≤ contCocycles A r ∅ := by
    rintro _ ⟨x, rfl⟩; exact ((hρ.res _).cobd x).anti (Set.empty_subset _)
  rw [Submodule.ker_mkQ, inf_eq_right.2 hle, ← e.finrank_eq, LinearMap.finrank_range_of_inj (f := cobd r)
    ((injective_iff_map_eq_zero _).2 fun x hx => h1.le fun g hg => sub_eq_zero.1 (congrFun hx ⟨g, Place.mem_D.2 hg, g.2⟩))] at a
  have b : D.rank + _ = _ := D.mulVecLin.finrank_range_add_finrank_ker
  rw [← rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj (f := Dᵀ.mulVecLin) ((injective_iff_map_eq_zero _).2 fun x hx =>
    (hu κ).injOn hx (by simp) (Eq.trans (h2.le ((hu κ).mapsTo hx)) (by simp)))] at b
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at a b
  rw [add_mul] at hn
  change finrank κ (classes r (contCocycles A r ∅)) + _ = _ at a
  omega

variable (hL : ρ.Lined A E S Z Q ℓ) (hk : ρ.IsBundlePoint A S Q ℓ)
include hL hk

theorem point_L : finrank κ (ρ.lineSpace A S Z Q ℓ) = Fintype.card ι :=
  (finrank_lineSpace hL fun _ a => point_inj hL hk.detects a.1).trans (finrank_L hL hk)

theorem finrank_Y : finrank κ (ρ.SelmerClasses A (S ∪ primes K Q) ∅) = Fintype.card ι + K.toSubgroup.relIndex E.E * Fintype.card ν := by
  simpa using finrank_strict hL hk (Set.empty_subset _) (fun _ _ _ => id) (v := Empty.elim) ⟨nofun, nofun, nofun⟩

theorem point_Y : finrank κ (ρ.lineSpace A S ∅ Q ℓ) = Fintype.card ι + K.toSubgroup.relIndex E.E * Fintype.card ν :=
  (finrank_lineSpace hL fun _ a => point_inj hL hk.detects a.1).trans (finrank_Y hL hk)

theorem point_mat {M} (hM : ρ.IsGalMat A S Z Q ℓ 0 0 M) :
    (∀ v, M.B *ᵥ v = 0 → M.C *ᵥ v = 0 → v = 0) ∧ Function.Surjective M.B.mulVec := by
  obtain ⟨c, h1, h2, -, h4⟩ := hL.exists_cocycleMap hM
  have inj : ∀ v, M.B *ᵥ v = 0 → M.C *ᵥ v = 0 → v = 0 := fun v a b =>
    h4 (fun z hz => hk.reg z (hL.bal.upper hz).1) v a (point_inj hL hk.detects (h2 v a).1 ((h1 v a).trans b))
  refine ⟨inj, (LinearMap.range_eq_top (f := M.B.mulVecLin)).1 (Submodule.eq_top_of_finrank_eq ?_)⟩
  have a : finrank κ M.image + _ = _ := rank_nullity (LinearMap.ker M.B.mulVecLin) M.C.mulVecLin
  rw [← image_eq hL hM, point_L hL hk,
    show LinearMap.ker M.B.mulVecLin ⊓ LinearMap.ker M.C.mulVecLin = ⊥ from eq_bot_iff.2 fun v hv => inj v hv.1 hv.2] at a
  simpa [← a] using M.B.mulVecLin.finrank_range_add_finrank_ker

theorem point_onto (v : σ → Place p) (hv : ∀ j, v j ∈ S) (hinj : ∀ i j, ∀ g ∈ K, g • v i = v j → i = j)
    (c : ∀ j, ↥((v j).D ⊓ K) → ν → κ) (hc : ∀ j, c j ∈ (ρ.res inf_le_right).cocycleFam A ∅ κ) :
    ∃ h ∈ ρ.cocycles A (S ∪ primes K Q), ∀ j, ∃ x, ∀ g : ↥((v j).D ⊓ K), h ⟨g, g.2.2⟩ = c j g + (ρ ⟨g, g.2.2⟩ *ᵥ x - x) := by
  let r (j) := (ρ.res (inf_le_right : (v j).D ⊓ K.toSubgroup ≤ _)).lin
  let C (j) := classes (r j) (contCocycles A (r j) ∅)
  let loc := LinearMap.pi fun j => (LinearMap.range (cobd (r j))).mkQ ∘ₗ
    LinearMap.funLeft κ (ν → κ) fun g : ↥((v j).D ⊓ K) => (⟨g, g.2.2⟩ : K.toSubgroup)
  have hl := fun j => finrank_local hL.rep (hk.reg _ (hv j)) (hk.reg_tate _ (hv j))
  have : ∀ j, FiniteDimensional κ (C j) := fun j => (hl j).1
  have := finiteDimensional_selmerCocycles hL ∅
  have hR := isReps_iUnion (K := K.toSubgroup) hinj
  have key : (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) ∅).map loc = LinearMap.range (LinearMap.piMap fun j => (C j).subtype) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ((LinearMap.finrank_range_le _).trans ?_)
    · rintro _ ⟨h, hh, rfl⟩
      exact ⟨fun j => ⟨loc h j, _, IsContCocycle.transport hh.1 (π' := r j) (Subgroup.inclusion inf_le_right)
        (continuous_inclusion Set.inter_subset_right) (fun _ => False.elim) .id fun _ _ => rfl, rfl⟩, rfl⟩
    rw [finrank_pi_fintype, Finset.sum_congr rfl fun j _ => (hl j).2, ← Finset.sum_mul]
    have d1 := rank_nullity (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) ∅) loc
    have d2 := finrank_selmer_add_finrank_coboundaries hL ∅
    have d3 := finrank_selmer_add_finrank_coboundaries hL (⋃ j, (v j).prime K)
    have d4 := finrank_Y hL hk
    have d5 := finrank_strict hL hk (Set.iUnion_subset fun j => by rintro _ ⟨g, hg, rfl⟩; exact hL.bal.level.stable g hg _ (hv j))
      (isPrimeSet_iUnion _ v).stable hR
    have := finiteDimensional_selmerCocycles hL (⋃ j, (v j).prime K)
    have d6 : ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) ∅ ⊓ LinearMap.ker loc ≤ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) (⋃ j, (v j).prime K) :=
      fun h hh => ⟨hh.1.1, trivialOn_of_reps hR hh.1.1 fun j => by
        obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrFun (LinearMap.mem_ker.1 hh.2) j)
        exact ⟨x, fun g hg => (congrFun hx ⟨g, Place.mem_D.2 hg, g.2⟩).symm⟩⟩
    have := Submodule.finrank_mono d6
    omega
  obtain ⟨h, hh, e⟩ := key.ge ⟨fun j => ⟨_, c j, hc j, rfl⟩, rfl⟩
  refine ⟨h, hh.1, fun j => ?_⟩
  obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 (congrFun e j)
  exact ⟨x, fun g => sub_eq_iff_eq_add'.1 (congrFun hx g).symm⟩

theorem point_sup {Z' : Set (Place p)} (hZ' : IsBalanced E.star K S Z') :
    ρ.lineSpace A S Z Q ℓ ⊔ ρ.lineSpace A S Z' Q ℓ = ρ.lineSpace A S ∅ Q ℓ := by
  classical
  refine le_antisymm (sup_le (lineSpace_anti nofun) (lineSpace_anti nofun)) ?_
  rw [Submodule.eq_of_le_of_finrank_eq (lineSpace_anti hZ'.lower) ((point_L { hL with bal := hZ' } hk).trans
    (point_L { hL with bal := .tilde hZ'.le hZ'.level } hk).symm), E.star_Pbar_eq_P]
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨n, v, hv⟩ := hL.bal.level.toIsPrimeSet.exists_reps
  obtain ⟨k, k1, k2⟩ := point_onto hL hk v hv.mem hv.inj (fun j => if v j ∈ E.P then fun g => h ⟨g, g.2.2⟩ else 0) fun j => by
    split
    · exact IsContCocycle.transport hh.1 (Subgroup.inclusion inf_le_right)
        (continuous_inclusion Set.inter_subset_right) (fun _ => False.elim) .id fun _ _ => rfl
    · exact Submodule.zero_mem _
  have hP := (E.isPrimeSet_P hL.bal.le).stable
  have k3 := Submodule.sub_mem _ hh.1 k1
  refine Submodule.mem_sup.2 ⟨_, ⟨k, ⟨k1, fun z hz => ?_⟩, rfl⟩, _, ⟨h - k, ⟨k3, fun z hz => ?_⟩, rfl⟩, by simp⟩
  · obtain ⟨j, g, hg, rfl⟩ := hv.surj z (hL.bal.upper hz).1
    obtain ⟨x, hx⟩ := k2 j
    rw [if_neg fun a => (hL.bal.upper hz).2 (hP g hg _ a)] at hx
    exact ⟨_, IsContCocycle.trivial_smul k1 (fun d hd => (hx ⟨d, Place.mem_D.2 hd, d.2⟩).trans (zero_add _)) ⟨g, hg⟩⟩
  · obtain ⟨j, g, hg, rfl⟩ := hv.surj z (hL.bal.level.pPlaces_subset (E.P_subset hz))
    obtain ⟨x, hx⟩ := k2 j
    rw [if_pos ((hP.smul_mem_iff hg).1 hz)] at hx
    refine ⟨_, IsContCocycle.trivial_smul k3 (x := -x) (fun d hd => ?_) ⟨g, hg⟩⟩
    have : k d = h d + (ρ.lin d x - x) := hx ⟨d, Place.mem_D.2 hd, d.2⟩
    rw [Pi.sub_apply, this, map_neg]; abel

end ArtinSoluble.Bundle
