import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingOverField.DerivationCocycles
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.GaloisRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.SelmerLifting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}

theorem sols_le_far (h : IsBase A 𝔶) : ∀ᶠ S in far A, sols O n S ≤ 𝔶 := by
  obtain ⟨⟨S₀, hS₀⟩, h₀⟩ := h.level
  filter_upwards [far_ge hS₀] with S l
  exact (sols_anti l).trans ((le_sup_left.trans le_sup_left : sols O n S₀ ≤ core O n D S₀).trans h₀)

theorem exists_level_reps (S : D.K.Lev) (X : Finset D.K.Prime) :
    ∃ T : D.K.Lev, S ≤ T ∧ T.primes = S.primes ∪ X ∧
      ∃ (σ : Type) (_ : Fintype σ) (v : σ → Place p), IsReps D.K.G T.set v := by
  classical
  obtain ⟨T, hST, hmem, hnew⟩ := BaseChange₃.AuxiliaryPrimeTowers.exists_addAll S (fun v : (X : Set D.K.Prime) => v.1.place)
  refine ⟨T, hST, ?_, ?_⟩
  · ext v
    rw [Finset.mem_union, T.mem_primes, S.mem_primes]
    constructor
    · intro hv
      by_cases hs : v.place ∈ S
      · exact Or.inl hs
      · right
        obtain ⟨i, g, hg, e⟩ := hnew _ hv hs
        have hvi : v = i.1 := by
          rw [← D.K.prime_place v, ← D.K.prime_place i.1]
          exact Quotient.sound ⟨⟨g, hg⟩, e⟩
        exact hvi ▸ i.2
    · rintro (hs | hx)
      · exact hST hs
      · exact hmem ⟨v, hx⟩
  · obtain ⟨m, v, hv⟩ := IsPrimeSet.exists_reps (K := D.K.K) T.isLevel.toIsPrimeSet
    exact ⟨Fin m, inferInstance, v, hv⟩

theorem isCNL_quotient_of_sols_le₂ [𝔶.IsPrime] {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) : CA.IsCNL (𝒰 O D.K n ⧸ 𝔶) := by
  have := Ideal.Quotient.nontrivial_iff.2 (‹𝔶.IsPrime›.ne_top)
  exact isCNL_of_surjective_of_nontrivial (factor hs) (factor_surjective hs)

theorem totallyComplex_K : TotallyComplex D.K.G := fun g hg => D.E.complex g (D.K.le hg)

theorem isRep_adjoint_reps (h : IsBase A 𝔶) [𝔶.IsPrime] (C : Cut n) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) (T : D.K.Lev) (hST : S ≤ T) :
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶) := adjointTwistRep (xRep h hs)
    let ρ₁ : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶) := rhoH C (xRep h hs)
    let ρ₂ : ArtinSoluble.MatRep D.K.G (IxB C) (Kap 𝔶) := adjointBlockRep C (xRep h hs)
    ArtinSoluble.MatRep.IsRep (K := D.K.G) B₀ ρ T.set ∧ ArtinSoluble.MatRep.IsRep (K := D.K.G) B₀ ρ₁ T.set ∧
      ArtinSoluble.MatRep.IsRep (K := D.K.G) B₀ ρ₂ T.set := by
  intro B₀ ρ ρ₁ ρ₂
  have : CA.IsCNL (𝒰 O D.K n ⧸ 𝔶) := isCNL_quotient_of_sols_le₂ hs
  have : IsLocalRing (𝒰 O D.K n ⧸ 𝔶) := CA.IsCNL.isLocalRing
  have : IsLocalHom (mkₐ O 𝔶) :=
    ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔶) mk_surjective).map_nonunit⟩
  have hsol : IsSol S ((uS O D.K n).map (mkₐ O 𝔶)) :=
    (sols_le_ker (mkₐ O 𝔶)).1 fun r hr => (RingHom.mem_ker).2 (by
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hs hr))
  have hX : ∀ g ∈ inertiaOff D.K.G T.set, xRep h hs g = 1 := by
    rintro g ⟨w, hw, hg⟩
    have hwS : w ∉ S := fun m => hw (hST m)
    have key : ∀ g' : D.K.G, (g' : 𝔾 p) ∈ w.I → (xk 𝔶).x g' = 1 := fun g' hg' => by
      have h1 := hsol.unr g' ⟨w, hwS, hg'⟩
      rw [Sol.map_x] at h1
      calc (xk 𝔶).x g' = El.map (toK 𝔶) (El.map (mkₐ O 𝔶) ((uS O D.K n).x g')) := rfl
        _ = 1 := by rw [h1]; exact El.map_one (toK 𝔶).toRingHom
    have h1 := key g hg
    have h2 := key g⁻¹ (by simpa using w.I.inv_mem hg)
    show MatrixVectorAlgebra.mk ((xk 𝔶).x g).y (fun j => ((xk 𝔶).x g).e j * tail j ((xk 𝔶).x g⁻¹).y) = 1
    rw [h1, h2]
    apply MatrixVectorAlgebra.ext
    · simp [MatrixVectorAlgebra.mk]; rfl
    · intro j
      simp [MatrixVectorAlgebra.mk]; rfl
  have hp : ((p : ℕ) : B₀) ∈ maximalIdeal B₀ := fun u => IsScal.p_mem (O := O) (by
    simpa only [map_natCast] using
      (IsUnit.of_map (mkₐ O 𝔶) ((p : ℕ) : 𝒰 O D.K n) (by rwa [map_natCast])).map (Ser.const O))
  have hxc : IsCont B₀ (fun g : D.K.G => xRep h hs g) := by
    have cy : ∀ i l, IsCont B₀ fun g : D.K.G => (((uS O D.K n).map (mkₐ O 𝔶)).x g).y i l := fun i l =>
      ((hsol.rep.cont (.y i l)).add (IsCont.const ((1 : Mat n B₀) i l))).congr fun g => by simp [ElementCoordinate.val]
    have ce : ∀ j, IsCont B₀ fun g : D.K.G => (((uS O D.K n).map (mkₐ O 𝔶)).x g).e j := fun j =>
      (hsol.rep.cont (.e j)).congr fun g => rfl
    refine isCont_iff_components.2 ⟨fun i l => ((cy i l).algebraMap (Kap 𝔶)).congr fun g => rfl, fun j => ?_⟩
    exact (((ce j).algebraMap (Kap 𝔶)).mul
      (IsCont.prod _ fun i _ => ((cy i i).algebraMap (Kap 𝔶)).comp continuous_inv)).congr fun g => rfl
  have hinv : ∀ g, Ring.inverse (xRep h hs g) = xRep h hs g⁻¹ := fun g =>
    Ring.inverse_unit ⟨xRep h hs g, xRep h hs g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩
  have hc : ∀ c : MatrixVectorAlgebra n (Kap 𝔶), IsCont B₀ fun g : D.K.G => xRep h hs g * c * Ring.inverse (xRep h hs g) := fun c =>
    ((hxc.mul (IsCont.const c)).mul (hxc.comp continuous_inv)).congr fun g => by rw [hinv]
  refine ⟨⟨hp, ?_, fun g hg => ?_⟩, ⟨hp, ?_, fun g hg => ?_⟩, ⟨hp, ?_, fun g hg => ?_⟩⟩
  · intro a b
    rcases a with il | j | u
    · exact (isCont_iff_components.1 (hc (basisV b).1)).1 il.1 il.2
    · exact (isCont_iff_components.1 (hc (basisV b).1)).2 j
    · exact (IsCont.const (basisV (k := Kap 𝔶) b).2).congr fun g => rfl
  · show adMat (xRep h hs g) = 1; rw [hX g hg]; exact adMat_one
  · intro a b
    rcases a with il | u | u
    · exact (isCont_iff_components.1 (hc (basisH C b).1)).1 il.1.1 il.1.2
    · exact (isCont_iff_components.1 (hc (basisH C b).1)).2 (edgeIndex C)
    · exact (IsCont.const (basisH (k := Kap 𝔶) C b).2).congr fun g => rfl
  · show hMat C (xRep h hs g) = 1; rw [hX g hg]; exact hMat_one C
  · intro a b
    rcases a with il | j
    · exact ((isCont_iff_components.1 (hc (basisB C b).1)).1 il.1.1 il.1.2).sub
        (IsCont.const (if il.1.1 = il.1.2 ∧ ¬ InCutBlock C il.1.1 then (basisB (k := Kap 𝔶) C b).2 else 0))
    · exact (isCont_iff_components.1 (hc (basisB C b).1)).2 j.1
  · show bMat C (xRep h hs g) = 1; rw [hX g hg]; exact bMat_one C

theorem xRep_unr (h : IsBase A 𝔶) [𝔶.IsPrime] {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) (w : Place p) (hw : w ∈ {w : Place p | w ∉ S})
    (g : D.K.G) (hg : (g : 𝔾 p) ∈ w.I) : xRep h hs g = 1 := by
  have : CA.IsCNL (𝒰 O D.K n ⧸ 𝔶) := isCNL_quotient_of_sols_le₂ hs
  have : IsLocalRing (𝒰 O D.K n ⧸ 𝔶) := CA.IsCNL.isLocalRing
  have : IsLocalHom (mkₐ O 𝔶) :=
    ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔶) mk_surjective).map_nonunit⟩
  have hsol : IsSol S ((uS O D.K n).map (mkₐ O 𝔶)) :=
    (sols_le_ker (mkₐ O 𝔶)).1 fun r hr => (RingHom.mem_ker).2 (by
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hs hr))
  have key : ∀ g' : D.K.G, (g' : 𝔾 p) ∈ w.I → (xk 𝔶).x g' = 1 := fun g' hg' => by
    have h1 := hsol.unr g' ⟨w, hw, hg'⟩
    rw [Sol.map_x] at h1
    calc (xk 𝔶).x g' = El.map (toK 𝔶) (El.map (mkₐ O 𝔶) ((uS O D.K n).x g')) := rfl
      _ = 1 := by rw [h1]; exact El.map_one (toK 𝔶).toRingHom
  have h1 := key g hg
  have h2 := key g⁻¹ (by simpa using w.I.inv_mem hg)
  show MatrixVectorAlgebra.mk ((xk 𝔶).x g).y (fun j => ((xk 𝔶).x g).e j * tail j ((xk 𝔶).x g⁻¹).y) = 1
  rw [h1, h2]
  apply MatrixVectorAlgebra.ext
  · simp [MatrixVectorAlgebra.mk]; rfl
  · intro j
    simp [MatrixVectorAlgebra.mk]; rfl

theorem coboundary_mem_selmerLocalCondition (h : IsBase A 𝔶) [𝔶.IsPrime] {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) {σ : Type} (v : σ → Place p)
    (W Z : Set (Place p)) :
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶) := adjointTwistRep (xRep h hs)
    ∀ x : ∀ i, ArtinSoluble.MatRep.localOneCocycles B₀ ρ (v i), (∀ i, (x i).1 ∈ ArtinSoluble.MatRep.localOneCoboundaries ρ (v i)) →
      x ∈ selmerLocalCondition (K := D.K.G) (A₀ := B₀) v ρ W Z {w | w ∉ S} := by
  intro B₀ ρ x hx i
  refine ⟨fun _ => hx i, fun _ g => ?_, fun hi g hg => ?_⟩
  · obtain ⟨m, hm⟩ := hx i
    rw [← hm]
    simp only [ArtinSoluble.cobd_apply, ArtinSoluble.MatRep.lin_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [ρ, adjointTwistRep, adMat, coord, adL, basisV, ArtinSoluble.MatRep.loc]
  · obtain ⟨m, hm⟩ := hx i
    rw [← hm]
    funext a
    simp only [ArtinSoluble.cobd_apply, ArtinSoluble.MatRep.lin_apply, ArtinSoluble.MatRep.loc, ArtinSoluble.MatRep.res, ArtinSoluble.MatRep.pull_apply]
    rw [show ρ (Subgroup.inclusion inf_le_right g) = 1 by
      show adMat (xRep h hs _) = 1; rw [xRep_unr h hs (v i) hi _ hg]; exact adMat_one]
    simp

theorem lift_of_dual_fld {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
    {A₀ κ ι ι₁ ι₂ : Type} [CommRing A₀] [CA.IsCNL A₀] [Field κ] [Algebra A₀ κ] [Fintype ι] [DecidableEq ι] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (hK : TotallyComplex D.K.G) (hS : IsLevel D.K.G S) (hv : IsReps D.K.G S v)
    {ρ : ArtinSoluble.MatRep D.K.G ι κ} {ρ₁ : ArtinSoluble.MatRep D.K.G ι₁ κ} {ρ₂ : ArtinSoluble.MatRep D.K.G ι₂ κ}
    (hρ : ArtinSoluble.MatRep.IsRep A₀ ρ S) (hρ₁ : ArtinSoluble.MatRep.IsRep A₀ ρ₁ S) (hρ₂ : ArtinSoluble.MatRep.IsRep A₀ ρ₂ S)
    (j : (ι₁ → κ) →ₗ[κ] (ι → κ)) (q : (ι → κ) →ₗ[κ] (ι₂ → κ)) (hj : Function.Injective j) (hq : Function.Surjective q)
    (hex : LinearMap.range j = LinearMap.ker q)
    (hje : ∀ g x, j (ρ₁.lin g x) = ρ.lin g (j x)) (hqe : ∀ g x, q (ρ.lin g x) = ρ₂.lin g (q x))
    (jt : (ι → κ) →ₗ[κ] (ι₁ → κ)) (hjt : ∀ x y, j x ⬝ᵥ y = x ⬝ᵥ jt y)
    (L : Submodule κ (∀ i, ArtinSoluble.MatRep.localOneCocycles A₀ ρ (v i))) (L₂ : Submodule κ (∀ i, ArtinSoluble.MatRep.localOneCocycles A₀ ρ₂ (v i)))
    (hL : ∀ x : ∀ i, ArtinSoluble.MatRep.localOneCocycles A₀ ρ (v i), (∀ i, (x i).1 ∈ ArtinSoluble.MatRep.localOneCoboundaries ρ (v i)) → x ∈ L)
    (hqL : ∀ x₂ : ∀ i, ArtinSoluble.MatRep.localOneCocycles A₀ ρ₂ (v i), x₂ ∈ L₂ ↔ ∃ x ∈ L, ∀ i, (x₂ i).1 = fun g => q ((x i).1 g))
    (hdual : ∀ y₁ ∈ ArtinSoluble.MatRep.cocycles A₀ (ArtinSoluble.MatRep.tate A₀ ρ₁) S,
      (∀ (x₁ : ∀ i, ArtinSoluble.MatRep.localOneCocycles A₀ ρ₁ (v i)), ∀ x ∈ L, (∀ i, (x i).1 = fun g => j ((x₁ i).1 g)) →
        ∑ i, ArtinSoluble.Tate.pair A₀ (x₁ i).1 (ArtinSoluble.Tate.loc (v i) y₁) = 0) →
      ∃ y ∈ ArtinSoluble.MatRep.cocycles A₀ (ArtinSoluble.MatRep.tate A₀ ρ) S, (∀ x ∈ L, ∑ i, ArtinSoluble.Tate.pair A₀ (x i).1 (ArtinSoluble.Tate.loc (v i) y) = 0) ∧
        (fun g => jt (y g) - y₁ g) ∈ LinearMap.range (ArtinSoluble.cobd (ArtinSoluble.MatRep.tate A₀ ρ₁).lin)) :
    ∀ h₂ ∈ ArtinSoluble.MatRep.cocycles A₀ ρ₂ S, (∃ x₂ ∈ L₂, ∀ i, (x₂ i).1 = ArtinSoluble.Tate.loc (v i) h₂) →
      ∃ h ∈ ArtinSoluble.MatRep.cocycles A₀ ρ S, (∃ x ∈ L, ∀ i, (x i).1 = ArtinSoluble.Tate.loc (v i) h) ∧
        (fun g => q (h g) - h₂ g) ∈ LinearMap.range (ArtinSoluble.cobd ρ₂.lin) :=
  lift_of_dual (K := D.K.K) hK hS hv hρ hρ₁ hρ₂ j q hj hq hex hje hqe jt hjt L L₂ hL hqL hdual

end ArtinAllFieldsProofs.TwoBlockLinking
