import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.FiniteOfProper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.GlobalSectionsFlatBaseChange
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_eq_zero_or_eq_one_of_isIdempotentElem_of_preconnectedSpace

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace ConnectedTrivialIdempotents

open TensorProduct

theorem eq_zero_or_eq_one_of_isIdempotentElem_of_isLocalRing {S : Type*} [CommRing S]
    [IsLocalRing S] (e : S) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
  · right
    have h1 : 1 - e = 0 := (hu.mul_right_eq_zero).mp h0
    exact (sub_eq_zero.mp h1).symm
  · left
    exact (hu.mul_left_eq_zero).mp h0

theorem isLocalRing_of_surjective_of_isNilpotent {S T : Type*} [CommRing S] [CommRing T]
    [IsLocalRing T] (θ : S →+* T) (hθ : Function.Surjective θ)
    (hker : ∀ x, θ x = 0 → IsNilpotent x) : IsLocalRing S := by
  haveI : Nontrivial S := θ.domain_nontrivial
  have key : ∀ a : S, IsUnit (θ a) → IsUnit a := by
    intro a ha
    obtain ⟨c, hc⟩ := ha.exists_left_inv
    obtain ⟨b, rfl⟩ := hθ c
    have hn : IsNilpotent (b * a - 1) := hker _ (by rw [map_sub, map_mul, map_one, hc, sub_self])
    have hu : IsUnit (b * a - 1 + 1) := hn.isUnit_add_one
    rw [sub_add_cancel] at hu
    exact isUnit_of_mul_isUnit_right hu
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (θ a) with h | h
  · exact Or.inl (key a h)
  · refine Or.inr (key _ ?_)
    rwa [map_sub, map_one]

theorem isLocalRing_of_isArtinianRing_of_forall_isIdempotentElem {R : Type*} [CommRing R]
    [IsArtinianRing R] [Nontrivial R] (hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsLocalRing R := by
  obtain ⟨p, hpmax⟩ := Ideal.exists_maximal R
  haveI : p.IsPrime := hpmax.isPrime
  obtain ⟨r, hrp, hridem, hrq⟩ := IsArtinianRing.exists_not_mem_forall_mem_of_ne p
  have hr1 : r = 1 := by
    rcases hR r hridem with h | h
    · exact absurd (h ▸ p.zero_mem : r ∈ p) hrp
    · exact h
  refine IsLocalRing.of_unique_max_ideal ⟨p, hpmax, fun q hq => ?_⟩
  by_contra hne
  have h1 : (1 : R) ∈ q := hr1 ▸ hrq q hq.isPrime hne
  exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)

theorem isLocalRing_tensorProduct_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] (R : Type u) [CommRing R] [Algebra k R]
    [Module.Finite k R] [Nontrivial R] (hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (K : Type u) [Field K] [Algebra k K] : IsLocalRing (K ⊗[k] R) := by
  haveI : IsArtinianRing R := IsArtinianRing.of_finite k R
  haveI : IsLocalRing R := isLocalRing_of_isArtinianRing_of_forall_isIdempotentElem hR
  set m : Ideal R := IsLocalRing.maximalIdeal R with hm
  have hmnil : IsNilpotent m := by
    have h := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h

  haveI : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  haveI : Module.Finite k (R ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k m).toLinearMap
      (Ideal.Quotient.mkₐ_surjective k m)
  have hbij : Function.Bijective (algebraMap k (R ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := R ⧸ m)
  let eκ : (R ⧸ m) ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m)) hbij).symm

  let θ : K ⊗[k] R →ₐ[K] K ⊗[k] (R ⧸ m) :=
    Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k m)
  let eT : K ⊗[k] (R ⧸ m) ≃ₐ[K] K :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eκ).trans
      (Algebra.TensorProduct.rid k K K)
  haveI : Nontrivial (K ⊗[k] (R ⧸ m)) := eT.symm.injective.nontrivial
  haveI : IsLocalRing (K ⊗[k] (R ⧸ m)) :=
    IsLocalRing.of_surjective' (eT.symm : K →+* K ⊗[k] (R ⧸ m)) eT.symm.surjective

  let g : R →ₗ[k] (R ⧸ m) := (Ideal.Quotient.mkₐ k m).toLinearMap
  let f : (m.restrictScalars k) →ₗ[k] R := (m.restrictScalars k).subtype
  have hg : Function.Surjective g := Ideal.Quotient.mkₐ_surjective k m
  have hfg : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp hx
      exact ⟨⟨x, hx'⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr y.2
  have hexact := lTensor_exact K hfg hg
  have hθ_eq : ∀ x, θ x = LinearMap.lTensor K g x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a r => simp [θ, g]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hθsurj : Function.Surjective θ := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective K hg y
    exact ⟨x, by rw [hθ_eq, hx]⟩
  have hker : ∀ x, θ x = 0 → IsNilpotent x := by
    intro x hx
    rw [hθ_eq] at hx
    obtain ⟨t, rfl⟩ := (hexact x).mp hx
    clear hx
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      have h1 : IsNilpotent ((1 : K) ⊗ₜ[k] (y : R)) := by
        obtain ⟨n, hn⟩ := hmnil
        refine ⟨n, ?_⟩
        have hy : (y : R) ^ n ∈ m ^ n := Ideal.pow_mem_pow y.2 n
        rw [hn] at hy
        have hy0 : (y : R) ^ n = 0 := by simpa using hy
        rw [Algebra.TensorProduct.tmul_pow, one_pow, hy0, TensorProduct.tmul_zero]
      have h2 : (a ⊗ₜ[k] (y : R) : K ⊗[k] R) = (a ⊗ₜ[k] (1 : R)) * ((1 : K) ⊗ₜ[k] (y : R)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp only [LinearMap.lTensor_tmul, f, Submodule.coe_subtype]
      rw [h2]
      exact (Commute.all _ _).isNilpotent_mul_left h1
    | add x y hx hy =>
      rw [map_add]
      exact (Commute.all _ _).isNilpotent_add hx hy
  exact isLocalRing_of_surjective_of_isNilpotent θ.toRingHom hθsurj hker

end ConnectedTrivialIdempotents

namespace ConnectedTrivialIdempotents

theorem germ_eq_zero_or_eq_one {X : Scheme.{u}} (e : Γ(X, ⊤)) (he : IsIdempotentElem e) (x : X) :
    X.presheaf.germ ⊤ x trivial e = 0 ∨ X.presheaf.germ ⊤ x trivial e = 1 :=
  eq_zero_or_eq_one_of_isIdempotentElem_of_isLocalRing _
    (he.map (X.presheaf.germ ⊤ x trivial).hom)

theorem mem_basicOpen_iff_germ_eq_one {X : Scheme.{u}} (e : Γ(X, ⊤)) (he : IsIdempotentElem e)
    (x : X) : x ∈ X.basicOpen e ↔ X.presheaf.germ ⊤ x trivial e = 1 := by
  rw [Scheme.mem_basicOpen_top]
  constructor
  · intro hu
    rcases germ_eq_zero_or_eq_one e he x with h | h
    · rw [h] at hu; exact absurd hu not_isUnit_zero
    · exact h
  · intro h; rw [h]; exact isUnit_one

theorem compl_basicOpen_eq_of_isIdempotentElem {X : Scheme.{u}} (e : Γ(X, ⊤))
    (he : IsIdempotentElem e) :
    (X.basicOpen e : Set X)ᶜ = (X.basicOpen (1 - e) : Set X) := by
  ext x
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_basicOpen_iff_germ_eq_one e he,
    mem_basicOpen_iff_germ_eq_one (1 - e) he', map_sub, map_one]
  rcases germ_eq_zero_or_eq_one e he x with h | h
  · rw [h]; simp
  · rw [h]; simp

theorem isClopen_basicOpen_of_isIdempotentElem {X : Scheme.{u}} (e : Γ(X, ⊤))
    (he : IsIdempotentElem e) : IsClopen (X.basicOpen e : Set X) := by
  refine ⟨?_, (X.basicOpen e).isOpen⟩
  rw [← isOpen_compl_iff, compl_basicOpen_eq_of_isIdempotentElem e he]
  exact (X.basicOpen (1 - e)).isOpen

end ConnectedTrivialIdempotents

theorem solution
    (X : Scheme.{u}) [PreconnectedSpace X] (e : Γ(X, ⊤)) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  rcases isClopen_iff.mp (ConnectedTrivialIdempotents.isClopen_basicOpen_of_isIdempotentElem e he) with h0 | h1
  · left
    apply TopCat.Presheaf.section_ext X.sheaf ⊤ e 0
    intro x hx
    have hx' : x ∉ X.basicOpen e := by
      rw [← SetLike.mem_coe, h0]; exact fun h => h
    rcases ConnectedTrivialIdempotents.germ_eq_zero_or_eq_one e he x with h | h
    · rw [map_zero]; exact h
    · exact absurd ((ConnectedTrivialIdempotents.mem_basicOpen_iff_germ_eq_one e he x).mpr h) hx'
  · right
    apply TopCat.Presheaf.section_ext X.sheaf ⊤ e 1
    intro x hx
    have hx' : x ∈ X.basicOpen e := by
      rw [← SetLike.mem_coe, h1]; trivial
    rw [map_one]
    exact (ConnectedTrivialIdempotents.mem_basicOpen_iff_germ_eq_one e he x).mp hx'
end S_AlgebraicGeometry_Scheme_eq_zero_or_eq_one_of_isIdempotentElem_of_preconnectedSpace
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

theorem AlgebraicGeometry.Scheme.eq_zero_or_eq_one_of_isIdempotentElem_of_preconnectedSpace
    (X : Scheme.{u}) [PreconnectedSpace X] (e : Γ(X, ⊤)) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_eq_zero_or_eq_one_of_isIdempotentElem_of_preconnectedSpace.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_connectedSpace_of_forall_isIdempotentElem

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace ConnectedTrivialIdempotents

open TopologicalSpace Opposite

theorem section_eq_of_forall_not_mem {X : Scheme.{u}} (W : X.Opens) (hW : ∀ x : X, x ∉ W)
    (s t : X.presheaf.obj (op W)) : s = t :=
  TopCat.Presheaf.section_ext X.sheaf W s t (fun x hx => absurd hx (hW x))

theorem exists_isIdempotentElem_of_isClopen {X : Scheme.{u}} {U : Set X} (hU : IsClopen U) :
    ∃ e : Γ(X, ⊤), IsIdempotentElem e ∧
      (∀ x : X, x ∈ U → X.presheaf.germ ⊤ x trivial e = 1) ∧
      (∀ x : X, x ∉ U → X.presheaf.germ ⊤ x trivial e = 0) := by
  let U' : X.Opens := ⟨U, hU.isOpen⟩
  let V' : X.Opens := ⟨Uᶜ, hU.compl.isOpen⟩
  have hUV : ∀ x : X, x ∉ U' ⊓ V' := by
    intro x hx
    exact hx.2 hx.1
  have htop : (⊤ : X.Opens) ≤ U' ⊔ V' := by
    intro x _
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · exact Or.inr hx

  let p : RingHom.eqLocus
      (RingHom.comp (X.sheaf.obj.map (homOfLE inf_le_left : U' ⊓ V' ⟶ U').op).hom
        (RingHom.fst (X.sheaf.obj.obj <| op U') (X.sheaf.obj.obj <| op V')))
      (RingHom.comp (X.sheaf.obj.map (homOfLE inf_le_right : U' ⊓ V' ⟶ V').op).hom
        (RingHom.snd (X.sheaf.obj.obj <| op U') (X.sheaf.obj.obj <| op V'))) :=
    ⟨(1, 0), section_eq_of_forall_not_mem (U' ⊓ V') hUV _ _⟩
  let s : X.presheaf.obj (op (U' ⊔ V')) := (X.sheaf.objSupIsoProdEqLocus U' V').inv p
  have hsU : X.presheaf.map (homOfLE (le_sup_left : U' ≤ U' ⊔ V')).op s = 1 :=
    TopCat.Sheaf.objSupIsoProdEqLocus_inv_fst X.sheaf U' V' p
  have hsV : X.presheaf.map (homOfLE (le_sup_right : V' ≤ U' ⊔ V')).op s = 0 :=
    TopCat.Sheaf.objSupIsoProdEqLocus_inv_snd X.sheaf U' V' p
  let e : Γ(X, ⊤) := X.presheaf.map (homOfLE htop).op s
  have he1 : ∀ x : X, x ∈ U → X.presheaf.germ ⊤ x trivial e = 1 := by
    intro x hx
    have h1 := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE htop) x trivial s
    have h2 := TopCat.Presheaf.germ_res_apply X.presheaf
      (homOfLE (le_sup_left : U' ≤ U' ⊔ V')) x (show x ∈ U' from hx) s
    rw [hsU, map_one] at h2
    simp only [e]
    rw [h1, ← h2]
  have he0 : ∀ x : X, x ∉ U → X.presheaf.germ ⊤ x trivial e = 0 := by
    intro x hx
    have h1 := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE htop) x trivial s
    have h2 := TopCat.Presheaf.germ_res_apply X.presheaf
      (homOfLE (le_sup_right : V' ≤ U' ⊔ V')) x (show x ∈ V' from hx) s
    rw [hsV, map_zero] at h2
    simp only [e]
    rw [h1, ← h2]
  refine ⟨e, ?_, he1, he0⟩

  show e * e = e
  apply TopCat.Presheaf.section_ext X.sheaf ⊤ (e * e) e
  intro x hx
  have hm : X.presheaf.germ ⊤ x hx (e * e) =
      X.presheaf.germ ⊤ x hx e * X.presheaf.germ ⊤ x hx e := map_mul _ _ _
  change X.presheaf.germ ⊤ x hx (e * e) = X.presheaf.germ ⊤ x hx e
  rw [hm]
  by_cases hxU : x ∈ U
  · rw [he1 x hxU, mul_one]
  · rw [he0 x hxU, mul_zero]

theorem germ_one_ne_zero {X : Scheme.{u}} (x : X) :
    X.presheaf.germ ⊤ x trivial (1 : Γ(X, ⊤)) ≠ X.presheaf.germ ⊤ x trivial 0 := by
  rw [map_one, map_zero]
  exact one_ne_zero

end ConnectedTrivialIdempotents

theorem solution
    (X : Scheme.{u}) [Nonempty X]
    (h : ∀ e : Γ(X, ⊤), IsIdempotentElem e → e = 0 ∨ e = 1) :
    ConnectedSpace X := by
  have hpre : PreconnectedSpace X := by
    rw [preconnectedSpace_iff_clopen]
    intro U hU
    obtain ⟨e, he, he1, he0⟩ := ConnectedTrivialIdempotents.exists_isIdempotentElem_of_isClopen hU
    rcases h e he with h0 | h1
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := he1 x hx
      rw [h0, map_zero] at this
      exact zero_ne_one this
    · right
      apply Set.eq_univ_iff_forall.mpr
      intro x
      by_contra hx
      have := he0 x hx
      rw [h1, map_one] at this
      exact one_ne_zero this
  haveI := hpre
  exact ⟨inferInstance⟩
end S_AlgebraicGeometry_Scheme_connectedSpace_of_forall_isIdempotentElem
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

theorem AlgebraicGeometry.Scheme.connectedSpace_of_forall_isIdempotentElem
    (X : Scheme.{u}) [Nonempty X]
    (h : ∀ e : Γ(X, ⊤), IsIdempotentElem e → e = 0 ∨ e = 1) :
    ConnectedSpace X := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_connectedSpace_of_forall_isIdempotentElem.solution
end
section
namespace FermatProofs.S_Algebra_TensorProduct_nontrivial_and_forall_isIdempotentElem_of_isAlgClosed

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace ConnectedTrivialIdempotents

open TensorProduct

theorem eq_zero_or_eq_one_of_isIdempotentElem_of_isLocalRing {S : Type*} [CommRing S]
    [IsLocalRing S] (e : S) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
  · right
    have h1 : 1 - e = 0 := (hu.mul_right_eq_zero).mp h0
    exact (sub_eq_zero.mp h1).symm
  · left
    exact (hu.mul_left_eq_zero).mp h0

theorem isLocalRing_of_surjective_of_isNilpotent {S T : Type*} [CommRing S] [CommRing T]
    [IsLocalRing T] (θ : S →+* T) (hθ : Function.Surjective θ)
    (hker : ∀ x, θ x = 0 → IsNilpotent x) : IsLocalRing S := by
  haveI : Nontrivial S := θ.domain_nontrivial
  have key : ∀ a : S, IsUnit (θ a) → IsUnit a := by
    intro a ha
    obtain ⟨c, hc⟩ := ha.exists_left_inv
    obtain ⟨b, rfl⟩ := hθ c
    have hn : IsNilpotent (b * a - 1) := hker _ (by rw [map_sub, map_mul, map_one, hc, sub_self])
    have hu : IsUnit (b * a - 1 + 1) := hn.isUnit_add_one
    rw [sub_add_cancel] at hu
    exact isUnit_of_mul_isUnit_right hu
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (θ a) with h | h
  · exact Or.inl (key a h)
  · refine Or.inr (key _ ?_)
    rwa [map_sub, map_one]

theorem isLocalRing_of_isArtinianRing_of_forall_isIdempotentElem {R : Type*} [CommRing R]
    [IsArtinianRing R] [Nontrivial R] (hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsLocalRing R := by
  obtain ⟨p, hpmax⟩ := Ideal.exists_maximal R
  haveI : p.IsPrime := hpmax.isPrime
  obtain ⟨r, hrp, hridem, hrq⟩ := IsArtinianRing.exists_not_mem_forall_mem_of_ne p
  have hr1 : r = 1 := by
    rcases hR r hridem with h | h
    · exact absurd (h ▸ p.zero_mem : r ∈ p) hrp
    · exact h
  refine IsLocalRing.of_unique_max_ideal ⟨p, hpmax, fun q hq => ?_⟩
  by_contra hne
  have h1 : (1 : R) ∈ q := hr1 ▸ hrq q hq.isPrime hne
  exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)

theorem isLocalRing_tensorProduct_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] (R : Type u) [CommRing R] [Algebra k R]
    [Module.Finite k R] [Nontrivial R] (hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (K : Type u) [Field K] [Algebra k K] : IsLocalRing (K ⊗[k] R) := by
  haveI : IsArtinianRing R := IsArtinianRing.of_finite k R
  haveI : IsLocalRing R := isLocalRing_of_isArtinianRing_of_forall_isIdempotentElem hR
  set m : Ideal R := IsLocalRing.maximalIdeal R with hm
  have hmnil : IsNilpotent m := by
    have h := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h

  haveI : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  haveI : Module.Finite k (R ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k m).toLinearMap
      (Ideal.Quotient.mkₐ_surjective k m)
  have hbij : Function.Bijective (algebraMap k (R ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := R ⧸ m)
  let eκ : (R ⧸ m) ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m)) hbij).symm

  let θ : K ⊗[k] R →ₐ[K] K ⊗[k] (R ⧸ m) :=
    Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k m)
  let eT : K ⊗[k] (R ⧸ m) ≃ₐ[K] K :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eκ).trans
      (Algebra.TensorProduct.rid k K K)
  haveI : Nontrivial (K ⊗[k] (R ⧸ m)) := eT.symm.injective.nontrivial
  haveI : IsLocalRing (K ⊗[k] (R ⧸ m)) :=
    IsLocalRing.of_surjective' (eT.symm : K →+* K ⊗[k] (R ⧸ m)) eT.symm.surjective

  let g : R →ₗ[k] (R ⧸ m) := (Ideal.Quotient.mkₐ k m).toLinearMap
  let f : (m.restrictScalars k) →ₗ[k] R := (m.restrictScalars k).subtype
  have hg : Function.Surjective g := Ideal.Quotient.mkₐ_surjective k m
  have hfg : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp hx
      exact ⟨⟨x, hx'⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr y.2
  have hexact := lTensor_exact K hfg hg
  have hθ_eq : ∀ x, θ x = LinearMap.lTensor K g x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a r => simp [θ, g]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hθsurj : Function.Surjective θ := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective K hg y
    exact ⟨x, by rw [hθ_eq, hx]⟩
  have hker : ∀ x, θ x = 0 → IsNilpotent x := by
    intro x hx
    rw [hθ_eq] at hx
    obtain ⟨t, rfl⟩ := (hexact x).mp hx
    clear hx
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      have h1 : IsNilpotent ((1 : K) ⊗ₜ[k] (y : R)) := by
        obtain ⟨n, hn⟩ := hmnil
        refine ⟨n, ?_⟩
        have hy : (y : R) ^ n ∈ m ^ n := Ideal.pow_mem_pow y.2 n
        rw [hn] at hy
        have hy0 : (y : R) ^ n = 0 := by simpa using hy
        rw [Algebra.TensorProduct.tmul_pow, one_pow, hy0, TensorProduct.tmul_zero]
      have h2 : (a ⊗ₜ[k] (y : R) : K ⊗[k] R) = (a ⊗ₜ[k] (1 : R)) * ((1 : K) ⊗ₜ[k] (y : R)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp only [LinearMap.lTensor_tmul, f, Submodule.coe_subtype]
      rw [h2]
      exact (Commute.all _ _).isNilpotent_mul_left h1
    | add x y hx hy =>
      rw [map_add]
      exact (Commute.all _ _).isNilpotent_add hx hy
  exact isLocalRing_of_surjective_of_isNilpotent θ.toRingHom hθsurj hker

end ConnectedTrivialIdempotents

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] (R : Type u) [CommRing R] [Algebra k R]
    [Module.Finite k R] [Nontrivial R] (hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (K : Type u) [Field K] [Algebra k K] :
    Nontrivial (K ⊗[k] R) ∧ ∀ e : K ⊗[k] R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  haveI := ConnectedTrivialIdempotents.isLocalRing_tensorProduct_of_isAlgClosed k R hR K
  exact ⟨inferInstance, fun e he =>
    ConnectedTrivialIdempotents.eq_zero_or_eq_one_of_isIdempotentElem_of_isLocalRing e he⟩
end S_Algebra_TensorProduct_nontrivial_and_forall_isIdempotentElem_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

theorem Algebra.TensorProduct.nontrivial_and_forall_isIdempotentElem_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] (R : Type u) [CommRing R] [Algebra k R]
    [Module.Finite k R] [Nontrivial R] (hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (K : Type u) [Field K] [Algebra k K] :
    Nontrivial (K ⊗[k] R) ∧ ∀ e : K ⊗[k] R, IsIdempotentElem e → e = 0 ∨ e = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_TensorProduct_nontrivial_and_forall_isIdempotentElem_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_geometricallyConnected_of_isAlgClosed_of_isProper_of_connectedSpace
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace ProperGeometricallyConnected

open TopologicalSpace Opposite TensorProduct

theorem nontrivial_Γ_of_nonempty (X : Scheme.{u}) [Nonempty X] : Nontrivial Γ(X, ⊤) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h1 : X.presheaf.germ ⊤ x trivial (0 : Γ(X, ⊤)) = X.presheaf.germ ⊤ x trivial 1 := by
    rw [h]
  rw [map_zero, map_one] at h1
  exact zero_ne_one h1

theorem nonempty_of_nontrivial_Γ (X : Scheme.{u}) [h : Nontrivial Γ(X, ⊤)] : Nonempty X := by
  by_contra hX
  have hall : ∀ x : X, x ∉ (⊤ : X.Opens) := fun x _ => hX ⟨x⟩
  obtain ⟨a, b, hab⟩ := h
  exact hab (TopCat.Presheaf.section_ext X.sheaf ⊤ a b (fun x hx => absurd hx (hall x)))

theorem isIdempotentElem_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (hA : ∀ a : A, IsIdempotentElem a → a = 0 ∨ a = 1) :
    ∀ b : B, IsIdempotentElem b → b = 0 ∨ b = 1 := by
  intro b hb
  obtain ⟨a, rfl⟩ := e.surjective b
  have ha : IsIdempotentElem a := by
    have := hb.map e.symm.toRingHom
    simpa using this
  rcases hA a ha with h | h
  · left; rw [h, map_zero]
  · right; rw [h, map_one]

end ProperGeometricallyConnected

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of k))
    [IsProper g] [ConnectedSpace Y] :
    GeometricallyConnected g := by
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  haveI : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated g

  let φ : CommRingCat.of k ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop
  letI alg : Algebra k Γ(Y, ⊤) := φ.hom.toAlgebra
  have hsurj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := by
    intro y
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom y, ?_⟩
    change ((Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).inv) y = y
    rw [Iso.hom_inv_id]; rfl
  have hfin : φ.hom.Finite := by
    have h1 : g.appTop.hom.Finite :=
      AlgebraicGeometry.finite_appTop_of_isProper_of_isNoetherianRing g
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.Finite := RingHom.Finite.of_surjective _ hsurj
    exact h1.comp h2
  haveI : Module.Finite k Γ(Y, ⊤) := hfin
  haveI : Nontrivial Γ(Y, ⊤) := ProperGeometricallyConnected.nontrivial_Γ_of_nonempty Y
  have hidemY : ∀ e : Γ(Y, ⊤), IsIdempotentElem e → e = 0 ∨ e = 1 :=
    fun e he => AlgebraicGeometry.Scheme.eq_zero_or_eq_one_of_isIdempotentElem_of_preconnectedSpace Y e he
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr fun K _ _ => ?_⟩

  have hpo := AlgebraicGeometry.isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat g K
  have hpo2 := CommRingCat.isPushout_tensorProduct k K Γ(Y, ⊤)
  have hφ : CommRingCat.ofHom (algebraMap k Γ(Y, ⊤)) = φ := rfl
  rw [hφ] at hpo2
  let eIso := hpo2.isoIsPushout _ _ hpo
  let eR : (K ⊗[k] Γ(Y, ⊤)) ≃+* Γ(pullback g (Spec.map (CommRingCat.ofHom (algebraMap k K))), ⊤) :=
    eIso.commRingCatIsoToRingEquiv
  obtain ⟨hnt, hidem⟩ :=
    Algebra.TensorProduct.nontrivial_and_forall_isIdempotentElem_of_isAlgClosed k Γ(Y, ⊤) hidemY K
  haveI : Nontrivial Γ(pullback g (Spec.map (CommRingCat.ofHom (algebraMap k K))), ⊤) :=
    eR.injective.nontrivial
  haveI : Nonempty ↥(pullback g (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    ProperGeometricallyConnected.nonempty_of_nontrivial_Γ _
  exact AlgebraicGeometry.Scheme.connectedSpace_of_forall_isIdempotentElem _
    (ProperGeometricallyConnected.isIdempotentElem_of_ringEquiv eR hidem)
end S_AlgebraicGeometry_geometricallyConnected_of_isAlgClosed_of_isProper_of_connectedSpace
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

theorem AlgebraicGeometry.geometricallyConnected_of_isAlgClosed_of_isProper_of_connectedSpace
    (k : Type u) [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of k))
    [IsProper g] [ConnectedSpace Y] :
    GeometricallyConnected g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_geometricallyConnected_of_isAlgClosed_of_isProper_of_connectedSpace.solution
end
