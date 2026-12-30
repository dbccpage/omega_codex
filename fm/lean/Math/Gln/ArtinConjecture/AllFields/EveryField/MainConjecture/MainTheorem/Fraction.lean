import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MainTheorem.Algebra
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Mn
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing RankInduction₂ Function
open Gal (frob wildLev Wild GPt Mat toMat)
open RingHom (ker mem_ker)
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W U R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing U] [CommRing R]
  {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R} {J : Ideal (𝕋 (OO W) F n)} {a c : 𝔣.Ops 𝔫 → 𝕋 (OO W) F n} {I : Ideal U}

theorem has_of_on {τ g e} (h : 𝔣.CutsOutRankOneEigenmodule τ g e θ) : 𝔣.Has τ g θ := ⟨h.1, h.2.imp fun _ => And.right⟩
attribute [local irreducible] Frame.Has Frame.CutsOutRankOneEigenmodule Central

variable (𝔣 𝔫 J a c) in
structure Frac : Prop where
  simple : Simple 𝔣 𝔫 J
  ne : ∀ T, c T ∉ J
  has : ∀ (k : Type) [Field k] (g : 𝕋 (OO W) F n →+* k), ker g = J → 𝔣.Has (𝔣.ord 𝔫) g fun T => g (a T) / g (c T)

theorem exists_frac (s : Simple 𝔣 𝔫 J) : ∃ a c, Frac 𝔣 𝔫 J a c := by
  have := s.prime
  obtain ⟨k₀, _, g₀, e, fr⟩ := exists_field J
  choose a c ne q using fr
  obtain ⟨w, val, o, -⟩ := s.on e
  refine ⟨a ∘ val, c ∘ val, s, fun _ => ne _, fun k _ g e' => ?_⟩
  have r x : Reg g₀ g x (g (a x) / g (c x)) := have : g (c x) ≠ 0 := fun z => ne x (e'.le z); ⟨a x, c x, this, q x, mul_div_cancel₀ _ this⟩
  obtain ⟨ρ, h⟩ := exists_hom (e.trans e'.symm).le (.id _) Subring.closure_univ fun x _ => ⟨_, r x⟩
  have := LValueAlgebra.has_map (h := has_of_on o) (φ := ρ)
  rwa [show ρ.comp g₀ = g from RingHom.ext fun x => (h _ _).1 (reg_of x), show ρ ∘ val = _ from funext fun T => (h _ _).1 (r (val T))] at this

theorem regAt_self (I : Ideal U) [I.IsPrime] : RegAt I I :=
  ⟨inferInstance, by rw [Localization.AtPrime.map_eq_maximalIdeal]; exact inferInstanceAs (IsRegularLocalRing (ResidueField (Localization.AtPrime I)))⟩

theorem res_ser {σ : Type} [IsCNL U] : Res (algebraMap U (Ser U σ)) := fun r => ⟨_, Ser.sub_const_mem_max r⟩

theorem Res.loc [IsLocalRing U] [IsLocalRing R] {j : U →+* R} (h : Res j) : IsLocalHom j :=
  have := local_of_finite (.of_surjective _ (res_iff.1 h)); isLocalHom_of_comp j (residue R)

theorem Res.bridge {Λ Λ' B : Type} [CommRing Λ] [CommRing Λ'] [CommRing B] [IsLocalRing Λ] [IsLocalRing Λ'] [Algebra U Λ] [Algebra U Λ'] [Algebra U R]
    (h : Res (algebraMap U Λ')) (ρ' : Λ' →ₐ[U] R) [IsLocalHom ρ'] (ρ : Λ →ₐ[U] R) (z : Λ →+* B) [IsLocalHom z] (le : maximalIdeal Λ ≤ ker z) :
    ∃ z' : Λ' →+* B, IsLocalHom z' ∧ maximalIdeal Λ' ≤ ker z' ∧ ∀ x' x, ρ' x' = ρ x → z' x' = z x := by
  have key {x' x} (m : x' ∈ maximalIdeal Λ') (e : ρ' x' = ρ x) : z x = 0 := le fun u => m (.of_map ρ' _ (e ▸ u.map ρ))
  obtain ⟨f, e⟩ : ∃ f : ResidueField Λ' →+* B, ∀ c, f (residue _ (algebraMap U _ c)) = z (algebraMap U _ c) :=
    ⟨RingHom.liftOfSurjective _ (res_iff.1 h) ⟨z.comp (algebraMap U Λ), fun c m => key (x' := algebraMap U _ c) ((residue_eq_zero_iff _).1 m) (by simp)⟩,
      RingHom.liftOfRightInverse_comp_apply ((residue Λ').comp (algebraMap U Λ')) _ _ _⟩
  have k : maximalIdeal Λ' ≤ ker (f.comp (residue _)) := fun x m => by simp [(residue_eq_zero_iff _).2 m]
  refine ⟨_, ⟨fun x u => by_contra fun n => not_isUnit_zero (M₀ := Λ) (.of_map z _ (by rwa [map_zero, ← mem_ker.1 (k n)]))⟩, k, fun x' x q => ?_⟩
  obtain ⟨c, m⟩ := h x'
  exact ((RingHom.sub_mem_ker_iff _).1 (k m)).trans ((e c).trans ((RingHom.sub_mem_ker_iff z).1 (key m (by simp [q]))).symm)

namespace Frac
variable {h : 𝕋 (OO W) F n →+* U}

theorem isVal [IsDomain R] (f : Frac 𝔣 𝔫 J a c) (π : U →+* R) (e : (ker π).comap h = J) (eq : ∀ T, Central 𝔫 T → π (h (c T)) * θ T = π (h (a T))) :
    IsVal 𝔣 𝔫 h (ker π) π θ := by
  have := RingHom.ker_isPrime π
  obtain ⟨k, _, g, q, -⟩ := exists_field (ker π)
  have e' : ker (g.comp h) = J := by rw [← RingHom.comap_ker, q, e]
  exact ⟨le_rfl, k, inferInstance, g, _, q, f.has k _ e', fun T t => ⟨h (a T), h (c T), fun z => f.ne T (e.le z), mul_div_cancel₀ _ fun z => f.ne T (e'.le z), eq T t⟩⟩

theorem takes (f : Frac 𝔣 𝔫 (I.comap h) a c) {s} (v : IsVal 𝔣 𝔫 h I s θ) (T) (t : Central 𝔫 T) : Takes I s (h (a T)) (h (c T)) (θ T) := by
  obtain ⟨le, k, _, g, val, rfl, has, H⟩ := v
  have v : IsVal 𝔣 𝔫 h (ker g) g val := ⟨le_rfl, k, inferInstance, g, val, rfl, has, fun T t => let ⟨a, c, n, e, _⟩ := H T t; ⟨a, c, fun z => n (le z), e, e⟩⟩
  have ne T : g (h (c T)) ≠ 0 := f.ne T
  have := v.unique f.simple (f.isVal (θ := fun T => g (h (a T)) / g (h (c T))) g rfl fun T _ => mul_div_cancel₀ _ (ne T)) t
  obtain ⟨a', c', n, e, q⟩ := H T t
  exact ⟨a', c', n, by rw [RingHom.sub_mem_ker_iff, map_mul, map_mul, ← e, this, mul_assoc, div_mul_cancel₀ _ (ne T)], q⟩

theorem exists_ring [IsLocalRing U] [Algebra (OO W) U] (r : Res (algebraMap (OO W) U)) (f : Frac 𝔣 𝔫 (I.comap h) a c) (pr : I.IsPrime) (_ : IsCNL (U ⧸ I)) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : IsDomain Λ) (_ : PComplete p Λ) (_ : Algebra ℤ_[p] Λ) (_ : Algebra (OO W) Λ) (π : U →ₐ[OO W] Λ) (θ : _),
      IsLocalHom π ∧ ker π = I ∧ (p : Λ) ≠ 0 ∧ Res (algebraMap (OO W) Λ) ∧ Hull {T | Central 𝔫 T} (h ∘ a) (h ∘ c) π.toRingHom θ ∧
      Simple 𝔣 𝔫 (ker (π.toRingHom.comp h)) ∧ IsVal 𝔣 𝔫 (π.toRingHom.comp h) ⊥ (.id Λ) θ := by
  have := r.loc
  have hp : (p : U) ∈ maximalIdeal U := by rw [← map_natCast (algebraMap (OO W) U)]; exact map_nonunit _ _ (IsScal.p_mem (p := p))
  obtain ⟨N, _, _, _, i, fin, inj⟩ := r.normal hp (Ideal.Quotient.mk_surjective (I := I))
  have k : ker (i.comp (Ideal.Quotient.mk I)) = I := (RingHom.ker_comp_of_injective _ inj).trans Ideal.mk_ker
  obtain ⟨θ, v⟩ := f.simple.exists_val (s := i.comp (Ideal.Quotient.mk I)) pr (by rw [k]; exact regAt_self I)
  obtain ⟨Λ, _, _, _, π, θ, e, H⟩ := exists_hull (Z := {T | Central 𝔫 T}) (a := h ∘ a) (c := h ∘ c) (θ := θ) Ideal.Quotient.mk_surjective fin inj fun T t =>
    ⟨fun z => f.ne T (k.le z), by
      obtain ⟨a', c', n, m, q⟩ := f.takes v T t
      rw [← k, RingHom.sub_mem_ker_iff, map_mul, map_mul, ← q, mul_assoc, mul_comm (θ T)] at m
      exact (mul_left_cancel₀ n m).symm⟩
  rw [Ideal.mk_ker] at e
  have lo := local_of_finite H.fin
  have : PComplete p Λ := .of_mem (maximalIdeal Λ) (by rw [← map_natCast π]; exact map_nonunit π _ hp)
  let _ := (π.comp (algebraMap (OO W) U)).toAlgebra
  have e' : ker (π.comp h) = I.comap h := by rw [← RingHom.comap_ker, e]
  exact ⟨Λ, inferInstance, inferInstance, inferInstance, inferInstance, (padicIntHom p Λ).toAlgebra, inferInstance, ⟨π, fun _ => rfl⟩, θ, ⟨lo.1⟩, e, fun z => f.simple.char (e'.le ((map_natCast (π.comp h) p).trans z)),
    (r.finite H.fin).1, H, e' ▸ f.simple, f.isVal (h := π.comp h) (.id Λ) e' fun T t => (H.eq T t).2⟩
end Frac

theorem Hull.liftAlg {O Λ C : Type} {τ : Type*} [CommRing O] [CommRing Λ] [CommRing C] [Algebra O U] [Algebra O Λ] [Algebra O R] [IsLocalRing U] [IsLocalRing Λ] [IsLocalRing R]
    [IsDomain R] {Z : Set τ} {a c θ y} {π : U →ₐ[O] Λ} (H : Hull Z a c π.toRingHom θ) (s : U →ₐ[O] R) [IsLocalHom s] (I : Ideal C) [I.IsPrime] (f : U →+* C)
    (e : I.comap f = ker π) (σ : C →+* R) (le : I ≤ ker σ) (q : ∀ u, σ (f u) = s u) (t : ∀ T ∈ Z, Takes I σ (f (a T)) (f (c T)) ((y : τ → R) T)) :
    ∃ ρ : Λ →ₐ[O] R, IsLocalHom ρ ∧ ρ.comp π = s ∧ ∀ T ∈ Z, ρ (θ T) = y T := by
  obtain ⟨ρ, k, v⟩ := H.lift I f e σ le t
  replace k u : ρ (π u) = s u := (k u).trans (q u)
  exact ⟨⟨ρ, fun c => by rw [← π.commutes, ← s.commutes]; exact k _⟩, ⟨(local_over H.fin ρ fun u h => .of_map s _ (k u ▸ h)).1⟩, AlgHom.ext k, v⟩

end ArtinAllFields.EF.MC.Mn
