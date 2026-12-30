import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.SizeTwoMatrix
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Matrix TrivSqZeroExt Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] {v : F.Prime}
  [CharP k p] {A₁ R m : Type} [CommRing A₁] [IsCNL A₁] [Algebra A A₁] [IsLocalHom (algebraMap A A₁)] [CommRing R] [Algebra A R] [Fintype m] [DecidableEq m]
  (hp : (p : A) ∈ nonunits A)
include hp

theorem prs_map_of_isCont (f : A₁ →ₐ[A] R) {ρ : MatRep F.G Unit A₁} (hρ : ρ.IsRep A₁ S.set) {d u s} {B : Matrix m m A₁} (h : ArrowsBy S ρ d B u s) {L}
    (e : ∀ g, f (ρ g () ()) = L g) (c : IsCont A L) : IsArrowPresentation S A d L (B.map f) ((of (u · ())).map f) ((of (s · ())).map f) := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower A A₁ R := .of_algHom f
  replace e (g) : algebraMap A₁ R (ρ g () ()) = L g := e g
  have act (g) (y : Unit → R) : ρ.base R g *ᵥ y = fun _ => L g * y () := by ext; simp [mulVec, dotProduct, e]
  have rep : (ρ.base R).IsRep A S.set := ⟨hp, fun _ _ => by simpa [e], (hρ.base R).unr⟩
  have co := rep.cocycles_extend A₁ S.isLevel.1
  have K {b t} (a : Arr S A d L b t) := (h R).2 (fun g _ => b g) (fun w _ => t w)
    ⟨co.ge ⟨fun g h => (funext fun _ => a.mul g h).trans (congrArg ((fun _ => b g) + ·) (act g fun _ => b h).symm), .pi fun _ => a.cont,
      fun g m => funext fun _ => a.unr g m⟩, fun w i j g m => by rw [act]; exact funext fun _ => a.spl w i j g m⟩
  have mv {ι : Type} (u : ι → Matrix Unit m A₁) (x g) : ((of (u · ())).map f *ᵥ x) g = mvec (u g) x () := rfl
  have arr {x b t} : Gives S d L b t (B.map f) ((of (u · ())).map f) ((of (s · ())).map f) x → Arr S A d L b t := by
    rintro ⟨z, y, h1, h2⟩
    obtain ⟨a, sp⟩ := (h R).1 x z
    replace a : IsContCocycle A (ρ.base R).lin _ _ := co.le a
    simp only [mv] at h1 h2
    obtain rfl := funext h1
    refine ⟨⟨fun g h => ?_, (a.cont.apply ()).add ((c.mul (.const y)).sub (.const y)), fun g m => by simp [a.unr g m, ← e, hρ.unr g m]⟩, fun w i j g m => ?_⟩
    · have : mvec (u (g * h)) x = mvec (u g) x + ρ.base R g *ᵥ mvec (u h) x := a.mul g h
      simp only [this, act, Pi.add_apply, show L (g * h) = L g * L h by simp [← e, Matrix.mul_apply]]; ring
    · simp only [sp w i j g m, act, h2 w i j, Pi.sub_apply]; ring
  simp only [act] at K
  refine ⟨arr, fun a => ?_, fun {x x' _ _} a ⟨z', y', a', b'⟩ => ?_⟩
  · obtain ⟨x, ⟨z, h1, h2⟩, -⟩ := K a
    exact ⟨x.1, z, x.2 (), fun g => congrFun (h1 g) (), fun w i j => congrFun (h2 w i j) ()⟩
  · have ⟨z, y, h1, h2⟩ := a
    exact congrArg Prod.fst ((K (arr a)).unique (y₁ := (x, fun _ => y)) (y₂ := (x', fun _ => y'))
      ⟨z, fun g => funext fun _ => h1 g, fun w i j => funext fun _ => h2 w i j⟩ ⟨z', fun g => funext fun _ => a' g, fun w i j => funext fun _ => b' w i j⟩)

theorem exists_fam [PComplete p A₁] (p0 : (p : A₁) = 0) [Algebra k R] [IsScalarTower A k R] (f : A₁ →ₐ[A] R) (j : S.Λ →+* A₁) (hj : IsLocalHom j) :
    ∃ (m : ℕ) (B : Matrix (Fin m) (Fin m) R) (u s u' s' : _), Associated B.det (f (j S.zeta)) ∧
      Fam S A k false (fun g => f (j (Iwasawa.of _ (S.toCl g)))) B u s ∧ Fam S A k true (fun g => f (j (Iwasawa.of _ (S.toCl g⁻¹)))) Bᵀ u' s' := by
  obtain ⟨ρ, e⟩ : ∃ ρ : MatRep F.G Unit A₁, ∀ g, ρ g () () = j (Iwasawa.of _ (S.toCl g)) :=
    ⟨((scalar Unit).comp j).toMonoidHom.comp ((Iwasawa.of _).comp S.toCl.toMonoidHom), fun _ => rfl⟩
  have : IsCNL ℤ_[p] := {}
  obtain ⟨hρ, z⟩ := C.selIdeal_eq (E := E) F.le S.isLevel j hj e
  obtain ⟨m, B, _, P, z'⟩ := exists_selmerMatrix (S := S) hρ
  obtain ⟨u, s, h⟩ := exists_arrowsBy hρ P
  obtain ⟨u', s', h'⟩ := exists_arrowsBy_dual hρ (fun g => by obtain ⟨n, h, e⟩ := F.q_spec; rw [F.ε_eq]; simp [e, p0, h.ne']) P
  exact ⟨m, B.map f, (of (u · ())).map f, (of (s · ())).map f, (of (u' · ())).map f, (of (s' · ())).map f, 
    .trans (.of_eq (f.map_det B).symm) ((AdicCompletionLimits.associated_iff.2 (z'.symm.trans z)).map f),
    fun R _ _ _ _ J L a => prs_map_of_isCont hp ((J.restrictScalars A).comp f) hρ h fun g => (congrArg _ (e g)).trans (a g),
    fun R _ _ _ _ J L a => prs_map_of_isCont hp ((J.restrictScalars A).comp f) hρ.dual h' fun g => (congrArg _ (e g⁻¹)).trans (a g)⟩

omit hp in
open Iwasawa in
theorem Coll.two_zeta {X : Dat F k} (H : Coll S A X) [PComplete p A₁] (p0 : (p : A₁) = 0) (f : A₁ →ₐ[A] k) (x : Pt ℤ_[p] S.LevelClassGroup A₁) (hx : IsLocalHom x)
    (e : ∀ g, f (x (Iwasawa.of _ (S.toCl g))) = X.ℓ (if up X.v then g⁻¹ else g)) {D : (F.G → k) →ₗ[k] Derivation k (Iwasawa k S.LevelClassGroup) (Iwasawa k S.LevelClassGroup)}
    (hD : ∀ ξ ∈ S.homs k, IsCont A ξ ∧ ∀ g, D ξ (Iwasawa.of k (S.toCl g)) = ξ g • Iwasawa.of k (S.toCl g)) :
    ∃ s : k, s ≠ 0 ∧ ∃ W : Two S A X (aug k S.LevelClassGroup) (s • D), Associated W.C.det ((x.map f.toRingHom).taylor S.zeta) := by
  have : IsLocalHom (algebraMap A (Iwasawa A₁ S.LevelClassGroup)) :=
    ⟨fun a u => .of_map (algebraMap A A₁) a (((aug A₁ S.LevelClassGroup).restrictScalars A).commutes a ▸ u.map _)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Iwasawa A₁ S.LevelClassGroup →ₐ[A] Iwasawa k S.LevelClassGroup, ∀ μ, φ (x.taylor μ) = (x.map f.toRingHom).taylor μ :=
    ⟨⟨mapCoeff _ f.toRingHom, fun a => by simp [Iwasawa.algebraMap_apply (R := A)]⟩, fun μ => by rw [Pt.taylor_map]; rfl⟩
  obtain ⟨m, B, u, s, u', s', a, h, h'⟩ := exists_fam (k := k) H.hp (by rw [← _root_.map_natCast (algebraMap A₁ _), p0, _root_.map_zero]) φ x.taylor
    ⟨fun a u => .of_map x a (x.aug_taylor a ▸ u.map _)⟩
  obtain ⟨L, hL⟩ : ∃ L : F.G → _, ∀ g, φ (x.taylor (Iwasawa.of _ (S.toCl g))) = L g := ⟨_, fun _ => rfl⟩
  simp only [hL] at h h'
  rw [hφ] at a
  have o (g) : aug k _ (L g) = X.ℓ (if up X.v then g⁻¹ else g) := by rw [← hL, hφ, Pt.aug_taylor]; exact e g
  have d (ξ) (m : ξ ∈ S.homs k) (g) : D ξ (L g) = ξ g • L g := by rw [← hL, hφ, Pt.taylor_of, ← Algebra.smul_def, (D ξ).map_smul, (hD ξ m).2, smul_comm]
  cases i : up X.v
  · exact ⟨1, one_ne_zero, (H.exists_two (L := L) (by simp [o, i]) (fun ξ m => ⟨(hD ξ m).1, by simp [d ξ m]⟩) (i ▸ h) (by rw [i]; exact h')).imp fun _ h => h.trans a⟩
  refine ⟨-1, by simp, (H.exists_two (L := fun g => L g⁻¹) (u' := u) (s' := s) (by simp [o, i]) (fun ξ m => ⟨(hD ξ m).1, fun g => ?_⟩) (i ▸ h')
    (by simpa [i] using h)).imp fun _ h => (det_transpose B ▸ h).trans a⟩
  simp [d ξ m, show ξ g⁻¹ = -ξ g from map_inv (MonoidHom.mk' (fun g => Multiplicative.ofAdd (ξ g)) m.1) g]

end ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
