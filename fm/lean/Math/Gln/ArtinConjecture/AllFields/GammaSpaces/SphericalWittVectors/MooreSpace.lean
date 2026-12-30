import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.Defs
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.Reduction
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.TeichmullerLift
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
noncomputable section
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
namespace ArtinAllFields.GammaSpaceModel.Witt

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type} [Field κ] {R R' : Type} [CommRing R] [CommRing R']

local notation "⋆" => SingleObj.star κˣ

theorem wittSphere_of_flat (Y : SingleObj κˣ ⥤ GSp) (flat : GSp.Flat (Y.obj ⋆)) (w : (lin R).obj ((Y.obj ⋆) _⦋0⦌) →+ WittVector p κ)
    (bd : ∀ y, w (((alternatingFaceMapComplex _).obj ((underivedChains R).obj (Y.obj ⋆))).d 1 0 y) = 0)
    (act : ∀ (g : κˣ) x, w ((lin R).map ((Y.map (X := ⋆) (Y := ⋆) g).app _) x) = WittVector.teichmuller p (g : κ) * w x)
    (h : ∀ (a : ℕ) (V : ModuleCat.{0} (ZMod (p ^ a))) (q : WittVector p κ →+ V), Function.Surjective q →
      (∀ x, q x = 0 ↔ (p : WittVector p κ) ^ a ∣ x) → ∃ (σ : R →+* ZMod (p ^ a)) (e : (lin (ZMod (p ^ a))).obj ((Y.obj ⋆) _⦋0⦌) →+ V),
        IsAug ((alternatingFaceMapComplex _).obj ((underivedChains (ZMod (p ^ a))).obj (Y.obj ⋆))) e ∧ ∀ x, e (linCoef σ _ x) = q (w x)) :
    Nonempty (WittSphere p κ) := by
  have mk {X X' : GammaSet₂} (f : X ⟶ X') (x) : linMk R (f.app .one x) = (lin R).map f (linMk R x) :=
    congrArg (Submodule.Quotient.mk (p := linRel R X')) (Finsupp.mapDomain_single (f := f.app .one)).symm
  have rel (X : GammaSet₂) (x : X.obj (.of Bool)) : linMk R (X.map (FinPt.ind .univ) x) =
      linMk R (X.map (FinPt.ind (K := .of Bool) {true}) x) + linMk R (X.map (FinPt.ind (K := .of Bool) {false}) x) :=
    (Submodule.Quotient.eq (linRel R X)).2 (Submodule.subset_span ⟨x, sub_sub _ _ _⟩)
  refine ⟨Y, flat, fun n x => w ((lin R).map ((Y.obj ⋆).map (initialVertexMap n)) (linMk R x)), fun θ x => ?_, fun n x => ?_, fun g n x => ?_,
    fun a V q s k => ?_⟩
  · rw [mk]; exact initialVertexMap_map_invariant ((underivedChains R).obj (Y.obj ⋆)) w bd θ _
  · rw [rel, map_add, map_add]
  · rw [mk, ← act, ← ModuleCat.comp_apply, ← Functor.map_comp, ← NatTrans.naturality, Functor.map_comp]; rfl
  · obtain ⟨σ, e, aug, he⟩ := h a V q s k
    obtain ⟨ε, qi, hε⟩ := IsAug.exists_quasiIso ((underivedChains (ZMod (p ^ a))).obj (Y.obj ⋆)) (V := V) (ModuleCat.ofHom (e.toZModLinearMap (p ^ a))) aug
    exact ⟨ε, qi, fun n x => (hε n _).trans (by rw [← he, linCoef_map, linCoef_linMk]; rfl)⟩

variable [CharP κ p] [PerfectRing κ p]

theorem exists_toWitt_complex (C : SingleObj κˣ ⥤ ChainComplex (ModuleCat.{0} R) ℕ) {C' : ChainComplex (ModuleCat.{0} R') ℕ}
    (tf : ∀ n (x y : (C.obj ⋆).X n), p • x = p • y → x = y) (r : Reduction p (C.obj ⋆) C') (e : C'.X 0 →+ κ) (h : IsAug C' e)
    (act : ∀ (g : κˣ) x, e (r.r 0 ((C.map (X := ⋆) (Y := ⋆) g).f 0 x)) = g * e (r.r 0 x)) :
    ∃ w : (C.obj ⋆).X 0 →+ WittVector p κ, (∀ y, w ((C.obj ⋆).d 1 0 y) = 0) ∧
      (∀ (g : κˣ) x, w ((C.map (X := ⋆) (Y := ⋆) g).f 0 x) = WittVector.teichmuller p (g : κ) * w x) ∧
      ∀ (a : ℕ) (C'' : ChainComplex (ModuleCat.{0} (ZMod (p ^ a))) ℕ) (r' : Reduction (p ^ a) (C.obj ⋆) C'') (V : Type) [AddCommGroup V]
        (q : WittVector p κ →+ V), Function.Surjective q → (∀ x, q x = 0 ↔ (p : WittVector p κ) ^ a ∣ x) →
        ∃ e' : C''.X 0 →+ V, IsAug C'' e' ∧ ∀ x, e' (r'.r 0 x) = q (w x) := by
  let ρ : κˣ →* AddMonoid.End ((C.obj ⋆).X 0) := ⟨⟨fun g => ((C.map (X := ⋆) (Y := ⋆) g).f 0).hom.toAddMonoidHom,
    congrArg (fun f : C.obj ⋆ ⟶ C.obj ⋆ => (f.f 0).hom.toAddMonoidHom) (C.map_id ⋆)⟩,
    fun g g' => congrArg (fun f : C.obj ⋆ ⟶ C.obj ⋆ => (f.f 0).hom.toAddMonoidHom) (C.map_comp (X := ⋆) (Y := ⋆) (Z := ⋆) g' g)⟩
  obtain ⟨w, bd, eqv, dense, ker⟩ := exists_toWitt (p := p) ρ ((C.obj ⋆).d 1 0).hom.toAddMonoidHom.range
    (by
      rintro g _ ⟨y, rfl⟩
      have := ConcreteCategory.congr_hom ((C.map (X := ⋆) (Y := ⋆) g).comm 1 0) y
      exact ⟨(C.map (X := ⋆) (Y := ⋆) g).f 1 y, this⟩)
    (by rintro x ⟨y, hy⟩; obtain ⟨z, -, -, hz⟩ := r.divide tf (h.exact 0) hy; exact ⟨z, hz⟩)
    (e.comp (r.r 0)) (h.surj.comp (r.surj 0)) (fun x => (h.ker _).trans (r.bd_iff 1 0 x)) act
  have bd (y) : w ((C.obj ⋆).d 1 0 y) = 0 := bd _ ⟨y, rfl⟩
  refine ⟨w, bd, eqv, fun a C'' r' V _ q s k => ?_⟩
  have z (y) : q (w (p ^ a • y)) = 0 := (k _).2 ⟨w y, by simp⟩
  obtain ⟨e', he⟩ : ∃ e' : C''.X 0 →+ V, ∀ x, e' (r'.r 0 x) = q (w x) :=
    ⟨(r'.r 0).liftOfSurjective (r'.surj 0) ⟨q.comp w, fun x hx => by obtain ⟨y, rfl⟩ := (r'.ker 0 x).1 hx; exact z y⟩, by simp⟩
  refine ⟨e', ⟨s.forall.2 fun t => ?_, (r'.surj 0).forall.2 fun x => ?_, fun n => r.exactAt tf (h.exact n) r'⟩, he⟩
  · obtain ⟨x, hx⟩ := dense a t
    exact ⟨r'.r 0 x, by rwa [he, eq_comm, ← sub_eq_zero, ← map_sub, k]⟩
  · rw [he, r'.bd_iff]
    exact ⟨fun h => ker a x ((k _).1 h), fun ⟨u, y, h⟩ => by rw [← eq_sub_iff_add_eq.1 h, map_add, bd, zero_add, z]⟩

theorem wittSphere_of_isAug (A : SingleObj κˣ ⥤ GSp) (e : ((ch (ZMod p)).obj (A.obj ⋆)).X 0 →+ κ) (h : IsAug _ e)
    (act : ∀ (g : κˣ) x, e (((ch (ZMod p)).map (A.map (X := ⋆) (Y := ⋆) g)).f 0 x) = g * e x) : Nonempty (WittSphere p κ) := by
  obtain ⟨R, _, _, _, σ, surj, ker⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R) (σ : ∀ N, R →+* ZMod N),
      (∀ N, Function.Surjective (σ N)) ∧ ∀ N x, σ N x = 0 ↔ (N : R) ∣ x :=
    ⟨ℤ, inferInstance, inferInstance, inferInstance, fun _ => Int.castRingHom _, fun _ => ZMod.intCast_surjective,
      fun N x => ZMod.intCast_zmod_eq_zero_iff_dvd x N⟩
  let r (N) := stableChainsReduction (σ N) (surj N) (ker N) (A.obj ⋆)
  obtain ⟨w, bd, eqv, H⟩ := exists_toWitt_complex (A ⋙ ch R) (fun n => nsmul_inj R (((stableSimplicialChains R).obj (A.obj ⋆)).obj (op ⦋n⦌)) hp.out.ne_zero)
    (r p) e h fun g x => (congrArg e (linCoef_map (σ p) ((flatResolution.map (A.map (X := ⋆) (Y := ⋆) g)).app (op ⦋0⦌)) x)).trans (act g _)
  exact wittSphere_of_flat (R := R) (A ⋙ flatResolution) (flat_flatResolution _) w bd eqv fun a V q s k => ⟨σ _, H a _ (r _) V q s k⟩

end ArtinAllFields.GammaSpaceModel.Witt
