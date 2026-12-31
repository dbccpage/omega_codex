import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Inflation.InvariantsFunctor
noncomputable section
namespace ArtinSoluble.R.Cplx
open Lift Function
variable {A : Type} [CommRing A] {G : Type} [Group G] {ι : Type} [Preorder ι]
  {N : Type} [Fintype N] [DecidableEq N] {E : Type} [AddCommGroup E] [Module A E]

structure Represents (X : Cplx A G ι) (T : Dir ι) (𝔫 : Ideal A) (V : G →* _root_.Matrix N N A)
    extends (X.fn T).Frame 𝔫 N where
  act {E : Type} [AddCommGroup E] [Module A E] (k : Nil 𝔫 E) (g : G) (x : N → E) :
    (X.tensor E).ρV T g (iso k x) = iso k (matAct (V g) x)

variable {X : Cplx A G ι} {T T' : Dir ι} {𝔫 : Ideal A} {V : G →* _root_.Matrix N N A}

theorem exists_represents [IsAdicComplete 𝔫 A] (ex : ∀ n, (X.fn T).IsExact (𝔫 ^ n) 𝔫)
    (e : (X.tensor (A ⧸ 𝔫)).V T ≃ₗ[A] (N → A ⧸ 𝔫)) : ∃ V : G →* _root_.Matrix N N A,
    Nonempty (X.Represents T 𝔫 V) ∧
      ∀ g i j, Ideal.Quotient.mk 𝔫 (V g i j) = e ((X.tensor _).ρV T g (e.symm (Pi.single j 1))) i := by
  obtain ⟨Φ, hΦ⟩ := Fn.exists_frame (F := X.fn T) (fun n => ex (n + 1)) e.symm
  obtain ⟨V, hV⟩ := Φ.exists_rep (X.fnρ T) (fun E _ _ x => congr($(map_one ((X.tensor E).ρV T)) x))
    fun E _ _ g h x => congr($(map_mul ((X.tensor E).ρV T) g h) x)
  refine ⟨V, ⟨Φ, fun k g x => hV g _ k x⟩, fun g i j => ?_⟩
  have := hV g _ (nil_one 𝔫) (Pi.single j 1)
  rw [hΦ] at this
  rw [← matAct_single]
  exact congrFun (e.eq_symm_apply.1 this).symm i

theorem subtowerLimitMap_bijective_of_residue (l : T.set ⊆ T'.set) (ex : ∀ n, (X.fn T).IsExact (𝔫 ^ n) 𝔫)
    (ex' : ∀ n, (X.fn T').IsExact (𝔫 ^ n) 𝔫) (h : Bijective ((X.tensor (A ⧸ 𝔫)).d0.ker.subtowerLimitMap l))
    (k : Nil 𝔫 E) : Bijective ((X.tensor E).d0.ker.subtowerLimitMap l) :=
  let ⟨n, k⟩ := k
  Fn.bijective le_rfl (Ideal.pow_le_self n.succ_ne_zero) (ex (n + 1)) (ex' (n + 1))
    (fun {E} _ _ _ => (X.subtowerFunctorHom l).app E) (fun _ _ => (X.subtowerFunctorHom l).nat) h
    (k.anti (Ideal.pow_le_pow_right n.le_succ))

namespace Represents

def restrict (R : X.Represents T' 𝔫 V) (l : T.set ⊆ T'.set)
    (h : ∀ {E : Type} [AddCommGroup E] [Module A E], Nil 𝔫 E → Bijective ((X.subtowerFunctorHom l).app E)) :
    X.Represents T 𝔫 V where
  iso k := (R.iso k).trans (LinearEquiv.ofBijective _ (h k)).symm
  nat k k' f x := (h k').1 <| by
    rw [(X.subtowerFunctorHom l).nat, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_ofBijective_symm_apply, LinearEquiv.apply_ofBijective_symm_apply]
    exact R.nat k k' f x
  act k g x := (h k).1 <| (Sys.subtowerLimitMap_action _ l g _).trans <| by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_ofBijective_symm_apply, LinearEquiv.apply_ofBijective_symm_apply]
    exact R.act k g x

theorem trivial (R : X.Represents T 𝔫 V) {n : ℕ} {g : G} (h : ∀ i j, (V g - 1) i j ∈ 𝔫 ^ n)
    (k : Kills (𝔫 ^ n) E) (v) : (X.tensor E).ρV T g v = v := by
  obtain ⟨x, rfl⟩ := (R.iso ⟨n, k⟩).surjective v
  refine (R.act _ g x).trans (congrArg _ (Eq.trans (funext fun i => ?_) (matAct_one (C := A) x)))
  exact Finset.sum_congr rfl fun j _ => by rw [← sub_eq_zero, ← sub_smul]; exact k _ (h i j) _

theorem exists_layer (R : X.Represents T 𝔫 V) (n : ℕ) :
    ∃ L ∈ T.set, ∀ g, (∀ x, X.C0.ρ L g x = x) → ∀ i j, (V g - 1) i j ∈ 𝔫 ^ n := by
  classical
  obtain ⟨L, hL, H⟩ := (X.tensor (A ⧸ 𝔫 ^ n)).d0.ker.exists_of_finset (T := T)
    (Finset.univ.image fun j => R.iso (nil_pow 𝔫 n) (Pi.single j 1))
  refine ⟨L, hL, fun g hg i j => ?_⟩
  obtain ⟨x, hx⟩ := H _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have a := R.act (nil_pow 𝔫 n) g (Pi.single j 1)
  have b : (X.tensor (A ⧸ 𝔫 ^ n)).d0.ker.ρ L g x = x := Subtype.ext <| by
    change (X.C0.ρ L g).rTensor _ x.1 = x.1
    rw [show X.C0.ρ L g = LinearMap.id from LinearMap.ext hg, LinearMap.rTensor_id]; rfl
  rw [← hx, Sys.limρ_of _ hL, b, hx] at a
  rw [Matrix.sub_apply, ← Ideal.Quotient.eq, ← matAct_single, ← matAct_single, matAct_one,
    ← (R.iso _).injective a]

end Represents
end ArtinSoluble.R.Cplx
