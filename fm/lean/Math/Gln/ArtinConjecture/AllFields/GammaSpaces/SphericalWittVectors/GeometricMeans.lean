import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open CategoryTheory TensorProduct
namespace ArtinAllFields.GammaSpaceModel.Witt

structure MeanSpace (p : ℕ) : Type 1 where
  V : Type
  [grp : AddCommGroup V]
  [mod : Module (ZMod p) V]
  mean : (Fin p → V) → V
  emb : ∃ (R : Type) (_ : CommRing R) (_ : CharP R p) (_ : PerfectRing R p) (ι : V →+ R), Function.Injective ι ∧
    ∀ v, ι (mean v) ^ p = ∏ k, ι (v k)

attribute [instance] MeanSpace.grp MeanSpace.mod
variable {p : ℕ}
instance : CoeSort (MeanSpace p) Type := ⟨MeanSpace.V⟩

theorem pow_inj (p : ℕ) {R : Type} [CommRing R] [PerfectRing R p] {x y : R} (h : x ^ p = y ^ p) : x = y :=
  PerfectRing.bijective_frobenius.1 h

namespace MeanSpace

@[ext] structure Hom (X Y : MeanSpace p) : Type where
  f : X →ₗ[ZMod p] Y
  comm : ∀ v, f (X.mean v) = Y.mean fun k => f (v k)

instance instCategory : Category.{0} (MeanSpace p) where
  Hom := Hom
  id _ := ⟨.id, fun _ => rfl⟩
  comp f g := ⟨g.f ∘ₗ f.f, fun v => by simp [f.comm, g.comm]⟩

theorem hom_ext {X Y : MeanSpace p} {f g : X ⟶ Y} (h : ∀ x, f.f x = g.f x) : f = g := Hom.ext (LinearMap.ext h)

variable (p) in
abbrev toMod : MeanSpace p ⥤ ModuleCat.{0} (ZMod p) where
  obj X := .of _ X
  map f := ModuleCat.ofHom f.f

variable [hp : Fact p.Prime]

variable (p) in
abbrev ofRing (R : Type) [CommRing R] [Algebra (ZMod p) R] [CharP R p] [PerfectRing R p] : MeanSpace p where
  V := R
  mean v := (frobeniusEquiv R p).symm (∏ k, v k)
  emb := ⟨R, _, ‹_›, ‹_›, .id R, fun _ _ h => h, fun _ => frobeniusEquiv_symm_pow_p ..⟩

section
variable {R : Type} [CommRing R] [Algebra (ZMod p) R] [CharP R p] [PerfectRing R p]

def ofAlgHom (f : R →ₐ[ZMod p] R) : ofRing p R ⟶ ofRing p R := ⟨f.toLinearMap, fun v => pow_inj p (R := R) (by
  simp only [AlgHom.toLinearMap_apply, ← map_pow f, frobeniusEquiv_symm_pow_p, map_prod f])⟩

def mulLeft (r : R) : ofRing p R ⟶ ofRing p R := ⟨LinearMap.mulLeft _ r, fun v => pow_inj p (R := R) (by
  simp only [LinearMap.mulLeft_apply, mul_pow, frobeniusEquiv_symm_pow_p, Finset.prod_mul_distrib, Fin.prod_const])⟩
end

theorem emb_of_reduced {V R : Type} [AddCommGroup V] [CommRing R] [IsReduced R] (h : (p : R) = 0) (ι : V →+ R) (inj : Function.Injective ι)
    (mean : (Fin p → V) → V) (e : ∀ v, ι (mean v) ^ p = ∏ k, ι (v k)) :
    ∃ (R : Type) (_ : CommRing R) (_ : CharP R p) (_ : PerfectRing R p) (ι : V →+ R), Function.Injective ι ∧
      ∀ v, ι (mean v) ^ p = ∏ k, ι (v k) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨ZMod p, inferInstance, inferInstance, inferInstance, 0, fun _ _ _ => inj (Subsingleton.elim _ _), fun v => by simp⟩
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2 h
  exact ⟨PerfectClosure R p, inferInstance, inferInstance, inferInstance, (PerfectClosure.of R p).toAddMonoidHom.comp ι,
    fun x y h => inj ((PerfectClosure.eq_iff R p (0, ι x) (0, ι y)).1 h), fun v => by simpa using congrArg (PerfectClosure.of R p) (e v)⟩

theorem exists_multilinear (X : MeanSpace p) : ∃ m : MultilinearMap (ZMod p) (fun _ : Fin p => X) X, ⇑m = X.mean := by
  obtain ⟨R, _, _, _, ι, inj, e⟩ := X.emb
  let _ := ZMod.algebra R p
  let g := ((frobenius R p).toAddMonoidHom.comp ι).toZModLinearMap p
  let m := (MultilinearMap.mkPiAlgebra (ZMod p) (Fin p) R).compLinearMap fun _ => ι.toZModLinearMap p
  have e (v) : g (X.mean v) = m v := e v
  have inj : Function.Injective g := (injective_frobenius R p).comp inj
  exact ⟨⟨X.mean, fun v i x y => inj (by simp only [map_add, e, m.map_update_add]),
    fun v i c x => inj (by simp only [map_smul, e, m.map_update_smul])⟩, rfl⟩

theorem comm_of_span {X Y : MeanSpace p} (f : X →ₗ[ZMod p] Y) {γ : Type} (g : γ → X) (hg : Submodule.span (ZMod p) (Set.range g) = ⊤)
    (h : ∀ j : Fin p → γ, f (X.mean fun k => g (j k)) = Y.mean fun k => f (g (j k))) (v) : f (X.mean v) = Y.mean fun k => f (v k) := by
  obtain ⟨m, hm⟩ := X.exists_multilinear
  obtain ⟨n, hn⟩ := Y.exists_multilinear
  rw [← hm, ← hn] at h ⊢
  exact DFunLike.congr_fun (MultilinearMap.ext_of_span_eq_top (g := fun (_ : Fin p) => g) (fun _ => hg)
    (φ := f.compMultilinearMap m) (φ' := n.compLinearMap fun _ => f) h) v

section
variable (R S : Type) [CommRing R] [Algebra (ZMod p) R] [CharP R p] [CommRing S] [Algebra (ZMod p) S] [CharP S p]

theorem charP_tensor : CharP (R ⊗[ZMod p] S) p := by
  have := CharP.nontrivial_of_char_ne_one (R := R) hp.out.ne_one
  have := CharP.nontrivial_of_char_ne_one (R := S) hp.out.ne_one
  exact charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p

theorem perfect_tensor [PerfectRing R p] [PerfectRing S p] : PerfectRing (R ⊗[ZMod p] S) p := by
  have := charP_tensor (p := p) R S
  let e := TensorProduct.congr (LinearEquiv.ofBijective ((frobenius R p).toAddMonoidHom.toZModLinearMap p) (bijective_frobenius R p))
    (LinearEquiv.ofBijective ((frobenius S p).toAddMonoidHom.toZModLinearMap p) (bijective_frobenius S p))
  have h (x) : x ^ p = e x := by
    induction x with
    | zero => simp [hp.out.ne_zero]
    | add x y hx hy => rw [add_pow_char, hx, hy, map_add]
    | tmul x y => rw [Algebra.TensorProduct.tmul_pow]; rfl
  exact ⟨(funext h) ▸ e.bijective⟩
end

variable (X Y : MeanSpace p)

theorem span_tmul : Submodule.span (ZMod p) (Set.range fun x : X × Y => x.1 ⊗ₜ[ZMod p] x.2) = ⊤ := by
  rw [← span_tmul_eq_top]; congr 1; ext; simp

theorem exists_tensor : ∃ mean : (Fin p → X ⊗[ZMod p] Y) → X ⊗[ZMod p] Y,
    (∀ v w, mean (fun k => v k ⊗ₜ w k) = X.mean v ⊗ₜ Y.mean w) ∧
    ∃ (R : Type) (_ : CommRing R) (_ : CharP R p) (_ : PerfectRing R p) (ι : X ⊗[ZMod p] Y →+ R), Function.Injective ι ∧
      ∀ v, ι (mean v) ^ p = ∏ k, ι (v k) := by
  obtain ⟨R, _, _, _, i, hi, ei⟩ := X.emb
  obtain ⟨S, _, _, _, j, hj, ej⟩ := Y.emb
  let _ := ZMod.algebra R p
  let _ := ZMod.algebra S p
  have c := charP_tensor (p := p) R S
  have r := perfect_tensor (p := p) R S
  let ι := TensorProduct.map (i.toZModLinearMap p) (j.toZModLinearMap p)
  have inj : Function.Injective ι := map_injective_of_flat_flat _ _ hi hj
  have pure (v w) : ι (X.mean v ⊗ₜ Y.mean w) ^ p = ∏ k, ι (v k ⊗ₜ w k) := by
    show (i _ ⊗ₜ j _) ^ p = ∏ k, i (v k) ⊗ₜ j (w k)
    rw [Algebra.TensorProduct.tmul_pow, ei, ej]
    induction (Finset.univ : Finset (Fin p)) using Finset.induction with
    | empty => rfl
    | insert a s h ih => simp [Finset.prod_insert h, ← ih]
  let N := LinearMap.range ((frobenius (R ⊗[ZMod p] S) p).toAddMonoidHom.toZModLinearMap p ∘ₗ ι)
  have z : N.mkQ.compMultilinearMap ((MultilinearMap.mkPiAlgebra (ZMod p) (Fin p) (R ⊗[ZMod p] S)).compLinearMap fun _ => ι) = 0 :=
    MultilinearMap.ext_of_span_eq_top (fun _ => span_tmul X Y) fun u =>
      (Submodule.Quotient.mk_eq_zero N).2 ⟨_, pure (fun k => (u k).1) fun k => (u k).2⟩
  have all (v : Fin p → X ⊗[ZMod p] Y) : ∃ y, ι y ^ p = ∏ k, ι (v k) := (Submodule.Quotient.mk_eq_zero N).1 (DFunLike.congr_fun z v)
  choose mean h using all
  exact ⟨mean, fun v w => inj (pow_inj p (by rw [h, pure])), _, _, c, r, ι.toAddMonoidHom, inj, h⟩

abbrev tensor : MeanSpace p := ⟨X ⊗[ZMod p] Y, (exists_tensor X Y).choose, (exists_tensor X Y).choose_spec.2⟩

theorem mean_tmul (v : Fin p → X) (w : Fin p → Y) : (tensor X Y).mean (fun k => v k ⊗ₜ w k) = X.mean v ⊗ₜ Y.mean w :=
  (exists_tensor X Y).choose_spec.1 v w

variable {X Y} in
def desc {Z : MeanSpace p} (f : X ⊗[ZMod p] Y →ₗ[ZMod p] Z) (h : ∀ v w, f (X.mean v ⊗ₜ Y.mean w) = Z.mean fun k => f (v k ⊗ₜ w k)) :
    tensor X Y ⟶ Z :=
  ⟨f, comm_of_span (X := tensor X Y) f _ (span_tmul X Y) fun _ => (congrArg f (mean_tmul X Y _ _)).trans (h _ _)⟩

variable (p) in
abbrev tensorF : MeanSpace p × MeanSpace p ⥤ MeanSpace p where
  obj X := tensor X.1 X.2
  map {X Y} f := desc (Z := tensor Y.1 Y.2) (TensorProduct.map f.1.f f.2.f) fun v w => by
    rw [map_tmul, f.1.comm, f.2.comm, ← mean_tmul]; rfl
  map_id _ := Hom.ext (ext' fun _ _ => rfl)
  map_comp _ _ := Hom.ext (ext' fun _ _ => rfl)

end MeanSpace
end ArtinAllFields.GammaSpaceModel.Witt
