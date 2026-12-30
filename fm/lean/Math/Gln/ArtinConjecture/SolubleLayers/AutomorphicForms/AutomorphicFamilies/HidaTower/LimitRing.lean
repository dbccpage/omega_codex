import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerSatakeParameters
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
open scoped TensorProduct
noncomputable section
namespace ArtinSoluble.X.Fr.TowHida
open ArtinGalois.Z (WittExtendedSubring Geo)
open Iwasawa
variable {p : ℕ} [Fact p.Prime] {A W S C : Type} [CommRing A] [CommRing S] [CommRing C] [CommGroup W] [TopologicalSpace W]

theorem exists_proj {f g : Iwasawa A W →+* C} (a : ∀ o : A, f (algebraMap A _ o) = g (algebraMap A _ o)) (b : ∀ w, f (of A w) = g (of A w))
    {U : OpenSubgroup W} (z : Level A U) : ∃ x, proj U x = z ∧ f x = g x := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ h k =>
    obtain ⟨x, rfl, h⟩ := h
    obtain ⟨y, rfl, k⟩ := k
    exact ⟨x + y, by simp [h, k]⟩
  | single w o =>
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨algebraMap A _ o * of A w, by simp, by rw [map_mul, map_mul, a, b]⟩

variable (p) in
theorem exists_factor [IsFiniteZpModule p W] [PComplete p A] (f : Iwasawa A W →+* C) {U : OpenSubgroup W} (h : ∀ w ∈ U, f (of A w) = 1) :
    ∃ k : Level A U →+* C, ∀ x, k (proj U x) = f x :=
  ⟨(proj (A := A) U).toRingHom.liftOfSurjective (fun z => (exists_proj (f := f) (fun _ => rfl) (fun _ => rfl) z).imp fun _ => And.left)
    ⟨f, (ker_proj (p := p) U).trans_le (Ideal.span_le.2 (by rintro _ ⟨w, m, rfl⟩; simp [h w m]))⟩,
    fun x => RingHom.liftOfRightInverse_comp_apply (proj (A := A) U).toRingHom _ _ _ x⟩

variable (p) in
theorem eq_of_level [IsFiniteZpModule p W] [PComplete p A] (f g : Iwasawa A W →+* C) {U : OpenSubgroup W} (h : ∀ w ∈ U, g (of A w) = 1)
    (a : ∀ o : A, f (algebraMap A _ o) = g (algebraMap A _ o)) (b : ∀ w, f (of A w) = g (of A w)) (x) : f x = g x := by
  obtain ⟨k, hk⟩ := exists_factor p g h
  obtain ⟨l, hl⟩ := exists_factor p f fun w m => (b w).trans (h w m)
  obtain ⟨y, e, s⟩ := exists_proj a b (proj U x)
  rw [← hk, ← hl, ← e, hk, hl, s]

theorem exists_open [IsFiniteZpModule p W] (μ : W →* (PadicAlgCl p)ˣ) (c : Continuous fun w => (μ w : PadicAlgCl p)) (f : IsOfFinOrder μ) :
    ∃ U : OpenSubgroup W, ∀ w ∈ U, μ w = 1 := by
  obtain ⟨n, n0, e⟩ := f.exists_pow_eq_one
  have o := (((Polynomial.nthRootsFinset n (1 : PadicAlgCl p)).finite_toSet.subset (t := _ \ {1}) fun _ h => h.1).isClosed.isOpen_compl).preimage c
  refine ⟨⟨μ.ker, μ.ker.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (o.mem_nhds (by simp)) fun w h => ?_)⟩, fun _ => id⟩
  exact Units.ext (not_not.1 fun k => h ⟨(Polynomial.mem_nthRootsFinset n0 _).2 (congrArg Units.val (DFunLike.congr_fun e w)), k⟩)

theorem exists_tensor {O R : Type} [CommRing O] [CommRing R] [Algebra O A] [Algebra O R] (e : S →+* R) (s : Function.Surjective e) (i : A →+* C) (θ : S →+* C)
    (k : RingHom.ker e ≤ RingHom.ker θ) (h : ∀ o : O, ∃ x, e x = algebraMap O R o ∧ θ x = i (algebraMap O A o)) :
    ∃ T : A ⊗[O] R →+* C, ∀ o x, T (o ⊗ₜ e x) = i o * θ x := by
  obtain ⟨l, hl⟩ : ∃ l : R →+* C, ∀ x, l (e x) = θ x := ⟨e.liftOfSurjective s ⟨θ, k⟩, e.liftOfRightInverse_comp_apply _ _ _⟩
  let _ := (i.comp (algebraMap O A)).toAlgebra
  exact ⟨(Algebra.TensorProduct.productMap (R := O) ⟨i, fun _ => rfl⟩ ⟨l, fun o => let ⟨x, a, b⟩ := h o; (congrArg l a.symm).trans ((hl x).trans b)⟩).toRingHom,
    fun o x => congrArg (i o * ·) (hl x)⟩

variable {B : Z.Base p} {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx} (𝒯 : ArtinGalois.ZZ.Tower G) (e : ∀ j, S →+* (𝒯.D j).R)
  (sur : ∀ j, Function.Surjective (e j)) (tr : ∀ j a, 𝒯.tr j (e (j + 1) a) = e j a)
include sur tr

theorem indep {j k} (T : WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R →+* C) (T' : WittExtendedSubring G.O ⊗[G.O] (𝒯.D k).R →+* C) (h : ∀ o x, T (o ⊗ₜ e j x) = T' (o ⊗ₜ e k x))
    (a : 𝒯.Lim) : T (a.1 j) = T' (a.1 k) := by
  wlog le : j ≤ k generalizing j k
  · exact (this T' T (fun o x => (h o x).symm) (by omega)).symm
  induction le using Nat.decreasingInduction with
  | self =>
    induction a.1 k using TensorProduct.induction_on with
    | zero => rw [T.map_zero, T'.map_zero]
    | tmul o r => obtain ⟨x, rfl⟩ := sur k r; exact h o x
    | add _ _ u v => rw [T.map_add, T'.map_add, u, v]
  | of_succ j _ ih =>
    exact (congrArg T (Subring.mem_iInf.1 a.2 j)).symm.trans
      (ih (T.comp (Algebra.TensorProduct.map (AlgHom.id G.O (WittExtendedSubring G.O)) (𝒯.tr j)).toRingHom) fun o x => by rw [← h, ← tr j]; rfl)

set_option maxHeartbeats 1000000 in
theorem exists_lim (i : WittExtendedSubring G.O →+* A) (θ : S →+* Iwasawa A W) (ker : ∀ U, ∃ j, RingHom.ker (e j) ≤ RingHom.ker ((proj U).toRingHom.comp θ))
    (alg : ∀ j (o : G.O), ∃ x, e j x = algebraMap G.O _ o ∧ θ x = algebraMap A _ (i (algebraMap G.O _ o))) :
    ∃ Φ : 𝒯.Lim →+* Iwasawa A W, ∀ U j, RingHom.ker (e j) ≤ RingHom.ker ((proj U).toRingHom.comp θ) →
      ∃ T : WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R →+* Level A U, (∀ o x, T (o ⊗ₜ e j x) = algebraMap A _ (i o) * proj U (θ x)) ∧ ∀ a, proj U (Φ a) = T (a.1 j) := by
  have (U j) (k : RingHom.ker (e j) ≤ RingHom.ker ((proj U).toRingHom.comp θ)) :
      ∃ T : WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R →+* Level A U, ∀ o x, T (o ⊗ₜ e j x) = algebraMap A _ (i o) * proj U (θ x) :=
    by
    obtain ⟨T, hT⟩ := exists_tensor (O := G.O) (e j) (sur j) ((algebraMap A (Level A U)).comp i) ((proj U).toRingHom.comp θ) k fun o => by
      obtain ⟨x, a, b⟩ := alg j o
      exact ⟨x, a, by rw [RingHom.comp_apply, RingHom.comp_apply, b]; exact (proj (A := A) U).commutes _⟩
    exact ⟨T, hT⟩
  choose T hT using this
  choose j hj using ker
  refine ⟨limitHom (fun U => (T U _ (hj U)).comp ((Pi.evalRingHom _ (j U)).comp 𝒯.Lim.subtype)) fun a U V h => ?_,
    fun U k hk => ⟨T U k hk, hT U k hk, indep 𝒯 e sur tr (T U _ (hj U)) _ fun o x => by rw [hT, hT]⟩⟩
  exact indep 𝒯 e sur tr ((transition A h).toRingHom.comp (T U _ (hj U))) (T V _ (hj V)) (fun o x => by
    rw [RingHom.comp_apply, hT, hT, map_mul]; exact congrArg₂ _ ((transition A h).commutes _) (transition_proj h _)) a
end ArtinSoluble.X.Fr.TowHida
