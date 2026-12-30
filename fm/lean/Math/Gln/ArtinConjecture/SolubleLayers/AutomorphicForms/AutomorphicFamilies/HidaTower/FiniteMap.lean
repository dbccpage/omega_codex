import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.HidaTower.LimitRing
import Gln.ArtinConjecture.GaloisFields.Families.HidaTowers.ImageFiniteGraded
open scoped TensorProduct
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.Fr.TowHida
open ArtinGalois.Z (WittExtendedSubring Geo)
open Iwasawa
variable {p : ℕ} [Fact p.Prime] {O W W' Δ : Type} [CommRing O] [PComplete p O] [CommGroup W] [TopologicalSpace W] [IsFiniteZpModule p W]
  [CommGroup W'] [TopologicalSpace W'] [IsFiniteZpModule p W'] [CommGroup Δ] [Subsingleton Δ] (ν : W' →ₜ* W)

variable (p O W' Δ) in
def free (j : ℕ) : Ideal (MonoidAlgebra (Iwasawa O W') Δ) := Ideal.span ({x | ∃ h : W', x = (algebraMap (Iwasawa O W') (MonoidAlgebra (Iwasawa O W') Δ)) (of O (h ^ p ^ j)) - 1} ∪ {x | ∃ d : Δ, x = MonoidAlgebra.of (Iwasawa O W') Δ (d ^ p ^ j) - 1})

theorem exists_theta {A : Type} [CommRing A] (i : O →+* A) : ∃ θ : (MonoidAlgebra (Iwasawa O W') Δ) →+* Iwasawa A W,
    (∀ o, θ ((algebraMap (Iwasawa O W') (MonoidAlgebra (Iwasawa O W') Δ)) (algebraMap O _ o)) = algebraMap A _ (i o)) ∧ (∀ d w, θ (.single d (of O w)) = of A (ν w)) ∧
    (∀ U j, (∀ w, ν (w ^ p ^ j) ∈ U) → free p O W' Δ j ≤ RingHom.ker ((proj U).toRingHom.comp θ)) ∧
    ∀ (Y : Iwasawa A W →+* ℂ_[p]) (U : OpenSubgroup W) (g : (MonoidAlgebra (Iwasawa O W') Δ) →+* ℂ_[p]), (∀ w ∈ U, Y (of A w) = 1) →
      (∀ o, g ((algebraMap (Iwasawa O W') (MonoidAlgebra (Iwasawa O W') Δ)) (algebraMap O _ o)) = Y (algebraMap A _ (i o))) → (∀ w, g ((algebraMap (Iwasawa O W') (MonoidAlgebra (Iwasawa O W') Δ)) (of O w)) = Y (of A (ν w))) → ∀ x, Y (θ x) = g x := by
  obtain ⟨θ, h⟩ : ∃ θ : (MonoidAlgebra (Iwasawa O W') Δ) →+* Iwasawa A W, ∀ d x, θ (.single d x) = mapCoeff W i (push O ν x) :=
    ⟨((mapCoeff W i).comp (push O ν).toRingHom).comp (MonoidAlgebra.lift (Iwasawa O W') (Iwasawa O W') Δ 1).toRingHom, by simp⟩
  refine ⟨θ, by simp [h], by simp [h], fun U j k => Ideal.span_le.2 ?_, fun Y U g u a b => RingHom.congr_fun (f := Y.comp θ) (MonoidAlgebra.ringHom_ext (fun x => ?_) fun d => ?_)⟩
  · rintro _ (⟨w, rfl⟩ | ⟨d, rfl⟩)
    · replace k := (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).2 (k w)
      generalize w ^ p ^ j = w at k
      simp [h, k, ← MonoidAlgebra.one_def]
    · simp [h]
  · exact (eq_of_level p (g.comp (algebraMap (Iwasawa O W') (MonoidAlgebra (Iwasawa O W') Δ))) ((Y.comp θ).comp (algebraMap (Iwasawa O W') (MonoidAlgebra (Iwasawa O W') Δ))) (U := U.comap ν.toMonoidHom ν.continuous) (fun w m => by simpa [h] using u (ν w) m)
      (fun o => (a o).trans (by simp [h])) (fun w => (b w).trans (by simp [h])) x).symm
  · rw [Subsingleton.elim d 1, ← MonoidAlgebra.one_def, map_one, map_one]

theorem exists_map {B : Z.Base p} {star Mx} {G : Geo B star Mx} (t : ArtinGalois.ZZ.Tower G) (κ : O ≃+* G.O) (A : Subring ℂ_[p]) [PComplete p A] (le : WittExtendedSubring G.O ≤ A)
    (e : ∀ j, (MonoidAlgebra (Iwasawa O W') Δ) →+* (t.D j).R) (fi : ν.toMonoidHom.range.FiniteIndex)
    (fg : ∃ s : Finset ℂ_[p], (∀ t ∈ s, t ∈ A) ∧ ∀ x ∈ A, ∃ a : ℂ_[p] → ℂ_[p], (∀ t, a t ∈ WittExtendedSubring G.O) ∧ x = ∑ t ∈ s, a t * t)
    (sur : ∀ j, Function.Surjective (e j)) (ker : ∀ j, RingHom.ker (e j) = free p O W' Δ j) (tr : ∀ j a, t.tr j (e (j + 1) a) = e j a)
    (alg : ∀ j o, e j ((algebraMap (Iwasawa O W') (MonoidAlgebra (Iwasawa O W') Δ)) (algebraMap O _ o)) = algebraMap G.O _ (κ o)) :
    ∃ Φ : t.Lim →+* Iwasawa A W, Φ.Finite ∧ ∀ (Y : Iwasawa A W →+* ℂ_[p]) (U : OpenSubgroup W) (g : (MonoidAlgebra (Iwasawa O W') Δ) →+* ℂ_[p]), (∀ w ∈ U, Y (of A w) = 1) →
      (∀ o : A, Y (algebraMap A _ o) = o) → (∀ o, g ((algebraMap (Iwasawa O W') (MonoidAlgebra (Iwasawa O W') Δ)) (algebraMap O _ o)) = κ o) → (∀ w, g ((algebraMap (Iwasawa O W') (MonoidAlgebra (Iwasawa O W') Δ)) (of O w)) = Y (of A (ν w))) →
      ∃ (j : ℕ) (y : (t.D j).R →+* ℂ_[p]) (ev : WittExtendedSubring G.O ⊗[G.O] (t.D j).R →+* ℂ_[p]), y.comp (e j) = g ∧ (∀ o r, ev (o ⊗ₜ r) = o * y r) ∧ ∀ a, Y (Φ a) = ev (a.1 j) := by
  choose θ θa θo θk θv using exists_theta (p := p) (Δ := Δ) ν ((Subring.inclusion le).comp ((algebraMap G.O (WittExtendedSubring G.O)).comp κ.toRingHom))
  have lv (U : OpenSubgroup W) : ∃ j, ∀ w, ν (w ^ p ^ j) ∈ U := by
    simp only [map_pow]
    exact (IsFiniteZpModule.exists_pow_mem (p := p) U).imp fun _ h _ => h _
  choose Φ hΦ using exists_lim t e sur tr (Subring.inclusion le) θ (fun U => (lv U).imp fun j h => (ker j).trans_le (θk U j h))
    fun j => κ.surjective.forall.2 fun o => ⟨_, alg j o, θa o⟩
  replace hΦ := fun U j h => hΦ U j ((ker j).trans_le (θk U j h))
  refine ⟨Φ, ArtinGalois.ReachedDataRamification.towImFinD_holds p B star Mx G t O W' W Δ κ ν A le 1 e fi fg sur ker tr alg ⟨0, fun _ => Subsingleton.elim _ _⟩ Φ
    fun U j h _ => (hΦ U j h).imp fun T k => ⟨fun o w d => (k.1 _ _).trans (by rw [θo]; rfl), k.2⟩, fun Y U g u Ya a b => ?_⟩
  choose j hj using lv U
  choose T hT pr using hΦ U j hj
  choose k hk using exists_factor p Y u
  have v (o x) : k (T (o ⊗ₜ e j x)) = o * g x := by
    rw [hT, k.map_mul, ← (proj (A := A) U).commutes, hk, hk, Ya, θv Y U g u (fun o => by rw [a, Ya]; rfl) b]; rfl
  have v₁ (x) : k (T (1 ⊗ₜ e j x)) = g x := (v 1 x).trans (one_mul _)
  exact ⟨j, (k.comp T).comp (Algebra.TensorProduct.includeRight (R := G.O) (A := WittExtendedSubring G.O) (B := (t.D j).R)).toRingHom, k.comp T, RingHom.ext v₁,
    fun o => (sur j).forall.2 fun x => (v o x).trans (congrArg _ (v₁ x).symm), fun z => (hk _).symm.trans (congrArg k (pr z))⟩
end ArtinSoluble.X.Fr.TowHida
