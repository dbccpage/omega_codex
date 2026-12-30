import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.WideTori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Expansion
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}

theorem IsWide.exists_expand [IsDomain Λ] [CharZero Λ] {k₀ k : Type} [Field k₀] [Field k] {x : 𝔸 D.B Λ S →+* k₀} {γ}
    (h : IsWide x γ) (i : BoundaryRing D Λ →+* k) (hi : RingHom.ker i = lineIdeal D Λ) (κ : D.GK → Λ)
    (F : 𝔸 D.B Λ S →+* Iwasawa (BoundaryRing D Λ) (Torus D.K.toSubgroup S.S))
    (h1 : ∀ a, F (algebraMap Λ _ a) = algebraMap _ _ (algebraMap Λ (BoundaryRing D Λ) a))
    (h2 : ∀ g, F (univ D.B Λ S g) = algebraMap (BoundaryRing D Λ) _ (κ g • ((edgeΓ D).univ Λ (D.toΓ g)).1) * Iwasawa.of _ (toTorus _ S.S g))
    (h0 : ∃ F₀ : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* Iwasawa (Iwasawa Λ D.Γ) (Torus D.K.toSubgroup S.S),
      ∀ a, F (algebraMap _ _ a) = Iwasawa.mapCoeff _ (algebraMap _ _) (F₀ a)) :
    ∃ (n : ℕ) (η : Torus D.K.toSubgroup S.S →* (MvPowerSeries (Fin n) Λ)ˣ)
      (E : Iwasawa (BoundaryRing D Λ) (Torus D.K.toSubgroup S.S) →ₐ[BoundaryRing D Λ] MvPowerSeries (Fin n) (BoundaryRing D Λ)),
      (∀ g, (η g).1.constantCoeff = 1 ∧ E (Iwasawa.of _ g) = (η g).1.map (algebraMap _ _)) ∧
      (∀ g, η (toTorus _ S.S g) = 1 ↔ chi x g = 1) ∧
      ((∀ g, chi x g = 1 → κ g = 1) → (∀ f, (E (F f)).map i = 0 ↔ x f = 0) ∧
        ∀ (a : k) f g, x g ≠ 0 → a • (E (F g)).map i = (E (F f)).map i →
          ∃ u v : Λ, v ≠ 0 ∧ a * i (algebraMap _ _ v) = i (algebraMap _ _ u)) := by
  have c g : chi x g = 1 ↔ x ((S.edge D.B).univ Λ (toTorus _ S.S g)) = 1 := Units.ext_iff
  have s : Function.Surjective (toTorus D.K.toSubgroup S.S) := toTorus_surjective
  have l g : (S.edge D.B).ℓ (toTorus _ S.S g) = .ofAdd (D.B.ell g) := Base.HasEll.ellOn_apply g
  simp only [c]
  refine Edge.exists_expand (E := S.edge D.B) (EΓ := edgeΓ D) (toTorus D.K.toSubgroup S.S).toMonoidHom D.toΓ.toMonoidHom s κ F h0 h1
    (fun g => by rw [← Algebra.smul_def (κ g)]; exact h2 g) Quot.mk_surjective (BoundaryRing.pow_mem D) (fun g => (l g).trans (BoundaryRing.ℓ_toΓ g).symm) x
    (s.forall.2 fun g k => by rw [l, h.ell g ((c g).2 k)]; rfl) ?_ i hi
  rw [h.ker, Iwasawa.augIdeal, Ideal.map_span, ← s.image_preimage {g | x ((S.edge D.B).univ Λ g) = 1}, Set.image_image, Set.image_image]
  simp only [c, map_sub, map_one]; rfl

end ArtinSoluble.L.Rep
