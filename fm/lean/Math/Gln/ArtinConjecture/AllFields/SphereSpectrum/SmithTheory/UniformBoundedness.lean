import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Boundedness.ArithmeticGroups
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch ArtinAllFields.Cx

theorem exists_bdd_one (N s D : ℕ) : ∃ b, ∀ (p : ℕ) [Fact p.Prime] (L R Q : Type) [Field L] [NumberField L] [CommRing R] [Finite Q] (Y : Side p L)
    (S : Set (Pl L)) (θ : Torus N L →* Equiv.Perm Q) (χ : Torus N L →* Rˣ), IsLev p S → (p : R) = 0 → S.ncard ≤ s → deg L ≤ D → Smooth S θ →
    IsNeatAction p S θ → Bdd (1 : Module.End R (Y.sys (inducedCoefficientModule Y S θ χ) .univ).Ch) b := by
  obtain ⟨b, dim⟩ := Bd.exists_hasDim N s D
  refine ⟨b + 3 + 0, fun p _ L R Q _ _ _ fin Y S θ χ lev char u v sm nt => ?_⟩
  have h : Bd.IsAut b Y S (1 : RingAut L) θ 1 χ := ⟨lev, fin, sm, one_pow _, one_pow _, by rw [gal_one]; exact Bd.isOver_id,
    fun t => by rw [gal_one, Bd.ideleMap_id']; rfl, char, dim Y lev u v⟩
  convert h.bdd_sys 0 (fun Γ _ E γ a q o e => ⟨1, ?_⟩) nt
  · have im : (Y.sys (inducedCoefficientModule Y S θ χ) .univ).IsMap (Y.sys (inducedCoefficientModule Y S θ χ) .univ) id id id := ⟨by simp, fun _ _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
    rw [galoisChainAction, show vertexEmbeddingMap (N := N) (gal L (1 : RingAut L)) = id from funext vertexEmbeddingMap_id,
      show galFn (K := L) (N := N) (1 : RingAut L) (fun w : Q → R => w ∘ (1 : Equiv.Perm Q).symm) = id from funext₂ fun f a => congrArg f (adelicGeneralLinearMap_id a)]
    exact Sys.hom_ext fun s _ f m => by rw [im.map_of m]; simp
  · rw [Commute.mul_pow (a := E.ι γ) (E.conj γ).symm, E.pow, mul_one, ← map_pow, map_eq_one_iff _ E.inj] at o
    rw [gal_one, adelicGeneralLinearMap_id] at e
    rw [nt.eq_one o e, map_one, mul_one]

theorem exists_bdd (N s D r : ℕ) : ∃ b, ∀ {p : ℕ} [Fact p.Prime] {K L R G Q Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R]
    [Group G] [MulSemiringAction G L] {X : Side p K} {T} {Y : Side p L} {S i} {σ : G} {θ₀ θ} {m : Q₀ → Q} {n} {χ₀ : Torus N K →* Rˣ} {χ : _ →* Rˣ},
    IsFix X T Y S i σ θ₀ θ m n → IsRes T S i σ χ₀ χ → IsNeatAction p S θ → (p : R) = 0 → S.ncard ≤ s → deg L ≤ D →
    Bdd (galoisChainAction σ n (Y.sys (inducedCoefficientModule Y S θ χ) .univ)) b ∧ ∀ [MulSemiringAction G K] {B : BuildingTube N K G} {U}, (∀ a : K, σ • a = a) → B.IsGood X T r →
      B.IsTube Y S i σ U n θ → Bdd (B.galTube Y i σ U (inducedCoefficientModule Y S θ χ) n) b := by
  obtain ⟨b, dim⟩ := Bd.exists_hasDim N s D
  refine ⟨b + 3 + r, ?_⟩
  intro p _ K L R G Q Q₀ _ _ _ _ _ _ _ X T Y S i σ θ₀ θ m n χ₀ χ h res nt char u v
  have lev := h.layer.up.toIsLev
  have k : Bd.IsAut b Y S σ θ n χ := ⟨lev, h.finite, h.smooth, orderOf_dvd_iff_pow_eq_one.1 h.layer.order.dvd, h.pow, h.gal, res.gal, char, dim Y lev u v⟩
  exact ⟨k.bdd_sys r (fun Γ _ E γ _ _ o _ => Bd.hilbert E h.layer.order h.layer.fixed o) nt,
    fun triv good tb => k.bdd_tube (fun a => (h.layer.fixed.range _).1 ⟨a, rfl⟩ ⟨σ, Subgroup.mem_zpowers σ⟩) triv good tb nt⟩

end ArtinAllFields.SphereSpectrum.SmithTheory
