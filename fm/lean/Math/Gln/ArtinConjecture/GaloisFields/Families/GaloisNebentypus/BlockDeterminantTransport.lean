import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.DoubleCosetRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LevelStability02
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightPart
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisNebentypusLocal
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

section cont
variable {K : Type} [Field K] [NumberField K] {w w' : HeightOneSpectrum (𝓞 K)}

theorem iso_cont (φ : w.adicCompletion K ≃+* w'.adicCompletion K) : Continuous φ := by
  have hc : Continuous (φ.toAddEquiv.toAddMonoidHom) := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero (w.adicCompletion K) (WithZero (Multiplicative ℤ))).tendsto_iff
      (Valued.hasBasis_nhds_zero (w'.adicCompletion K) (WithZero (Multiplicative ℤ)))]
    intro γ _
    have h0 := (Valuation.restrict_lt_iff_lt_embedding
      (v := (Valued.v : Valuation (w'.adicCompletion K) (WithZero (Multiplicative ℤ)))) (x := 0) (g := γ.1)).1
      (by rw [map_zero]; exact zero_lt_iff.2 γ.ne_zero)
    rw [map_zero] at h0
    obtain ⟨k, hk⟩ := ArtinGaloisProofs.NebentypusWeightPart.exists_exp_lt h0.ne'
    obtain ⟨π, hπ⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_unif w
    have hvk : Valued.v (π ^ k) = WithZero.exp (-(k : ℤ)) := by
      rw [map_pow, hπ, ← WithZero.exp_nsmul]; simp
    have hne : (Valued.v : Valuation (w.adicCompletion K) (WithZero (Multiplicative ℤ))).restrict (π ^ k) ≠ 0 := by
      intro h
      have := Valuation.embedding_restrict (v := (Valued.v : Valuation (w.adicCompletion K) (WithZero (Multiplicative ℤ)))) (π ^ k)
      rw [h, map_zero, hvk] at this
      exact WithZero.exp_ne_zero this.symm
    refine ⟨Units.mk0 _ hne, trivial, fun x hx => ?_⟩
    have hx' : (Valued.v : Valuation (w.adicCompletion K) (WithZero (Multiplicative ℤ))).restrict x <
        (Valued.v : Valuation (w.adicCompletion K) (WithZero (Multiplicative ℤ))).restrict (π ^ k) := hx
    have h1 : Valued.v x < Valued.v (π ^ k) := (Valuation.restrict_lt_iff _).1 hx'
    rw [hvk] at h1
    exact (Valuation.restrict_lt_iff_lt_embedding _).2 (lt_of_le_of_lt (ArtinGaloisProofs.LevelGaloisStability.map_le_exp φ h1.le) hk)
  exact hc
end cont

theorem reindex {α M : Type} [CommMonoid M] (S : Set α) (hS : S.Finite) (s : α → α)
    (hinj : Set.InjOn s S) (hmap : Set.MapsTo s S S) (f : α → M) :
    ∏ᶠ x ∈ S, f (s x) = ∏ᶠ x ∈ S, f x :=
  finprod_mem_eq_of_bijOn s ((hS.injOn_iff_bijOn_of_mapsTo hmap).1 hinj) (fun _ _ => rfl)

theorem choose_congr {α : Type} {p q : α → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x) (e : p = q) :
    hp.choose = hq.choose := by subst e; rfl

section places
variable {B : Base} {D : Datum B}

theorem src_inj (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) {w w1 w2 : RamanujanSelberg.Pl D.K}
    (φ1 : w.adicCompletion D.K ≃+* w1.adicCompletion D.K) (φ2 : w.adicCompletion D.K ≃+* w2.adicCompletion D.K)
    (h1 : ∀ g, a g w1 = φ1 (g w)) (h2 : ∀ g, a g w2 = φ2 (g w)) : w1 = w2 := by
  by_contra hne
  have e1 : a (a.symm (ArtinGaloisProofs.LevelGaloisStability.es w1 1)) w1 = 1 := by
    rw [RingEquiv.apply_symm_apply]; exact ArtinGaloisProofs.LevelGaloisStability.es_apply_self w1 1
  have e2 : a (a.symm (ArtinGaloisProofs.LevelGaloisStability.es w1 1)) w2 = 0 := by
    rw [RingEquiv.apply_symm_apply]; exact ArtinGaloisProofs.LevelGaloisStability.es_apply_of_ne w1 w2 (Ne.symm hne) 1
  rw [h1] at e1
  rw [h2] at e2
  have e3 : (a.symm (ArtinGaloisProofs.LevelGaloisStability.es w1 1)) w = 0 := φ2.injective (by rw [e2, map_zero])
  rw [e3, map_zero] at e1
  exact zero_ne_one e1

theorem liesOver_iff_of_galois_conjugate {γ : AbsGaloisRat} {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : ArtinGaloisProofs.LevelGaloisStability.Rel hγ w w') (x : RamanujanSelberg.Pl D.F) :
    PlaceLiesAbove w' x ↔ PlaceLiesAbove w x := by
  rw [ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK w' x, ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK w x, ArtinGaloisProofs.LevelGaloisStability.dnF hr]

def embEq {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) :
    {σ : w'.adicCompletion D.K →+* Ql B.p // Continuous σ} ≃ {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ} where
  toFun σ := ⟨σ.1.comp (φ : _ →+* _), σ.2.comp (iso_cont φ)⟩
  invFun σ := ⟨σ.1.comp (φ.symm : _ →+* _), σ.2.comp (iso_cont φ.symm)⟩
  left_inv σ := Subtype.ext (RingHom.ext fun x => by simp)
  right_inv σ := Subtype.ext (RingHom.ext fun x => by simp)

theorem fix_F {γ : AbsGaloisRat} (hγ : GalK D γ) (z : D.F) :
    gRes D γ hγ (IntermediateField.inclusion D.hFK z) = IntermediateField.inclusion D.hFK z :=
  Subtype.ext (ArtinGaloisProofs.LevelGaloisStability.mem_gal.1 hγ.1 _ z.2)

theorem isNorm_iff {γ : AbsGaloisRat} (hγ : GalK D γ) {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K)
    (hK : ∀ x : D.K, φ (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) {v : RamanujanSelberg.Pl D.F}
    (x : w.adicCompletion D.K) (y : v.adicCompletion D.F) :
    IsNorm (D := D) (φ x) y ↔ IsNorm (D := D) x y := by
  have hres : ∀ σ : {σ : w'.adicCompletion D.K →+* Ql B.p // Continuous σ},
      rs D.hFK ((embEq φ σ).1.comp (algebraMap D.K (w.adicCompletion D.K))) =
        rs D.hFK (σ.1.comp (algebraMap D.K (w'.adicCompletion D.K))) := by
    intro σ
    ext z
    show σ.1 (φ (algebraMap D.K _ (IntermediateField.inclusion D.hFK z))) =
      σ.1 (algebraMap D.K _ (IntermediateField.inclusion D.hFK z))
    rw [hK, fix_F hγ]
  unfold IsNorm
  refine forall_congr' fun τ => ?_
  rw [← finprod_comp_equiv (embEq φ)]
  have e : ∀ σ : {σ : w'.adicCompletion D.K →+* Ql B.p // Continuous σ},
      (∏ᶠ (_ : rs D.hFK ((embEq φ σ).1.comp (algebraMap D.K (w.adicCompletion D.K))) = τ.res), (embEq φ σ).1 x) =
      ∏ᶠ (_ : rs D.hFK (σ.1.comp (algebraMap D.K (w'.adicCompletion D.K))) = τ.res), σ.1 (φ x) := by
    intro σ
    rw [hres σ]
    rfl
  simp only [e]

theorem completion_equiv_fixes_base_field {γ : AbsGaloisRat} (hγ : GalK D γ) {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K)
    (hK : ∀ x : D.K, φ (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) (x : D.F) :
    φ (baseToCompletion (D := D) w x) = baseToCompletion (D := D) w' x := by
  rw [baseToCompletion, hK, fix_F hγ]; rfl

theorem residueClass_predicate_transport {γ : AbsGaloisRat} (hγ : GalK D γ) {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K)
    (hK : ∀ x : D.K, φ (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) {v : RamanujanSelberg.Pl D.F}
    (x : w.adicCompletion D.K) :
    ArtinGaloisProofs.NebentypusDeterminant.IsResidueClassOf w' v (φ x) = ArtinGaloisProofs.NebentypusDeterminant.IsResidueClassOf w v x := by
  funext r
  apply propext
  unfold ArtinGaloisProofs.NebentypusDeterminant.IsResidueClassOf
  refine exists_congr fun y => and_congr Iff.rfl ?_
  rw [← completion_equiv_fixes_base_field hγ φ hK, ← map_sub, ArtinGaloisProofs.LevelGaloisStability.map_lt_iff]

theorem lowerBlockDet_map {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) (k : ℕ)
    (G : GL (Fin D.N) (w'.adicCompletion D.K)) (g : GL (Fin D.N) (w.adicCompletion D.K))
    (h : ∀ i j, G.val i j = φ (g.val i j)) : lowerBlockDet D k G = φ (lowerBlockDet D k g) := by
  unfold lowerBlockDet
  show _ = φ.toRingHom _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [h]

theorem lowerBlockDet_map_transpose {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) (k : ℕ)
    (G : GL (Fin D.N) (w'.adicCompletion D.K)) (g : GL (Fin D.N) (w.adicCompletion D.K))
    (h : ∀ i j, G.val i j = φ (g.val j i)) : lowerBlockDet D k G = φ (lowerBlockDet D k g) := by
  unfold lowerBlockDet
  rw [← Matrix.det_transpose (Matrix.of fun i j : {i : Fin D.N // k ≤ i.val} => g.val i j)]
  show _ = φ.toRingHom _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [h]

end places
end ArtinGaloisProofs.GaloisNebentypusLocal
