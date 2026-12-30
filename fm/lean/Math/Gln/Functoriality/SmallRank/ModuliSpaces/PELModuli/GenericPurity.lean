import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ActionOnTriples
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
namespace LevelGroupFixedPoints

theorem proj_proper {R : Type} [CommRing R] {X : SmallScheme₄} {f : X ⟶ Sp R} (h : IsProj f) : IsProper f := by
  obtain ⟨m, ι, hf, rfl⟩ := h
  infer_instance

theorem sC_inj (c : UnitaryAlgebraSetting) : Function.Injective (sC c.k c.I.φ) := by
  refine (c.I.φ.injective).comp ((algebraMap c.k Qb).injective.comp ?_)
  exact RingOfIntegers.coe_injective

theorem isPullback_id_specMap_id {X : SmallScheme₄} (f : X ⟶ Sp ℂ) : IsPullback (𝟙 X) f f (spm (RingHom.id ℂ)) := by
  have e : spm (RingHom.id ℂ) = 𝟙 _ := by simp [spm]
  rw [e]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem step (se : ShEx) (hm : HeckeMap) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) (c : UnitaryAlgebraSetting) {i : Lev c.D}
    (S : Sh i (sC c.k c.I.φ)) (hP : ∀ (i : Lev c.D) (S : Sh i (sC c.k c.I.φ)), IsProper S.f) {p p' : c.ComplexInfiniteLevelPoint}
    {o o' : NaiveModuliObject₂ i ℂ} {δ : c.D.G} (hr : Rel δ p p') (hL : IsImageAtLevel₂ i p o) (hL' : IsImageAtLevel₂ i p' o') {x x' : Sp ℂ ⟶ S.X}
    (hx : x ≫ S.c = S.pt (RingHom.id ℂ) o) (hx' : x' ≫ S.c = S.pt (RingHom.id ℂ) o') (d : ℕ)
    (hd : IsSmoothOfDimAt S.f d x) : IsSmoothOfDimAt S.f d x' := by
  have hs := sC_inj c
  obtain ⟨M, hM, hK⟩ := conj_lvl i δ
  obtain ⟨S₂⟩ := HeckeMaps.nonempty_shimuraModel se hs (i.full M hM)
  obtain ⟨a₁, ha₁, -, ea₁, -⟩ := hm c.k c.D ℂ _ hs hP (i.full M hM) i 1 S₂ S
    (fun a ha => by simpa using (hK a ha).1)
  obtain ⟨a₂, ha₂, -, ea₂, -⟩ := hm c.k c.D ℂ _ hs hP (i.full M hM) i δ S₂ S (fun a ha => (hK a ha).2)
  obtain ⟨o₂, hL₂⟩ := en c.k c.D ℂ _ (i.full M hM) p
  have hdis : IsUnit (sC c.k c.I.φ c.D.dis) := (HeckeMaps.ok hs i).2.2
  have hadm : o₂.Adm (sC c.k c.I.φ) := ((lc c.k c.D ℂ _ (i.full M hM) hdis).1 o₂).2 ⟨p, hL₂⟩
  obtain ⟨y, hy⟩ := (S₂.adm (RingHom.id ℂ) o₂ Function.injective_id).2 hadm
  have c1 : y ≫ a₁ ≫ S.c = S.pt (RingHom.id ℂ) o :=
    ha₁.2 ℂ (RingHom.id ℂ) p p o₂ o y ((rc c.k c.D ℂ _).1 p) hL₂ hL hy
  have c2 : y ≫ a₂ ≫ S.c = S.pt (RingHom.id ℂ) o' :=
    ha₂.2 ℂ (RingHom.id ℂ) p p' o₂ o' y hr hL₂ hL' hy
  have := S.cl
  have e1 : x = y ≫ a₁ := (cancel_mono S.c).1 (by rw [hx, Category.assoc, c1])
  have e2 : x' = y ≫ a₂ := (cancel_mono S.c).1 (by rw [hx', Category.assoc, c2])
  have := (HeckeMaps.shimuraModel_locallyOfFiniteType_isSeparated₂ S).2
  rw [e1] at hd
  rw [e2]
  exact isSmoothOfDimAt_transfer a₁ a₂ ha₁.1 ha₂.1 y d hd

theorem core (se : ShEx) (hm : HeckeMap) (gf : GenFib) (pe : PerEx) (ra : RealApp) (pu : Pure) (ui : UnIff)
    (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) (c : UnitaryAlgebraSetting) (i : Lev c.D) (S : Sh i (sC c.k c.I.φ)) :
    ∀ Z ∈ irreducibleComponents S.X, ((c.D.N - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
  have hs := sC_inj c
  have hP : ∀ (i : Lev c.D) (S : Sh i (sC c.k c.I.φ)), IsProper S.f :=
    fun i S => proj_proper (gf c ℂ _ hs i S)
  obtain ⟨P, β, x, h1, h2, -⟩ := pe c i ℂ _ S (RingHom.id ℂ) S.X S.f (𝟙 _) Function.injective_id
    (RingHom.id_comp _) (HeckeMaps.ok hs i) (isPullback_id_specMap_id S.f)
  have := (HeckeMaps.shimuraModel_locallyOfFiniteType_isSeparated₂ S).1
  have := hP i S
  have := S.red
  refine pu S.X S.f c.D.N P
    (fun j => {g | ∃ γ : c.Bˣ, star (γ : c.B) * β j * γ = β j ∧ g = (c.I.ψ (γ : c.B))ᵀ}) ?_ ?_
  · rintro j _ ⟨γ, hγ, rfl⟩ v hv
    have hv' : (c.I.ψ (γ : c.B))ᵀ *ᵥ v ∈ UnitarySimilitudeShimura.Neg (P.Q j) := by
      rw [(h1 j).1] at hv ⊢
      exact neg_pres hγ hv
    refine ⟨hv', fun d hd => ?_⟩
    obtain ⟨τ, p, o, hβ, hx, hu, hU, hL, hpt⟩ := h2 j v hv
    obtain ⟨τ', p', o', hβ', hx', hu', hU', hL', hpt'⟩ := h2 j _ hv'
    obtain ⟨ν, hν⟩ := τ.sim
    have hγ' : star (γ : c.B) * τ.β * γ = τ.β := by rw [hβ]; exact hγ
    let δ₁ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C := ⟨τ.x⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x, ⟨1, similitude_conj_of_star_mul_mul_eq hγ' τ.x hν⟩⟩
    have hH : τ'.Hom τ γ 1 ((c.b.eG (c.b.eG.symm δ₁)).1) := by
      rw [MulEquiv.apply_symm_apply]
      refine tri_hom hγ' (hβ'.trans hβ.symm) (hx'.trans hx.symm) ?_ rfl
      rw [hu, ← hu', hβ', hβ]
    have hr : Rel (c.b.eG.symm δ₁) p p' := ((ui c).1 p' p τ' τ _ hU' hU).2 ⟨γ, 1, hH⟩
    simp only [Category.id_comp] at hpt hpt'
    exact step se hm lc en rc c S hP hr hL hL' hpt hpt' d hd
  · intro j v hv
    obtain ⟨τ, -, -, hβ, -⟩ := h2 j v hv
    have hQ : UnitarySimilitudeShimura.Neg (P.Q j) = UnitarySimilitudeShimura.Neg (-(c.I.ψ ((τ.β⁻¹ : c.Bˣ) : c.B))ᵀ) := by rw [(h1 j).1, hβ]
    rw [hQ] at hv ⊢
    refine (ra c τ v hv).trans (closure_mono ?_)
    rintro _ ⟨γ, hγ, z, hz, rfl⟩
    exact ⟨_, ⟨γ, by rw [← hβ]; exact hγ, rfl⟩, z, hz, rfl⟩

end LevelGroupFixedPoints

theorem genericPurity_of_hypotheses (se : ShEx) (sf : ShField) (hm : HeckeMap) (gf : GenFib) (pe : PerEx) (ra : RealApp)
    (pu : Pure) (ui : UnIff) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) : GenPure := by
  intro c i S
  obtain ⟨S', -, -, -, -, -, hdim⟩ := sf c.k c.D i c.k ℂ (c.I.φ.comp (algebraMap c.k Qb)) _ S
    RingOfIntegers.coe_injective
  exact hdim _ (LevelGroupFixedPoints.core se hm gf pe ra pu ui lc en rc c i S')

end UnitaryShimuraModels
