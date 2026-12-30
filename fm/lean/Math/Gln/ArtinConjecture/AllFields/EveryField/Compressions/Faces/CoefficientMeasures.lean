import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.NormRelation
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble.CA Gal RankInduction₂ Purity₃ Filter IsLocalRing
open Pat (OO)
open MC (𝔸 co)
open LocalAtP (meas)
variable {p : ℕ} [Fact p.Prime] {W B R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing B] [IsCNL B] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b m : ℕ} {S T T' : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}
variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} (dp : S.IsDeep) {t : Test} {g : 𝕋 (OO W) D.K n →+* B} [IsLocalHom g] {j : B →+* R}
  (inj : Function.Injective j) (un : IsUnit (p : R)) {val : (𝔱.fr n S).Ops 𝔱.𝔫 → R} (h : (𝔱.fr n S).Has (t.tower n b S 𝔱) (j.comp g) val)
  {κ : 𝔷.Kind} (l : 𝔷.X κ ⊔ S ≤ T) {K : R}
include dp inj un h l

theorem has_meas {a : LocalAtP.Meas B T.LevelClassGroup} (e : ∀ c, j (a c) = K * val (coef n S 𝔷 κ T c)) : ∃ μ, meas μ = a := by
  obtain ⟨r, x, t⟩ := FiniteModuleMeasureLift.tame dp un h l
  obtain ⟨μ, k⟩ := t.exists_meas inj (K := K) (b := fun U g k => a (U, g, k)) fun U g k => e (U, g, k)
  exact ⟨μ, funext fun _ => k _ _ _⟩

theorem has_norm (curve : κ.1 ≠ none) (le : T ≤ T') (deep : T.DeepLE T') {q : TamePrime D.K} (new : T'.primes \ T.primes = {q.1}) {μ : 𝔸 B T'.LevelClassGroup}
    (e : ∀ c, j (meas μ c) = K * val (coef n S 𝔷 κ T' c)) : Divides j (eulerAt κ.2 g T q) (MC.down le μ) :=
  FiniteModuleMeasureLift.norm dp un h l (K := K) le deep (by simpa only [Finset.ext_iff, Finset.mem_sdiff, Finset.mem_singleton] using new) fun U g k => e (U, g, k)

end ArtinAllFields.EF.Rat.CompressionFaces
