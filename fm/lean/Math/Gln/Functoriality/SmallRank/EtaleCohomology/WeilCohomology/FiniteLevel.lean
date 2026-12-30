import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtComparison
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Product
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X Y : SmallScheme₂}
theorem good_of_smoothProper {R : Type} [CommRing R] (hl : IsUnit (l : R)) {f : X ⟶ Sp R} {d : ℕ} (h : UnitarySimilitudeShimura.SP d f) (n : ℕ) :
    Good (ZMod (l ^ (n + 1))) d f := by
  obtain ⟨h1, h2⟩ := h
  have hp : IsProj f := h2
  exact ⟨h1, hp.isProper, properBaseChange_of_isProj (n := l ^ (n + 1)) (by rw [Nat.cast_pow]; exact hl.pow _) hp⟩
theorem sp_pullback_snd_spm {R A : Type} [CommRing R] [CommRing A] {f : X ⟶ Sp R} {d : ℕ} (h : UnitarySimilitudeShimura.SP d f) (φ : R →+* A) :
    UnitarySimilitudeShimura.SP d (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ φ)) := by
  obtain ⟨h1, h2⟩ := h
  have hp : IsProj f := h2
  have hs := smoothOfRelativeDimension_isStableUnderBaseChange (n := d)
  refine ⟨hs.of_isPullback (IsPullback.of_hasPullback f (UnitarySimilitudeShimura.spectrumMap₂ φ)) h1, ?_⟩
  exact IsProj.bc hp φ (IsPullback.of_hasPullback f (specMapOfRingHom₂ φ))
theorem sp_comp_of_fe {R : Type} [CommRing R] {f : Y ⟶ Sp R} {d : ℕ} (h : UnitarySimilitudeShimura.SP d f) (c : X ⟶ Y) (hc : UnitarySimilitudeShimura.IsFiniteEtale c) :
    UnitarySimilitudeShimura.SP d (c ≫ f) := by
  obtain ⟨h1, M, i, hi, hif⟩ := h
  obtain ⟨c1, c2⟩ := hc
  refine ⟨?_, M, c ≫ i, ?_, by rw [Category.assoc, hif]⟩
  · have := (inferInstance : SmoothOfRelativeDimension (0 + d) (c ≫ f)); simpa using this
  · exact inferInstance
theorem TorsionEtaleCohomology.sub_zero (i : ℕ) : Subsingleton (TorsionEtaleCohomology l X 0 i) := ⟨fun a b => by
  have ha := TorsionEtaleCohomology.pow_smul 0 i a; have hb := TorsionEtaleCohomology.pow_smul 0 i b
  rw [pow_zero, one_smul] at ha hb; rw [ha, hb]⟩
theorem natCast_Qb_ne_zero : (l : Qb) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
def levelCohomologyEquiv (X : SmallScheme₂) (n i : ℕ) : TorsionEtaleCohomology l X n i ≃+ EtaleHypercohomology (done (ZMod (l ^ n)) X) i :=
  (cmp X n i).symm.trans (extCohomologyEquiv X _ i).toAddEquiv
theorem allFin_of_smoothProper {f : X ⟶ Sp Qb} {d : ℕ} (h : UnitarySimilitudeShimura.SP d f) : AllFin l X := by
  intro n i
  cases n with
  | zero => have := TorsionEtaleCohomology.sub_zero (l := l) (X := X) i; exact Finite.of_subsingleton
  | succ n =>
    have hg := good_of_smoothProper (l := l) (R := Qb) (natCast_Qb_ne_zero (l := l)).isUnit h n
    have := hg.finite (natCast_Qb_ne_zero (l := l)) (i : ℤ)
    exact Finite.of_equiv _ (levelCohomologyEquiv (l := l) X (n + 1) i).symm.toEquiv
theorem TorsionEtaleCohomology.torsionCohomology_subsingleton_of_SP {f : X ⟶ Sp Qb} {d : ℕ} (h : UnitarySimilitudeShimura.SP d f) (n i : ℕ) (hi : 2 * d < i) : Subsingleton (TorsionEtaleCohomology l X n i) := by
  cases n with
  | zero => exact TorsionEtaleCohomology.sub_zero i
  | succ n =>
    have hg := good_of_smoothProper (l := l) (R := Qb) (natCast_Qb_ne_zero (l := l)).isUnit h n
    have := hg.cd (natCast_Qb_ne_zero (l := l)) (one _ X) (i : ℤ) (by omega)
    exact (levelCohomologyEquiv (l := l) X (n + 1) i).injective.subsingleton
end EtaleCohomologyTheory
