import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtinGalois.StrongArtin
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StrongArtinGaloisFamilies
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem sat_mul {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F} {ψ : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ}
    (c : ℂ) (h : RamanujanSelberg.Sat v ψ a) : RamanujanSelberg.Sat v (fun g => c * ψ g) a := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun k hk g => by simp only [h2 k hk g], fun ϖ hϖ i hi g => ?_⟩
  have := h3 ϖ hϖ i hi g
  unfold RamanujanSelberg.hecke at this ⊢
  beta_reduce
  rw [← mul_finsum_mem, this]
  ring

theorem sph_one (hk : HeckeCharacterRankOneForm) {F : Type} [Field F] [NumberField F] (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) : Sph χ.φ := by
  obtain ⟨n, pos, φ, cusp⟩ := χ
  simp only at hn
  subst hn
  obtain ⟨ξ, hξ, he⟩ := (hk F).2 φ cusp
  have hs := ((hk F).1 ξ hξ).2
  have : φ = fun g => φ 1 * (ξ (Matrix.GeneralLinearGroup.det g) : ℂ) := funext he
  show Sph φ
  rw [this]
  filter_upwards [hs] with v hv
  obtain ⟨a, ha⟩ := hv
  exact ⟨a, sat_mul _ ha⟩

theorem cast_tr {x : LocalCorrespondence.LF} {a b : ℕ} (h : a = b) (U : WD x a) : (h ▸ U : WD x b).tr = U.tr := by
  subst h; rfl

theorem cast_N {x : LocalCorrespondence.LF} {a b : ℕ} (h : a = b) (U : WD x a) (hU : U.N = 0) : (h ▸ U : WD x b).N = 0 := by
  subst h; exact hU

theorem iso_tr {x : LocalCorrespondence.LF} {n : ℕ} {U V : WD x n} (h : U.Iso V) : U.tr = V.tr := by
  obtain ⟨X, -, hX⟩ := h
  funext w
  simp only [WD.tr]
  have h1 : V.ρ w = X.val * U.ρ w * (X⁻¹).val := by
    rw [← hX w, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [h1, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem trace_eq_of_family_iso {F : Type} [Field F] [NumberField F] {φ ψ : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) (v : RamanujanSelberg.Pl F) :
    (φ.fin v).tr = (ψ.fin v).tr := by
  obtain ⟨-, h, hv⟩ := h
  rw [← cast_tr h]
  exact iso_tr (hv v)

theorem nrm_zero {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.nrm (0 : ℂ) w = 1 := by
  simp [LocalCorrespondence.LF.nrm]

theorem under_self {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) :
    (letI : Algebra (𝓞 F) (𝓞 F) := NumberField.inst_ringOfIntegersAlgebra F F; w.under (𝓞 F)) = w := by
  ext x
  exact Iff.rfl

theorem inertiaDeg_self {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) :
    (letI : Algebra (𝓞 F) (𝓞 F) := NumberField.inst_ringOfIntegersAlgebra F F; w.asIdeal.inertiaDeg (𝓞 F)) = 1 := by
  letI : Algebra (𝓞 F) (𝓞 F) := NumberField.inst_ringOfIntegersAlgebra F F
  have : IsScalarTower (𝓞 F) (𝓞 F) (𝓞 F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : w.asIdeal.LiesOver w.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal (under_self w)).symm⟩
  have h := Ideal.inertiaDeg_tower (R := 𝓞 F) (S := 𝓞 F) (r := w.asIdeal) (q := w.asIdeal)
  have hp : 0 < w.asIdeal.inertiaDeg (𝓞 F) := ArtinGaloisProofs.WeakTransferDataEquality.deg_pos (F := F) (K := F) w
  have h2 : w.asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = w.asIdeal.inertiaDeg (𝓞 F) * 1 := by
    rw [mul_one]; exact h.symm
  exact Nat.eq_of_mul_eq_mul_left hp h2

theorem ind_id (F : Fld) [NumberField F] (b : Dat F) : (letI := ArtinGalois.Top.alg (le_refl F); ind F b) = b := by
  funext v m
  have e : (letI := ArtinGalois.Top.alg (le_refl F); ind F b) v m = (@ind F F _ _ _ _ (Algebra.id F) b) v m := rfl
  rw [e]
  unfold ind
  letI : Algebra (𝓞 F) (𝓞 F) := NumberField.inst_ringOfIntegersAlgebra F F
  have hs : {w : RamanujanSelberg.Pl F | w.under (𝓞 F) = v} = {v} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    rw [under_self]
  rw [hs, finsum_mem_singleton]
  rw [inertiaDeg_self]
  simp

end ArtinGaloisProofs.StrongArtinGaloisFamilies
