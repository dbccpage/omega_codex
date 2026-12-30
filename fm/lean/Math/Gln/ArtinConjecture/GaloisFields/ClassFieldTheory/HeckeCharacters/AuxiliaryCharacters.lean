import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.Rigidity
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_markers
open ArtinGaloisProofs.HeckeCharacterOfForm
variable {F : Type} [Field F] [NumberField F]

theorem val_one (v : RamanujanSelberg.Pl F) (y : (v.adicCompletionIntegers F)ˣ) :
    Valued.v ((y : v.adicCompletionIntegers F) : v.adicCompletion F) = 1 := by
  have a := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (y : v.adicCompletionIntegers F).2
  have b := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((y⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F).2
  have c := congrArg (fun z : v.adicCompletionIntegers F => Valued.v (z : v.adicCompletion F)) y.mul_inv
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at c
  refine le_antisymm a ?_
  rw [← c]
  exact (mul_le_mul' le_rfl b).trans (mul_one _).le

theorem val_unit (v : RamanujanSelberg.Pl F) (k : (v.adicCompletion F)ˣ) (hk : Valued.v (k : v.adicCompletion F) = 1) :
    ∃ y : (v.adicCompletionIntegers F)ˣ, Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) y = k :=
  sub_unit (v.adicCompletionIntegers F).toSubring k ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hk.le)
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by rw [Units.val_inv_eq_inv_val, map_inv₀, hk, inv_one]))

theorem sat_of_triv (χ : (RamanujanSelberg.Ad F)ˣ →* Circle) (v : RamanujanSelberg.Pl F)
    (hv : ∀ k : (v.adicCompletion F)ˣ, Valued.v (k : v.adicCompletion F) = 1 → χ (uF v k) = 1) :
    ∃ a, RamanujanSelberg.Sat v (toG χ) a := by
  have hK : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, toG χ (g * RamanujanSelberg.finitePlaceEmbedding v k) = toG χ g := by
    rintro _ ⟨k, rfl⟩ g
    rw [gl1 k, map_diagonalUnit, formOfCharacter_mul]
    set u : (v.adicCompletion F)ˣ := Units.map _ (GeneralLinearGroup.det k) with hu
    have h1 : χ (uF v u) = 1 := hv u (val_one v (GeneralLinearGroup.det k))
    rw [show toG χ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 u)) = (χ (uF v u) : ℂ) from rfl, h1, Circle.coe_one, mul_one]
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
  refine ⟨{(χ (uF v π) : ℂ)}, rfl, hK, fun ϖ hϖ i hi g => ?_⟩
  interval_cases i
  · rw [hecke_cen v _ (fun k => by rw [diagonalUnit_zero]; simp) _ hK, diagonalUnit_zero]
    simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  · rw [hecke_cen v _ (scalarMatrix_mul_comm₆ _) _ hK, formOfCharacter_mul]
    have hu : Valued.v ((π⁻¹ * ϖ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hπ, hϖ]
      exact inv_mul_cancel₀ (by simp)
    have e2 : uF v ϖ = uF v π * uF v (π⁻¹ * ϖ) := by
      rw [uF, uF, uF, ← map_mul, ← map_mul, ← diagonalUnit_mul₄, mul_inv_cancel_left]
    have e' : toG χ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 ϖ)) = (χ (uF v π) : ℂ) := by
      show (χ (uF v ϖ) : ℂ) = _
      rw [e2, map_mul, hv _ hu, mul_one]
    rw [e']
    simp [Multiset.esymm, Multiset.powersetCard_one, mul_comm]

theorem sat_char {φ : RamanujanSelberg.G F 1 → ℂ} {χ : (RamanujanSelberg.Ad F)ˣ →* Circle} (hg : ∀ g, φ g = φ 1 * (χ (GeneralLinearGroup.det g) : ℂ))
    (h1 : φ 1 ≠ 0) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a) (ϖ : (v.adicCompletion F)ˣ) (hϖ : RamanujanSelberg.Unif v ϖ) :
    a.esymm 1 = (χ (uF v ϖ) : ℂ) := by
  have h := ha.2.2 ϖ hϖ 1 le_rfl 1
  rw [hecke_cen v _ (scalarMatrix_mul_comm₆ _) _ ha.2.1, one_mul, hg] at h
  simp only [Nat.sub_self, mul_zero, pow_zero, one_mul] at h
  refine mul_right_cancel₀ h1 (h.symm.trans ?_)
  rw [mul_comm]
  rfl

theorem nMarkers_aux (hGW : ArtinGalois.LocalGlobalCompatibilityInputs.GrunwaldWangPrimeDegree) (hHk : ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm) : ArtinGalois.BaseChangeIntermediate.Markers := by
  intro F _ _ w Z
  obtain ⟨ξw, hξc, hξ2, k, hk, hξk⟩ := loc_char w
  let B : Subgroup (RamanujanSelberg.Ad F)ˣ :=
    { carrier := {y | ∀ v ∉ insert w Z, y.val.2 v = 1}
      one_mem' := fun v _ => rfl
      mul_mem' := fun {a b} ha hb v hv => by
        show a.val.2 v * b.val.2 v = 1
        rw [ha v hv, hb v hv, one_mul]
      inv_mem' := fun {a} ha v hv => by
        have e : a.val.2 v * (a⁻¹).val.2 v = 1 := congrArg (fun y : RamanujanSelberg.Ad F => y.2 v) a.mul_inv
        rwa [ha v hv, one_mul] at e }
  let ξ : B →* Circle := (ξw.comp (evU w)).comp B.subtype
  obtain ⟨χ, hχ, hχ2, hχB⟩ := hGW F 2 (insert w Z) B ξ Nat.prime_two rfl
    ((hξc.comp (continuous_ideleEvalUnits w)).comp continuous_subtype_val) fun y => hξ2 _
  have uB : ∀ u ∈ insert w Z, ∀ x, uF u x ∈ B := fun u hu x v hv =>
    (finiteLocalIdele_components u x).2.2 v fun e => hv (e ▸ hu)
  have χw : ∀ x, χ (uF w x) = ξw x := fun x => by
    have := hχB ⟨_, uB w (Finset.mem_insert_self _ _) x⟩
    rw [this]
    exact congrArg ξw (ideleEvalUnits_finiteLocalIdele_self w x)
  have χu : ∀ u ∈ Z, u ≠ w → ∀ x, χ (uF u x) = 1 := fun u hu hne x => by
    have := hχB ⟨_, uB u (Finset.mem_insert_of_mem hu) x⟩
    rw [this]
    show ξw (evU w (uF u x)) = 1
    rw [ideleEvalUnits_finiteLocalIdele_of_ne (Ne.symm hne), map_one]
  obtain ⟨hcusp, hsph⟩ := (hHk F).1 χ hχ
  have hcusp : RamanujanSelberg.IsCuspForm (toG χ) := hcusp
  have hsph : ArtinGalois.Aut.Sph (toG χ) := hsph
  have h10 : toG χ 1 = 1 := by simp [toG]
  have hgφ : ∀ g, toG χ g = toG χ 1 * (χ (GeneralLinearGroup.det g) : ℂ) := fun g => by rw [h10, one_mul]; rfl
  let η : RamanujanSelberg.Form F := ⟨1, Nat.one_pos, toG χ, hcusp⟩
  have hsq : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum η ^ 2) 1 := by
    refine hsph.mono fun v ⟨a, ha⟩ m hm => ?_
    obtain ⟨π, hπ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
    obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 ha.1
    have he := sat_char hgφ (by rw [h10]; exact one_ne_zero) ha π hπ
    simp [Multiset.esymm, Multiset.powersetCard_one] at he
    show (ArtinGalois.Pair.ps (ArtinGalois.Pair.sat (toG χ) v) m) ^ 2 = 1
    rw [ArtinGaloisProofs.e_tw.sat_eq hcusp.ne ha]
    simp only [ArtinGalois.Pair.ps, Multiset.map_singleton, Multiset.sum_singleton]
    rw [he, ← pow_mul, mul_comm, pow_mul, ← Circle.coe_pow, hχ2, Circle.coe_one, _root_.one_pow]
  refine ⟨η, ⟨rfl, hsph, 2, two_pos, hsq⟩, hsq, ?_, fun u hu hne => ?_⟩
  · rintro ⟨-, ψ, hψ, hψ0, a, ha⟩
    have key : ∀ f ∈ ArtinGalois.Aut.SatakeSpan (toG χ), ∀ g, f (g * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal 1 k)) = (χ (uF w k) : ℂ) * f g := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨-, hfc, hfs⟩ := hf
        obtain ⟨χ', hχ', hg'⟩ := (hHk F).2 f hfc
        have f1 : f 1 ≠ 0 := fun e => hfc.ne (funext fun g => by rw [hg', e, zero_mul]; rfl)
        have hae : ∀ᶠ u : RamanujanSelberg.Pl F in cofinite, ∀ x, (χ' / χ) (uF u x) = 1 := by
          filter_upwards [hfs, hsph] with u hu ⟨b, hb⟩
          refine of_unif _ u fun ϖ hϖ => ?_
          have e1 := sat_char hgφ (by rw [h10]; exact one_ne_zero) hb ϖ hϖ
          have e2 := sat_char hg' f1 (hu b hb) ϖ hϖ
          rw [MonoidHom.div_apply, div_eq_one]
          exact Circle.ext (e2.symm.trans e1)
        have hω : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ (χ' / χ) := ⟨hχ'.1.div' hχ.1, fun y => by
          rw [MonoidHom.div_apply, hχ'.2, hχ.2, div_one]⟩
        obtain ⟨y, rfl⟩ := val_unit w k hk
        have := rigid hω hae w (Pi.mulSingle w y) (fun u hu => Pi.mulSingle_eq_of_ne hu _)
        rw [Pi.mulSingle_eq_same, MonoidHom.div_apply, div_eq_one] at this
        intro g
        rw [hg', map_mul, map_mul, hg' g, Circle.coe_mul, ← this, uF]
        ring
      | zero => intro g; simp
      | add f g _ _ hf hg => intro x; simp only [Pi.add_apply, hf, hg]; ring
      | smul c f _ hf => intro x; simp only [Pi.smul_apply, smul_eq_mul, hf]; ring
    refine hψ0 (funext fun g => ?_)
    obtain ⟨y, rfl⟩ := val_unit w k hk
    have h1 := key ψ hψ g
    rw [ha.2.1 _ ⟨RamanujanSelberg.blockScalarDiagonal 1 y, map_diagonalUnit _ _⟩] at h1
    by_contra hne
    refine hξk ((χw _).symm.trans (Circle.ext ?_))
    exact mul_right_cancel₀ hne (h1.symm.trans (one_mul _).symm)
  · refine ⟨hsph, toG χ, Submodule.subset_span ⟨hsph, hcusp, Eventually.of_forall fun _ _ h => h⟩, hcusp.ne, ?_⟩
    exact sat_of_triv χ u fun x _ => χu u hu hne x

end ArtinGaloisProofs.e_markers

theorem ArtinGalois.EN.nMarkers_holds : ArtinGalois.EN.NMarkers := by
  unfold ArtinGalois.EN.NMarkers
  exact fun hGW hHk => ArtinGaloisProofs.e_markers.nMarkers_aux hGW hHk
