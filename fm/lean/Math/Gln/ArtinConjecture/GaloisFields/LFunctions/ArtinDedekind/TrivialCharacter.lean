import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.AuxiliaryCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterPrescribedSatake
open ArtinGaloisProofs.HeckeCharacterOfForm ArtinGaloisProofs.e_markers
variable {F : Type} [Field F] [NumberField F]

def ordChar (v : RamanujanSelberg.Pl F) (ζ : Circle) : (v.adicCompletion F)ˣ →* Circle :=
  MonoidHom.mk' (fun x => ζ ^ (-WithZero.log (Valued.v (x : v.adicCompletion F)))) fun a b => by
    rw [Units.val_mul, map_mul, WithZero.log_mul (by simp) (by simp), neg_add, _root_.zpow_add]

theorem ordChar_unit (v : RamanujanSelberg.Pl F) (ζ : Circle) (x : (v.adicCompletion F)ˣ)
    (hx : Valued.v (x : v.adicCompletion F) = 1) : ordChar v ζ x = 1 := by
  simp [ordChar, hx]

theorem ordChar_unif (v : RamanujanSelberg.Pl F) (ζ : Circle) (x : (v.adicCompletion F)ˣ) (hx : RamanujanSelberg.Unif v x) :
    ordChar v ζ x = ζ := by
  unfold RamanujanSelberg.Unif at hx
  simp [ordChar, hx]

theorem ordChar_cont (v : RamanujanSelberg.Pl F) (ζ : Circle) : Continuous (ordChar v ζ) :=
  continuous_of_continuousAt_one _ (by
    rw [ContinuousAt, map_one]
    refine tendsto_nhds_of_eventually_eq ?_
    exact Filter.mem_of_superset (((isOpen_lt v 1).preimage
      (Units.continuous_val.sub continuous_const : Continuous fun x : (v.adicCompletion F)ˣ => (x : v.adicCompletion F) - 1)).mem_nhds
      (by simp)) fun x hx => ordChar_unit v ζ x (val_one_of_sub hx))

theorem exists_char (hGW : ArtinGalois.LocalGlobalCompatibilityInputs.GrunwaldWangPrimeDegree) (hHk : ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm) (w : RamanujanSelberg.Pl F) (T : Finset (RamanujanSelberg.Pl F))
    (p : ℕ) (hp : p.Prime) (ζ : Circle) (hζ : ζ ^ p = 1) :
    ∃ η : RamanujanSelberg.Form F, η.n = 1 ∧ ArtinGalois.Aut.Sph η.φ ∧ RamanujanSelberg.Sat w η.φ {(ζ : ℂ)} ∧ ∀ u ∈ T, u ≠ w → RamanujanSelberg.Sat u η.φ {1} := by
  let B : Subgroup (RamanujanSelberg.Ad F)ˣ :=
    { carrier := {y | ∀ v ∉ insert w T, y.val.2 v = 1}
      one_mem' := fun v _ => rfl
      mul_mem' := fun {a b} ha hb v hv => by
        show a.val.2 v * b.val.2 v = 1
        rw [ha v hv, hb v hv, one_mul]
      inv_mem' := fun {a} ha v hv => by
        have e : a.val.2 v * (a⁻¹).val.2 v = 1 := congrArg (fun y : RamanujanSelberg.Ad F => y.2 v) a.mul_inv
        rwa [ha v hv, one_mul] at e }
  let ξ : B →* Circle := ((ordChar w ζ).comp (evU w)).comp B.subtype
  obtain ⟨χ, hχ, -, hχB⟩ := hGW F p (insert w T) B ξ hp rfl
    (((ordChar_cont w ζ).comp (continuous_ideleEvalUnits w)).comp continuous_subtype_val) fun y => by
      show (ordChar w ζ (evU w y.1)) ^ p = 1
      simp only [ordChar, MonoidHom.mk'_apply]
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ, _root_.one_zpow]
  have χu : ∀ u ∈ insert w T, ∀ x, χ (uF u x) = ordChar w ζ (evU w (uF u x)) := fun u hu x =>
    hχB ⟨_, fun v hv => (finiteLocalIdele_components u x).2.2 v fun e => hv (e ▸ hu)⟩
  have χw : ∀ x, χ (uF w x) = ordChar w ζ x := fun x => by rw [χu w (Finset.mem_insert_self _ _), ideleEvalUnits_finiteLocalIdele_self]
  have χn : ∀ u ∈ T, u ≠ w → ∀ x, χ (uF u x) = 1 := fun u hu hne x => by
    rw [χu u (Finset.mem_insert_of_mem hu), ideleEvalUnits_finiteLocalIdele_of_ne (Ne.symm hne), map_one]
  obtain ⟨hcusp, hsph⟩ := (hHk F).1 χ hχ
  have hgφ : ∀ g, toG χ g = toG χ 1 * (χ (GeneralLinearGroup.det g) : ℂ) := fun g => by
    have h10 : toG χ 1 = 1 := by simp [toG]
    rw [h10, one_mul]; rfl
  have hne : toG χ 1 ≠ 0 := by simp [toG]
  have key : ∀ (u : RamanujanSelberg.Pl F) (z : Circle), (∀ k : (u.adicCompletion F)ˣ, Valued.v (k : u.adicCompletion F) = 1 →
      χ (uF u k) = 1) → (∀ ϖ, RamanujanSelberg.Unif u ϖ → χ (uF u ϖ) = z) → RamanujanSelberg.Sat u (toG χ) {(z : ℂ)} := by
    intro u z h1 h2
    obtain ⟨a, ha⟩ := sat_of_triv χ u h1
    obtain ⟨π, hπ⟩ := ArtinGaloisProofs.e_tw.exists_unif u
    obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 ha.1
    have he := sat_char hgφ hne ha π hπ
    simp [Multiset.esymm, Multiset.powersetCard_one] at he
    rwa [he, h2 π hπ] at ha
  refine ⟨⟨1, Nat.one_pos, toG χ, hcusp⟩, rfl, hsph, key w ζ (fun k hk => ?_) fun ϖ h => ?_, fun u hu hne' => ?_⟩
  · rw [χw]; exact ordChar_unit w ζ k hk
  · rw [χw]; exact ordChar_unif w ζ ϖ h
  · exact key u 1 (fun k _ => χn u hu hne' k) fun ϖ _ => χn u hu hne' ϖ

theorem exists_one (hHk : ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm) :
    ∃ η : RamanujanSelberg.Form F, η.n = 1 ∧ ArtinGalois.Aut.Sph η.φ ∧ ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum η) 1 := by
  have hχ : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ (1 : (RamanujanSelberg.Ad F)ˣ →* Circle) := ⟨continuous_const, fun _ => rfl⟩
  obtain ⟨hcusp, hsph⟩ := (hHk F).1 1 hχ
  have hcusp : RamanujanSelberg.IsCuspForm (toG (1 : (RamanujanSelberg.Ad F)ˣ →* Circle)) := hcusp
  refine ⟨⟨1, Nat.one_pos, toG 1, hcusp⟩, rfl, hsph, Eventually.of_forall fun v m _ => ?_⟩
  obtain ⟨a, ha⟩ := sat_of_triv (1 : (RamanujanSelberg.Ad F)ˣ →* Circle) v fun k _ => rfl
  obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 ha.1
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
  have he := sat_char (χ := (1 : (RamanujanSelberg.Ad F)ˣ →* Circle)) (φ := toG 1) (fun g => by simp [toG]) (by simp [toG]) ha π hπ
  simp [Multiset.esymm, Multiset.powersetCard_one] at he
  subst he
  show ArtinGalois.Pair.ps (ArtinGalois.Pair.sat _ v) m = 1
  rw [ArtinGaloisProofs.e_tw.sat_eq hcusp.ne ha]
  simp [ArtinGalois.Pair.ps]

end ArtinGaloisProofs.HeckeCharacterPrescribedSatake
