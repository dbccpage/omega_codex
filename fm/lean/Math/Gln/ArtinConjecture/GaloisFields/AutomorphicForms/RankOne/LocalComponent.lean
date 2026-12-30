import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CharacterOfGL1Form
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_r1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (lf WD)

variable {F : Type} [Field F] [NumberField F]

theorem ofForm_ex (hM : Main) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (f : RamanujanSelberg.Form F)
    (hf : Sph f.φ) : ∃ φ, OfForm r f φ := by
  obtain ⟨φ, hφ⟩ := (hM.comp a ε r hL F (single f) (fun _ => hf)).1
  obtain ⟨θ, hθ, -⟩ := hφ
  exact ⟨θ ⟨0, Nat.one_pos⟩, hθ ⟨0, Nat.one_pos⟩⟩

theorem sat_smul {v : RamanujanSelberg.Pl F} {ψ : RamanujanSelberg.G F 1 → ℂ} {a : Multiset ℂ} (c : ℂ) (h : RamanujanSelberg.Sat v ψ a) :
    RamanujanSelberg.Sat v (fun g => c * ψ g) a := by
  have hK : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, (fun g => c * ψ g) (g * RamanujanSelberg.finitePlaceEmbedding v k) = (fun g => c * ψ g) g :=
    fun k hk g => by simp only [h.2.1 k hk g]
  refine ⟨h.1, hK, fun ϖ hϖ i hi g => ?_⟩
  have e := h.2.2 ϖ hϖ i hi g
  rw [ArtinGaloisProofs.e_tw.hecke_one h.2.1] at e
  rw [ArtinGaloisProofs.e_tw.hecke_one hK]
  simp only
  rw [e]; ring

theorem sph_one (hk : HeckeCharacterRankOneForm) (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) : Sph χ.φ := by
  obtain ⟨n, pos, φ, cu⟩ := χ
  change n = 1 at hn
  subst hn
  obtain ⟨c, hc, hφ⟩ := (hk F).2 φ cu
  have e : φ = fun g => φ 1 * ((c (Matrix.GeneralLinearGroup.det g) : ℂ)) := funext hφ
  change Sph φ
  rw [e]
  exact ((hk F).1 c hc).2.mono fun v ⟨a, ha⟩ => ⟨a, sat_smul _ ha⟩

theorem rank_one_form_apply_one_ne_zero (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) : χ.φ 1 ≠ 0 := by
  obtain ⟨n, pos, φ, cu⟩ := χ
  change n = 1 at hn
  subst hn
  exact ArtinGaloisProofs.e_tw.chi_one cu

theorem local_component_artin_map_eq_det (hM : Main) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (χ : RamanujanSelberg.Form F)
    (hn : χ.n = 1) (c : Fam F) (hc : OfForm r χ c) (v : RamanujanSelberg.Pl F) (w : (lf v).W) :
    loc χ v (a (lf v) w) = ((c.fin v).ρ w).det := by
  have h := (hM.compOne a ε r hL F χ c hn hc).1 v w 1
  rw [one_mul] at h
  unfold loc
  rw [h, mul_div_assoc, div_self (rank_one_form_apply_one_ne_zero χ hn), mul_one]

theorem loc_near (hM : Main) (hNP : NearPar) (hk : HeckeCharacterRankOneForm) (χ ξ : RamanujanSelberg.Form F) (hχ : χ.n = 1) (hξ : ξ.n = 1)
    (h : ArtinGalois.Pair.Near χ ξ) (v : RamanujanSelberg.Pl F) : loc χ v = loc ξ v := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨c, hc⟩ := ofForm_ex hM hL χ (sph_one hk χ hχ)
  have hc' := (hNP a ε r hL F χ c hc).1 ξ (sph_one hk ξ hξ) h
  funext y
  obtain ⟨w, rfl⟩ := (hL.1 (lf v)).1 y
  rw [local_component_artin_map_eq_det hM hL χ hχ c hc, local_component_artin_map_eq_det hM hL ξ hξ c hc']

theorem loc_mk {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F 1 → ℂ} (pos : 0 < 1) (cu : RamanujanSelberg.IsCuspForm φ) (y : (lf v).Kˣ) :
    loc ⟨1, pos, φ, cu⟩ v y = ArtinGaloisProofs.e_tw.chr cu (Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := 1) v (RamanujanSelberg.blockScalarDiagonal 1 y))) := by
  rw [ArtinGaloisProofs.e_tw.chr_det]; rfl

theorem loc_cont {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F 1 → ℂ} (pos : 0 < 1) (cu : RamanujanSelberg.IsCuspForm φ) :
    Continuous (loc ⟨1, pos, φ, cu⟩ v) := by
  have : Continuous fun y : (lf v).Kˣ => φ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 y)) / φ 1 :=
    (cu.cont.comp (RamanujanSelberg.GlobalConverseIntegrability.jc.comp ArtinGaloisProofs.HeckeCharacterOfForm.continuous_diagonalUnit)).div_const _
  exact this

end ArtinGaloisProofs.e_r1
