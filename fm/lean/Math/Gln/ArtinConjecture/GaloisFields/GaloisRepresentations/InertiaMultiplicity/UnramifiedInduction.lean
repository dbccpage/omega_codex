import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.LocalMultiplicity
set_option autoImplicit false
open scoped Classical
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Aut ArtinGalois.E ArtinGalois.BaseChangeIntermediate
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {r : LocalCorrespondence.Rec}

theorem indIso {φ₁ φ₂ : Fam K} {φ : Fam F} (h : IsLocallyIsomorphicFamily φ₁ φ₂) (hi : ArtinGalois.Par.Ind φ₁ φ) : ArtinGalois.Par.Ind φ₂ φ := by
  obtain ⟨n, fi, re, co, a, b, d⟩ := φ₁
  obtain ⟨m, fi', re', co', a', b', d'⟩ := φ₂
  obtain ⟨⟨hre, hco⟩, h1, h2⟩ := h
  obtain ⟨h3, h4, h5⟩ := hi
  dsimp only at h1 h2 h3 h4 h5 hre hco
  subst h1 hre hco
  refine ⟨fun v ι _ w e he => ?_, h4, h5⟩
  obtain ⟨hn, j, hj, hji⟩ := h3 v ι w e he
  choose X hXN hX using fun i => h2 (w i).1
  refine ⟨hn, fun i => j i * (X i)⁻¹.val, ?_, fun i => ?_⟩
  · rw [← hj]
    refine iSup_congr fun i => iSup_congr fun g => ?_
    dsimp only
    rw [← Matrix.mul_assoc, mulVecLin_mul]
    refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 ?_)
    exact Matrix.mulVec_surjective_iff_isUnit.2 (X i)⁻¹.isUnit
  · have key : ∀ A B : Mat n, B * (X i).val = (X i).val * A → A * (X i)⁻¹.val = (X i)⁻¹.val * B := fun A B h => by
      have h' := congrArg (fun C => (X i)⁻¹.val * C * (X i)⁻¹.val) h
      simpa [mul_assoc] using h'.symm
    refine ⟨?_, fun w' w₀ hI => ?_⟩
    · dsimp only
      rw [← Matrix.mul_assoc, (hji i).1, Matrix.mul_assoc, key _ _ (hXN i), ← Matrix.mul_assoc]
    · dsimp only
      rw [← Matrix.mul_assoc, (hji i).2 w' w₀ hI, Matrix.mul_assoc, key _ _ (hX i w'), ← Matrix.mul_assoc]

variable (hm : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (ho : Ops) (hL : ∃ a ε, LocalCorrespondence.IsLocalLanglandsData a ε r)
include hm hB ho hL

theorem unrForm {σ : RamanujanSelberg.Form K} (hσ : Sph σ.φ) {φ' : Fam K} (h : OfForm r σ φ') : ∀ᶠ w in cofinite, (φ'.fin w).Unr := by
  obtain ⟨a, ε, hl⟩ := hL
  filter_upwards [hσ] with w hw
  obtain ⟨b, hb⟩ := hw
  exact ((hB.nearPar a ε r hl K σ φ' h).2.1 w b hb).1

theorem formIso {σ : RamanujanSelberg.Form K} (hσ : Sph σ.φ) {φ ψ : Fam K} (h1 : OfForm r σ φ) (h2 : OfForm r σ ψ) : IsLocallyIsomorphicFamily φ ψ := by
  obtain ⟨a, ε, hl⟩ := hL
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ho.1 a ε r hl K K
  obtain ⟨i1, i2, i3⟩ := (((hm.comp a ε r hl K) (ArtinGalois.Par.single σ) fun _ => hσ).2 φ ((e6 σ φ).2 h1)).2.2.2 ψ ((e6 σ ψ).2 h2)
  exact ⟨i1, i2, i3⟩

theorem unrInd {σ : RamanujanSelberg.Form K} (hσ : Sph σ.φ) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ (φ' : Fam K) (φ : Fam F), OfForm r σ φ' → ArtinGalois.Par.Ind φ' φ → (φ.fin v).Unr := by
  by_cases hex : ∃ φ', OfForm r σ φ'
  · obtain ⟨φ'₀, h0⟩ := hex
    obtain ⟨a, ε, hl⟩ := hL
    obtain ⟨φ₀, hi0⟩ := (ho.1 a ε r hl F K).2.1 φ'₀
    have hd := ((ho.2.1 a ε r hl F K).1 φ'₀ φ₀ hi0).2.2.2 _ (formDat hm ho ⟨a, ε, hl⟩ hσ h0).2
    filter_upwards [hd, RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ (F := F) (unrForm hm hB ho ⟨a, ε, hl⟩ hσ h0)] with v hv hu φ' φ hφ' hi
    have hi' := indIso (formIso hm hB ho ⟨a, ε, hl⟩ hσ hφ' h0) hi
    have hiso := ((ho.1 a ε r hl F K).2.2.2.1 φ'₀ φ₀ φ hi0).1 hi'
    have htr := tr_eq_of_ssEq (((ho.1 a ε r hl F K).2.2.1 φ₀ φ φ φ).2.2 hiso).2.1 v
    obtain ⟨Φ, hΦ⟩ := phi hm.llc.2.1 (lf v)
    refine ⟨famIndN hm.llc.2.1 hi' v fun w hw => (hu w hw).1, unrOf _ hΦ fun w w' he hlt => ?_⟩
    obtain ⟨m, hm'⟩ : ∃ m : ℕ, deg w = -(m : ℤ) := ⟨(deg w).natAbs, by omega⟩
    rw [← htr, ← htr, hv w m hm' (by omega), hv w' m (he ▸ hm') (by omega)]
  · exact Eventually.of_forall fun v φ' φ h _ => (hex ⟨φ', h⟩).elim

end ArtinGaloisProofs.e_e53
