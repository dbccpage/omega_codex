import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtinGalois.TrivialInduction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StrongArtinGaloisFamilies
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem sum_N {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ}
    {U : WD x n} (h : WD.IsSum V s U) (hV : ∀ i, (V i).N = 0) : U.N = 0 := by
  obtain ⟨-, j, hj, hc⟩ := h
  have hk : ∀ i, LinearMap.range (j i).mulVecLin ≤ LinearMap.ker U.N.mulVecLin := by
    rintro i _ ⟨y, rfl⟩
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (hc i).1, hV i, Matrix.mul_zero,
      Matrix.zero_mulVec]
  have htop : LinearMap.ker U.N.mulVecLin = ⊤ := eq_top_iff.2 (hj ▸ iSup_le hk)
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have : Pi.single i 1 ∈ LinearMap.ker U.N.mulVecLin := htop ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  rw [this, Matrix.zero_mulVec]

theorem iso_N {x : LocalCorrespondence.LF} {n : ℕ} {U V : WD x n} (h : U.Iso V) (hV : V.N = 0) : U.N = 0 := by
  obtain ⟨X, hN, -⟩ := h
  rw [hV, Matrix.zero_mul] at hN
  have := congrArg (fun M => (X⁻¹).val * M) hN
  simp only [Matrix.mul_zero, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at this
  exact this.symm

theorem cast_N' {x : LocalCorrespondence.LF} {a b : ℕ} (h : a = b) (U : WD x a) (hU : (h ▸ U : WD x b).N = 0) : U.N = 0 := by
  subst h; exact hU

theorem rho_one {F : Fld} {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) : ρ 1 = 1 := by
  have h := hρ.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

theorem exists_ofSum_of_ofArtin (hM : Main) (hO : Ops) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (F : Fld) [NumberField F] (hSA : ∀ d, StrongArtinUpToDimension F d)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {n : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ) (A : Fam F)
    (hρ : ArtinRep F ρ) (hA : OfArtin F ρ A) : ∃ T : RamanujanSelberg.RealIsobaricSum F, IsSum T ∧ OfSum r T A := by
  obtain ⟨k, d, σ, B, hB, hsum, htr⟩ := (hO.2.2.2.1 F F le_rfl n ρ).2.2.2 A hρ hA
  have hEx := hO.1 a ε r hL F F
  have hf : ∀ i, ∃ f : RamanujanSelberg.Form F, Sph f.φ ∧ ∃ A', OfArtin F (σ i) A' ∧ OfForm r f A' := fun i => by
    obtain ⟨f, hfs, hfA⟩ := hSA (d i) (d i) (σ i) le_rfl (hB i).1 (hB i).2.1
    exact ⟨f, hfs, hfA a ε r hL⟩
  choose f hfs A' hA' hfA' using hf
  have hBf : ∀ i, OfForm r (f i) (B i) := fun i => by
    have hiso : IsLocallyIsomorphicFamily (A' i) (B i) := hR.2.2.2.2.2 F (d i) (σ i) (A' i) (B i) (hB i).1 (hA' i) (hB i).2.2
    exact (hEx.2.2.2.2.2 (f i) (B i)).1 (((hEx.2.2.1 (A' i) (B i) (A' i) (A' i)).2.2 hiso).2.2.2 _
      ((hEx.2.2.2.2.2 (f i) (A' i)).2 (hfA' i)))
  let T : RamanujanSelberg.RealIsobaricSum F := ⟨k, f, fun _ => 0⟩
  have hT : IsSum T := ⟨fun _ => rfl, hfs⟩
  have hC := hM.comp a ε r hL F T hfs
  obtain ⟨ψ, hψ⟩ := hC.1
  obtain ⟨hψn, -, -, -⟩ := hC.2 ψ hψ
  obtain ⟨θ, hθ, hfin, hre, hco⟩ := id hψ
  have hθB : ∀ i, IsLocallyIsomorphicFamily (θ i) (B i) := fun i => by
    have hCi := hM.comp a ε r hL F (single (f i)) (fun _ => hfs i)
    exact (hCi.2 (θ i) ((hEx.2.2.2.2.2 _ _).2 (hθ i))).2.2.2 (B i) ((hEx.2.2.2.2.2 _ _).2 (hBf i))
  have hss : ∀ i, SameSemisimplification (θ i) (B i) := fun i => ((hEx.2.2.1 (θ i) (B i) (θ i) (θ i)).2.2 (hθB i)).2.1
  have hdn : ∀ i, (f i).n = d i := fun i => by
    obtain ⟨h1, -⟩ := hfA' i
    rw [h1]; exact (hA' i).1
  have hnd : n = ∑ i, d i := by
    have h1 := htr 1 (Subgroup.one_mem _)
    rw [rho_one hρ] at h1
    simp only [fun i => rho_one (hB i).1, Units.val_one, Matrix.trace_one, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hψA : OfArtin F ρ ψ := by
    refine ⟨?_, fun v i hi => ⟨?_, fun w g hg => ?_⟩, fun w hw c j hc hj hw' => ?_, fun w hw => ?_⟩
    · rw [hψn, hnd]
      exact Finset.sum_congr rfl fun i _ => hdn i
    · refine sum_N (hfin v) fun l => ?_
      obtain ⟨-, h, hv⟩ := hθB l
      exact cast_N' h _ (iso_N (hv v) ((hB l).2.2.2.1 v i hi).1)
    · rw [← (hA.2.1 v i hi).2 w g hg]
      have h1 := congrFun (hR.2.2.1 _ _ _ _ _ _ _ (hfin v)).2 w
      have h2 := congrFun (hsum.1 v) w
      simp only [Finset.sum_apply, Finset.univ_unique, Finset.sum_singleton] at h1 h2
      rw [h1, h2]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.mul_apply, T, Complex.ofReal_zero, nrm_zero, mul_one]
      rw [(hss l).1 v]
    · rw [← hA.2.2.1 w hw c j hc hj hw', hre w hw]
      have h2 := hsum.2.1 w hw
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(hss l).2.1]
      simp [T]
    · rw [← hA.2.2.2 w hw, hco w hw]
      have h2 := hsum.2.2 w hw
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(hss l).2.2]
      simp [T]
  have hiso : IsLocallyIsomorphicFamily ψ A := hR.2.2.2.2.2 F n ρ ψ A hρ hψA hA
  exact ⟨T, hT, ((hEx.2.2.1 ψ A ψ ψ).2.2 hiso).2.2.2 T hψ⟩

end ArtinGaloisProofs.StrongArtinGaloisFamilies
