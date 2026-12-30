import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.UnramifiedRoots
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.WeilDeligneBasics
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeExactness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section loc
variable {x : LocalCorrespondence.LF} {n k : ℕ} {d : Fin k → ℕ}

theorem summand_inj (hn : n = ∑ i, d i)
    (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (hj : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) (i : Fin k)
    (a : Fin (d i) → ℂ) (ha : j i *ᵥ a = 0) : a = 0 := by
  let T : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hT : ∀ i (b : Fin (d i) → ℂ), T (Pi.single i b) = j i *ᵥ b := by
    intro i b
    show (∑ l, ((j l).mulVecLin ∘ₗ LinearMap.proj l)) (Pi.single i b) = _
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · simp
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hj, iSup_le_iff]
    rintro l _ ⟨b, rfl⟩
    exact ⟨Pi.single l b, hT l b⟩
  have hdim : Module.finrank ℂ (∀ i, Fin (d i) → ℂ) = Module.finrank ℂ (Fin n → ℂ) := by
    rw [Module.finrank_pi_fintype]; simp [hn]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  have : Pi.single (M := fun i => Fin (d i) → ℂ) i a = 0 := hinj (by rw [hT, ha, map_zero])
  have h2 := congrFun this i
  simpa using h2

theorem summand_unr {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n} (h : WD.IsSum V s U) (hU : U.Unr)
    (i : Fin k) : (V i).Unr := by
  obtain ⟨hn, j, hj, hjw⟩ := h
  have key : ∀ {m : ℕ} (A : Matrix (Fin (d i)) (Fin m) ℂ), j i * A = 0 → A = 0 := by
    intro m A hA
    refine Matrix.ext_of_mulVec_single fun b => ?_
    rw [Matrix.zero_mulVec]
    refine summand_inj hn j hj i _ ?_
    rw [Matrix.mulVec_mulVec, hA, Matrix.zero_mulVec]
  rw [ArtinGaloisProofs.CyclicAdmissibilityWeights.unr_iff] at hU ⊢
  refine ⟨key _ ?_, fun w hw => ?_⟩
  · rw [← (hjw i).1, hU.1, Matrix.zero_mul]
  · have h1 := (hjw i).2 w
    rw [hU.2 w hw, Matrix.one_mul, ArtinGaloisProofs.e_comp.nrm_zero _ hw, one_smul] at h1
    have : j i * ((V i).ρ w - 1) = 0 := by rw [Matrix.mul_sub, ← h1, Matrix.mul_one, sub_self]
    exact sub_eq_zero.1 (key _ this)

end loc

section fam
variable {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem sat_of_unr (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) (S : RamanujanSelberg.RealIsobaricSum F) (hU : S.Unitary)
    (θ : Fin S.r → Fam F) (ψ : Fam F) (hθ : ∀ i, OfForm r (S.f i) (θ i))
    (hsum : ∀ v, WD.IsSum (fun i => (θ i).fin v) (fun i => (S.x i : ℂ)) (ψ.fin v))
    (hgood : ∀ i v, ((θ i).fin v).Unr → ∃ c, RamanujanSelberg.Sat v (S.f i).φ c)
    (v : RamanujanSelberg.Pl F) (hv : (ψ.fin v).Unr) (Φ : (lf v).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    S.HasIsobaricSatakeParameters v ((ψ.fin v).ρ Φ).charpoly.roots := by
  have hs0 : (fun i => ((S.x i : ℝ) : ℂ)) = 0 := funext fun i => by simp [hU i]
  have h0 := hsum v
  rw [hs0] at h0
  have hunr : ∀ i, ((θ i).fin v).Unr := summand_unr h0 hv
  choose b hb using fun i => hgood i v (hunr i)
  have hroots : ∀ i, (((θ i).fin v).ρ Φ).charpoly.roots = b i := fun i =>
    ((hNP a ε r hL F (S.f i) (θ i) (hθ i)).2.1 v (b i) (hb i)).2 Φ hΦ
  refine ⟨b, hb, ?_⟩
  rw [ArtinGaloisProofs.CyclicAdmissibilityWeights.roots_sum _ _ h0 hunr Φ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hroots i, hU i]
  simp

theorem replace (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) (S0 : RamanujanSelberg.RealIsobaricSum F) (hS0 : IsSum S0)
    (ψ : Fam F) (hψ : OfSum r S0 ψ) :
    ∃ S : RamanujanSelberg.RealIsobaricSum F, ∃ θ' : Fin S.r → Fam F, IsSum S ∧ OfSum r S ψ ∧ (∀ i, OfForm r (S.f i) (θ' i)) ∧
      (∀ v, WD.IsSum (fun i => (θ' i).fin v) (fun i => (S.x i : ℂ)) (ψ.fin v)) ∧
      (∀ i v, ((θ' i).fin v).Unr → ∃ c, RamanujanSelberg.Sat v (S.f i).φ c) ∧ ∀ v c, S0.HasIsobaricSatakeParameters v c → S.HasIsobaricSatakeParameters v c := by
  obtain ⟨θ, hθ, hsum, hre, hco⟩ := hψ
  choose g hg using fun i => (hNP a ε r hL F (S0.f i) (θ i) (hθ i)).2.2.2
  have hθg : ∀ i, OfForm r (g i) (θ i) := fun i => (hNP a ε r hL F (S0.f i) (θ i) (hθ i)).1 (g i) (hg i).1 (hg i).2.1
  refine ⟨⟨S0.r, g, S0.x⟩, θ, ⟨hS0.1, fun i => (hg i).1⟩, ⟨θ, hθg, hsum, hre, hco⟩, hθg, hsum,
    fun i v hv => (hg i).2.2 v hv, ?_⟩
  rintro v c ⟨b, hb, rfl⟩
  refine ⟨b, fun i => ?_, rfl⟩
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob (lf v)
  have h1 := (hNP a ε r hL F (S0.f i) (θ i) (hθ i)).2.1 v (b i) (hb i)
  obtain ⟨c', hc'⟩ := (hg i).2.2 v h1.1
  have h2 := ((hNP a ε r hL F (g i) (θ i) (hθg i)).2.1 v c' hc').2 Φ hΦ
  rw [← h1.2 Φ hΦ, h2]
  exact hc'

end fam

end ArtinGaloisProofs.BaseChangeExactness
