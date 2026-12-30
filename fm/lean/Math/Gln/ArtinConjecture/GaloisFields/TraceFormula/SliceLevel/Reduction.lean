import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.LevelOfSlice
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardLocalDatum
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGaloisProofs.SliceLevelBound

def SliceColumnBound : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ c₁ c₂ : ℝ, ∀ n O, R ≤ n → ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L9.SysW S → ∃ K : ℝ, ∀ i, ∀ r ∈ Finset.Icc 1 R,
    ∀ t : ValuationSlice k, ∃ Lz : ℕ, 0 < Lz ∧ (Lz : ℝ) ≤ K * Tw.T i.1 ^ c₁ * max 1 (t.Q * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))) ^ c₂ ∧
      ∀ (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k)),
        (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) →
        S.Φ i 0 (g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r).map (algebraMap k _))) (emb _ r a * uB g _ r b)) ≠ 0 →
        ∀ q : QL.OffBlockIndex (2 * n + 1) r, q.1.1.val < r → q.1.2.val = r → ∀ v : RamanujanSelberg.Pl k,
          Valued.v ((Lz : v.adicCompletion k) * (b.2 q).2 v) ≤ 1
def HaarConjInvariant : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) (hr : 2 * r ≤ N) (p : RamanujanSelberg.G k r),
  2 * r < N → (∀ i j, (p.val i j).1 = if i = j then 1 else 0) → (∀ v, cpt v p ∈ RamanujanSelberg.KO v r) →
  ∀ F : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) → ℂ,
    ∫ b, F (sig g N r hr p b) ∂(muH g N r) = ∫ b, F b ∂(muH g N r)
def AdelicCharTrivialOnLattice : Prop := ∀ (k : Type) [Field k] [NumberField k] (ψ : AddChar (RamanujanSelberg.Ad k) Circle), Continuous ψ →
  ∃ D : ℕ, 0 < D ∧ ∀ y : RamanujanSelberg.Ad k, y.1 = 0 → (∀ v : RamanujanSelberg.Pl k, Valued.v (y.2 v) ≤ Valued.v ((D : ℕ) : v.adicCompletion k)) →
    ψ y = 1
def ConjPreservesFiniteAdeles : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), IsConj c →
  (∀ x, c (c x) = x) → ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (c x).1 = 0

theorem tOne {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) : 1 ≤ Tw.T e := by
  unfold Tower.T
  calc (1 : ℝ) = ∏ w ∈ Tw.Sd, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => one_le_pow₀ (by
      unfold RamanujanSelberg.q
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le)

theorem referenceLevelBoundOfUnimodular_of : SliceColumnBound → HaarConjInvariant → AdelicCharTrivialOnLattice → ConjPreservesFiniteAdeles → ArtinGalois.AutomorphicHeckeAnalysis.L9.ReferenceLevelBoundOfUnimodular := by
  intro hZ hH hP hC hconj hUni hPsi
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L9.ReferenceLevelBound
  intro _ _ _ _ _ _ _ k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨c₁, c₂, hZ'⟩ := hZ k k' L K hS T gc hB g R
  refine ⟨c₁ + ((Module.finrank ℚ k * R : ℕ) : ℝ), c₂, fun n O hRn => ?_⟩
  obtain ⟨κ₀, hκ⟩ := hZ' n O hRn
  refine ⟨κ₀, fun κ hκ' Tw hTw S M hW => ?_⟩
  obtain ⟨Kz, hKz⟩ := hκ κ hκ' Tw hTw S hW
  obtain ⟨Cv, hCv⟩ := S.levelBound₂ R
  obtain ⟨D, hD0, hD⟩ := hP k (g.Z (2 * n + 1)).ψ (g.Z (2 * n + 1)).cont
  have hcc := (hconj k g.c g.hc).1
  have hc0 := hC k g.c g.hc hcc
  refine ⟨Kz * Cv * D, fun i r hr t => ?_⟩
  obtain ⟨h1, hrR⟩ := Finset.mem_Icc.1 hr
  obtain ⟨Lz, hLz0, hLzb, hz⟩ := hKz i r hr t
  obtain ⟨Lv, hLv0, hLvb, hlev⟩ := hCv i r hrR (by omega)
  refine ⟨Lz * Lv * D, by positivity, ?_,
    lev_slice S hcc hc0 r h1 (by omega) (fun p hp1 hpK F => hH k g (2 * n + 1) r _ p (by omega) hp1 hpK F) D hD i M t Lv Lz
      (fun s u hs hu1 hu2 => hlev s u hs hu1 hu2) hz⟩
  have hT1 := tOne Tw i.1
  set Tv := Tw.T i.1 with hTv
  set X := max 1 (t.Q * Tv ^ (-(r * (2 * n + 1 - r) : ℝ))) with hXd
  have hParameterPos : 0 < Tv := lt_of_lt_of_le one_pos hT1
  have hX0 : 0 ≤ X ^ c₂ := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  set d := Module.finrank ℚ k
  have hpow : Tv ^ (d * r) ≤ Tv ^ (((d * R : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_right₀ hT1 (Nat.mul_le_mul_left _ hrR)
  have hCv0 : 0 ≤ Cv := by
    by_contra h
    have := mul_neg_of_neg_of_pos (lt_of_not_ge h) (pow_pos hParameterPos (d * r))
    linarith [hLvb, (Nat.cast_pos.2 hLv0 : (0 : ℝ) < Lv)]
  have hLz1 : (0 : ℝ) ≤ Lz := Nat.cast_nonneg _
  have hLv1 : (0 : ℝ) ≤ Lv := Nat.cast_nonneg _
  have hA : (Lz : ℝ) * Lv ≤ (Kz * Tv ^ c₁ * X ^ c₂) * (Cv * Tv ^ (((d * R : ℕ) : ℝ))) :=
    mul_le_mul hLzb (hLvb.trans (mul_le_mul_of_nonneg_left hpow hCv0)) hLv1 (hLz1.trans hLzb)
  rw [Real.rpow_add hParameterPos]
  push_cast
  calc (Lz : ℝ) * Lv * D ≤ (Kz * Tv ^ c₁ * X ^ c₂) * (Cv * Tv ^ (((d * R : ℕ) : ℝ))) * D :=
        mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

end ArtinGalois.AutomorphicHeckeAnalysis
