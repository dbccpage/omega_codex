import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.LevelStatements

noncomputable section

open Classical

namespace PadicSections.G.TwistLevelCondition

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield PadicSections.G.TwistFrame₂ PadicSections.G.TwistFrameStatements PadicSections.G.KummerTwistStatements PadicSections.G.FixedFieldEquivRestriction
  PadicSections.G.DivisorClassMap PadicSections.G.DivisorTransportEquiv

section
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem pm_symm_apply_pm (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))
    (x : PadicSections.B.Pic k F) : pm e.symm σ.symm (he_symm e σ he) (pm e σ he x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [picardMap_mk, picardMap_mk]
    congr 1
    ext V
    rw [divisorMap_apply, divisorMap_apply]
    congr 1
    apply Subtype.ext
    ext y
    change y ∈ ((V.1.comap e.symm.symm.symm.toRingHom).comap e.symm.symm.toRingHom) ↔ y ∈ V.1
    simp [ValuationSubring.mem_comap]

theorem pm_apply_pm_symm (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))
    (x : PadicSections.B.Pic k F') : pm e σ he (pm e.symm σ.symm (he_symm e σ he) x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [picardMap_mk, picardMap_mk]
    congr 1
    ext V
    rw [divisorMap_apply, divisorMap_apply]
    congr 1
    apply Subtype.ext
    ext y
    simp [hq]
end

theorem chi_triv {K k : Type} [Field K] [Field k] [Algebra K k] (𝒯 : T2 K k) (l : ℕ) (N : Subgroup 𝒯.Pg)
    (χ : N →* kˣ) (x' : B.Pic k (fx k 𝒯.ρ' N)) (h : IsKummerClass₂ l 𝒯.ρ' N χ x') (hl : l ≠ 0) :
    ∃ N₁ : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N₁ ∧ ∀ g : N, (g : 𝒯.Pg) ∈ N₁ → χ g = 1 := by
  obtain ⟨n, y, f, D, hy, hf, -, -, hχ⟩ := h
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h0 : (f : 𝒯.T') = 0 := by rw [← hy]; exact zero_pow (pow_ne_zero _ hl)
    exact hf (by exact_mod_cast h0)
  refine ⟨Sab 𝒯.d 𝒯.ρ' (({y} : Finset 𝒯.T') : Set 𝒯.T'), ⟨{y}, rfl⟩, fun g hg => ?_⟩
  have hfix : 𝒯.ρ' g y = y := by
    have h1 := (Subgroup.mem_inf.1 hg).2
    rw [Subgroup.mem_iInf] at h1
    have h2 := h1 y
    rw [Subgroup.mem_iInf] at h2
    have h3 := h2 (by simp)
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff] at h3
    exact h3
  have h4 := hχ g
  rw [hfix, Algebra.smul_def] at h4
  have h5 : algebraMap k 𝒯.T' ((χ g : kˣ) : k) = 1 :=
    mul_right_cancel₀ hy0 (h4.symm.trans (one_mul y).symm)
  apply Units.ext
  simpa using (algebraMap k 𝒯.T').injective (h5.trans (map_one _).symm)

theorem twist_levelCondition_of_hypotheses (hPullbackDivisorExists : PullbackDivisorExists) (hFr : FrobRel) (hPuT : PuT) (hKuT : KuT) (hKuP : KuP) (hLv0 : TowerLevelProperty) :
    LcU := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 _ N hN 𝓕 h𝓕 Zm' hZm' J hJ hMp hTw hPu hPh
  have hac : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hZle, hZm, -, -⟩, -, hLC⟩ := (frame_ok_iff_clauses p 𝓕).1 h𝓕
  obtain ⟨⟨J0, hJ0⟩, -, -, -, hLvK⟩ := hLv0 p l K k hl hK 𝒯 h𝒯 N hN
  have hFo : B.IsFunField k (fx k 𝒯.ρ N) := by rw [hJ0]; exact (h𝒯.1.2 J0).1
  intro hle' v A D' X D₀ x hA hKc' hX hiX hKR
  obtain ⟨D, hKc⟩ := hPullbackDivisorExists p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 Zm' hZm' J hJ hMp hTw v A D' hA hKc'
  obtain ⟨χ, hKu', hKu⟩ := hKR
  obtain ⟨N₁, hN₁, hχ1⟩ := chi_triv 𝒯 l N χ _ hKu' (Fact.out : l.Prime).ne_zero
  obtain ⟨-, x₁, hx₁, -⟩ := hLvK χ ⟨N₁, hN₁, hχ1⟩
  obtain ⟨-, x₂, -, hu⟩ := hLvK (χ ^ p) ⟨N₁, hN₁, fun g hg => by
    change (χ g) ^ p = 1
    exact (congrArg (· ^ p) (hχ1 g hg)).trans (one_pow p)⟩
  have hpm1 : pm (eL 𝒯 p N) (frobeniusEquiv k p) (heL 𝒯 p N) x = p • x₁ := by
    rw [hu _ (hKuT p l K k 𝒯 N χ x hKu), hu _ (hKuP l K k 𝒯.T 𝒯.Pg 𝒯.ρ N χ x₁ p hx₁)]
  have hold := hLC hZle v A D X D₀ x₁ hA hKc hX hiX ⟨χ, hKu', hx₁⟩
  have hFrR := hFr p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 Zm' hZm' J hJ hMp hTw hPu A D D' hKc hKc'
  have hle2 : subfieldInTwist 𝒯 p 𝓕.Z ≤ fx k (𝒯.twL p).ρ N := hle'
  have hyp255 := hPuT p K k hac 𝒯 N 𝓕.Z hZle hle2 hZm.1 hFo D
  show pu (IntermediateField.inclusion hle2) (QuotientAddGroup.mk (D' : B.HDiv k (subfieldInTwist 𝒯 p 𝓕.Z))) = 𝓕.n • x
  rw [hFrR, map_nsmul, hyp255, hold, map_nsmul, smul_comm, ← map_nsmul, ← hpm1, pm_symm_apply_pm]

end PadicSections.G.TwistLevelCondition
