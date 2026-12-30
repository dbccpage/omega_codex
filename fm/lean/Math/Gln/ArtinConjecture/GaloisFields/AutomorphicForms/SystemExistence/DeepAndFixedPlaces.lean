import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.Level
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix MeasureTheory Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem cornerInv_mono {n : ℕ} {g : GlobalChoices k} {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} {v : (places k).V} {r b b' : ℕ}
    (hb : b ≤ b') (h : CornerInv n g φ v r b) : CornerInv n g φ v r b' := by
  intro s u hs hu
  refine h s u hs (fun w hw => ⟨(hu w hw).1, fun i j => le_trans ((hu w hw).2 i j) (val_dvd w ?_)⟩)
  exact pow_dvd_pow _ hb

theorem splitLocalCondition_congr {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {i : ArtinGalois.PW.Fam Tw}
    {v : (places k).V} {h : (places k).split v} (hv : v ∈ (W0 T Tw n gc).S) {fv fv' : grp n ((places k).split v) → ℂ}
    {Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ} (hc : ClS T Tw n gc g i v h fv Φ) :
    ClS T Tw n gc g i v h fv' Φ := by
  obtain ⟨ω, E, hT, hU, hD, hbr⟩ := hc
  refine ⟨ω, E, hT, hU, hD, ?_⟩
  rw [if_pos hv] at hbr ⊢
  exact hbr

theorem exists_onePointFamily {F k0 : Type} [Field F] [NumberField F] [Field k0] [NumberField k0] [Algebra F k0] {G : Glob F k0}
    (Q : QS G) (m : ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (ω : Q.x.Kˣ →* ℂˣ)
    (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (W₁ W₂ : Q.x.G (m + 1) → ℂ) (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹)
    (h1 : W₁ 1 = 1) (h2 : W₂ 1 = 1)
    (htemp : ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → (r Q.x (m + 1) σ₁).IsTemperedParameter ∧ (r Q.x (m + 1) σ₂).IsTemperedParameter)
    (hs₁ : SmoothW W₁) (hs₂ : SmoothW W₂) (hT : Q.Test ω Φ) (hmean : ∀ g₁ g₂, Q.SplitWhittakerOfTestFunction Φ g₁ g₂ = W₁ g₁ * W₂ g₂) :
    ∃ E : SplitWhittakerFamily Q m Φ, IsUniformSplitFamily E ∧ ∀ o, E.τ₁ o = σ₁ ∧ E.τ₂ o = σ₂ ∧ E.W₁ o = W₁ ∧ E.W₂ o = W₂ ∧ E.f o = 1 := by
  obtain ⟨V₁, hV₁, hi₁⟩ := hs₁
  obtain ⟨V₂, hV₂, hi₂⟩ := hs₂
  obtain ⟨⟨V₃, hV₃, hi₃⟩, -, -⟩ := hT
  have h13 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) ∈ V₃ := mem_of_mem_nhds hV₃
  let E : SplitWhittakerFamily Q m Φ :=
    { Ω := Unit
      μ := Measure.dirac ()
      prob := inferInstance
      τ₁ := fun _ => σ₁
      τ₂ := fun _ => σ₂
      temp := fun a ε r hL _ => htemp a ε r hL
      W₁ := fun _ => W₁
      W₂ := fun _ => W₂
      wh := fun _ => ⟨hW₁, hW₂⟩
      one := fun _ => ⟨h1, h2⟩
      level := ⟨V₁ ∩ V₂ ∩ V₃, Filter.inter_mem (Filter.inter_mem hV₁ hV₂) hV₃, fun _ g h hh =>
        ⟨hi₁ g h hh.1.1, hi₂ g h hh.1.2, fun s => ⟨by
          have := hi₃ s h.val 1 hh.2 h13 (Matrix.isUnits_det_units h) (by simp)
          simpa using this, by
          have := hi₃ s 1 h.val h13 hh.2 (by simp) (Matrix.isUnits_det_units h)
          simpa using this⟩⟩⟩
      meas := fun _ _ => measurable_const
      f := fun _ => 1
      fb := ⟨1, fun _ => by simp⟩
      integ := fun _ _ => integrable_const _
      mean := fun g₁ g₂ => by rw [hmean]; simp
      gmeas := fun _ _ _ _ => measurable_const }
  exact ⟨E, Or.inr (show Subsingleton Unit from inferInstance), fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem residueCard_splitPlace_eq₂ (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) : (g.Qs v h).x.q = (places k).q v := by
  have hw := (g.hs v h).1
  show Ideal.absNorm (g.Qs v h).w.asIdeal = Ideal.absNorm v.1.asIdeal
  rw [hw]

def SplitLocalTestForExponent (m O : ℕ) : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ C : ℝ, ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ),
    ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → (∀ z, ‖(ω z : ℂ)‖ = 1) → Q.Dist σ₁ σ₂ →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧
      (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧ SmoothW W₁ ∧ SmoothW W₂ ∧
      ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (Q.SplitTestFunctionOfWhittaker W₁ W₂) B a y ∧ B ≤ C * (Q.x.q : ℝ) ^ (O * e) ∧
        (a : ℝ) ≤ O * e + C ∧ (∀ r, y r ≤ C * (Q.x.q : ℝ) ^ (-(2 * e * r * (m + 1 - r) : ℝ))) ∧
        (∀ r, 2 * r < m + 1 → CornerLoc (Q.SplitTestFunctionOfWhittaker W₁ W₂) r (r * e + ⌈C⌉₊)) ∧
        ∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ z : Q.x.Kˣ, ∀ a b : Fin (m + 1),
          ‖((z : Q.x.K) • s) a b‖ ≤ (Q.x.q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val)) ∧
          ‖((z : Q.x.K)⁻¹ • s⁻¹) a b‖ ≤ (Q.x.q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val))

def KeyS (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (O : ℕ) (v : (places k).V)
    (h : (places k).split v) (Cv : ℝ) (Φv : ArtinGalois.PW.Fam Tw → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) :
    Prop :=
  0 ≤ Cv ∧ ∀ i, ClS T Tw n gc g i v h (fun _ => 1) (Φv i) ∧
    (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (fun s => Φv i (cpt (g.Qs v h).w s).val) v B a y ∧
      (v.1 ∈ Tw.Sd → B ≤ Cv * (((places k).q v : ℕ) : ℝ) ^ (O * i.1) ∧ (a : ℝ) ≤ O * i.1 + Cv ∧
        ∀ r, y r ≤ Cv * (((places k).q v : ℕ) : ℝ) ^ (-(2 * i.1 * r * (2 * n + 1 - r) : ℝ))) ∧
      (v.1 ∉ Tw.Sd → B ≤ Cv ∧ (a : ℝ) ≤ Cv ∧ ∀ r, y r ≤ Cv)) ∧
    (∀ r ≤ n, CornerInv n g (fun s => Φv i (cpt (g.Qs v h).w s).val) v r (if v.1 ∈ Tw.Sd then r * i.1 + ⌈Cv⌉₊ else ⌈Cv⌉₊)) ∧
    (v.1 ∈ Tw.Sd → ∀ s, g.InAdelicSymmetricSpace s → Φv i (cpt (g.Qs v h).w s).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
      (∀ w ∉ above v, z.val.2 w = 1) ∧ z.val.1 = 1 ∧ ∀ w ∈ above v, ∀ a b : Fin (2 * n + 1),
        ‖(cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖ ≤ (((places k).q v : ℕ) : ℝ) ^ (Cv + (i.1 : ℝ) * ((b.val : ℝ) - a.val)))

theorem keyS_deep (hBr : AdelicBoundsOfSplitLocalBounds) (hC : AdelicConjugationCompatible) {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants}
    (hB : BaseField k) (g : GlobalChoices k) {O : ℕ} (hO : SplitLocalTestForExponent (2 * n) O) (v : (places k).V) (h : (places k).split v)
    (hv : v ∈ (W0 T Tw n gc).S) (hd : v.1 ∈ Tw.Sd)
    (hfam : ∀ i : ArtinGalois.PW.Fam Tw, ∃ σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1),
      (∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ, Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
        ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁) ∧
      σ₁.Generic ∧ σ₂.Generic ∧ (g.Qs v h).Dist σ₁ σ₂ ∧ σ₁.IsDual σ₂ ∧ (∃ ω, σ₂.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1) ∧
      (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
        (r (g.Qs v h).x (2 * n + 1) σ₁).IsTemperedParameter ∧ (r (g.Qs v h).x (2 * n + 1) σ₂).IsTemperedParameter) ∧ ArtinGalois.EllipticPrimeRank.Ell i.1 σ₁) :
    ∃ Cv Φv, KeyS T Tw n gc g O v h Cv Φv := by
  obtain ⟨hw, hND, hNDy, -⟩ := g.hs v h
  obtain ⟨C, hCd⟩ := hO _ _ g.G (g.Qs v h) hND hNDy
  have hq := residueCard_splitPlace_eq₂ g v h
  have hC0 : C ≤ max C 0 := le_max_left _ _
  have key : ∀ i : ArtinGalois.PW.Fam Tw, ∃ Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ,
      ClS T Tw n gc g i v h (fun _ => 1) Φ ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (fun s => Φ (cpt (g.Qs v h).w s).val) v B a y ∧
        (v.1 ∈ Tw.Sd → B ≤ max C 0 * (((places k).q v : ℕ) : ℝ) ^ (O * i.1) ∧ (a : ℝ) ≤ O * i.1 + max C 0 ∧
          ∀ r, y r ≤ max C 0 * (((places k).q v : ℕ) : ℝ) ^ (-(2 * i.1 * r * (2 * n + 1 - r) : ℝ))) ∧
        (v.1 ∉ Tw.Sd → B ≤ max C 0 ∧ (a : ℝ) ≤ max C 0 ∧ ∀ r, y r ≤ max C 0)) ∧
      (∀ r ≤ n, CornerInv n g (fun s => Φ (cpt (g.Qs v h).w s).val) v r
        (if v.1 ∈ Tw.Sd then r * i.1 + ⌈max C 0⌉₊ else ⌈max C 0⌉₊)) ∧
      (v.1 ∈ Tw.Sd → ∀ s, g.InAdelicSymmetricSpace s → Φ (cpt (g.Qs v h).w s).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
        (∀ w ∉ above v, z.val.2 w = 1) ∧ z.val.1 = 1 ∧ ∀ w ∈ above v, ∀ a b : Fin (2 * n + 1),
          ‖(cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖ ≤
            (((places k).q v : ℕ) : ℝ) ^ (max C 0 + (i.1 : ℝ) * ((b.val : ℝ) - a.val))) := by
    intro i
    obtain ⟨σ₁, σ₂, hLc, hg1, hg2, hDi, hDu, ⟨ω, hω, hωu⟩, htemp, hEll⟩ := hfam i
    obtain ⟨W₁, hW₁, W₂, hW₂, h1, h2, hT, hmean, hs1, hs2, B, a, y, hPB, hBd, ha, hy, hcor, hshp⟩ :=
      hCd i.1 σ₁ σ₂ ω hEll hg1 hg2 hω hωu hDi
    obtain ⟨E, hEU, hE⟩ := exists_onePointFamily (g.Qs v h) (2 * n) _ ω σ₁ σ₂ W₁ W₂ hW₁ hW₂ h1 h2 htemp hs1 hs2 hT hmean
    obtain ⟨hPBg, hCor, hShg⟩ := hBr hC k hB g n v h _ B a y hPB
    rw [hq] at hBd hy
    refine ⟨(g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂, ⟨ω, E, hT, hEU, fun o => by rw [(hE o).1, (hE o).2.1]; exact hDu, ?_⟩,
      ⟨B, a, y, hPBg, fun _ => ⟨?_, ?_, ?_⟩, fun h' => absurd hd h'⟩, fun r hr => ?_, fun _ s hs hne => ?_⟩
    · rw [if_pos hv]
      intro o
      rw [(hE o).2.2.2.2, (hE o).2.2.1, (hE o).2.2.2.1, (hE o).1]
      exact ⟨rfl, rfl, hLc⟩
    · exact le_trans hBd (mul_le_mul_of_nonneg_right hC0 (by positivity))
    · linarith
    · intro r
      have := hy r
      push_cast at this ⊢
      exact le_trans this (mul_le_mul_of_nonneg_right hC0 (by positivity))
    · rw [if_pos hd]
      exact cornerInv_mono (Nat.add_le_add_left (Nat.ceil_mono hC0) _) (hCor r _ (hcor r (by omega)))
    · obtain ⟨z, hz1, hz2, hz3, hz4⟩ := hShg C i.1 hshp s hs hne
      refine ⟨z, hz1, hz2, hz3, fun w hw a' b' => le_trans (hz4 w hw a' b') ?_⟩
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast q_ge_one v) (by linarith)
  choose Φv hΦv using key
  exact ⟨max C 0, Φv, le_max_right _ _, hΦv⟩

theorem keyS_fix (hBr : AdelicBoundsOfSplitLocalBounds) (hC : AdelicConjugationCompatible) (hSf : LocalTestFunctionFinitePlaces) (hLoc : LocalWhittakerBounds₂) {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS}
    {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} (hB : BaseField k) (g : GlobalChoices k) (O : ℕ) (v : (places k).V)
    (h : (places k).split v) (hv : v ∈ (W0 T Tw n gc).S) (hd : v.1 ∉ Tw.Sd) {M : ℕ}
    (τ0 : Fin M → LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1) × LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1))
    (hτ0 : ∀ j, (τ0 j).1.SC ∧ (τ0 j).1.Generic ∧ (τ0 j).2.Generic ∧ (g.Qs v h).Dist (τ0 j).1 (τ0 j).2)
    (hfam : ∀ i : ArtinGalois.PW.Fam Tw, ∃ σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1),
      (∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ, Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
        ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁) ∧
      σ₁.IsDual σ₂ ∧ (∃ ω, σ₂.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1) ∧
      (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
        (r (g.Qs v h).x (2 * n + 1) σ₁).IsTemperedParameter ∧ (r (g.Qs v h).x (2 * n + 1) σ₂).IsTemperedParameter) ∧
      ∃ (j : Fin M) (χ : (g.Qs v h).x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ ∧ (τ0 j).1.IsDetCharacterTwist χ σ₁ ∧ (τ0 j).2.IsDetCharacterTwist χ⁻¹ σ₂) :
    ∃ Cv Φv, KeyS T Tw n gc g O v h Cv Φv := by
  obtain ⟨hw, hND, hNDy, -⟩ := g.hs v h
  have hj : ∀ j, ∃ C : ℝ, ∀ (χ : (g.Qs v h).x.Kˣ →* ℂˣ) (σ₁' σ₂' : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1))
      (ω : (g.Qs v h).x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ → (τ0 j).1.IsDetCharacterTwist χ σ₁' → (τ0 j).2.IsDetCharacterTwist χ⁻¹ σ₂' → σ₂'.IsCentralCharacter ω →
      (∀ z, ‖(ω z : ℂ)‖ = 1) →
      ∃ W₁ ∈ σ₁'.Wh (g.Qs v h).D.ψ, ∃ W₂ ∈ σ₂'.Wh (g.Qs v h).D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧
        (g.Qs v h).Test ω ((g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂) ∧
        (∀ g₁ g₂, (g.Qs v h).SplitWhittakerOfTestFunction ((g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧ SmoothW W₁ ∧ SmoothW W₂ ∧
        ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds ((g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂) B a y ∧ B ≤ C ∧ (a : ℝ) ≤ C ∧
          (∀ r, y r ≤ C) ∧ ∀ r, 2 * r < 2 * n + 1 → CornerLoc ((g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂) r ⌈C⌉₊ :=
    fun j => hSf hLoc (2 * n) _ _ g.G (g.Qs v h) hND hNDy (τ0 j).1 (τ0 j).2 (hτ0 j).1 (hτ0 j).2.1 (hτ0 j).2.2.1
      (hτ0 j).2.2.2
  choose Cj hCj using hj
  set Cv : ℝ := ∑ j, |Cj j| with hCv
  have hle : ∀ j, Cj j ≤ Cv := fun j =>
    le_trans (le_abs_self _) (Finset.single_le_sum (f := fun j => |Cj j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have key : ∀ i : ArtinGalois.PW.Fam Tw, ∃ Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ,
      ClS T Tw n gc g i v h (fun _ => 1) Φ ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (fun s => Φ (cpt (g.Qs v h).w s).val) v B a y ∧
        (v.1 ∈ Tw.Sd → B ≤ Cv * (((places k).q v : ℕ) : ℝ) ^ (O * i.1) ∧ (a : ℝ) ≤ O * i.1 + Cv ∧
          ∀ r, y r ≤ Cv * (((places k).q v : ℕ) : ℝ) ^ (-(2 * i.1 * r * (2 * n + 1 - r) : ℝ))) ∧
        (v.1 ∉ Tw.Sd → B ≤ Cv ∧ (a : ℝ) ≤ Cv ∧ ∀ r, y r ≤ Cv)) ∧
      ∀ r ≤ n, CornerInv n g (fun s => Φ (cpt (g.Qs v h).w s).val) v r
        (if v.1 ∈ Tw.Sd then r * i.1 + ⌈Cv⌉₊ else ⌈Cv⌉₊) := by
    intro i
    obtain ⟨σ₁, σ₂, hLc, hDu, ⟨ω, hω, hωu⟩, htemp, j, χ, hχ, ht1, ht2⟩ := hfam i
    obtain ⟨W₁, hW₁, W₂, hW₂, h1, h2, hT, hmean, hs1, hs2, B, a, y, hPB, hBd, ha, hy, hcor⟩ :=
      hCj j χ σ₁ σ₂ ω hχ ht1 ht2 hω hωu
    obtain ⟨E, hEU, hE⟩ := exists_onePointFamily (g.Qs v h) (2 * n) _ ω σ₁ σ₂ W₁ W₂ hW₁ hW₂ h1 h2 htemp hs1 hs2 hT hmean
    obtain ⟨hPBg, hCor, -⟩ := hBr hC k hB g n v h _ B a y hPB
    refine ⟨(g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂, ⟨ω, E, hT, hEU, fun o => by rw [(hE o).1, (hE o).2.1]; exact hDu, ?_⟩,
      ⟨B, a, y, hPBg, fun h' => absurd h' hd, fun _ => ⟨le_trans hBd (hle j), le_trans ha (hle j),
        fun r => le_trans (hy r) (hle j)⟩⟩, fun r hr => ?_⟩
    · rw [if_pos hv]
      intro o
      rw [(hE o).2.2.2.2, (hE o).2.2.1, (hE o).2.2.2.1, (hE o).1]
      exact ⟨rfl, rfl, hLc⟩
    · rw [if_neg hd]
      exact cornerInv_mono (Nat.ceil_mono (hle j)) (hCor r _ (hcor r (by omega)))
  choose Φv hΦv using key
  exact ⟨Cv, Φv, Finset.sum_nonneg (fun _ _ => abs_nonneg _),
    fun i => ⟨(hΦv i).1, (hΦv i).2.1, (hΦv i).2.2, fun h' => absurd h' hd⟩⟩

end ArtinGaloisProofs.TestSystemExistence
