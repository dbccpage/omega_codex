import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.AdmissibleTranslations
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.SystemExistence
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp

def ThX : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i μ (J : ℕ) (c : Fin J → ℂ)
      (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))), (∀ j, ∀ p ∈ l j, p.1 ∉ Tw.S) →
      (∀ s, g.InAdelicSymmetricSpace s → S.Φf i μ s = ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => S.Φf i 0 (g.act s (x * t⁻¹))) t) →
      (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 = ∑ j, c j * (g.Z _).WhittakerCoefficientAt (hw (g.θ (S.Φ i 0)) t (l j)) 1

def Inv : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (x : RamanujanSelberg.G k N), g.bar (g.bar x) = x

theorem act_mem_symmetricSpace₃ (hI : Inv) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (s x : RamanujanSelberg.G k N)
    (hs : g.InAdelicSymmetricSpace s) : g.InAdelicSymmetricSpace (g.act s x) := by
  have h1 : g.bar (g.bar x) = x := hI k g N x
  have h2 : ∀ a b : RamanujanSelberg.G k N, g.bar (a * b) = g.bar a * g.bar b := fun a b => map_mul _ a b
  have h3 : ∀ a : RamanujanSelberg.G k N, g.bar a⁻¹ = (g.bar a)⁻¹ := fun a => map_inv _ a
  unfold GlobalChoices.InAdelicSymmetricSpace at *
  unfold GlobalChoices.act
  rw [h2, h2, h3, h1]
  calc x⁻¹ * s * g.bar x * ((g.bar x)⁻¹ * g.bar s * x) = x⁻¹ * (s * g.bar s) * x := by group
    _ = 1 := by rw [hs]; group

def ThetaHeckeWordExpansion : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i,
      (∀ l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k)), (∀ p ∈ l, p.1 ∉ Tw.S) → ∀ y,
        HasSum (fun s : g.RationalSymmetricSpaceModCenter (2 * n + 1) => S.Φa (g.act s.out.1.1 y) *
          l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => S.Φf i 0 (g.act s.out.1.1 (y * x * t⁻¹))) t)
          (hw (g.θ (S.Φ i 0)) t l y)) ∧
      (∀ l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k)), (∀ p ∈ l, p.1 ∉ Tw.S) →
        MeasureTheory.IntegrableOn (fun u : AdelicUpperUnipotent k (2 * n + 1) => hw (g.θ (S.Φ i 0)) t l (u.1 * 1) * ((g.Z _).χ u.1)⁻¹)
          (g.Z _).DU (g.Z _).μU)

def Fin1 {k : Fld} [NumberField k] {N : ℕ} (u : RamanujanSelberg.G k N) : Prop := ∀ a b, (u.val a b).1 = if a = b then 1 else 0

def ThR : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (u : RamanujanSelberg.G k N), Fin1 u → Fin1 (g.bar u)

theorem act_act {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (s y z : RamanujanSelberg.G k N) :
    g.act (g.act s y) z = g.act s (y * z) := by
  unfold GlobalChoices.act GlobalChoices.bar
  rw [map_mul, mul_inv_rev]
  group

theorem th_of (hI : Inv) (h : ThetaHeckeWordExpansion) : ThX := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, hA⟩ := h hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ Tw hN S t ht i μ J c l hl hΦ => ?_⟩
  obtain ⟨hsum, hint⟩ := hA κ hκ Tw hN S t ht i
  have hpt : ∀ y, g.θ (S.Φ i μ) y = ∑ j, c j * hw (g.θ (S.Φ i 0)) t (l j) y := by
    intro y
    have hs : HasSum (fun s : g.RationalSymmetricSpaceModCenter (2 * n + 1) => ∑ j, c j * (S.Φa (g.act s.out.1.1 y) *
        (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => S.Φf i 0 (g.act s.out.1.1 (y * x * t⁻¹))) t))
        (∑ j, c j * hw (g.θ (S.Φ i 0)) t (l j) y) :=
      hasSum_sum fun j _ => (hsum (l j) (hl j) y).mul_left (c j)
    unfold GlobalChoices.θ
    refine Eq.trans (tsum_congr fun s => ?_) hs.tsum_eq
    show S.Φa (g.act s.out.1.1 y) * S.Φf i μ (g.act s.out.1.1 y) = _
    rw [hΦ _ (act_mem_symmetricSpace₃ hI g _ y s.out.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [act_act, mul_assoc]
    ring
  unfold Fix.WhittakerCoefficientAt
  simp only [hpt, Finset.sum_mul]
  simp only [mul_assoc]
  rw [MeasureTheory.integral_finsetSum _ fun j _ => (hint (l j) (hl j)).const_mul (c j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_const_mul]

def SpX : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i, ∃ (m : Mem Tw i → ℂ) (a : Mem Tw i → RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ),
      (∀ τ, m τ ≠ 0 → (∀ w b, a τ w b ≠ 0) ∧ ∀ p, pl p ∉ (W0 T Tw n gc).S →
        (∑ b, a τ (wOf p) b ^ deg p - mu p) / (Real.sqrt (deg p) : ℂ) = (W0 T Tw n gc).x i p ((W0 T Tw n gc).ev i τ).2) ∧
      ∀ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))),
        (∀ j, ∀ p ∈ l j, p.1 ∉ Tw.S) →
        ∑ j, c j * (g.Z _).WhittakerCoefficientAt (hw (g.θ (S.Φ i 0)) t (l j)) 1 =
          ∑ᶠ τ : Mem Tw i, m τ * ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a τ p.1) p.2).prod

theorem assemble (hTh : ThX) (hSp : SpX) : ArtinGalois.BaseChangeLemmaOfInputs.NSpecN := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.NSpecN
  intro hIn hSubgroupTreeOfCharts hSat hFC
  unfold SpectralSideExpansion ForallGlobalChoices ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, h1⟩ := hTh hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, h2⟩ := hSp hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hN S => ?_⟩
  obtain ⟨t, ht1, ht2, ht3⟩ := S.hk
  have hT : TOk S t := ⟨ht1, ht2, fun i => (ht3 i).1⟩
  choose m a hma hsp using fun i => h2 κ (le_of_max_le_right hκ) Tw hN S t hT i
  refine ⟨m, fun i μ hμ => ?_⟩
  obtain ⟨J, c, l, hl, hid, hΦ⟩ := (ht3 i).2 μ hμ
  rw [h1 κ (le_of_max_le_left hκ) Tw hN S t hT i μ J c l hl hΦ, hsp i J c l hl]
  refine finsum_congr fun τ => ?_
  by_cases h0 : m i τ = 0
  · rw [h0, zero_mul, zero_mul]
  obtain ⟨ha0, hax⟩ := hma i τ h0
  congr 1
  rw [hid (a i τ) ha0]
  unfold mon mono
  exact Finsupp.prod_congr fun p hp => congrArg (· ^ μ p) (hax p (hμ p hp))

def sv {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (n : ℕ) (t : Tw.Dat) (w : RamanujanSelberg.Pl k) (b : Fin (2 * n + 1)) : ℂ :=
  (satAt Tw t w).toList.getD b.val 1

def ThetaCuspFormExpansion : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i, ∃ m : Mem Tw i → ℂ,
      ∀ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))),
        (∀ j, ∀ p ∈ l j, p.1 ∉ Tw.S) →
        ∑ j, c j * (g.Z _).WhittakerCoefficientAt (hw (g.θ (S.Φ i 0)) t (l j)) 1 =
          ∑ᶠ τ : Mem Tw i, m τ * ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod

def SpM : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ i (τ : Mem Tw i),
    (∀ w b, sv Tw n τ.1 w b ≠ 0) ∧ ∀ p, pl p ∉ (W0 T Tw n gc).S →
      (∑ b, sv Tw n τ.1 (wOf p) b ^ deg p - mu p) / (Real.sqrt (deg p) : ℂ) = (W0 T Tw n gc).x i p ((W0 T Tw n gc).ev i τ).2

theorem spectral_decomposition_of_expansion (hE : ThetaCuspFormExpansion) (hM : SpM) : SpX := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, h⟩ := hE hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ Tw hN S t ht i => ?_⟩
  obtain ⟨m, hm⟩ := h κ hκ Tw hN S t ht i
  have hMM := hM hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn Tw hN i
  exact ⟨m, fun τ => sv Tw n τ.1, fun τ _ => hMM τ, hm⟩

theorem assemble' (hTh : ThX) (hE : ThetaCuspFormExpansion) (hM : SpM) : ArtinGalois.BaseChangeLemmaOfInputs.NSpecN := assemble hTh (spectral_decomposition_of_expansion hE hM)

section shape
open ArtinGaloisProofs.g1true
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem floor_of (Tw : Tower2 k) (i : Fam Tw) (τ : Mem Tw i) : τ.1 ∈ Tw.Floor i.1 := by
  obtain ⟨t₀, -, hF⟩ := i.2.2
  exact ((Set.ext_iff.1 hF τ.1).1 τ.2.1).1

theorem trace_ev_eq_powerSum_satAt (hM : MemShape) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hN : Tw.N = 2 * n + 1) (i : Fam Tw) (τ : Mem Tw i)
    (p : (places k).P) (hp : wOf p ∉ Tw.S) :
    (W0 T Tw n gc).tracePowerAtPrime i p ((W0 T Tw n gc).ev i τ).2 = ((satAt Tw τ.1 (wOf p)).map (· ^ ArtinGalois.AW.Places.deg p)).sum := by
  have ht := floor_of Tw i τ
  obtain ⟨⟨v, b, m⟩, hbm⟩ := p
  have hv : v.1 ∉ Tw.S := by
    intro h
    apply hp
    simp only [wOf]
    split_ifs
    · exact (conjOf_mem_iff Tw _).2 h
    · exact h
  obtain ⟨hnorm, hconj, hshape⟩ := hM k Tw n i.1 hk hN τ.1 ht v.1 hv
  have hcard : (satAt Tw τ.1 v.1).card = 2 * n + 1 := (satAt_card Tw ht _ hv).trans hN
  show (if (places k).split v then
      (if b = true then (starRingEnd ℂ) (((zeta Tw i v : ℂ) • (pointAt Tw n i τ.1 v).val.val) ^ (m : ℕ)).trace
        else (((zeta Tw i v : ℂ) • (pointAt Tw n i τ.1 v).val.val) ^ (m : ℕ)).trace)
    else ((pointAt Tw n i τ.1 v).val.val ^ (m : ℕ)).trace) = _
  by_cases hs : (places k).split v
  · rw [if_pos hs]
    have hz0 : (zeta Tw i v : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hd : ∀ a : Fin (2 * n + 1), ‖(satAt Tw τ.1 v.1).toList.getD a.val 1‖ = 1 := by
      intro a
      have hl : a.val < (satAt Tw τ.1 v.1).toList.length := by rw [Multiset.length_toList, hcard]; exact a.isLt
      rw [List.getD_eq_getElem _ _ hl]
      exact hnorm _ (Multiset.mem_toList.1 (List.getElem_mem hl))
    have hU : Matrix.diagonal (fun a : Fin (2 * n + 1) =>
        ((zeta Tw i v : ℂ))⁻¹ * ((satAt Tw τ.1 v.1).toList.getD a.val 1)) ∈ ArtinGalois.AW.OddUnitaryGroup n := by
      refine diagonal_mem_UN _ fun a => ?_
      rw [norm_mul, hd a, norm_inv, Circle.norm_coe, inv_one, one_mul]
    have hG : (⟨_, hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ ArtinGalois.AW.grp n ((places k).split v) := by
      show if (places k).split v then _ else _
      rw [if_pos hs]
      show Matrix.det (Matrix.diagonal _) = 1
      rw [Matrix.det_diagonal, Finset.prod_mul_distrib, prod_getD _ hcard, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, zeta_spec hM hk Tw n hN i v hv τ.1 τ.2.1, hN, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz0)]
    have hval : (pointAt Tw n i τ.1 v).val.val = Matrix.diagonal (fun a : Fin (2 * n + 1) =>
        ((zeta Tw i v : ℂ))⁻¹ * ((satAt Tw τ.1 v.1).toList.getD a.val 1)) := by
      rw [pointAt, if_pos hs]
      exact mkG_val _ _ hU hG
    rw [hval, smul_diag_pow_trace]
    simp only [mul_inv_cancel_left₀ hz0]
    rw [sum_getD _ hcard]
    cases b
    · rfl
    · rw [if_pos rfl, conj_sum hnorm, ← hconj]
      rfl
  · rw [if_neg hs]
    have hb : b = false := by
      cases b
      · rfl
      · exact absurd (hbm rfl) hs
    subst hb
    have hfix : conjOf v.1 = v.1 := not_not.1 hs
    have hex := hshape hfix
    have hl : ∀ j, ‖hex.choose j‖ = 1 := by
      intro j
      apply hnorm
      refine (congrArg (hex.choose j ∈ ·) hex.choose_spec).mpr ?_
      exact Multiset.mem_add.2 (Or.inr (Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, by simp⟩))
    have hval : (pointAt Tw n i τ.1 v).val.val = Matrix.diagonal (dfun hex.choose) := by
      rw [pointAt, if_neg hs, dif_pos hex]
      obtain ⟨hU, hG⟩ := diagonal_dfun_mem_grp ((places k).split v) hs hex.choose hl
      exact mkG_val _ _ hU hG
    rw [hval, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp only [Pi.pow_apply]
    rw [sum_dfun_pow, ← pair_sum]
    exact (congrArg (fun s : Multiset ℂ => (s.map (· ^ (m : ℕ))).sum) hex.choose_spec).symm
end shape

theorem spM_shape (hM : MemShape) : SpM := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn Tw hN i τ
  have ht := floor_of Tw i τ
  refine ⟨fun w b => ?_, fun p hp => ?_⟩
  · unfold sv
    by_cases hw : w ∈ Tw.S
    · have h0 : satAt Tw τ.1 w = 0 := by unfold satAt; rw [dif_neg (not_not.2 hw)]
      rw [h0]; simp
    · have hnorm := (hM k Tw n i.1 hB hN τ.1 ht w hw).1
      have hcard : (satAt Tw τ.1 w).card = 2 * n + 1 := (ArtinGaloisProofs.g1true.satAt_card Tw ht _ hw).trans hN
      have hl : b.val < (satAt Tw τ.1 w).toList.length := by rw [Multiset.length_toList, hcard]; exact b.isLt
      rw [List.getD_eq_getElem _ _ hl]
      intro h0
      have := hnorm _ (Multiset.mem_toList.1 (List.getElem_mem hl))
      rw [h0, norm_zero] at this
      exact zero_ne_one this
  · have hwp : wOf p ∉ Tw.S := by
      intro h
      apply hp
      have h' : (pl p).1 ∈ Tw.S := by
        simp only [wOf] at h
        split_ifs at h
        · exact (ArtinGaloisProofs.g1true.conjOf_mem_iff Tw _).1 h
        · exact h
      have : (⟨(pl p).1, (pl p).2⟩ : (places k).V) ∈ Finset.subtype Chosen Tw.S := Finset.mem_subtype.2 h'
      exact this
    have hcard : (satAt Tw τ.1 (wOf p)).card = 2 * n + 1 :=
      (ArtinGaloisProofs.g1true.satAt_card Tw ht _ hwp).trans hN
    unfold TowerWithFamilies.x
    rw [trace_ev_eq_powerSum_satAt hM hB T Tw n gc hN i τ p hwp]
    unfold sv
    rw [ArtinGaloisProofs.g1true.sum_getD _ hcard]
    rfl

def HeckeDoubleCosetFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ) (x : GL (Fin N) (w.adicCompletion k)),
  (MulAction.orbit (RamanujanSelberg.KO w N) (x : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)).Finite

def TranslatedThetaFiniteDecomposition : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i, ∃ φ : Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ,
      (∀ z, g.θ (S.Φ i 0) (z * t⁻¹) = ∑ᶠ τ, φ τ z) ∧
      (∀ τ, ∀ w ∉ Tw.S, RamanujanSelberg.Sat w (φ τ) (Finset.univ.val.map (sv Tw n τ.1 w))) ∧
      (∀ τ, MeasureTheory.IntegrableOn (fun u : AdelicUpperUnipotent k (2 * n + 1) => φ τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹)
        (g.Z _).DU (g.Z _).μU)

set_option synthInstance.maxHeartbeats 400000 in
def ThetaCuspidalityAnalytic : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i,
      Continuous (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) ∧ (∃ C, ∀ z, ‖g.θ (S.Φ i 0) (z * t⁻¹)‖ ≤ C) ∧
      (∀ r, 0 < r → r < 2 * n + 1 → ∀ (μ : MeasureTheory.Measure (RamanujanSelberg.Blk (2 * n + 1) r → RamanujanSelberg.Ad k))
        [μ.IsAddHaarMeasure] (D : Set (RamanujanSelberg.Blk (2 * n + 1) r → RamanujanSelberg.Ad k)),
        MeasureTheory.IsAddFundamentalDomain
          (AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk (2 * n + 1) r => AdeleRing.principalSubgroup (𝓞 k) k) D μ →
        ∀ y, ∫ x in D, g.θ (S.Φ i 0) (RamanujanSelberg.uni x * y * t⁻¹) ∂μ = 0) ∧
      ∀ τ : k →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) l

section hecke
variable {k : Fld} [NumberField k] {N : ℕ}

theorem hecke_sum (hF : HeckeDoubleCosetFinite) {ι : Type} (s : Finset ι) (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k))
    (F : ι → RamanujanSelberg.G k N → ℂ) (z : RamanujanSelberg.G k N) :
    RamanujanSelberg.hecke w x (fun y => ∑ a ∈ s, F a y) z = ∑ a ∈ s, RamanujanSelberg.hecke w x (F a) z := by
  unfold RamanujanSelberg.hecke
  have hO := hF k w N x
  rw [finsum_mem_eq_finite_toFinset_sum _ hO]
  simp only [finsum_mem_eq_finite_toFinset_sum _ hO]
  exact Finset.sum_comm

theorem hecke_smul (hF : HeckeDoubleCosetFinite) (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) (C : ℂ)
    (F : RamanujanSelberg.G k N → ℂ) (z : RamanujanSelberg.G k N) : RamanujanSelberg.hecke w x (fun y => C * F y) z = C * RamanujanSelberg.hecke w x F z := by
  unfold RamanujanSelberg.hecke
  have hO := hF k w N x
  rw [finsum_mem_eq_finite_toFinset_sum _ hO, finsum_mem_eq_finite_toFinset_sum _ hO, Finset.mul_sum]

theorem hecke_left (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) (F : RamanujanSelberg.G k N → ℂ) (y z : RamanujanSelberg.G k N) :
    RamanujanSelberg.hecke w x (fun a => F (y * a)) z = RamanujanSelberg.hecke w x F (y * z) := by
  unfold RamanujanSelberg.hecke
  simp only [mul_assoc]

theorem word_sum (hF : HeckeDoubleCosetFinite) {ι : Type} (s : Finset ι)
    (l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))) (F : ι → RamanujanSelberg.G k N → ℂ) :
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun y => ∑ a ∈ s, F a y) =
      fun z => ∑ a ∈ s, l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (F a) z := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    funext z
    simp only [List.foldr_cons]
    rw [ih, hecke_sum hF]

theorem word_eig (hF : HeckeDoubleCosetFinite) (hSat : SatakeG) (φ : RamanujanSelberg.G k N → ℂ) (a : RamanujanSelberg.Pl k → Fin N → ℂ) (Sg : Finset (RamanujanSelberg.Pl k))
    (hsat : ∀ w ∉ Sg, RamanujanSelberg.Sat w φ (Finset.univ.val.map (a w))) (ha : ∀ w b, a w b ≠ 0)
    (l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))) (hl : ∀ p ∈ l, p.1 ∉ Sg) (y : RamanujanSelberg.G k N) :
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => φ (y * x)) =
      fun z => (l.map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod * φ (y * z) := by
  induction l with
  | nil => funext z; simp
  | cons p l ih =>
    funext z
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [ih fun q hq => hl q (List.mem_cons_of_mem _ hq), hecke_smul hF, hecke_left]
    rw [(hSat k p.1 N).1 φ (a p.1) p.2 (y * z) (hsat p.1 (hl p List.mem_cons_self)) (ha p.1)]
    ring
end hecke

theorem thetaCuspFormExpansion_of (hF : HeckeDoubleCosetFinite) (hM : MemShape) (hD : TranslatedThetaFiniteDecomposition) : ThetaCuspFormExpansion := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, h⟩ := hD hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ Tw hN S t ht i => ?_⟩
  obtain ⟨φ, hdec, hsat, hint⟩ := h κ hκ Tw hN S t ht i
  let _ : Fintype (Mem Tw i) := Fintype.ofFinite _
  have hnz : ∀ τ : Mem Tw i, ∀ w b, sv Tw n τ.1 w b ≠ 0 := fun τ =>
    (spM_shape hM hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn Tw hN i τ).1
  refine ⟨fun τ => (g.Z _).WhittakerCoefficientAt (fun y => φ τ (y * t)) 1, fun J c l hl => ?_⟩
  have hhw : ∀ j y, hw (g.θ (S.Φ i 0)) t (l j) y =
      ∑ τ, ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod * φ τ (y * t) := by
    intro j y
    unfold hw
    have e1 : (fun x => g.θ (S.Φ i 0) (y * x * t⁻¹)) = fun x => ∑ τ ∈ Finset.univ, (fun τ x => φ τ (y * x)) τ x := by
      funext x
      rw [hdec (y * x), finsum_eq_sum_of_fintype]
    rw [e1, word_sum hF]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [word_eig hF hSat (φ τ) (sv Tw n τ.1) Tw.S (hsat τ) (hnz τ) (l j) (hl j) y]
  rw [finsum_eq_sum_of_fintype]
  unfold Fix.WhittakerCoefficientAt
  simp only [hhw, Finset.sum_mul]
  have hI : ∀ j (τ : Mem Tw i), MeasureTheory.Integrable (fun u : AdelicUpperUnipotent k (2 * n + 1) =>
      ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod * (φ τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹))
      (((g.Z _).μU).restrict (g.Z _).DU) := fun j τ => (hint τ).const_mul _
  have e : ∀ j, ∫ u in (g.Z _).DU, ∑ τ : Mem Tw i, ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod *
      φ τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹ ∂(g.Z _).μU = ∑ τ : Mem Tw i, ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod *
      ∫ u in (g.Z _).DU, φ τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹ ∂(g.Z _).μU := by
    intro j
    rw [MeasureTheory.integral_finsetSum _ (fun τ _ => by simpa only [mul_assoc] using hI j τ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext u
    ring
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem assembleF (hTh : ThX) (hE : ThetaCuspFormExpansion) : ArtinGalois.BaseChangeLemmaOfInputs.FSpecN := fun hM => assemble' hTh hE (spM_shape hM)

theorem assembleG (hTh : ThX) (hE : ThetaCuspFormExpansion) : ArtinGalois.BaseChangeLemmaOfInputs.GSpecN := fun _ => assembleF hTh hE

theorem assembleFin (hI : Inv) (hA : ThetaHeckeWordExpansion) (hF : HeckeDoubleCosetFinite) (hD : TranslatedThetaFiniteDecomposition) : ArtinGalois.BaseChangeLemmaOfInputs.GSpecN :=
  fun _ hM => assemble' (th_of hI hA) (thetaCuspFormExpansion_of hF hM hD) (spM_shape hM)

theorem assembleG' (hI : Inv) (hA : ThetaHeckeWordExpansion) (hE : ThetaCuspFormExpansion) : ArtinGalois.BaseChangeLemmaOfInputs.GSpecN := assembleG (th_of hI hA) hE
end ArtinGaloisProofs.ThetaSpectralExpansion
