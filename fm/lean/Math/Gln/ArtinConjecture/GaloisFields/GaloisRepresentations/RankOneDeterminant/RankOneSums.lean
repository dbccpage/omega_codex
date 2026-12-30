import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.DeterminantOfSum
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField Complex
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open Matrix (GeneralLinearGroup)

variable {K : Type} [Field K] [NumberField K]

def finitePlaceIdele₂ (u : RamanujanSelberg.Pl K) (y : (lf u).Kˣ) : (RamanujanSelberg.Ad K)ˣ := GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := 1) u (RamanujanSelberg.blockScalarDiagonal 1 y))
def jR (w : InfinitePlace K) (hw : w.IsReal) (y : ℝˣ) : (RamanujanSelberg.Ad K)ˣ :=
  GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w (InfinitePlace.Completion.ringEquivRealOfIsReal hw) (RamanujanSelberg.blockScalarDiagonal 1 y))
def complexPlaceIdele (w : InfinitePlace K) (E : w.Completion ≃+* ℂ) (z : ℂˣ) : (RamanujanSelberg.Ad K)ˣ :=
  GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w E (RamanujanSelberg.blockScalarDiagonal 1 z))

theorem det_finiteIdele_rank_one {n : ℕ} (hn : n = 1) (u : RamanujanSelberg.Pl K) (y : (lf u).Kˣ) :
    GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := n) u (RamanujanSelberg.blockScalarDiagonal n y)) = finitePlaceIdele₂ u y := by subst hn; rfl
theorem det_realIdele_rank_one {n : ℕ} (hn : n = 1) (w : InfinitePlace K) (hw : w.IsReal) (y : ℝˣ) :
    GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := n) w (InfinitePlace.Completion.ringEquivRealOfIsReal hw) (RamanujanSelberg.blockScalarDiagonal n y)) =
      jR w hw y := by subst hn; rfl
theorem det_complexIdele_rank_one {n : ℕ} (hn : n = 1) (w : InfinitePlace K) (E : w.Completion ≃+* ℂ) (z : ℂˣ) :
    GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := n) w E (RamanujanSelberg.blockScalarDiagonal n z)) = complexPlaceIdele w E z := by subst hn; rfl

theorem exists_character_comp_det_of_rank_one_form (hk : HeckeCharacterRankOneForm) (f : RamanujanSelberg.Form K) (hn : f.n = 1) :
    ∃ χ : (RamanujanSelberg.Ad K)ˣ →* Circle, IsUnitaryHeckeCharacter₇ χ ∧ ∀ g, f.φ g = f.φ 1 * (χ (GeneralLinearGroup.det g) : ℂ) := by
  obtain ⟨n, pos, φ, cusp⟩ := f
  dsimp only at hn ⊢
  subst hn
  exact (hk K).2 φ cusp

theorem phi_one_ne (f : RamanujanSelberg.Form K) (χ : (RamanujanSelberg.Ad K)ˣ →* Circle)
    (hχ : ∀ g, f.φ g = f.φ 1 * (χ (GeneralLinearGroup.det g) : ℂ)) : f.φ 1 ≠ 0 := by
  intro h
  apply f.cusp.ne
  funext g
  rw [hχ g, h, zero_mul]; rfl

theorem form_char (hone : CompOne) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (f : RamanujanSelberg.Form K) (hn : f.n = 1) (χ : (RamanujanSelberg.Ad K)ˣ →* Circle)
    (hχ : ∀ g, f.φ g = f.φ 1 * (χ (GeneralLinearGroup.det g) : ℂ)) (c : Fam K) (hc : OfForm r f c) :
    (∀ u w, ((c.fin u).ρ w).det = χ (finitePlaceIdele₂ u (a _ w))) ∧
    (∀ w hw, ∃ (e : Bool) (t : ℝ), c.re w hw = {(.inl (e, t), 0)} ∧
      ∀ y : ℝˣ, (χ (jR w hw y) : ℂ) = ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * I) y) ∧
    ∀ w hw, ∃ (k : ℤ) (t : ℝ), c.co w hw = {(k, t * I)} ∧ ∀ (E : w.Completion ≃+* ℂ), Continuous E →
      (∀ y : K, E (algebraMap K _ y) = w.embedding y) → ∀ z : ℂˣ, (χ (complexPlaceIdele w E z) : ℂ) = ArchimedeanLanglandsParameter.complexQuasiCharacter k (t * I) z := by
  have h1 := phi_one_ne f χ hχ
  obtain ⟨hF, hR, hC⟩ := hone a ε r hL K f c hn hc
  refine ⟨fun u w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have e1 := hF u w 1
    rw [one_mul, hχ, det_finiteIdele_rank_one hn] at e1
    exact (mul_right_cancel₀ h1 (by rw [mul_comm] at e1; exact e1)).symm
  · obtain ⟨e, t, hre, ht⟩ := hR w hw
    refine ⟨e, t, hre, fun y => ?_⟩
    have e1 := ht y 1
    rw [one_mul, hχ, det_realIdele_rank_one hn] at e1
    exact mul_left_cancel₀ h1 (by rw [e1]; ring)
  · obtain ⟨k, t, hco, ht⟩ := hC w hw
    refine ⟨k, t, hco, fun E hE hE' z => ?_⟩
    have e1 := ht E hE hE' z 1
    rw [one_mul, hχ, det_complexIdele_rank_one hn] at e1
    exact mul_left_cancel₀ h1 (by rw [e1]; ring)

theorem det_one_tw {p q : ℕ} (hp : p = 1) (hq : q = 1) (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin q) (Fin q) ℂ)
    (J : Matrix (Fin p) (Fin q) ℂ) (hJ : J ≠ 0) (c : ℂ) (h : A * J = c • (J * B)) : A.det = c * B.det := by
  subst hp hq
  have hJ0 : J 0 0 ≠ 0 := fun h0 => hJ (by ext i j; fin_cases i; fin_cases j; exact h0)
  have e1 := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_one, smul_eq_mul] at e1
  rw [Matrix.det_unique, Matrix.det_unique]
  exact mul_right_cancel₀ hJ0 (by simp only [Fin.default_eq_zero]; rw [e1]; ring)

theorem ofSum_one {r : LocalCorrespondence.Rec} (S : RamanujanSelberg.RealIsobaricSum K) (hS : S.rank = 1) (φ : Fam K) (hφ : OfSum r S φ) :
    ∃ (i : Fin S.r) (c : Fam K), (S.f i).n = 1 ∧ OfForm r (S.f i) c ∧
      (∀ u w, ((φ.fin u).ρ w).det = LocalCorrespondence.LF.nrm (S.x i : ℂ) w * ((c.fin u).ρ w).det) ∧
      (∀ w hw, φ.re w hw = (c.re w hw).map fun c => (c.1, c.2 + S.x i)) ∧
      ∀ w hw, φ.co w hw = (c.co w hw).map fun c => (c.1, c.2 + (S.x i : ℂ)) := by
  obtain ⟨θ, hθf, hfin, hre, hco⟩ := hφ
  have hr : S.r = 1 := by
    unfold RamanujanSelberg.RealIsobaricSum.rank at hS
    rcases Nat.lt_or_ge S.r 2 with h | h
    · rcases Nat.lt_or_ge S.r 1 with h' | h'
      · have : S.r = 0 := by omega
        rw [Finset.sum_eq_zero (fun i _ => absurd i.2 (by omega))] at hS; exact absurd hS (by norm_num)
      · omega
    · have h2 : ∑ i : Fin S.r, 1 ≤ ∑ i, (S.f i).n := Finset.sum_le_sum fun i _ => (S.f i).pos
      simp at h2; omega
  have i0 : Fin S.r := ⟨0, by omega⟩
  have hu : ∀ i j : Fin S.r, i = j := fun i j => Fin.ext (by omega)
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : Fin S.r → M), ∑ i, g i = g i0 := fun g =>
    Finset.sum_eq_single i0 (fun j _ hj => absurd (hu j i0) hj) (fun h => absurd (Finset.mem_univ _) h)
  have hn : (S.f i0).n = 1 := by unfold RamanujanSelberg.RealIsobaricSum.rank at hS; rwa [hsum] at hS
  obtain ⟨hnθ, -⟩ := hθf i0
  refine ⟨i0, θ i0, hn, hθf i0, fun u w => ?_, fun w hw => by rw [hre, hsum], fun w hw => by rw [hco, hsum]⟩
  obtain ⟨hdim, j, hj, hr'⟩ := hfin u
  have hφn : φ.n = 1 := by rw [hdim, hsum]; exact hnθ.symm.trans hn
  refine det_one_tw hφn (hnθ.symm.trans hn) _ _ (j i0) ?_ _ ((hr' i0).2 w)
  intro h0
  have : (⨆ i, LinearMap.range (j i).mulVecLin) = ⊥ := by
    refine le_bot_iff.1 (iSup_le fun i => ?_)
    rw [hu i i0, h0]; simp
  rw [this] at hj
  have hnt : Nontrivial (Fin φ.n → ℂ) := by rw [hφn]; infer_instance
  exact bot_ne_top hj

end ArtinGaloisProofs.DeterminantRankOneFamily
