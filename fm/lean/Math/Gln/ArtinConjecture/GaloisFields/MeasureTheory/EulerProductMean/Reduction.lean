import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MeanProductFormula
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
set_option autoImplicit false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l6
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers

lemma reg_open (ϑ σ : ℝ) (m m' : ℕ) : IsOpen {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} := by
  have e : {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} =
      (⋂ i, {z : (Fin m → ℂ) × (Fin m' → ℂ) | |(z.1 i).re - σ| < ϑ / 8}) ∩
      ⋂ j, {z : (Fin m → ℂ) × (Fin m' → ℂ) | -σ - ϑ / 8 < (z.2 j).re} := by
    ext z; simp [Reg]
  rw [e]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i => ?_) (isOpen_iInter_of_finite fun j => ?_)
  · exact isOpen_lt (((Complex.continuous_re.comp ((continuous_apply i).comp continuous_fst)).sub
      continuous_const).abs) continuous_const
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_apply j).comp continuous_snd))

lemma reg_sub (ϑ σ : ℝ) (m m' : ℕ) (hσ : 0 ≤ σ) :
    {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} ⊆ ArtinGalois.AutomorphicHeckeAnalysis.L6.Uset ϑ m m' := fun z hz => ⟨σ, hσ, hz⟩

lemma sh_term {B : Base} (hq : ∀ v, 2 ≤ B.q v) (a : B.P → ℂ) (K e x : ℝ) (u : ℂ) (p : B.P)
    (ha : ‖a p‖ ≤ K * (nm p : ℝ) ^ (-e)) (hx : -e - u.re ≤ x) : ‖sh a u p‖ ≤ max K 0 * (nm p : ℝ) ^ x := by
  have hn : 1 ≤ nm p := by
    have : 2 ≤ B.q (pl p) := hq _
    unfold nm; exact Nat.one_le_pow _ _ (by omega)
  have hn1 : (1 : ℝ) ≤ nm p := by exact_mod_cast hn
  have hpos : 0 < nm p := by omega
  unfold sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpos]
  simp only [Complex.neg_re]
  calc ‖a p‖ * (nm p : ℝ) ^ (-u.re) ≤ (K * (nm p : ℝ) ^ (-e)) * (nm p : ℝ) ^ (-u.re) :=
        mul_le_mul_of_nonneg_right ha (by positivity)
    _ = K * (nm p : ℝ) ^ (-e + -u.re) := by rw [mul_assoc, ← Real.rpow_add (by linarith)]
    _ = K * (nm p : ℝ) ^ (-e - u.re) := by rw [sub_eq_add_neg]
    _ ≤ max K 0 * (nm p : ℝ) ^ (-e - u.re) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max K 0 * (nm p : ℝ) ^ x :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hx) (le_max_right _ _)

lemma dat_le {B : Base} (W : TowerWithFamilies B) (π : B.Form) (p : B.P) : ‖W.dat π p‖ ≤ ‖B.dat π p‖ := by
  unfold TowerWithFamilies.dat off; split_ifs <;> simp

lemma norm_shiftedData_le_max {B : Base} (W : TowerWithFamilies B) (hq : ∀ v, 2 ≤ B.q v) {m m' : ℕ} (π : Fin m → B.Form)
    (ρ : Fin m' → B.Form) (z : (Fin m → ℂ) × (Fin m' → ℂ)) (Ka Kb ea eb x : ℝ)
    (hπ : ∀ a p, ‖B.dat (π a) p‖ ≤ Ka * (nm p : ℝ) ^ (-ea)) (hρ : ∀ j p, ‖B.dat (ρ j) p‖ ≤ Kb * (nm p : ℝ) ^ (-eb))
    (h1 : ∀ a, -ea - (z.1 a).re ≤ x) (h2 : ∀ j, -eb - (z.2 j).re ≤ x) :
    ∀ p, ‖ArtinGalois.AutomorphicHeckeAnalysis.L6.dz W π ρ z p‖ ≤ (m * max Ka 0 + m' * max Kb 0) * (nm p : ℝ) ^ x := by
  intro p
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L6.dz
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
  have hA : ∀ a, ‖sh (W.dat (π a)) (z.1 a) p‖ ≤ max Ka 0 * (nm p : ℝ) ^ x := fun a =>
    sh_term hq _ Ka ea x _ p ((dat_le W _ p).trans (hπ a p)) (h1 a)
  have hB : ∀ j, ‖sh (W.dat (ρ j)) (z.2 j) p‖ ≤ max Kb 0 * (nm p : ℝ) ^ x := fun j =>
    sh_term hq _ Kb eb x _ p ((dat_le W _ p).trans (hρ j p)) (h2 j)
  calc _ ≤ ‖∑ j, sh (W.dat (ρ j)) (z.2 j) p‖ + ‖∑ a, sh (W.dat (π a)) (z.1 a) p‖ := norm_sub_le _ _
    _ ≤ ∑ j, ‖sh (W.dat (ρ j)) (z.2 j) p‖ + ∑ a, ‖sh (W.dat (π a)) (z.1 a) p‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ ∑ _j : Fin m', max Kb 0 * (nm p : ℝ) ^ x + ∑ _a : Fin m, max Ka 0 * (nm p : ℝ) ^ x :=
        add_le_add (Finset.sum_le_sum fun j _ => hB j) (Finset.sum_le_sum fun a _ => hA a)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma key (R : ℕ) : (⟨R, 0, 0⟩ : Consts).ϑ / 2 + th R / 8 ≤ th (2 * R) ∧ th (2 * R) ≤ th R := by
  have hx : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  simp only [Consts.ϑ, Consts.R, th]
  push_cast
  refine ⟨?_, one_div_le_one_div_of_le (by positivity) (by nlinarith)⟩
  have a : 1 / (((2 : ℝ) * R + 1) ^ 2 + 1) ≤ 1 / ((2 * (R : ℝ)) ^ 2 + 1) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have b : 1 / ((R : ℝ) ^ 2 + 1) / 8 ≤ 1 / ((2 * (R : ℝ)) ^ 2 + 1) / 2 := by
    rw [div_div, div_div]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith


lemma summable_residueCard_rpow_neg_two₂ {B : Base} (hB : B.toPlaces.HasBoundedNormMultiplicity) : Summable fun v : B.V => ((B.q v : ℝ) ^ (-2 : ℝ)) := by
  obtain ⟨hmono, -, hs, -⟩ := ArtinGalois.MeanValueTheory.mono_holds B.toPlaces hB
  let pv : B.V → B.P := fun v => ⟨(v, false, 1), fun h => by simp at h⟩
  have hinj : Function.Injective pv := fun v w h => by
    have := congrArg (fun p : B.P => p.1.1) h; simpa [pv] using this
  have h2 := (hs 2 (by norm_num)).comp_injective hinj
  refine h2.congr fun v => ?_
  show ((B.q v ^ ((1 : ℕ+) : ℕ) : ℕ) : ℝ) ^ (-2 : ℝ) = _
  rw [PNat.one_coe, pow_one]
end ArtinGaloisProofs.a12_l6

open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 in
theorem ArtinGaloisProofs.a12_l6.asm (h1 : MeanFactorsOverPlaces) (h4 : PProd) : J := by
  unfold J LocalMeanFormula FiniteProductMeanFormula
  intro h3 h2
  unfold ArtinGalois.BaseChangeLemmaOfInputs.GroupMomentLemmaOfWeylIntegration ArtinGalois.BaseChangeLemmaOfInputs.GroupMomentLemmaReduction
  intro hW1 hW2 hB hP hA
  unfold L6
  intro k _ _ k' L K _ _ hS T gc hbk R
  obtain ⟨n₂, hn₂⟩ := h2 hW1 hW2 hB hP hA k k' L K hS T gc hbk R
  obtain ⟨n₃, hn₃⟩ := h3 hW1 hW2 hB hP hA k k' L K hS T gc hbk R
  obtain ⟨N₀, hN₀⟩ := h1 hW1 hW2 hP hA k k' L K hS T gc hbk ⟨R, 0, 0⟩
  obtain ⟨hb1, -⟩ := hB k k' L K hS T gc hbk
  obtain ⟨Ka, hKa⟩ := hb1 R
  obtain ⟨Kb, hKb⟩ := hb1 (2 * R)
  have hq : ∀ v, 2 ≤ (base T).q v := (hP k).1
  have hsq := ArtinGaloisProofs.a12_l6.summable_residueCard_rpow_neg_two₂ (B := base T) (hP k)
  refine ⟨max n₂ (max n₃ N₀), fun n hn => ?_⟩
  have hn2 : n₂ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨O, hO⟩ := hn₂ n hn2
  refine ⟨O, fun Tw hTw σ₀ => ?_⟩
  obtain ⟨K₃, hK₃⟩ := hn₃ n hn3 Tw hTw
  obtain ⟨K₁, hK₁⟩ := hO Tw hTw σ₀
  set c : (base T).V → ℝ := fun v => max K₃ 0 * ((base T).q v : ℝ) ^ (-2 : ℝ) with hc
  have hcs : Summable c := hsq.mul_left _
  have hc0 : ∀ v, 0 ≤ c v := fun v => mul_nonneg (le_max_right _ _) (by positivity)
  refine ⟨K₁ * Real.exp (∑' v, c v), fun i l hl f hf m m' π ρ hπ hρ => ?_⟩
  obtain ⟨F, hFd, hFe, hFb⟩ := hK₁ i l hl f hf m m' π ρ hπ hρ
  obtain ⟨h, hh, hhb⟩ := hK₃ i m m' π ρ hπ hρ
  have hhc : ∀ v σ z, 0 ≤ σ → Reg (th R) σ z → ‖h v z - 1‖ ≤ c v := by
    intro v σ z hσ hz
    have hq1 : (1 : ℝ) ≤ (base T).q v := by exact_mod_cast (show 1 ≤ (base T).q v by have := hq v; omega)
    calc ‖h v z - 1‖ ≤ K₃ * ((base T).q v : ℝ) ^ (-2 - σ) := hhb v σ z hσ hz
      _ ≤ max K₃ 0 * ((base T).q v : ℝ) ^ (-2 - σ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ c v := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (le_max_right _ _)
  have hprod : ∀ σ, 0 ≤ σ →
      DifferentiableOn ℂ (fun z => ∏' v : Big (base T) l, h v.1 z) {z | Reg (th R) σ z} ∧
      ∀ z, Reg (th R) σ z → ‖∏' v : Big (base T) l, h v.1 z‖ ≤ Real.exp (∑' v : Big (base T) l, c v.1) := by
    intro σ hσ
    have := h4 ((Fin m → ℂ) × (Fin m' → ℂ)) (Big (base T) l) {z | Reg (th R) σ z} (fun v => h v.1)
      (fun v => c v.1) (ArtinGaloisProofs.a12_l6.reg_open _ _ _ _) (hcs.comp_injective Subtype.val_injective)
      (fun v => ((hh v.1).1).mono (ArtinGaloisProofs.a12_l6.reg_sub _ _ _ _ hσ)) (fun v z hz => hhc v.1 σ z hσ hz)
    exact ⟨this.1, fun z hz => this.2 z hz⟩
  refine ⟨fun z => F z * ∏' v : Big (base T) l, h v.1 z, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨σ, hσ, hz'⟩ := hz
    have hat : DifferentiableAt ℂ (fun z => ∏' v : Big (base T) l, h v.1 z) z :=
      (hprod σ hσ).1.differentiableAt ((ArtinGaloisProofs.a12_l6.reg_open _ _ _ _).mem_nhds hz')
    exact (hFd z ⟨σ, hσ, hz'⟩).mul hat.differentiableWithinAt
  · intro z hz
    have hk := ArtinGaloisProofs.a12_l6.key R
    have hball := ArtinGaloisProofs.a12_l6.norm_shiftedData_le_max (W0 T Tw n gc) hq π ρ z Ka Kb (th R) (th (2 * R)) (-(⟨R, 0, 0⟩ : Consts).ϑ / 2)
      (fun a p => hKa (π a) p ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hπ))
      (fun j p => hKb (ρ j) p ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hρ))
      (fun a => by have := (abs_lt.mp (hz.1 a)).1; linarith)
      (fun j => by have := hz.2 j; linarith)
    have hm := hN₀ Tw n hTw (by omega) _ i l hl f hf _ hball
    show F z * _ = _
    rw [hFe z hz]
    rw [show (∑ j, sh ((W0 T Tw n gc).dat (ρ j)) (z.2 j) - ∑ a, sh ((W0 T Tw n gc).dat (π a)) (z.1 a)) =
      dz (W0 T Tw n gc) π ρ z from rfl, hm.2]
    congr 1
    exact tprod_congr fun (v : Big (base T) l) => (hh v.1).2 z hz
  · intro σ z hσ hσ₀ hz
    have hp := (hprod σ hσ).2 z hz
    have hs : ∑' v : Big (base T) l, c v.1 ≤ ∑' v, c v :=
      Summable.tsum_subtype_le c {v | (l : ℝ) < (base T).q v} hc0 hcs
    have hF := hFb σ z hσ hσ₀ hz
    calc ‖F z * ∏' v : Big (base T) l, h v.1 z‖ = ‖F z‖ * ‖∏' v : Big (base T) l, h v.1 z‖ := norm_mul _ _
      _ ≤ (K₁ * l ^ (σ + O) * (W0 T Tw n gc).integralLpNorm 2 f) * Real.exp (∑' v, c v) :=
          mul_le_mul hF (hp.trans (Real.exp_le_exp.mpr hs)) (norm_nonneg _) ((norm_nonneg _).trans hF)
      _ = _ := by ring
