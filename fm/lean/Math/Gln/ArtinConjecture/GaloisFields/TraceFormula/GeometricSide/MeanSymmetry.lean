import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.GeometricSide
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex
noncomputable section
namespace ArtinGaloisProofs.GeometricSideMeanSymmetry
open ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places

lemma convex_combination_lt {a b u u' c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : u < c) (hu' : u' < c) :
    a * u + b * u' < c := by
  rcases ha.eq_or_lt with h | h
  · subst h
    have : b = 1 := by linarith
    subst this; simpa using hu'
  · have h1 := mul_lt_mul_of_pos_left hu h
    have h2 := mul_le_mul_of_nonneg_left hu'.le hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

lemma abs_convex_combination_sub_lt {a b x x' σ σ' c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h : |x - σ| < c)
    (h' : |x' - σ'| < c) : |a * x + b * x' - (a * σ + b * σ')| < c := by
  have e : a * x + b * x' - (a * σ + b * σ') = a * (x - σ) + b * (x' - σ') := by ring
  rw [e]
  calc |a * (x - σ) + b * (x' - σ')| ≤ |a * (x - σ)| + |b * (x' - σ')| := abs_add_le _ _
    _ = a * |x - σ| + b * |x' - σ'| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < c := convex_combination_lt ha hb hab h h'

lemma lt_convex_combination {a b y y' σ σ' c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h : -σ - c < y)
    (h' : -σ' - c < y') : -(a * σ + b * σ') - c < a * y + b * y' := by
  have := convex_combination_lt ha hb hab (u := -σ - c - y) (u' := -σ' - c - y') (c := 0) (by linarith) (by linarith)
  have e : a * (-σ - c - y) + b * (-σ' - c - y') = -(a * σ + b * σ') - (a + b) * c - (a * y + b * y') := by ring
  rw [e, hab] at this; linarith

def Dom (ϑ : ℝ) (m m' : ℕ) : Set ((Fin m → ℂ) × (Fin m' → ℂ)) := {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z}

lemma smul_add_smul_mem_Dom {ϑ : ℝ} {m m' : ℕ} {z z' : (Fin m → ℂ) × (Fin m' → ℂ)} (hz : z ∈ Dom ϑ m m') (hz' : z' ∈ Dom ϑ m m')
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : (a : ℂ) • z + (b : ℂ) • z' ∈ Dom ϑ m m' := by
  obtain ⟨σ, hσ, h1, h2⟩ := hz
  obtain ⟨σ', hσ', h1', h2'⟩ := hz'
  refine ⟨a * σ + b * σ', by positivity, fun i => ?_, fun j => ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul]
    exact abs_convex_combination_sub_lt ha hb hab (h1 i) (h1' i)
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul]
    exact lt_convex_combination ha hb hab (h2 j) (h2' j)

lemma reg_open (ϑ σ : ℝ) (m m' : ℕ) : IsOpen {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} := by
  simp only [Reg, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop))

lemma dom_open (ϑ : ℝ) (m m' : ℕ) : IsOpen (Dom ϑ m m') := by
  have : Dom ϑ m m' = ⋃ σ : {σ : ℝ // 0 ≤ σ}, {z | Reg ϑ σ.1 z} := by
    ext z; simp only [Dom, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop, ge_iff_le]
  rw [this]; exact isOpen_iUnion fun σ => reg_open ϑ σ.1 m m'

lemma zero_mem_region {ϑ : ℝ} (hϑ : 0 < ϑ) {m m' : ℕ} : Reg ϑ 0 ((0 : (Fin m → ℂ) × (Fin m' → ℂ))) :=
  ⟨fun i => by simp; linarith, fun j => by simp; linarith⟩

lemma line_mem {ϑ : ℝ} (hϑ : 0 < ϑ) {m : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (t : Fin m → ℝ) :
    ((line σ t, -line σ t) : (Fin m → ℂ) × (Fin m → ℂ)) ∈ Dom ϑ m m :=
  ⟨σ, hσ, fun i => by simp [line]; linarith, fun j => by simp [line]; linarith⟩

lemma eqOn_dom {ϑ : ℝ} (hϑ : 0 < ϑ) {m m' : ℕ} {G₁ G₂ : (Fin m → ℂ) × (Fin m' → ℂ) → ℂ}
    (h₁ : DifferentiableOn ℂ G₁ (Dom ϑ m m')) (h₂ : DifferentiableOn ℂ G₂ (Dom ϑ m m'))
    (h : ∀ z, Reg ϑ 0 z → G₁ z = G₂ z) : Set.EqOn G₁ G₂ (Dom ϑ m m') := by
  intro z hz
  set V : Set ℂ := {w | w • z ∈ Dom ϑ m m'} with hV
  have hc : Continuous fun w : ℂ => w • z := by fun_prop
  have hVo : IsOpen V := (dom_open ϑ m m').preimage hc
  have hVc : Convex ℝ V := by
    intro w hw w' hw' a b ha hb hab
    show (a • w + b • w') • z ∈ Dom ϑ m m'
    have : (a • w + b • w') • z = (a : ℂ) • (w • z) + (b : ℂ) • (w' • z) := by
      rw [add_smul, Complex.real_smul, Complex.real_smul, mul_smul, mul_smul]
    rw [this]; exact smul_add_smul_mem_Dom hw hw' ha hb hab
  have h0 : (0 : ℂ) ∈ V := by
    show (0 : ℂ) • z ∈ Dom ϑ m m'; rw [zero_smul]; exact ⟨0, le_rfl, zero_mem_region hϑ⟩
  have h1 : (1 : ℂ) ∈ V := by show (1 : ℂ) • z ∈ Dom ϑ m m'; rwa [one_smul]
  have hl : Differentiable ℂ (fun w : ℂ => w • z) := differentiable_id.smul_const z
  have hd : DifferentiableOn ℂ (fun w : ℂ => G₁ (w • z) - G₂ (w • z)) V :=
    (h₁.comp hl.differentiableOn fun w hw => hw).sub (h₂.comp hl.differentiableOn fun w hw => hw)
  have han := hd.analyticOnNhd hVo
  have hev : (fun w : ℂ => G₁ (w • z) - G₂ (w • z)) =ᶠ[𝓝 0] 0 := by
    have : ∀ᶠ w in 𝓝 (0 : ℂ), Reg ϑ 0 (w • z) :=
      ((reg_open ϑ 0 m m').preimage hc).mem_nhds (by show Reg ϑ 0 ((0 : ℂ) • z); rw [zero_smul]; exact zero_mem_region hϑ)
    filter_upwards [this] with w hw
    simp [h _ hw]
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVc.isPreconnected h0 hev h1
  simpa [sub_eq_zero] using this

section
variable {B : Base} (W : TowerWithFamilies B)

lemma continuedMean_eq {ϑ : ℝ} (hϑ : 0 < ϑ) {i : W.Fam} {f : W.K → ℂ} {m : ℕ} {π : Fin m → B.Form}
    {G : (Fin m → ℂ) × (Fin m → ℂ) → ℂ} (hG : IsMean W ϑ i f π (fun a => B.star (π a)) G) {s : Fin m → ℂ}
    (hs : (s, -s) ∈ Dom ϑ m m) : ContinuedMean W ϑ i f π s = G (s, -s) := by
  have hex : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G := ⟨G, hG⟩
  unfold ContinuedMean; rw [dif_pos hex]
  have h := Classical.choose_spec hex
  exact eqOn_dom hϑ h.1 hG.1 (fun z hz => (h.2 z hz).trans (hG.2 z hz).symm) hs

lemma continuous_continuedMean_line {ϑ : ℝ} (hϑ : 0 < ϑ) {i : W.Fam} {f : W.K → ℂ} {m : ℕ} {π : Fin m → B.Form}
    {G : (Fin m → ℂ) × (Fin m → ℂ) → ℂ} (hG : IsMean W ϑ i f π (fun a => B.star (π a)) G) {σ : ℝ} (hσ : 0 ≤ σ) :
    Continuous fun t : Fin m → ℝ => ContinuedMean W ϑ i f π (line σ t) := by
  have e : (fun t : Fin m → ℝ => ContinuedMean W ϑ i f π (line σ t)) = fun t => G (line σ t, -line σ t) :=
    funext fun t => continuedMean_eq W hϑ hG (line_mem hϑ hσ t)
  rw [e]
  have hl : Continuous fun t : Fin m → ℝ => ((line σ t, -line σ t) : (Fin m → ℂ) × (Fin m → ℂ)) := by
    unfold line; fun_prop
  exact hG.1.continuousOn.comp_continuous hl fun t => line_mem hϑ hσ t

lemma continuedMean_sum {ϑ : ℝ} (hϑ : 0 < ϑ) {i : W.Fam} {ι : Type} (S : Finset ι) (c : ι → ℂ) (F : ι → W.K → ℂ)
    {m : ℕ} {π : Fin m → B.Form} (G : ι → (Fin m → ℂ) × (Fin m → ℂ) → ℂ)
    (hG : ∀ j ∈ S, IsMean W ϑ i (F j) π (fun a => B.star (π a)) (G j))
    (hlin : ∀ z : (Fin m → ℂ) × (Fin m → ℂ), Reg ϑ 0 z →
      W.placewiseMean i (∑ j ∈ S, c j • F j) (∑ j, sh (W.dat (B.star (π j))) (z.2 j) - ∑ a, sh (W.dat (π a)) (z.1 a)) =
      ∑ j ∈ S, c j * W.placewiseMean i (F j) (∑ j, sh (W.dat (B.star (π j))) (z.2 j) - ∑ a, sh (W.dat (π a)) (z.1 a)))
    {s : Fin m → ℂ} (hs : (s, -s) ∈ Dom ϑ m m) :
    ContinuedMean W ϑ i (∑ j ∈ S, c j • F j) π s = ∑ j ∈ S, c j * ContinuedMean W ϑ i (F j) π s := by
  have hH : IsMean W ϑ i (∑ j ∈ S, c j • F j) π (fun a => B.star (π a)) (fun z => ∑ j ∈ S, c j * G j z) := by
    refine ⟨?_, fun z hz => ?_⟩
    · have : (fun z => ∑ j ∈ S, c j * G j z) = ∑ j ∈ S, fun z => c j * G j z := by
        funext z; simp [Finset.sum_apply]
      rw [this]
      exact DifferentiableOn.sum fun j hj => (hG j hj).1.const_mul (c j)
    · rw [hlin z hz]
      exact Finset.sum_congr rfl fun j hj => by rw [(hG j hj).2 z hz]
  rw [continuedMean_eq W hϑ hH hs]
  exact Finset.sum_congr rfl fun j hj => by rw [continuedMean_eq W hϑ (hG j hj) hs]

lemma continuedMean_perm {ϑ : ℝ} (hϑ : 0 < ϑ) {i : W.Fam} {f : W.K → ℂ} {m : ℕ} {π : Fin m → B.Form}
    {G : (Fin m → ℂ) × (Fin m → ℂ) → ℂ} (hG : IsMean W ϑ i f π (fun a => B.star (π a)) G)
    (e : Equiv.Perm (Fin m)) {σ : ℝ} (hσ : 0 ≤ σ) (t : Fin m → ℝ) :
    ContinuedMean W ϑ i f (π ∘ e) (line σ (t ∘ e)) = ContinuedMean W ϑ i f π (line σ t) := by
  set L : (Fin m → ℂ) × (Fin m → ℂ) → (Fin m → ℂ) × (Fin m → ℂ) :=
    fun z => (fun a => z.1 (e.symm a), fun a => z.2 (e.symm a)) with hL
  have hLd : Differentiable ℂ L := by rw [hL]; fun_prop
  have hreg : ∀ σ z, Reg ϑ σ z → Reg ϑ σ (L z) := fun σ z hz =>
    ⟨fun a => hz.1 (e.symm a), fun a => hz.2 (e.symm a)⟩
  have hH : IsMean W ϑ i f (π ∘ e) (fun a => B.star ((π ∘ e) a)) (fun z => G (L z)) := by
    refine ⟨hG.1.comp hLd.differentiableOn fun z ⟨σ, hσ, hz⟩ => ⟨σ, hσ, hreg σ z hz⟩, fun z hz => ?_⟩
    show G (L z) = _
    rw [hG.2 _ (hreg 0 z hz)]
    congr 1
    simp only [hL, Function.comp]
    congr 1
    · exact Fintype.sum_equiv e.symm _ _ fun x => by simp
    · exact Fintype.sum_equiv e.symm _ _ fun x => by simp
  have hl : line σ (t ∘ e) = (line σ t) ∘ e := rfl
  rw [continuedMean_eq W hϑ hH (line_mem hϑ hσ _), continuedMean_eq W hϑ hG (line_mem hϑ hσ _)]
  congr 1
  exact Prod.ext (funext fun a => by simp [hL, line]) (funext fun a => by simp [hL, line])

end
end ArtinGaloisProofs.GeometricSideMeanSymmetry
