import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.ResidueMap
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.ReductionStatement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Main02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derOn_sum_mem_and_map_sum {F : Type} [Field F] (S : Subfield F) (δ : F → F) (hδ : DerOn S δ)
    {ι : Type} (t : Finset ι) (g : ι → F) (hg : ∀ i ∈ t, g i ∈ S) :
    (∑ i ∈ t, g i) ∈ S ∧ δ (∑ i ∈ t, g i) = ∑ i ∈ t, δ (g i) := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨S.zero_mem, ?_⟩
    have := (hδ 0 S.zero_mem 0 S.zero_mem).2.1
    simp only [add_zero] at this
    simp only [Finset.sum_empty]
    linear_combination -this
  | insert j t hj ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hgj := hg j (Finset.mem_insert_self j t)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨S.add_mem hgj h1, by rw [(hδ _ hgj _ h1).2.1, h2]⟩

theorem derivationCommutesWithReduction_of (hKa0 : KodairaSpencerStatement) (hDe : DerivationStatement) : DerivationCommutesWithReduction₂ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred L₁ b hL₁ hbk hbp hbL D δ y γ
    hDer hD0 hD1 hLf hKp hδ0 hy hXyG hγ s u rd rp u' rd' rp' hs hR hR' hPi f hf hfu
  set E₂ := C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b} with hE₂
  have hrho := residue_map_preserves_radical_extension hKa0 hDe hp hU C' hC' P hP L₁ b hL₁ hbk hbp hbL D hDer hD0 hD1 s u' rd'
    rp' hR' hPi
  have hR3 := hR.2.2.1
  have hR4 := hR.2.2.2.1
  have hFLb : ∀ z ∈ C.FunctionSubfieldOver ⊥, z ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun z hz => FL_mono₂ C bot_le hz
  have hFLbE : ∀ z ∈ C.FunctionSubfieldOver ⊥, z ∈ C.FunctionSubfieldOver E₂ := fun z hz => FL_mono₂ C bot_le hz
  have hδb : ∀ z ∈ C.FunctionSubfieldOver ⊥, δ z = 0 := fun z hz => hδ0 z (FL_mono₂ C bot_le hz)
  have hcE : ∀ e ∈ E₂, algebraMap Ω C.F e ∈ C.FunctionSubfieldOver E₂ :=
    fun e he => Subfield.subset_closure (Or.inr ⟨e, he, rfl⟩)
  have hmemE : ∀ {ι : Type} [Fintype ι] (e : ι → Ω) (z : ι → C.F), (∀ i, e i ∈ E₂) →
      (∀ i, z i ∈ C.FunctionSubfieldOver ⊥) → ∑ i, e i • z i ∈ C.FunctionSubfieldOver E₂ := by
    intro ι _ e z he hz
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]; exact mul_mem (hcE _ (he i)) (hFLbE _ (hz i))
  have hδsum : ∀ {ι : Type} [Fintype ι] (e : ι → Ω) (z : ι → C.F), (∀ i, e i ∈ E₂) →
      (∀ i, z i ∈ C.FunctionSubfieldOver ⊥) → δ (∑ i, e i • z i) = ∑ i, D (e i) • z i := by
    intro ι _ e z he hz
    rw [(derOn_sum_mem_and_map_sum (C.FunctionSubfieldOver E₂) δ hLf.1 Finset.univ (fun i => e i • z i) (fun i _ => by
      rw [Algebra.smul_def]; exact mul_mem (hcE _ (he i)) (hFLbE _ (hz i)))).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, (hLf.1 _ (hcE _ (he i)) _ (hFLbE _ (hz i))).2.2,
      hδb _ (hz i), mul_zero, zero_add, hLf.2 _ (he i), mul_comm]
  have hsum : ∀ {ι : Type} [Fintype ι] (e : ι → Ω) (z : ι → C.F) (hw : ∀ i, e i ∈ s.w),
      (∀ i, z i ∈ C.FunctionSubfieldOver ⊥) → ∃ hF : ∑ i, e i • z i ∈ u,
        rd ⟨_, hF⟩ = ∑ i, (s.ρ ⟨e i, hw i⟩ : Ω) • z i := by
    intro ι _ e z hw hz
    have hF : ∑ i, e i • z i ∈ u := by
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      exact u.mul_mem _ _ (hR3 (e i) (hw i)).1 (hR4 (z i) (hFLb _ (hz i))).1
    refine ⟨hF, ?_⟩
    have e1 : (⟨_, hF⟩ : u) = ∑ i, (⟨algebraMap Ω C.F (e i), (hR3 (e i) (hw i)).1⟩ : u) *
        ⟨z i, (hR4 (z i) (hFLb _ (hz i))).1⟩ := by
      apply Subtype.ext
      rw [show ((∑ i, (⟨algebraMap Ω C.F (e i), (hR3 (e i) (hw i)).1⟩ : u) *
        ⟨z i, (hR4 (z i) (hFLb _ (hz i))).1⟩ : u) : C.F) = u.subtype (∑ i, (⟨algebraMap Ω C.F (e i),
          (hR3 (e i) (hw i)).1⟩ : u) * ⟨z i, (hR4 (z i) (hFLb _ (hz i))).1⟩) from rfl, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Algebra.smul_def]; rfl
    rw [e1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hR3 (e i) (hw i)).2, (hR4 (z i) (hFLb _ (hz i))).2, Algebra.smul_def]
  obtain ⟨N, M, ⟨ι₁, _, a₁, x₁, ha₁, hx₁, hN1⟩, ⟨ι₂, _, c₂, y₂, hc₂, hy₂, hM1⟩, hM0, hfNM⟩ :=
    exists_isFiniteCombination_eq_div C E₂ ⊥ hf
  obtain ⟨ι, _, a, x, ha, hx, hli, hN⟩ :=
    exists_linearIndependent_sum_smul_eq placeDivisorFirstStatement_holds hp hU C hC E₂ ⊥ bot_le _ ι₁ rfl a₁ x₁ ha₁ hx₁
  obtain ⟨ι', _, c, z, hc, hz, hliz, hM⟩ :=
    exists_linearIndependent_sum_smul_eq placeDivisorFirstStatement_holds hp hU C hC E₂ ⊥ bot_le _ ι₂ rfl c₂ y₂ hc₂ hy₂
  rw [hN1, hN] at hfNM
  rw [hM1, hM] at hfNM hM0
  have hex : ∃ j, c j ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hM0
    exact Finset.sum_eq_zero fun j _ => by rw [hno j, zero_smul]
  obtain ⟨j₀, hcj0, hcmax⟩ := exists_forall_div_mem_valuationSubring s.w c hex
  set o : ι' → Ω := fun j => c j / c j₀ with ho
  set a' : ι → Ω := fun i => a i / c j₀ with ha'
  have hoE : ∀ j, o j ∈ E₂ := fun j => div_mem (hc j) (hc j₀)
  have ha'E : ∀ i, a' i ∈ E₂ := fun i => div_mem (ha i) (hc j₀)
  have hM' : ∑ j, o j • z j = algebraMap Ω C.F (c j₀)⁻¹ * ∑ j, c j • z j := sum_div_smul_eq_inv_mul_sum C c z _
  have hN' : ∑ i, a' i • x i = algebraMap Ω C.F (c j₀)⁻¹ * ∑ i, a i • x i := sum_div_smul_eq_inv_mul_sum C a x _
  have hci : algebraMap Ω C.F (c j₀)⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hcj0)
  have hfq : (∑ i, a i • x i) / (∑ j, c j • z j) = (∑ i, a' i • x i) / (∑ j, o j • z j) := by
    rw [hM', hN', mul_div_mul_left _ _ hci]
  rw [hfq] at hfNM
  have hzk : ∀ j, z j ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun j => hFLb _ (hz j)
  have hxk : ∀ i, x i ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun i => hFLb _ (hx i)
  obtain ⟨v, hvu, hv⟩ := exists_sum_smul_mul_eq_one_of_coeff_eq_one C (k0 K k Ω) s u rd rp hR o z hcmax hzk hliz j₀
    (by simp only [ho]; exact div_self hcj0)
  set Mp := ∑ j, o j • z j with hMp
  set Np := ∑ i, a' i • x i with hNp
  have hMp0 : Mp ≠ 0 := fun h0 => by rw [h0, zero_mul] at hv; exact zero_ne_one hv
  obtain ⟨hMu, hrdM⟩ := hsum o z hcmax hz
  have hNeq : Np = f * Mp := by rw [hfNM, div_mul_cancel₀ _ hMp0]
  have hNu : Np ∈ u := by rw [hNeq]; exact u.mul_mem _ _ hfu hMu
  have ha'w : ∀ i, a' i ∈ s.w := coeff_mem_of_sum_smul_mem C (k0 K k Ω) s u rd rp hR a' x hxk hli hNu
  obtain ⟨hNu', hrdN⟩ := hsum a' x ha'w hx
  have hDo : ∀ j, D (o j) ∈ s.w := fun j => (hrho _ (hoE j) (hcmax j)).2.1
  have hDa' : ∀ i, D (a' i) ∈ s.w := fun i => (hrho _ (ha'E i) (ha'w i)).2.1
  obtain ⟨hδMu0, hrdδM0⟩ := hsum (fun j => D (o j)) z hDo hz
  obtain ⟨hδNu0, hrdδN0⟩ := hsum (fun i => D (a' i)) x hDa' hx
  have eδM : δ Mp = ∑ j, D (o j) • z j := hδsum o z hoE hz
  have eδN : δ Np = ∑ i, D (a' i) • x i := hδsum a' x ha'E hx
  have hδMu : δ Mp ∈ u := eδM ▸ hδMu0
  have hδNu : δ Np ∈ u := eδN ▸ hδNu0
  have hrdδM : rd ⟨δ Mp, hδMu⟩ = ∑ j, (s.ρ ⟨D (o j), hDo j⟩ : Ω) • z j := by
    have : (⟨δ Mp, hδMu⟩ : u) = ⟨_, hδMu0⟩ := Subtype.ext eδM
    rw [this]; exact hrdδM0
  have hrdδN : rd ⟨δ Np, hδNu⟩ = ∑ i, (s.ρ ⟨D (a' i), hDa' i⟩ : Ω) • x i := by
    have : (⟨δ Np, hδNu⟩ : u) = ⟨_, hδNu0⟩ := Subtype.ext eδN
    rw [this]; exact hrdδN0
  have hMpE : Mp ∈ C.FunctionSubfieldOver E₂ := hmemE o z hoE hz
  have hNpE : Np ∈ C.FunctionSubfieldOver E₂ := hmemE a' x ha'E hx
  set f₀ := f with hf₀
  have hf₀q : f₀ = Np / Mp := hfNM
  have hvinv : v = Mp⁻¹ := (eq_inv_of_mul_eq_one_right hv)
  have hf₀E : f₀ ∈ C.FunctionSubfieldOver E₂ := hf
  have hleib : δ Np = f₀ * δ Mp + Mp * δ f₀ := by
    have := (hLf.1 f₀ hf₀E Mp hMpE).2.2
    rw [← this, hf₀q, div_mul_cancel₀ _ hMp0]
  have hδf : δ f₀ = (δ Np - f₀ * δ Mp) * v := by
    rw [hvinv, hleib]; field_simp; ring
  have hδfu : δ f₀ ∈ u := by
    rw [hδf]
    exact u.mul_mem _ _ (sub_mem hδNu (u.mul_mem _ _ hfu hδMu)) hvu
  refine ⟨hδfu, ?_, ?_⟩
  ·
    have e1 : (⟨δ f₀, hδfu⟩ : u) = (⟨δ Np, hδNu⟩ - ⟨f₀, hfu⟩ * ⟨δ Mp, hδMu⟩) * ⟨v, hvu⟩ :=
      Subtype.ext (by show δ f₀ = (δ Np - f₀ * δ Mp) * v; exact hδf)
    have e2 : (⟨f₀, hfu⟩ : u) * ⟨Mp, hMu⟩ = ⟨Np, hNu'⟩ := Subtype.ext (by
      show f₀ * Mp = Np; rw [hf₀q, div_mul_cancel₀ _ hMp0])
    have e3 : (⟨Mp, hMu⟩ : u) * ⟨v, hvu⟩ = 1 := Subtype.ext hv
    have r2 := congrArg rd e2
    have r3 := congrArg rd e3
    rw [map_mul] at r2
    rw [map_mul, map_one] at r3
    rw [e1, map_mul, map_sub, map_mul]
    have hρo : ∀ j, (s.ρ ⟨o j, hcmax j⟩ : Ω) ∈ E₂ := fun j => (hrho _ (hoE j) (hcmax j)).1
    have hρa : ∀ i, (s.ρ ⟨a' i, ha'w i⟩ : Ω) ∈ E₂ := fun i => (hrho _ (ha'E i) (ha'w i)).1
    have hρDo : ∀ j, (s.ρ ⟨D (o j), hDo j⟩ : Ω) = D (s.ρ ⟨o j, hcmax j⟩) :=
      fun j => by
        obtain ⟨-, h1, h2⟩ := hrho _ (hoE j) (hcmax j)
        exact h2
    have hρDa : ∀ i, (s.ρ ⟨D (a' i), hDa' i⟩ : Ω) = D (s.ρ ⟨a' i, ha'w i⟩) :=
      fun i => by
        obtain ⟨-, h1, h2⟩ := hrho _ (ha'E i) (ha'w i)
        exact h2
    have hrδM : rd ⟨δ Mp, hδMu⟩ = δ (rd ⟨Mp, hMu⟩) := by
      rw [hrdδM, hrdM, hδsum _ z hρo hz]
      exact Finset.sum_congr rfl fun j _ => by rw [hρDo j]
    have hrδN : rd ⟨δ Np, hδNu⟩ = δ (rd ⟨Np, hNu'⟩) := by
      rw [hrdδN, hrdN, hδsum _ x hρa hx]
      exact Finset.sum_congr rfl fun i _ => by rw [hρDa i]
    have hrME : rd ⟨Mp, hMu⟩ ∈ C.FunctionSubfieldOver E₂ := by rw [hrdM]; exact hmemE _ z hρo hz
    have hrNE : rd ⟨Np, hNu'⟩ ∈ C.FunctionSubfieldOver E₂ := by rw [hrdN]; exact hmemE _ x hρa hx
    have hrM0 : rd ⟨Mp, hMu⟩ ≠ 0 := fun h0 => by rw [h0, zero_mul] at r3; exact zero_ne_one r3
    have hrf : rd ⟨f₀, hfu⟩ = rd ⟨Np, hNu'⟩ / rd ⟨Mp, hMu⟩ := by
      rw [← r2, mul_div_cancel_right₀ _ hrM0]
    have hrfE : rd ⟨f₀, hfu⟩ ∈ C.FunctionSubfieldOver E₂ := by rw [hrf]; exact div_mem hrNE hrME
    have hleib2 := (hLf.1 _ hrfE _ hrME).2.2
    rw [r2] at hleib2
    rw [hrδM, hrδN, hleib2]
    have hrv : rd ⟨v, hvu⟩ = (rd ⟨Mp, hMu⟩)⁻¹ := eq_inv_of_mul_eq_one_right r3
    rw [hrv]
    field_simp
    ring
  · have e2 : (⟨f₀, hfu⟩ : u) * ⟨Mp, hMu⟩ = ⟨Np, hNu'⟩ := Subtype.ext (by
      show f₀ * Mp = Np; rw [hf₀q, div_mul_cancel₀ _ hMp0])
    have e3 : (⟨Mp, hMu⟩ : u) * ⟨v, hvu⟩ = 1 := Subtype.ext hv
    have r2 := congrArg rd e2
    have r3 := congrArg rd e3
    rw [map_mul] at r2
    rw [map_mul, map_one] at r3
    have hρo : ∀ j, (s.ρ ⟨o j, hcmax j⟩ : Ω) ∈ E₂ := fun j => (hrho _ (hoE j) (hcmax j)).1
    have hρa : ∀ i, (s.ρ ⟨a' i, ha'w i⟩ : Ω) ∈ E₂ := fun i => (hrho _ (ha'E i) (ha'w i)).1
    have hrME : rd ⟨Mp, hMu⟩ ∈ C.FunctionSubfieldOver E₂ := by rw [hrdM]; exact hmemE _ z hρo hz
    have hrNE : rd ⟨Np, hNu'⟩ ∈ C.FunctionSubfieldOver E₂ := by rw [hrdN]; exact hmemE _ x hρa hx
    have hrM0 : rd ⟨Mp, hMu⟩ ≠ 0 := fun h0 => by rw [h0, zero_mul] at r3; exact zero_ne_one r3
    have hrf : rd ⟨f₀, hfu⟩ = rd ⟨Np, hNu'⟩ / rd ⟨Mp, hMu⟩ := by
      rw [← r2, mul_div_cancel_right₀ _ hrM0]
    rw [hrf]; exact div_mem hrNE hrME

end PadicSections.G.Mv
