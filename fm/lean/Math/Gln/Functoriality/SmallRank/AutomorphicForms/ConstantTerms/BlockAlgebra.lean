import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
open SymplecticTransfer
namespace ConstantTermBlocks.SymplecticTransfer
open ConstantTermBlocks
open AdelicSymplecticBasics
section alg
variable {n : ℕ} {A : Type} [CommRing A]
theorem Rad.conj_par {ι : Type} [Fintype ι] [DecidableEq ι] {wt : ι → ℤ} {u x x' : Matrix ι ι A}
    (hu : Rad wt u) (hx : ∀ a b, wt a < wt b → x a b = 0) (hx' : ∀ a b, wt a < wt b → x' a b = 0)
    (e : x' * x = 1) : Rad wt (x' * u * x) := fun a b hab => by
  rw [show x' * u * x = 1 + x' * (u - 1) * x by rw [mul_sub, sub_mul, mul_one, e]; abel,
    Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_zero, add_zero]
  intro d _
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_eq_zero]
  intro c _
  by_cases h1 : wt a < wt c
  · rw [hx' a c h1, zero_mul, zero_mul]
  by_cases h2 : wt d < wt b
  · rw [hx d b h2, mul_zero]
  rw [Matrix.sub_apply, hu c d (by omega), sub_self, mul_zero, zero_mul]
theorem Blocks.lt_of (β : Blocks n) {a b} (h : β.blk b < β.blk a) : b < a :=
  lt_of_not_ge fun e => absurd (β.mono e) h.not_ge
theorem Blocks.Finer.lt {β' β : Blocks n} (h : β'.Finer β) {a b} (e : β.blk b < β.blk a) :
    β'.blk b < β'.blk a :=
  (β'.mono (β.lt_of e).le).lt_of_ne fun e' => e.ne (h.2 _ _ e')
theorem Blocks.Finer.inQ {β' β : Blocks n} (h : β'.Finer β) {l'} {p : GL (Fin n) A} (e : β'.HasLeviComponent l' p) :
    ∃ l, β.HasLeviComponent l p := Blocks.exists_hasLeviComponent fun a b hab => e.1 a b (h.lt hab)
theorem Blocks.r_le (β : Blocks n) : β.r ≤ n := by
  simpa using Fintype.card_le_of_surjective _ β.surj
def Blocks.triv (hn : 1 ≤ n) : Blocks n where
  r := 1
  blk := fun _ => 0
  mono := monotone_const
  surj := fun _ => ⟨⟨0, hn⟩, Subsingleton.elim _ _⟩
def Blocks.cut (β : Blocks n) {i} (c : β.B i) (hb : ∃ b, c < b) : Blocks n where
  r := β.r + 1
  blk := fun a => ⟨β.blk a + if c.1 < a then 1 else 0, by
    have := (β.blk a).2
    split_ifs <;> omega⟩
  mono := fun a b h => by
    have h1 : (β.blk a : ℕ) ≤ β.blk b := β.mono h
    have h2 : c.1 < a → c.1 < b := fun e => e.trans_le h
    simp only [Fin.mk_le_mk]
    split_ifs <;> first | omega | tauto
  surj := fun j => by
    obtain ⟨b, hb⟩ := hb
    have hb' : c.1 < b.1 := hb
    have hc := congrArg Fin.val c.2
    have hb2 := congrArg Fin.val b.2
    have hj := j.2
    have hi := i.2
    rcases lt_trichotomy (j : ℕ) i with h | h | h
    · obtain ⟨a, ha⟩ := β.surj ⟨j, by omega⟩
      have : a < c.1 := β.lt_of (by rw [ha, c.2]; exact h)
      exact ⟨a, Fin.ext (by simp [ha, this.not_gt])⟩
    · exact ⟨c.1, Fin.ext (by simp [hc, h])⟩
    · by_cases h' : (j : ℕ) = i + 1
      · exact ⟨b.1, Fin.ext (by simp [hb2, h', hb'])⟩
      · obtain ⟨a, ha⟩ := β.surj ⟨j - 1, by omega⟩
        have : c.1 < a := β.lt_of (by rw [ha, c.2, Fin.lt_def]; simp only; omega)
        exact ⟨a, Fin.ext (by simp [ha, this]; omega)⟩
variable {β : Blocks n} {i : Fin β.r} {c : β.B i} {hb : ∃ b, c < b}
abbrev weightAux (c : β.B i) : β.B i → ℤ := fun a => if a ≤ c then 1 else 0
theorem cut_val (a) : ((β.cut c hb).blk a : ℕ) = β.blk a + if c.1 < a then 1 else 0 := rfl
theorem cut_finer : (β.cut c hb).Finer β := ⟨Nat.lt_succ_self _, fun a b h => by
  have h1 := congrArg Fin.val h
  rw [cut_val, cut_val] at h1
  rcases lt_trichotomy (β.blk a) (β.blk b) with e | e | e
  · have h2 := β.lt_of e
    have : c.1 < a → c.1 < b := fun e => e.trans h2
    have : (β.blk a : ℕ) < β.blk b := e
    split_ifs at h1 <;> first | omega | tauto
  · exact e
  · have h2 := β.lt_of e
    have : c.1 < b → c.1 < a := fun e => e.trans h2
    have : (β.blk b : ℕ) < β.blk a := e
    split_ifs at h1 <;> first | omega | tauto⟩
theorem cut_wt (a : β.B i) : (β.cut c hb).wt a.1 = weightAux c a - 1 - i := by
  have h' : c.1 < a.1 ↔ ¬ a ≤ c := not_le.symm
  simp only [Blocks.wt, cut_val, a.2, weightAux, h', ite_not]
  split_ifs <;> push_cast <;> ring
theorem cut_wt' {j} (hj : j ≠ i) (a b : β.B j) : (β.cut c hb).wt a.1 = (β.cut c hb).wt b.1 := by
  have : ∀ a : β.B j, c.1 < a.1 ↔ i < j := fun a =>
    ⟨fun h => lt_of_le_of_ne (by have := β.mono h.le; rwa [c.2, a.2] at this) hj.symm,
      fun h => β.lt_of (by rwa [c.2, a.2])⟩
  simp only [Blocks.wt, cut_val, a.2, b.2, this]
theorem cut_rad {p : GL (Fin n) A} (hp : Rad (β.cut c hb).wt p.val) :
    ∃ u : GL (β.B i) A, Rad (weightAux c) u.val ∧ β.HasLeviComponent (Pi.mulSingle i u) p := by
  obtain ⟨l, hl⟩ := (cut_finer (hb := hb)).inQ (Blocks.hasLeviComponent_one_iff.2 (mem_unipotentRadicalGL.2 hp))
  have key : ∀ j (a b : β.B j), (β.cut c hb).wt a.1 ≤ (β.cut c hb).wt b.1 →
      (l j).val a b = (1 : Matrix _ _ A) a b := fun j a b h => by
    rw [← hl.2, hp _ _ h]; simp [Matrix.one_apply, Subtype.ext_iff]
  refine ⟨l i, fun a b h => key i a b (by rw [cut_wt, cut_wt]; omega), ?_⟩
  convert hl
  funext j
  by_cases e : j = i
  · subst e; simp
  · rw [Pi.mulSingle_eq_of_ne e]
    exact Units.ext (Matrix.ext fun a b => (key j a b (cut_wt' e a b).le).symm)
theorem cut_par {l' l} {p : GL (Fin n) A} (h' : (β.cut c hb).HasLeviComponent l' p) (h : β.HasLeviComponent l p) (a b)
    (e : weightAux c a < weightAux c b) : (l i).val a b = 0 := by
  rw [← h.2]
  refine h'.1 _ _ ?_
  have h1 := cut_wt (hb := hb) a
  have h2 := cut_wt (hb := hb) b
  simp only [Blocks.wt] at h1 h2
  rw [Fin.lt_def]
  omega
theorem levi_cont [TopologicalSpace A] : Continuous (β.levi : _ → GL (Fin n) A) := by
  refine cont_gl (fun a b => ?_) fun a b => ?_
  · change Continuous fun l : ∀ i, GL (β.B i) A => β.leviMatrix (fun i => (l i).val) a b
    unfold Blocks.leviMatrix
    split_ifs
    exacts [(gl_entry_cont _ _).comp (continuous_apply _), continuous_const]
  · change Continuous fun l : ∀ i, GL (β.B i) A => β.leviMatrix (fun i => ((l i)⁻¹).val) a b
    unfold Blocks.leviMatrix
    split_ifs
    exacts [(gl_inv_entry_cont _ _).comp (continuous_apply _), continuous_const]
end alg
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {β : Blocks n}
def normOneLeviEmbedding (β : Blocks n) : L1 F S0 β →* AdelicGL F S0 (Fin n) where
  toFun y := (β.levi fun i => (y i).1.1, β.levi fun i => (y i).1.2)
  map_one' := Prod.ext β.levi.map_one β.levi.map_one
  map_mul' y y' := Prod.ext (β.levi.map_mul (fun i => (y i).1.1) fun i => (y' i).1.1)
    (β.levi.map_mul (fun i => (y i).1.2) fun i => (y' i).1.2)
theorem continuous_normOneLeviEmbedding : Continuous (normOneLeviEmbedding β : L1 F S0 β → _) :=
  (levi_cont.comp (continuous_pi fun i => (continuous_subtype_val.comp (continuous_apply i)).fst)).prodMk
    (levi_cont.comp (continuous_pi fun i => (continuous_subtype_val.comp (continuous_apply i)).snd))
theorem inQA_levi_self (y : L1 F S0 β) : InQA β y (normOneLeviEmbedding β y) := ⟨Blocks.hasLeviComponent_levi _, Blocks.hasLeviComponent_levi _⟩
theorem InQA.mul {y y' : L1 F S0 β} {p p'} (h : InQA β y p) (h' : InQA β y' p') :
    InQA β (y * y') (p * p') := ⟨h.1.mul h'.1, h.2.mul h'.2⟩
theorem InQA.inv {y : L1 F S0 β} {p} (h : InQA β y p) : InQA β y⁻¹ p⁻¹ := ⟨h.1.inv, h.2.inv⟩
theorem inQA_one_iff_mem {p : AdelicGL F S0 (Fin n)} : InQA β 1 p ↔ p ∈ β.V F S0 := by
  rw [mem_adelicRadicalGL_iff, ← mem_unipotentRadicalGL, ← mem_unipotentRadicalGL]
  exact and_congr Blocks.hasLeviComponent_one_iff Blocks.hasLeviComponent_one_iff
theorem InQA.same {y : L1 F S0 β} {p p'} (h : InQA β y p) (h' : InQA β y p') {X : Type}
    {Φ : AdelicGL F S0 (Fin n) → X} (hΦ : ∀ u ∈ β.V F S0, ∀ g, Φ (u * g) = Φ g) (g) :
    Φ (p * g) = Φ (p' * g) := by
  have := h.mul h'.inv
  rw [mul_inv_cancel, inQA_one_iff_mem] at this
  rw [← hΦ _ this (p' * g)]; simp [mul_assoc]
def rationalLeviPoint (S0 : Finset (Pl F)) (l : ∀ i, GL (β.B i) F) : L1 F S0 β :=
  fun i => ⟨rationalToAdelicGL₃ (l i), rationalPointsGL_le_normOne (mem_ΓL.2 ⟨_, rfl⟩)⟩
theorem inQA_ratGL_of_inQ {l} {γ : GL (Fin n) F} (h : β.HasLeviComponent l γ) : InQA β (rationalLeviPoint S0 l) (rationalToAdelicGL₃ γ) :=
  ⟨h.map _, h.map _⟩
theorem rationalLeviPoint_mulSingle {i} (x : G1 F S0 (β.B i)) (γ : GL (β.B i) F) (h : rationalToAdelicGL₃ γ = x.1) :
    rationalLeviPoint S0 (Pi.mulSingle i γ) = Pi.mulSingle i x := funext fun j => by
  by_cases e : j = i
  · subst e; simp only [Pi.mulSingle_eq_same, rationalLeviPoint]; exact Subtype.ext h
  · simp only [Pi.mulSingle_eq_of_ne e, rationalLeviPoint]; exact Subtype.ext rationalGL_one
theorem exists_radical_leviComponent_of_mem_cut {i : Fin β.r} {c : β.B i} {hb : ∃ b, c < b} {v : AdelicGL F S0 (Fin n)}
    (hv : v ∈ (β.cut c hb).V F S0) : ∃ u ∈ (adelicUnipotentRadicalGL F S0 _ (weightAux c)).subgroupOf (G1 F S0 (β.B i)),
      InQA β (Pi.mulSingle i u) v := by
  obtain ⟨u1, h1, e1⟩ := cut_rad (mem_adelicRadicalGL_iff.1 hv).1
  obtain ⟨u2, h2, e2⟩ := cut_rad (mem_adelicRadicalGL_iff.1 hv).2
  have hu : (u1, u2) ∈ adelicUnipotentRadicalGL F S0 _ (weightAux c) := mem_adelicRadicalGL_iff.2 ⟨h1, h2⟩
  refine ⟨⟨_, adelicRadicalGL_le_normOne _ hu⟩, hu, ?_, ?_⟩
  · convert e1 using 2 with j
    by_cases e : j = i
    · subst e; simp
    · simp [Pi.mulSingle_eq_of_ne e]
  · convert e2 using 2 with j
    by_cases e : j = i
    · subst e; simp
    · simp [Pi.mulSingle_eq_of_ne e]
end ConstantTermBlocks.SymplecticTransfer
end
end
section
open MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
open SymplecticTransfer
namespace ConstantTermBlocks.SymplecticTransfer
open ConstantTermBlocks
section
variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [LocallyCompactSpace U]
  [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
theorem fd_aff (Γ : Subgroup U) [Countable Γ] (ν : Measure U) [ν.IsHaarMeasure] {E : Set U}
    (hE : IsFundamentalDomain Γ E ν) (h1 : ν E = 1) (τ : U ≃ₜ* U) (hτ : ∀ u, τ u ∈ Γ ↔ u ∈ Γ) (u0 : U)
    {f : U → ℂ} (hf : ∀ γ ∈ Γ, ∀ u, f (γ * u) = f u) :
    ∫ u in E, f (τ u * u0) ∂ν = ∫ u in E, f u ∂ν := by
  let c : U ≃ᵐ U := (τ.toHomeomorph.trans (Homeomorph.mulRight u0)).toMeasurableEquiv
  have hc : ∀ u, c u = τ u * u0 := fun _ => rfl
  have hH : (ν.map c).IsHaarMeasure := by
    have : ν.map c = (ν.map τ).map (· * u0) :=
      (Measure.map_map (measurable_mul_const u0) τ.continuous.measurable).symm
    rw [this]; infer_instance
  have hq : MeasurePreserving c.symm (ν.map c) ν := ⟨c.symm.measurable, by simp⟩
  have h2 : IsFundamentalDomain Γ (c.symm ⁻¹' E) (ν.map c) := by
    refine hE.preimage_of_equiv hq.quasiMeasurePreserving (e := fun γ => ⟨τ γ, (hτ _).2 γ.2⟩)
      ⟨fun a b h => Subtype.ext (τ.injective (congrArg Subtype.val h)), fun b =>
        ⟨⟨τ.symm b, (hτ _).1 (by simp)⟩, Subtype.ext (by simp)⟩⟩ fun γ x => ?_
    obtain ⟨x, rfl⟩ := c.surjective x
    apply c.injective
    rw [c.symm_apply_apply]
    simp only [c.apply_symm_apply, hc, Subgroup.smul_def, smul_eq_mul, map_mul,
      mul_assoc]
  have h3 : IsFundamentalDomain Γ (c.symm ⁻¹' E) ν :=
    h2.mono (Measure.absolutelyContinuous_isHaarMeasure _ _)
  have h4 : c ⁻¹' (c.symm ⁻¹' E) = E := by ext; simp
  have h5 : ν.map c = ν := haar_unique _ _ (B := c.symm ⁻¹' E)
    (by rw [c.map_apply, h4, h3.measure_eq hE]) (by rw [h3.measure_eq hE, h1]; simp)
    (by rw [h3.measure_eq hE, h1]; simp)
  rw [← h3.setIntegral_eq hE fun γ x => hf γ γ.2 x]
  conv_rhs => rw [← h5, setIntegral_map_equiv, h4]
  rfl
end
section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Γ U : Subgroup H}
  [LocallyCompactSpace U] [Countable Γ] {ν : Measure U} {E : Set U}
theorem IsQ.right (q : IsQ Γ U ν E) {f : H → ℂ} (hf : ∀ γ ∈ Γ, γ ∈ U → ∀ u, f (γ * u) = f u) {u0 : H}
    (h0 : u0 ∈ U) : ∫ u in E, f (u.1 * u0) ∂ν = ∫ u in E, f u.1 ∂ν :=
  have := q.1
  fd_aff (Γ.subgroupOf U) ν q.2.1 q.2.2.1 (ContinuousMulEquiv.refl U) (fun _ => Iff.rfl) ⟨u0, h0⟩
    (f := fun u => f u.1) fun γ hγ u => hf γ hγ γ.2 u
theorem IsQ.conj (q : IsQ Γ U ν E) {f : H → ℂ} (hf : ∀ γ ∈ Γ, γ ∈ U → ∀ u, f (γ * u) = f u) {x : H}
    (hx : x ∈ Γ) (h1 : ∀ u ∈ U, x⁻¹ * u * x ∈ U) (h2 : ∀ u ∈ U, x * u * x⁻¹ ∈ U) :
    ∫ u in E, f (x⁻¹ * u.1 * x) ∂ν = ∫ u in E, f u.1 ∂ν := by
  have := q.1
  let τ : U ≃ₜ* U :=
    { toFun := fun u => ⟨x⁻¹ * u * x, h1 _ u.2⟩
      invFun := fun u => ⟨x * u * x⁻¹, h2 _ u.2⟩
      left_inv := fun u => Subtype.ext (by simp [mul_assoc])
      right_inv := fun u => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun u v => Subtype.ext (by simp [mul_assoc])
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  have := fd_aff (Γ.subgroupOf U) ν q.2.1 q.2.2.1 τ (fun u => by
    change x⁻¹ * u * x ∈ Γ ↔ u.1 ∈ Γ
    rw [Γ.mul_mem_cancel_right hx, Γ.mul_mem_cancel_left (inv_mem hx)]) 1
    (f := fun u => f u.1) fun γ hγ u => hf γ hγ γ.2 u
  simp only [mul_one] at this
  exact this
theorem IsQ.fin (q : IsQ Γ U ν E) : IsFiniteMeasure (ν.restrict E) :=
  ⟨by rw [Measure.restrict_apply_univ, q.2.2.1]; simp⟩
theorem IsQ.ae (q : IsQ Γ U ν E) : ∃ K, IsCompact K ∧ ∀ᵐ u ∂ν.restrict E, u ∈ K :=
  let ⟨K, hK, h⟩ := q.2.2.2
  ⟨K, hK, (ae_restrict_mem₀ q.2.1.nullMeasurableSet).mono fun _ hu => h hu⟩
theorem IsQ.norm_le (q : IsQ Γ U ν E) {f : U → ℂ} {C : ℝ} (h : ∀ᵐ u ∂ν.restrict E, ‖f u‖ ≤ C) :
    ‖∫ u in E, f u ∂ν‖ ≤ C := by
  have := q.fin
  have := norm_integral_le_of_norm_le_const h
  rwa [Measure.real, Measure.restrict_apply_univ, q.2.2.1, ENNReal.toReal_one, mul_one] at this
theorem IsQ.integrable [T2Space H] (q : IsQ Γ U ν E) {f : U → ℂ} (hf : Continuous f) :
    Integrable f (ν.restrict E) := by
  have := q.1
  obtain ⟨K, hK, h⟩ := q.2.2.2
  exact (hf.continuousOn.integrableOn_compact hK).mono_set h
theorem IsQ.cont [T2Space H] (q : IsQ Γ U ν E) {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → U → ℂ} (hf : Continuous f.uncurry) :
    Continuous fun x => ∫ u in E, f x u ∂ν := by
  have := q.fin
  obtain ⟨K, hK, h⟩ := q.ae
  have := continuous_parametric_integral_of_continuous (μ := ν.restrict E) hf hK
  rwa [Measure.restrict_eq_self_of_ae_mem h] at this
theorem IsQ.swap [T2Space H] (q : IsQ Γ U ν E) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    {f : U → X → ℂ} (hf : Continuous f.uncurry) {η : X → ℂ} (hη : Continuous η)
    (hs : HasCompactSupport η) :
    ∫ u in E, ∫ x, f u x * η x ∂μ ∂ν = ∫ x, (∫ u in E, f u x ∂ν) * η x ∂μ := by
  have := q.fin
  obtain ⟨K, hK, h⟩ := q.ae
  obtain ⟨C, hC⟩ := (hK.prod hs).exists_bound_of_continuousOn hf.continuousOn
  rw [integral_integral_swap]
  · simp only [integral_mul_const]
  · refine Integrable.mono' (g := fun p => C * ‖η p.2‖)
      (((hη.integrable_of_hasCompactSupport hs).norm.const_mul C).comp_snd _)
      (hf.mul (hη.comp continuous_snd)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp
    by_cases e : p.2 ∈ tsupport η
    · rw [Function.uncurry, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC p ⟨hp, e⟩) (norm_nonneg _)
    · simp [Function.uncurry, image_eq_zero_of_notMem_tsupport e]
end
end ConstantTermBlocks.SymplecticTransfer
end
end
