import Gln.GaussianModel.ArthurParameters.Tower.Matching.UniformLinks

namespace ArthurParameters.Tower.Match

open RamanujanBound MeasureTheory Finset
open scoped Pointwise ENNReal symmDiff

noncomputable section

structure Net (l : ℕ) where
  G : Type
  [fintype : Fintype G]
  [nonempty : Nonempty G]
  σ : Fin l → Equiv.Perm G

attribute [instance] Net.fintype Net.nonempty

namespace Net

variable {l : ℕ} (ν : Net l) {Ω Γ : Type} [MeasurableSpace Ω] [Group Γ] [MulAction Γ Ω] {𝒞 : Colours Ω}

variable (Ω) in
@[ext] structure Space where
  pt : Ω
  sheet : ν.G

def perm : FreeGroup (Fin l) →* Equiv.Perm ν.G := FreeGroup.lift fun a => (ν.σ a)⁻¹

instance : MulAction (Γ × FreeGroup (Fin l)) (ν.Space Ω) where
  smul γ x := ⟨γ.1 • x.pt, ν.perm γ.2 x.sheet⟩
  one_smul x := Space.ext (one_smul Γ _) (congr($(ν.perm.map_one) x.sheet))
  mul_smul γ δ x := Space.ext (mul_smul γ.1 δ.1 _) (congr($(ν.perm.map_mul γ.2 δ.2) x.sheet))

instance : MeasurableSpace (ν.Space Ω) := ⨅ g, MeasurableSpace.map (⟨·, g⟩) ‹_›

theorem measurableSet_iff {S : Set (ν.Space Ω)} : MeasurableSet S ↔ ∀ g, MeasurableSet ((⟨·, g⟩) ⁻¹' S : Set Ω) := MeasurableSpace.measurableSet_iInf

variable (𝒞) in
def measure : Measure (ν.Space Ω) := (Fintype.card ν.G : ℝ≥0∞)⁻¹ • ∑ g, 𝒞.μ.map (⟨·, g⟩)

theorem measure_apply {S : Set (ν.Space Ω)} (h : MeasurableSet S) : ν.measure 𝒞 S = (Fintype.card ν.G : ℝ≥0∞)⁻¹ * ∑ g, 𝒞.μ ((⟨·, g⟩) ⁻¹' S) := by
  have (g : ν.G) : Measurable fun x : Ω => (⟨x, g⟩ : ν.Space Ω) := fun _ m => ν.measurableSet_iff.1 m g
  simp [measure, Measure.map_apply (this _) h]

variable (𝒞) in
def colours : Colours (ν.Space Ω) where
  sets := {
    carrier := {S | ∀ g : ν.G, (Space.mk · g) ⁻¹' S ∈ 𝒞.sets}
    supClosed' _ a _ b g := (𝒞.sets.sup_mem (a g) (b g) :)
    infClosed' _ a _ b g := (𝒞.sets.inf_mem (a g) (b g) :)
    compl_mem' a g := (𝒞.sets.compl_mem (a g) :)
    bot_mem' _ := 𝒞.sets.bot_mem }
  measurable _ h := ν.measurableSet_iff.2 fun g => 𝒞.measurable _ (h g)
  μ := ν.measure 𝒞
  prob := ⟨by simp [measure_apply, ENNReal.inv_mul_cancel]⟩

def slices : ν.colours 𝒞 ≃o (ν.G → 𝒞) where
  toFun S g := ⟨_, S.2 g⟩
  invFun B := ⟨{x | x.pt ∈ (B x.sheet).1}, fun g => (B g).2⟩
  map_rel_iff' := ⟨fun h x m => h x.sheet (a := x.pt) m, fun h _ _ m => h m⟩

theorem mass_eq (S : ν.colours 𝒞) : (ν.colours 𝒞).mass S = (∑ g, 𝒞.mass (ν.slices S g)) / Fintype.card ν.G := by
  refine (congrArg ENNReal.toReal (ν.measure_apply ((ν.colours 𝒞).measurable _ S.2))).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (by simp), ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]; rfl

theorem mass_le {S : ν.colours 𝒞} {ε : ℝ} (h : ∀ g, 𝒞.mass (ν.slices S g) ≤ ε) : (ν.colours 𝒞).mass S ≤ ε := by
  rw [mass_eq, div_le_iff₀' (by positivity)]
  exact (sum_le_sum fun g _ => h g).trans (by simp)

variable [𝒞.Invariant Γ]

theorem smul_eq (γ : Γ × FreeGroup (Fin l)) (S : ν.colours 𝒞) : γ • S.1 = (ν.slices.symm fun g => γ.1 • ν.slices S (ν.perm γ.2⁻¹ g)).1 :=
  Set.ext fun x => Set.mem_smul_set_iff_inv_smul_mem.trans
    (Set.mem_smul_set_iff_inv_smul_mem (a := γ.1) (x := x.pt) (A := (ν.slices S (ν.perm γ.2⁻¹ x.sheet)).1)).symm

instance : (ν.colours 𝒞).Invariant (Γ × FreeGroup (Fin l)) where
  smul_mem γ S h := by rw [ν.smul_eq γ ⟨S, h⟩]; exact Subtype.prop _
  measure_smul γ S h := by
    rw [ν.smul_eq γ ⟨S, h⟩, ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    refine (ν.mass_eq _).trans (.trans ?_ (ν.mass_eq ⟨S, h⟩).symm)
    simp only [OrderIso.apply_symm_apply, Colours.mass_smul]
    exact congrArg (· / _) (Equiv.sum_comp (ν.perm γ.2⁻¹) fun g => 𝒞.mass (ν.slices ⟨S, h⟩ g))

theorem slices_smul (γ : Γ × FreeGroup (Fin l)) (S : ν.colours 𝒞) (g) : ν.slices (γ • S) g = γ.1 • ν.slices S (ν.perm γ.2⁻¹ g) := by
  rw [show γ • S = _ from Subtype.ext (ν.smul_eq γ S), OrderIso.apply_symm_apply]

end Net

theorem uniform_colours {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω) (Γ : Type) [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ] [h : 𝒞.FiniteEntropy Γ]
    (l : ℕ) : Uniform (fun ν : Net l => ν.colours 𝒞) (Γ × FreeGroup (Fin l)) := fun Δ ε pos => by
  classical
  refine (h.out (Δ.image Prod.fst) ε pos).imp fun D h ν 𝔅 ε' pos => ?_
  obtain ⟨ι, _, c, h⟩ := h ((𝔅 ×ˢ univ).image fun x => ν.slices x.1 x.2) ε' pos
  obtain ⟨C, e⟩ : ∃ C : ι × ν.G → ν.colours 𝒞, ∀ x g, ν.slices (C x) g = if g = x.2 then c x.1 else ⊥ :=
    ⟨fun x => ν.slices.symm fun g => if g = x.2 then c x.1 else ⊥, by simp⟩
  have sup (s : ν.G → Finset ι) (g) : ν.slices (({x | x.1 ∈ s x.2} : Finset (ι × ν.G)).sup C) g = (s g).sup c := by
    rw [map_finset_sup, Finset.sup_apply]
    refine le_antisymm (Finset.sup_le fun x m => ?_) (Finset.sup_le fun i m => le_sup_of_le (b := (i, g)) (by simpa) (by simp [e]))
    simp only [Function.comp_apply, e]
    split_ifs with q
    exacts [le_sup (by simpa [q] using m), bot_le]
  have all (g) : ν.slices (univ.sup C) g = univ.sup c := by simpa only [mem_univ, filter_true] using sup (fun _ => univ) g
  refine ⟨_, inferInstance, C, fun x y n => ?_, ν.mass_le fun g => ?_, fun B m => ?_, fun γ m x => ?_⟩
  · refine (disjoint_map_orderIso_iff ν.slices).1 (Pi.disjoint_iff.2 fun g => ?_)
    rw [e, e]
    split_ifs with a b
    exacts [h.disjoint fun q => n (Prod.ext q (a.symm.trans b)), disjoint_bot_right, disjoint_bot_left, disjoint_bot_left]
  · rw [map_compl', Pi.compl_apply, all]; exact h.cover
  · choose s le using fun g => h.fine (ν.slices B g) (mem_image.2 ⟨(B, g), by simpa, rfl⟩)
    refine ⟨({x | x.1 ∈ s x.2} : Finset (ι × ν.G)), ν.mass_le fun g => ?_⟩
    rw [map_symmDiff', Pi.symmDiff_apply, sup, map_inf, Pi.inf_apply, all]; exact le g
  refine le_trans ((card_le_card fun y q => ?_).trans (card_image_le (f := (·, ν.perm γ.2 x.2)))) (h.meets γ.1 (mem_image_of_mem _ m) x.1)
  have q := (mem_filter.1 q).2
  rw [Net.mass_eq] at q
  obtain ⟨g, -, q⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul q)
  rw [map_inf, Pi.inf_apply, Net.slices_smul, e, e] at q
  have bot : γ.1 • (⊥ : 𝒞) = ⊥ := (𝒞.orderIso γ.1).map_bot
  split_ifs at q with a b
  · exact mem_image.2 ⟨y.1, by simpa using q, Prod.ext rfl (by simp [← a, b])⟩
  all_goals simp [bot] at q

end

end ArthurParameters.Tower.Match
