import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.IteratedUltrafilter
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.ScaledPointExponents
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.CoordinatesAtZero


namespace AbsoluteGrothendieck.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' M'' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z'' : PtAtEveryPrime M''}

def unscaledFormIndicesAtEveryPrime (s : StepAtEveryPrime z z') (s' : StepAtEveryPrime z' z'') : Set (Fin (M''.d + 1)) := {l | ∀ j, s'.ι j = l → j ∈ Set.range s.ι}

def scaledSecondStepAtEveryPrime (s : StepAtEveryPrime z z') (s' : StepAtEveryPrime z' z'') (N : ℕ) : StepAtEveryPrime (s.pt N) (onAtEveryPrime z'' (z''.scale (unscaledFormIndicesAtEveryPrime s s') N)) where
  k := s'.k
  hV := s'.hV
  π := s'.π
  hπ := s'.hπ
  ι := s'.ι
  hc := fun j a => by
    have h : Cm.cm_ex (unscaledFormIndicesAtEveryPrime s s') N (s'.ι j) = Cm.cm_ex (Set.range s.ι) N j := by
      have e : (s'.ι j ∈ unscaledFormIndicesAtEveryPrime s s') = (j ∈ Set.range s.ι) :=
        propext ⟨fun h => h j rfl, fun h _ e => s'.ι.injective e ▸ h⟩
      simp only [Cm.cm_ex, e]
      congr
    rw [Cm.cm_scale_c_atEveryPrime, Cm.cm_scale_c_atEveryPrime, W77.form_smul, W77.form_smul, h, s'.hc]
  φ := s'.φ
  φ_norm := s'.φ_norm
  mapCompEmbedding := s'.mapCompEmbedding
  φ_θ := s'.φ_θ

def twoStepExponentAtEveryPrime (s : StepAtEveryPrime z z') (s' : StepAtEveryPrime z' z'') (N N' : ℕ) (l : Fin (M''.d + 1)) : ℕ :=
  Cm.cm_ex (Set.range s'.ι) N' l + Cm.cm_ex (unscaledFormIndicesAtEveryPrime s s') N l

theorem scaledSecondStep_pt_c_eq_pow_smul_atEveryPrime (s : StepAtEveryPrime z z') (s' : StepAtEveryPrime z' z'') (N N' : ℕ) (l : Fin (M''.d + 1)) :
    ((scaledSecondStepAtEveryPrime s s' N).pt N').c l = (p : ℂ_[p]) ^ twoStepExponentAtEveryPrime s s' N N' l • z''.c l := by
  rw [Cm.cm_scale_c_atEveryPrime, Cm.cm_scale_c_atEveryPrime, smul_smul, ← pow_add]
  rfl

theorem iteratedUltrafilter_shrinks_along_steps_atEveryPrime (s : StepAtEveryPrime z z') (s' : StepAtEveryPrime z' z'') : Shr iteratedHyperfilter (Finset.univ.map (s.ι.trans s'.ι) : Finset _)
    fun n => twoStepExponentAtEveryPrime s s' (unpairFst n) (unpairSnd n) := fun l => by
  constructor
  · intro h N
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp h
    simp only [twoStepExponentAtEveryPrime, Cm.cm_ex]
    rw [if_pos ⟨_, rfl⟩, if_pos (show (s.ι.trans s'.ι) j ∈ unscaledFormIndicesAtEveryPrime s s' from fun j' e => ⟨j, s'.ι.injective e.symm⟩)]
  · intro h
    by_cases h1 : l ∈ Set.range s'.ι
    · obtain ⟨j, rfl⟩ := h1
      have h2 : s'.ι j ∉ unscaledFormIndicesAtEveryPrime s s' := fun e => by
        obtain ⟨i, rfl⟩ := e j rfl
        exact h (Finset.mem_map_of_mem (s.ι.trans s'.ι) (Finset.mem_univ i))
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_unpairFst_hyperfilter.mono_right Nat.hyperfilter_le_atTop)
      simp only [twoStepExponentAtEveryPrime, Cm.cm_ex, if_neg h2]
      omega
    · refine tendsto_atTop_mono (fun n => ?_) (tendsto_unpairSnd_hyperfilter.mono_right Nat.hyperfilter_le_atTop)
      simp only [twoStepExponentAtEveryPrime, Cm.cm_ex, if_neg h1]
      omega

def isClassOverSetAtEveryPrime (s : StepAtEveryPrime z z') (S : z.G.CC → Prop) (x : z'.G.CC) : Prop := z'.Cl x ∧ ∃ κ, S κ ∧ s.Clu x κ

theorem isClassOverSet_of_eqv_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) (s : StepAtEveryPrime z z') (hk : s.k = 0) {μ C : ℝ} (hf : s.Fine μ C) (S : z.G.CC → Prop)
    (x x' : z'.G.CC) (e : Eqv z'.β x x') (h : isClassOverSetAtEveryPrime s S x) : isClassOverSetAtEveryPrime s S x' :=
  ⟨Cm.cm_cl_atEveryPrime hcl z' e h.1, h.2.imp fun _ a => ⟨a.1, Cm.clu_of_eqv_of_fine_depth_zero_atEveryPrime hcl s hk hf h.1 e a.2⟩⟩

open Classical in
theorem sum_multiplicity_isClassOverSet_le_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) (s : StepAtEveryPrime z z') (hk : s.k = 0) {μ C : ℝ} (hf : s.Fine μ C) (S : z.G.CC → Prop)
    (hS : ∀ x x', Eqv z.β x x' → S x → S x') {r : ℕ} (h : ∀ XX, z.Reps XX → ∑ x ∈ XX.filter S, z.m x ≤ r)
    (XX' : Finset z'.G.CC) (hX' : z'.Reps XX') : ∑ x ∈ XX'.filter (isClassOverSetAtEveryPrime s S), z'.m x ≤ r := by
  obtain ⟨XX, hX⟩ := (hcl X M z).2.2.2.1
  have h1 : ∀ x ∈ XX'.filter (isClassOverSetAtEveryPrime s S), ∃ κ ∈ XX.filter S, s.Clu x κ := fun x hx => by
    obtain ⟨-, κ, a1, a2⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨κ0, a3, a4⟩ := Cm.cm_par_atEveryPrime s a2
    obtain ⟨κ1, a5, a6⟩ := hX.2.2 κ (Cm.cm_cl_atEveryPrime hcl z a4 a3.1)
    exact ⟨κ1, Finset.mem_filter.mpr ⟨a5, hS _ _ (eqv_beta_symm₂_atEveryPrime z a6) a1⟩, Cm.clu_of_eqv_of_depth_zero_atEveryPrime s hk a2 (eqv_beta_symm₂_atEveryPrime z a6)⟩
  choose! f f1 f2 using h1
  rw [← Finset.sum_fiberwise_of_maps_to f1]
  refine (Finset.sum_le_sum fun κ hκ => ?_).trans (h XX hX)
  rw [← (hf.2.2.2.2.1 XX' hX' κ (hX.1 κ (Finset.mem_filter.mp hκ).1)).1]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  obtain ⟨a1, rfl⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a1).1, f2 x a1⟩

open Classical in
theorem exists_eqv_of_pairwise_not_eqv_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) (S : z.G.CC → Prop) (hS : ∀ x x', Eqv z.β x x' → S x → S x')
    (hc : ∀ x, S x → z.Cl x) {Q : Type} [Finite Q] (h : ∀ XX, z.Reps XX → ∑ x ∈ XX.filter S, z.m x ≤ Nat.card Q)
    (x : Q → z.G.CC) (hx : ∀ g, S (x g)) (hn : ∀ g g', Eqv z.β (x g) (x g') → g = g') (y : z.G.CC) (hy : S y) :
    ∃ g, Eqv z.β (x g) y := by
  by_contra h0
  push Not at h0
  obtain ⟨XX, hX⟩ := (hcl X M z).2.2.2.1
  have := Fintype.ofFinite Q
  have h1 : ∀ o : Option Q, S (o.elim y x) := fun o => by cases o <;> simp [hy, hx]
  choose f f1 f2 using fun o : Option Q => hX.2.2 _ (hc _ (h1 o))
  have h2 : Function.Injective f := fun o o' e => by
    have h3 := eqv_beta_trans₂_atEveryPrime z (eqv_beta_symm₂_atEveryPrime z (f2 o)) (e ▸ f2 o')
    cases o <;> cases o'
    · rfl
    · exact absurd (eqv_beta_symm₂_atEveryPrime z h3) (h0 _)
    · exact absurd h3 (h0 _)
    · exact congrArg some (hn _ _ h3)
  have h3 := Finset.card_le_card_of_injOn (s := Finset.univ) (t := XX.filter S) f
    (fun o _ => Finset.mem_filter.mpr ⟨f1 o, hS _ _ (eqv_beta_symm₂_atEveryPrime z (f2 o)) (h1 o)⟩) h2.injOn
  have h4 := Finset.card_nsmul_le_sum (XX.filter S) (fun x => z.m x) 1 fun x hx => hX.1 x (Finset.mem_filter.mp hx).1
  have h5 := h XX hX
  rw [Finset.card_univ, Fintype.card_option, ← Nat.card_eq_fintype_card] at h3
  simp only [smul_eq_mul, mul_one] at h4
  omega

end

end AbsoluteGrothendieck.W82.G3
