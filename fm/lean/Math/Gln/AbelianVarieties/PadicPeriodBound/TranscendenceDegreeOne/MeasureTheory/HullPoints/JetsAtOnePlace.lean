import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ScalesAndGrids
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Limit

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc Indep finsetBoxSum variableMap₂ FunOf pair FixX IndepF)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
open JetTheory.FiniteVariables U
section
variable {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] {y y' : ℕ → X} {K : ℝ}
theorem norm_sq_boxSum_le_of_inner_nonpos (M : ℕ) (h : ∀ i < M, ip (y i) (boxSum y i) ≤ 0 ∧ nrm (y i) ^ 2 ≤ K) : nrm (boxSum y M) ^ 2 ≤ K * M := by
  induction M with
  | zero => simp [boxSum]
  | succ M ih => rw [boxSum, nrm_box_sq, coneInner_comm]; push_cast; linarith [ih fun i l => h i (by omega), h M (by omega)]
theorem sum_prod {C C' : Set X} (a : IsClosedUnderAddSmul C) (a' : IsClosedUnderAddSmul C') (o : ∀ x ∈ C, ∀ y ∈ C', ip x y = 0) (M : ℕ) (h : ∀ i < M, y i ∈ C ∧ y' i ∈ C') :
    nrm (boxSum (fun i => y i ⊞₂ y' i) M) ^ 2 = nrm (boxSum y M) ^ 2 + nrm (boxSum y' M) ^ 2 := by
  have e : ∀ r ≤ M, boxSum (fun i => y i ⊞₂ y' i) r = boxSum y r ⊞₂ boxSum y' r := fun r l => by
    induction r with
    | zero => simp [boxSum]
    | succ r ih => rw [boxSum, ih (by omega)]; exact (prodStmt _ C C' a a' o _ (a.boxSum fun i _ => (h i (by omega)).1) _ (h r l).1 _ (a'.boxSum fun i _ => (h i (by omega)).2) _ (h r l).2).2.2
  rw [e M le_rfl, nrm_box_sq, o _ (a.boxSum fun i l => (h i l).1) _ (a'.boxSum fun i l => (h i l).2), mul_zero, add_zero]
theorem sum_const (z : X) (M : ℕ) : nrm (boxSum (fun _ => z) M) ^ 2 = M ^ 2 * nrm z ^ 2 := by rw [HadamardCones.boxSum_const, nrm_smul, mul_pow, NNReal.coe_natCast]
theorem boxSum_congr_of_lt₂ {M : ℕ} (h : ∀ i < M, y i = y' i) : boxSum y M = boxSum y' M := by
  induction M with
  | zero => rfl
  | succ N ih => rw [boxSum, boxSum, ih fun i l => h i (by omega), h N (by omega)]
end
section
variable {σ σ' τ R Γ : Type} [Fintype σ] [Fintype σ'] [Fintype τ] [Fintype R] [AddCommGroup R] {Z : NameSampleSpace → Γ}
theorem indep_of_uniform {E : τ → NameSampleSpace → R} (u : U.JointlyUniform E) {e : σ → τ} {e' : σ' → τ} (i : (Sum.elim e e').Injective) : Indep (fun ω α => E (e α) ω) fun ω α => E (e' α) ω :=
  (JetTheory.unif_pair_iff.1 (unif_inst (unif_equiv (unif_emb u i (i' := inferInstance)) (Equiv.sumArrowEquivProdArrow _ _ _)))).2.2
theorem entropy_renaming_eq (h : Loc Z) (g : Ren) : JetTheory.H (variableMap₂ g Z) = JetTheory.H Z := finsum_congr fun c => congrArg _ (sameLaw_varMove h g c)
end
theorem ae_choose {b : Base} {ι : ExponentialSizeIndexSets b} {Γ : ℕ → Type} [∀ j, Nonempty (Γ j)] {P : ∀ a : U.Pt ι, Γ a.1 → Prop} (h : ∀ᶠ a in ae ι, ∃ E, P a E) :
    ∃ E : ∀ j, ι.ι j → Γ j, ∀ᶠ a in ae ι, P a (E a.1 a.2) := ⟨fun j s => epsilon (P ⟨j, s⟩), h.mono fun _ => epsilon_spec⟩
section
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {w : ℕ} (𝒮 : U.PrimeJetSystems A w) {q : Nat.Primes} {t : ℝ} (a b : ℝ) {V : σ → NameSampleSpace → ℤ}
variable (u : ∃ E : σ → NameSampleSpace → ZMod (q.1 ^ w), U.Hat t E V) (p : 7 ≤ q.1)
include u p
theorem gram_atom_eq_sum_min {d' : σ → ℕ} (l : ∀ α, d α ≤ w ∧ d' α ≤ w) (o : 0 ≤ t) (s : 2 * b ≤ q.1) :
    ip (zm 𝒮 q t a b d V) (zm 𝒮 q t a b d' V) = (∑ α, min (d α) (d' α) : ℕ) * (U.om a b / t) := by
  simp only [zm, dif_pos u, U.zs, dif_pos p, coneInner_smul_left, coneInner_smul_right]
  rw [(U.depthJetSum_laws _).gram _ _ _ _ _ u.choose_spec.1 l s, max_self, min_self, ← mul_assoc, ← sq, U.sc_sq o]; ring
end
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {σ σ' : Type} [Fintype σ] [Fintype σ'] {ι : ExponentialSizeIndexSets c.b} {D D' : σ → ℕ} {V V' : IntegerVariableFamily ι σ} {Γ Γ' : ℕ → Type}
variable (v) in
abbrev IntegerFamilyCondition (V : ∀ j, ι.ι j → σ → NameSampleSpace → ℤ) : Prop := ∀ᶠ y in ae ι, ∃ E : σ → NameSampleSpace → ZMod (pw v (2 * k) y.1), U.Hat (c.lg y.1) E (V y.1 y.2)
variable (v) in
abbrev zp (d : σ → ℕ) (V : ∀ j, ι.ι j → σ → NameSampleSpace → ℤ) := (c.pl v).S.par (ι := ι) fun j s => zq v j d (V j s)
variable (v) in
abbrev Hwq (ι : ExponentialSizeIndexSets c.b) (σ : Type) := HatVariableFamily ι σ (fun j => (v j).p) (2 * k)
variable {E E' : Hwq v ι σ} {Z : ∀ j, ι.ι j → NameSampleSpace → Γ j} {Y : ∀ j, NameSampleSpace → Γ' j}
abbrev zl (D : σ → ℕ) (E : Hwq v ι σ) (j) (s : ι.ι j) := U.zc c.𝒮 (v j).p (c.lg j) (U.cf _ (2 * k) (c.a₀ j) (c.sc 4 j) D) (E j s)
def jetPointAtPlace (D : σ → ℕ) (E : Hwq v ι σ) := (c.pl v).S.par (zl D E)
abbrev tup (E : Hwq v ι σ) (j) (s : ι.ι j) (ω : NameSampleSpace) (α : σ) := E j s α ω
abbrev JetFamilyCondition (E : Hwq v ι σ) : Prop := ∀ᶠ a in ae ι, U.JointlyUniform (E a.1 a.2)
variable (v) in
def EqModPowUpToSmallEntropy (V V' : IntegerVariableFamily ι σ) : Prop := ∀ α, Sml c.lg fun j s ω => (V j s α ω : ZMod (pw v (2 * k) j)) - V' j s α ω
theorem jetFamilyCondition_of_whole (w : IsUniformHatOf c.lg E V) : JetFamilyCondition E := w.1
theorem jetCondition_of_near (h : IsUniformHatOf c.lg E V) (l : EqModPowUpToSmallEntropy v V V') : IsUniformHatOf c.lg E V' := ⟨h.1, fun α => (h.2 α).two (l α) (fun _ _ x y => x + y) (.of_forall fun _ _ => by ring)⟩
theorem jetCondition_rename (h : IsUniformHatOf c.lg E V) (g : ℕ → Ren) : IsUniformHatOf c.lg (fun j s α => variableMap₂ (g j) (E j s α)) fun j s α => variableMap₂ (g j) (V j s α) :=
  ⟨h.1.mono fun _ u => u.variableMap₃ _, fun α ε e => (h.2 α ε e).mono fun a h => ⟨h.1.variableMap₅ (g a.1), (entropy_renaming_eq h.1 (g a.1)).trans_le h.2⟩⟩
variable (v) in
def PiecewiseProductSet (P : ∀ j, ι.ι j → Set ((c.pl v).W j).M.F) : Set ((c.pl v).S.X ι) := {y | ∃ z, Tight _ z ∧ (∀ᶠ a in ae ι, z a.1 a.2 ∈ P a.1 a.2) ∧ (c.pl v).S.par z = y}
theorem PiecewiseProductSet.cn {P} (h : ∀ j s, IsClosedUnderAddSmul (P j s)) : IsClosedUnderAddSmul (PiecewiseProductSet v (ι := ι) P) := ⟨⟨_, tight_zero, .of_forall fun _ => (h _ _).zero, par_zero _⟩,
  fun r _ ⟨z, t, a, e⟩ => ⟨_, t.smul r, a.mono fun _ => (h _ _).smul r, e ▸ Sys.par_smul _ r z t⟩,
  fun _ ⟨z, t, a, e⟩ _ ⟨z', t', a', e'⟩ => ⟨_, t.box t', (a.and a').mono fun _ a => (h _ _).box a.1 a.2, e ▸ e' ▸ Sys.par_box _ z z' t t'⟩⟩
def CA (E : Hwq v ι σ) := PiecewiseProductSet v fun j s => Set.range fun a => U.zc c.𝒮 (v j).p (c.lg j) a (E j s)
variable (v) in
def PlacePointSet (Z : ∀ j, ι.ι j → NameSampleSpace → Γ j) := PiecewiseProductSet v fun j s => {y | FixX (A.res (v j).p) (Z j s) y}
theorem convex_firstJetSet : IsClosedUnderAddSmul (CA E) := PiecewiseProductSet.cn fun j s => ⟨⟨0, scaledJetSum_zero⟩, by
  rintro r _ ⟨a, rfl⟩
  refine ⟨r • a, ?_⟩
  by_cases h : 7 ≤ (v j).p.1 ∧ U.JointlyUniform (E j s)
  · simp only [scaledJetSum_eq_comb h.1 h.2, smul_comm _ r, (c.𝒮 _ h.1).1.comb_smul _ r _ h.2]
  · simp only [U.zc, dif_neg h, HCone.smul_zero], by rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩; exact ⟨_, scaledJetSum_add⟩⟩
theorem convex_secondJetSet : IsClosedUnderAddSmul (PlacePointSet v Z) := PiecewiseProductSet.cn fun _ _ => fix_cone _
theorem orth (i : ∀ᶠ a in ae ι, Indep (tup E a.1 a.2) (Z a.1 a.2)) : ∀ y ∈ CA E, ∀ y' ∈ PlacePointSet v Z, ip y y' = 0 := by
  rintro _ ⟨z, t, a, rfl⟩ _ ⟨z', t', a', rfl⟩
  refine inner_limit_eq_of_tendsto _ t t' (tendsto_const_nhds.congr' ?_)
  filter_upwards [i, a, a'] with _ i ⟨_, a⟩ a' using a ▸ (inner_scaledJetSum_eq_zero_of_indep i a').symm
theorem subset_of_funOf (f : ∀ j s, FunOf (tup E j s) (Z j s)) : CA E ⊆ PlacePointSet v Z := fun _ ⟨z, t, a, e⟩ => ⟨z, t, a.mono fun _ ⟨_, a⟩ => a ▸ fix_mono scaledJetSum_fixed (f _ _), e⟩
theorem kill {E : ℕ → Hwq v ι σ} {M : ℕ} (u : JetFamilyCondition fun j s (p : Fin M × σ) => E p.1 j s p.2) {y : ℕ → (c.pl v).S.X ι} {K : ℝ} (h : ∀ i < M, y i ∈ CA (E i) ∧ nrm (y i) ^ 2 ≤ K) :
    nrm (boxSum y M) ^ 2 ≤ K * M := norm_sq_boxSum_le_of_inner_nonpos M fun i l => ⟨(orth (Z := fun j s ω (p : Fin i × σ) => E p.1 j s p.2 ω) (u.mono fun _ u =>
      indep_of_uniform u (e := fun α => (⟨i, l⟩, α)) (e' := fun p : Fin i × σ => (p.1.castLE l.le, p.2)) (by
        rintro (a | ⟨⟨a, _⟩, _⟩) (b | ⟨⟨b, _⟩, _⟩) e <;> simp_all <;> omega)) _ (h i l).1 _
    (convex_secondJetSet.boxSum fun r m => subset_of_funOf (fun _ _ _ _ e => funext fun α => congrFun e (⟨r, m⟩, α)) (h r (m.trans l)).1)).le, (h i l).2⟩
def HasLogEntropyBound (c : Rc A 𝕂 k ℛ 𝒞) (C : ℝ) (Y : ∀ j, NameSampleSpace → Γ' j) : Prop := (∀ j, Loc (Y j)) ∧ ∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j
variable {C : ℝ}
theorem HasLogEntropyBound.t (h : c.HasLogEntropyBound C Y) (p : c.Pl) : Tight p.W (ι := ι) fun j _ => U.sc (c.lg j) • FZ (p.W j) (Y j) := (pt_low (H := 0) h.1 h.2).1 p
theorem HasLogEntropyBound.CB (h : c.HasLogEntropyBound C Y) (f : ∀ j s, FunOf (Y j) (Z j s)) : (c.pl v).pt ι Y ∈ PlacePointSet v Z :=
  ⟨_, h.t _, .of_forall fun _ => (fix_cone _).smul _ (fix_mono (fix_FZ (h.1 _)) (f _ _)), rfl⟩
variable (I : c.WindowInRange v)
include I
theorem tight_jetPoint_family : Tight (fun j => A.res (v j).p) (ι := ι) fun j s => zq v j D (V j s) := tight_jointHat _ I.sc _ _ _ _
theorem p7 : ∀ᶠ y in ae ι, 7 ≤ (v y.1).p.1 := ae_lev (p := fun j => 7 ≤ (v j).p.1) (I.top.eventually_ge_atTop 7)
theorem gram_limit_eq_sum_min (h : IntegerFamilyCondition v V) {d d' : σ → ℕ} {s₂ : ℝ} (o : Tendsto (fun j => U.om (c.a₀ j) (c.sc 4 j) / c.lg j) c.UU (𝓝 s₂)) (l : ∀ α, d α ≤ 2 * k ∧ d' α ≤ 2 * k) : ip (zp v d V) (zp v d' V) = (∑ α, min (d α) (d' α) : ℕ) * s₂ := by
  refine inner_limit_eq_of_tendsto _ (tight_jetPoint_family I) (tight_jetPoint_family I) (((o.const_mul _).comp ae_fst).congr' ?_)
  filter_upwards [h, p7 I, ae_lev (ι := ι) (c.tendsto_logScale_atTop₃.eventually_ge_atTop 0),
    ae_lev (ι := ι) (I.bd.and ((c.sc_Q 0 (r := 0) (show 4 < 8 by omega) (by simpa using c.E_pos)).le 2))] with y u p t s
  exact (gram_atom_eq_sum_min _ _ _ u p l t (by exact_mod_cast le_trans (by simpa using s.2) s.1.1.1)).symm
theorem tight_jetPoint_at_place : Tight (c.pl v).W (zl D E) := tight_scaledJetSum I.sc (fun _ => sum_jetCoeff_le_one _) E
theorem jetPoint_mem_firstJetSet : jetPointAtPlace D E ∈ CA E := ⟨_, tight_jetPoint_at_place I, .of_forall fun _ => ⟨_, rfl⟩, rfl⟩
theorem integerPoint_eq_residuePoint (h : IntegerFamilyCondition v V) (w : IsUniformHatOf c.lg E V) : zp v D V = jetPointAtPlace D E := by
  simp only [zp, zq, jetSum_eq_of_coefficients]; exact limit_intJetSum_eq_limit_scaledJetSum I.sc (fun _ => sum_jetCoeff_le_one _) (c.pl v).S h w
theorem jetPointAtPlace_eq_of_eventually_eq {D' : σ' → ℕ} {E' : Hwq v ι σ'} (h : ∀ᶠ a in ae ι, 7 ≤ (v a.1).p.1 → zl D E a.1 a.2 = zl D' E' a.1 a.2) : jetPointAtPlace D E = jetPointAtPlace D' E' :=
  par_ae _ (tight_jetPoint_at_place I) (tight_jetPoint_at_place I) ((h.and (p7 I)).mono fun _ h => h.1 h.2)
theorem residuePoint_eq_comp_embedding (u : JetFamilyCondition E) (e : σ' ↪ σ) (o : ∀ α, D α ≠ 0 → α ∈ Set.range e) : jetPointAtPlace D E = jetPointAtPlace (D ∘ e) fun j s α => E j s (e α) :=
  jetPointAtPlace_eq_of_eventually_eq I (u.mono fun _ u h => scaledJetSum_embedding h u e fun y m => if_neg fun z => m (o _ (by omega)))
theorem residuePoint_eq_of_same_integer_family (w : IsUniformHatOf c.lg E V) (w' : IsUniformHatOf c.lg E' V) : jetPointAtPlace D E = jetPointAtPlace D E' := limit_eq_of_near _ (tight_jetPoint_at_place I) (tight_jetPoint_at_place I) (scaledJetSum_near_of_small_sub I.sc (fun _ => sum_jetCoeff_le_one _) w.1 w'.1 fun α =>
  (w.2 α).two (w'.2 α) (fun _ _ x y => x - y) (.of_forall fun _ _ => by ring))
theorem rename_residuePoint (u : JetFamilyCondition E) (g) : (c.pl v).S.ren g (jetPointAtPlace D E) = jetPointAtPlace D fun j s α => variableMap₂ (g j) (E j s α) := (Sys.partition_rename _ _ _ (tight_jetPoint_at_place I)).trans
  (par_ae _ (tight_renaming_smul (tight_jetPoint_at_place I) (fun j _ => g j) fun _ s => s) (tight_jetPoint_at_place I) ((u.and (p7 I)).mono fun _ u => renaming_smul_scaledJetSum u.2 u.1 _))
theorem IntegerFamilyCondition.wh (h : IntegerFamilyCondition v V) : ∃ E : Hwq v ι σ, IsUniformHatOf c.lg E V := (Hh.ex (𝒮 := c.𝒮) I.sc h).imp fun _ => And.left
theorem rename_integerPoint_eq_of_nearlyEq (h : IntegerFamilyCondition v V) (h' : IntegerFamilyCondition v V') (g) (e : σ' ↪ σ) (o : ∀ α, D α ≠ 0 → α ∈ Set.range e) (l : EqModPowUpToSmallEntropy v (fun j s α => variableMap₂ (g j) (V j s (e α))) fun j s α => V' j s (e α)) :
    (c.pl v).S.ren g (zp v D V) = zp v D V' := by
  obtain ⟨E, w⟩ := IntegerFamilyCondition.wh I h
  obtain ⟨E', w'⟩ := IntegerFamilyCondition.wh I h'
  exact (congrArg _ ((integerPoint_eq_residuePoint I h w).trans (residuePoint_eq_comp_embedding I (jetFamilyCondition_of_whole w) e o))).trans ((rename_residuePoint I (jetFamilyCondition_of_whole (w.sub e.injective)) g).trans ((residuePoint_eq_of_same_integer_family I (jetCondition_of_near (jetCondition_rename (w.sub e.injective) g) l)
    (w'.sub e.injective)).trans ((integerPoint_eq_residuePoint I h' w').trans (residuePoint_eq_comp_embedding I (jetFamilyCondition_of_whole w') e o)).symm))
theorem nearlyEq_of_prob_ne_small (h : ∀ α, ∀ ε > (0 : ℝ), ∀ᶠ a in ae ι, Loc (V a.1 a.2 α) ∧ Loc (V' a.1 a.2 α) ∧ JetTheory.pr (fun ω => V a.1 a.2 α ω ≠ V' a.1 a.2 α ω) ≤ ε) : EqModPowUpToSmallEntropy v V V' := fun α =>
  .mass I.sc fun ε e => (h α ε e).mono fun _ h => ⟨h.1.comp _, h.2.1.comp _, (JetTheory.Vars.prob_mono₄ fun _ => mt (congrArg _)).trans h.2.2⟩
theorem IntegerFamilyCondition.exists_residue_family_indep (h : IntegerFamilyCondition v V) (i : ∀ᶠ a in ae ι, Indep (fun ω α => V a.1 a.2 α ω) (Z a.1 a.2)) : ∃ E : Hwq v ι σ, IsUniformHatOf c.lg E V ∧ ∀ᶠ a in ae ι, Indep (tup E a.1 a.2) (Z a.1 a.2) := by
  obtain ⟨E, e⟩ := ae_choose (Γ := fun j => σ → NameSampleSpace → ZMod (pw v (2 * k) j)) (P := fun a E => U.JointlyUniform E ∧ Indep (fun ω α => E α ω) (Z a.1 a.2) ∧ ∀ α, Loc (V a.1 a.2 α) ∧
      JetTheory.pr (fun ω => E α ω ≠ V a.1 a.2 α ω) ≤ card σ * (c.lg a.1)⁻¹ ^ 4) ((h.and i).mono fun a ⟨⟨E, h⟩, i⟩ => by
    obtain ⟨F, u, i', p⟩ := joint (σ := Unit) (X := fun _ ω α => V a.1 a.2 α ω) ⟨fun _ => i.1, fun _ => by rw [Fintype.prod_unique]; exact prob_congr₂ fun _ => Unique.forall_iff⟩ (i.mono (fun _ _ e => funext fun _ => e) (funOf_refl _))
      (V := fun _ ω α => (V a.1 a.2 α ω : ZMod (pw v (2 * k) a.1))) (fun _ _ _ e => funext fun α => congrArg _ (congrFun e α)) fun _ => h.1
    exact ⟨fun α ω => F () ω α, u.one (), i'.mono (fun _ _ e => congrFun e ()) (funOf_refl _), fun α => ⟨(h.2 α).1, (JetTheory.Vars.prob_mono₄ fun _ => mt (congrFun · α)).trans
      ((p ()).trans ((JetTheory.Vars.prob_mono₄ fun _ => Function.ne_iff.1).trans ((parts_lemma120 _).trans ((Finset.sum_le_card_nsmul _ _ _ fun α _ => (h.2 α).2).trans_eq (nsmul_eq_mul _ _)))))⟩⟩)
  exact ⟨E, ⟨e.mono fun _ e => e.1, fun α => .mass I.sc fun ε p => (e.and (inv_small I.sc 3 (ε / (card σ + 1)) (by positivity))).mono fun a ⟨e, z⟩ =>
    ⟨(e.1.row α).1, (e.2.2 α).1.comp _, (e.2.2 α).2.trans ((mul_le_mul_of_nonneg_left z (by positivity)).trans (by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith))⟩⟩, e.mono fun _ e => e.2.1⟩
theorem point_box_integerPoint_shift (h : IntegerFamilyCondition v V) (h' : IntegerFamilyCondition v V') (t : c.HasLogEntropyBound C Y) (i : ∀ᶠ a in ae ι, Indep (fun ω α => V a.1 a.2 α ω) (Y a.1)) (ρ : ∀ j, ι.ι j → σ → Γ' j → ℤ)
    (e : ∀ j s α ω, V' j s α ω = V j s α ω + ρ j s α (Y j ω)) : (c.pl v).pt ι Y ⊞₂ zp v D V' = (c.pl v).pt ι Y ⊞₂ zp v D V := by
  obtain ⟨E, w, i⟩ := IntegerFamilyCondition.exists_residue_family_indep I h (Z := fun j _ => Y j) i
  have a := integerPoint_eq_residuePoint I (D := D) h' (E := fun j s α ω => E j s α ω + Int.cast (ρ j s α (Y j ω))) ⟨(w.1.and i).mono fun a u =>
    (JetTheory.ShiftOrder.shift u.1 u.2 fun y α => Int.cast (ρ _ a.2 α y)).1, fun α => by simpa only [e, Int.cast_add, add_sub_add_right_eq_sub] using w.2 α⟩
  have t := t.t (ι := ι) (c.pl v)
  have b := fun E : Hwq v ι σ => (c.pl v).S.par_box _ _ t (tight_jetPoint_at_place I (D := D) (E := E))
  refine (congrArg _ a).trans ((b _).symm.trans ((par_ae (c.pl v).S (t.box (tight_jetPoint_at_place I)) (t.box (tight_jetPoint_at_place I)) ?_).trans ((b E).trans (congrArg _ (integerPoint_eq_residuePoint I h w).symm))))
  filter_upwards [w.1, i, p7 I] with a u i p using (box_comm _ _).trans ((scaledJetSum_shift_boxAdd_eq p u i (sum_jetCoeff_le_one _) fun α y => Int.cast (ρ _ a.2 α y)).trans (box_comm _ _))
theorem residuePoint_eq_box_split (p : σ → Prop) [DecidablePred p] : jetPointAtPlace D E = jetPointAtPlace (fun α => if p α then D α else 0) E ⊞₂ jetPointAtPlace (fun α => if p α then 0 else D α) E :=
  (congrArg _ (funext₂ fun _ _ => (congrArg (U.zc _ _ _ · _) (funext fun y => by by_cases h : p y.1 <;> simp [U.cf, h])).trans scaledJetSum_add)).trans (Sys.par_box _ _ _ (tight_jetPoint_at_place I) (tight_jetPoint_at_place I))
theorem exists_norm_sq_residuePoint_le : ∃ K, ∀ E : Hwq v ι σ, nrm (jetPointAtPlace D E) ^ 2 ≤ K := let ⟨_, h⟩ := I.sc.2; ⟨_, fun E => by
  refine le_of_eq_of_le (congrArg (dist _ · ^ 2) (par_zero (c.pl v).S).symm) ?_
  exact par_sq_le (c.pl v).S (tight_jetPoint_at_place I) tight_zero fun ε e => (ae_lev (h.and (c.tendsto_logScale_atTop₃.eventually_gt_atTop 0))).mono fun a z => le_add_of_le_of_nonneg (scaledJetSum_norm_sq_le_and_dist_clip_le z.2 z.1.2 (sum_jetCoeff_le_one _)).1 e.le⟩
theorem integerPoint_eq_box_residuePoint_shift (e : σ' ↪ σ) [DecidablePred (· ∈ Set.range e)] (h' : IntegerFamilyCondition v V') (w : IsUniformHatOf c.lg E V) (i : ∀ᶠ a in ae ι, Indep (tup E a.1 a.2) (Y a.1)) (f : ∀ j, Γ' j → σ' → ZMod (pw v (2 * k) j))
    (l : ∀ α, Sml c.lg fun j s ω => (V j s α ω : ZMod (pw v (2 * k) j)) + Function.extend e (f j (Y j ω)) 0 α - V' j s α ω) :
    zp v D V' = jetPointAtPlace (fun α => if α ∈ Set.range e then 0 else D α) E ⊞₂ jetPointAtPlace (D ∘ e) fun j s α ω => E j s (e α) ω + f j (Y j ω) α := by
  have u : IsUniformHatOf c.lg (fun j s α ω => E j s α ω + Function.extend e (f j (Y j ω)) 0 α) V' := ⟨(w.1.and i).mono fun a z =>
    (JetTheory.ShiftOrder.shift z.1 z.2 fun x => Function.extend e (f _ x) 0).1, fun α => (w.2 α).two (l α) (fun _ _ x y => x + y) (.of_forall fun _ _ => by ring)⟩
  have o : ∀ α, (if α ∈ Set.range e then 0 else D α) ≠ 0 → α ∈ Set.range (Function.Embedding.subtype (· ∉ Set.range e)) := fun α n => ⟨⟨α, fun z => n (if_pos z)⟩, rfl⟩
  refine (integerPoint_eq_residuePoint I h' u).trans ((residuePoint_eq_box_split I (· ∈ Set.range e)).trans ((box_comm _ _).trans (congrArg₂ _ ((residuePoint_eq_comp_embedding I (jetFamilyCondition_of_whole u) _ o).trans (Eq.trans (congrArg _ ?_) (residuePoint_eq_comp_embedding I (jetFamilyCondition_of_whole w) _ o).symm))
    ((residuePoint_eq_comp_embedding I (jetFamilyCondition_of_whole u) e fun α n => by_contra fun z => n (if_neg z)).trans (congrArg₂ _ (funext fun α => if_pos ⟨α, rfl⟩) ?_))))) <;> funext j s α ω
  exacts [(congrArg _ (Function.extend_apply' _ _ _ α.2)).trans (add_zero _), congrArg _ (e.injective.extend_apply _ _ _)]
theorem inner_eq_and_norm_sq_boxSum_shift_le (e : σ' ↪ σ) [DecidablePred (· ∈ Set.range e)] (h : IntegerFamilyCondition v V) {X : ℕ → ∀ j, σ' → NameSampleSpace → ZMod (pw v (2 * k) j)} {V' : ℕ → IntegerVariableFamily ι σ} (h' : ∀ i, IntegerFamilyCondition v (V' i))
    (hX : ∀ M, ∀ᶠ a in ae ι, U.JointlyUniform (fun p : Fin M × σ' => X p.1 a.1 p.2) ∧ Indep (fun ω α => V a.1 a.2 α ω) fun ω (p : Fin M × σ') => X p.1 a.1 p.2 ω)
    (l : ∀ i α, Sml c.lg fun j s ω => (V j s α ω : ZMod (pw v (2 * k) j)) + Function.extend e (X i j · ω) 0 α - V' i j s α ω) {y} (hy : y = zp v (fun α => if α ∈ Set.range e then 0 else D α) V) :
    ∃ K, ∀ M, (∀ i < M, ip y (zp v D (V' i)) = nrm y ^ 2) ∧ nrm (boxSum (fun i => zp v D (V' i)) M) ^ 2 ≤ M ^ 2 * nrm y ^ 2 + K * M := by
  obtain ⟨K, b⟩ := exists_norm_sq_residuePoint_le I (ι := ι) (D := D ∘ e)
  refine ⟨K, fun M => ?_⟩
  obtain ⟨E, w, i⟩ := IntegerFamilyCondition.exists_residue_family_indep I h (Z := fun j _ ω (p : Fin M × σ') => X p.1 j p.2 ω) ((hX M).mono fun _ a => a.2)
  let F (r : ℕ) : Hwq v ι σ' := fun j s α ω => X r j α ω + E j s (e α) ω
  have J := ((hX M).and i).mono fun a z => JetTheory.ShiftOrder.shift (unif_inst z.1.1) z.2.symm fun x p => x (e p.2)
  replace hy := hy.trans (integerPoint_eq_residuePoint I h w)
  have s : ∀ r < M, zp v D (V' r) = y ⊞₂ jetPointAtPlace (D ∘ e) (F r) := fun r m => (integerPoint_eq_box_residuePoint_shift I e (h' r) w (Y := fun j ω (p : Fin M × σ') => X p.1 j p.2 ω) i (fun _ x p => x (⟨r, m⟩, p)) (l r)).trans
    (congrArg₂ _ hy.symm (congrArg (jetPointAtPlace (D ∘ e)) (by funext j s α ω; exact add_comm _ _)))
  have o := orth (v := v) (E := E) (Z := fun j s ω (p : Fin M × σ') => F p.1 j s p.2 ω) (J.mono fun _ z => z.2.symm)
  have m : ∀ r < M, y ∈ CA E ∧ jetPointAtPlace (D ∘ e) (F r) ∈ PlacePointSet v fun j s ω (p : Fin M × σ') => F p.1 j s p.2 ω := fun r m => ⟨Set.mem_of_eq_of_mem hy (jetPoint_mem_firstJetSet I), subset_of_funOf (E := F r) (fun _ _ _ _ z => funext fun α => congrFun z (⟨r, m⟩, α)) (jetPoint_mem_firstJetSet I)⟩
  refine ⟨fun r l => (congrArg _ (s r l)).trans ((HadamardCones.inner_box_self₄ _ _).trans (add_eq_left.2 (o _ (m r l).1 _ (m r l).2))), ?_⟩
  exact ((congrArg (nrm · ^ 2) (boxSum_congr_of_lt₂ s)).trans (sum_prod convex_firstJetSet convex_secondJetSet o M m)).trans_le
    (add_le_add (sum_const _ _).le (kill (E := F) (J.mono fun _ z => unif_inst z.1) fun r _ => ⟨jetPoint_mem_firstJetSet I, b _⟩))
end Rc
theorem eq_of_mean {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] {x x' : X} {z : ℕ → X} {K : ℝ} (n : nrm x' = nrm x)
    (h : ∀ M, (∀ i < M, ip x (z i) = nrm x ^ 2) ∧ nrm (boxSum z M) ^ 2 ≤ M ^ 2 * nrm x ^ 2 + K * M) (h' : ∀ i, ip x' (z i) = nrm x ^ 2) : x' = x := by
  have a : ∀ M : ℕ, ∀ y, nrm y = nrm x → (∀ i < M, ip y (z i) = nrm x ^ 2) → dist ((M : ℝ≥0) • y) (boxSum z M) ^ 2 ≤ K * M := fun M y n l => by
    have := (Finset.sum_congr rfl fun i m => l i (Finset.mem_range.1 m)).ge.trans (sum_ip_le_ip_boxSum₂ y z M)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    rw [dist_sq_eq, nrm_smul, coneInner_smul_left, n, NNReal.coe_natCast]
    nlinarith [(h M).2, mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) M)]
  by_contra e
  have p := pow_pos (dist_pos.2 e) 2
  obtain ⟨M, l⟩ := exists_nat_gt (4 * |K| / dist x' x ^ 2)
  have M0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) l
  have t := pow_le_pow_left₀ dist_nonneg (dist_triangle_right ((M : ℝ≥0) • x') ((M : ℝ≥0) • x) (boxSum z M)) 2
  rw [dist_sq_eq, nrm_smul, nrm_smul, coneInner_smul_left, coneInner_smul_right, NNReal.coe_natCast] at t
  rw [div_lt_iff₀ p, dist_sq_eq] at l
  nlinarith [a M x rfl (h M).1, a M x' n fun i _ => h' i, mul_lt_mul_of_pos_left l M0, mul_le_mul_of_nonneg_right (le_abs_self K) M0.le,
    sq_nonneg (dist ((M : ℝ≥0) • x') (boxSum z M) - dist ((M : ℝ≥0) • x) (boxSum z M))]

end TranscendenceDegreeOne.E
