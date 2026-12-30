import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LimitStatements
import Gln.AbcConjecture.Foundations.JetTheory.ShiftOrder.Variables
import Gln.AbcConjecture.Foundations.JetTheory.Lifts.Variables.TwoDigits
import Gln.AbcConjecture.Foundations.JetTheory.BandMoments.Basic

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
variable {Γ Δ σ : Type}

theorem indepF_mono [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, NameSampleSpace → Γ α} {Y : ∀ α, NameSampleSpace → Δ α} (h : IndepF Z) (f : ∀ α, FunOf (Y α) (Z α)) : IndepF Y := by
  obtain ⟨g, I, d, k⟩ := h.exists_conj_dependsOn_disjoint_family
  have l := fun α => (h.1 α).funOf (f α)
  refine ⟨l, fun c => ?_⟩
  have := (indepF_of_disjoint (Z := fun α => variableMap₂ g (Y α)) (fun α => dependsOn_funOf (k α) (ShiftOrder.funOf_vmv_of_funOf (f α) g)) d).2 c
  exact (prob_renameVar g ((Loc.pi l).comp fun y => ∀ α, y α = c α)).symm.trans (this.trans (Finset.prod_congr rfl fun α _ => prob_renameVar g ((l α).comp (· = c α))))
theorem joint [Fintype σ] [DecidableEq σ] {Γ Θ : σ → Type} [∀ α, Fintype (Θ α)] {X : ∀ α, NameSampleSpace → Γ α} {Z : NameSampleSpace → Δ} (hX : IndepF X)
    (hZ : Indep (fun ω α => X α ω) Z) {V E₀ : ∀ α, NameSampleSpace → Θ α} (hV : ∀ α, FunOf (V α) (X α)) (h₀ : ∀ α, JetTheory.Unif (E₀ α)) :
    ∃ E : ∀ α, NameSampleSpace → Θ α, JetTheory.Unif (fun ω α => E α ω) ∧ Indep (fun ω α => E α ω) Z ∧
      ∀ α, pr (fun ω => E α ω ≠ V α ω) ≤ pr fun ω => E₀ α ω ≠ V α ω := by
  choose I hI using hX.1
  choose E₁ U d u _ e f using fun α => JetTheory.hat_fresh ((hX.1 α).funOf (hV α)) (h₀ α) (Vars.indep_const (h₀ α).1) (I α)
  obtain ⟨T, uT, iT⟩ := exists_indep (∀ α, OmI (U α)) (hZ.1.pair hZ.2.1)
  have uT' := (unif_pi_iff (E := fun α ω => T ω α)).1 uT
  have i₁ : ∀ α, Indep (X α) fun ω => T ω α := fun α => iT.symm.mono (fun _ _ e => congrFun (congrArg Prod.fst e) α) fun _ _ e => congrFun e α
  choose g g₁ g₂ using fun α => ShiftOrder.exists_conj (uniform_coordinateRestriction (U α)) (uT'.1 α) (indep_of_disjoint (hI α) (dependsOn_coordinateRestriction₃ _) (d α)).symm (i₁ α).symm
  have gV : ∀ α, variableMap₂ (g α) (V α) = V α := fun α => funext fun ω => hV α _ _ (congrFun (g₂ α) ω)
  have fo : ∀ α, FunOf (variableMap₂ (g α) (E₁ α)) (pair (X α) fun ω => T ω α) := fun α ω ω' k => f α _ _ (Prod.ext (Prod.ext rfl
    ((congrFun (gV α) ω).trans ((hV α _ _ (congrArg Prod.fst k)).trans (congrFun (gV α) ω').symm)))
    ((congrFun (g₁ α) ω).trans ((congrArg Prod.snd k).trans (congrFun (g₁ α) ω').symm)))
  refine ⟨fun α => variableMap₂ (g α) (E₁ α), unif_pi_iff.2 ⟨fun α => (u α).variableMap₃ _, indepF_mono ⟨fun α => (i₁ α).1.pair (i₁ α).2.1, fun c => ?_⟩ fo⟩,
    (iT.assoc hZ).1.mono (fun ω ω' k => funext fun α => fo α _ _ (Prod.ext (congrFun (congrArg Prod.snd k) α) (congrFun (congrArg Prod.fst k) α)))
      (funOf_refl _), fun α => le_trans (le_of_eq ?_) (e α)⟩
  · have := (ShiftOrder.indep_fst iT).symm.2.2 (fun α => (c α).1) fun α => (c α).2
    simp only [Prod.ext_iff, forall_and, (i₁ _).2.2, Finset.prod_mul_distrib]
    rw [← hX.2, ← uT'.2.2]
    exact (prob_congr₂ fun _ => and_congr funext_iff.symm funext_iff.symm).trans
      (this.trans (congrArg₂ _ (prob_congr₂ fun _ => funext_iff) (prob_congr₂ fun _ => funext_iff)))
  · rw [← prob_renameVar (g α) (Vars.loc₂ (u α).1 ((hX.1 α).funOf (hV α)) (· ≠ ·))]
    exact prob_congr₂ fun ω => by rw [← congrFun (gV α) ω]; rfl
theorem hats [Fintype σ] [DecidableEq σ] {β : σ → ℕ} [∀ α, NeZero (β α)] (m : ℕ) [NeZero m] {X : ∀ α, NameSampleSpace → ZMod (β α)} {Z : NameSampleSpace → Δ}
    (hX : JetTheory.Unif fun ω α => X α ω) (hZ : Indep (fun ω α => X α ω) Z) (hm : ∀ α, m ≤ β α) :
    ∃ E : σ → NameSampleSpace → ZMod m, JetTheory.Unif (fun ω α => E α ω) ∧ Indep (fun ω α => E α ω) Z ∧
      ∀ α, pr (fun ω => E α ω ≠ JetTheory.rs m (iv (X α)) ω) ≤ m / β α := by
  have u := unif_pi_iff.1 hX
  choose E₀ u₀ _ e using fun α => Vars.exists_res (hm α) (u.1 α) (Vars.indep_const (u.1 α).1)
  obtain ⟨E, a, b, c⟩ := joint u.2 hZ (V := fun α => JetTheory.rs m (iv (X α))) (fun α _ _ e => by simp only [JetTheory.rs, iv, e]) u₀
  exact ⟨E, a, b, fun α => (c α).trans (le_trans (le_of_eq (by simp [JetTheory.rs, iv])) (e α))⟩
theorem digits [Fintype σ] [DecidableEq σ] {β m k : σ → ℕ} [∀ α, NeZero (β α)] [∀ α, NeZero (m α)] [∀ α, NeZero (k α)] {X : ∀ α, NameSampleSpace → ZMod (β α)}
    {Z : NameSampleSpace → Δ} (hX : JetTheory.Unif fun ω α => X α ω) (hZ : Indep (fun ω α => X α ω) Z) (hk : ∀ α, β α / m α = k α) :
    ∃ E : ∀ α, NameSampleSpace → ZMod (m α) × ZMod (k α), JetTheory.Unif (fun ω α => E α ω) ∧ Indep (fun ω α => E α ω) Z ∧
      ∀ α, pr (fun ω => E α ω ≠ (((X α ω).val : ZMod _), (((X α ω).val / m α : ℕ) : ZMod _))) ≤ m α / β α := by
  have u := unif_pi_iff.1 hX
  choose E₀ K₀ u₀ _ e using fun α => Vars.exists_digits (hk α) (u.1 α) (Vars.indep_const (u.1 α).1)
  obtain ⟨E, a, b, c⟩ := joint u.2 hZ (V := fun α ω => (((X α ω).val : ZMod (m α)), (((X α ω).val / m α : ℕ) : ZMod (k α))))
    (fun α _ _ e => by simp only [e]) u₀
  refine ⟨E, a, b, fun α => (c α).trans (le_trans (Vars.prob_mono₄ fun ω => mt fun h => ?_) (e α))⟩
  have h : (X α ω).val = (E₀ α ω).val + m α * (K₀ α ω).val := by exact_mod_cast h
  rw [h, Nat.add_mul_div_left _ _ (NeZero.pos _), Nat.div_eq_of_lt (ZMod.val_lt _)]
  simp
theorem shear_on [Fintype Γ] {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} {I : Finset Name} (hE : JetTheory.Unif E) (h : Indep E Z) (dE : DependsOn E (I : Set Name))
    (dZ : DependsOn Z (I : Set Name)) (e : Δ → Γ ≃ Γ) : ∃ g : Ren, Renaming g.1 I ∧ variableMap₂ g E = (fun ω => e (Z ω) (E ω)) ∧ variableMap₂ g Z = Z := by
  have s := h.shear hE e
  obtain ⟨g, r, k⟩ := conj (dependsOn_pair' dE dZ) (Z' := pair (fun ω => e (Z ω) (E ω)) Z) (fun _ _ k => by simp only [pair, dE k, dZ k])
    (sameLaw_pair h s.2 (sameLaw_of_unif hE s.1) fun _ => rfl)
  exact ⟨g, r, funext fun ω => congrArg Prod.fst (congrFun k ω), funext fun ω => congrArg Prod.snd (congrFun k ω)⟩
theorem shift_on {β : ℕ} [NeZero β] {X : NameSampleSpace → ZMod β} {Z : NameSampleSpace → Δ} {I : Finset Name} (hX : JetTheory.Unif X) (h : Indep X Z)
    (dX : DependsOn X (I : Set Name)) (dZ : DependsOn Z (I : Set Name)) (κ : Δ → ℤ) {m : ℝ} (hm : ∀ ω, |(κ (Z ω) : ℝ)| ≤ m) :
    ∃ g : Ren, Renaming g.1 I ∧ variableMap₂ g X = (fun ω => X ω + κ (Z ω)) ∧ variableMap₂ g Z = Z ∧ pr (fun ω => variableMap₂ g (iv X) ω ≠ iv X ω + κ (Z ω)) ≤ m / β := by
  obtain ⟨g, r, a, b⟩ := shear_on hX h dX dZ fun z => Equiv.addRight (κ z : ZMod β)
  refine ⟨g, r, a, b, le_trans (le_of_eq (prob_congr₂ fun ω => ?_)) (JetTheory.prob_wrap_le hX (h.mono (funOf_refl _) (funOf_comp Z κ)) hm)⟩
  have : X (g.1.symm ω) = X ω + κ (Z ω) := congrFun a ω
  simp only [iv, sh, variableMap₂, Function.comp, this]
theorem fresh_names (σ : Type) [Fintype σ] (β : σ → ℕ) (I : Finset Name) :
    ∃ l : σ ↪ ℕ, (∀ α, nm (β α) (l α) ∉ I) ∧ Function.Injective fun α => nm (β α) (l α) :=
  ⟨⟨fun α => I.sup (·.2) + 1 + equivFin σ α, fun _ _ e => (equivFin σ).injective (Fin.ext (by simpa using e))⟩,
    fun α h => by have : I.sup (·.2) + 1 + equivFin σ α ≤ _ := Finset.le_sup (f := fun n : Name => n.2) h; omega,
    fun _ _ e => by simpa [nm] using congrArg Prod.snd e⟩
theorem unif_coords [Fintype σ] [DecidableEq σ] {β : σ → ℕ} [∀ α, NeZero (β α)] (h : ∀ α, 2 ≤ β α) {l : σ → ℕ}
    (i : Function.Injective fun α => nm (β α) (l α)) : JetTheory.Unif fun ω α => coord (β α) (l α) ω :=
  unif_pi_iff.2 ⟨fun α => Vars.unif_coord_one (h α) _, indepF_of_disjoint (fun _ => Vars.dependsOn_coord _ _) fun _ _ n => by simpa using i.ne n⟩
theorem loc_iv (β l : ℕ) : Loc (iv (coord β l)) := Loc.funOf ⟨_, Vars.dependsOn_coord β l⟩ fun _ _ e => by simp only [iv, e]
theorem parts_lemma121 (X Y Z : NameSampleSpace → Γ) : pr (fun ω => X ω ≠ Z ω) ≤ pr (fun ω => X ω ≠ Y ω) + pr fun ω => Y ω ≠ Z ω :=
  Vars.prob_le_add₃ fun _ a b => not_not.2 ((not_not.1 a).trans (not_not.1 b))
theorem parts_lemma122 (g : Ren) {X Y : NameSampleSpace → Γ} (a : Loc X) (b : Loc Y) : pr (fun ω => variableMap₂ g X ω ≠ variableMap₂ g Y ω) = pr fun ω => X ω ≠ Y ω :=
  prob_renameVar g (Vars.loc₂ a b (· ≠ ·))
theorem parts_lemma120 [Fintype σ] (P : σ → NameSampleSpace → Prop) : pr (fun ω => ∃ α, P α ω) ≤ ∑ α, pr (P α) := by
  simpa only [pr, Set.setOf_exists] using MeasureTheory.measureReal_iUnion_fintype_le (μ := UniformNameMeasure) fun α => {ω | P α ω}

variable {t : ℝ} {β : ℕ} {V : NameSampleSpace → ℤ}
theorem Adm.vmv (h : Adm t β V) (g : Ren) : Adm t β (variableMap₂ g V) :=
  ⟨h.1.variableMap₅ g, fun S => by rw [show pr (fun ω => JetTheory.variableMap₂ g V ω ∈ S) = _ from prob_renameVar g (h.1.comp (· ∈ S))]; exact h.2 S⟩
theorem Adm.conj (h : Adm t β V) : ∃ g : Ren, pr (fun ω => JetTheory.variableMap₂ g (iv (coord β 0)) ω ≠ V ω) ≤ t⁻¹ ^ 5 :=
  let ⟨_, a, b⟩ := exists_common₂ (loc_iv β 0) h.1
  (conj_near a b h.2).imp fun _ => And.right
theorem adm_of_near [NeZero β] (h2 : 2 ≤ β) {X : NameSampleSpace → ZMod β} (hX : JetTheory.Unif X) (l : Loc V) (h : pr (fun ω => iv X ω ≠ V ω) ≤ t⁻¹ ^ 5) :
    Adm t β V := ⟨l, fun S => by
  have := Vars.prob_le_add_prob_ne (iv X) V (· ∈ S)
  have e := (prob_comp_of_uniform hX fun x => (x.val : ℤ) ∈ S).trans (prob_comp_of_uniform (Vars.unif_coord_one h2 0) fun x => (x.val : ℤ) ∈ S).symm
  simp only [iv] at *
  linarith⟩
theorem Adm.hat (h : Adm t β V) (h2 : 2 ≤ β) (m : ℕ) [NeZero m] (hm : m ≤ β) :
    ∃ E : NameSampleSpace → ZMod m, JetTheory.Unif E ∧ pr (fun ω => E ω ≠ JetTheory.rs m V ω) ≤ m / β + t⁻¹ ^ 5 := by
  have : NeZero β := ⟨by omega⟩
  obtain ⟨g, k⟩ := h.conj
  have u := (Vars.unif_coord_one h2 0).variableMap₃ g
  obtain ⟨E, a, -, b⟩ := Vars.exists_res hm u (Vars.indep_const u.1)
  refine ⟨E, a, (parts_lemma121 _ _ _).trans (add_le_add b (le_trans (Vars.prob_mono₄ fun ω => mt fun e => ?_) k))⟩
  simp only [JetTheory.rs, ← e, iv, JetTheory.variableMap₂, Function.comp, Int.cast_natCast]

end JetModuleSystems.U
