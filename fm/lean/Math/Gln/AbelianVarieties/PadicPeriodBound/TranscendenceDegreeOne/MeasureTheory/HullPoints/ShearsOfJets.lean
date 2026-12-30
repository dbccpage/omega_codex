import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.JetsAtOnePlace

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc variableMap₂ FunOf Indep)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {c : Rc A 𝕂 k ℛ 𝒞}
open JetTheory.FiniteVariables U Rc
namespace To
section
open MvPolynomial
variable {V : Type}
theorem coeff_translate₂ (s : V → ℤ) (g : MvPolynomial V ℤ) (α) : (aeval (fun u => X u + (s u : MvPolynomial V ℤ)) g).coeff α = eval s (hd α g) := by
  rw [hd, ← coeff_map]; congr 1
  induction g using MvPolynomial.induction_on <;> simp_all [add_comm]
theorem translate_comp_translate₂ (s s' : V → ℤ) (g : MvPolynomial V ℤ) : aeval (fun u => X u + (s u : MvPolynomial V ℤ)) (aeval (fun u => X u + (s' u : MvPolynomial V ℤ)) g) =
    aeval (fun u => X u + ((s + s') u : MvPolynomial V ℤ)) g := by
  induction g using MvPolynomial.induction_on <;> simp_all [add_assoc]
end
variable {v : Win c.F} {σ σ' : Type} [Fintype σ] [Fintype σ'] {ι μ : ExponentialSizeIndexSets c.b} {D : σ → ℕ} {D' : σ' → ℕ} {X W : IntegerVariableFamily ι σ} {X' : IntegerVariableFamily ι σ'} (I : c.WindowInRange v)
include I
theorem residuePoint_sum_elim {E : Hwq v ι (σ ⊕ σ')} (u : JetFamilyCondition E) : jetPointAtPlace (Sum.elim D D') E = jetPointAtPlace D (fun j s α => E j s (.inl α)) ⊞₂ jetPointAtPlace D' fun j s α => E j s (.inr α) := by
  rw [residuePoint_eq_box_split I (·.isLeft), residuePoint_eq_comp_embedding I u .inl (by rintro (a | a) <;> simp), residuePoint_eq_comp_embedding I u .inr (by rintro (a | a) <;> simp)]
  exact congrArg₂ _ (congrArg (jetPointAtPlace · _) (funext fun _ => by simp)) (congrArg (jetPointAtPlace · _) (funext fun _ => by simp))
theorem integerPoint_box_shear (h : IntegerFamilyCondition v X) (h' : IntegerFamilyCondition v X') (hW : IntegerFamilyCondition v W) (l : ∀ α, Sum.elim D D' α ≤ 2 * k) (i : ∀ᶠ a in ae ι, Indep (fun ω α => X' a.1 a.2 α ω) fun ω α => X a.1 a.2 α ω)
    (t : ∀ j, ι.ι j → Matrix σ σ' (ZMod (pw v (2 * k) j))) (e : ∀ᶠ a in ae ι, ∀ α, (∀ γ, t a.1 a.2 α γ ≠ 0 → D α ≤ D' γ) ∧
      (D α ≠ 0 → ∀ ω, (W a.1 a.2 α ω : ZMod (pw v (2 * k) a.1)) = X a.1 a.2 α ω + ∑ γ, t a.1 a.2 α γ * X' a.1 a.2 γ ω)) :
    zp v D W ⊞₂ zp v D' X' = zp v D X ⊞₂ zp v D' X' := by
  obtain ⟨E', w', i⟩ := h'.exists_residue_family_indep I (Z := fun j s ω α => X j s α ω) i
  obtain ⟨E, w, i⟩ := h.exists_residue_family_indep I (Z := tup E') (i.mono fun _ i => i.symm)
  obtain ⟨E₁, w₁⟩ := hW.wh I
  let G : Hwq v ι (σ ⊕ σ') := fun j s => Sum.elim (E j s) (E' j s)
  let F : Hwq v ι (σ ⊕ σ') := fun j s => Sum.elim (fun α ω => E j s α ω + ∑ γ, t j s α γ * E' j s γ ω) (E' j s)
  have g : JetFamilyCondition G := by
    filter_upwards [w.1, w'.1, i] with a u u' i
    rw [show G a.1 a.2 = fun α ω => (Equiv.sumArrowEquivProdArrow _ _ _).symm (JetTheory.pair (tup E a.1 a.2) (tup E' a.1 a.2) ω) α from funext fun α => by cases α <;> rfl]
    exact U.unif_inst (JetTheory.FiniteVariables.unif_equiv (JetTheory.unif_pair_iff.2 ⟨u, u', i⟩) (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  have f : ∀ᶠ a in ae ι, U.JointlyUniform (F a.1 a.2) ∧ zl (Sum.elim D D') F a.1 a.2 = zl (Sum.elim D D') G a.1 a.2 := by
    filter_upwards [g, e, p7 I] with a g e p
    have := (depthJetSum_laws (a := c.a₀ a.1) (b := c.sc 4 a.1) (c.𝒮 _ p).1).tri (Sum.elim D D') _ (Sum.elim 1 0) 1 (fromBlocks 0 (t a.1 a.2) 0 0) g l (by
      rintro (α | α) (γ | γ) n
      exacts [(n rfl).elim, ⟨one_pos, .inl ((e α).1 γ n)⟩, (n rfl).elim, (n rfl).elim])
    have q : F a.1 a.2 = fun α ω => ((1 : σ ⊕ σ' → (ZMod (pw v (2 * k) a.1))ˣ) α : ZMod _) * G a.1 a.2 α ω + ∑ γ, fromBlocks 0 (t a.1 a.2) 0 0 α γ * G a.1 a.2 γ ω :=
      funext₂ fun α ω => by cases α <;> simp [F, G]
    rw [← q] at this
    have u : U.JointlyUniform (F a.1 a.2) := by rw [q]; exact this.1
    exact ⟨u, by rw [zl, zl, scaledJetSum_eq_smul_comb p u, scaledJetSum_eq_smul_comb p g]; exact congrArg _ this.2⟩
  have u : JetFamilyCondition F := f.mono fun _ f => f.1
  have u₁ : JetFamilyCondition fun j s α => F j s (.inl α) := u.mono fun _ u => u.sub Sum.inl_injective
  have o : ∀ α, D α ≠ 0 → α ∈ Set.range (Function.Embedding.subtype (D · ≠ 0)) := fun α n => ⟨⟨α, n⟩, rfl⟩
  rw [integerPoint_eq_residuePoint I h w, integerPoint_eq_residuePoint I h' w', integerPoint_eq_residuePoint I hW w₁, residuePoint_eq_comp_embedding I w₁.1 _ o, residuePoint_eq_of_same_integer_family I (w₁.sub (Function.Embedding.subtype (D · ≠ 0)).injective)
    (E' := fun j s α => F j s (.inl α.1)) ⟨u₁.mono fun _ u => u.sub (e := fun α : {α // D α ≠ 0} => α.1) Subtype.val_injective, fun α => (w.2 α.1).two (Sml.pi c.tendsto_logScale_atTop₃ w'.2)
      (fun j s x y => x + ∑ γ, t j s α.1 γ * y γ) (e.mono fun a e ω => by
        simp only [F, Sum.elim_inl, Function.Embedding.coe_subtype, (e α.1).2 α.2 ω, mul_sub, Finset.sum_sub_distrib]; ring)⟩]
  exact (congrArg (· ⊞₂ _) (residuePoint_eq_comp_embedding I u₁ _ o).symm).trans ((residuePoint_sum_elim I u).symm.trans ((jetPointAtPlace_eq_of_eventually_eq I (f.mono fun _ f _ => f.2)).trans (residuePoint_sum_elim I g)))
theorem integerPoint_copy_of_nearlyEq {Y : IntegerVariableFamily (ι.mul μ) σ} (h : IntegerFamilyCondition v X) (h' : IntegerFamilyCondition v Y) (g : RenamingFamily μ) (l : EqModPowUpToSmallEntropy v (ι := ι.mul μ) (fun j s α => variableMap₂ (g j s.2) (X j s.1 α)) Y) :
    (c.pl v).S.cp g (zp v D X) = zp v D Y := by
  obtain ⟨E, w⟩ := h.wh I
  have u := (ae_mul (κ := μ)).eventually w.1
  rw [integerPoint_eq_residuePoint I h w, integerPoint_eq_residuePoint (ι := ι.mul μ) I h' (E := fun j s α => variableMap₂ (g j s.2) (E j s.1 α)) (jetCondition_of_near (ι := ι.mul μ) (V := fun j s α => variableMap₂ (g j s.2) (X j s.1 α)) ⟨u.mono fun _ u => u.variableMap₃ _, fun α ε e =>
    ((ae_mul (κ := μ)).eventually (w.2 α ε e)).mono fun a h => ⟨h.1.variableMap₅ (g a.1 a.2.2), (entropy_renaming_eq h.1 (g a.1 a.2.2)).trans_le h.2⟩⟩ l)]
  exact (Sys.partition_copy _ _ _ (tight_jetPoint_at_place I)).trans (par_ae _ (tight_renaming_smul (κ := ι.mul μ) (tight_jetPoint_at_place I) (fun j s => g j s.2) fun _ s => s.1) (tight_jetPoint_at_place I)
    ((u.and (p7 I)).mono fun _ u => renaming_smul_scaledJetSum u.2 u.1 _))
variable {V : Type} [Fintype V] {G : Nam V σ}
theorem hq (h : c.Gd G) (s : IntegerPointFamily V ι) : IntegerFamilyCondition v fun j r => taylorCoeffAt₂ (k := k) (G j) (s j r) := ae_all (((h.1 v I).hat I).mono fun _ a _ => a _)
theorem nq {G G' : ∀ j, ι.ι j → NameSampleSpace → σ → PolynomialsIn V} (h : ∀ ε > (0 : ℝ), ∀ᶠ j in c.UU, ∀ r, Loc (G j r) ∧ Loc (G' j r) ∧ JetTheory.pr (fun ω => G j r ω ≠ G' j r ω) ≤ ε) (s : IntegerPointFamily V ι) :
    EqModPowUpToSmallEntropy v (fun j r => taylorCoeffAt₂ (k := k) (G j r) (s j r)) fun j r => taylorCoeffAt₂ (G' j r) (s j r) := nearlyEq_of_prob_ne_small I fun α ε e => ae_all ((h ε e).mono fun j h r =>
  have f := fun G : NameSampleSpace → σ → PolynomialsIn V => funOf_comp G fun G => MvPolynomial.eval (s j r) (hd (mon α.2) (G α.1))
  ⟨(h r).1.funOf (f _), (h r).2.1.funOf (f _), (JetTheory.Vars.prob_mono₄ fun _ => mt fun e => by simp only [taylorCoeffAt₂, e]).trans (h r).2.2⟩)
theorem copies_twisted_eq_jets_shifted {𝒯 : HullAuxiliaryType V} {a : BoxSides c.b V} {δ} (h : c.Gd G) (t : c.Sft 𝒯 G) (q : SideCondition a) (s : IntegerPointFamily V ι) :
    (c.pl v).S.cp (ν := a.ix) (fun j x => 𝒯 j (x ·)) (zp v δ fun j r => taylorCoeffAt₂ (k := k) (G j) (s j r)) =
      zp v δ (ι := ι.mul a.ix) fun j r => taylorCoeffAt₂ (G j) fun u => s j r.1 u + (r.2 u : ℕ) := by
  have e : ∀ j (r : (ι.mul a.ix).ι j), taylorCoeffAt₂ (k := k) (G j) (fun u => s j r.1 u + (r.2 u : ℕ)) = taylorCoeffAt₂ (shiftName (fun _ => (r.2 ·)) G j) (s j r.1) := fun j r => funext₂ fun y ω => by
    simpa only [taylorCoeffAt₂, shiftName, ← coeff_translate₂, Int.cast_natCast, Pi.add_def] using
      congrArg (·.coeff (mon y.2)) (translate_comp_translate₂ (s j r.1) (fun u => (r.2 u : ℕ)) (G j ω y.1)).symm
  refine integerPoint_copy_of_nearlyEq I (hq I h s) (hq I h _) _ ?_
  simp only [e]
  refine nq I (ι := ι.mul a.ix) (G := fun j r => variableMap₂ (𝒯 j (r.2 ·)) (G j)) (G' := fun j r => shiftName (fun _ => (r.2 ·)) G j) (fun ε e => ?_) fun j r => s j r.1
  by_contra n
  obtain ⟨r, n⟩ := (@Filter.skolem _ _ (ι.mul a.ix).ne _ _).1 ((Ultrafilter.eventually_not.2 n).mono fun _ => not_forall.1)
  obtain ⟨_, a, b⟩ := (n.and (t (fun j u => (r j).2 u) (q.mono fun j q u => ((r j).2 u).2.le.trans (q u)) ε e)).exists
  exact a b
end To

end TranscendenceDegreeOne.E
