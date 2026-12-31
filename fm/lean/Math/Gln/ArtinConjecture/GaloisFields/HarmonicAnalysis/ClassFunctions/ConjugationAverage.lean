import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClassFunctionL1Bound
open ArtinGalois.AW ArtinGalois.BalanceStatements

theorem integrable_of_continuous_compact_group {H : Type} [TopologicalSpace H] [T2Space H] [CompactSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {μ : Measure H} [IsFiniteMeasure μ] {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : H → E} (h : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (h.continuousOn.integrableOn_compact isCompact_univ)

def avg {H : Type} [Group H] [MeasurableSpace H] (μ : Measure H) (f : H → ℂ) : H → ℂ :=
  fun g => ∫ a, f (a⁻¹ * g * a) ∂μ

theorem avg_class {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul H] (μ : Measure H)
    [μ.IsMulLeftInvariant] (f : H → ℂ) : IsClass (avg μ f) := by
  intro b g
  unfold avg
  conv_lhs => rw [← integral_mul_left_eq_self (fun a => f (a⁻¹ * (b * g * b⁻¹) * a)) b]
  congr 1
  funext a
  congr 1
  group

theorem avg_of_class {H : Type} [Group H] [MeasurableSpace H] (μ : Measure H) [IsProbabilityMeasure μ]
    {f : H → ℂ} (h : IsClass f) : avg μ f = f := by
  funext g
  have e : ∀ a : H, f (a⁻¹ * g * a) = f g := fun a => by simpa using h a⁻¹ g
  simp [avg, e]

variable {n : ℕ} {sp : Prop}

theorem ent_cont (a b : Fin (2 * n + 1)) : Continuous fun g : grp n sp => g.val.val a b := by
  have h1 : Continuous fun g : grp n sp => g.val.val := continuous_subtype_val.comp' continuous_subtype_val
  exact h1.matrix_elem a b

theorem deg_step {j : ℕ} {f : grp n sp → ℂ} (hf : f ∈ Deg n sp j) (a b : Fin (2 * n + 1)) :
    (fun g => f g * g.val.val a b) ∈ Deg n sp (j + 1) ∧ (fun g => f g * conj (g.val.val a b)) ∈ Deg n sp (j + 1) :=
  ⟨Submodule.mem_sup_right (Submodule.subset_span ⟨f, hf, a, b, Or.inl rfl⟩),
    Submodule.mem_sup_right (Submodule.subset_span ⟨f, hf, a, b, Or.inr rfl⟩)⟩

theorem deg_mono : Monotone (Deg n sp) := monotone_nat_of_le_succ fun _ => le_sup_left

theorem deg_const (j : ℕ) (z : ℂ) : (fun _ => z) ∈ Deg n sp j := by
  apply deg_mono (Nat.zero_le j)
  simp only [Deg, Submodule.mem_span_singleton]
  exact ⟨z, by funext g; simp⟩

theorem deg_induction {Q : ℕ → (grp n sp → ℂ) → Prop} (h1 : Q 0 1) (hz : ∀ j, Q j 0)
    (hadd : ∀ j f f', Q j f → Q j f' → Q j (f + f')) (hsmul : ∀ j (z : ℂ) f, Q j f → Q j (z • f))
    (hup : ∀ j f, Q j f → Q (j + 1) f)
    (hstep : ∀ j f a b, Q j f → Q (j + 1) (fun g => f g * g.val.val a b) ∧
      Q (j + 1) (fun g => f g * conj (g.val.val a b))) : ∀ j, ∀ f ∈ Deg n sp j, Q j f := by
  intro j
  induction j with
  | zero =>
    intro f hf
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hf
    exact hsmul _ _ _ h1
  | succ j ih =>
    intro f hf
    obtain ⟨f₁, h₁, f₂, h₂, rfl⟩ := Submodule.mem_sup.mp hf
    refine hadd _ _ _ (hup _ _ (ih _ h₁)) ?_
    clear hf
    induction h₂ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, a, b, rfl | rfl⟩ := hx
      · exact (hstep j u a b (ih _ hu)).1
      · exact (hstep j u a b (ih _ hu)).2
    | zero => exact hz _
    | add x y _ _ hx hy => exact hadd _ _ _ hx hy
    | smul z x _ hx => exact hsmul _ _ _ hx

theorem deg_cont {j : ℕ} {f : grp n sp → ℂ} (hf : f ∈ Deg n sp j) : Continuous f :=
  deg_induction (Q := fun _ f => Continuous f) continuous_const (fun _ => continuous_const)
    (fun _ _ _ h h' => h.add h') (fun _ z _ h => h.const_smul z) (fun _ _ h => h)
    (fun _ _ a b h => ⟨h.mul (ent_cont a b), h.mul (Complex.continuous_conj.comp (ent_cont a b))⟩) j f hf

theorem deg_mul {j j' : ℕ} {f f' : grp n sp → ℂ} (hf : f ∈ Deg n sp j) (hf' : f' ∈ Deg n sp j') :
    f * f' ∈ Deg n sp (j + j') := by
  refine deg_induction (Q := fun j' f' => f * f' ∈ Deg n sp (j + j')) ?_ ?_ ?_ ?_ ?_ ?_ j' f' hf'
  · simpa using hf
  · intro k; simp
  · intro k u u' h h'; rw [mul_add]; exact add_mem h h'
  · intro k z u h; rw [mul_smul_comm]; exact Submodule.smul_mem _ z h
  · intro k u h; exact deg_mono (Nat.le_succ _) h
  · intro k u a b h
    have e₁ : (f * fun g => u g * g.val.val a b) = fun g => (f * u) g * g.val.val a b := by
      funext g; simp [mul_assoc]
    have e₂ : (f * fun g => u g * conj (g.val.val a b)) = fun g => (f * u) g * conj (g.val.val a b) := by
      funext g; simp [mul_assoc]
    rw [e₁, e₂]
    exact deg_step h a b

theorem deg_star {j : ℕ} {f : grp n sp → ℂ} (hf : f ∈ Deg n sp j) : star f ∈ Deg n sp j := by
  refine deg_induction (Q := fun j f => star f ∈ Deg n sp j) ?_ ?_ ?_ ?_ ?_ ?_ j f hf
  · rw [star_one]; exact deg_const 0 1
  · intro k; simp
  · intro k u u' h h'; rw [star_add]; exact add_mem h h'
  · intro k z u h; rw [star_smul]; exact Submodule.smul_mem _ _ h
  · intro k u h; exact deg_mono (Nat.le_succ _) h
  · intro k u a b h
    have e₁ : star (fun g : grp n sp => u g * g.val.val a b) = fun g => star u g * conj (g.val.val a b) := by
      funext g; simp [mul_comm]
    have e₂ : star (fun g : grp n sp => u g * conj (g.val.val a b)) = fun g => star u g * g.val.val a b := by
      funext g; simp [mul_comm]
    rw [e₁, e₂]
    exact ⟨(deg_step h a b).2, (deg_step h a b).1⟩

def D2 (n : ℕ) (sp : Prop) (j : ℕ) : Submodule ℂ (grp n sp × grp n sp → grp n sp → ℂ) := Submodule.span ℂ
  {F | ∃ c : grp n sp × grp n sp → ℂ, Continuous c ∧ ∃ m ∈ Deg n sp j, F = fun ab g => c ab * m g}

def twoSidedTranslate₂ (f : grp n sp → ℂ) : grp n sp × grp n sp → grp n sp → ℂ := fun ab g => f (ab.1 * g * ab.2)

set_option maxHeartbeats 800000 in
theorem deg_trans {j : ℕ} {f : grp n sp → ℂ} (hf : f ∈ Deg n sp j) : twoSidedTranslate₂ f ∈ D2 n sp j := by
  refine deg_induction (Q := fun j f => twoSidedTranslate₂ f ∈ D2 n sp j) ?_ ?_ ?_ ?_ ?_ ?_ j f hf
  · exact Submodule.subset_span ⟨fun _ => 1, continuous_const, fun _ => 1, deg_const 0 1,
      by funext ab g; simp [twoSidedTranslate₂]⟩
  · intro k; exact zero_mem _
  · intro k u u' h h'; exact add_mem h h'
  · intro k z u h; exact Submodule.smul_mem _ z h
  · intro k u h
    refine Submodule.span_mono ?_ h
    rintro F ⟨c, hc, m, hm, rfl⟩
    exact ⟨c, hc, m, deg_mono (Nat.le_succ _) hm, rfl⟩
  · intro k u a b h
    have key : ∀ (A : grp n sp × grp n sp → ℂ), Continuous A → ∀ (e : grp n sp → ℂ),
        (∀ m ∈ Deg n sp k, (fun g => m g * e g) ∈ Deg n sp (k + 1)) →
        (twoSidedTranslate₂ u * fun ab g => A ab * e g) ∈ D2 n sp (k + 1) := by
      intro A hA e he
      generalize twoSidedTranslate₂ u = F at h ⊢
      induction h using Submodule.span_induction with
      | mem F hF =>
        obtain ⟨c, hc, m, hm, rfl⟩ := hF
        exact Submodule.subset_span ⟨fun ab => c ab * A ab, hc.mul hA, _, he m hm,
          by funext ab g; simp only [Pi.mul_apply]; ring⟩
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | smul z x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ z hx
    constructor
    · have e : twoSidedTranslate₂ (fun g => u g * g.val.val a b) = ∑ y, ∑ x,
          twoSidedTranslate₂ u * fun ab g => (ab.1.val.val a x * ab.2.val.val y b) * g.val.val x y := by
        funext ab g
        simp only [twoSidedTranslate₂, Finset.sum_apply, Pi.mul_apply, Subgroup.coe_mul, Submonoid.coe_mul, Matrix.mul_apply,
          Finset.sum_mul, Finset.mul_sum]
        congr 1; funext y; congr 1; funext x; ring
      rw [e]
      exact sum_mem fun y _ => sum_mem fun x _ => key _
        (((ent_cont a x).comp continuous_fst).mul ((ent_cont y b).comp continuous_snd)) _
        fun m hm => (deg_step hm x y).1
    · have e : twoSidedTranslate₂ (fun g => u g * conj (g.val.val a b)) = ∑ y, ∑ x,
          twoSidedTranslate₂ u *
            fun ab g => (conj (ab.1.val.val a x) * conj (ab.2.val.val y b)) * conj (g.val.val x y) := by
        funext ab g
        simp only [twoSidedTranslate₂, Finset.sum_apply, Pi.mul_apply, Subgroup.coe_mul, Submonoid.coe_mul, Matrix.mul_apply,
          map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        congr 1; funext y; congr 1; funext x; ring
      rw [e]
      exact sum_mem fun y _ => sum_mem fun x _ => key _
        ((Complex.continuous_conj.comp ((ent_cont a x).comp continuous_fst)).mul
          (Complex.continuous_conj.comp ((ent_cont y b).comp continuous_snd))) _
        fun m hm => (deg_step hm x y).2

theorem deg_translate {j : ℕ} {f : grp n sp → ℂ} (hf : f ∈ Deg n sp j) (a b : grp n sp) :
    (fun g => f (a * g * b)) ∈ Deg n sp j := by
  have key : ∀ F ∈ D2 n sp j, F (a, b) ∈ Deg n sp j := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF => obtain ⟨c, _, m, hm, rfl⟩ := hF; exact Submodule.smul_mem _ (c (a, b)) hm
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul z x _ hx => exact Submodule.smul_mem _ z hx
  exact key _ (deg_trans hf)

theorem inv_ent (g : grp n sp) (a b : Fin (2 * n + 1)) : (g⁻¹).val.val a b = conj (g.val.val b a) := by
  rfl

theorem deg_inv {j : ℕ} {f : grp n sp → ℂ} (hf : f ∈ Deg n sp j) : (fun g => f g⁻¹) ∈ Deg n sp j := by
  refine deg_induction (Q := fun j f => (fun g => f g⁻¹) ∈ Deg n sp j) ?_ ?_ ?_ ?_ ?_ ?_ j f hf
  · exact deg_const 0 1
  · intro k; exact zero_mem _
  · intro k u u' h h'; exact add_mem h h'
  · intro k z u h; exact Submodule.smul_mem _ _ h
  · intro k u h; exact deg_mono (Nat.le_succ _) h
  · intro k u a b h
    simp only [inv_ent, Complex.conj_conj]
    exact ⟨(deg_step h b a).2, (deg_step h b a).1⟩

theorem deg_avg [CompactSpace (grp n sp)] [BorelSpace (grp n sp)] [IsTopologicalGroup (grp n sp)]
    (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] {j : ℕ} {f : grp n sp → ℂ} (hf : f ∈ Deg n sp j) :
    avg μ f ∈ Deg n sp j := by
  have key : ∀ F ∈ D2 n sp j, (∀ g, Continuous fun a => F (a⁻¹, a) g) ∧
      (fun g => ∫ a, F (a⁻¹, a) g ∂μ) ∈ Deg n sp j := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨c, hc, m, hm, rfl⟩ := hF
      refine ⟨fun g => (hc.comp (continuous_inv.prodMk continuous_id)).mul continuous_const, ?_⟩
      have e : (fun g => ∫ a, c (a⁻¹, a) * m g ∂μ) = (∫ a, c (a⁻¹, a) ∂μ) • m := by
        funext g; simp [integral_mul_const]
      rw [e]; exact Submodule.smul_mem _ _ hm
    | zero => exact ⟨fun g => continuous_const, by simp only [Pi.zero_apply, integral_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      refine ⟨fun g => (hx.1 g).add (hy.1 g), ?_⟩
      have e : (fun g => ∫ a, (x + y) (a⁻¹, a) g ∂μ) =
          (fun g => ∫ a, x (a⁻¹, a) g ∂μ) + fun g => ∫ a, y (a⁻¹, a) g ∂μ := by
        funext g; exact integral_add (integrable_of_continuous_compact_group (hx.1 g)) (integrable_of_continuous_compact_group (hy.1 g))
      rw [e]; exact add_mem hx.2 hy.2
    | smul z x _ hx =>
      refine ⟨fun g => (hx.1 g).const_smul z, ?_⟩
      have e : (fun g => ∫ a, (z • x) (a⁻¹, a) g ∂μ) = z • fun g => ∫ a, x (a⁻¹, a) g ∂μ := by
        funext g; exact integral_const_mul z _
      rw [e]; exact Submodule.smul_mem _ _ hx.2
  exact (key _ (deg_trans hf)).2

abbrev Var (n : ℕ) := Fin (2 * n + 1) × Fin (2 * n + 1) × Bool
def var (k : Var n) : grp n sp → ℂ :=
  fun g => if k.2.2 then conj (g.val.val k.1 k.2.1) else g.val.val k.1 k.2.1
def variableMonomial₂ (j : ℕ) (e : Var n → Fin (j + 1)) : grp n sp → ℂ := ∏ k, var k ^ (e k).val

theorem deg_le_span : ∀ j, ∀ f ∈ Deg n sp j, f ∈ Submodule.span ℂ (Set.range (variableMonomial₂ (sp := sp) j)) := by
  refine deg_induction ?_ ?_ ?_ ?_ ?_ ?_
  · exact Submodule.subset_span ⟨fun _ => 0, by simp [variableMonomial₂]⟩
  · intro k; exact zero_mem _
  · intro k u u' h h'; exact add_mem h h'
  · intro k z u h; exact Submodule.smul_mem _ _ h
  · intro k u h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨e, rfl⟩
    exact ⟨fun x => (e x).castSucc, by simp [variableMonomial₂]⟩
  · intro k u a b h
    have key : ∀ v : Var n, u * var v ∈ Submodule.span ℂ (Set.range (variableMonomial₂ (n := n) (sp := sp) (k + 1))) := by
      intro v
      induction h using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨e, rfl⟩ := hx
        refine Submodule.subset_span ⟨fun x => ⟨(e x).val + if x = v then 1 else 0,
          by have := (e x).isLt; split <;> omega⟩, ?_⟩
        have e1 : ∀ x : Var n, var (n := n) (sp := sp) x ^ (if x = v then 1 else 0) = if x = v then var x else 1 :=
          fun x => by split_ifs <;> simp
        simp only [variableMonomial₂, pow_add, Finset.prod_mul_distrib, e1, Finset.prod_ite_eq', Finset.mem_univ, if_true]
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | smul z x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
    exact ⟨key (a, b, false), key (a, b, true)⟩

theorem deg_graded {V : Type} [Fintype V] (q : V → ℕ) (spl : V → Prop) (n : ℕ) (nq : ℕ → ℕ) (hq : ∀ v, 2 ≤ q v)
    (hnq : ∀ x, (Finset.univ.filter fun v => q v ≤ x).card ≤ nq x) :
    Graded (G := fun v => grp n (spl v)) q (fun v => Deg n (spl v)) (Fintype.card (Var n)) nq where
  two := hq
  cardFilterLe := hnq
  cont := fun _ _ _ h => deg_cont h
  zero := fun _ => rfl
  mono := fun _ => deg_mono
  mul := fun _ _ _ _ h _ h' => deg_mul h h'
  cj := fun _ _ _ h => deg_star h
  inv := fun _ _ _ h => ⟨fun a b => deg_translate h a b, deg_inv h⟩
  dim := fun v j => by
    have hle : Deg n (spl v) j ≤ Submodule.span ℂ (Set.range (variableMonomial₂ j)) := fun f hf => deg_le_span j f hf
    haveI : Module.Finite ℂ (Submodule.span ℂ (Set.range (variableMonomial₂ (n := n) (sp := spl v) j))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
    refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans ?_)
    rw [Fintype.card_fun, Fintype.card_fin, Nat.add_comm 1 j]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos

end ArtinGaloisProofs.ClassFunctionL1Bound
