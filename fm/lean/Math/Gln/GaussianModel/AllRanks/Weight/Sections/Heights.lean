import Gln.GaussianModel.AllRanks.Weight.Sections.Products
import Gln.GaussianModel.MaassForms.Curve.Slopes
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02
import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Sections

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Maass.Curve Ω G P} {v : C.Var}
  {A B M N X Y Z : Ω.Sub Unit} {R S T : Set Site} {g : ℕ → Equiv.Perm Site} {n k : ℕ} {w : ℝ}

namespace Sections

theorem unit_pos (t : B ≠ ⊤) : 0 < 1 - rk B := by simpa using rk_strictMono t.lt_top

theorem bundle_of_const (c : v.const X) : v.Subbundle₃ X := (v.const_iff.1 c).1

theorem ht_const (c : v.const X) : v.ht X = 0 := (v.const_iff.1 c).2

theorem bdl_join_of_bdl (b : v.Subbundle₃ B) : v.Subbundle₃ (join g B n) := Class.finsetSup _ fun _ _ => by simpa

theorem mem_join {F : SubField Ω} (c : F X) : F (join g X n) := Class.finsetSup _ fun _ _ => by simpa
theorem mem_meet {F : SubField Ω} (c : F X) : F (meet g X n) := Class.finsetInf _ fun _ _ => by simpa
theorem mem_words {F : SubField Ω} (c : F X) : F (words g X n k) := Class.atLeast _ fun _ _ => by simpa

theorem ht_inf_const (a : v.Subbundle₃ A) (c : v.const X) : v.ht (A ⊓ X) ≤ v.ht A := by
  linarith [v.ht_sup_inf a (bundle_of_const c), ht_const c, v.ht_nonneg (Class.sup _ a (bundle_of_const c))]

theorem ht_sup_const (a : v.Subbundle₃ A) (c : v.const X) : v.ht (A ⊔ X) ≤ v.ht A := by
  linarith [v.ht_sup_inf a (bundle_of_const c), ht_const c, v.ht_nonneg (Class.inf _ a (bundle_of_const c))]

theorem degree_le (b : v.Subbundle₃ B) (x : v.const X) (y : v.const Y) (z : v.const Z) (l : Z ≤ B) (h : Y ≤ X ⊔ Z) : v.ht (B ⊓ Y) ≤ v.ht (B ⊓ X) := by
  have := RankLattice.isModular (α := Ω.Sub Unit)
  have u := Class.inf _ b (bundle_of_const x)
  have e := (ht_inf_const (Class.sup _ u (bundle_of_const z)) y).trans (ht_sup_const u z)
  rwa [inf_sup_assoc_of_le _ l, inf_assoc, inf_eq_right.2 h] at e

theorem degree_mono (b : v.Subbundle₃ B) (x : v.const X) (y : v.const Y) (h : Y ≤ X) : v.ht (B ⊓ Y) ≤ v.ht (B ⊓ X) :=
  degree_le b x y (Class.bot _) bot_le (by simpa)

end Sections

variable [IsRich Ω]

theorem Sections.ht_of_indep (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) (i : Indep A B) :
    v.ht (A ⊔ B) = (1 - rk B) * v.ht A + (1 - rk A) * v.ht B ∧ v.ht (A ⊓ B) = rk B * v.ht A + rk A * v.ht B := by
  obtain ⟨L, _, _, Q, _, _, ⟨s⟩⟩ := v.exists_small
  obtain ⟨A, rfl⟩ : ∃ X, s.ext.emb X = A := by simpa [← s.range_eq] using v.mem_field_of_bdl a
  obtain ⟨B, rfl⟩ : ∃ X, s.ext.emb X = B := by simpa [← s.range_eq] using v.mem_field_of_bdl b
  have j : Indep A B := i.imp fun _ h => ⟨(SitedFieldEmbedding.on_iff _).1 h.1, (SitedFieldEmbedding.on_iff _).1 h.2⟩
  rw [s.bdl_iff] at a b
  simpa [← s.ht_eq] using And.intro (j.ht_sup a b) (j.ht_inf a b)

theorem ht_sup_of_indep (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) (i : Indep A B) : v.ht (A ⊔ B) = (1 - rk B) * v.ht A + (1 - rk A) * v.ht B := (ht_of_indep a b i).1

theorem ht_inf_of_indep (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) (i : Indep A B) : v.ht (A ⊓ B) = rk B * v.ht A + rk A * v.ht B := (ht_of_indep a b i).2

namespace Sections

theorem ht_join (b : v.Subbundle₃ B) (t : B ≠ ⊤) (d : Spaced R g) (o : On R B) (n) : v.ht (join g B n) = (1 - rk B) ^ n * (n * (v.ht B / (1 - rk B))) := by
  induction n with
  | zero => simpa using ht_const (Class.bot _)
  | succ n ih =>
    rw [join_succ, ht_sup_of_indep (bdl_join_of_bdl b) (by simpa) (On.indep (on_join o g n) (On.image o _) (d.upTo n)), ih, rk_join d o, v.ht_perm,
      show rk (perm (g n) B) = rk B by simp]
    have := unit_pos t
    push_cast; field

theorem degree_inf_le (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) (m : v.const M) (c : v.const N) (oa : On S A) (om : On S M) (ob : On T B) (oc : On T N) (d : Disjoint S T) :
    v.ht ((A ⊔ B) ⊓ (M ⊓ N)) ≤ (1 - rk B) * v.ht (A ⊓ M) + (1 - rk A) * v.ht (B ⊓ N) := by
  have x := Class.inf _ a (bundle_of_const m)
  have y := Class.inf _ b (bundle_of_const c)
  have u := v.ht_sup_inf (Class.inf _ x (bundle_of_const c)) (Class.inf _ (bundle_of_const m) y)
  rw [← sup_inf_inf oa om ob oc d, show A ⊓ M ⊓ N ⊓ (M ⊓ (B ⊓ N)) = A ⊓ M ⊓ (B ⊓ N) by clear * -; order, ht_inf_of_indep x y (by sites),
    ht_inf_of_indep x (bundle_of_const c) (by sites), ht_inf_of_indep (bundle_of_const m) y (by sites), ht_const m, ht_const c] at u
  have r (X Y : Ω.Sub Unit) : rk Y - rk (X ⊓ Y) ≤ 1 - rk X := by linarith [rk_sup_add_inf X Y, rk_le_one (X ⊔ Y)]
  nlinarith [mul_le_mul_of_nonneg_right (r A M) (v.ht_nonneg y), mul_le_mul_of_nonneg_right (r B N) (v.ht_nonneg x)]

open MeasureTheory Set Real

theorem exists_subgradient_h1 (b : v.Subbundle₃ B) : HarderNarasimhanLattice.HasSubgradient (v.h1 B) fun w => rk (v.step B w) - rk B := fun w t => by
  have f := v.mem_field_of_bdl b
  simp only [Curve.Var.h1]
  linarith [v.h0_eq_step f w, v.le_ht (v.subbundle_step f w) t, v.h0_mono (v.mem_field_of_bdl (v.subbundle_step f w)) f (v.step_le f w) t]

theorem h1_eq_integral (b : v.Subbundle₃ B) (w) :
    IntegrableOn (fun t => rk B - rk (v.step B t)) (Ioi w) ∧ v.h1 B w = ∫ t in Ioi w, rk B - rk (v.step B t) := by
  have l : Tendsto (fun s => ∫ t in w..s, rk B - rk (v.step B t)) atTop (𝓝 (v.h1 B w)) := by
    have e s : ∫ t in w..s, rk B - rk (v.step B t) = v.h1 B w - v.h1 B s := by
      rw [← neg_sub, ← (exists_subgradient_h1 b).integral, ← intervalIntegral.integral_neg]; simp only [neg_sub]
    simpa only [e, sub_zero] using (v.tendsto_h1 b).const_sub (v.h1 B w)
  have i : IntegrableOn (fun t => rk B - rk (v.step B t)) (Ioi w) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto (v.h1 B w) w (fun s => by simpa using ((exists_subgradient_h1 b).monotone.neg.intervalIntegrable (a := w) (b := s)).1)
      tendsto_id (by simpa only [norm_of_nonneg (sub_nonneg.2 (rk_mono (v.step_le (v.mem_field_of_bdl b) _))), id] using l)
  exact ⟨i, tendsto_nhds_unique l (intervalIntegral_tendsto_integral_Ioi w i tendsto_id)⟩

variable (v) in
def loss (w : ℝ) (B : Ω.Sub Unit) : ℝ := log ((1 - rk (v.step B w)) / (1 - rk B))

theorem step_perm (f : v.field B) (g w) : v.step (perm g B) w = perm g (v.step B w) := by
  have u {B : Ω.Sub Unit} (f : v.field B) g : v.step (perm g B) w ≤ perm g (v.step B w) :=
    v.step_le_of_h0 (by simpa) (by simpa using v.mem_field_of_bdl (v.subbundle_step f w)) (by simpa using v.step_le f w) (by simp [v.h0_step_of_le f le_rfl])
  refine eq_of_le_of_rk_le (u f g) ?_
  simpa using rk_mono (u (B := perm g B) (by simpa) g⁻¹)

section
variable (b : v.Subbundle₃ B) (t : B ≠ ⊤)
include b t

theorem exp_loss (w) : (1 - rk B) * exp (loss v w B) = 1 - rk (v.step B w) := by
  rw [loss, exp_log (div_pos (unit_pos (ne_top_of_le_ne_top t (v.step_le (v.mem_field_of_bdl b) w))) (unit_pos t)), mul_div_cancel₀ _ (unit_pos t).ne']

theorem loss_nonneg (w) : 0 ≤ loss v w B := log_nonneg ((one_le_div (unit_pos t)).2 (by linarith [rk_mono (v.step_le (v.mem_field_of_bdl b) w)]))

theorem antitone_loss : Antitone (loss v · B) := fun w s l => by
  rw [← exp_le_exp, ← mul_le_mul_iff_right₀ (unit_pos t), exp_loss b t, exp_loss b t]
  linarith [(exists_subgradient_h1 b).monotone l]

theorem integrableOn_loss (w) : IntegrableOn (loss v · B) (Ioi w) :=
  ((h1_eq_integral b w).1.div_const (1 - rk B)).mono' (antitone_loss b t).measurable.aestronglyMeasurable <| .of_forall fun s => by
    rw [norm_of_nonneg (loss_nonneg b t s), le_div_iff₀ (unit_pos t)]
    nlinarith [exp_loss b t s, add_one_le_exp (loss v s B), unit_pos t]

theorem h1_le_loss (w) : v.h1 B w ≤ (1 - rk B) * (exp (loss v w B) * ∫ s in Ioi w, loss v s B) := by
  rw [(h1_eq_integral b w).2, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on (h1_eq_integral b w).1 (((integrableOn_loss b t w).const_mul _).const_mul _) measurableSet_Ioi fun s m => ?_
  have e : exp (loss v s B) - 1 ≤ exp (loss v s B) * loss v s B := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (-loss v s B)) (exp_nonneg (loss v s B))
    rw [← exp_add, add_neg_cancel, exp_zero] at this; linarith
  have f := e.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (antitone_loss b t (le_of_lt m))) (loss_nonneg b t s))
  linarith [mul_le_mul_of_nonneg_left f (unit_pos t).le, exp_loss b t s]

theorem tendsto_mul_loss : Tendsto (fun w => w * loss v w B) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun w => 2 * ∫ s in Ioi (w / 2), loss v s B) ((eventually_ge_atTop 0).mono fun w p => mul_nonneg p (loss_nonneg b t w))
    ((eventually_ge_atTop 0).mono fun w p => ?_)
    (by simpa using (tendsto_integral_Ioi_zero (f := (loss v · B)) (μ := volume) (tendsto_id.atTop_div_const two_pos)).const_mul 2)
  have u := setIntegral_ge_of_const_le_real (s := Ioc (w / 2) w) (μ := volume) measurableSet_Ioc (by simp) (fun s m => antitone_loss b t m.2)
    ((integrableOn_loss b t _).mono_set Ioc_subset_Ioi_self)
  simp only [volume_real_Ioc_of_le (half_le_self p)] at u
  replace u := u.trans (setIntegral_mono_set (integrableOn_loss b t (w / 2)) (.of_forall (loss_nonneg b t)) Ioc_subset_Ioi_self.eventuallyLE)
  linarith

end

theorem sup_ne_top (s : A ≠ ⊤) (t : B ≠ ⊤) (i : Indep A B) : A ⊔ B ≠ ⊤ := fun e => by
  linarith [i.rk_sup, mul_pos (unit_pos s) (unit_pos t), show rk (A ⊔ B) = 1 by simp [e]]

theorem loss_sup (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) (s : A ≠ ⊤) (t : B ≠ ⊤) (i : Indep A B) (w) : loss v w (A ⊔ B) ≤ loss v w A + loss v w B := by
  have x := v.mem_field_of_bdl a
  have y := v.mem_field_of_bdl b
  have j : Indep (v.step A w) (v.step B w) := i.imp fun _ h => ⟨v.on_step x h.1 w, v.on_step y h.2 w⟩
  have l := rk_mono (sup_le (v.step_mono x (Class.sup _ x y) le_sup_left (le_refl w)) (v.step_mono y (Class.sup _ x y) le_sup_right (le_refl w)))
  rw [j.rk_sup, ← exp_loss a s, ← exp_loss b t] at l
  rw [← exp_le_exp, ← mul_le_mul_iff_right₀ (unit_pos (sup_ne_top s t i)), exp_loss (Class.sup _ a b) (sup_ne_top s t i), exp_add, i.rk_sup]
  linarith

end Sections

open MeasureTheory in
variable (v) in
theorem exists_tails : ∃ a b : ℝ → Ω.Sub Unit → ℝ, (∀ w g B, v.Subbundle₃ B → a w (perm g B) = a w B ∧ b w (perm g B) = b w B) ∧
    (∀ w A B, 0 ≤ w → v.Subbundle₃ A → v.Subbundle₃ B → A ≠ ⊤ → B ≠ ⊤ → Indep A B → a w (A ⊔ B) ≤ a w A + a w B ∧ b w (A ⊔ B) ≤ b w A + b w B) ∧
    ∀ B, v.Subbundle₃ B → B ≠ ⊤ → Tendsto (fun w => w * a w B) atTop (𝓝 0) ∧ Tendsto (b · B) atTop (𝓝 0) ∧
      ∀ w, 0 ≤ w → 0 ≤ a w B ∧ 0 ≤ b w B ∧ v.h1 B w ≤ (1 - rk B) * (Real.exp (a w B) * b w B) := by
  refine ⟨loss v, fun w B => ∫ s in .Ioi w, loss v s B, fun w g B b => by simp [loss, step_perm (v.mem_field_of_bdl b)],
    fun w A B _ a b s t i => ⟨loss_sup a b s t i w, ?_⟩, fun B b t => ⟨tendsto_mul_loss b t, tendsto_integral_Ioi_zero tendsto_id,
      fun w _ => ⟨loss_nonneg b t w, integral_nonneg (loss_nonneg b t), h1_le_loss b t w⟩⟩⟩
  rw [← integral_add (integrableOn_loss a s w) (integrableOn_loss b t w)]
  exact integral_mono (integrableOn_loss (Class.sup _ a b) (sup_ne_top s t i) w) ((integrableOn_loss a s w).add (integrableOn_loss b t w)) (loss_sup a b s t i)

end Grand
