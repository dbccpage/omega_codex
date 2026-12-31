import Gln.GaussianModel.AllRanks.ModeratePlaces.Moderate

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Place
open QuaternionForms (VField v rks pole Within mean)
open scoped ENNReal GaussianFoundations.Laurent

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {β I : Type} [Countable I] {h : β → Height k F} {𝒰 : Ultrafilter I} {a b : I → Auto Ω}
  {X Y : I → InvertibleMatrixClass Ω} {s δ ε : ℝ}

theorem graph_ultralimitAuto (a : I → Auto Ω) : (ultralimitAuto 𝒰 a).graph = ulim 𝒰 fun i => (a i).1.graph := (ultralimit_graph _).symm

theorem ultralimitAuto_mul (a b : I → Auto Ω) : ultralimitAuto 𝒰 (a * b) = ultralimitAuto 𝒰 a * ultralimitAuto 𝒰 b := ultralimitMap_comp ..

@[simp] theorem ultralimitAuto_one : ultralimitAuto 𝒰 (1 : I → Auto Ω) = 1 := by
  simpa only [Lin.Map.ofMat_one, ultralimitAuto, Pi.one_apply, Units.val_one] using ultralimitMap_ofMat (𝒰 := 𝒰) (K := fun _ => Ω) (1 : Mat Unit Unit)

theorem graph_ultralimitAuto_inv (a : I → Auto Ω) : (ultralimitAuto 𝒰 a⁻¹).graph = (ultralimitAuto 𝒰 a).graph.relSymm := by
  simp only [graph_ultralimitAuto, Pi.inv_apply, Auto.graph_inv, ultralimit_relSymm]

theorem perm_graph_ultralimitAuto (g) (a : I → Auto Ω) : perm g (ultralimitAuto 𝒰 a).graph = (ultralimitAuto 𝒰 fun i => Auto.copy g (a i)).graph := by
  simp only [graph_ultralimitAuto, Auto.graph_copy, ultralimit_perm]

variable (h 𝒰) in
structure IsBoundedSelfAgreeing (X : I → InvertibleMatrixClass Ω) : Prop where
  «over» (i) : (X i).Over F
  within : ∃ s, ∀ b, (h b).matrixSizes.Within 𝒰 X s
  agree (b : β) : (h b).matrixSizes.Agree 𝒰 X X

namespace IsBoundedSelfAgreeing

omit [Countable I]

protected theorem one : IsBoundedSelfAgreeing h 𝒰 fun _ => 1 := ⟨fun _ => .one, ⟨0, fun _ => Sizes.Negligible.one.within⟩, fun _ => .one⟩

protected theorem mul (x : IsBoundedSelfAgreeing h 𝒰 X) (y : IsBoundedSelfAgreeing h 𝒰 Y) : IsBoundedSelfAgreeing h 𝒰 fun i => X i * Y i :=
  let ⟨_, p⟩ := x.within; let ⟨_, q⟩ := y.within
  ⟨fun i => (x.over i).mul (y.over i), ⟨_, fun b => (p b).mul (q b)⟩, fun b => (x.agree b).mul (y.agree b)⟩

protected theorem pow (x : IsBoundedSelfAgreeing h 𝒰 X) (m : ℕ) : IsBoundedSelfAgreeing h 𝒰 fun i => X i ^ m :=
  let ⟨_, p⟩ := x.within; ⟨fun i => (x.over i).pow m, ⟨_, fun b => (p b).pow m⟩, fun b => (x.agree b).pow m⟩

protected theorem inv (x : IsBoundedSelfAgreeing h 𝒰 X) : IsBoundedSelfAgreeing h 𝒰 fun i => (X i)⁻¹ :=
  ⟨fun i => (x.over i).inv, x.within.imp fun _ w b ε p => (w b ε p).mono fun _ => Sizes.Cancels.inv, fun b => (x.agree b).inv⟩

theorem of_agree (x : IsBoundedSelfAgreeing h 𝒰 X) (o : ∀ i, (Y i).Over F) (e : ∀ b, (h b).matrixSizes.Agree 𝒰 Y X) : IsBoundedSelfAgreeing h 𝒰 Y :=
  ⟨o, x.within.imp fun _ w b => (e b).within (w b), fun b => (e b).trans (e b).symm⟩

theorem bounded [Countable I] (x : IsBoundedSelfAgreeing h 𝒰 fun i => matrixClass (a i)) : bounded h 𝒰 (ultralimitAuto 𝒰 a).graph :=
  (USize.of_within (fun i => InvertibleMatrixClass.over_matrixClass_iff.1 (x.over i)) x.within.choose_spec).bounded

end IsBoundedSelfAgreeing

namespace ModeratePlaces

variable (S : ModeratePlaces h 𝒰)

theorem ae_inverse (m : bounded h 𝒰 (ultralimitAuto 𝒰 a).graph) : ∀ᵐ x ∂S.μ,
    IsUnit ((S.place x).val (ultralimitAuto 𝒰 a)) ∧ (S.place x).Takes (ultralimitAuto 𝒰 a⁻¹) (Ring.inverse ((S.place x).val (ultralimitAuto 𝒰 a))) := by
  filter_upwards [S.ae_finite m, S.ae_finite (f := ultralimitAuto 𝒰 a⁻¹) (graph_ultralimitAuto_inv (𝒰 := 𝒰) a ▸ Class.comap _ m)] with x p q
  have e := (p.takes.mul q.takes).val_eq.symm
  rw [← ultralimitAuto_mul, mul_inv_cancel, ultralimitAuto_one, ValuedPoint.val_one] at e
  exact ⟨.of_mul_eq_one _ e, QuaternionForms.Valued.Basic.inverse_eq e ▸ q.takes⟩

theorem exists_quotient (m : bounded h 𝒰 (ultralimitAuto 𝒰 a).graph) (n : bounded h 𝒰 (ultralimitAuto 𝒰 b).graph) : ∃ (g : Equiv.Perm Site) (c : I → Auto Ω),
    (∀ i, matrixClass (c i) = matrixClass (a i) / matrixClass (b i)) ∧ ∀ᵐ x ∂S.μ, (S.place x).val (ultralimitAuto 𝒰 a) ⫫ g • (S.place x).val (ultralimitAuto 𝒰 b) ∧
      (S.place x).val (ultralimitAuto 𝒰 c) = (S.place x).val (ultralimitAuto 𝒰 a) * g • Ring.inverse ((S.place x).val (ultralimitAuto 𝒰 b)) := by
  obtain ⟨A, c, o⟩ := HasLim.exists_on fun i => (a i).1.graph
  obtain ⟨B, c', o'⟩ := HasLim.exists_on fun i => (b i).1.graph
  obtain ⟨g, d⟩ := Site.exists_disjoint c' c
  have w (i) : On Aᶜ (Auto.copy g (b i)).1.graph := Auto.graph_copy g (b i) ▸ On.compl (On.image (o' i) g) d
  refine ⟨g, a * fun i => Auto.copy g (b⁻¹ i), fun i => ?_, ?_⟩
  · rw [Pi.mul_apply, Pi.inv_apply, map_inv, matrixClass_mul_of_indep (Auto.indep_inv (Indep.symm ⟨A, o i, w i⟩)).symm, matrixClass_inv, matrixClass_copy, div_eq_mul_inv]
  filter_upwards [S.ae_finite m, S.ae_inverse n] with x p q
  refine ⟨?_, ultralimitAuto_mul (𝒰 := 𝒰) a _ ▸ (p.takes.mul (q.2.copy (perm_graph_ultralimitAuto g _))).val_eq⟩
  rw [← ValuedPoint.val_copy (perm_graph_ultralimitAuto g b)]
  exact ValuedPoint.val_apart ⟨A, by rw [graph_ultralimitAuto]; exact on_ultralimit (.of_forall o), by rw [graph_ultralimitAuto]; exact on_ultralimit (.of_forall w)⟩

private theorem ae_quotient (x : IsBoundedSelfAgreeing h 𝒰 fun i => matrixClass (a i)) (y : IsBoundedSelfAgreeing h 𝒰 fun i => matrixClass (b i))
    (e : ∀ j, (h j).matrixSizes.Agree 𝒰 (fun i => matrixClass (a i)) fun i => matrixClass (b i)) : ∃ g : Equiv.Perm Site, ∀ᵐ x ∂S.μ,
      (S.place x).val (ultralimitAuto 𝒰 a) ⫫ g • (S.place x).val (ultralimitAuto 𝒰 b) ∧
        0 ≤ v ((S.place x).val (ultralimitAuto 𝒰 a) * g • Ring.inverse ((S.place x).val (ultralimitAuto 𝒰 b))) := by
  obtain ⟨g, c, q, w⟩ := S.exists_quotient x.bounded y.bounded
  have u : USize h 𝒰 (ultralimitAuto 𝒰 c).graph 0 0 :=
    .of_within (fun i => InvertibleMatrixClass.over_matrixClass_iff.1 (q i ▸ (x.over i).div (y.over i))) fun j => by simpa only [q] using Sizes.Negligible.within (e j)
  exact ⟨g, by filter_upwards [w, S.ae_integral u] with x w i using ⟨w.1, w.2 ▸ i⟩⟩

private theorem ae_pure (x : IsBoundedSelfAgreeing h 𝒰 fun i => matrixClass (a i)) :
    ∀ᵐ x ∂S.μ, letI c := (S.place x).val (ultralimitAuto 𝒰 a); Within (QuaternionForms.mean c) (QuaternionForms.mean c) c := by
  obtain ⟨g, w⟩ := ae_quotient S x x x.agree
  filter_upwards [w, S.ae_inverse x.bounded] with x w u using within_mean u.1 w.1 w.2

private theorem ae_mean_le (x : IsBoundedSelfAgreeing h 𝒰 fun i => matrixClass (a i)) (y : IsBoundedSelfAgreeing h 𝒰 fun i => matrixClass (b i))
    (e : ∀ j, (h j).matrixSizes.Agree 𝒰 (fun i => matrixClass (a i)) fun i => matrixClass (b i)) :
    ∀ᵐ x ∂S.μ, QuaternionForms.mean ((S.place x).val (ultralimitAuto 𝒰 b)) ≤ QuaternionForms.mean ((S.place x).val (ultralimitAuto 𝒰 a)) := by
  obtain ⟨g, w⟩ := ae_quotient S x y e
  filter_upwards [w, ae_pure S x, ae_pure S y] with x w p q
  linarith [EReal.coe_nonneg.1 (w.2.trans (p.mul (q.inverse.smul g)).v_le)]

theorem ae_within (x : IsBoundedSelfAgreeing h 𝒰 X) (m : ∀ i, F (a i).1.graph) (e : ∀ b, (h b).matrixSizes.Agree 𝒰 (fun i => matrixClass (a i)) X) :
    ∀ᵐ x ∂S.μ, Within (S.order X x) (S.order X x) ((S.place x).val (ultralimitAuto 𝒰 a)) := by
  have y := x.of_agree (fun i => InvertibleMatrixClass.over_matrixClass_iff.2 (m i)) e
  have z : IsBoundedSelfAgreeing h 𝒰 fun i => matrixClass (X i).rep := by simpa
  filter_upwards [ae_pure S y, ae_mean_le S y z (by simpa), ae_mean_le S z y (by simpa using fun b => (e b).symm)] with x w p q
  rwa [q.antisymm p] at w

theorem ae_within_rep (x : IsBoundedSelfAgreeing h 𝒰 X) : ∀ᵐ x ∂S.μ, Within (S.order X x) (S.order X x) ((S.place x).val (ultralimitAuto 𝒰 fun i => (X i).rep)) :=
  ae_pure S (by simpa)

@[fun_prop] theorem measurable_order (X : I → InvertibleMatrixClass Ω) : Measurable (S.order X) := (S.lawMeasurable _).mean

theorem _root_.QuaternionForms.Within.mean_pure {E : Type} [VField E] {c : E} (w : Within s s c) : QuaternionForms.mean c = s := le_antisymm w.mean_mem.2 w.mean_mem.1

theorem order_congr (x : IsBoundedSelfAgreeing h 𝒰 X) (o : ∀ i, (Y i).Over F) (e : ∀ b, (h b).matrixSizes.Agree 𝒰 Y X) : ∀ᵐ x ∂S.μ, S.order Y x = S.order X x :=
  (S.ae_within (a := fun i => (Y i).rep) x o (by simpa)).mono fun _ w => w.mean_pure

theorem order_mul (x : IsBoundedSelfAgreeing h 𝒰 X) (y : IsBoundedSelfAgreeing h 𝒰 Y) : ∀ᵐ x ∂S.μ, S.order (fun i => X i * Y i) x = S.order X x + S.order Y x := by
  choose a b i p q using fun i => InvertibleMatrixClass.exists_pair (X i) (Y i)
  obtain rfl := funext p
  obtain rfl := funext q
  have m := fun i => InvertibleMatrixClass.over_matrixClass_iff.1 (x.over i)
  have n := fun i => InvertibleMatrixClass.over_matrixClass_iff.1 (y.over i)
  filter_upwards [S.ae_within x m x.agree, S.ae_within y n y.agree, S.ae_finite x.bounded, S.ae_finite y.bounded,
    S.ae_within (a := a * b) (x.mul y) (fun i => Auto.mul_mem (m i) (n i)) (by simpa [matrixClass_mul_of_indep (i _)] using (x.mul y).agree)] with x p q f g w
  rw [← w.mean_pure, ultralimitAuto_mul, ValuedPoint.val_mul f g, (p.mul q).mean_pure]

theorem order_one : ∀ᵐ x ∂S.μ, S.order (fun _ => 1) x = 0 := by simpa using S.order_mul .one .one

theorem order_pow (x : IsBoundedSelfAgreeing h 𝒰 X) (m : ℕ) : ∀ᵐ x ∂S.μ, S.order (fun i => X i ^ m) x = m * S.order X x := by
  induction m with
  | zero => simpa using S.order_one
  | succ m e => filter_upwards [e, S.order_mul (x.pow m) x] with x e f; simp [pow_succ, e, f, add_mul]

theorem order_inv (x : IsBoundedSelfAgreeing h 𝒰 X) : ∀ᵐ x ∂S.μ, S.order (fun i => (X i)⁻¹) x = -S.order X x := by
  have z : IsBoundedSelfAgreeing h 𝒰 fun i => matrixClass (X i).rep := by simpa
  filter_upwards [S.ae_within_rep x, S.ae_inverse z.bounded,
    S.ae_within (a := (fun i => (X i).rep)⁻¹) x.inv (fun i => Auto.inv_mem (x.over i)) (by simpa using x.inv.agree)] with x p q w
  rw [← w.mean_pure, q.2.val_eq, p.inverse.mean_pure]

theorem lintegral_order_le {M : ℝ≥0∞} (x : IsBoundedSelfAgreeing h 𝒰 X) (w : ∀ b, (h b).matrixSizes.Within 𝒰 X s)
    (m : ∀ f, USize h 𝒰 (Lin.Map.graph f) s 0 → ∫⁻ x, pole ((S.place x).val f) ∂S.μ ≤ M) : ∫⁻ x, ‖S.order X x‖ₑ ∂S.μ ≤ 2 * M := by
  have u : USize h 𝒰 (ultralimitAuto 𝒰 fun i => (X i).rep).graph s 0 := .of_within x.over (by simpa)
  have u' := u.relSymm
  rw [← graph_ultralimitAuto_inv] at u'
  refine le_trans ?_ ((add_le_add (m _ u) (m _ u')).trans (two_mul M).ge)
  rw [← lintegral_add_left (S.lawMeasurable _).pole]
  refine lintegral_mono_ae ?_
  filter_upwards [S.ae_within_rep x, S.ae_inverse u.bounded] with x p q
  rw [q.2.val_eq, QuaternionForms.Valued.LengthLaw.pole_inverse q.1, ← QuaternionForms.Valued.LengthLaw.len_inverse q.1, Real.enorm_eq_ofReal_abs, abs_eq_max_neg, ENNReal.ofReal_max]
  exact max_le (le_add_left (QuaternionForms.le_len p.le)) (le_add_right (QuaternionForms.le_len p.inv))

theorem lintegral_order : ∃ C > 0, ∀ X s, IsBoundedSelfAgreeing h 𝒰 X → (∀ b, (h b).matrixSizes.Within 𝒰 X s) → ∫⁻ x, ‖S.order X x‖ₑ ∂S.μ ≤ .ofReal (C * s) := by
  obtain ⟨C, p, m⟩ := S.mean
  exact ⟨2 * C, by positivity, fun X s x w => (S.lintegral_order_le x w (m · s)).trans (by simp [mul_assoc])⟩

theorem markov_order (p : 0 < ε) : ∃ δ > 0, ∃ C > 0, ∀ X (a : I → Auto Ω) s t, IsBoundedSelfAgreeing h 𝒰 X → (∀ i, F (a i).1.graph) →
    bounded h 𝒰 (ultralimitAuto 𝒰 a).graph → (∀ b, ∀ᶠ i in 𝒰, (h b).matrixSizes (matrixClass (a i) / X i) s δ) → 0 < t →
      S.μ {x | ε ≤ rks (S.order X x - t) ((S.place x).val (ultralimitAuto 𝒰 a))} ≤ .ofReal (C * s / t) := by
  obtain ⟨δ, d, C, c, w⟩ := S.markov p
  refine ⟨δ, d, C, c, fun X a s t x m n e o => ?_⟩
  have z : IsBoundedSelfAgreeing h 𝒰 fun i => matrixClass (X i).rep := by simpa
  obtain ⟨g, c, q, k⟩ := S.exists_quotient n z.bounded
  simp only [InvertibleMatrixClass.matrixClass_rep] at q
  refine (measure_mono_ae ?_).trans (w (ultralimitAuto 𝒰 c) s t ?_ o)
  · filter_upwards [k, S.ae_within_rep x] with x k w (l : ε ≤ _)
    change ε ≤ _
    rwa [k.2, (w.inverse.smul g).rks_mul_right, neg_sub_neg]
  · rw [graph_ultralimitAuto]
    exact .of_eventually (fun i => InvertibleMatrixClass.over_matrixClass_iff.1 (q i ▸ (InvertibleMatrixClass.over_matrixClass_iff.2 (m i)).div (x.over i)))
      fun b => (e b).mono fun i e => ((h b).matrixSizes_matrixClass_iff.1 (q i ▸ e)).2

end ModeratePlaces

end Grand
