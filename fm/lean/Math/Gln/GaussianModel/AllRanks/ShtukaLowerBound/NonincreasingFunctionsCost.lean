import Gln.GaussianModel.AllRanks.Heights.Defs
import Gln.GaussianModel.MaassForms.Variety.Hull.Main
import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] {A B : Ω.Sub ι} {Q : Ω.Sub Unit}

structure Cost (k : SubField Ω) where
  toFun : ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ
  const {ι : Type} [Finite ι] {A : Ω.Sub ι} : k A → toFun A = 0
  map_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (A : Ω.Sub ι) : toFun (A.map f) ≤ toFun A
  comap_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) (A : Ω.Sub ι) : toFun (A.comap f) ≤ toFun A
  inf_le {ι : Type} [Finite ι] (A B : Ω.Sub ι) : toFun (A ⊓ B) ≤ toFun A + toFun B
  perm_eq {ι : Type} [Finite ι] (g) (A : Ω.Sub ι) : toFun (perm g A) = toFun A
  inf_pow_le {ι : Type} [Finite ι] {A : Ω.Sub ι} {Q : Ω.Sub Unit} : k Q → Indep A Q → toFun (A ⊓ Q.pow ι) ≤ rk Q * toFun A

instance : CoeFun (Cost k) fun _ => ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ := ⟨fun h => @Cost.toFun _ _ _ h⟩

theorem exists_compl_indep [Complete Ω] (r : k.Rich) {C : Ω.Sub κ} (q : k C) (i : Indep A C) : ∃ E, k E ∧ Indep A E ∧ IsCompl C E := by
  obtain ⟨S, T, s, -, d, a, c⟩ := i.exists_countable
  obtain ⟨E, e, o, h⟩ := r.exists_isCompl_off (le_baseConstantPart q) s (On.compl c d)
  exact ⟨E, e, On.indep_compl a o, h⟩

theorem exists_packing (r : k.Rich) (ι : Type) [Finite ι] [Nonempty ι] {S : Set Site} (c : S.Countable) :
    ∃ Φ : Ω.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On Sᶜ Φ :=
  let ⟨Φ, p, m⟩ := r.packings ι; let ⟨g, o⟩ := exists_on_compl c Φ; ⟨_, p.perm g, k.perm_mem g m, o⟩

namespace Cost
variable (h : Cost k)

theorem nonneg (A : Ω.Sub ι) : 0 ≤ h A := by
  have e : A.comap (0 : Mat ι ι) = ⊤ := by ext; simp
  simpa only [e, h.const k.top] using h.comap_le (0 : Mat ι ι) A

theorem prod_le (A : Ω.Sub ι) (B : Ω.Sub κ) : h (A.prod B) ≤ h A + h B := (h.inf_le ..).trans (add_le_add (h.comap_le ..) (h.comap_le ..))

theorem sup_le (A B : Ω.Sub ι) : h (A ⊔ B) ≤ h A + h B := by rw [Lin.Sub.sup_eq_map]; exact (h.map_le ..).trans (h.prod_le ..)

theorem finsetInf_le {β : Type*} (s : Finset β) (A : β → Ω.Sub ι) : h (s.inf A) ≤ ∑ a ∈ s, h (A a) := by
  induction s using Finset.cons_induction with
  | empty => simp [h.const k.top]
  | cons a s _ ih => rw [Finset.inf_cons, Finset.sum_cons]; grw [h.inf_le, ih]

theorem finsetSup_le {β : Type*} (s : Finset β) (A : β → Ω.Sub ι) : h (s.sup A) ≤ ∑ a ∈ s, h (A a) := by
  induction s using Finset.cons_induction with
  | empty => simp [h.const k.bot]
  | cons a s _ ih => rw [Finset.sup_cons, Finset.sum_cons]; grw [h.sup_le, ih]

theorem relImage_le (R : Ω.Sub (ι ⊕ κ)) (A : Ω.Sub ι) : h (R.relImage A) ≤ h R + h A := by
  unfold relImage; grw [h.map_le, h.inf_le, h.comap_le, add_comm]

theorem relPreimage_le (R : Ω.Sub (ι ⊕ κ)) (A : Ω.Sub κ) : h (R.relPreimage A) ≤ h R + h A := by
  unfold relPreimage; grw [h.map_le, h.inf_le, h.comap_le, add_comm]

theorem relSymm (R : Ω.Sub (ι ⊕ κ)) : h R.relSymm = h R :=
  (h.comap_le ..).antisymm ((congrArg (fun X => h X) R.relSymm_relSymm.symm).trans_le (h.comap_le ..))

theorem relComp_le (S : Ω.Sub (κ ⊕ μ)) (R : Ω.Sub (ι ⊕ κ)) : h (S.relComp R) ≤ h S + h R := by
  unfold relComp; grw [h.map_le, h.inf_le, h.comap_le, h.comap_le, h.relSymm, add_comm]

theorem mul_le (a b : Auto Ω) : h (a * b).1.graph ≤ h a.1.graph + h b.1.graph := Auto.graph_mul a b ▸ h.relComp_le ..

theorem inv_eq (a : Auto Ω) : h a⁻¹.1.graph = h a.1.graph := by rw [Auto.graph_inv, h.relSymm]

theorem apply_graph_matrixClass (a : Auto Ω) : h (matrixClass a).graph = h a.1.graph := by obtain ⟨g, e⟩ := InvertibleMatrixClass.exists_perm a; rw [← e, h.perm_eq]

theorem apply_graph_mul_le_add (X Y : InvertibleMatrixClass Ω) : h (X * Y).graph ≤ h X.graph + h Y.graph := by
  obtain ⟨a, b, i, rfl, rfl⟩ := InvertibleMatrixClass.exists_pair X Y
  simpa only [← matrixClass_mul_of_indep i, apply_graph_matrixClass] using h.mul_le a b

protected def sys (X : Sys Ω) : ℝ := h (X.source ⊓ X.kernel) / X.rank

theorem sys_sys (N A : Ω.Sub Unit) : h.sys (sys N A) = h (N ⊓ A) / exc N A := by
  obtain ⟨g, a, b⟩ := Sys.exists_perm N A
  rw [Cost.sys, a, b, ← Hom.map_inf, h.perm_eq, Sys.rank_sys]

theorem sys_nonneg (X : Sys Ω) : 0 ≤ h.sys X := div_nonneg (h.nonneg _) X.rank_nonneg

variable [Complete Ω]

theorem inf_pow (r : k.Rich) (q : k Q) (i : Indep A Q) : h (A ⊓ Q.pow ι) = rk Q * h A := by
  obtain ⟨E, e, j, c⟩ := exists_compl_indep r q i
  have u := h.sup_le (A ⊓ Q.pow ι) (A ⊓ E.pow ι)
  have v := rk_sup_add_inf Q E
  rw [← inf_pow_sup i j, c.sup_eq_top, show (⊤ : Ω.Sub Unit).pow ι = ⊤ by ext; simp, inf_top_eq] at u
  simp only [c.sup_eq_top, c.inf_eq_bot, rk_bot, rk_top, Nat.card_unique, Nat.cast_one] at v
  exact (h.inf_pow_le q i).antisymm (by linear_combination u + h.inf_pow_le e j - h A * v)

theorem sup_pow_le (r : k.Rich) (q : k Q) (i : Indep A Q) : h (A ⊔ Q.pow ι) ≤ (1 - rk Q) * h A := by
  obtain ⟨E, e, j, c⟩ := exists_compl_indep r q i
  have v := rk_sup_add_inf Q E
  simp only [c.sup_eq_top, c.inf_eq_bot, rk_bot, rk_top, Nat.card_unique, Nat.cast_one] at v
  have u := inf_pow_sup i j
  rw [c.sup_eq_top, show (⊤ : Ω.Sub Unit).pow ι = ⊤ by ext; simp, inf_top_eq] at u
  have w : A ⊔ Q.pow ι = A ⊓ E.pow ι ⊔ Q.pow ι := le_antisymm (_root_.sup_le (u.le.trans (by order)) le_sup_right) (by order)
  grw [w, h.sup_le, h.const (k.pow q), h.inf_pow_le e j]
  linear_combination -h A * v

end Cost

@[simps] def Cost.div (h : Cost k) (u : ℝ) : Cost k where
  toFun A := h A / |u|
  const a := by rw [h.const a, zero_div]
  map_le f A := by grw [h.map_le]
  comap_le f A := by grw [h.comap_le]
  inf_le A B := by grw [h.inf_le, add_div]
  perm_eq g A := by rw [h.perm_eq]
  inf_pow_le q i := by grw [h.inf_pow_le q i, mul_div_assoc]

@[simps] def Cost.sum {β : Type*} (s : Finset β) (h : β → Cost k) : Cost k where
  toFun A := ∑ b ∈ s, h b A
  const a := Finset.sum_eq_zero fun b _ => (h b).const a
  map_le f A := Finset.sum_le_sum fun b _ => (h b).map_le f A
  comap_le f A := Finset.sum_le_sum fun b _ => (h b).comap_le f A
  inf_le A B := by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun b _ => (h b).inf_le A B
  perm_eq g A := by simp only [Cost.perm_eq]
  inf_pow_le q i := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => (h b).inf_pow_le q i

@[simps] def tiltedCostHeight {F : SubField Ω} (H : Height k F) (Λ : ℝ) (e : F = ⊤) : Cost k where
  toFun A := tiltHt |Λ| (H.emb A)
  const a := tiltHt_neutral (abs_nonneg Λ) (H.neutral a)
  map_le f A := le_tiltHt fun B b => by
    subst e; rw [H.emb.map_map f trivial]; exact (HasSize.map ⟨B, b, le_rfl, le_rfl⟩ f).tiltHt_le (abs_nonneg Λ)
  comap_le f A := le_tiltHt fun B b => by
    subst e; rw [H.emb.map_comap f trivial]; exact (HasSize.comap ⟨B, b, le_rfl, le_rfl⟩ f).tiltHt_le (abs_nonneg Λ)
  inf_le A B := by subst e; rw [H.emb.map_inf trivial trivial]; exact tiltHt_inf_le (abs_nonneg Λ) ..
  perm_eq g A := by subst e; rw [H.emb.map_perm g trivial, tiltHt_perm]
  inf_pow_le q i := by
    subst e; rw [H.emb.map_inf trivial trivial, H.emb.map_pow trivial, ← H.emb.rk_eq trivial]
    exact tiltHt_inf_pow_le (abs_nonneg Λ) (H.neutral q) (H.indep trivial trivial i)

theorem sys_tiltedCostHeight {F : SubField Ω} (H : Height k F) {Λ : ℝ} (l : 0 ≤ Λ) (e) (X : Sys Ω) : (tiltedCostHeight H Λ e).sys X = H.tilt X Λ := by
  rw [Cost.sys, tiltedCostHeight_toFun, abs_of_nonneg l, Height.tilt]

end Grand.Lower
