import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

namespace RiemannRochSpaceVanishing

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private def RiemannRochSubmodule₃ (D : HDiv k F) : Submodule k F where
  carrier := {f | InL D f}
  zero_mem' := by
    show InL D 0
    intro V t _
    simp
  add_mem' := by
    intro a b ha hb
    show InL D (a + b)
    intro V t ht
    exact (V.1.valuation.map_add a b).trans (max_le (ha V t ht) (hb V t ht))
  smul_mem' := by
    intro c a ha
    show InL D (c • a)
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (ha V t ht)

private theorem mem_LSp (D : HDiv k F) (f : F) : f ∈ LSp D ↔ InL D f := by
  have e : LSp D = RiemannRochSubmodule₃ D := by
    show Submodule.span k (RiemannRochSubmodule₃ D : Set F) = RiemannRochSubmodule₃ D
    exact Submodule.span_eq _
  rw [e]
  rfl

private def BoundedPoleFormSubmodule (E : HDiv k F) : Submodule k (KaehlerDifferential k F) where
  carrier := {ω | FormIn E ω}
  zero_mem' := by
    show FormIn E 0
    intro V t _
    exact ⟨0, by simp, by simp⟩
  add_mem' := by
    intro a b ha hb
    show FormIn E (a + b)
    intro V t ht
    obtain ⟨h1, e1, h1v⟩ := ha V t ht
    obtain ⟨h2, e2, h2v⟩ := hb V t ht
    refine ⟨h1 + h2, by rw [e1, e2, add_smul], ?_⟩
    exact (V.1.valuation.map_add _ _).trans (max_le h1v h2v)
  smul_mem' := by
    intro c a ha
    show FormIn E (c • a)
    intro V t ht
    obtain ⟨h, e, hv⟩ := ha V t ht
    refine ⟨algebraMap k F c * h, by rw [e, mul_smul, algebraMap_smul], ?_⟩
    rw [map_mul]
    have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans hv

private theorem mem_boundedPoleForms (E : HDiv k F) (ω : KaehlerDifferential k F) :
    ω ∈ BoundedPoleForms k F E ↔ FormIn E ω := by
  have e : BoundedPoleForms k F E = BoundedPoleFormSubmodule E := by
    show Submodule.span k (BoundedPoleFormSubmodule E : Set (KaehlerDifferential k F)) = BoundedPoleFormSubmodule E
    exact Submodule.span_eq _
  rw [e]
  rfl

private theorem H0mono {E E' : HDiv k F} (hE : E ≤ E') : BoundedPoleForms k F E ≤ BoundedPoleForms k F E' := by
  apply Submodule.span_mono
  intro ω hω V t ht
  obtain ⟨h, rfl, hh⟩ := hω V t ht
  refine ⟨h, rfl, hh.trans ?_⟩
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  exact zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (by have := Finsupp.le_def.1 hE V; omega)

private theorem InL_mono {E E' : HDiv k F} (hE : E ≤ E') {f : F} (hf : InL E f) : InL E' f := by
  intro V t ht
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  exact (hf V t ht).trans
    (zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (by have := Finsupp.le_def.1 hE V; omega))

private theorem deg_add (D E : HDiv k F) : (D + E).deg = D.deg + E.deg := (degHom k F).map_add D E

private theorem deg_neg (D : HDiv k F) : (-D).deg = -D.deg := (degHom k F).map_neg D

private theorem deg_sub (D E : HDiv k F) : (D - E).deg = D.deg - E.deg := (degHom k F).map_sub D E

private theorem deg_single (V : HPlace k F) : HDiv.deg (Finsupp.single V (1 : ℤ)) = V.deg := by
  simp [HDiv.deg, Finsupp.sum_single_index]

open Classical in
private theorem Sd_apply (S : Finset (HPlace k F)) (V : HPlace k F) :
    ReducedDivisorOfFinset₃ S V = if V ∈ S then 1 else 0 := by
  classical
  simp [ReducedDivisorOfFinset₃, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem Sd_nonneg (S : Finset (HPlace k F)) : 0 ≤ ReducedDivisorOfFinset₃ S := by
  classical
  refine Finsupp.le_def.2 fun V => ?_
  rw [Sd_apply]
  split_ifs <;> simp

private theorem Sd_insert [DecidableEq (HPlace k F)] {y : HPlace k F} {T : Finset (HPlace k F)}
    (hy : y ∉ T) : ReducedDivisorOfFinset₃ (insert y T) = Finsupp.single y 1 + ReducedDivisorOfFinset₃ T := by
  unfold ReducedDivisorOfFinset₃
  rw [Finset.sum_insert hy]

private theorem deg_Sd (hd : ∀ V : HPlace k F, V.deg = 1) (S : Finset (HPlace k F)) :
    (ReducedDivisorOfFinset₃ S).deg = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ReducedDivisorOfFinset₃, HDiv.deg]
  | insert y T hy ih =>
    rw [Sd_insert hy, deg_add (Finsupp.single y 1) (ReducedDivisorOfFinset₃ T), deg_single, hd, ih, Finset.card_insert_of_notMem hy]
    push_cast
    ring

private theorem L_neg_pos {g : ℤ} (hg : IsGenus k F g)
    (hRR : ∀ E : HDiv k F, FiniteDimensional k (BoundedPoleForms k F E) ∧
      (Module.finrank k (BoundedPoleForms k F E) : ℤ) = E.deg + g - 1 + Module.finrank k (LSp (-E)))
    (E : HDiv k F) (hE : 0 < E.deg) (f : F) (hf : InL (-E) f) : f = 0 := by
  by_contra hf0
  obtain ⟨E0, hE0⟩ := hg.2
  have key : ∀ B : HDiv k F, E0 ≤ B → (Module.finrank k (LSp B) : ℤ) = B.deg + 1 - g := by
    intro B hB
    have h1 := (hRR (-B)).2
    rw [neg_neg, deg_neg B] at h1
    have h2 := (hRR (-E0)).2
    rw [neg_neg, deg_neg E0] at h2
    have := (hRR (-E0)).1
    have hle : Module.finrank k (BoundedPoleForms k F (-B)) ≤ Module.finrank k (BoundedPoleForms k F (-E0)) :=
      Submodule.finrank_mono (H0mono (Finsupp.le_def.2 fun V => by
        have := Finsupp.le_def.1 hB V
        simp only [Finsupp.neg_apply]
        omega))
    have hlow := (hg.1 B).2
    omega
  classical
  have hA1 : E0 ≤ E0 ⊔ (E0 + E) := le_sup_left
  have hA2 : E0 ≤ E0 ⊔ (E0 + E) - E := Finsupp.le_def.2 fun V => by
    have := Finsupp.le_def.1 (le_sup_right : E0 + E ≤ E0 ⊔ (E0 + E)) V
    simp only [Finsupp.sub_apply, Finsupp.add_apply] at this ⊢
    omega
  let φ : F →ₗ[k] F := LinearMap.mulLeft k f
  have hinj : Function.Injective φ := fun x y h => mul_left_cancel₀ hf0 h
  have hmap : (LSp (E0 ⊔ (E0 + E))).map φ ≤ LSp (E0 ⊔ (E0 + E) - E) := by
    rintro _ ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, mem_LSp] at hh
    rw [mem_LSp]
    intro V t ht
    have ht0 := Voc_unif_ne_zero V ht
    show V.1.valuation (f * h) ≤ _
    rw [map_mul]
    refine (mul_le_mul' (hf V t ht) (hh V t ht)).trans (le_of_eq ?_)
    rw [← zpow_add₀ ht0]
    congr 1
    simp only [Finsupp.sub_apply, Finsupp.neg_apply]
    ring
  have := (hg.1 (E0 ⊔ (E0 + E) - E)).1
  have hdim : Module.finrank k (LSp (E0 ⊔ (E0 + E))) ≤ Module.finrank k (LSp (E0 ⊔ (E0 + E) - E)) :=
    calc Module.finrank k (LSp (E0 ⊔ (E0 + E))) = Module.finrank k ((LSp (E0 ⊔ (E0 + E))).map φ) :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ hinj (LSp (E0 ⊔ (E0 + E))))
      _ ≤ Module.finrank k (LSp (E0 ⊔ (E0 + E) - E)) := Submodule.finrank_mono hmap
  have k1 := key _ hA1
  have k2 := key _ hA2
  rw [deg_sub (E0 ⊔ (E0 + E)) E] at k2
  omega

private theorem val_step {V : HPlace k F} {t f : F} (ht : IsUnif V t) (n : ℤ)
    (hlt : V.1.valuation f < V.1.valuation t ^ n) : V.1.valuation f ≤ V.1.valuation t ^ (n + 1) := by
  have ht0 := Voc_unif_ne_zero V ht
  have hu : 0 < V.1.valuation t ^ n := zero_lt_iff.2 (zpow_ne_zero _ ht0)
  have h3 : V.1.valuation (f * (t ^ n)⁻¹) < 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, mul_inv_lt_iff₀ hu, one_mul]
    exact hlt
  have h4 := ht.2 _ h3
  rw [map_mul, map_inv₀, map_zpow₀, mul_inv_le_iff₀ hu] at h4
  rw [zpow_add₀ ht0, zpow_one, mul_comm]
  exact h4

private theorem eq_zero_of_inL_neg_of_not_mem_prin {g : ℤ} (hg : IsGenus k F g)
    (hRR : ∀ E : HDiv k F, FiniteDimensional k (BoundedPoleForms k F E) ∧
      (Module.finrank k (BoundedPoleForms k F E) : ℤ) = E.deg + g - 1 + Module.finrank k (LSp (-E)))
    (hd : ∀ V : HPlace k F, V.deg = 1)
    (D : HDiv k F) (hD0 : D.deg = 0) (hDP : D ∉ Prin k F) (f : F) (hf : InL (-D) f) : f = 0 := by
  classical
  by_contra hf0
  by_cases hdiv : IsDivOf k F f D
  · exact hDP ⟨f, hf0, hdiv⟩
  · simp only [IsDivOf, not_forall] at hdiv
    obtain ⟨V, t, ht, hne⟩ := hdiv
    have hle : V.1.valuation f ≤ V.1.valuation t ^ D V := by
      simpa [Finsupp.neg_apply] using hf V t ht
    have hlt := lt_of_le_of_ne hle hne
    have h2 : InL (-(D + Finsupp.single V 1)) f := by
      intro W s hs
      simp only [Finsupp.neg_apply, neg_neg, Finsupp.add_apply]
      by_cases hW : W = V
      · subst hW
        have hst : W.1.valuation s = W.1.valuation t := le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)
        rw [Finsupp.single_eq_same, hst]
        exact val_step ht _ hlt
      · rw [Finsupp.single_apply, if_neg (Ne.symm hW), add_zero]
        simpa [Finsupp.neg_apply] using hf W s hs
    exact hf0 (L_neg_pos hg hRR _ (by rw [deg_add D (Finsupp.single V 1), deg_single, hd, hD0]; norm_num) f h2)

end RiemannRochSpaceVanishing

open RiemannRochSpaceVanishing in
theorem simplePoleSectionsSum_holds (q : ℕ) : SimplePoleSectionsSum.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m hRR hD1 hPD S D hD0 hDP _
  classical
  have RR := hRR k F hq hk hF g hg hg2 hgq m
  have deg1 := hD1 k F hq hk hF g hg hg2 hgq m
  have dimE : ∀ E : HDiv k F, 0 ≤ E → FiniteDimensional k (BoundedPoleForms k F (D + E)) ∧
      (Module.finrank k (BoundedPoleForms k F (D + E)) : ℤ) = g - 1 + E.deg := by
    intro E hE
    refine ⟨(RR _).1, ?_⟩
    have h := (RR (D + E)).2
    have := (hg.1 (-(D + E))).1
    have hL : Module.finrank k (LSp (-(D + E))) = 0 := by
      rw [Submodule.finrank_eq_zero, eq_bot_iff]
      intro f hf
      rw [mem_LSp] at hf
      rw [Submodule.mem_bot]
      refine eq_zero_of_inL_neg_of_not_mem_prin hg RR deg1 D hD0 hDP f (InL_mono (Finsupp.le_def.2 fun V => ?_) hf)
      have := Finsupp.le_def.1 hE V
      simp only [Finsupp.neg_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega
    rw [hL, deg_add D E] at h
    push_cast at h
    linarith
  have dim0 : (Module.finrank k (BoundedPoleForms k F D) : ℤ) = g - 1 := by
    have := (dimE 0 le_rfl).2
    rw [add_zero] at this
    rw [this]
    simp [HDiv.deg]
  have hsing : ∀ x : HPlace k F, (0 : HDiv k F) ≤ Finsupp.single x 1 := fun x =>
    Finsupp.single_nonneg.2 zero_le_one
  have dimx : ∀ x : HPlace k F, Module.finrank k (BoundedPoleForms k F (D + Finsupp.single x 1)) =
      Module.finrank k (BoundedPoleForms k F D) + 1 := by
    intro x
    have h1 := (dimE (Finsupp.single x 1) (hsing x)).2
    rw [deg_single, deg1] at h1
    omega
  have dimS : ∀ T : Finset (HPlace k F), Module.finrank k (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ T)) =
      Module.finrank k (BoundedPoleForms k F D) + T.card := by
    intro T
    have h1 := (dimE (ReducedDivisorOfFinset₃ T) (Sd_nonneg T)).2
    rw [deg_Sd deg1] at h1
    omega
  refine ⟨fun x _ => dimx x, dimS S, ?_⟩
  have : FiniteDimensional k (BoundedPoleForms k F D) := by
    have h := (dimE 0 le_rfl).1
    rw [add_zero] at h
    exact h
  have claim : ∀ T : Finset (HPlace k F), BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ T) =
      BoundedPoleForms k F D ⊔ ⨆ x ∈ T, BoundedPoleForms k F (D + Finsupp.single x 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [ReducedDivisorOfFinset₃]
    | insert y T hy ih =>
      rw [Finset.iSup_insert, sup_left_comm, ← ih, Sd_insert hy]
      have hBL : BoundedPoleForms k F (D + Finsupp.single y 1) ≤ BoundedPoleForms k F (D + (Finsupp.single y 1 + ReducedDivisorOfFinset₃ T)) :=
        H0mono (by rw [← add_assoc]; exact le_add_of_nonneg_right (Sd_nonneg T))
      have hAL : BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ T) ≤ BoundedPoleForms k F (D + (Finsupp.single y 1 + ReducedDivisorOfFinset₃ T)) :=
        H0mono (by rw [add_left_comm]; exact le_add_of_nonneg_left (hsing y))
      have hdimL : Module.finrank k (BoundedPoleForms k F (D + (Finsupp.single y 1 + ReducedDivisorOfFinset₃ T))) =
          Module.finrank k (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ T)) + 1 := by
        have h1 := (dimE (Finsupp.single y 1 + ReducedDivisorOfFinset₃ T) (add_nonneg (hsing y) (Sd_nonneg T))).2
        rw [deg_add (Finsupp.single y 1) (ReducedDivisorOfFinset₃ T), deg_single, deg1, deg_Sd deg1] at h1
        have h2 := dimS T
        omega
      have hnot : ¬ BoundedPoleForms k F (D + Finsupp.single y 1) ≤ BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ T) := by
        intro h
        have hBD : BoundedPoleForms k F (D + Finsupp.single y 1) ≤ BoundedPoleForms k F D := by
          intro ω hω
          have hω2 := h hω
          rw [mem_boundedPoleForms] at hω hω2 ⊢
          intro V t ht
          by_cases hV : V = y
          · subst hV
            obtain ⟨h', e, hv⟩ := hω2 V t ht
            refine ⟨h', e, ?_⟩
            have h0 : ReducedDivisorOfFinset₃ T V = 0 := by rw [Sd_apply, if_neg hy]
            simpa [Finsupp.add_apply, h0] using hv
          · obtain ⟨h', e, hv⟩ := hω V t ht
            refine ⟨h', e, ?_⟩
            simpa [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hV] using hv
        have := Submodule.finrank_mono hBD
        rw [dimx y] at this
        omega
      have hlt : BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ T) < BoundedPoleForms k F (D + Finsupp.single y 1) ⊔ BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ T) :=
        lt_of_le_of_ne le_sup_right (fun h => hnot (le_sup_left.trans h.ge))
      have := (dimE (Finsupp.single y 1 + ReducedDivisorOfFinset₃ T) (add_nonneg (hsing y) (Sd_nonneg T))).1
      have : FiniteDimensional k (↥(BoundedPoleForms k F (D + Finsupp.single y 1) ⊔ BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ T))) :=
        Submodule.finiteDimensional_of_le (sup_le hBL hAL)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      exact (Submodule.eq_of_le_of_finrank_le (sup_le hBL hAL) (by omega)).symm
  exact claim S

end O
end PadicSections
