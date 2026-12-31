import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.RiemannRoch.Defs

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem rc_codim1 {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (W W' : Submodule K M) (β : M)
    (hW : W' = W ⊔ K ∙ β) (hβ : β ∉ W) (hf : FiniteDimensional K (M ⧸ W')) :
    FiniteDimensional K (M ⧸ W) ∧ Module.finrank K (M ⧸ W) = Module.finrank K (M ⧸ W') + 1 := by
  have hle : W ≤ W' := hW ▸ le_sup_left
  have hU1 : W'.map W.mkQ = K ∙ (W.mkQ β) := by
    rw [hW, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_singleton]
  have hne : W.mkQ β ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hβ
  let e := Submodule.quotientQuotientEquivQuotient W W' hle
  have hq : FiniteDimensional K ((M ⧸ W) ⧸ W'.map W.mkQ) := LinearEquiv.finiteDimensional e.symm
  have hfin : FiniteDimensional K (M ⧸ W) := by
    show Module.Finite K (M ⧸ W)
    rw [Module.finite_def]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker (W'.map W.mkQ).mkQ ?_ ?_
    · rw [Submodule.map_top, Submodule.range_mkQ]; exact Module.finite_def.mp hq
    · rw [Submodule.ker_mkQ, top_inf_eq, hU1]; exact Submodule.fg_span_singleton _
  refine ⟨hfin, ?_⟩
  have h1 := Submodule.finrank_quotient_add_finrank (W'.map W.mkQ)
  rw [LinearEquiv.finrank_eq e] at h1
  have h2 : Module.finrank K (W'.map W.mkQ) = 1 := by rw [hU1]; exact finrank_span_singleton hne
  omega

theorem rc_quot_top {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (W : Submodule K M) (h : W = ⊤) :
    FiniteDimensional K (M ⧸ W) ∧ Module.finrank K (M ⧸ W) = 0 := by
  have : Subsingleton (M ⧸ W) := Submodule.Quotient.subsingleton_iff.mpr h
  exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

variable (k) in
def rc_i : F →ₗ[k] functionFieldAdeles k F where
  toFun f := ⟨fun _ => f, by
    show {V : Place k F | f ∉ V.1}.Finite
    exact (ord_finite f).subset fun V hV => by
      rw [Function.mem_support]
      have := (mem_iff_ord V f).not.mp hV
      omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rc_A (D : Dv k F) : Submodule k (functionFieldAdeles k F) where
  carrier := {α | ∀ V : Place k F, α.1 V = 0 ∨ -D V ≤ ord V (α.1 V)}
  zero_mem' := fun _ => Or.inl rfl
  add_mem' := fun ha hb V => ord_add_ge V (ha V) (hb V)
  smul_mem' := fun c α ha V => by
    by_cases hc : c = 0
    · left; simp [hc]
    · rcases ha V with h | h
      · left; simp [h]
      · right
        show -D V ≤ ord V (c • α.1 V)
        rw [ord_smul V hc]; exact h

theorem rc_mem_A (D : Dv k F) (α : functionFieldAdeles k F) :
    α ∈ rc_A D ↔ ∀ V : Place k F, α.1 V = 0 ∨ -D V ≤ ord V (α.1 V) := Iff.rfl

def rc_W (D : Dv k F) : Submodule k (functionFieldAdeles k F) := rc_A D ⊔ LinearMap.range (rc_i k)

theorem rc_A_mono {D E : Dv k F} (h : D ≤ E) : rc_A D ≤ rc_A E := fun α ha V =>
  ((rc_mem_A D α).mp ha V).imp_right fun h' => le_trans (by have := h V; omega) h'

theorem rc_W_mono {D E : Dv k F} (h : D ≤ E) : rc_W D ≤ rc_W E := sup_le_sup_right (rc_A_mono h) _

theorem rc_i_mem (f : F) (E : Dv k F) : rc_i k f ∈ rc_A E ↔ f ∈ LL E := by
  rw [rc_mem_A]
  show (∀ V : Place k F, f = 0 ∨ -E V ≤ ord V f) ↔ f = 0 ∨ ∀ V : Place k F, -E V ≤ ord V f
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    · exact Or.inr fun V => (h V).resolve_left hf
  · rintro (h | h) V
    · exact Or.inl h
    · exact Or.inr (h V)

theorem rc_le_step (D : Dv k F) (P : Place k F) : D ≤ D + Finsupp.single P 1 := by
  classical
  intro V
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

theorem rc_split (D : Dv k F) (P : Place k F) {α γ : functionFieldAdeles k F} (hα : α ∈ rc_A (D + Finsupp.single P 1))
    (hγ : γ ∈ rc_A (D + Finsupp.single P 1)) (h0 : γ.1 P ≠ 0) (hP : ord P (γ.1 P) = -D P - 1) :
    ∃ c : k, α - c • γ ∈ rc_A D := by
  classical
  rw [rc_mem_A] at hα hγ
  have hαP : α.1 P = 0 ∨ -D P - 1 ≤ ord P (α.1 P) := by
    have := hα P
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    rcases this with h | h
    · exact Or.inl h
    · right; omega
  obtain ⟨c, hc⟩ := ord_value P h0 hP hαP
  refine ⟨c, (rc_mem_A D _).mpr fun V => ?_⟩
  show α.1 V - c • γ.1 V = 0 ∨ -D V ≤ ord V (α.1 V - c • γ.1 V)
  by_cases hV : V = P
  · subst hV
    rcases hc with h | h
    · exact Or.inl h
    · right; omega
  · have e : (D + Finsupp.single P 1 : Dv k F) V = D V := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hV, add_zero]
    have h1 := hα V
    have h2 := hγ V
    rw [e] at h1 h2
    rw [sub_eq_add_neg]
    apply ord_add_ge V h1
    rcases h2 with h | h
    · left; simp [h]
    · by_cases hc0 : c = 0
      · left; simp [hc0]
      · right; rw [ord_neg, ord_smul V hc0]; exact h

end
end AbsoluteGrothendieck.PicTorsionPairing
