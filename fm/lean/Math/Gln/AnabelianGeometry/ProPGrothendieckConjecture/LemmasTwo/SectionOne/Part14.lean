import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Multiplicative Function
open ProPGrothendieck.AbsoluteGenusZero (isLocallyConstant_padicInt_toZMod toZMod_eq_zero_iff_norm_lt_one₄)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
theorem mem_of_prod_ofFn_mem_of_others_mem₂ {D : Type} [Group D] (G : Subgroup D) : ∀ (n : ℕ) (f : Fin n → D) (z : Fin n), (∀ i, i ≠ z → f i ∈ G) → (List.ofFn f).prod ∈ G → f z ∈ G := by
  intro n
  induction n with
  | zero => exact fun _ z => z.elim0
  | succ n ih =>
    intro f z h m
    rw [List.ofFn_succ, List.prod_cons] at m
    induction z using Fin.cases with
    | zero =>
      refine (G.mul_mem_cancel_right (G.list_prod_mem fun x hx => ?_)).1 m
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact h _ (Fin.succ_ne_zero i)
    | succ z =>
      exact ih (fun i => f i.succ) z (fun i n => h _ fun e => n (Fin.succ_injective _ e)) ((G.mul_mem_cancel_left (h 0 (Fin.succ_ne_zero z).symm)).1 m)
variable {p : ℕ} [Fact p.Prime]
theorem topologicalClosure_marks_succAbove_eq_top {l : ℕ} {D : Type} [Group D] [TopologicalSpace D] [Pf D] (T : CuspidalExtension.ProPSurfaceGroup p 0 (l + 1) D) (z : Fin (l + 1)) (u : ℤ_[p]ˣ) :
    (Subgroup.closure (Set.range fun j : Fin l => T.c (z.succAbove j) (ofAdd u.1))).topologicalClosure = ⊤ := by
  set G := (Subgroup.closure (Set.range fun j : Fin l => T.c (z.succAbove j) (ofAdd u.1))).topologicalClosure with hG
  have cl : IsClosed (G : Set D) := Subgroup.isClosed_topologicalClosure _
  have a : ∀ j (t : ℤ_[p]), T.c (z.succAbove j) (ofAdd (t * u.1)) ∈ G := fun j t =>
    PadicInt.denseRange_natCast.induction_on (p := fun t : ℤ_[p] => T.c (z.succAbove j) (ofAdd (t * u.1)) ∈ G) t
      (cl.preimage ((T.c _).continuous_toFun.comp (continuous_ofAdd.comp (continuous_mul_const _)))) fun n => by
        rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
        exact pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_range_self j))) n
  have b : ∀ i, i ≠ z → T.c i (ofAdd 1) ∈ G := fun i n => by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq n
    simpa using a j (u⁻¹ : ℤ_[p]ˣ).1
  have c : T.c z (ofAdd 1) ∈ G := mem_of_prod_ofFn_mem_of_others_mem₂ G _ (fun i => T.c i (ofAdd 1)) z b (by
    have := T.one
    simp only [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, one_mul] at this
    rw [this]
    exact one_mem _)
  have d : Subgroup.closure (Set.range T.a ∪ Set.range T.b ∪ Set.range fun i => T.c i (ofAdd 1)) ≤ G := (Subgroup.closure_le _).2 (by
    rintro x ((⟨i, -⟩ | ⟨i, -⟩) | ⟨i, rfl⟩)
    · exact i.elim0
    · exact i.elim0
    · exact (em (i = z)).elim (fun e => e ▸ c) (b i))
  exact top_le_iff.1 fun x _ => cl.closure_subset_iff.2 d (T.dense x)
variable {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P}
theorem character_linear_on_padicLine {e : AbsoluteGenusZero.Cusp₂ S → ℤ_[p]} {ψ : P → ℤ_[p]} (h : AbsoluteGenusZero.IsCuspCharacter O e ψ) (f : Multiplicative ℤ_[p] →ₜ* P) (m : ∀ t, f t ∈ O) (t : ℤ_[p]) : ψ (f (ofAdd t)) = t * ψ (f (ofAdd 1)) := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun t : ℤ_[p] => ψ (f (ofAdd t)) = t * ψ (f (ofAdd 1))) t
    (isClosed_eq (h.1.comp_continuous (f.continuous_toFun.comp continuous_ofAdd) fun _ => m _) (continuous_mul_const _)) fun n => ?_
  induction n with
  | zero => simp [h.one]
  | succ n ih =>
    push_cast
    rw [ofAdd_add, map_mul, h.2.1 _ (m _) _ (m _), ih]
    ring
theorem exists_transversal_through_classes {T : Finset (AbsoluteGenusZero.Cusp₂ S)} (tv : AbsoluteGenusZero.IsCuspTransversal O T) {m : ℕ} (a : Fin m → AbsoluteGenusZero.Cusp₂ S) (h : ∀ j j', AbsoluteGenusZero.SameCuspClass O (a j) (a j') → j = j') : ∃ T', AbsoluteGenusZero.IsCuspTransversal O T' ∧ ∀ j, a j ∈ T' := by
  refine ⟨T.filter (fun b => ∀ j, ¬ AbsoluteGenusZero.SameCuspClass O b (a j)) ∪ Finset.univ.image a, fun c => ?_, fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ j))⟩
  by_cases x : ∃ j, AbsoluteGenusZero.SameCuspClass O c (a j)
  · obtain ⟨j, x⟩ := x
    refine ⟨a j, ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ j)), x⟩, fun b ⟨y, w⟩ => ?_⟩
    rcases Finset.mem_union.1 y with y | y
    · exact absurd (w.symm.trans x) ((Finset.mem_filter.1 y).2 j)
    · obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 y
      rw [h j' j (w.symm.trans x)]
  · obtain ⟨b, ⟨y, w⟩, un⟩ := tv c
    refine ⟨b, ⟨Finset.mem_union_left _ (Finset.mem_filter.2 ⟨y, fun j v => x ⟨j, w.trans v⟩⟩), w⟩, fun b' ⟨y', w'⟩ => ?_⟩
    rcases Finset.mem_union.1 y' with y' | y'
    · exact un b' ⟨(Finset.mem_filter.1 y').1, w'⟩
    · obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 y'
      exact absurd ⟨j', w'⟩ x
theorem character_eq_one_on_next_layer (k : AbsoluteGenusZero.LayerProperties S O) {T : Finset (AbsoluteGenusZero.Cusp₂ S)} (tv : AbsoluteGenusZero.IsCuspTransversal O T) {o : AbsoluteGenusZero.Cusp₂ S} (ho : o ∈ T) (i : T.erase o) (t : O →* Multiplicative (ZMod p)) (lc : IsLocallyConstant t)
    (ht : ∀ j : T.erase o, j ≠ i → ∀ y : O, y = AbsoluteGenusZero.gn O j.1 → t y = 1) (y : O) (hy : y.1 ∈ AbsoluteGenusZero.sb O i.1 o 1) : t y = 1 := by
  have fe := k.free T tv o ho
  have inj : ∀ a ∈ T, ∀ b ∈ T, AbsoluteGenusZero.SameCuspClass O a b → a = b := fun a ha b hb c => (tv a).unique ⟨ha, .rfl⟩ ⟨hb, c⟩
  have no : ∀ b : T.erase o, ¬ AbsoluteGenusZero.SameCuspClass O b.1 o := fun b c => (Finset.mem_erase.1 b.2).1 (inj _ (Finset.mem_erase.1 b.2).2 _ ho c)
  have q := k.ps i.1 o
  let w : ZMod p := toAdd (t ⟨_, fe.1 i⟩)
  let s : O →* Multiplicative (ZMod p) := MonoidHom.mk' (fun z => ofAdd (PadicInt.toZMod (AbsoluteGenusZero.ps O i.1 o z) * w)) fun x z => by
    rw [Subgroup.coe_mul, q.2.1 _ x.2 _ z.2, map_add, add_mul, ofAdd_add]
  have sl : IsLocallyConstant s :=
    (isLocallyConstant_padicInt_toZMod.comp_continuous (continuousOn_iff_continuous_domRestrict.1 q.1)).comp fun z => ofAdd (z * w)
  have pg : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by simp)
  have e : t = s := (fe.2 _ pg fun j => t ⟨_, fe.1 j⟩).unique ⟨lc, fun j z u => congrArg t (Subtype.ext u)⟩ ⟨sl, fun j z u => by
    show ofAdd (PadicInt.toZMod (AbsoluteGenusZero.ps O i.1 o z) * w) = _
    rw [u, q.2.2]
    by_cases c : j = i
    · subst c
      simp [AbsoluteGenusZero.dv, no j, AbsoluteGenusZero.SameCuspClass.rfl, w]
    · have : ¬ AbsoluteGenusZero.SameCuspClass O j.1 i.1 := fun d => c (Subtype.ext (inj _ (Finset.mem_erase.1 j.2).2 _ (Finset.mem_erase.1 i.2).2 d))
      simp [AbsoluteGenusZero.dv, no j, this, ht j c ⟨_, fe.1 j⟩ rfl]⟩
  have d := ((k.mem _ _ _ _).1 hy).2
  rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← toZMod_eq_zero_iff_norm_lt_one₄] at d
  rw [e]
  show ofAdd (PadicInt.toZMod (AbsoluteGenusZero.ps O i.1 o y) * w) = 1
  rw [d, zero_mul, ofAdd_zero]
end ProPGrothendieck.MotivicMarkedExtensions
