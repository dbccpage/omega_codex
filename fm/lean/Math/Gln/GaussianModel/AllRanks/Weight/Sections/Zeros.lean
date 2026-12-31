import Gln.GaussianModel.AllRanks.Weight.Sections.ColengthZeros
import Gln.GaussianModel.MaassForms.Curve.Ideals
import Gln.GaussianModel.Foundations.Sheaves.Main

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Filter Sections

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Maass.Curve Ω G P} {v : C.Var}
  {B N X Y : Ω.Sub Unit} {m m' D D' ε : ℝ} {q : Maass.PPoint v.field Ω}

variable (v) in
def StableZeros (N B X : Ω.Sub Unit) (m D : ℝ) : Prop := ∀ Y, v.const Y → Y ≤ N → HasZeros v N B Y (m - D * (exc Y X / (rk N - rk B))) D

theorem StableZeros.self (h : StableZeros v N B X m D) (x : v.const X) (l : X ≤ N) : HasZeros v N B X m D := by simpa using h X x l

theorem StableZeros.mono (h : StableZeros v N B X m D) (b : v.Subbundle₃ B) (n : v.const N) (l : B < N) (p : m' ≤ m) (q : D ≤ D') : StableZeros v N B X m' D' :=
  fun Y y s => (h Y y s).mono b n l y le_rfl (sub_le_sub p (mul_le_mul_of_nonneg_right q (div_nonneg (exc_nonneg ..) (sub_nonneg.2 (rk_mono l.le))))) q

theorem Sections.point_words {F : SubField Ω} (q : Maass.PPoint F Ω) (x : F X) {R g} (d : Spaced R g) (o : On R X) (n k) :
    q (words g X n k) = words g (q X) n k := by
  have f a : F (perm (g a) X) := by simpa
  refine q.eq_of_ge (mem_words x) (atLeast_le_iff.2 fun t s c => ?_) (by rw [rk_words d o, rk_words d (q.on x o), q.rk_eq x])
  simp only [← q.map_perm _ x]
  exact (q.map_finsetInf f (d.copies.indep o o) t).ge.trans (q.mono (Class.finsetInf _ fun a _ => f a) (mem_words x) (inf_le_atLeast s c.ge))

theorem HasZeros.point (b : v.Subbundle₃ B) (x : v.field X) (f : q.Fixes v.const) (c : v.const Y) (l : Y ≤ q X) (e : B ⊔ Y = ⊤)
    (h : ∃ᶠ y in far G P, HasZeros v ⊤ B (v.val y X) m D) : HasZeros v ⊤ B Y m D := by
  obtain ⟨R, r, ob, ox, oy⟩ := Site.exists_large ((eventually_on B).and ((eventually_on X).and (eventually_on Y)))
  obtain ⟨g, d⟩ := exists_spaced r
  refine .of_top c (h.exists.elim fun _ h => h.nonneg) ob oy d fun n i => ?_
  have a : v.Subbundle₃ (join g B n) := bdl_join_of_bdl b
  refine (v.ht_le (v.mem_field_of_bdl (Class.inf _ a (bundle_of_const (mem_words c)))) ((eventually_ge_atTop 0).mono fun w p => ?_).frequently).2
  obtain ⟨T, t, rfl, j⟩ := v.exists_frame w (countable_upTo (g := g) (n := n) r)
  have dom : v.dom T (join g B n) := ⟨v.mem_field_of_bdl a, On.compl (on_join ob g n) j⟩
  have count {Z} (z : v.const Z) (o : On R Z) : exc (words g Z n (n - i) ⊓ T.K 0) (v.Γ T (join g B n)) =
      T.unit * (T.width * rk (words g Z n (n - i)) - v.h0 (join g B n ⊓ words g Z n (n - i)) T.width) := by
    have o := On.compl (on_words o g n (n - i)) j
    have s : v.dom T (words g Z n (n - i)) := ⟨v.const_le (mem_words z), o⟩
    rw [excess_eq_rank_sub_rank_inf₂, (On.indep_compl (T.on_K 0) o).symm.rk_inf, T.rk_K_of_le (by simpa), mul_sub _ _ (v.h0 ..), ← v.rk_Γ t (Class.inf _ dom s),
      v.Γ_inf t dom s, v.Γ_const t (mem_words z) o, inf_comm (v.Γ ..)]
    simp; ring
  have value {q : Maass.PPoint v.field Ω} (f : q.Fixes v.const) : exc (q (words g X n (n - i) ⊓ T.K 0)) (q (v.Γ T (join g B n))) =
      exc (words g (q X) n (n - i) ⊓ T.K 0) (v.Γ T (join g B n)) := by
    rw [q.map_inf_of_indep (mem_words x) (v.const_le (v.const_K_zero t)) (On.indep (on_words ox ..) (T.on_K 0) j.symm), point_words q x d ox,
      f.eq (v.const_K_zero t), f.eq (v.const_Γ ..)]
  have f₁ : v.field (words g X n (n - i) ⊓ T.K 0) := Class.inf _ (mem_words x) (v.const_le (v.const_K_zero t))
  have f₂ := v.const_le (v.const_Γ T (join g B n))
  have u := le_of_tendsto_of_frequently (b := T.unit * (T.width * (1 - rk (join g B n)) + (1 - rk B) ^ n * (n * (v.ht B / (1 - rk B) - m) + i * D)))
    (v.tendsto_excess_value f₁ f₂) <| h.mono fun y h => by
      have o := (v.val y).on x ox
      rw [value (v.fixes y), count h.const o, mul_le_mul_iff_right₀ T.unit_pos]
      nlinarith [v.le_ht (Class.inf _ a (bundle_of_const (mem_words (g := g) (n := n) (k := n - i) h.const))) T.width, h.words_le_top ob o d n i,
        rk_sup_add_inf (join g B n) (words g (v.val y X) n (n - i)), rk_le_one (join g B n ⊔ words g (v.val y X) n (n - i))]
  replace u := (excess_mono₃ (inf_le_inf_right _ (words_mono l le_rfl)) le_rfl).trans ((value f).ge.trans ((q.exc_value_le₂ f₁ f₂).trans u))
  rw [count c oy, mul_le_mul_iff_right₀ T.unit_pos] at u
  have s := rk_sup_add_inf (join g B n) (words g Y n (n - i))
  rw [join_sup_words d ob oy e (n.sub_le i), show rk (⊤ : Ω.Sub Unit) = 1 by simp] at s
  linear_combination u + T.width * s

theorem StableZeros.point (b : v.Subbundle₃ B) (n : v.const N) (l : B < N) (x : v.field X) (s : X ≤ N) (f : q.Fixes v.const) (c : v.const (q X))
    (e : B ⊔ q X = N) (h : ∀ y, v.Rational y → StableZeros v N B (v.val y X) m D) : StableZeros v N B (q X) m D := fun Y y t => by
  obtain ⟨N', n', i⟩ := v.rich.exists_isCompl (v.field_le_overfield_const (v.const_le n))
  obtain ⟨H, k, le, -, span, r⟩ := v.rich.exists_compl_in (v.field_le_overfield_const (v.const_le c)) y
  have z := Class.sup _ x (v.const_le k)
  refine ((HasZeros.compl_iff b n l.le n' i (Class.sup _ y c) (sup_le t (e ▸ le_sup_right))).1 ?_).mono b n l y le_sup_left le_rfl le_rfl
  refine .point (Class.sup _ b (bundle_of_const n')) (Class.sup _ z (v.const_le n')) f (Class.sup _ (Class.sup _ y c) n') ?_
    (by have := i.sup_eq_top; clear * - this e; order) ((Points.unbounded v.base).mono ?_)
  · have a : q X ⊔ q H ≤ q (X ⊔ H) := q.sup_le x (v.const_le k)
    have a' : q (X ⊔ H) ⊔ q N' ≤ q (X ⊔ H ⊔ N') := q.sup_le z (v.const_le n')
    rw [f.eq k] at a; rw [f.eq n'] at a'
    clear * - a a' span; order
  rintro w ⟨g, hg⟩
  have rat : v.Rational w := hg ▸ v.rational_base.smul g
  have sub : v.val w (X ⊔ H) ≤ N := ((v.val w).mono z (v.const_le n) (sup_le s (le.trans t))).trans (v.val_const w n).le
  have cz := v.const_val rat z
  have u := h w rat _ cz sub
  have eq : v.val w (X ⊔ H ⊔ N') = v.val w (X ⊔ H) ⊔ v.val w N' := (v.val w).map_sup_of_rk z (v.const_le n') <| by
    have := rk_sup_add_inf (v.val w (X ⊔ H)) N'
    rw [(i.disjoint.mono_left sub).eq_bot, rk_bot, add_zero, (v.val w).rk_eq z] at this
    exact (rk_sup_le ..).trans (by rw [← this]; exact (congrArg (rk <| _ ⊔ ·) (v.val_const w n')).ge)
  have ex : exc (v.val w (X ⊔ H)) (v.val w X) ≤ exc Y (q X) :=
    ((v.val w).exc_value_le₂ z x).trans ((excess_sup_le₂ ..).trans (by simpa [← r] using excess_le_rk₂ H X))
  have := u.nonneg
  have := sub_nonneg.2 (rk_mono l.le)
  rw [eq, v.val_const w n']
  exact (u.mono b n l cz le_rfl (by gcongr) le_rfl).compl b n l n' i

theorem Sections.K_lt {T : Frame Ω G P} {E : Divisor G P} (p : 0 < E.mass) (l : E.mass ≤ T.width) : T.K E < T.K 0 :=
  (T.K_le E).lt_of_ne fun e => by
    have := congrArg rk e
    rw [T.rk_K_of_le l, T.rk_K_of_le (by simpa using p.le.trans l)] at this
    simp [p.ne', T.unit_pos.ne'] at this

open Sheaf in
theorem stableZeros_K (top : ∀ ⦃ι : Type⦄ [Finite ι] (A : Ω.Sub ι), v.field A) (ψ : Profile G) (p : 0 < ε) :
    ∀ᶠ α in thin G, ∀ T ∈ v.frames, ψ.mass + α.mass ≤ T.width → ∀ y, v.Rational y →
      StableZeros v (T.K 0) (T.K (α.about v.pt)) (T.K (ψ.about y)) (ψ.mass - ε) ψ.mass := by
  replace top : v.field = ⊤ := top_unique fun _ _ A _ => top A
  let _ := Slopes.world top
  have W : v.IsFunctionFieldOf := Slopes.functionFieldOfVariable top
  filter_upwards [Ideals.thin_vanishes W (.about ψ) p, thin_mass_pos] with α h pos T t w y r
  obtain ⟨A, le, mass, z⟩ := h _ ⟨y, rfl⟩ (r.div ψ)
  have b := v.subbundle_kernel t α
  have n := v.const_K_zero t
  have l := K_lt (T := T) (E := α.about v.pt) (by simpa) (by simp; linarith [ψ.mass_nonneg])
  have deg := W.divisorDegree_div ((r.div ψ).mono le)
  have j := v.disjoint_about (r.div ψ) α
  refine .mono (m := A.mass) (fun Y => hasZeros_len W b n l (v.const_K t (r.div ψ)) (W.div_nonneg A) ?_ ?_) b n l (by simpa using mass)
    (by simpa [deg] using Divisor.mass_mono le)
  · rw [← T.K_inf ((Divisor.mass_mono (sup_le le_self_add le_add_self)).trans (by simp; linarith)), j.eq_bot]; rfl
  have i := sheaf_mono (W.neutral_iff.2 n).1 l.le
  replace z := z T t
  rw [show sheaf (T.K (α.about v.pt)) ⊔ sheaf (T.K (ψ.about y)) ⊔ ideal (W.div A) = sheaf (T.K (α.about v.pt)) ⊔ ideal (W.div A) by clear * - z; order,
    len, ← sup_assoc, sup_eq_left.2 i, height_sheaf_sup_ideal (W.div_nonneg A) (W.bdl_iff.2 b), height_sheaf_sup_ideal (W.div_nonneg A) (W.neutral_iff.2 n).1, deg]
  linarith

theorem stableZeros_point (top : ∀ ⦃ι : Type⦄ [Finite ι] (A : Ω.Sub ι), v.field A) (ψ : Profile G) (p : 0 < ε) :
    ∀ᶠ α in thin G, ∀ T ∈ v.frames, ψ.mass + α.mass ≤ T.width → ∀ (y : Maass.PPoint v.field Ω) X, y.Fixes v.const → y (T.K (ψ.about v.pt)) = X →
      v.const X → T.K (α.about v.pt) ⊔ X = T.K 0 → StableZeros v (T.K 0) (T.K (α.about v.pt)) X (ψ.mass - ε) ψ.mass := by
  filter_upwards [stableZeros_K top ψ p, thin_mass_pos] with α h pos T t w y X f e c s
  subst e
  exact .point (v.subbundle_kernel t α) (v.const_K_zero t) (K_lt (by simpa) (by simp; linarith [ψ.mass_nonneg])) (top _) (T.K_le _) f c s
    (by simpa only [v.val_K _ t] using h T t w)

end Grand
