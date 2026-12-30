import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part04

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
open Polynomial
variable {K T I : Type} [Field K]

def rq (ρ : K →+* ℂ) (S : I ↪ K) (g : K[X][X]) : C(PlaneCurveOverLine ρ S g, PuncturedLine (cf ρ S)) :=
  ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩

abbrev sp (ρ : K →+* ℂ) (z : ℂ) (A : K[X][X]) : ℂ[X] := A.map (eval₂RingHom ρ z)

theorem evalEval_map_eq_eval_specialize (ρ : K →+* ℂ) (z y : ℂ) (A : K[X][X]) :
    (A.map (mapRingHom ρ)).evalEval z y = (sp ρ z A).eval y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, sp, evalEval_add] at *
  | monomial n a => simp [sp, evalEval, ← C_mul_X_pow_eq_monomial, eval_map]

theorem eval_specialize_algebraMap (ρ : K →+* ℂ) (z : ℂ) (c : K) (A : K[X][X]) :
    (sp ρ z A).eval (ρ c) = (A.eval (C c)).eval₂ ρ z := by
  have := eval₂_at_apply (p := A) (eval₂RingHom ρ z) (C c)
  simpa [sp, eval_map] using this

theorem specialize_eq_map_evalRingHom (ρ : K →+* ℂ) (u : K) (A : K[X][X]) : sp ρ (ρ u) A = (A.map (evalRingHom u)).map ρ := by
  rw [Polynomial.map_map]; ext; simp

theorem continuous_coeff_specialize (ρ : K →+* ℂ) (A : K[X][X]) (k : ℕ) : Continuous fun z => (sp ρ z A).coeff k := by
  simp only [sp, coeff_map, coe_eval₂RingHom]; exact Polynomial.continuous_eval₂ _ _

structure Side (ρ : K →+* ℂ) (S : I ↪ K) (g A D : K[X][X]) (Z : T → K[X]) (z : K[X]) (c : K) where
  τ : C(PuncturedLine (cf ρ S), PlaneConfiguration T)
  U : C(PuncturedLine (cf ρ S), M (Option T))
  U' : C(PuncturedLine (cf ρ S), M (Option T))
  p0 : ∀ x, RationalMapCover (τ x) (sp ρ x.1 A) (sp ρ x.1 D)
  p1 : ∀ y : PlaneCurveOverLine ρ S g, RationalMapCover (τ y.1.1) (sp ρ y.1.1.1 A) (sp ρ y.1.1.1 D)
  hτ : ∀ x t, (τ x).1 t = (Z t).eval₂ ρ x.1
  hU : Rep U fun x o => (o.elim (A.eval (C c)) fun t => Z t * D.eval (C c) : K[X]).eval₂ ρ x.1
  hU' : Rep U' fun x o => (o.elim z Z : K[X]).eval₂ ρ x.1
  h0 : ∀ x, (p0 x).1.2 = ρ c
  h1 : ∀ y, (p1 y).1.2 = y.1.2 ∧ (p1 y).1.1.1 = z.eval₂ ρ y.1.1.1
  key : ∀ y y' : PlaneCurveOverLine ρ S g, ∀ q ∈ P y y', ∀ b ∈ P (p0 y.1.1) (p1 y),
    (∃ b' ∈ P (p0 y'.1.1) (p1 y'), profinitePathMap U' (profinitePathMap (rq ρ S g) q) * profinitePathMap ((inc _).comp (RationalMapCover.pr _ _ _)) b =
      profinitePathMap ((inc _).comp (RationalMapCover.pr _ _ _)) b' * profinitePathMap U (profinitePathMap (rq ρ S g) q)) ∧
    ∀ x : RationalMapCover (τ y'.1.1) (sp ρ y'.1.1.1 A) (sp ρ y'.1.1.1 D), x.1.1 = (p1 y').1.1 → ∀ b' ∈ P (p0 y'.1.1) x,
      profinitePathMap U' (profinitePathMap (rq ρ S g) q) * profinitePathMap ((inc _).comp (RationalMapCover.pr _ _ _)) b =
        profinitePathMap ((inc _).comp (RationalMapCover.pr _ _ _)) b' * profinitePathMap U (profinitePathMap (rq ρ S g) q) → x.1.2 = y'.1.2

theorem side_ex (B : Base) (sq : EquivariantTuples.PartnerSquare) (b3 : B3) [Fintype T] [Nontrivial T] (ρ : K →+* ℂ) (S : I ↪ K)
    {g A D : K[X][X]} {Z : T → K[X]} {z Δ : K[X]} (c : K) (h : Cert g A D Z z Δ)
    (ok : ∀ x : PuncturedLine (cf ρ S), Δ.eval₂ ρ x.1 ≠ 0 ∧ (D.eval (C c)).eval₂ ρ x.1 ≠ 0 ∧
      (∀ t, (A.eval (C c) - Z t * D.eval (C c)).eval₂ ρ x.1 ≠ 0) ∧
      Function.Injective fun o : Option T => (o.elim z Z : K[X]).eval₂ ρ x.1) :
    Nonempty (Side ρ S g A D Z z c) := by
  have ce : ∀ p : K[X], Continuous fun x : PuncturedLine (cf ρ S) => p.eval₂ ρ x.1 := fun p =>
    (Polynomial.continuous_eval₂ p ρ).comp continuous_subtype_val
  let τ : C(PuncturedLine (cf ρ S), PlaneConfiguration T) := ⟨fun x => ⟨fun t => (Z t).eval₂ ρ x.1, fun t t' e =>
    Option.some.inj ((ok x).2.2.2 (a₁ := some t) (a₂ := some t') e)⟩,
    (continuous_pi fun t => ce (Z t)).subtype_mk _⟩
  have n0 : ∀ x : PuncturedLine (cf ρ S), (A.eval (C c)).eval₂ ρ x.1 / (D.eval (C c)).eval₂ ρ x.1 ∉ Set.range (τ x).1 := by
    rintro x ⟨t, e⟩
    refine (ok x).2.2.1 t ?_
    have e' : (Z t).eval₂ ρ x.1 = _ := e
    rw [eval₂_sub, eval₂_mul, e', div_mul_cancel₀ _ (ok x).2.1, sub_self]
  have n1 : ∀ x : PuncturedLine (cf ρ S), z.eval₂ ρ x.1 ∉ Set.range (τ x).1 := by
    rintro x ⟨t, e⟩
    exact Option.some_ne_none t ((ok x).2.2.2 (a₁ := some t) (a₂ := none) e)
  let w : C(PuncturedLine (cf ρ S), PuncturedLineFamily τ) := ⟨fun x => ⟨(x, _), n0 x⟩,
    (continuous_id.prodMk ((ce _).div (ce _) fun x => (ok x).2.1)).subtype_mk _⟩
  let w' : C(PuncturedLine (cf ρ S), PuncturedLineFamily τ) := ⟨fun x => ⟨(x, _), n1 x⟩, (continuous_id.prodMk (ce _)).subtype_mk _⟩
  have r0 : ∀ x : PuncturedLine (cf ρ S), (sp ρ x.1 A - C (w x).1.2 * sp ρ x.1 D).eval (ρ c) = 0 := fun x => by
    rw [eval_sub, eval_mul, eval_C, eval_specialize_algebraMap, eval_specialize_algebraMap]
    exact sub_eq_zero.2 (div_mul_cancel₀ _ (ok x).2.1).symm
  have r1 : ∀ y : PlaneCurveOverLine ρ S g, (sp ρ y.1.1.1 A - C (w' y.1.1).1.2 * sp ρ y.1.1.1 D).eval y.1.2 = 0 := fun y => by
    obtain ⟨k, hk⟩ := h.dvd
    have := congrArg (fun p => (sp ρ y.1.1.1 p).eval y.1.2) hk
    simp only [sp, Polynomial.map_mul, Polynomial.map_sub, map_C, eval_mul (p := g.map _)] at this
    rw [← evalEval_map_eq_eval_specialize, y.2, zero_mul] at this
    exact this
  have hi : ∀ x g', profinitePathMap (PuncturedLineFamily.up τ) (profinitePathMap (PuncturedLineFamily.fib τ x) g') = profinitePathMap (inc (τ x)) g' := fun x g' => by
    rw [← profinitePathMap_comp]; rfl
  refine ⟨⟨τ, (PuncturedLineFamily.up τ).comp w, (PuncturedLineFamily.up τ).comp w', fun x => ⟨(⟨_, n0 x⟩, ρ c), r0 x⟩,
    fun y => ⟨(⟨_, n1 y.1.1⟩, y.1.2), r1 y⟩, fun _ _ => rfl, fun x => ?_, fun x => ?_, fun _ => rfl,
    fun _ => ⟨rfl, rfl⟩, fun y y' q hq b hb => ?_⟩⟩
  · have e : (fun o : Option T => (o.elim (A.eval (C c)) fun t => Z t * D.eval (C c) : K[X]).eval₂ ρ x.1) =
        fun o => (D.eval (C c)).eval₂ ρ x.1 * (lineToConf (τ x) ⟨_, n0 x⟩).1 o + 0 := by
      funext o; cases o with
      | none => exact ((add_zero _).trans (mul_div_cancel₀ _ (ok x).2.1)).symm
      | some t => exact (eval₂_mul _ _).trans ((mul_comm _ _).trans (add_zero _).symm)
    refine ⟨⟨_, ?_⟩, rfl, Quotient.sound ⟨_, 0, (ok x).2.1, congrFun e⟩⟩
    rw [e]
    exact fun o o' k => (lineToConf (τ x) ⟨_, n0 x⟩).2 (mul_left_cancel₀ (ok x).2.1 (add_right_cancel k))
  · refine ⟨lineToConf (τ x) ⟨_, n1 x⟩, funext fun o => ?_, rfl⟩
    cases o <;> rfl
  obtain ⟨β, hβ, e⟩ := sq B _ T τ w w' (fun _ => rfl) (fun _ => rfl) y.1.1 y'.1.1 ⟨_, n0 _⟩ ⟨_, n1 _⟩ ⟨_, n0 _⟩
    ⟨_, n1 _⟩ rfl rfl rfl rfl _ (P.map (rq ρ S g) hq) _ (P.map (RationalMapCover.pr _ _ _) hb)
  obtain ⟨⟨x1, e1, b', hb', e2⟩, hu⟩ := f2_holds B _ _ T τ (fun x => sp ρ x.1 A) (fun x => sp ρ x.1 D) D.natDegree
    (fun k => ⟨(continuous_coeff_specialize ρ A k).comp continuous_subtype_val, (continuous_coeff_specialize ρ D k).comp continuous_subtype_val⟩)
    (fun u => (b3 K T g A D Z z Δ h (eval₂RingHom ρ u.1.1.1) (ok _).1).2.2 _ fun t k => u.2 ⟨t, k.symm⟩)
    w w' (ρ c) (rq ρ S g) ⟨fun y => y.1.2, continuous_snd.comp continuous_subtype_val⟩ (fun _ => rfl)
    (fun _ => rfl) r0 r1 y y' ⟨(⟨_, n0 _⟩, ρ c), r0 _⟩ ⟨(⟨_, n1 _⟩, y.1.2), r1 y⟩ ⟨(⟨_, n0 _⟩, ρ c), r0 _⟩
    ⟨_, n1 _⟩ rfl rfl rfl rfl rfl rfl rfl q hq b hb β hβ e
  have e3 := congrArg (profinitePathMap (PuncturedLineFamily.up τ)) e
  rw [map_mul, map_mul, hi, hi] at e3
  simp only [profinitePathMap_comp]
  constructor
  · have : x1 = ⟨(⟨_, n1 y'.1.1⟩, y'.1.2), r1 y'⟩ := Subtype.ext (Prod.ext e1 (hu x1 e1 ⟨b', hb', e2⟩))
    subst this
    exact ⟨b', hb', e3.trans (by rw [← e2]; rfl)⟩
  · intro x hx b2 hb2 e4
    refine hu x hx ⟨b2, hb2, ?_⟩
    have m := P.map (RationalMapCover.pr _ _ _) hb2
    refine (B.ex T (τ y'.1.1) ⟨_, n0 _⟩ ⟨_, n1 _⟩).injOn (hx ▸ m) hβ (mul_right_cancel (e4.symm.trans e3))

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
