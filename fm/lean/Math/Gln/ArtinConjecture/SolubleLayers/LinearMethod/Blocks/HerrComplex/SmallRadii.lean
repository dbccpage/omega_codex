import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.InertiaGenerator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.Fredholm
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.HerrComplex
open Tate Ann FrobeniusEquationRadii
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J I' J' E : Ivl} {R S n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [hS : Coef p S] [Fintype n] [DecidableEq n] {ρ : ContinuousWeilRep K R n} {Φ v w : weil K} {γ : inertia K}

theorem ivl (a b : ℝ) (h : a ≤ b := by linarith) : ∃ I : Ivl, I.fst = a ∧ I.snd = b := ⟨⟨(a, b), h⟩, rfl, rfl⟩
theorem ile (a : J.fst ≤ I.fst := by linarith) (b : I.snd ≤ J.snd := by linarith) : I ≤ J := ⟨a, b⟩

variable (ρ) in
theorem split (h : I ≤ J) (h' : I ≤ J') (e : I.snd = J.snd) (e' : I.fst = J'.fst) : ∃ (a : D I ρ →L[R] D J ρ) (b : D I ρ →L[R] D J' ρ),
    ∀ x, mv ρ 1 J I (fits_one h) (a x) + mv ρ 1 J' I (fits_one h') (b x) = x := by
  obtain ⟨a, b, k⟩ := Ann.exists_split (p := p) (R := R) h h' e e'
  obtain ⟨P, -, H⟩ := exists_means (J ⊔ J') ρ
  obtain ⟨Q, q1, q2⟩ := H I (le_sup_of_le_left h)
  have ex {E} (l : I ≤ E) (l' : E ≤ J ⊔ J') (a : Ann p R I →L[R] Ann p R E) :
      ∃ A : D I ρ →L[R] D E ρ, ∀ x, mv ρ 1 E I (fits_one l) (A x) = Q fun i => res l (a (x.1 i)) := by
    obtain ⟨T, -, t⟩ := H E l'
    have c := congrFun (denseRange_periodRestrict.equalizer (mv ρ 1 E I (fits_one l) ∘L T).continuous (Q ∘L op ρ 1 E I (fits_one l)).continuous (funext fun x => by simp [t, q2]))
    simp only [ContinuousLinearMap.comp_apply, op_one] at c
    exact ⟨T ∘L .piMap (fun _ => a) ∘L (D I ρ).subtypeL, fun x => c _⟩
  obtain ⟨A, eA⟩ := ex h le_sup_left a
  obtain ⟨B, eB⟩ := ex h' le_sup_right b
  exact ⟨A, B, fun x => by rw [eA, eB, ← map_add]; exact (congrArg Q (funext fun i => (k _).1)).trans (q1.eq x)⟩

variable {X : Type} [NormedAddCommGroup X] [Module R X]

theorem glue (h : I ≤ J) (h' : I ≤ J') (l : J ≤ E) (s : J ⊔ J' = E) (u : X →L[R] D J ρ) (v : X →L[R] D J' ρ)
    (e : ∀ x, mv ρ 1 J I (fits_one h) (u x) = mv ρ 1 J' I (fits_one h') (v x)) : ∃ w : X →L[R] D E ρ, ∀ x, u x = mv ρ 1 E J (fits_one l) (w x) := by
  subst s
  simp only [Subtype.ext_iff, coe_mv, op_one] at e
  choose z a b using fun x i => Ann.exists_glue h h' (congrFun (e x) i)
  have k (x) : op ρ 1 _ J (fits_one l) (z x) = (u x).1 := by rw [op_one]; exact funext (a x)
  have c : Continuous z := continuous_pi fun i => by
    rw [← (AddMonoidHomClass.isometry_of_norm ((res (p := p) (R := R) l).prod (res (le_sup_right (a := J) (b := J')))) AnnulusFontaineMap.norm_sup).comp_continuous_iff]
    exact (((continuous_apply i).comp u.continuous.subtype_val).prodMk ((continuous_apply i).comp v.continuous.subtype_val)).congr fun x => (Prod.ext (a x i) (b x i)).symm
  have inj := op_inj (ρ := ρ) (fits_one l)
  have m (x) : z x ∈ D _ ρ := fun g q => inj (by simpa [← k, inertiaTwist_eq_op] using (u x).2 g q)
  exact ⟨ContinuousLinearMap.codRestrict ⟨⟨⟨z, fun _ _ => inj (by simp [k])⟩, fun _ _ => inj (by simp [k])⟩, c⟩ _ m, fun x => Subtype.ext (by rw [coe_mv, ← k]; rfl)⟩

section
variable (h : Fund Φ I J) (h' : Fund Φ I' J') (e1 : I'.fst = I.fst - deg Φ.1) (e2 : I'.snd = I.snd + deg Φ.1) (l : I ≤ I') (l' : J ≤ J')
include h h' e1 e2

omit l l' in
theorem inner : Tate.Inner I I' ∧ Tate.Inner J J' := by
  have d : (0 : ℝ) < deg Φ.1 := Int.cast_pos.2 h.frob.1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.fst, h.snd, h'.fst, h'.snd]

theorem extend (u : X →L[R] D J ρ) (v : X →L[R] D I' ρ) (e : ∀ x, mv ρ 1 I' I (fits_one l) (v x) = mv ρ Φ J I (fits h) (u x) - mv ρ 1 J I (fits_one h.le) (u x)) :
    ∃ w : X →L[R] D J' ρ, ∀ x, u x = mv ρ 1 J' J (fits_one l') (w x) := by
  have d : (0 : ℝ) < deg Φ.1 := Int.cast_pos.2 h.frob.1
  have := h.fst; have := h.snd; have := h'.fst; have := h'.snd; have := I.2
  obtain ⟨A, a1, a2⟩ := ivl I'.fst I.snd
  obtain ⟨B, b1, b2⟩ := ivl (I.fst + deg Φ.1) I'.snd
  obtain ⟨C, c1, c2⟩ := ivl I.fst J'.snd
  obtain ⟨a, ea⟩ := glue (J' := A) (E := I') h.le ile ile (by ext <;> simp <;> grind) u (mv ρ Φ J A ∘L u - mv ρ 1 I' A ∘L v) (by simp [e])
  obtain ⟨b, eb⟩ := glue (I := B) (J' := C) ile ile h'.le (by ext <;> simp <;> grind) a (mv ρ Φ⁻¹ I' C ∘L (v + a)) fun x => by
    have := congrArg (mv ρ Φ⁻¹ I B) (e x)
    rw [mv_mv] at this
    simp only [mul_one] at this
    simp [this, ea]
  exact ⟨b, by simp [ea, eb]⟩

variable (ρ γ) in
theorem equ : (sq ρ γ h').SquareEquivalence (sq ρ γ h) (mv ρ 1 J' J (fits_one l')) (mv ρ 1 I' I (fits_one l)) := by
  refine ⟨ContinuousLinearMap.ext (del_mv _), ContinuousLinearMap.ext (del_mv _), ContinuousLinearMap.ext (by simp), mv_inj _, ?_, fun u v e => ?_⟩
  · have d : (0 : ℝ) < deg Φ.1 := Int.cast_pos.2 h.frob.1
    have := h.fst; have := h.snd; have := I.2
    obtain ⟨A, a1, a2⟩ := ivl (I'.fst - deg Φ.1) I.snd
    obtain ⟨B, b1, b2⟩ := ivl I.fst (I'.snd + deg Φ.1)
    obtain ⟨a, b, e⟩ := split ρ (I := I) (J := A) (J' := B) ile ile a2.symm b1.symm
    refine ⟨mv ρ Φ⁻¹ A J ∘L a - mv ρ 1 B J ∘L b, mv ρ Φ⁻¹ A I' ∘L a + mv ρ Φ B I' ∘L b, ContinuousLinearMap.ext fun x => Eq.trans ?_ (e x)⟩
    simp; abel
  · obtain ⟨w, k⟩ := extend h h' e1 e2 l l' u v fun x => (e x).symm
    exact ⟨w, fun x => ⟨(k x).symm, mv_inj (fits_one l) (by rw [← e, k]; simp)⟩⟩
end

theorem exists_fund (h : IsFrob Φ) (I : Ivl) : ∃ J, Fund Φ I J :=
  (ivl I.fst (I.snd + deg Φ.1) (le_add_of_le_of_nonneg I.2 (Int.cast_pos.2 h.1).le)).imp fun _ e => ⟨h, e.1, e.2⟩

variable (ρ) in
theorem exists_fund_res [FiniteDimensional ℚ_[p] K] (G : Gen γ) (f : IsFrob Φ) :
    ∃ (I J : Ivl) (h : Fund Φ I J) (a b c : ℕ), Nonempty (Res (sq ρ γ h).d₀ (sq ρ γ h).d₁ a b c) := by
  have := isTate p R; have := hR.complete
  have d : (0 : ℝ) < deg Φ.1 := Int.cast_pos.2 f.1
  obtain ⟨s, fr⟩ := fredholm ρ γ G.inf
  have k {I J} (i : Tate.Inner I J) (l : J.snd ≤ s) : Kills (del J ρ γ) (del I ρ γ) (mv ρ 1 J I (fits_one i.le)) := by
    have r (x : D J ρ) : (mv ρ 1 J I (fits_one i.le) x).1 = vectorRestrictCLM p R n i.le x.1 := by rw [coe_mv, op_one]; rfl
    obtain ⟨⟨h, k, c, e⟩, h', k', c', e'⟩ := fr I J i l
    exact ⟨⟨h, k, c, ContinuousLinearMap.ext fun x => Subtype.ext (by simp [r, ← e, coe_del])⟩,
      h' ∘L (D J ρ).subtypeL, k', c', ContinuousLinearMap.ext fun x => Subtype.ext (by simp [r, ← e', coe_del])⟩
  obtain ⟨E, e0, -, -, e⟩ := exists_exhaust (.pure (s - 3 * deg Φ.1)) d
  choose J h using fun k => exists_fund f (E k)
  have i (k : ℕ) := inner (h k) (h (k + 1)) (e k).1 (e k).2
  have q (k : ℕ) := equ ρ γ (h k) (h (k + 1)) (e k).1 (e k).2 (i k).1.le (i k).2.le
  have l : (J (1 + 1)).snd ≤ s := by rw [(h _).snd, (e 1).2, (e 0).2, e0]; simp; linarith
  have l' := (h _).le.2.trans l
  exact ⟨_, _, _, Sq.exists_res (q 1) (q 0) (k (i 1).2 l) (k (i 1).1 l') (k (i 0).1 ((i 1).1.2.le.trans l'))⟩

end ArtinSoluble.L.Blk.HerrComplex
