import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.CliffordLinearSystemDegree

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Finsupp
variable {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] {A B D F G : Dv k M}
def isBasePointFree (A : Dv k M) : Prop := ∀ P, dm k (LL (A - single P 1)) < dm k (LL A)
theorem divisor_sub_single_le₂ (A : Dv k M) (P) : A - single P 1 ≤ A := sub_le_self _ (cl_single_apply_nonneg P)
theorem dim_riemannRochSpace_le_sub_single_add_one (A : Dv k M) (P) : dm k (LL A) ≤ dm k (LL (A - single P 1)) + 1 := by
  have := dim_riemannRoch_add_single_le (A - single P 1) P; rwa [sub_add_cancel] at this
theorem riemannRochSpace_eq_of_le_of_dim_le (l : A ≤ B) (h : dm k (LL B) ≤ dm k (LL A)) : RiemannRochSubspace₄ A = RiemannRochSubspace₄ B := have := riemannRochSpace_finiteDimensional B; Submodule.eq_of_le_of_finrank_le (riemannRochSpace_mono₁₁ l) h
theorem dim_riemannRochSpace_lt_of_ne (l : A ≤ B) (h : RiemannRochSubspace₄ A ≠ RiemannRochSubspace₄ B) : dm k (LL A) < dm k (LL B) := not_le.1 (mt (riemannRochSpace_eq_of_le_of_dim_le l) h)
theorem not_mem_LS_sub_single_iff {s P} (a : s ∈ RiemannRochSubspace₄ A) : s ∉ RiemannRochSubspace₄ (A - single P 1) ↔ s ≠ 0 ∧ ord P s = -A P := by
  classical
  rw [mem_riemannRochSpace_iff₆] at a ⊢
  refine ⟨fun n => ⟨mt .inl n, by_contra fun e => n (a.imp_right fun a V => ?_)⟩, fun ⟨b, c⟩ o => by simpa [c] using o.resolve_left b P⟩
  have := a V
  rw [Finsupp.sub_apply, single_apply]
  split_ifs with v <;> [subst v; skip] <;> omega
theorem exists_ord_eq_neg_of_basePointFree (a : isBasePointFree A) (S : Finset (Place k M)) : ∃ t ∈ RiemannRochSubspace₄ A, ∀ P ∈ S, t ≠ 0 ∧ ord P t = -A P := by
  obtain ⟨t, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun P : S => (RiemannRochSubspace₄ (A - single P.1 1)).submoduleOf (RiemannRochSubspace₄ A)) fun P e =>
    (a P).ne (congrArg (fun W : Submodule k M => Module.finrank k W) ((riemannRochSpace_mono₁₁ (divisor_sub_single_le₂ A P)).antisymm (Submodule.submoduleOf_eq_top.1 e)))
  exact ⟨t, t.2, fun P o => (not_mem_LS_sub_single_iff t.2).1 (h ⟨P, o⟩)⟩
theorem basePointFree_add (a : isBasePointFree A) (b : isBasePointFree B) : isBasePointFree (A + B) := fun P => dim_riemannRochSpace_lt_of_ne (divisor_sub_single_le₂ _ _) fun e => by
  obtain ⟨⟨s, s1, s2⟩, t, t1, t2⟩ := And.intro (exists_ord_eq_neg_of_basePointFree a {P}) (exists_ord_eq_neg_of_basePointFree b {P})
  obtain ⟨⟨s2, s3⟩, t2, t3⟩ := And.intro (s2 P (by simp)) (t2 P (by simp))
  have m : s * t ∈ RiemannRochSubspace₄ (A + B) := (mem_riemannRochSpace_iff₆ ..).2 (.inr fun V => by
    rw [ord_mul V s2 t2, Finsupp.add_apply, neg_add]; exact add_le_add (((mem_riemannRochSpace_iff₆ ..).1 s1).resolve_left s2 V) (((mem_riemannRochSpace_iff₆ ..).1 t1).resolve_left t2 V))
  exact (not_mem_LS_sub_single_iff m).2 ⟨mul_ne_zero s2 t2, by rw [ord_mul P s2 t2, s3, t3, Finsupp.add_apply, neg_add]⟩ (e.ge m)
theorem dim_riemannRochSpace_sub_add_le_of_inf_eq_zero (D : Dv k M) (h : F ⊓ G = 0) : dm k (LL (D - F)) + dm k (LL (D - G)) ≤ dm k (LL (D - F - G)) + dm k (LL D) := by
  convert cl_lat (D - F) (D - G) using 4 <;> ext V <;> have := DFunLike.congr_fun h V <;> simp only [inf_apply, sup_apply, Finsupp.sub_apply, Finsupp.zero_apply] at * <;> omega
theorem two_mul_dm_le_add_pencil (a : isBasePointFree A) (D : Dv k M) : 2 * dm k (LL D) ≤ dm k (LL (D - A)) + dm k (LL (D + A)) := by
  classical
  obtain ⟨P⟩ := exists_place (k := k) (F := M)
  obtain ⟨s, s1, s2⟩ := (dim_riemannRoch_pos_iff A).1 (Nat.zero_lt_of_lt (a P))
  obtain ⟨t, t1, t2⟩ := exists_ord_eq_neg_of_basePointFree a (insert P (A + dv k s).support)
  have t0 := (t2 P (by simp)).1
  have := dim_riemannRochSpace_sub_add_le_of_inf_eq_zero (F := A + dv k s) (G := A + dv k t) (D + A + dv k s + dv k t) (Finsupp.ext fun V => by
    have := s2 V
    have := ((mem_riemannRochSpace_iff₆ ..).1 t1).resolve_left t0 V
    have := fun o => (t2 V (Finset.mem_insert_of_mem (mem_support_iff.2 o))).2
    simp only [inf_apply, Finsupp.add_apply, principal_divisor_apply_eq_ord, Finsupp.zero_apply] at *; omega)
  rw [show D + A + dv k s + dv k t - (A + dv k s) = D + dv k t by abel, show D + A + dv k s + dv k t - (A + dv k t) = D + dv k s by abel, add_sub_add_right_eq_sub] at this
  simp only [dim_riemannRoch_add_principal _ s1, dim_riemannRoch_add_principal _ t0] at this
  omega
theorem exists_point_inf_eq_zero_of_basePointFree (a : isBasePointFree D) (b : 2 ≤ dm k (LL D)) (g : 0 ≤ G) : ∃ Q, ∀ F, single Q 1 ≤ F → dm k (LL D) ≤ dm k (LL (D - F)) + 1 → F ⊓ G = 0 := by
  classical
  have := infinite_places (k := k) (F := M)
  choose s s1 s2 using fun R => (dim_riemannRoch_pos_iff (D - single R 1)).1 (by have := dim_riemannRochSpace_le_sub_single_add_one D R; omega)
  obtain ⟨Q, q⟩ := Infinite.exists_notMem_finset (G.support.biUnion fun R => (D + dv k (s R)).support)
  refine ⟨Q, fun F l h => Finsupp.ext fun R => by_contra fun n => ?_⟩
  have f := fun V => (cl_single_apply_nonneg Q V).trans (l V)
  have ⟨u, v⟩ := And.intro (f R) (g R)
  simp only [inf_apply, Finsupp.zero_apply] at n v
  have := ((mem_riemannRochSpace_iff₆ ..).1 ((riemannRochSpace_eq_of_le_of_dim_le (sub_le_sub_left (a := single R 1) (b := F) (fun V => by rw [single_apply]; split_ifs with e <;> [subst e; exact f V]; omega) D) (by have := a R; omega)).ge
    ((mem_riemannRochSpace_iff₆ ..).2 (.inr (s2 R))))).resolve_left (s1 R) Q
  refine q (Finset.mem_biUnion.2 ⟨R, mem_support_iff.2 (by omega), mem_support_iff.2 ?_⟩)
  have := l Q
  simp only [Finsupp.add_apply, Finsupp.sub_apply, principal_divisor_apply_eq_ord, single_eq_same] at *; omega
theorem inf_eq_zero_of_inf_add_eq_zero (f : 0 ≤ F) (a : 0 ≤ A) (b : 0 ≤ B) (h : F ⊓ (A + B) = 0) : F ⊓ A = 0 ∧ F ⊓ B = 0 :=
  ⟨(le_inf f a).antisymm' ((inf_le_inf_left _ (le_add_of_nonneg_right b)).trans h.le), (le_inf f b).antisymm' ((inf_le_inf_left _ (le_add_of_nonneg_left a)).trans h.le)⟩
variable {m : ℕ} (m5 : 5 ≤ m) (sc : ∀ A : Dv k M, 0 < deg A → deg A < 2 * m → 2 * dm k (LL A) ≤ deg A + 1)
include m5 sc
theorem inf_ne_zero_of_degree_three_pencils (a : deg A = 3) (b : deg B = 3) (c : 2 ≤ dm k (LL A)) (d : 2 ≤ dm k (LL B)) (e : B - A = F - G) (f : deg F = 2) (g : deg G = 2) : F ⊓ G ≠ 0 := fun o => by
  have := two_mul_dm_le_add_pencil (A := A) (fun P => by have := sc (A - single P 1); rw [deg_sub, deg_single] at this; omega) B
  have := sc (B + A)
  have := sc F
  have := dim_riemannRochSpace_sub_add_le_of_inf_eq_zero F o
  have := dim_riemannRoch_eq_zero_of_deg_neg (D := F - F - G)
  have := dim_riemannRoch_zero (k := k) (F := M)
  simp only [e, deg_add, deg_sub, sub_self, deg_zero] at *
  omega
theorem two_mul_lt_dim_riemannRochSpace_add_self (d : deg D + 1 = 2 * m) (h : m ≤ dm k (LL D)) : 2 * m < dm k (LL (D + D)) := by
  have h1 := sc D (by omega) (by omega)
  have b : isBasePointFree D := fun P => by have := sc (D - single P 1); rw [deg_sub, deg_single] at this; omega
  have s : ∀ P, (0 : Dv k M) ≤ single P 1 := cl_single_apply_nonneg
  obtain ⟨P, c⟩ : ∃ P, isBasePointFree (D - single P 1) := by_contra fun n => by
    have p : ∀ G, 0 ≤ G → ∃ F, 0 ≤ F ∧ deg F = 2 ∧ dm k (LL D) ≤ dm k (LL (D - F)) + 1 ∧ F ⊓ G = 0 := fun G g => by
      obtain ⟨Q, q⟩ := exists_point_inf_eq_zero_of_basePointFree b (by omega) g
      obtain ⟨R, r⟩ := not_forall.1 (not_exists.1 n Q)
      have := dim_riemannRochSpace_le_sub_single_add_one D Q
      rw [sub_sub] at r
      exact ⟨single Q 1 + single R 1, add_nonneg (s Q) (s R), by rw [deg_add, deg_single, deg_single]; rfl, by omega, q _ (le_add_of_nonneg_right (s R)) (by omega)⟩
    obtain ⟨G, g1, g2, g3⟩ : ∃ G, 0 ≤ G ∧ deg G = 2 * (m - 3 : ℕ) ∧ dm k (LL D) ≤ dm k (LL (D - G)) + (m - 3) := (m - 3).rec ⟨0, le_rfl, deg_zero, by simp⟩ fun j ⟨G, g1, g2, g3⟩ => by
      obtain ⟨F, f1, f2, f3, f4⟩ := p G g1
      have := dim_riemannRochSpace_sub_add_le_of_inf_eq_zero D f4
      exact ⟨F + G, add_nonneg f1 g1, by rw [deg_add]; omega, by rw [← sub_sub]; omega⟩
    obtain ⟨F, f1, f2, f3, f4⟩ := p G g1
    obtain ⟨E, e1, e2, e3, e4⟩ := p _ (add_nonneg f1 g1)
    obtain ⟨e4, e5⟩ := inf_eq_zero_of_inf_add_eq_zero e1 f1 g1 e4
    have ⟨u, v⟩ := And.intro (dim_riemannRochSpace_sub_add_le_of_inf_eq_zero D f4) (dim_riemannRochSpace_sub_add_le_of_inf_eq_zero D e5)
    exact inf_ne_zero_of_degree_three_pencils m5 sc (A := D - E - G) (B := D - F - G) (by simp only [deg_sub]; omega) (by simp only [deg_sub]; omega) (by omega) (by omega) (by abel) e2 f2 e4
  have ⟨h2, h3⟩ := And.intro (b P) (dim_riemannRochSpace_le_sub_single_add_one D P)
  by_contra n
  have p : ∀ G, 0 ≤ G → ∃ F, 0 ≤ F ∧ 2 ≤ deg F ∧ m ≤ dm k (LL (D - single P 1 - F)) + 2 ∧ 2 ≤ dm k (LL (single P 1 + F)) ∧ F ⊓ G = 0 := fun G g => by
    obtain ⟨Q, q⟩ := exists_point_inf_eq_zero_of_basePointFree c (by omega) g
    have := dim_riemannRochSpace_le_sub_single_add_one (D - single P 1) Q
    obtain ⟨E, e1, e2, e3⟩ := cl_min (D - single P 1 - single Q 1) (by omega)
    have : dm k (LL E) = dm k (LL (D - single P 1 - single Q 1)) := congrArg (fun W : Submodule k M => Module.finrank k W) e2
    have u := two_mul_dm_le_add_pencil (A := E) (fun R => dim_riemannRochSpace_lt_of_ne (divisor_sub_single_le₂ _ _) (e2 ▸ e3 R)) D
    have := dim_riemannRoch_mono (add_le_add_right e1 D)
    have ⟨v, w⟩ := And.intro (basePointFree_add b c Q) (basePointFree_add b b P)
    obtain ⟨F, rfl⟩ : ∃ F, D - single P 1 - F = E := ⟨_, sub_sub_cancel _ E⟩
    have l : single Q 1 ≤ F := (sub_le_sub_iff_left _).1 e1
    have ⟨x, y⟩ := And.intro (sc (single P 1 + F)) (deg_mono l)
    simp only [add_sub_assoc, deg_add, deg_single, show D - (D - single P 1 - F) = single P 1 + F by abel] at *
    exact ⟨F, (s Q).trans l, by omega, by omega, by omega, q F l (by omega)⟩
  have t : ∀ F G : Dv k M, 2 ≤ deg F ∧ m ≤ dm k (LL (D - single P 1 - F)) + 2 ∧ 2 ≤ dm k (LL (single P 1 + F)) → 2 ≤ deg G ∧ m ≤ dm k (LL (D - single P 1 - G)) + 2 ∧ 2 ≤ dm k (LL (single P 1 + G)) → F ⊓ G = 0 →
      deg F + deg G = 5 := fun F G f g o => by
    have := fun a b x y => inf_ne_zero_of_degree_three_pencils m5 sc a b g.2.2 f.2.2 (add_sub_add_left_eq_sub ..) x y o
    have := dim_riemannRochSpace_sub_add_le_of_inf_eq_zero (D - single P 1) o
    have := sc (D - single P 1 - F - G)
    have := dim_riemannRoch_le_deg_add_one (D := D - single P 1 - F - G)
    have := dim_riemannRoch_eq_zero_of_deg_neg (D := D - single P 1 - F - G)
    simp only [deg_add, deg_sub, deg_single, imp_false] at *
    omega
  simp only [← and_assoc (c := _ = _)] at p
  obtain ⟨F, ⟨f1, f2⟩, -⟩ := p 0 le_rfl
  obtain ⟨G, ⟨g1, g2⟩, g3⟩ := p F f1
  obtain ⟨E, ⟨e1, e2⟩, e3⟩ := p _ (add_nonneg f1 g1)
  obtain ⟨e3, e4⟩ := inf_eq_zero_of_inf_add_eq_zero e1 f1 g1 e3
  have := And.intro (t _ _ g2 f2 g3) (And.intro (t _ _ e2 f2 e3) (t _ _ e2 g2 e4))
  omega
end ProPGrothendieck.FreeGroupTowers
