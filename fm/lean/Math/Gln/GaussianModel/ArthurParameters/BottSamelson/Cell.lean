import Gln.GaussianModel.ArthurParameters.BottSamelson.Gallery

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open Matrix
open scoped MatrixGroups
variable {k R S P Γ : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [AddCommGroup P] [AddCommGroup Γ] (e : ℕ → Bool) (c c' : ℕ → R)

def chart : Gal R := fun j => (if e j then SL2.weyl else 1) * SL2.lower (c j)

theorem map_chart (f : R →+* S) : (chart e c).map f = chart e fun j => f (c j) := funext fun j => by simp only [chart, Gal.map]; split_ifs <;> simp

variable {e c c'} in
theorem Tower.Same.chart_eq {T : Tower k P} {d χ} (h : T.Same d (Word.scale (fun j a => plain P d (T.γ j a)) χ (chart e c)) (chart e c')) :
    ∀ j < d, χ (plain P d (T.γ j 0)) = 1 ∧ c j = c' j := fun j => by
  have slope (j) (h : ∀ i < j, i < d → χ (plain P d (T.γ i 0)) = 1) : χ (plain P d (T.γ j 1)) = χ (plain P d (T.γ j 0)) := by
    have : plain P d (T.slope j) ∈ χ.toAddMonoidHom.ker := by
      rw [pi_eq_sum_univ' (plain P d _)]
      refine sum_mem fun i _ => (le_or_gt j i).elim (fun l => by simp [plain, T.slope_eq_zero l]) fun l => zsmul_mem ?_ _
      exact .trans (congrArg χ (by ext; simp [plain, degrees, Pi.single_apply, Fin.ext_iff])) (h i l i.2)
    exact (congrArg χ (map_add _ (T.γ j 0) _)).trans ((χ.map_add_eq_mul _ _).trans (by rw [show χ _ = 1 from this, mul_one]))
  induction j using Nat.strong_induction_on with | _ j ih
  intro l
  have := h j l
  rw [T.coef_eq_zero fun i p => ?_, scale_apply, scale_apply, slope j fun i p q => (ih i p q).1] at this
  · generalize χ _ = z at this
    cases f : e j <;> simp [chart, f] at this <;> grind only
  have a := (ih i p (p.trans l)).1
  have b := (slope i fun k q r => (ih k (q.trans p) r).1).trans a
  have neg {g} (h : χ g = 1) : χ (-g) = 1 := by simpa [h] using (χ.map_add_eq_mul g (-g)).symm
  rw [show chart e c' i = chart e c i by simp only [chart, ih i p (p.trans l)]]
  apply SL2.ext <;> simp [Word.scale, a, b, neg]

def chartDeg (γ : ℕ → Fin 2 → Γ) (j : ℕ) : Γ := γ j (if e j then 0 else 1)

theorem scale_chart (γ : ℕ → Fin 2 → Γ) {χ : AddChar Γ R} {j} (h : χ (γ j (if e j then 1 else 0)) = 1) :
    scale γ χ (chart e c) j = chart e (fun j => χ (chartDeg e γ j) * c j) j := by
  have neg {g} (h : χ g = 1) : χ (-g) = 1 := by simpa [h] using (χ.map_add_eq_mul g (-g)).symm
  cases f : e j <;> simp [f] at h <;> apply SL2.ext <;> simp [scale, chart, chartDeg, f, h, neg]
end ArthurParameters.Word

namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word Loop
open scoped LaurentSeries PowerSeries
variable (w : List C.Node) (e : ℕ → Bool) {K : Type} [Field K] {j : ℕ} {c : ℕ → R}

def path : ℕ → C.AffWeyl
  | 0 => 1
  | j + 1 => path j * if e j then w[j]?.elim 1 Node.refl else 1

theorem path_succ (l : j < w.length) : path w e (j + 1) = path w e j * if e j then w[j].refl else 1 := by simp [path, l]

def IsFree (j : ℕ) : Prop := ∃ l : j < w.length, ¬(path w e (j + 1) • w[j].aff).Pos

theorem loopSL_weyl (a) : G.loopSL a SL2.weyl = G.affineRootSL2 (loop R) a SL2.weyl := by simp [loopSL]

theorem affLift_mul_fixed (v : C.AffWeyl) (s : C.Node) (b : Bool) : ∃ z, G.affLift (loop R) v * G.loopSL s.aff (if b then SL2.weyl else 1) =
    G.affLift (loop R) (v * if b then s.refl else 1) * G.affTorus (loop R) z := by
  cases b
  exacts [⟨1, by simp⟩, by simpa [loopSL_weyl] using G.affLift_mul_weyl (loop R) s.aff v]

theorem chamber_chart {H : Subgroup (GL n R⸨X⸩)} (l : j ≤ w.length)
    (h : ∀ i (_ : i < j) x, G.affineRootSL2 (loop R) (-(path w e (i + 1) • w[i].aff)) (SL2.upper (x * .C (c i))) ∈ H) :
    ∃ u ∈ H, ∃ z, G.chamber w (chart e c) j = u * G.affLift (loop R) (path w e j) * G.affTorus (loop R) z := by
  induction j with
  | zero => obtain ⟨z, e : G.affLift _ 1 = _⟩ := G.affLift_shift 0 (loop R); exact ⟨1, one_mem _, z⁻¹, by simp [path, e]⟩
  | succ j ih =>
    obtain ⟨u, p, z, f⟩ := ih (by omega) fun i l => h i (by omega)
    obtain ⟨y, e₁⟩ : ∃ y, G.affLift (loop R) (path w e j) * G.affTorus (loop R) z * G.loopSL w[j].aff (if e j then SL2.weyl else 1) =
        G.affLift (loop R) (path w e (j + 1)) * G.affTorus (loop R) y := by
      rw [path_succ w e l]
      split_ifs; swap; exact ⟨z, by simp⟩
      obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (G.affineRootSL2_weyl (loop R) w[j].aff) (G.affLift_mul (loop R) (path w e j) w[j].refl)
      rw [loopSL_weyl, p, mul_assoc, ← mul_assoc (G.affTorus _ z), affTorus_mul_affLift, mul_assoc, ← mul_assoc, q, mul_assoc, ← map_mul, ← map_mul]
      exact ⟨_, rfl⟩
    obtain ⟨ε, e₂⟩ := G.affLift_mul_upper (loop R) (-w[j].aff) (path w e (j + 1))
    refine ⟨_, mul_mem p (h j j.lt_succ_self (ε * (char w[j].aff.root.wt y)⁻¹.1)), y, ?_⟩
    rw [G.chamber_succ w _ l, f, chart, map_mul, mul_assoc u, mul_assoc u, ← mul_assoc (G.affLift _ _ * _), e₁, mul_assoc, loopSL, MonoidHom.comp_apply,
      SL2.map_lower, affTorus_mul_affineRootSL2, SL2.twist_lower, affineRootSL2_lower, ← mul_assoc (G.affLift _ _), e₂]
    simp only [mul_assoc, AffRoot.smul_neg]

theorem inCell_chart (h : ∀ j < w.length, ¬IsFree w e j → c j = 0) (l : j ≤ w.length) :
    G.InCell (loop R) (G.I (loop R)) (path w e j) (G.chamber w (chart e c) j) := by
  obtain ⟨u, p, z, f⟩ := G.chamber_chart w e (c := c) (H := G.I (loop R)) l fun i p x => by
    by_cases free : IsFree w e i
    exacts [G.proUnipotentIwahori_le _ (G.upper_mem_proUnipotentIwahori _ (AffRoot.neg_pos.2 free.2) _), by simp [h i (by omega) free]]
  exact ⟨u, p, _, G.affTorus_mem _ z, f⟩

def Retracts (m : Gal K) : Prop := ∀ j ≤ w.length, G.pos (loop K) (G.chamber w m j) = path w e j

theorem retracts_chart {c : ℕ → K} (h : ∀ j < w.length, ¬IsFree w e j → c j = 0) : G.Retracts w e (chart e c) := fun _ l => (G.inCell_chart w e h l).pos_eq

variable {G w e} in
theorem Retracts.of_same {m m' : Gal K} (h : G.Retracts w e m) (s : G.SameChambers w m m' w.length) : G.Retracts w e m' := fun j l => by
  rw [← h j l, ← G.pos_mul_I _ (G.chamber_mem w m j) (s j l), mul_inv_cancel_left]

variable {G w e} in
theorem Retracts.unique {m : Gal K} {e'} (h : G.Retracts w e m) (h' : G.Retracts w e' m) (l : j < w.length) : e j = e' j := by
  have := (h _ l).symm.trans (h' _ l)
  have ne : w[j].refl ≠ 1 := fun e => by simpa [e] using AffWeyl.length_node w[j]
  rw [path_succ w _ l, path_succ w _ l, ← h j l.le, ← h' j l.le, mul_right_inj] at this
  grind

theorem exists_chart (m : Gal K) : ∃ e c, (∀ j < w.length, ¬IsFree w e j → c j = 0) ∧ G.SameChambers w (chart e c) m w.length := by
  suffices ∀ d ≤ w.length, ∃ e c, (∀ j < d, ¬IsFree w e j → c j = 0) ∧ G.SameChambers w (chart e c) m d from this _ le_rfl
  intro d l
  induction d with
  | zero => exact ⟨default, 0, by simp [SameChambers]⟩
  | succ d ih =>
    obtain ⟨e, c, zero, same⟩ := ih (by omega)
    obtain ⟨h, i, mem, f⟩ := G.exists_affineRootSL2_mul_iwahori _ w[d] (same d le_rfl) ((m d).map PowerSeries.C)
    obtain ⟨b, x, z, dvd⟩ : ∃ (b : Bool) (x : K), (((path w e d * if b then w[d].refl else 1) • w[d].aff).Pos → x = 0) ∧
        (((if b then SL2.weyl else 1) * SL2.lower x)⁻¹ * h.map PowerSeries.constantCoeff) 1 0 = 0 := by
      generalize h.map PowerSeries.constantCoeff = h
      suffices (∃ x, ((path w e d • w[d].aff).Pos → x = 0) ∧ h 1 0 = x * h 0 0) ∨ ∃ x, (¬(path w e d • w[d].aff).Pos → x = 0) ∧ h 0 0 = -x * h 1 0 from
        Bool.exists_bool.2 (this.imp (.imp fun x p => ⟨by simpa using p.1, by rw [SL2.mul_apply]; simp [p.2]⟩)
          (.imp fun x p => ⟨by simpa [mul_smul] using p.1, by rw [SL2.mul_apply]; simp [p.2]⟩))
      by_cases p : h 0 0 = 0; exact .inr ⟨0, by simp [p]⟩
      by_cases q : h 1 0 = 0; exact .inl ⟨0, by simp [q]⟩
      exact (em' _).imp (fun r => ⟨h 1 0 / h 0 0, (absurd · r), by field_simp⟩) fun r => ⟨-(h 0 0 / h 1 0), absurd r, by field_simp⟩
    have old {j} (le : j ≤ d) : G.chamber w (chart (Function.update e d b) (Function.update c d x)) j = G.chamber w (chart e c) j :=
      G.chamber_congr fun i p => by simp [chart, (p.trans_le le).ne]
    have past {j} (le : j ≤ d) : path w (Function.update e d b) j = path w e j := by
      induction j with
      | zero => rfl
      | succ j ih => simp [path, ih (by omega), show j ≠ d by omega]
    refine ⟨Function.update e d b, Function.update c d x, Nat.forall_lt_succ_right.2 ⟨fun j p => ?_, ?_⟩, fun j le => ?_⟩
    · simpa [IsFree, past p, p.ne] using zero j p
    · simpa [IsFree, path_succ w _ l, past, show d < w.length from l] using z
    obtain le | rfl := Nat.of_le_succ le
    · rw [old le]; exact same j le
    rw [G.chamber_succ w _ l, G.chamber_succ w _ l, old le_rfl, _root_.mul_inv_rev, mul_assoc, ← mul_assoc _ (G.chamber w m d), loopSL, MonoidHom.comp_apply,
      MonoidHom.comp_apply, f, ← mul_assoc, mul_mem_cancel_right mem, ← map_inv, ← map_mul, affineRootSL2_mem_iwahori_iff, t_dvd, chart, Function.update_self, Function.update_self]
    generalize (if b then SL2.weyl else 1) * SL2.lower x = y at dvd
    rw [SL2.mul_apply] at dvd ⊢
    simpa [adjugate_fin_two] using dvd

theorem retracts_iff {m : Gal K} : G.Retracts w e m ↔ ∃ c, (∀ j < w.length, ¬IsFree w e j → c j = 0) ∧ G.SameChambers w (chart e c) m w.length := by
  refine ⟨fun h => ?_, fun ⟨c, z, s⟩ => (G.retracts_chart w e z).of_same s⟩
  obtain ⟨e', c, z, s⟩ := G.exists_chart w m
  have eq {j} := h.unique (j := j) ((G.retracts_chart w e' z).of_same s)
  refine ⟨c, fun j l no => z j l fun ⟨l, p⟩ => no ⟨l, by rwa [← h _ l, (G.retracts_chart w e' z).of_same s _ l]⟩, fun j l => ?_⟩
  rw [G.chamber_congr (w' := w) (m' := chart e' c) fun i p => by simp [chart, eq (p.trans_le l)]]
  exact s j l

theorem exists_retracts (m : Gal K) : ∃ e, G.Retracts w e m := (G.exists_chart w m).imp fun e => (G.retracts_iff w e).2

end ArthurParameters.Chevalley
