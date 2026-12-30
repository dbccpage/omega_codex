import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.LinearCochains
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.CyclicPower
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear
noncomputable section
open scoped Classical
open Function Matrix
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.K
open Kron
open ArtinSoluble.Z.K (Af Pl idem cob prism)
variable {p : ℕ} [Fact p.Prime] {E J J₀ R : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₀] [DecidableEq J₀] [CommRing R]
  {P : Set (Pl E)} {χ : Eˣ →* R} (e : J₀ × ZMod p ≃ J) {x : List (LVx E J₀) → Set (J → Af E) → R} {c : List (LVx E J₀) → Set (J₀ → Af E) → R}
  {n ℓ : ℕ} {ε : ℤˣ}

variable (P χ) in
abbrev diagCo : AddSubgroup (List (LVx E J₀) → Set (J → Af E) → R) := cochains P χ actVx (dg e) (dgF e ·.2)

variable (P χ) in
theorem isClass_diag : IsClass (p := p) id (mv P (tau E e)) (diagCo P χ e) :=
  isClass _ _ _ _ _ (iterate_id _) (tau_order e) id (fun _ => (diagonalSubmodule_map_rotation e _).symm) (fun _ _ => rfl) fun γ => (tau_comm e γ).mul_inv_cancel.symm

theorem kuhn_id {V : Type} (c : List V → R) (v : Finset (Fin n) → V) : kuhn c v = kuhn (fun s => c (s.map v)) id := (kuhn_map id v c).symm

theorem diagonal_preimage_translate (γ : GL J₀ E) (U) : dl e ⁻¹' mv P (dg e γ) U = mv P γ (dl e ⁻¹' U) := by
  simp only [mv_eq, Set.preimage_preimage, ← map_inv, action_diagonalGL_diagonal]

theorem dl_preimage_iterate_mv_tau (j : ℕ) (U) : dl e ⁻¹' (mv P (tau E e))^[j] U = dl e ⁻¹' U := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [iterate_succ_apply', mv_eq, Set.preimage_preimage, fun y => (fixed_iff (P := P) e).2 ⟨y, rfl⟩]

theorem translate_blockDiagonal_power (γ : GL J₀ E) (U) : mv P (dg e γ) (pw e U) = pw e (mv P γ U) := by
  ext; simp only [mv_eq, pw, Set.mem_preimage, Set.mem_setOf, ← map_inv, sl_act]

theorem rotation_power_eq (U) : mv P (tau E e) (pw e U) = pw e U := by
  ext; simp only [mv_eq, pw, Set.mem_preimage, Set.mem_setOf, sl_act_tau]; exact ⟨fun h k => by simpa using h (k - 1), fun h _ => h _⟩

variable (P) in
def up (c : List (LVx E J₀) → Set (J₀ → Af E) → R) (s : List (LVx E J₀)) (U : Set (J → Af E)) : R := if IsTest (punct P) U then c s (dl e ⁻¹' U) else 0

theorem up_mem (h : (lin J₀ P (χ ^ p)).IsCochain c) : up P e c ∈ diagCo P χ e := by
  refine ⟨by ext; simp [up, h.nil], fun s => ite_mem_supportedDistributions (fun U W a b k => h.dist s trivial _ _ (isTest_diagonal_preimage e a) (isTest_diagonal_preimage e b) (k.preimage _))
    fun U t k => h.supp s _ trivial (isTest_diagonal_preimage e t) ((k.preimage _).mono_right fun y m => ?_), fun γ s U => ?_⟩
  · simpa [comp_def] using (mem_stable_diagonalSubmodule e (P := P) (𝓕 := s.map Prod.snd) (y := dl e y)).2 fun k => (slice_diagonal e k y).symm ▸ m
  · by_cases t : IsTest (punct P) U <;> simp only [up, test_mv, t, if_true, if_false, mul_zero]
    rw [diagonal_preimage_translate, det_diagonalGL₅, map_pow]; exact h.sym _ ⟨γ, rfl⟩ s _ trivial (isTest_diagonal_preimage e t)

variable (P χ n) in
structure IsFlat (x : List (LVx E J₀) → Set (J → Af E) → R) : Prop where
  mem : x ∈ diagCo P χ e
  cl : tot p id (mv P (tau E e)) n 1 x = 0
  cube : ∀ U : J₀ → Set (Af E), (∀ i, IsTest (punct P) (U i)) → kuhn (x · (pw e (Set.univ.pi U))) (fun T => (1, coord E (Fintype.equivFin J₀).symm T)) = 0

variable (ch : (p : R) = 0)
include ch

theorem tot_up : tot p id (mv P (tau E e)) n ε (up P e c) = up P e fun s U => cob (c · U) s := by
  ext s U
  simp only [tot_apply, up, dl_preimage_iterate_mv_tau]
  by_cases t : IsTest (punct P) U <;> simp [mv_iterate, t, alt_const, ch]

theorem total_power_eq_coboundary (s U) : tot p id (mv P (tau E e)) n ε x s (pw e U) = cob (x · (pw e U)) s := by
  simp [tot_apply, iterate_fixed (rotation_power_eq e U), alt_const, ch]

variable {e}

theorem IsFlat.sub (h : IsFlat P χ e n x) {k} (m : k ∈ diagCo P χ e) : IsFlat P χ e n (x - tot p id (mv P (tau E e)) (n + 1) (-1) k) := by
  have c := isClass_diag P χ e
  refine ⟨sub_mem h.mem (c.tot_mem m), by rw [map_sub, h.cl, tot_tot c.hf c.hg, sub_zero], fun U t => ?_⟩
  simp only [Pi.sub_apply, total_power_eq_coboundary e ch, kuhn_sub, h.cube U t, zero_sub, neg_eq_zero]
  rw [kuhn_id]
  simp only [ArtinSoluble.Z.K.cob_map]
  refine kuhn_cob_rel fun s f => ?_
  by_cases ne : s = []; simp [ne, m.1]
  exact (m.2.1 _).2 _ fun _ => Set.disjoint_left.2 fun y a b => face_disjoint (Fintype.equivFin J₀).symm f ne (fun j => (t j).sub (a 0 j trivial))
    ((mem_stable_diagonalSubmodule e).1 (by simpa [comp_def] using b) 0)

theorem IsFlat.squeeze (h : IsFlat P χ e n x) (z : ∀ s, s.length < ℓ → x s = 0) : ∃ k ∈ diagCo P χ e,
    ∀ s U, s.length < ℓ ∨ s.length = ℓ ∧ IsTest (punct P) U ∧ dl e ⁻¹' U = ∅ → (x - tot p id (mv P (tau E e)) (n + 1) (-1) k) s U = 0 := by
  have c := isClass_diag P χ e
  have it (j) : (act P (tau E e)⁻¹)^[j] = act P (tau E e ^ j)⁻¹ := by
    induction j with
    | zero => funext; simp
    | succ j ih => funext y; simp [ih, pow_succ', act_mul]
  have pre (j U) : (act P (tau E e)⁻¹)^[j] ⁻¹' U = (mv P (tau E e))^[j] U := by rw [it, mv_iterate, mv_eq]
  obtain ⟨y, ym, y1, y0⟩ := c.cut h.mem (· = ℓ)
  choose ν hν eν using fun s => exists_off_fixed (n := ℓ + n) ch (continuous_act P (tau E e)⁻¹) (by funext; simp [it, tau_order])
    (fun U t => by rwa [← mv_eq, test_mv])
    (fun y m => (act_mem_stable P (tau E e) _ _).1 (by simpa only [act_act_inv, List.map_map, comp_def, diagonalSubmodule_map_rotation] using m)) (ym.2.1 s) fun U => by
      by_cases l : s.length = ℓ
      · simpa [pre, y1 s l, l] using (tot_low fun t _ _ => z t (by omega)).symm.trans (congrFun₂ h.cl s U)
      · simp [y0 s l]
  obtain ⟨k', km', ke⟩ := exists_ext (χ := χ) (a := actVx) (ρ := dg e) Prod.fst (fun _ _ => rfl) (fun _ _ _ => (actVx_mul ..).symm) actVx_one
    (fun _ _ => diagonalSubmodule_map ..) hν
  obtain ⟨k, km, k1, k0⟩ := c.cut km' (· = ℓ)
  refine ⟨-k, neg_mem km, ?_⟩
  rintro s U (l | ⟨l, t, o⟩)
  · rw [map_neg, sub_neg_eq_add, Pi.add_apply, z s l, tot_null (fun t _ _ => k0 t (by omega)) fun _ => k0 _ (by simpa using l.ne)]; simp
  refine zero_of_head Prod.fst (fun _ _ => rfl) (h.sub ch (neg_mem km)).mem fun γ v r v1 l' => ?_
  rw [l] at l'
  have := eν (v :: r) (mv P (dg e γ) U) (test_mv.2 t) fun y m f => by
    obtain ⟨y, rfl⟩ := (fixed_iff e).1 f
    rw [← Set.mem_preimage, diagonal_preimage_translate, o] at m; simp [mv] at m
  simp only [pre] at this
  rw [map_neg, sub_neg_eq_add, Pi.add_apply, Pi.add_apply, tot_low fun t _ _ => k0 t (by omega), l', ← add_assoc]
  simp only [iterate_id, List.map_id, k1 _ l', ke v r v1, this, y1 _ l']; simp

theorem IsFlat.exact (h : IsFlat P χ e n x) (le : ℓ ≤ Fintype.card J₀)
    (z : ∀ s U, s.length < ℓ + 1 ∨ s.length = ℓ + 1 ∧ IsTest (punct P) U ∧ dl e ⁻¹' U = ∅ → x s U = 0) :
    ∃ k ∈ diagCo P χ e, ∀ s, s.length ≤ ℓ + 1 → tot p id (mv P (tau E e)) (n + 1) (-1) k s = x s := by
  obtain ⟨y, ym, y1, y0⟩ := (isClass_diag P χ e).cut h.mem (· = ℓ + 1)
  have key (s) {U W} (t : IsTest (punct P) U) (u : IsTest (punct P) W) (o : dl e ⁻¹' U = dl e ⁻¹' W) : y s U = y s W := by
    by_cases l : s.length = ℓ + 1
    · rw [y1 s l, ← (h.mem.2.1 s).1.inter_add_diff t u.isClopen, ← (h.mem.2.1 s).1.inter_add_diff u t.isClopen, Set.inter_comm,
        z s _ (.inr ⟨l, t.diff u.isClopen, by simp [o]⟩), z s _ (.inr ⟨l, u.diff t.isClopen, by simp [o]⟩)]
    · simp [y0 s l]
  have co : (lin J₀ P (χ ^ p)).IsCocycle ℓ fun s U => y s (pw e U) := by
    refine ⟨⟨by ext; simp [ym.1], fun s _ U W a b k => ?_, fun s U _ t k => ?_, ?_⟩, fun s l => by ext; simp [y0 s l], fun s U _ t => ?_⟩
    · exact (key s (isTest_power e (a.union b)) ((isTest_power e a).union (isTest_power e b)) (by simp)).trans
        ((ym.2.1 s).1 _ _ (isTest_power e a) (isTest_power e b) (Set.disjoint_left.2 fun y a b => Set.disjoint_left.1 k (a 0) (b 0)))
    · exact (ym.2.1 s).2 _ fun _ => Set.disjoint_left.2 fun y a b => Set.disjoint_left.1 k (a 0) ((mem_stable_diagonalSubmodule e).1 (by simpa [comp_def] using b) 0)
    · rintro _ ⟨γ, rfl⟩ s U - -
      have := ym.2.2 γ s (pw e U)
      rwa [translate_blockDiagonal_power, det_diagonalGL₅, map_pow] at this
    · by_cases l : s.length = ℓ + 2
      · rw [ArtinSoluble.Z.K.cob_congr fun t _ _ => congrFun (y1 t (by omega)) _, ← total_power_eq_coboundary (P := P) (n := n) (ε := 1) e ch, h.cl]; rfl
      · rw [ArtinSoluble.Z.K.cob_congr fun t _ _ => congrFun (y0 t (by omega)) _]; simp
  obtain ⟨k, km, ke⟩ : (lin J₀ P (χ ^ p)).IsExact fun s U => y s (pw e U) := by
    rcases le.lt_or_eq with l | rfl
    · exact exact_of_lt l co
    · exact exact_of_cube (Fintype.equivFin J₀).symm co fun U t => (kuhn_congr fun s l _ => congrFun (y1 s l) _).trans (h.cube U t)
  refine ⟨_, up_mem e km, fun s l => funext fun U => ?_⟩
  rw [tot_up e ch, up]
  split_ifs with t
  · refine ((ke s _ trivial (isTest_diagonal_preimage e t)).symm.trans (key s (isTest_power e (isTest_diagonal_preimage e t)) t (diagonal_preimage_power ..))).trans ?_
    rcases l.lt_or_eq with l | l
    · rw [z s U (.inl l), y0 s l.ne]; rfl
    · rw [y1 s l]
  · exact ((h.mem.2.1 s).2 U (absurd · t)).symm

theorem IsFlat.trivial (h : IsFlat P χ e n x) (le : ℓ ≤ Fintype.card J₀ + 1) :
    ∃ k ∈ diagCo P χ e, ∀ s, s.length ≤ ℓ → tot p id (mv P (tau E e)) (n + 1) (-1) k s = x s := by
  induction ℓ with
  | zero => exact ⟨0, zero_mem _, by simp [h.mem.1]⟩
  | succ ℓ ih =>
    obtain ⟨a, am, ae⟩ := ih (by omega)
    obtain ⟨b, bm, be⟩ := (h.sub ch am).squeeze (ℓ := ℓ + 1) ch fun s l => by simp [ae s (by omega)]
    obtain ⟨c, cm, ce⟩ := ((h.sub ch am).sub ch bm).exact ch (by omega) be
    exact ⟨c + b + a, add_mem (add_mem cm bm) am, fun s l => by simp [ce s l]⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient.K
