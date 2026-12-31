import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

def rsP {X : Type} [Group X] (W : ℕ → X) : ℕ → X
  | 0 => 1
  | k + 1 => W k * rsP W k
def rsC {X : Type} [Group X] {n : ℕ} (x y : Fin n → X) : X :=
  (List.ofFn fun i => x i * y i * (x i)⁻¹ * (y i)⁻¹).prod
def rsN {X : Type} {n : ℕ} (p : ℕ) (a : X) (f : ℕ → Fin n → X) : Fin (p * n + 1) → X :=
  Fin.cons a fun m => f (m.divNat.rev) m.modNat

theorem prod_ofFn_rev_eq_descendingProduct {X : Type} [Group X] (W : ℕ → X) (k : ℕ) :
    (List.ofFn fun j : Fin k => W j.rev).prod = rsP W k := by
  induction k with
  | zero => simp [rsP]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, rsP, ← ih]
    simp [Fin.rev_succ]

theorem map_descendingProduct {X Y : Type} [Group X] [Group Y] (t : X →* Y) (W : ℕ → X) (k : ℕ) :
    t (rsP W k) = rsP (fun j => t (W j)) k := by
  induction k with
  | zero => simp [rsP]
  | succ k ih => simp [rsP, ih]

theorem map_commutatorProduct₂ {X Y : Type} [Group X] [Group Y] {n : ℕ} (t : X →* Y) (x y : Fin n → X) :
    t (rsC x y) = rsC (fun i => t (x i)) (fun i => t (y i)) := by
  simp [rsC, map_list_prod, List.map_ofFn, Function.comp_def]

theorem commutatorProduct_mem {X : Type} [Group X] {n : ℕ} (K : Subgroup X) (x y : Fin n → X) (hx : ∀ i, x i ∈ K) (hy : ∀ i, y i ∈ K) :
    rsC x y ∈ K := by
  have := map_commutatorProduct₂ K.subtype (fun i => ⟨x i, hx i⟩) (fun i => ⟨y i, hy i⟩)
  exact (show _ = rsC x y from this) ▸ Subtype.property _

theorem relator_eq_commutator_mul_commutatorProduct {X : Type} [Group X] {n : ℕ} (a b : Fin (n + 1) → X) (c : Fin 0 → X) :
    rel a b c = a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * rsC (fun i => a i.succ) (fun i => b i.succ) := by
  simp [rel, rsC, List.ofFn_succ]

theorem relator_blockTuple {X : Type} [Group X] {n : ℕ} (p : ℕ) (a b : X) (f g : ℕ → Fin n → X) (c : Fin 0 → X) :
    rel (rsN p a f) (rsN p b g) c = a * b * a⁻¹ * b⁻¹ * rsP (fun k => rsC (f k) (g k)) p := by
  rw [relator_eq_commutator_mul_commutatorProduct, ← prod_ofFn_rev_eq_descendingProduct]
  simp only [rsN, Fin.cons_zero, Fin.cons_succ]
  congr 1
  rw [rsC, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp, rsC]
  congr 2
  funext j
  have hn : 0 < n := j.pos
  have h1 : ∀ h, (⟨i * n + j, h⟩ : Fin (p * n)).divNat = i := fun h => by
    ext; simp [Fin.divNat, add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2]
  have h2 : ∀ h, (⟨i * n + j, h⟩ : Fin (p * n)).modNat = j := fun h => by
    ext; simp [Fin.modNat, Nat.mod_eq_of_lt j.2]
  rw [h1, h2]

theorem exists_eq_blockTuple {X : Type} {n : ℕ} (p : ℕ) (u : Fin (p * n + 1) → X) : ∃ a f, u = rsN p a f := by
  refine ⟨u 0, fun k i => if h : k < p then u (finProdFinEquiv (Fin.rev ⟨k, h⟩, i)).succ else u 0, ?_⟩
  funext m
  refine Fin.cases rfl (fun m => ?_) m
  simp only [rsN, Fin.cons_succ, Fin.is_lt, dif_pos, Fin.eta, Fin.rev_rev]
  congr 2
  exact (finProdFinEquiv.apply_symm_apply m).symm

theorem forall_blockTuple_iff {X Y : Type} {n : ℕ} (p : ℕ) (R : X → Y → Prop) (a : X) (f : ℕ → Fin n → X) (b : Y) (g : ℕ → Fin n → Y) :
    (∀ m, R (rsN p a f m) (rsN p b g m)) ↔ R a b ∧ ∀ k < p, ∀ i, R (f k i) (g k i) := by
  rw [Fin.forall_fin_succ]
  simp only [rsN, Fin.cons_zero, Fin.cons_succ]
  refine and_congr_right fun _ => ⟨fun h k hk i => ?_, fun h m => h _ (Fin.is_lt _) _⟩
  have := h (finProdFinEquiv (Fin.rev ⟨k, hk⟩, i))
  have e := finProdFinEquiv.symm_apply_apply (Fin.rev ⟨k, hk⟩, i)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
  rw [e.1, e.2, Fin.rev_rev] at this
  exact this

theorem sum_blockTuple {X A : Type} [AddCommMonoid A] {n : ℕ} (p : ℕ) (R : X → X → A) (a b : X) (f g : ℕ → Fin n → X) (F : Fin n → A)
    (h : ∀ k i, R (f k i) (g k i) = F i) :
    ∑ m, R (rsN p a f m) (rsN p b g m) = R a b + p • ∑ i, F i := by
  rw [Fin.sum_univ_succ]
  simp only [rsN, Fin.cons_zero, Fin.cons_succ, h]
  congr 1
  have := finProdFinEquiv.symm.sum_comp (fun z : Fin p × Fin n => F z.2)
  simp only [finProdFinEquiv_symm_apply] at this
  rw [this, Fintype.sum_prod_type]
  simp

theorem pow_conj_eq_descendingProduct_mul {X : Type} [Group X] (a b w : X) (h : a * b * a⁻¹ * b⁻¹ * w = 1) (k : ℕ) :
    b ^ k * a * (b ^ k)⁻¹ = rsP (fun j => b ^ j * w * (b ^ j)⁻¹) k * a := by
  have hw : w = b * a * b⁻¹ * a⁻¹ := by
    rw [← inv_eq_of_mul_eq_one_right h]; group
  induction k with
  | zero => simp [rsP]
  | succ k ih =>
    rw [rsP, mul_assoc _ _ a, ← ih, hw]; group

theorem normal_of_openSubgroup_index_eq_prime (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q]
    (h : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (U : OpenSubgroup Q) (hU : U.toSubgroup.index = p) :
    U.toSubgroup.Normal := by
  have hp : p.Prime := Fact.out
  haveI : U.toSubgroup.FiniteIndex := ⟨hU ▸ hp.ne_zero⟩
  obtain ⟨e, he⟩ := h ⟨U.toSubgroup.normalCore,
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)⟩
  set N := U.toSubgroup.normalCore
  have hk : (QuotientGroup.mk' N).ker ≤ U.toSubgroup := by
    rw [QuotientGroup.ker_mk']; exact Subgroup.normalCore_le _
  have hi := Subgroup.index_map_eq U.toSubgroup (QuotientGroup.mk'_surjective N) hk
  have hc : Nat.card (Q ⧸ N) = p ^ e := he
  have he0 : e ≠ 0 := by
    rintro rfl
    have := (U.toSubgroup.map (QuotientGroup.mk' N)).index_dvd_card
    rw [hi, hc, hU, pow_zero] at this
    exact hp.not_dvd_one this
  have hn : (U.toSubgroup.map (QuotientGroup.mk' N)).Normal :=
    Subgroup.normal_of_index_eq_minFac_card (by rw [hi, hc, hU, hp.pow_minFac he0])
  rw [← Subgroup.comap_map_eq_self hk]
  exact hn.comap _

theorem exists_mul_zpow_inv_mem (p : ℕ) (hp : 0 < p) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (G : Set Q)
    (hG : Dense (Subgroup.closure G : Set Q)) (K : Subgroup Q) (hK : IsOpen (K : Set Q)) (b : Q) (hb : b ^ p ∈ K)
    (h : ∀ s ∈ G, s = b ∨ ∀ r < p, b ^ r * s * (b ^ r)⁻¹ ∈ K) (x : Q) : ∃ k : ℤ, x * (b ^ k)⁻¹ ∈ K := by
  have hz : ∀ s, (∀ r < p, b ^ r * s * (b ^ r)⁻¹ ∈ K) → ∀ k : ℤ, b ^ k * s * (b ^ k)⁻¹ ∈ K := by
    intro s hs k
    have h0 : (0 : ℤ) < p := by exact_mod_cast hp
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k h0.ne')
    have hr' : r < p := by have := Int.emod_lt_of_pos k h0; omega
    have e : b ^ k = (b ^ p) ^ (k / p) * b ^ r := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← hr, Int.mul_ediv_add_emod]
    have := K.mul_mem (K.mul_mem (K.zpow_mem hb (k / p)) (hs r hr')) (K.inv_mem (K.zpow_mem hb (k / p)))
    rw [e]; convert this using 1; simp only [mul_assoc, mul_inv_rev]
  have hc : IsClosed {x : Q | ∃ k : ℤ, x * (b ^ k)⁻¹ ∈ K} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨{y | y * x⁻¹ ∈ K}, ?_, hK.preimage (continuous_mul_const _), by simp⟩
    rintro y hy ⟨k, hk⟩
    refine hx ⟨k, ?_⟩
    have := K.mul_mem (K.inv_mem hy) hk
    convert this using 1; group
  have hs : (Subgroup.closure G : Set Q) ⊆ {x : Q | ∃ k : ℤ, x * (b ^ k)⁻¹ ∈ K} := by
    intro x hx
    induction hx using Subgroup.closure_induction_right with
    | one => exact ⟨0, by simp⟩
    | mul_right x _ s hs ih =>
      obtain ⟨k, hk⟩ := ih
      rcases h s hs with rfl | h'
      · exact ⟨k + 1, by convert hk using 1; group⟩
      · exact ⟨k, by convert K.mul_mem hk (hz s h' k) using 1; group⟩
    | mul_inv_cancel x _ s hs ih =>
      obtain ⟨k, hk⟩ := ih
      rcases h s hs with rfl | h'
      · exact ⟨k - 1, by convert hk using 1; group⟩
      · exact ⟨k, by convert K.mul_mem hk (K.inv_mem (hz s h' k)) using 1; group⟩
  exact hc.closure_subset_iff.2 hs (hG x)
end ProPGrothendieck.CuspidalExtension
