import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.JacobiTrudi

open RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Newforms.LocalOldformTheory
open GeneralLinearForms.EigenvectorFromZeros (ElementaryShiftOnSequences)

variable {m : ℕ}

theorem mem_Mon {j : ℕ} {γ : Fin m → ℕ} : γ ∈ Mon m j ↔ ∑ i, γ i ≤ j := by
  simp only [Mon, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h i => Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)

theorem card_Mon (m j : ℕ) : (Mon m j).card = (m + j).choose m := by
  rw [add_comm, ← Nat.sum_range_multichoose, Finset.card_eq_sum_card_fiberwise (f := fun γ : Fin m → ℕ => ∑ i, γ i) (t := Finset.range (j + 1))
    fun γ h => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le ((mem_Mon (γ := γ)).1 h)))]
  refine Finset.sum_congr rfl fun s hs => ?_
  have := Finset.mem_range.1 hs
  rw [Finset.card_eq_of_equiv_fintype ((Equiv.subtypeEquivRight fun γ => ?_).trans (Sym.equivNatSumOfFintype (Fin m) s).symm),
    Sym.card_sym_eq_multichoose, Fintype.card_fin]
  simp only [Finset.mem_filter, mem_Mon]
  omega

def mn (γ : Fin m → ℕ) (a : ℕ) : ℤ := ∑ h, if a ≤ h.val then (γ h : ℤ) else 0
def mu (γ : Fin m → ℕ) (a : Fin m) : ℤ := mn γ a.val
def wt (x : Fin m → ℤ) : ℤ := ∑ a, ((a.val : ℤ) + 1) * x a
def Tri (γ : Fin m → ℕ) (c : (Fin m → ℤ) → ℂ) : Prop := ∀ x, wt x ≤ wt (mu γ) → c x = if x = mu γ then 1 else 0

theorem mn_eq_add_mn_succ (γ : Fin m → ℕ) (a : Fin m) : mn γ a.val = γ a + mn γ (a.val + 1) := by
  rw [mn, mn, ← Fintype.sum_ite_eq' a fun h => (γ h : ℤ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> omega

theorem mn_eq_zero_of_le (γ : Fin m → ℕ) {a : ℕ} (h : m ≤ a) : mn γ a = 0 :=
  Finset.sum_eq_zero fun i _ => if_neg (by omega)

theorem mu_inj {γ γ' : Fin m → ℕ} (h : mu γ = mu γ') : γ = γ' := by
  have h1 : ∀ a, mn γ a = mn γ' a := fun a =>
    if ha : a < m then congrFun h ⟨a, ha⟩ else (mn_eq_zero_of_le γ (not_lt.1 ha)).trans (mn_eq_zero_of_le γ' (not_lt.1 ha)).symm
  funext a
  have h2 := mn_eq_add_mn_succ γ a
  have h3 := mn_eq_add_mn_succ γ' a
  rw [h1, h1] at h2
  omega

theorem mu_anti (γ : Fin m → ℕ) : Antitone (mu γ) := fun a b h => by
  unfold mu mn
  refine Finset.sum_le_sum fun i _ => ?_
  have : a.val ≤ b.val := h
  split_ifs <;> omega

theorem mu_surj {j : ℕ} {x : Fin m → ℤ} (h : Antitone x) (h0 : 0 ≤ x) (hj : ∀ i, x i ≤ j) : ∃ γ ∈ Mon m j, mu γ = x := by
  let X : ℕ → ℤ := fun a => if h : a < m then x ⟨a, h⟩ else 0
  let γ : Fin m → ℕ := fun a => (X a - X (a + 1)).toNat
  have h1 : ∀ d a, a + d = m → mn γ a = X a := fun d => by
    induction d with
    | zero => exact fun a ha => (mn_eq_zero_of_le γ (by omega)).trans (show X a = 0 from dif_neg (by omega)).symm
    | succ d ih =>
      intro a ha
      have hm : a < m := by omega
      have h2 : X (a + 1) ≤ X a := by
        simp only [X, dif_pos hm]
        split_ifs
        exacts [h (Nat.le_succ a), h0 _]
      rw [mn_eq_add_mn_succ γ ⟨a, hm⟩, ih _ (by simp only; omega)]
      simp only [γ]
      omega
  refine ⟨γ, mem_Mon.2 ?_, funext fun a => (h1 (m - a) a (by omega)).trans (dif_pos a.2)⟩
  have h2 : mn γ 0 ≤ j := by
    rw [h1 m 0 (by omega)]
    simp only [X]
    split_ifs
    exacts [hj _, Int.natCast_nonneg j]
  simp only [mn, Nat.zero_le, if_true] at h2
  exact_mod_cast h2

theorem mu_add (γ : Fin m → ℕ) (i : Fin m) : mu (γ + Pi.single i 1) = mu γ + ind (Finset.Iic i) := by
  funext a
  rw [Pi.add_apply, ← Fintype.sum_ite_eq' i fun _ => ind (Finset.Iic i) a, mu, mu, mn, mn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [ind, Finset.mem_Iic, Pi.add_apply, Pi.single_apply, Fin.le_def, Fin.ext_iff]
  split_ifs <;> omega

theorem wt_add (x y : Fin m → ℤ) : wt (x + y) = wt x + wt y := by simp [wt, mul_add, Finset.sum_add_distrib]

theorem wt_ind {i : Fin m} {I : Finset (Fin m)} (h : I.card = i.val + 1) (hw : wt (ind I) ≤ wt (ind (Finset.Iic i))) : I = Finset.Iic i := by
  have s : ∀ H : Finset (Fin m), ∑ a, ind H a = H.card := fun H => by simp [ind]
  have h1 : ∀ a ∈ Finset.univ, 0 ≤ (2 * ((a : Fin m).val + 1 : ℤ) - (2 * i.val + 3)) * (ind I a - ind (Finset.Iic i) a) := fun a _ => by
    simp only [ind, Finset.mem_Iic, Fin.le_def]
    split_ifs <;> omega
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (le_antisymm (by
    simp only [sub_mul, mul_sub, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, s, h, Fin.card_Iic]
    rw [wt, wt] at hw
    linarith) (Finset.sum_nonneg h1))
  ext a
  have h3 := (mul_eq_zero.1 (h2 a (Finset.mem_univ a))).resolve_left (by omega)
  simp only [ind] at h3
  split_ifs at h3 <;> simp_all

theorem Tri.step {γ : Fin m → ℕ} {c} (h : Tri γ c) (i : Fin m) : Tri (γ + Pi.single i 1) (ElementaryShiftOnSequences (i.val + 1) c) := by
  intro x hx
  have ha := mu_anti (γ + Pi.single i 1)
  rw [mu_add] at *
  rw [wt_add] at hx
  have hs : ∀ I, wt x = wt (x - ind I) + wt (ind I) := fun I => by rw [← wt_add, sub_add_cancel]
  by_cases hA : Antitone x
  · rw [ElementaryShiftOnSequences, if_pos hA, Finset.sum_eq_single (Finset.Iic i) (fun I hI hn => ?_) (by simp)]
    · exact (h (x - ind (Finset.Iic i)) (by linarith [hs (Finset.Iic i)])).trans (if_congr sub_eq_iff_eq_add rfl rfl)
    · have h1 := not_le.1 fun hw => hn (wt_ind (Finset.mem_powersetCard.1 hI).2 hw)
      refine (h (x - ind I) (by linarith [hs I])).trans (if_neg fun e => ?_)
      rw [← e] at hx
      linarith [hs I]
  · rw [ElementaryShiftOnSequences, if_neg hA, if_neg fun e : x = _ => hA (e.symm ▸ ha)]

theorem tri_zero (β : Multiset ℂ) : Tri (0 : Fin m → ℕ) fun x => schur β (Fin.snoc x 0 : Fin (m + 1) → ℤ) := by
  intro x hx
  have e : mu (0 : Fin m → ℕ) = 0 := funext fun a => by simp [mu, mn]
  rw [e] at hx ⊢
  split_ifs with h
  · subst h
    have e' : (Fin.snoc (0 : Fin m → ℤ) 0 : Fin (m + 1) → ℤ) = 0 := funext fun i => by induction i using Fin.lastCases <;> simp
    simp only [e']
    rw [schur, if_pos (show Antitone 0 from antitone_const), ← Box.jacobiTrudi_om_eq_one (m := m) β, Box.jt]
    congr 1
    ext a b
    simp only [Box.om, of_apply, Pi.zero_apply]
    congr 1; ring
  · refine if_neg fun hA => h (funext fun a => ?_)
    have h1 : ∀ a ∈ Finset.univ, 0 ≤ (((a : Fin m).val : ℤ) + 1) * x a := fun a _ =>
      mul_nonneg (by positivity) (by simpa using hA (Fin.le_last a.castSucc))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (le_antisymm (by simpa [wt] using hx) (Finset.sum_nonneg h1)) a (Finset.mem_univ a)
    exact (mul_eq_zero.1 h2).resolve_left (by omega)

theorem tri_inj {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → (Fin m → ℤ) → ℂ} (h : ∀ γ, Tri γ (c γ)) (u : s → ℂ)
    (hu : ∀ γ' : s, ∑ γ : s, c γ (mu γ'.1) * u γ = 0) : u = 0 := by
  by_contra hn
  obtain ⟨γ, h1, h2⟩ := (Finset.univ.filter fun γ => u γ ≠ 0).exists_min_image (fun γ => wt (mu γ.1))
    ((Function.ne_iff.1 hn).imp fun γ h => by simpa using h)
  have h3 := hu γ
  rw [Finset.sum_eq_single γ (fun δ _ hδ => ?_) (by simp), h γ _ le_rfl] at h3
  · simp_all
  · by_cases h4 : u δ = 0
    · rw [h4, mul_zero]
    · rw [h δ _ (h2 δ (by simpa using h4)), if_neg fun e => hδ (Subtype.ext (mu_inj e)).symm, zero_mul]

theorem fold {A : Type} (e : Fin m → A → A) (P : (Fin m → ℕ) → (A → A) → Prop) (h0 : P 0 id)
    (h : ∀ γ T i, P γ T → P (γ + Pi.single i 1) (e i ∘ T)) (γ : Fin m → ℕ) :
    P γ fun a => (List.finRange m).foldr (fun i b => (e i)^[γ i] b) a := by
  have h1 : ∀ δ T i n, P δ T → P (Pi.single i n + δ) ((e i)^[n] ∘ T) := fun δ T i n hT => by
    induction n with
    | zero => simpa using hT
    | succ n ih =>
      rw [Pi.single_add, add_right_comm, Function.iterate_succ']
      exact h _ _ i ih
  have h2 : ∀ l : List (Fin m), P (l.map fun i => Pi.single i (γ i)).sum fun a => l.foldr (fun i b => (e i)^[γ i] b) a := fun l => by
    induction l with
    | nil => exact h0
    | cons i l ih => exact h1 _ _ i (γ i) ih
  have h3 := h2 (List.finRange m)
  rwa [← Fin.sum_univ_def, Finset.univ_sum_single] at h3

structure Sys {M I Y : Type} [AddCommGroup M] [Module ℂ M] [Fintype I] (N O : Submodule ℂ M) (T : I → M → M)
    (Λ : Y → I → M →ₗ[ℂ] ℂ) (w : Y → M →ₗ[ℂ] ℂ) (c : Matrix I I ℂ) : Prop where
  mem : ∀ i, ∀ φ ∈ N, T i φ ∈ O
  val : ∀ y i i', ∀ φ ∈ N, Λ y i' (T i φ) = c i' i * w y φ
  inj : ∀ u, c *ᵥ u = 0 → u = 0
  sepO : ∀ φ ∈ O, (∀ y i, Λ y i φ = 0) → φ = 0
  sepN : ∀ φ ∈ N, (∀ y, w y φ = 0) → φ = 0

namespace Sys
variable {M I Y : Type} [AddCommGroup M] [Module ℂ M] [Fintype I] {N O : Submodule ℂ M} {T : I → M → M}
  {Λ : Y → I → M →ₗ[ℂ] ℂ} {w : Y → M →ₗ[ℂ] ℂ} {c : Matrix I I ℂ} (h : Sys N O T Λ w c)
include h

theorem add (i) {φ φ'} (a : φ ∈ N) (b : φ' ∈ N) : T i (φ + φ') = T i φ + T i φ' :=
  sub_eq_zero.1 (h.sepO _ (sub_mem (h.mem _ _ (add_mem a b)) (add_mem (h.mem _ _ a) (h.mem _ _ b))) fun y j => by
    simp only [map_sub, map_add, h.val y i j _ a, h.val y i j _ b, h.val y i j _ (add_mem a b)]; ring)

theorem smul (i) (z : ℂ) {φ} (a : φ ∈ N) : T i (z • φ) = z • T i φ :=
  sub_eq_zero.1 (h.sepO _ (sub_mem (h.mem _ _ (N.smul_mem z a)) (O.smul_mem z (h.mem _ _ a))) fun y j => by
    simp only [map_sub, map_smul, h.val y i j _ a, h.val y i j _ (N.smul_mem z a), smul_eq_mul]; ring)

theorem sum (y i) {φ : I → M} (a : ∀ i, φ i ∈ N) : Λ y i (∑ j, T j (φ j)) = (c *ᵥ fun j => w y (φ j)) i := by
  simp only [map_sum, fun j => h.val y j i _ (a j)]; rfl

theorem uniq {φ φ' : I → M} (a : ∀ i, φ i ∈ N) (b : ∀ i, φ' i ∈ N) (e : ∑ j, T j (φ j) = ∑ j, T j (φ' j)) : φ = φ' :=
  funext fun i => sub_eq_zero.1 (h.sepN _ (sub_mem (a i) (b i)) fun y => by
    rw [map_sub]
    refine congrFun (h.inj ((fun j => w y (φ j)) - fun j => w y (φ' j)) (funext fun j => ?_)) i
    rw [mulVec_sub, Pi.sub_apply, ← h.sum y j a, ← h.sum y j b, e, sub_self, Pi.zero_apply])

theorem indep {φ} (a : φ ∈ N) (h0 : φ ≠ 0) : LinearIndependent ℂ fun i => T i φ :=
  Fintype.linearIndependent_iffₛ.2 fun u u' e i => smul_left_injective ℂ h0 (congrFun (h.uniq (φ := fun i => u i • φ) (φ' := fun i => u' i • φ)
    (fun _ => N.smul_mem _ a) (fun _ => N.smul_mem _ a) (by simpa only [h.smul _ _ a] using e)) i)

theorem onto {E : Submodule ℂ M} {y₀ : Y} {b : Y → ℂ} (hE : ∀ ψ ∈ E, ∀ y, w y ψ = b y * w y₀ ψ ∧ ∀ i, Λ y i ψ = b y * Λ y₀ i ψ)
    {φ} (a : φ ∈ N) (h0 : φ ≠ 0) (e : φ ∈ E) (hT : ∀ i, T i φ ∈ E) {ψ} (h1 : ψ ∈ E) (h2 : ψ ∈ O) : ∃ u : I → ℂ, ∑ i, u i • T i φ = ψ := by
  have hw : w y₀ φ ≠ 0 := fun z => h0 (h.sepN _ a fun y => by rw [(hE _ e y).1, z, mul_zero])
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero c.mulVecLin).2 h.inj) fun i => Λ y₀ i ψ / w y₀ φ
  refine ⟨u, sub_eq_zero.1 (h.sepO _ (sub_mem (O.sum_mem fun i _ => O.smul_mem _ (h.mem i _ a)) h2) fun y i => ?_)⟩
  rw [(hE _ (sub_mem (E.sum_mem fun i _ => E.smul_mem _ (hT i)) h1) y).2, map_sub, ← (eq_div_iff hw).1 (congrFun hu i)]
  simp only [map_sum, map_smul, fun j => h.val y₀ j i _ a, smul_eq_mul, mulVecLin_apply, mulVec, dotProduct, Finset.sum_mul, mul_left_comm (u _), mul_assoc,
    sub_self, mul_zero]

theorem span (U : Submodule ℂ M) {s : Set M} (hs : ∀ ψ ∈ s, ∃ φ : I → M, (∀ i, φ i ∈ U ∧ φ i ∈ N) ∧ ∑ i, T i (φ i) = ψ) {ψ} (hψ : ψ ∈ Submodule.span ℂ s) :
    ∃ φ : I → M, (∀ i, φ i ∈ U ∧ φ i ∈ N) ∧ ∑ i, T i (φ i) = ψ := by
  induction hψ using Submodule.span_induction with
  | mem ψ hψ => exact hs ψ hψ
  | zero => exact ⟨0, fun _ => ⟨U.zero_mem, N.zero_mem⟩, Finset.sum_eq_zero fun i _ => by simpa using h.smul i 0 N.zero_mem⟩
  | add _ _ _ _ a b =>
    obtain ⟨φ, a, rfl⟩ := a
    obtain ⟨φ', b, rfl⟩ := b
    exact ⟨φ + φ', fun i => ⟨add_mem (a i).1 (b i).1, add_mem (a i).2 (b i).2⟩,
      (Finset.sum_congr rfl fun i _ => h.add i (a i).2 (b i).2).trans Finset.sum_add_distrib⟩
  | smul z _ _ a =>
    obtain ⟨φ, a, rfl⟩ := a
    exact ⟨z • φ, fun i => ⟨U.smul_mem z (a i).1, N.smul_mem z (a i).2⟩,
      (Finset.sum_congr rfl fun i _ => h.smul i z (a i).2).trans Finset.smul_sum.symm⟩
end Sys

end GeneralLinearForms.Newforms.LocalOldformTheory
