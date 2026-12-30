import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.Gal.NonSpan
open Module Finset
variable {n : ℕ} {k : Type} [Field k]

variable (n k) in
abbrev O : Type := Ot (0 : Fin n → k)
def ent : O n k ≃ₗ[k] Mat n k := (Ot.of 0).symm
@[simp] theorem ent_of (y : Mat n k) : ent (Ot.of 0 y) = y := rfl
@[simp] theorem ent_one : ent (1 : O n k) = 1 := rfl
theorem finrank_O : finrank k (O n k) = (n + 1) ^ 2 := by simp [ent.finrank_eq, finrank_matrix, sq]

variable {x y : O n k} {i m l : Fin (n + 1)} {s : Bool} {u u' v v' : (O n k)ˣ} {𝒜 : Submodule k (O n k)}

theorem ent_mul (x y : O n k) (i l) :
    ent (x * y) i l = ∑ m, if i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i then ent x i m * ent y m l else 0 :=
  (orderMul_apply 0 (ent x) (ent y) i l).trans (sum_congr rfl fun m _ => by rw [cst_zero]; split_ifs <;> simp)
theorem ent_diag (x y : O n k) (i) : ent (x * y) i i = ent x i i * ent y i i := by
  rw [ent_mul, Fintype.sum_eq_single i fun m h => if_neg (by omega), if_pos (by omega)]
theorem ent_adj (x y : O n k) (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) :
    ent (x * y) i l = ent x i i * ent y i l + ent x i l * ent y l l := by
  rw [ent_mul, Fintype.sum_eq_add i l (by omega) fun m h => if_neg (by omega), if_pos (by omega), if_pos (by omega)]
theorem ent_ne (h : ent (x * y) i l ≠ 0) : ∃ m, (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) ∧ ent x i m ≠ 0 ∧ ent y m l ≠ 0 := by
  rw [ent_mul] at h
  obtain ⟨m, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [ite_ne_right_iff, mul_ne_zero_iff] at h
  exact ⟨m, h⟩

def borel₂ (s : Bool) (u : (O n k)ˣ) : Submodule k (O n k) :=
  (tri n k s).comap (ent.toLinearMap ∘ₗ LinearMap.mulRight k u.1 ∘ₗ LinearMap.mulLeft k u⁻¹.1)
theorem mem_borel_iff_conj_mem_triangular : y ∈ borel₂ s u ↔ ent (u⁻¹.1 * y * u.1) ∈ tri n k s := .rfl
theorem mul_mem_borel (a : x ∈ borel₂ s u) (b : y ∈ borel₂ s u) : x * y ∈ borel₂ s u := by
  have : ent ((u⁻¹.1 * x * u.1) * (u⁻¹.1 * y * u.1)) ∈ tri n k s := (triangularAlgebraMul_mem_triangular 0 (mem_borel_iff_conj_mem_triangular.1 a) (mem_borel_iff_conj_mem_triangular.1 b)).1
  simpa [mem_borel_iff_conj_mem_triangular, mul_assoc] using this
theorem conj_diag (u : (O n k)ˣ) (y : O n k) (i) : ent (u⁻¹.1 * y * u.1) i i = ent y i i := by
  rw [ent_diag, ent_diag, mul_right_comm, ← ent_diag]; simp

theorem ent_eq_zero_of_mem_borel_of_out (h : y ∈ borel₂ s u) (d : ∀ i, ent y i i = 0) (o : Out s i l) : ent y i l = 0 := by
  by_contra c
  rw [show y = u.1 * (u⁻¹.1 * y * u.1) * u⁻¹.1 by simp [mul_assoc]] at c
  obtain ⟨b, hb, c, -⟩ := ent_ne c
  obtain ⟨a, ha, -, c⟩ := ent_ne c
  rcases eq_or_ne a b with rfl | e
  · exact c (by rw [conj_diag, d])
  · exact c (mem_borel_iff_conj_mem_triangular.1 h _ _ (by cases s <;> simp only [Out, if_true, Bool.false_eq_true, if_false] at o ⊢ <;> omega))

theorem ent_adjacent_of_mem_borel (h : y ∈ borel₂ s u) (d : ∀ i, ent u.1 i i = 1) (o : Out s i l) (a : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) :
    ent y i l = ent u.1 i l * (ent y l l - ent y i i) := by
  have : ent (y * u.1) i l = ent (u.1 * (u⁻¹.1 * y * u.1)) i l := by simp [mul_assoc]
  rw [ent_adj _ _ a, ent_adj u.1 _ a, conj_diag, mem_borel_iff_conj_mem_triangular.1 h _ _ o, d, d] at this
  linear_combination this

def Full (𝒜 : Submodule k (O n k)) (u : Bool → (O n k)ˣ) : Prop :=
  ∀ d : Fin (n + 1) → k, ∃ y ∈ 𝒜, (∀ s, y ∈ borel₂ s (u s)) ∧ ∀ i, ent y i i = d i

theorem finrank_inf_borel_add_le (𝒜 : Submodule k (O n k)) (u : Bool → (O n k)ˣ) :
    finrank k ↥(𝒜 ⊓ borel₂ true (u true)) + finrank k ↥(𝒜 ⊓ borel₂ false (u false)) ≤ finrank k 𝒜 + n + 1 ∧
    (¬ Full 𝒜 u → finrank k ↥(𝒜 ⊓ borel₂ true (u true)) + finrank k ↥(𝒜 ⊓ borel₂ false (u false)) ≤ finrank k 𝒜 + n) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (𝒜 ⊓ borel₂ true (u true)) (𝒜 ⊓ borel₂ false (u false))
  have h2 := Submodule.finrank_mono (sup_le (inf_le_left (a := 𝒜) (b := borel₂ true (u true))) (inf_le_left (b := borel₂ false (u false))))
  generalize hC : 𝒜 ⊓ borel₂ true (u true) ⊓ (𝒜 ⊓ borel₂ false (u false)) = C at h1
  have m (y : C) (s) : y.1 ∈ borel₂ s (u s) := by cases s; exacts [(hC.ge y.2).2.2, (hC.ge y.2).1.2]
  let f : C →ₗ[k] Fin (n + 1) → k := Matrix.diagLinearMap _ k k ∘ₗ ent.toLinearMap ∘ₗ C.subtype
  have inj : Function.Injective f := (injective_iff_map_eq_zero _).2 fun y e => Subtype.ext <| ent.map_eq_zero_iff.1 <| by
    ext i l
    rcases lt_trichotomy i l with h | rfl | h
    · exact ent_eq_zero_of_mem_borel_of_out (m y false) (congrFun e) (by simpa [Out])
    · exact congrFun e i
    · exact ent_eq_zero_of_mem_borel_of_out (m y true) (congrFun e) (by simpa [Out])
  have h3 : finrank k C ≤ n + 1 := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  refine ⟨by omega, fun H => by_contra fun c => H fun d => ?_⟩
  obtain ⟨y, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_fin_fun]; omega)).1 inj d
  exact ⟨y, (hC.ge y.2).1.1, m y, congrFun e⟩

def Lead (y : O n k) (i l : Fin (n + 1)) : Prop :=
  ent y i l ≠ 0 ∧ ∀ a c, ent y a c ≠ 0 → a = i ∧ c = l ∨ i.1 - l.1 + (l.1 - i.1) < a.1 - c.1 + (c.1 - a.1)

theorem Lead.mul (a : Lead x i m) (b : Lead y m l) (h : i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) : Lead (x * y) i l := by
  refine ⟨?_, fun _ _ c => ?_⟩
  · rw [ent_mul, Fintype.sum_eq_single m fun j e => by_contra fun c => ?_, if_pos h]
    · exact mul_ne_zero a.1 b.1
    rw [← ne_eq, ite_ne_right_iff, mul_ne_zero_iff] at c
    have := a.2 _ _ c.2.1; have := b.2 _ _ c.2.2; have := c.1; omega
  · obtain ⟨j, _, c, d⟩ := ent_ne c
    have := a.2 _ _ c; have := b.2 _ _ d; omega

theorem eq_top_of_lead (H : ∀ i l, ∃ y ∈ 𝒜, Lead y i l) : 𝒜 = ⊤ := by
  let e (q : Fin (n + 1) × Fin (n + 1)) : O n k := ent.symm (Matrix.single q.1 q.2 1)
  have he (y : O n k) : ∑ q, ent y q.1 q.2 • e q = y := ent.injective <| by
    simpa [e, Fintype.sum_prod_type] using (Matrix.matrix_eq_sum_single (ent y)).symm
  have key (r : ℕ) : ∀ q : Fin (n + 1) × Fin (n + 1), n < q.1.1 - q.2.1 + (q.2.1 - q.1.1) + r → e q ∈ 𝒜 := by
    induction r with
    | zero => intro q h; omega
    | succ r ih =>
      intro q h
      obtain ⟨y, m, a, b⟩ := H q.1 q.2
      rw [← he y, ← add_sum_erase _ _ (mem_univ q), 𝒜.add_mem_iff_left (sum_mem fun t ht => ?_), 𝒜.smul_mem_iff a] at m
      · exact m
      by_cases c : ent y t.1 t.2 = 0
      · simp [c]
      have := (b _ _ c).resolve_left fun e => ne_of_mem_erase ht (Prod.ext e.1 e.2)
      exact 𝒜.smul_mem _ (ih t (by omega))
  exact eq_top_iff.2 fun y _ => he y ▸ sum_mem fun q _ => 𝒜.smul_mem _ (key (n + 1) q (by omega))

theorem Full.eq_top {u v : Bool → (O n k)ˣ} (hu : Full 𝒜 u) (hv : Full 𝒜 v) (mul : ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x * y ∈ 𝒜)
    (du : ∀ s i, ent (u s).1 i i = 1) (dv : ∀ s i, ent (v s).1 i i = 1)
    (ne : ∀ s i l, Out s i l → i.1 + 1 = l.1 ∨ l.1 + 1 = i.1 → ent (u s).1 i l ≠ ent (v s).1 i l) : 𝒜 = ⊤ := by
  choose a ma ba da using fun i => hu (Pi.single i 1)
  choose b mb bb db using fun i => hv (Pi.single i 1)
  have sa {i c d} (h : ent (a i) c d ≠ 0) : c = i ∨ c ≠ d := by
    by_contra! e; exact h (by rw [← e.2, da, Pi.single_eq_of_ne e.1])
  have adj {i l : Fin (n + 1)} (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) : ∃ y ∈ 𝒜, Lead y i l := by
    have d0 (j) : ent (a l - b l) j j = 0 := by simp [da, db]
    have il : i ≠ l := by omega
    refine ⟨a i * (a l - b l) * a l, mul _ (mul _ (ma i) _ (sub_mem (ma l) (mb l))) _ (ma l), ?_, fun _ _ c => ?_⟩
    · obtain ⟨s, o⟩ : ∃ s, Out s i l := il.lt_or_gt.elim (fun _ => ⟨false, by simpa [Out]⟩) fun _ => ⟨true, by simpa [Out]⟩
      rw [ent_adj _ _ h, ent_adj (a i) _ h, ent_diag, d0, d0]
      simpa [da, db, ent_adjacent_of_mem_borel (ba l s) (du s) o h, ent_adjacent_of_mem_borel (bb l s) (dv s) o h, il, sub_eq_zero] using ne s i l o h
    · obtain ⟨j, _, c, c3⟩ := ent_ne c
      obtain ⟨j', _, c1, c2⟩ := ent_ne c
      have := sa c1; have := sa c3; have : j' ≠ j := fun e => c2 (e ▸ d0 _)
      omega
  have key (r : ℕ) : ∀ i l : Fin (n + 1), i.1 - l.1 + (l.1 - i.1) = r → ∃ y ∈ 𝒜, Lead y i l := by
    induction r with
    | zero =>
      intro i l h
      obtain rfl : i = l := by omega
      exact ⟨a i, ma i, by simp [da], fun _ _ c => by have := sa c; omega⟩
    | succ r ih =>
      intro i l h
      obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1), m.1 = i.1 + 1 ∧ m ≤ l ∨ m.1 + 1 = i.1 ∧ l ≤ m := by
        by_cases c : i < l
        · exact ⟨⟨i + 1, by omega⟩, .inl ⟨rfl, c⟩⟩
        · exact ⟨⟨i - 1, by omega⟩, .inr ⟨by dsimp only; omega, by rw [Fin.le_def]; dsimp only; omega⟩⟩
      obtain ⟨x, mx, lx⟩ := adj (i := i) (l := m) (by omega)
      obtain ⟨y, my, ly⟩ := ih m l (by omega)
      exact ⟨_, mul _ mx _ my, lx.mul ly (by omega)⟩
  exact eq_top_of_lead fun i l => key _ i l rfl

end ArtinAllFields.Gal.NonSpan
