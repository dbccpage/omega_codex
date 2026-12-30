import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.Idealiser

open Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_res
open GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion

variable {R : Type} [Ring R] [Algebra ℂ R] {E : ℕ → ℕ → R} {n k : ℕ}

def NilradicalIdeal (E : ℕ → ℕ → R) (n k : ℕ) : Submodule ℂ R := Submodule.span ℂ {x | ∃ a b r, a < k ∧ k ≤ b ∧ b < n ∧ x = E a b * r}

theorem gen (a b : ℕ) (r : R) (ha : a < k) (hb : k ≤ b) (hn : b < n) : E a b * r ∈ NilradicalIdeal E n k := Submodule.subset_span ⟨a, b, r, ha, hb, hn, rfl⟩

theorem Id_r (x : R) (hx : x ∈ NilradicalIdeal E n k) (r : R) : x * r ∈ NilradicalIdeal E n k := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, b, s, h1, h2, h3, rfl⟩ := hx; rw [mul_assoc]; exact gen _ _ _ h1 h2 h3
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem SatisfiesGlRelations₂.nat (h : SatisfiesGlRelations₂ (RestrictedGenerators E n)) {a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - if d = a then E c b else 0 := by
  simpa [RestrictedGenerators] using h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩

theorem levi (h : SatisfiesGlRelations₂ (RestrictedGenerators E n)) {c d : ℕ} (hc : c < n) (hd : d < n) (hcd : c < k ↔ d < k) : E c d ∈ Idealiser R (NilradicalIdeal E n k) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, s, h1, h2, h3, rfl⟩ := hx
    rw [← mul_assoc, eq_add_of_sub_eq (h.nat hc hd (by omega : a < n) h3), add_mul, sub_mul, mul_assoc]
    refine add_mem (sub_mem ?_ ?_) (gen _ _ _ h1 h2 h3) <;> split_ifs
    · exact gen _ _ _ (by omega) h2 h3
    · simp
    · exact gen _ _ _ h1 (by omega) hd
    · simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem fact (h : SatisfiesGlRelations₂ (RestrictedGenerators E n)) {p : ℕ} (hp : p + k ≤ n) (u : ℂ) :
    Bd E (p + k) (p + k) u - Bd E p (p + k) u * Bd E k k (u - p / 2) ∈ NilradicalIdeal E n k := by
  have := block (NilradicalIdeal E n k) Id_r k p (AA E (p + k) u) (fun a ha b hb hb' => by
    rw [AA, if_neg (by omega), add_zero, ← mul_one (E _ _)]
    exact gen _ _ _ (by omega) (by omega) (by omega)) (fun a ha b hb => by
    refine (Idealiser R (NilradicalIdeal E n k)).add_mem (levi h (by omega) (by omega) (by omega)) ?_
    split_ifs
    · exact Subalgebra.algebraMap_mem _ _
    · exact Subalgebra.zero_mem _)
  rwa [AA_add_index_eq_shift] at this

theorem B_mem (h : SatisfiesGlRelations₂ (RestrictedGenerators E n)) {p : ℕ} (hp : p + k ≤ n) (u : ℂ) : Bd E p (p + k) u ∈ Idealiser R (NilradicalIdeal E n k) :=
  mem_Bd _ _ _ _ _ fun a ha b hb => levi h (by omega) (by omega) (by omega)
theorem c_mem (h : SatisfiesGlRelations₂ (RestrictedGenerators E n)) (hp : k ≤ n) (u : ℂ) : Bd E k k u ∈ Idealiser R (NilradicalIdeal E n k) :=
  mem_Bd _ _ _ _ _ fun a ha b hb => levi h (by omega) (by omega) (by omega)

theorem Bc (h : SatisfiesGlRelations₂ (RestrictedGenerators E n)) {p : ℕ} (hp : p + k ≤ n) (u v : ℂ) : Commute (Bd E k k v) (Bd E p (p + k) u) := by
  refine comm_Bd _ _ _ _ _ fun a ha b hb => (comm_Bd _ _ _ _ _ fun c hc d hd => ?_).symm
  rw [Commute, SemiconjBy, ← sub_eq_zero, h.nat (by omega) (by omega) (by omega) (by omega), if_neg (by omega), if_neg (by omega), sub_zero]

theorem cc' (h : SatisfiesGlRelations₂ (RestrictedGenerators E n)) (hp : k ≤ n) (u v : ℂ) : Commute (Bd E k k u) (Bd E k k v) := by
  rw [← cdet_Er_eq_Bd (h.le hp), ← cdet_Er_eq_Bd (h.le hp)]; exact commute_capelliDet (h.le hp) u v

theorem prod_mem_nilradicalIdeal {p : ℕ} (h : SatisfiesGlRelations₂ (RestrictedGenerators E (p + k))) (hk : 0 < k) (l : List ℂ)
    (hl : ∀ u, Bd E (p + k) (p + k) u = algebraMap ℂ R (l.map (u + ·)).prod) :
    (l.map fun z => Bd E k k (-z - p / 2)).prod ∈ NilradicalIdeal E (p + k) k := by
  set I := NilradicalIdeal E (p + k) k
  let L : ℕ → ℕ → Idealiser R I := fun a b => if h : E a b ∈ Idealiser R I then ⟨E a b, h⟩ else 0
  have hL : ∀ q j u, (∀ a < q, ∀ b < q, E (j - (a + 1)) (j - (b + 1)) ∈ Idealiser R I) → (Bd L q j u).1 = Bd E q j u := by
    intro q j u hq
    refine (Bd_map (Idealiser R I).val L q j u).trans (rowDetNat_congr fun a ha b hb => ?_)
    simp only [AA, L, dif_pos (hq _ hb _ ha), Subalgebra.coe_val]
  have hc : ∀ u, (Bd L k k u).1 = Bd E k k u := fun u => hL _ _ _ fun a ha b hb => levi h (by omega) (by omega) (by omega)
  have hB : ∀ u, (Bd L p (p + k) u).1 = Bd E p (p + k) u := fun u => hL _ _ _ fun a ha b hb => levi h (by omega) (by omega) (by omega)
  have e : (l.map fun z => Bd E k k (-z - p / 2)).prod = ((l.map fun z => Bd L k k (-z - p / 2)).prod).1 := by
    rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun z _ => (hc _).symm)
  rw [e, ← phi_zero I Id_r]
  rcases subsingleton_or_nontrivial (Module.End ℂ (R ⧸ I)) with hs | hs
  · exact Subsingleton.elim _ _
  obtain ⟨c, c1, c2, c3⟩ := Bd_pol (fun a b => phi I (L a b)) k k (-(p / 2))
  obtain ⟨B, -, -, B3⟩ := Bd_pol (fun a b => phi I (L a b)) p (p + k) 0
  simp only [← Bd_map, add_zero, ← sub_eq_add_neg] at c3 B3
  have := divide c c1 (by omega) (fun z => ev_inj (p := C _ * c) (q := c * C _) fun u => by
    rw [map_mul, map_mul, ev_C, c3, c3, ← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext (by rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hc, hc]; exact cc' h (by omega) _ _)) (l.map fun z => -z) B 1
    (ev_inj fun u => by
      rw [C_1, mul_one, map_mul, c3, B3, ← map_mul, map_list_prod, List.map_map, List.map_map]
      have e2 : (l.map ((⇑(ev u) ∘ fun z => X - C (algebraMap ℂ (Module.End ℂ (R ⧸ I)) z)) ∘ fun z => -z)).prod =
          phi I (algebraMap ℂ _ (l.map (u + ·)).prod) := by
        rw [AlgHom.commutes, map_list_prod, List.map_map]
        exact congrArg _ (List.map_congr_left fun z _ => by simp [ev_X, ev_C])
      rw [e2, ← sub_eq_zero, ← map_sub, phi_zero I Id_r, ← neg_mem_iff, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, hc, hB, neg_sub,
        (Bc h le_rfl _ _).eq, Subalgebra.coe_algebraMap, ← hl]
      exact fact h le_rfl u)
  rw [mul_one, List.map_map] at this
  rw [map_list_prod, List.map_map, ← this]
  exact congrArg _ (List.map_congr_left fun z _ => by simp [c3])

theorem pure {p : ℕ} (h : SatisfiesGlRelations₂ (RestrictedGenerators E (p + 1 + k))) (hk : 0 < k) (l : List ℂ)
    (hl : ∀ u, Bd E (p + 1 + k) (p + 1 + k) u = algebraMap ℂ R (l.map (u + ·)).prod) :
    (l.map fun z => Bd E (p + k) (p + k) (-z - 1 / 2)).prod ∈ NilradicalIdeal E (p + 1 + k) k := by
  have h0 := prod_mem_nilradicalIdeal h hk l hl
  have key : ∀ (l : List ℂ) (y : R), y ∈ Idealiser R (NilradicalIdeal E (p + 1 + k) k) → (∀ v, Commute y (Bd E p (p + k) v)) →
      y * (l.map fun z => Bd E k k (-z - (p + 1 : ℕ) / 2)).prod ∈ NilradicalIdeal E (p + 1 + k) k →
      y * (l.map fun z => Bd E (p + k) (p + k) (-z - 1 / 2)).prod ∈ NilradicalIdeal E (p + 1 + k) k := by
    intro l
    induction l with
    | nil => exact fun _ _ _ h => h
    | cons z l ih =>
      intro y hy hc H
      rw [List.map_cons, List.prod_cons, ← mul_assoc] at H
      have h1 := ih _ (mul_mem hy (c_mem (k := k) h (by omega) _)) (fun v => (hc v).mul_left (Bc (k := k) (p := p) h (by omega) _ _)) H
      have h2 := fact (k := k) h (p := p) (by omega) (-z - 1 / 2)
      rw [show -z - 1 / 2 - (p : ℂ) / 2 = -z - (p + 1 : ℕ) / 2 by push_cast; ring] at h2
      have h3 := add_mem (hy _ (Id_r _ h2 (l.map fun z => Bd E (p + k) (p + k) (-z - 1 / 2)).prod)) (B_mem (k := k) h (p := p) (by omega) (-z - 1 / 2) _ h1)
      rw [List.map_cons, List.prod_cons]
      convert h3 using 1
      simp only [← mul_assoc, ← (hc _).eq, sub_mul, mul_sub, sub_add_cancel]
  simpa using key l 1 (one_mem _) (fun _ => Commute.one_left _) (by simpa using h0)

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_res
