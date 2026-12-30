import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Symbols.RegularCochains
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.L.BerkovichSpaces.CochainSymbols
variable {p : ℕ} [Fact p.Prime] {R V ι : Type} [CommRing R] [Algebra ℂ_[p] R] {x : Pt p R} {k : ℤ}

section Koszul
variable (u : V → R) (σ : V → 𝔸 p R)

def ins (v : V) : (List V → R) →ₗ[R] List V → R := .funLeft R R (List.cons v)

def wedge (F : List V → R) : List V → R
  | [] => 0
  | v :: l => u v * F l - wedge (ins v F) l

theorem ins_wedge_eq_sub (v F) : ins v (wedge u F) = u v • F - wedge u (ins v F) := rfl

def kos : List V → (List V → R) →ₗ[R] 𝔸 p R
  | [] => (LinearMap.proj [] : (List V → R) →ₗ[R] R).smulRight 1
  | v :: L => .mulLeft R (1 + u v • σ v) ∘ₗ kos L + .mulLeft R (d (σ v)) ∘ₗ kos L ∘ₗ ins v

theorem kos_nil (F) : kos u σ [] F = F [] • 1 := rfl
theorem kos_cons (v L F) : kos u σ (v :: L) F = (1 + u v • σ v) * kos u σ L F + d (σ v) * kos u σ L (ins v F) := rfl

theorem kos_top (L F) (h : ∀ l : List V, l.length < List.length L → F l = 0) : kos u σ L F = F L • (L.map fun v => d (σ v)).prod := by
  induction L generalizing F with
  | nil => rfl
  | cons v L ih => rw [kos_cons, ih F fun l e => h l (e.trans (by simp)), ih (ins v F) fun l e => h _ (by simpa), h L (by simp)]; simp [ins]

theorem wedge_ofFn {n} (F) (v : Fin (n + 1) → V) : wedge u F (.ofFn v) = ∑ i : Fin (n + 1), (-1) ^ i.1 * u (v i) * F (.ofFn fun j => v (i.succAbove j)) := by
  induction n generalizing F with
  | zero => simp [wedge]
  | succ n ih => rw [List.ofFn_succ, wedge, ih, Fin.sum_univ_succ (n := n + 1)]; simp [pow_succ, ins, sub_eq_add_neg]

def IsConcentratedInDegree (k : ℤ) (F : List V → R) : Prop := ∀ l : List V, (l.length : ℤ) ≠ k → F l = 0
theorem IsConcentratedInDegree.ins {F : List V → R} (h : IsConcentratedInDegree k F) (v) : IsConcentratedInDegree (k - 1) (ins v F) := fun l e => h _ (by rw [List.length_cons]; omega)

theorem exists_det {n : ℕ} (A : V → Fin n → R) (z : Fin n → R) (hu : ∀ v, u v = ∑ i, A v i * z i) :
    ∃ F, IsConcentratedInDegree n F ∧ wedge u F = 0 ∧ ∀ v : Fin n → V, F (.ofFn v) = (Matrix.of fun i => A (v i)).det := by
  obtain ⟨F, h, e⟩ : ∃ F, IsConcentratedInDegree n F ∧ ∀ v : Fin n → V, F (.ofFn v) = (Matrix.of fun i => A (v i)).det :=
    ⟨Function.extend List.ofFn (fun v : Fin n → V => (Matrix.of fun i => A (v i)).det) 0,
      fun l h => Function.extend_apply' _ _ _ fun ⟨v, e⟩ => h (by simp [← e]), List.ofFn_injective.extend_apply _ _⟩
  refine ⟨F, h, funext (List.forall_iff_forall_tuple.2 ?_), e⟩
  rintro (_ | m) v
  · rfl
  rw [wedge_ofFn]
  obtain rfl | ne := eq_or_ne m n
  · simp only [hu, e, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_comm.trans (Finset.sum_eq_zero fun j _ => ?_)
    rw [← mul_zero (z j), ← Matrix.det_zero_of_column_eq (M := .of fun i => Matrix.vecCons (A (v i) j) (A (v i))) j.succ_ne_zero fun _ => rfl,
      Matrix.det_succ_column_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [Matrix.submatrix]; ring
  · exact Finset.sum_eq_zero fun i _ => by rw [h _ (by simpa), mul_zero]

variable {u σ} {r : V → ℝ} (h : ∀ v, IsSig (r v) (u v) (σ v))
include h

theorem d_kos (L F) : d (kos u σ L F) = kos u σ L (wedge u F) := by
  induction L generalizing F with
  | nil => simp [kos_nil, wedge]
  | cons v L ih => simp [kos_cons, add_mul, mul_sub, d_mul (h v).rep.deg, d_d_mul (h v).rep.deg, ih, ins_wedge_eq_sub]; abel

theorem deg_op (v) {a b} (ha : a ∈ Deg k) (hb : b ∈ Deg (k - 1)) : (1 + u v • σ v) * a + d (σ v) * b ∈ Deg k :=
  add_mem (deg_mul (add_mem rep_one.deg ((h v).rep.smul _).deg) ha) (deg_mul (h v).rep_d.deg hb)

theorem one_add_mul_add_d_mul_mem_nullNear {v} {L : List V} {a b} (H : (∃ w ∈ L, r w < x (u w)) → a ∈ NullNear x ∧ b ∈ NullNear x) (o : ∃ w ∈ v :: L, r w < x (u w)) :
    (1 + u v • σ v) * a + d (σ v) * b ∈ NullNear x := ((List.exists_mem_cons_iff ..).1 o).elim
  (fun l => add_mem (mul_mem_nullNear ((h v).out x l).1 _) (mul_mem_nullNear ((h v).out x l).2 _)) fun o => add_mem (mul_mem_null₂ _ (H o).1) (mul_mem_null₂ _ (H o).2)

theorem deg_kos (L) {F} (m : IsConcentratedInDegree k F) : kos u σ L F ∈ Deg k := by
  induction L generalizing F k with
  | nil => obtain rfl | e := eq_or_ne 0 k; exacts [(rep_one.smul _).deg, by simp [kos_nil, m [] e]]
  | cons v L ih => exact deg_op h v (ih m) (ih (m.ins v))

theorem koszul_mem_nullNear {L : List V} (F) (o : ∃ w ∈ L, r w < x (u w)) : kos u σ L F ∈ NullNear x := by
  induction L generalizing F with
  | nil => simp at o
  | cons v L ih => exact one_add_mul_add_d_mul_mem_nullNear h (fun o => ⟨ih _ o, ih _ o⟩) o

theorem homotopy {L L' : List V} (s : L.Sublist L') : ∃ H : (List V → R) →ₗ[R] 𝔸 p R, (∀ k F, IsConcentratedInDegree k F → H F ∈ Deg (k - 1)) ∧
    (∀ F (x : Pt p R), (∃ w ∈ L, r w < x (u w)) → H F ∈ NullNear x) ∧ ∀ F, kos u σ L' F = kos u σ L F + d (H F) + H (wedge u F) := by
  induction s with
  | slnil => exact ⟨0, by simp⟩
  | @cons L L' v s ih =>
    obtain ⟨H, a, b, c⟩ := ih
    refine ⟨H + .mulLeft R (σ v) ∘ₗ kos u σ L' ∘ₗ ins v, fun k F m => add_mem (a k F m) (deg_mul (h v).rep.deg (deg_kos h L' (m.ins v))),
      fun F x o => add_mem (b F x o) (mul_mem_null₂ _ (koszul_mem_nullNear h _ (o.imp fun _ m => ⟨s.subset m.1, m.2⟩))), fun F => ?_⟩
    simp [kos_cons, add_mul, mul_sub, d_mul (h v).rep.deg, d_kos h, ins_wedge_eq_sub]
    linear_combination (norm := abel) c F
  | cons_cons v s ih =>
    obtain ⟨H, a, b, c⟩ := ih
    refine ⟨.mulLeft R (1 + u v • σ v) ∘ₗ H + .mulLeft R (d (σ v)) ∘ₗ (-H) ∘ₗ ins v, fun k F m => deg_op h v (a k F m) (neg_mem (a _ _ (m.ins v))),
      fun F x => one_add_mul_add_d_mul_mem_nullNear h fun o => ⟨b _ x o, neg_mem (b _ x o)⟩, fun F => ?_⟩
    simp [kos_cons, add_mul, mul_add, mul_sub, d_mul (h v).rep.deg, d_d_mul (h v).rep.deg, c, ins_wedge_eq_sub]; abel

theorem prod_d_mem_nullNear {L : List V} : (∃ w ∈ L, r w < x (u w)) → (L.map fun v => d (σ v)).prod ∈ NullNear x := fun ⟨v, m, l⟩ => by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m
  simpa using mul_mem_null₂ _ (mul_mem_nullNear ((h v).out x l).2 _)

theorem rep_prod (L : List V) : Rep L.length (L.map fun v => AlexanderSpanierDeRhamCochain.inv (r v / 2) (u v) * AlexanderSpanierDeRhamCochain.radialCocycle (r v) (u v)).prod (L.map fun v => d (σ v)).prod := by
  induction L with
  | nil => exact rep_one
  | cons v L ih => exact (h v).rep_d.mul ih (by simp [add_comm])

end Koszul

variable [Fintype ι] {Z : Set (Pt p R)} {r s : ι → ℝ} {u w : ι → R} {κ a b : 𝔸 p R}

variable (p) in
def symb (r : ι → ℝ) (u : ι → R) : 𝔸 p R := (Finset.univ.toList.map fun i => d (sig p (r i) (u i))).prod
def tube (r : ι → ℝ) (u : ι → R) : Set (Pt p R) := {x | ∀ i, x (u i) ≤ r i}

variable (p) in
theorem rep_symb (h : ∀ i, 0 < r i) (u : ι → R) : Rep (Fintype.card ι) (AlexanderSpanierDeRhamCochain.symbol r u) (symb p r u) := by
  rw [← Finset.card_univ, ← Finset.length_toList]; exact rep_prod (fun i => isSig p (h i) (u i)) _
theorem symbol_mem_nullNear (h : ∀ i, 0 < r i) (o : x ∉ tube r u) : symb p r u ∈ NullNear x := prod_d_mem_nullNear (fun i => isSig p (h i) (u i)) (by simpa [tube] using o)

def CompactSupportCoboundaries (Z : Set (Pt p R)) (k : ℤ) : Submodule R (𝔸 p R) where
  carrier := {a | ∃ b ∈ Deg (k - 1), ∃ K ⊆ Z, IsCompact K ∧ ∀ x ∈ Z, (x ∉ K → b ∈ NullNear x) ∧ a - d b ∈ NullNear x}
  zero_mem' := ⟨0, zero_mem _, ∅, by simp⟩
  add_mem' := fun ⟨_, m, _, s, c, h⟩ ⟨_, m', _, s', c', h'⟩ => ⟨_, add_mem m m', _, Set.union_subset s s', c.union c', fun x z =>
    ⟨fun n => add_mem ((h x z).1 (n ∘ .inl)) ((h' x z).1 (n ∘ .inr)), by rw [map_add, add_sub_add_comm]; exact add_mem (h x z).2 (h' x z).2⟩⟩
  smul_mem' := fun u _ ⟨_, m, K, s, c, h⟩ => ⟨_, Submodule.smul_mem _ u m, K, s, c, fun x z =>
    ⟨fun n => Submodule.smul_mem _ u ((h x z).1 n), by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ u (h x z).2⟩⟩

theorem mul_symbol_mem_exact_of_null (h : ∀ i, 0 < r i) (n : ∀ x ∈ Z, x ∈ tube r u → κ ∈ NullNear x) : κ * symb p r u ∈ CompactSupportCoboundaries Z k :=
  ⟨0, zero_mem _, ∅, by simpa using fun x z => (em _).elim (fun t => mul_mem_nullNear (n x z t) _) fun t => mul_mem_null₂ κ (symbol_mem_nullNear h t)⟩

def IsCompactlySupportedNear (Z T : Set (Pt p R)) (κ : 𝔸 p R) : Prop := κ ∈ Deg 0 ∧ ∃ K ⊆ Z, IsCompact K ∧ ∀ x ∈ Z, x ∈ T → (x ∉ K → κ ∈ NullNear x) ∧ d κ ∈ NullNear x

theorem IsCompactlySupportedNear.ex {T} (m : b ∈ Deg (k - 1)) (n : ∀ x ∉ T, b ∈ NullNear x) : IsCompactlySupportedNear Z T κ → κ * d b ∈ CompactSupportCoboundaries Z k := fun ⟨e, K, s, c, h⟩ =>
  ⟨κ * b, deg_mul e m, K, s, c, fun x z => by
    rw [d_mul e, sub_add_cancel_right, neg_mem_iff]
    by_cases t : x ∈ T
    exacts [⟨fun o => mul_mem_nullNear ((h x z t).1 o) _, mul_mem_nullNear (h x z t).2 _⟩, ⟨fun _ => mul_mem_null₂ _ (n x t), mul_mem_null₂ _ (n x t)⟩]⟩

variable [DecidableEq ι]

theorem law (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (A : Matrix ι ι R) (hA : A *ᵥ u = w) (o : IsCompactlySupportedNear Z (tube r u) κ) (o' : IsCompactlySupportedNear Z (tube s w) κ) :
    κ * symb p r u - A.det • (κ * symb p s w) ∈ CompactSupportCoboundaries Z (Fintype.card ι) := by
  obtain ⟨n, e, he⟩ : ∃ (n : ℕ) (e : Fin n ≃ ι), Finset.univ.toList = List.ofFn e :=
    ⟨_, Finset.univ.nodup_toList.getEquivOfForallMemList _ (by simp), (List.ofFn_get _).symm⟩
  obtain ⟨F, m, z, hF⟩ := exists_det (Sum.elim u w) (fun v j => Matrix.fromRows 1 A v (e j)) (fun j => u (e j)) fun v => by
    rw [e.sum_comp fun j => Matrix.fromRows 1 A v j * u j]; subst hA; cases v; exacts [(congrFun (Matrix.one_mulVec u) _).symm, rfl]
  have h (v) := isSig p (r := Sum.elim r s v) (v.rec hr hs) (Sum.elim u w v)
  obtain ⟨H, a, b, c⟩ := homotopy h (List.sublist_append_left (.ofFn fun i => .inl (e i)) (.ofFn fun i => .inr (e i)))
  obtain ⟨H', a', b', c'⟩ := homotopy h (List.sublist_append_right (.ofFn fun i => .inl (e i)) (.ofFn fun i => .inr (e i)))
  have q := (c F).symm.trans (c' F)
  rw [kos_top _ _ _ F fun l e => m l (by simpa using e.ne), kos_top _ _ _ F fun l e => m l (by simpa using e.ne), hF, hF, z] at q
  have dt (B : Matrix ι ι R) : (Matrix.of fun i j => B (e i) (e j)).det = B.det := B.det_submatrix_equiv_self e
  replace q : symb p r u + d (H F) = A.det • symb p s w + d (H' F) := by
    simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, dt] at q
    simpa [symb, he, Function.comp_def] using q
  rw [← mul_smul_comm, ← mul_sub, sub_eq_sub_iff_add_eq_add.2 (q.trans (add_comm _ _)), mul_sub, ← Fintype.card_congr e, Fintype.card_fin]
  exact sub_mem (o'.ex (a' _ F m) fun x t => b' F x (let ⟨i, l⟩ := e.surjective.exists.1 (not_forall.1 t); ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, not_le.1 l⟩))
    (o.ex (a _ F m) fun x t => b F x (let ⟨i, l⟩ := e.surjective.exists.1 (not_forall.1 t); ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, not_le.1 l⟩))

theorem kill (hr : ∀ i, 0 < r i) (o : IsCompactlySupportedNear Z (tube r u) κ) {g : R} (h : g ∈ Ideal.span (Set.range u)) : g • (κ * symb p r u) ∈ CompactSupportCoboundaries Z (Fintype.card ι) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  simp only [Finset.sum_smul, mul_smul]
  refine Submodule.sum_smul_mem _ _ fun i _ => ?_
  have n (x : Pt p R) : x ∉ tube (fun _ => 1 / 2) (Function.update u i 1) := fun h => by have := h i; norm_num at this
  have := law (fun _ => one_half_pos) hr (.diagonal (Pi.mulSingle i (u i))) (u := Function.update u i 1)
    (funext fun j => by by_cases e : j = i <;> simp [Matrix.mulVec_diagonal, e]) ⟨o.1, ∅, by simp, by simp, fun x _ t => (n x t).elim⟩ o
  simpa using (Submodule.sub_mem_iff_right _ (mul_symbol_mem_exact_of_null (fun _ => one_half_pos) fun x _ t => (n x t).elim)).1 this

end ArtinSoluble.L.BerkovichSpaces.CochainSymbols
