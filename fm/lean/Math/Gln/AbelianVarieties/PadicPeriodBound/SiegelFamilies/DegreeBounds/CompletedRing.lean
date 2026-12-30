import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.ApproximateDegrees

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
attribute [-simp] Fin.natAdd_eq_addNat
variable {A κ v : Type} [CommRing A] [Fintype κ] {n g : ℕ}

def us (X : Dat A n g κ) (s : Set κ) : Set A := {x | ∃ i ∈ s, ∃ j, x = X.u i j}
omit [Fintype κ] in
theorem chartCoordinates_mono (X : Dat A n g κ) {s s' : Set κ} (h : s ⊆ s') : us X s ⊆ us X s' := fun _ ⟨i, a, b⟩ => ⟨i, h a, b⟩
theorem fcases (P : Fin (g + g) → Prop) (h1 : ∀ k, P (zi k)) (h2 : ∀ k, P (wi k)) (s) : P s := Fin.addCases h1 h2 s

structure FilteredDatumConditions (X : Dat A n g κ) (γ : v → A) (O : Set A) : Prop where
  fin : O.Finite ∧ Finite v
  L : X.L = Subring.closure (O ∪ Set.range γ)
  gen : X.Gen
  rules : X.Rules
  smo : X.Smo
  tf : ∀ k : ℕ, k ≠ 0 → ∀ x : A, k * x = 0 → x = 0

def deg (X : Dat A n g κ) (γ : v → A) (O : Set A) (s : Set κ) (c : ℕ) := GeneratorDegreeSubgroup (Set.range γ ∪ us X s) O c

variable {X : Dat A n g κ} {γ : v → A} {O : Set A}
namespace FilteredDatumConditions
variable (h : FilteredDatumConditions X γ O)
include h
theorem B (s) : X.B s = Subring.closure (O ∪ (Set.range γ ∪ us X s)) := by
  rw [(h.gen.1 s).1, chB, h.L, ← Set.union_assoc, Subring.closure_union, Subring.closure_eq, ← Subring.closure_union]
  rfl
theorem datum_base_le_chartRing (s) : X.L ≤ X.B s := by
  rw [(h.gen.1 s).1]; exact fun x hx => Subring.subset_closure (.inl hx)
theorem uB {s i} (hi : i ∈ s) (j) : X.u i j ∈ X.B s := by
  rw [(h.gen.1 s).1]; exact Subring.subset_closure (.inr ⟨i, hi, j, rfl⟩)
theorem BB {s s'} (hs : s ⊆ s') : X.B s ≤ X.B s' := by
  rw [h.B, h.B]; exact Subring.closure_mono (Set.union_subset_union_right _ (Set.union_subset_union_right _ (chartCoordinates_mono X hs)))
theorem γL (t) : γ t ∈ X.L := h.L ▸ Subring.subset_closure (.inr ⟨t, rfl⟩)
theorem mem_base_of_mem_constants {x} (hx : x ∈ O) : x ∈ X.L := h.L ▸ Subring.subset_closure (.inl hx)
theorem inv (i j) : X.u i j * X.u j i = 1 := by rw [h.rules.coc.2.2, h.rules.coc.2.1]
theorem bd {ι : Type} [Finite ι] (s : ι → Set κ) (x : ι → A) (hx : ∀ i, x i ∈ X.B (s i)) : ∃ c, ∀ i, x i ∈ deg X γ O (s i) c :=
  bound _ (fun _ _ _ a b => GeneratorDegreeSubgroup.up b a) fun i => GeneratorDegreeSubgroup.ex (h.B _ ▸ hx i)
theorem du (i j t) : X.d t (X.u i j) ∈ X.B {i} :=
  fcases (fun t => X.d t (X.u i j) ∈ X.B {i}) (fun k => (h.rules.du i j k).2.2) (fun k => (h.rules.du i j k).1 ▸ zero_mem _) t
theorem dB (s t) {x} (hx : x ∈ X.B s) : X.d t x ∈ X.B s ∧ ∀ k, X.d (wi k) x = 0 := by
  have e := (h.gen.1 s).1
  rw [e] at hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, hi, j, rfl⟩
    · simp [h.rules.base.1 _ x hx]
    · exact ⟨h.BB (by simpa) (h.du i j t), fun k => (h.rules.du i j k).1⟩
  | zero => simp
  | one => simp
  | add _ _ _ _ a b => simp [add_mem a.1 b.1, a.2, b.2]
  | neg _ _ a => simp [a.1, a.2]
  | mul x y hx hy a b =>
    have hx : x ∈ X.B s := e ▸ hx
    have hy : y ∈ X.B s := e ▸ hy
    simp [add_mem (mul_mem hx b.1) (mul_mem hy a.1), a.2, b.2]
theorem phB (i j k) : X.ph j k - X.ph i k ∈ X.B {i, j} := by
  have : X.ph j k - X.ph i k = X.u j i * X.d (zi k) (X.u i j) := by
    rw [(h.rules.du i j k).2.1, ← mul_assoc, h.inv, one_mul]
  rw [this]
  exact mul_mem (h.uB (by simp) _) (h.BB (by simp) (h.du i j _))
end FilteredDatumConditions

variable {q : ℕ} [Fact q.Prime] {Y : Amb q n g κ}
section
variable (h : Y.Ok)
include h
theorem baseRing_le_chartRing₂ (s) : Y.X.L ≤ Y.X.B s := fun _ hx => (h.gen s).1 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inl hx))
theorem chartCoordinates_subset_chartRing (s) : us Y.X s ⊆ Y.X.B s := fun _ hx => (h.gen s).1 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inr hx))
theorem chartRing_le_extendedChartRing (s) : Y.X.B s ≤ Y.X.G s := fun _ hx => (h.gen s).2 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inl hx))
theorem saturated_chartRing_singleton (i) : Y.Sat (Y.X.B {i}) := (h.sat.2 {i} ⟨i, rfl⟩).1
theorem norm_chartCoordinate_le_one (i j) : ‖Y.X.u i j‖ ≤ 1 := (saturated_chartRing_singleton h i).2.1 _ (chartCoordinates_subset_chartRing h _ ⟨i, rfl, j, rfl⟩)
theorem ynL {x} (hx : x ∈ Y.X.L) : ‖x‖ ≤ 1 := h.sat.1.2.1 _ hx
theorem norm_phi_le_one (i k) : ‖Y.X.ph i k‖ ≤ 1 := (h.sat.2 {i} ⟨i, rfl⟩).2.1.2.1 _
  ((h.gen {i}).2 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨i, rfl, k, rfl⟩)))
theorem familyParameter_inv_neg (i j) : Y.X.u i j * Y.X.u j i = 1 := by rw [h.rules.1.coc.2.2, h.rules.1.coc.2.1]
theorem norm_le_inv_prime_of_lt_one {x : Y.A} (hx : ‖x‖ < 1) : ‖x‖ ≤ qi q := h.odd.2.2 x hx
theorem mem_of_prime_pow_mul_mem_of_saturated {V : Subring Y.A} (hV : Y.Sat V) (m : ℕ) {x : Y.A} (h1 : ‖x‖ ≤ 1) (hx : q ^ m * x ∈ V) : x ∈ V := by
  induction m with
  | zero => simpa using hx
  | succ m ih => exact ih (hV.2.2 _ ((norm_prime_pow_mul_le m h1).trans (qp1 m)) (by rwa [← mul_assoc, ← pow_succ']))
end

structure CompletionMapConditions (X : Dat A n g κ) (γ : v → A) (O : Set A) (Y : Amb q n g κ) (π : A →+* Y.A) : Prop where
  fx : FilteredDatumConditions X γ O
  ok : Y.Ok
  L : ∀ x ∈ X.L, π x ∈ Y.X.L
  u : ∀ i j, π (X.u i j) = Y.X.u i j
  ph : ∀ i k, π (X.ph i k) = Y.X.ph i k
  d : ∀ s x, π (X.d s x) = Y.X.d s (π x)
  O : ∀ c ∈ O, ∀ N, ∃ k : ℤ, ‖π c - k‖ ≤ qi q ^ N

namespace CompletionMapConditions
variable {π : A →+* Y.A} (h : CompletionMapConditions X γ O Y π)
def lv (m : ℕ) (s : Set κ) : Lev Y.A := ⟨Set.range (π ∘ γ), us Y.X s, qi q ^ m, h.ok.odd.2.1,
  by rintro _ ⟨t, rfl⟩; exact ynL h.ok (h.L _ (h.fx.γL t)), by rintro _ ⟨i, _, j, rfl⟩; exact norm_chartCoordinate_le_one h.ok i j, qp0 m, qp1 m⟩
theorem level_iff_mem_degreePart {m D s x} : Y.Lv (π ∘ γ) m D s x ↔ x ∈ (h.lv m s).S D := by
  have e : us Y.X s = Set.range fun t : s × κ => Y.X.u t.1 t.2 := by
    ext x
    exact ⟨fun ⟨i, a, j, b⟩ => ⟨(⟨i, a⟩, j), b.symm⟩, fun ⟨t, b⟩ => ⟨t.1, t.1.2, t.2, b.symm⟩⟩
  change _ ↔ ∃ p ∈ GeneratorDegreeSubgroup (Set.range (π ∘ γ)) (us Y.X s) D, ‖x - p‖ ≤ qi q ^ m
  simp only [e, GeneratorDegreeSubgroup.iff, Amb.Lv, inv_pow]
  exact ⟨fun ⟨P, a, b⟩ => ⟨_, ⟨P, a, rfl⟩, b⟩, fun ⟨_, ⟨P, a, rfl⟩, b⟩ => ⟨P, a, b⟩⟩
variable {h} {m D E c : ℕ} {s s' : Set κ}
theorem sub {x} (hx : x ∈ (h.lv m s).S D) (hs : s ⊆ s') (hD : D ≤ E) : x ∈ (h.lv m s').S E :=
  Lev.mono hx le_rfl (chartCoordinates_mono _ hs) le_rfl hD
theorem chartCoordinate_mem_degreeFiltration {i} (hi : i ∈ s) (j) : Y.X.u i j ∈ (h.lv m s).S D := Lev.of (GeneratorDegreeSubgroup.ofU ⟨i, hi, j, rfl⟩)
theorem ofγ (t) : π (γ t) ∈ (h.lv m s).S 1 := Lev.of (GeneratorDegreeSubgroup.ofG ⟨t, rfl⟩)
theorem ofO (F : Y.A →+* Y.A) (hF : ∀ x, ‖F x‖ ≤ ‖x‖) {x} (hx : x ∈ O) : F (π x) ∈ (h.lv m s).S D := by
  obtain ⟨k, hk⟩ := h.O x hx m
  refine Lev.near (Lev.int k) ?_
  rw [← map_intCast F, ← map_sub]
  exact (hF _).trans hk
theorem mapF (F : Y.A →+* Y.A) (hF : ∀ x, ‖F x‖ ≤ ‖x‖) (h1 : ∀ t, F (π (γ t)) ∈ (h.lv m s').S E)
    (h2 : ∀ i ∈ s, ∀ j, F (Y.X.u i j) ∈ (h.lv m s').S E) {x} (hx : x ∈ deg X γ O s c) : F (π x) ∈ (h.lv m s').S (c * E) := by
  refine Lev.map (F.comp π) ?_ (fun x hx => ofO F hF hx) hx
  rintro _ (⟨t, rfl⟩ | ⟨i, hi, j, rfl⟩)
  · exact h1 t
  · simpa [h.u] using h2 i hi j
theorem mapπ {x} (hx : x ∈ deg X γ O s c) : π x ∈ (h.lv m s).S c := by
  simpa using mapF (h := h) (RingHom.id _) (fun _ => le_rfl) ofγ (fun i hi j => chartCoordinate_mem_degreeFiltration hi j) hx
theorem der {i} (hc : ∀ t j, X.d t (X.u i j) ∈ deg X γ O {i} c) (t) {x} (hx : x ∈ (h.lv m {i}).S D) :
    Y.X.d t x ∈ (h.lv m {i}).S (D + c) := by
  refine Lev.der _ (fun x => (h.ok.bd x).1 t) ?_ ?_ hx
  · rintro _ ⟨r, rfl⟩
    exact h.ok.rules.1.base.1 _ _ (h.L _ (h.fx.γL r))
  · rintro _ ⟨_, rfl, j, rfl⟩
    rw [← h.u, ← h.d]
    exact mapπ (hc t j)
theorem exists_approx_mem_chartRing {x} (hx : x ∈ (h.lv m s).S D) : ∃ p ∈ Y.X.B s, ‖x - p‖ ≤ qi q ^ m :=
  Lev.exists_mem_subring_norm_sub_le _ (by rintro _ ⟨t, rfl⟩; exact baseRing_le_chartRing₂ h.ok _ (h.L _ (h.fx.γL t))) (chartCoordinates_subset_chartRing h.ok s) hx
theorem exists_approx_mem_baseRing {x} (hx : x ∈ (h.lv m ∅).S D) : ∃ p ∈ Y.X.L, ‖x - p‖ ≤ qi q ^ m :=
  Lev.exists_mem_subring_norm_sub_le _ (by rintro _ ⟨t, rfl⟩; exact h.L _ (h.fx.γL t)) (by rintro _ ⟨_, ⟨⟩, _⟩) hx
theorem πB (h : CompletionMapConditions X γ O Y π) {x} (hx : x ∈ X.B s) : π x ∈ Y.X.B s := by
  rw [(h.fx.gen.1 s).1] at hx
  refine (Subring.closure_le (t := (Y.X.B s).comap π)).2 ?_ hx
  rintro _ (a | ⟨i, hi, j, rfl⟩)
  · exact baseRing_le_chartRing₂ h.ok _ (h.L _ a)
  · exact chartCoordinates_subset_chartRing h.ok _ ⟨i, hi, j, h.u i j⟩
end CompletionMapConditions

end MumfordTateTateForms.LG.LevelRing.T
