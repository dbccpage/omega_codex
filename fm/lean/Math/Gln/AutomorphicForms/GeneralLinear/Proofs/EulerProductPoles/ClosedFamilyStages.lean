import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosedFamilyExistence
open GeneralLinearForms.SatakeSystemBackground

variable {F : Type} [Field F] [NumberField F]

def nz (S : Finset (Pl F)) (a : Sys F) : Sys F := fun v => if v ∈ S then 0 else a v

lemma nz_eqOff (S : Finset (Pl F)) (a : Sys F) : EqOff S (nz S a) a := fun v hv => by simp [nz, hv]

lemma nz_eq_of_eqOff {S : Finset (Pl F)} {a b : Sys F} (h : EqOff S a b) : nz S a = nz S b := by
  funext v
  by_cases hv : v ∈ S
  · simp [nz, hv]
  · simp [nz, hv, h v hv]

lemma nz_nz (S : Finset (Pl F)) (a : Sys F) : nz S (nz S a) = nz S a := nz_eq_of_eqOff (nz_eqOff S a)

def pr (Θ : CuspFormTheory) (S : Finset (Pl F)) (hP : ProdOff Θ S) (a b : Sys F) : Multiset (ℝ × Sys F) :=
  if h : Θ.Cusp S a ∧ Θ.Cusp S b then Classical.choose (hP a b h.1 h.2) else 0

lemma productTerms_cusp_and_terms {Θ : CuspFormTheory} {S : Finset (Pl F)} (hP : ProdOff Θ S) {a b : Sys F} (ha : Θ.Cusp S a)
    (hb : Θ.Cusp S b) : (∀ x ∈ pr Θ S hP a b, Θ.Cusp S x.2) ∧ Terms S a b (pr Θ S hP a b) := by
  rw [pr, dif_pos ⟨ha, hb⟩]; exact Classical.choose_spec (hP a b ha hb)

def E (Θ : CuspFormTheory) (S : Finset (Pl F)) (hP : ProdOff Θ S) (A : Set (Sys F)) : Set (Sys F) :=
  A ∪ (fun a => nz S (cj a)) '' A ∪ (fun a => nz S (det a)) '' A ∪
    ⋃ a ∈ A, ⋃ b ∈ A, (fun y : ℝ × Sys F => nz S y.2) '' {y | y ∈ pr Θ S hP a b}

def st (Θ : CuspFormTheory) (S : Finset (Pl F)) (hP : ProdOff Θ S) (x : Sys F) : ℕ → Set (Sys F)
  | 0 => {nz S one, nz S x}
  | n + 1 => E Θ S hP (st Θ S hP x n)

section
variable {Θ : CuspFormTheory} {S : Finset (Pl F)} (hP : ProdOff Θ S) (x : Sys F)

lemma E_countable {A : Set (Sys F)} (hA : A.Countable) : (E Θ S hP A).Countable := by
  refine ((hA.union (hA.image _)).union (hA.image _)).union ?_
  refine hA.biUnion fun a _ => hA.biUnion fun b _ => ?_
  exact (Multiset.finite_toSet _).countable.image _

lemma st_countable (n : ℕ) : (st Θ S hP x n).Countable := by
  induction n with
  | zero => exact (Set.countable_singleton _).insert _
  | succ n ih => exact E_countable hP ih

lemma st_mono : Monotone (st Θ S hP x) :=
  monotone_nat_of_le_succ fun n a ha => Or.inl (Or.inl (Or.inl ha))

lemma conj_mem_stage_succ {n : ℕ} {a : Sys F} (ha : a ∈ st Θ S hP x n) : nz S (cj a) ∈ st Θ S hP x (n + 1) :=
  Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩))

lemma mem_det {n : ℕ} {a : Sys F} (ha : a ∈ st Θ S hP x n) : nz S (det a) ∈ st Θ S hP x (n + 1) :=
  Or.inl (Or.inr ⟨a, ha, rfl⟩)

lemma productTerm_mem_stage_succ {n : ℕ} {a b : Sys F} (ha : a ∈ st Θ S hP x n) (hb : b ∈ st Θ S hP x n)
    {y : ℝ × Sys F} (hy : y ∈ pr Θ S hP a b) : nz S y.2 ∈ st Θ S hP x (n + 1) :=
  Or.inr (Set.mem_iUnion₂.2 ⟨a, ha, Set.mem_iUnion₂.2 ⟨b, hb, ⟨y, hy, rfl⟩⟩⟩)

lemma cusp_nz (api : Θ.CuspClosureRules F) {a : Sys F} (ha : Θ.Cusp S a) : Θ.Cusp S (nz S a) :=
  api.congr S a (nz S a) (fun v hv => (nz_eqOff S a v hv).symm) ha

lemma good (api : Θ.CuspClosureRules F) (hx : Θ.Cusp S x) :
    ∀ n, ∀ a ∈ st Θ S hP x n, Θ.Cusp S a ∧ nz S a = a := by
  intro n
  induction n with
  | zero =>
    intro a ha
    rcases ha with rfl | rfl
    · exact ⟨cusp_nz api (api.one S), nz_nz S _⟩
    · exact ⟨cusp_nz api hx, nz_nz S _⟩
  | succ n ih =>
    intro a ha
    rcases ha with ((h | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | h
    · exact ih a h
    · exact ⟨cusp_nz api (api.cj S b (ih b hb).1), nz_nz S _⟩
    · exact ⟨cusp_nz api (api.det S b (ih b hb).1), nz_nz S _⟩
    · obtain ⟨b, hb, c, hc, y, hy, rfl⟩ : ∃ b ∈ st Θ S hP x n, ∃ c ∈ st Θ S hP x n,
          ∃ y ∈ pr Θ S hP b c, nz S y.2 = a := by
        simpa only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq, exists_prop] using h
      exact ⟨cusp_nz api ((productTerms_cusp_and_terms hP (ih b hb).1 (ih c hc).1).1 y hy), nz_nz S _⟩

end

end GeneralLinearForms.Proofs₂.ClosedFamilyExistence
