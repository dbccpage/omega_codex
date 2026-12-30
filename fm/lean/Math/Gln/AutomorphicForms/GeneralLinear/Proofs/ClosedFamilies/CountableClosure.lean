import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.ClosedFamilyStages
import Gln.AutomorphicForms.GeneralLinear.ClosedFamilies.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CountableClosedFamily
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Proofs₂.ClosedFamilyExistence

variable {F : Type} [Field F] [NumberField F]

def sa (Θ : CuspFormTheory) (S : Finset (Pl F)) (hP : ProdOff Θ S) (A : Set (Sys F)) : ℕ → Set (Sys F)
  | 0 => insert (nz S one) (nz S '' A)
  | n + 1 => E Θ S hP (sa Θ S hP A n)

section
variable {Θ : CuspFormTheory} {S : Finset (Pl F)} (hP : ProdOff Θ S) (A : Set (Sys F))

lemma sa_countable (hA : A.Countable) (n : ℕ) : (sa Θ S hP A n).Countable := by
  induction n with
  | zero => exact (hA.image _).insert _
  | succ n ih => exact E_countable hP ih

lemma sa_mono : Monotone (sa Θ S hP A) :=
  monotone_nat_of_le_succ fun n a ha => Or.inl (Or.inl (Or.inl ha))

lemma conj_mem_closureStage_succ {n : ℕ} {a : Sys F} (ha : a ∈ sa Θ S hP A n) : nz S (cj a) ∈ sa Θ S hP A (n + 1) :=
  Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩))

lemma mem_det {n : ℕ} {a : Sys F} (ha : a ∈ sa Θ S hP A n) : nz S (det a) ∈ sa Θ S hP A (n + 1) :=
  Or.inl (Or.inr ⟨a, ha, rfl⟩)

lemma prod_mem_closureStage_succ {n : ℕ} {a b : Sys F} (ha : a ∈ sa Θ S hP A n) (hb : b ∈ sa Θ S hP A n)
    {y : ℝ × Sys F} (hy : y ∈ pr Θ S hP a b) : nz S y.2 ∈ sa Θ S hP A (n + 1) :=
  Or.inr (Set.mem_iUnion₂.2 ⟨a, ha, Set.mem_iUnion₂.2 ⟨b, hb, ⟨y, hy, rfl⟩⟩⟩)

lemma good (api : Θ.CuspClosureRules F) (hx : ∀ x ∈ A, Θ.Cusp S x) :
    ∀ n, ∀ a ∈ sa Θ S hP A n, Θ.Cusp S a ∧ nz S a = a := by
  intro n
  induction n with
  | zero =>
    intro a ha
    rcases ha with rfl | ⟨x, hxA, rfl⟩
    · exact ⟨cusp_nz api (api.one S), nz_nz S _⟩
    · exact ⟨cusp_nz api (hx x hxA), nz_nz S _⟩
  | succ n ih =>
    intro a ha
    rcases ha with ((h | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | h
    · exact ih a h
    · exact ⟨cusp_nz api (api.cj S b (ih b hb).1), nz_nz S _⟩
    · exact ⟨cusp_nz api (api.det S b (ih b hb).1), nz_nz S _⟩
    · obtain ⟨b, hb, c, hc, y, hy, rfl⟩ : ∃ b ∈ sa Θ S hP A n, ∃ c ∈ sa Θ S hP A n,
          ∃ y ∈ pr Θ S hP b c, nz S y.2 = a := by
        simpa only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq, exists_prop] using h
      exact ⟨cusp_nz api ((productTerms_cusp_and_terms hP (ih b hb).1 (ih c hc).1).1 y hy), nz_nz S _⟩

end

theorem exists_closedFamily_of_countable (Θ : CuspFormTheory) (S : Finset (Pl F)) (A : Set (Sys F)) (hA : A.Countable) (api : Θ.CuspClosureRules F)
    (hP : ProdOff Θ S) (hx : ∀ x ∈ A, Θ.Cusp S x) :
    ∃ C : ClosedCuspFamily Θ S, ∀ x ∈ A, ∃ X : C.B, EqOff S (C.sys X) x := by
  have hgood : ∀ a ∈ ⋃ n, sa Θ S hP A n, Θ.Cusp S a ∧ nz S a = a := by
    intro a ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
    exact good hP A api hx n a hn
  have hone : nz S one ∈ ⋃ n, sa Θ S hP A n := Set.mem_iUnion.2 ⟨0, Or.inl rfl⟩
  have hxm : ∀ x ∈ A, nz S x ∈ ⋃ n, sa Θ S hP A n := fun x h =>
    Set.mem_iUnion.2 ⟨0, Or.inr ⟨x, h, rfl⟩⟩
  have hcj : ∀ c : ↥(⋃ n, sa Θ S hP A n), nz S (cj c.1) ∈ ⋃ n, sa Θ S hP A n := fun c => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 c.2
    exact Set.mem_iUnion.2 ⟨n + 1, conj_mem_closureStage_succ hP A hn⟩
  have hdet : ∀ c : ↥(⋃ n, sa Θ S hP A n), nz S (det c.1) ∈ ⋃ n, sa Θ S hP A n := fun c => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 c.2
    exact Set.mem_iUnion.2 ⟨n + 1, mem_det hP A hn⟩
  refine ⟨{ B := ↥(⋃ n, sa Θ S hP A n),
             cnt := (Set.countable_iUnion fun n => sa_countable hP A hA n).to_subtype,
             sys := Subtype.val,
             cusp := fun c => (hgood c.1 c.2).1,
             inj := fun c d h => Subtype.ext
               ((hgood c.1 c.2).2.symm.trans ((nz_eq_of_eqOff h).trans (hgood d.1 d.2).2)),
             o := ⟨nz S one, hone⟩,
             o_eq := nz_eqOff S one,
             dual := fun c => ⟨nz S (cj c.1), hcj c⟩,
             dual_eq := fun c => nz_eqOff S _,
             dets := fun c => ⟨⟨nz S (det c.1), hdet c⟩, nz_eqOff S _⟩
             ,
             prods := ?_ }, fun x h => ⟨⟨nz S x, hxm x h⟩, nz_eqOff S x⟩⟩
  intro c d
  obtain ⟨n1, h1⟩ := Set.mem_iUnion.1 c.2
  obtain ⟨n2, h2⟩ := Set.mem_iUnion.1 d.2
  have hc : c.1 ∈ sa Θ S hP A (max n1 n2) := sa_mono hP A (le_max_left _ _) h1
  have hd : d.1 ∈ sa Θ S hP A (max n1 n2) := sa_mono hP A (le_max_right _ _) h2
  refine ⟨(pr Θ S hP c.1 d.1).attach.map fun y =>
    (y.1.1, (⟨nz S y.1.2, Set.mem_iUnion.2 ⟨max n1 n2 + 1, prod_mem_closureStage_succ hP A hc hd y.2⟩⟩ :
      ↥(⋃ n, sa Θ S hP A n))), ?_⟩
  intro v hv
  have hm : ((pr Θ S hP c.1 d.1).attach.map fun y =>
      (y.1.1, (⟨nz S y.1.2, Set.mem_iUnion.2 ⟨max n1 n2 + 1, prod_mem_closureStage_succ hP A hc hd y.2⟩⟩ :
        ↥(⋃ n, sa Θ S hP A n)))).map (fun z => (z.1, z.2.1)) =
      (pr Θ S hP c.1 d.1).map fun y => (y.1, nz S y.2) := by
    rw [Multiset.map_map]
    exact Multiset.attach_map_val' _ (fun y : ℝ × Sys F => (y.1, nz S y.2))
  rw [hm, Multiset.bind_map, (productTerms_cusp_and_terms hP (hgood c.1 c.2).1 (hgood d.1 d.2).1).2 v hv]
  apply Multiset.bind_congr
  intro y _
  simp [nz, hv]

theorem main : GeneralLinearForms.ClosedFamilies.ExistsClosedCountableFamily := by
  intro Θ F _ _ S A hA api hP hx
  exact exists_closedFamily_of_countable Θ S A hA api hP hx

end GeneralLinearForms.Proofs₂.CountableClosedFamily
