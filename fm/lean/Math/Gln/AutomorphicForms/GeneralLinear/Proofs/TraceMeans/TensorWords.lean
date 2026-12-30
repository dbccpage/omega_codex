import Gln.AutomorphicForms.GeneralLinear.TraceMeans.Statement

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.TraceMeansTensorWords
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings GeneralLinearForms.TraceMeans

theorem sum_ten_eq_mul (a b : Multiset ℂ) : (ten a b).sum = a.sum * b.sum := by
  unfold ten
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have : (Multiset.map (fun x => z * x) b).sum = z * b.sum := by
      clear ih
      induction b using Multiset.induction_on with
      | empty => simp
      | cons y t ih2 => simp [ih2, mul_add]
    simp [Multiset.cons_bind, ih, add_mul, this]

theorem exists_mul_of_mem_ten {a b : Multiset ℂ} {z : ℂ} (h : z ∈ ten a b) : ∃ x ∈ a, ∃ y ∈ b, z = x * y := by
  unfold ten at h
  obtain ⟨x, hx, h⟩ := Multiset.mem_bind.1 h
  obtain ⟨y, hy, h⟩ := Multiset.mem_map.1 h
  exact ⟨x, hx, y, hy, h.symm⟩

theorem bind_sum {α : Type} (m : Multiset α) (f : α → Multiset ℂ) : (m.bind f).sum = (m.map fun x => (f x).sum).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [Multiset.cons_bind, ih]

variable {k : Type} [Field k] [NumberField k]

def Gd (S : Finset (Pl k)) (c : SatakeSystemBackground.Sys k) : Prop := satakeSystemTheory.Cusp S c ∧ ∀ v ∉ S, ∀ z ∈ c v, ‖z‖ = 1

theorem pair (ok : RankinSelbergIntegrals.St_ok0) (h0 : TemperedProducts.St_h0) (S : Finset (Pl k)) (hP : ProdOff satakeSystemTheory S) (a c : SatakeSystemBackground.Sys k) (ha : Gd S a) (hc : Gd S c) :
    ∃ m : Multiset (SatakeSystemBackground.Sys k), (∀ d ∈ m, Gd S d) ∧ ∀ v ∉ S, (a v).sum * (c v).sum = (m.map fun d => (d v).sum).sum := by
  obtain ⟨m, hm, ht⟩ := hP a c ha.1 hc.1
  have hz := h0 satakeSystemTheory ok k S a c m hP ha.1 hc.1 ⟨hm, ht⟩ hc.2
  have ht' : ∀ v ∉ S, ten (a v) (c v) = m.bind fun x => x.2 v := by
    intro v hv
    rw [ht v hv]
    refine Multiset.bind_congr ?_
    intro x hx
    simp [hz x hx]
  refine ⟨m.map Prod.snd, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hd
    refine ⟨hm x hx, fun v hv z hzz => ?_⟩
    have : z ∈ ten (a v) (c v) := by
      rw [ht' v hv]; exact Multiset.mem_bind.2 ⟨x, hx, hzz⟩
    obtain ⟨p, hp, r, hr, rfl⟩ := exists_mul_of_mem_ten this
    rw [norm_mul, ha.2 v hv p hp, hc.2 v hv r hr, one_mul]
  · intro v hv
    rw [← sum_ten_eq_mul, ht' v hv, bind_sum, Multiset.map_map]
    rfl

theorem step (ok : RankinSelbergIntegrals.St_ok0) (h0 : TemperedProducts.St_h0) (S : Finset (Pl k)) (hP : ProdOff satakeSystemTheory S) (a : SatakeSystemBackground.Sys k) (ha : Gd S a) (m' : Multiset (SatakeSystemBackground.Sys k)) :
    (∀ c ∈ m', Gd S c) →
    ∃ m : Multiset (SatakeSystemBackground.Sys k), (∀ d ∈ m, Gd S d) ∧ ∀ v ∉ S, (a v).sum * (m'.map fun c => (c v).sum).sum = (m.map fun d => (d v).sum).sum := by
  induction m' using Multiset.induction_on with
  | empty => intro _; exact ⟨0, by simp, by simp⟩
  | cons c s ih =>
    intro h
    obtain ⟨m1, h1, e1⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨m2, h2, e2⟩ := pair ok h0 S hP a c ha (h c (Multiset.mem_cons_self c s))
    refine ⟨m2 + m1, fun d hd => (Multiset.mem_add.1 hd).elim (h2 d) (h1 d), fun v hv => ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, mul_add, e1 v hv, e2 v hv, Multiset.map_add, Multiset.sum_add]

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → TemperedProducts.St_h0 → St_word := by
  intro _ ok h0 k _ _ S w hP
  induction w with
  | nil =>
    intro _
    refine ⟨{SatakeSystemBackground.one}, ?_, ?_⟩
    · intro c hc
      rw [Multiset.mem_singleton.1 hc]
      exact ⟨(ok.api k).one S, fun v _ z hz => by simp [SatakeSystemBackground.one] at hz; simp [hz]⟩
    · intro v _; simp [SatakeSystemBackground.one]
  | cons a l ih =>
    intro h
    obtain ⟨m', h', e'⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨m, hm, e⟩ := step ok h0 S hP a (h a List.mem_cons_self) m' h'
    exact ⟨m, hm, fun v hv => by rw [List.map_cons, List.prod_cons, e' v hv, e v hv]⟩

end GeneralLinearForms.Proofs₂.TraceMeansTensorWords
