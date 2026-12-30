import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have := HeightOneSpectrum.one_lt_absNorm v
  simp only [q]; exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

theorem ten_zero_left_eq_zero (b : Multiset ℂ) : ten 0 b = 0 := by simp [ten]
theorem ten_zero_right_eq_zero (a : Multiset ℂ) : ten a 0 = 0 := by simp [ten]
theorem multisetTensor_add_left₂ (a a' b : Multiset ℂ) : ten (a + a') b = ten a b + ten a' b := by
  simp [ten, Multiset.add_bind]
theorem multisetTensor_add_right₂ (a b b' : Multiset ℂ) : ten a (b + b') = ten a b + ten a b' := by
  simp [ten, Multiset.bind_add]
theorem ten_map_mul_map_mul (a b : Multiset ℂ) (s t : ℂ) :
    ten (a.map (· * s)) (b.map (· * t)) = ((ten a b).map (· * s)).map (· * t) := by
  simp only [ten, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  refine Multiset.bind_congr fun z _ => Multiset.map_congr rfl fun w _ => ?_
  simp only [Function.comp]; ring

variable {k : Type} [Field k] [NumberField k]

theorem ev_zero (v : Pl k) : ev (0 : Multiset (ℝ × Sys k)) v = 0 := by simp [ev]
theorem ev_cons (x : ℝ × Sys k) (m : Multiset (ℝ × Sys k)) (v : Pl k) :
    ev (x ::ₘ m) v = (x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ)) + ev m v := by simp [ev]

theorem aut_zero (S : Finset (Pl k)) : Aut S (fun _ => 0) :=
  ⟨0, fun x hx => absurd hx (Multiset.notMem_zero x), fun v _ => ev_zero v⟩

theorem aut_shift (S : Finset (Pl k)) (γ : Sys k) (y : ℝ) (h : Aut S γ) :
    Aut S (fun v => (γ v).map (· * ((q v ^ y : ℝ) : ℂ))) := by
  obtain ⟨m, hm, he⟩ := h
  refine ⟨m.map fun x => (x.1 + y, x.2), ?_, fun v hv => ?_⟩
  · intro x hx
    obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 hx
    exact hm x' hx'
  · beta_reduce
    rw [← he v hv]
    simp only [ev, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
    refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun w _ => ?_
    simp only [Function.comp]
    rw [Real.rpow_add (q_pos v)]; push_cast; ring

theorem main : St_a0 → AutomorphicSumClosureProperties → ProductsOfSumsAreSums := by
  intro h0 hr k _ _ S γ γ' hP ⟨m, hm, he⟩ ⟨m', hm', he'⟩
  obtain ⟨-, hadd, -, hcong, -⟩ := hr k S
  have one : ∀ x x' : ℝ × Sys k, satakeSystemTheory.Cusp S x.2 → satakeSystemTheory.Cusp S x'.2 →
      Aut S (fun v => ten ((x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ))) ((x'.2 v).map (· * ((q v ^ x'.1 : ℝ) : ℂ)))) := by
    rintro x x' ⟨f, hf⟩ ⟨g, hg⟩
    have h1 : Aut S (fun v => ten (x.2 v) (x'.2 v)) := (h0 k S _).2 (hP f g _ _ hf hg)
    have h2 := aut_shift S _ x'.1 (aut_shift S _ x.1 h1)
    exact hcong _ _ (fun v _ => (ten_map_mul_map_mul _ _ _ _).symm) h2
  have A : ∀ x : ℝ × Sys k, satakeSystemTheory.Cusp S x.2 → ∀ n : Multiset (ℝ × Sys k), IsSum satakeSystemTheory S n →
      Aut S (fun v => ten ((x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ))) (ev n v)) := by
    intro x hx n
    induction n using Multiset.induction_on with
    | empty => intro _; exact hcong _ _ (fun v _ => by rw [ev_zero, ten_zero_right_eq_zero]) (aut_zero S)
    | cons x' n ih =>
      intro hn
      have h1 := one x x' hx (hn x' (Multiset.mem_cons_self _ _)).1
      have h2 := ih fun z hz => hn z (Multiset.mem_cons_of_mem hz)
      exact hcong _ _ (fun v _ => by rw [ev_cons, multisetTensor_add_right₂]; rfl) (hadd _ _ h1 h2)
  have B : ∀ n : Multiset (ℝ × Sys k), IsSum satakeSystemTheory S n → Aut S (fun v => ten (ev n v) (ev m' v)) := by
    intro n
    induction n using Multiset.induction_on with
    | empty => intro _; exact hcong _ _ (fun v _ => by rw [ev_zero, ten_zero_left_eq_zero]) (aut_zero S)
    | cons x n ih =>
      intro hn
      have h1 := A x (hn x (Multiset.mem_cons_self _ _)).1 m' hm'
      have h2 := ih fun z hz => hn z (Multiset.mem_cons_of_mem hz)
      exact hcong _ _ (fun v _ => by rw [ev_cons, multisetTensor_add_left₂]; rfl) (hadd _ _ h1 h2)
  exact hcong _ _ (fun v hv => by simp only [tn]; rw [he v hv, he' v hv]) (B m hm)

end GeneralLinearForms.Proofs₂.IsobaricProduct
