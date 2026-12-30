import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.Leibniz
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapProductCycle
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def fW {n m D : ℕ} (hD : n + m = D) (hm : 0 < m) (T : FiniteAdelicGeneralLinear₂ K N → (Fin m → X.H) → X.δ → ℂ) (F : X.VertexCochain n)
    (t : Fin D → X.Z) : ℂ :=
  if (∀ i, (t i).1 ∈ X.cone) ∧ ∀ i j, (t i).2 = (t j).2 then
    T (t ⟨0, by omega⟩).2.out (fun b => (t ⟨n + b.val, by have := b.isLt; omega⟩).1) ⬝ᵥ
      F (t ⟨0, by omega⟩).2.out (fun a => (t ⟨a.val, by have := a.isLt; omega⟩).1)
  else 0

theorem fW_vact_eq {n m D : ℕ} (hD : n + m = D) (hm : 0 < m) {T : FiniteAdelicGeneralLinear₂ K N → (Fin m → X.H) → X.δ → ℂ} {η : X.ValuedDifferentialForm n}
    (hT : ∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
      T (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ (!false) g *ᵥ T a y)
    (hη : X.Closed false η) (g : GL (Fin N) K) (t : Fin D → X.Z) :
    fW X hD hm T (X.straightSimplexDeRhamMap η) (fun a => X.vertexAction₂ g (t a)) = fW X hD hm T (X.straightSimplexDeRhamMap η) t := by
  have hc : ((∀ i, (X.vertexAction₂ g (t i)).1 ∈ X.cone) ∧ ∀ i j, (X.vertexAction₂ g (t i)).2 = (X.vertexAction₂ g (t j)).2) ↔
      ((∀ i, (t i).1 ∈ X.cone) ∧ ∀ i j, (t i).2 = (t j).2) := by
    simp only [Setup.vertexAction₂, StabilizerFiniteness.act_cone_iff, smul_left_cancel_iff]
  unfold fW
  by_cases h : (∀ i, (t i).1 ∈ X.cone) ∧ ∀ i j, (t i).2 = (t j).2
  · rw [if_pos h, if_pos (hc.2 h)]
    simp only [Setup.vertexAction₂]
    have e : iK K N g • (t ⟨0, by omega⟩).2 =
        QuotientGroup.mk (iK K N g * (t ⟨0, by omega⟩).2.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' (t ⟨0, by omega⟩).2]
      rfl
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * (t ⟨0, by omega⟩).2.out)
    rw [e, hu, hT g _ u u.2 _ fun i => h.1 _, dRv_eqv X η hη.eqv hη.lev g _ u u.2 _ fun i => h.1 _, dot_rho]
  · rw [if_neg h, if_neg (fun hh => h (hc.1 hh))]

theorem fW_eq_zero_of_bdc {n m D : ℕ} (hD : n + m = D) (hm : 0 < m) {T : FiniteAdelicGeneralLinear₂ K N → (Fin m → X.H) → X.δ → ℂ} {η : X.ValuedDifferentialForm n}
    {c : ℝ} (hS : X.Std) (hη : ∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0)
    (t : Fin D → X.Z) (hb : X.Bdc c (Finset.univ.image t)) : fW X hD hm T (X.straightSimplexDeRhamMap η) t = 0 := by
  unfold fW
  split_ifs with h
  · rw [dRv_zero X η hS hη hb ?_ ?_ _ ?_ fun i => h.1 _, dotProduct_zero]
    · intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (h.2 i _).trans (QuotientGroup.out_eq' _).symm
    · exact ⟨_, Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    · exact fun i => ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, rfl⟩
  · rfl

theorem capCyc_aux (hDR : DeRhamCochainIsCocycle) (o : Fin (Fintype.card X.ι) ≃ X.ι) (hm : X.q + X.q' + 1 = Fintype.card X.ι)
    (η : X.ValuedDifferentialForm X.q) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hη : X.Closed false η) (hS : X.Std)
    (hv : ∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0) (hch : X.IsFund o c ch) :
    X.Cycle false (X.cap hm ch (X.straightSimplexDeRhamMap η)) := by
  obtain ⟨hsupp, hcyc, -⟩ := hch
  refine ⟨fun z hz i => ?_, fun T hq hT => ?_⟩
  · obtain ⟨σ, hσ, hz⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hz)
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hz)
    exact (hsupp σ hσ).1 _
  rw [Setup.cap, Finsupp.sum_sum_index (fun _ => by simp)
    (fun _ _ _ => by simp only [dotProduct_add, mul_add, Finset.sum_add_distrib])]
  simp only [Finsupp.sum]
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
  have hD : X.q + X.q' = Fintype.card X.ι - 1 := by omega
  have hf := int_to_complex (ch.support ×ˢ (Finset.univ : Finset (Fin (Fintype.card X.ι - 1 + 1))))
    (fun p => ch p.1 * (-1) ^ p.2.val) (fun p a => p.1 (e ▸ p.2.succAbove a)) (fW X hD hq T (X.straightSimplexDeRhamMap η))
    fun φ hφ => by
      refine Eq.trans ?_ (hcyc e (fun t => φ (fW X hD hq T (X.straightSimplexDeRhamMap η) t))
        (fun g t => by rw [fW_vact_eq X hD hq hT hη]) fun t ht => by rw [fW_eq_zero_of_bdc X hD hq hS hv t ht, hφ])
      rw [Finset.sum_product]
      simp only [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_product] at hf
  refine (mul_eq_zero.1 (Eq.trans ?_ hf)).resolve_left (pow_ne_zero X.q (show (-1 : ℂ) ≠ 0 by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  refine Eq.trans (congrArg (_ * ·) (Finsupp.sum_single_index (h := fun (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v : X.δ → ℂ) =>
    ∑ i : Fin (X.q' + 1), (-1 : ℂ) ^ i.val * (T c.1 (c.2 ∘ i.succAbove) ⬝ᵥ v)) (by simp))) ?_
  obtain ⟨hc, htag⟩ := hsupp σ hσ
  set a := (X.tag σ).out with ha
  let u : ℕ → X.H := fun j => if h : j < Fintype.card X.ι then (σ ⟨j, h⟩).1 else (σ ⟨0, by omega⟩).1
  have hu : ∀ j : Fin (Fintype.card X.ι), (σ j).1 = u j.val := fun j => by
    simp only [u]
    rw [dif_pos j.isLt]
  have huc : ∀ j, u j ∈ X.cone := fun j => by
    simp only [u]
    split_ifs <;> exact hc _
  have hcoc : ∑ k ∈ Finset.range (X.q + 2), ((-1 : ℂ) ^ k) • X.straightSimplexDeRhamMap η a (fun i => u (sk k i.val)) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ((-1 : ℂ) ^ k) • X.straightSimplexDeRhamMap η a fun i => u (sk k i.val))]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
      (hDR K N X false X.q η ⟨hη.smooth, hη.eqv, hη.lev, hη.scale, hη.basic, hη.closed⟩ a (fun j => u j.val) fun i => huc _)
    simp only [Function.comp_def, sk_val]
  have hL := leibniz u X.q X.q' (T a) (X.straightSimplexDeRhamMap η a) hcoc
  have hface : ∀ k : Fin (Fintype.card X.ι - 1 + 1), fW X hD hq T (X.straightSimplexDeRhamMap η) (fun i => σ (e ▸ k.succAbove i)) =
      T a (fun b => u (sk k.val (X.q + b.val))) ⬝ᵥ X.straightSimplexDeRhamMap η a (fun i => u (sk k.val i.val)) := fun k => by
    rw [fW, if_pos ⟨fun i => hc _, fun i j => htag _ _⟩]
    have ht : (σ (e ▸ k.succAbove ⟨0, by omega⟩)).2 = X.tag σ := by
      rw [Setup.tag, dif_pos (by omega)]
      exact htag _ _
    have hcast : ∀ x : Fin (Fintype.card X.ι - 1 + 1), (e ▸ x : Fin (Fintype.card X.ι)).val = x.val := by
      clear * -
      intro x
      revert x
      generalize Fintype.card X.ι - 1 + 1 = b at e ⊢
      subst e
      exact fun x => rfl
    simp only [ht, hu, hcast, sk_val, ← ha]
  simp only [hface, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun k => (-1 : ℂ) ^ k * (T a (fun b => u (sk k (X.q + b.val))) ⬝ᵥ X.straightSimplexDeRhamMap η a (fun i => u (sk k i.val)))),
    show Fintype.card X.ι - 1 + 1 = X.q + X.q' + 1 by omega, hL,
    ← Fin.sum_univ_eq_sum_range
      (fun i => (-1 : ℂ) ^ i * (T a (fun b => u (X.q + sk i b.val)) ⬝ᵥ X.straightSimplexDeRhamMap η a (fun j => u j.val)))]
  simp only [dotProduct_smul, smul_eq_mul, hu, sk_val, Function.comp_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end ArtinGaloisProofs.CapProductCycle

theorem ArtinGalois.Z.capCycJ_holds : ArtinGalois.Z.CapCycJ := by
  unfold ArtinGalois.Z.CapCycJ
  intro hDR K _ _ N X o hm η c ch
  exact ArtinGaloisProofs.CapProductCycle.capCyc_aux X hDR o hm η c ch
