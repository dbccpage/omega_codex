import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums

open NumberField IsDedekindDomain RamanujanSelberg Complex
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.ResidueCardinalityPowersFirst

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero h0
  unfold q
  exact_mod_cast this

theorem exists_isobaric_rationalZetaIntegral {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (S : Finset (Pl k)) (ι : Type) [Fintype ι] (F : ι → Form k) (x : ι → ℝ) (o : ι → ℂ → ℤ) (b : ι → Sys k)
    (hG : ∀ i, HasRationalZetaIntegral v (F i) (o i)) (hS : ∀ i, ∀ u ∉ S, Sat u (F i).φ (b i u)) :
    ∃ (Y : RealIsobaricSum k) (o'' : Fin Y.r → ℂ → ℤ), (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (∑ i, (b i u).map fun z : ℂ => z * (q u ^ (-x i) : ℝ))) ∧ (∀ i, HasRationalZetaIntegral v (Y.f i) (o'' i)) ∧
      ∀ t : ℂ, ∑ i, o'' i (t * (q v ^ Y.x i : ℝ)) = ∑ i, o i (t * (q v ^ x i : ℝ)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι, fun i => F (e i), fun i => x (e i)⟩, fun i => o (e i), fun u hu => ⟨fun i => b (e i) u, fun i => hS _ u hu, ?_⟩, fun i => hG _, fun t => ?_⟩
  · exact (Equiv.sum_comp e fun i => (b i u).map fun z : ℂ => z * (q u ^ (-x i) : ℝ)).symm
  · exact Equiv.sum_comp e fun i => o i (t * (q v ^ x i : ℝ))

theorem tensorMultiset_add_left (a a' b : Multiset ℂ) : ten (a + a') b = ten a b + ten a' b := by
  unfold ten; rw [Multiset.add_bind]

theorem tensorMultiset_add_right (a b b' : Multiset ℂ) : ten a (b + b') = ten a b + ten a b' := by
  unfold ten
  simp only [Multiset.map_add]
  rw [Multiset.bind_add]

theorem multiset_tensor_comm (a b : Multiset ℂ) : ten a b = ten b a := by
  unfold ten
  have : (a.bind fun z => b.map (z * ·)) = a.bind fun z => b.bind fun w => {z * w} := by
    congr 1; funext z; rw [Multiset.bind_singleton]
  rw [this, Multiset.bind_bind]
  congr 1; funext w
  rw [Multiset.bind_singleton]
  congr 1; funext z; ring

theorem tensorMultiset_powerSystem {k : Type} [Field k] [NumberField k] {A : ℕ} (z : Fin A → ℝ) (u : Pl k) (b : Multiset ℂ) : ten (pw z u) b = ∑ j, b.map fun w : ℂ => w * (q u ^ (-z j) : ℝ) := by
  unfold ten pw
  rw [Multiset.bind_map]
  unfold Multiset.bind Multiset.join
  rw [Finset.sum]
  congr 2; funext j
  congr 1; funext w; ring

theorem powerSystem_map_mul {k : Type} [Field k] [NumberField k] {B : ℕ} (z' : Fin B → ℝ) (u : Pl k) (c : ℂ) : (pw z' u : Multiset ℂ).map (fun w : ℂ => w * c) = ∑ i, ({(((q u) ^ (-z' i) : ℝ) : ℂ) * c} : Multiset ℂ) := by
  unfold pw
  rw [Multiset.map_map]
  exact (Multiset.bind_singleton _ _).symm

theorem main : IsobaricSumPaddedTensorPadded := by
  intro k _ _ _ v S f d e1 W af ad A B z z' o_f o_d o_1 o' hParf hPard hWS he1 hGf hGd hG1 hG'
  let bW : Fin W.r → Sys k := fun i u => if h : u ∉ S then (hWS u h).choose i else 0
  have hbW : ∀ u (h : u ∉ S), (∀ i, Sat u (W.f i).φ (bW i u)) ∧ ten (af u) (ad u) = ∑ i, (bW i u).map fun w : ℂ => w * (q u ^ (-W.x i) : ℝ) := by
    intro u h
    have := (hWS u h).choose_spec
    simp only [bW, dif_pos h]
    exact this
  obtain ⟨Y, o'', h1, h2, h3⟩ := exists_isobaric_rationalZetaIntegral v S (Fin W.r ⊕ (Fin A ⊕ (Fin B ⊕ Fin A × Fin B)))
    (Sum.elim W.f (Sum.elim (fun _ => f) (Sum.elim (fun _ => d) fun _ => e1)))
    (Sum.elim W.x (Sum.elim z (Sum.elim z' fun p => z p.1 + z' p.2)))
    (Sum.elim o' (Sum.elim (fun _ => o_f) (Sum.elim (fun _ => o_d) fun _ => o_1)))
    (Sum.elim bW (Sum.elim (fun _ => af) (Sum.elim (fun _ => ad) fun _ _ => {1})))
    (fun p => by rcases p with i | j | i | p <;> simp [hGf, hGd, hG1, hG'])
    (fun p u hu => by
      rcases p with i | j | i | p
      · exact (hbW u hu).1 i
      · exact hParf u hu
      · exact hPard u hu
      · exact he1 u)
  refine ⟨Y, o'', fun u hu => ?_, h2, fun t => ?_⟩
  · have := h1 u hu
    convert this using 1
    have hq0 := q_pos u
    rw [tensorMultiset_add_left, tensorMultiset_add_right, tensorMultiset_add_right, multiset_tensor_comm (ad u) (af u), (hbW u hu).2, multiset_tensor_comm (ad u) (pw z' u), tensorMultiset_powerSystem, tensorMultiset_powerSystem, tensorMultiset_powerSystem]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    have e : ∑ j, (pw z' u : Multiset ℂ).map (fun w : ℂ => w * (q u ^ (-z j) : ℝ)) = ∑ x : Fin A, ∑ y : Fin B, ({1} : Multiset ℂ).map fun w : ℂ => w * (q u ^ (-(z x + z' y)) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [powerSystem_map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Multiset.map_singleton, one_mul]
      rw [neg_add, Real.rpow_add hq0, Complex.ofReal_mul, mul_comm]
    rw [e]
    abel
  · rw [h3]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    ring

end GeneralLinearForms.Proofs₂.ResidueCardinalityPowersFirst
