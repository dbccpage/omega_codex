import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedMultiplicativity

open NumberField IsDedekindDomain RamanujanSelberg Complex
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.ResidueCardinalityPowersFourth

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero h0
  unfold q
  exact_mod_cast this

theorem exists_isobaric_sum_order_eq {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (S : Finset (Pl k)) (ι : Type) [Fintype ι] (F : ι → Form k) (x : ι → ℝ) (o : ι → ℂ → ℤ) (b : ι → Sys k)
    (hG : ∀ i, HasRationalZetaIntegral v (F i) (o i)) (hS : ∀ i, ∀ u ∉ S, Sat u (F i).φ (b i u)) :
    ∃ (Y : RealIsobaricSum k) (o'' : Fin Y.r → ℂ → ℤ), (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (∑ i, (b i u).map fun z : ℂ => z * (q u ^ (-x i) : ℝ))) ∧ (∀ i, HasRationalZetaIntegral v (Y.f i) (o'' i)) ∧
      ∀ t : ℂ, ∑ i, o'' i (t * (q v ^ Y.x i : ℝ)) = ∑ i, o i (t * (q v ^ x i : ℝ)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι, fun i => F (e i), fun i => x (e i)⟩, fun i => o (e i), fun u hu => ⟨fun i => b (e i) u, fun i => hS _ u hu, ?_⟩, fun i => hG _, fun t => ?_⟩
  · exact (Equiv.sum_comp e fun i => (b i u).map fun z : ℂ => z * (q u ^ (-x i) : ℝ)).symm
  · exact Equiv.sum_comp e fun i => o i (t * (q v ^ x i : ℝ))

theorem map_mul_powerSystem_eq_sum {k : Type} [Field k] [NumberField k] {B : ℕ} (z' : Fin B → ℝ) (u : Pl k) (c : ℂ) : (pw z' u : Multiset ℂ).map (fun w : ℂ => w * c) = ∑ i, ({(((q u) ^ (-z' i) : ℝ) : ℂ) * c} : Multiset ℂ) := by
  unfold pw
  rw [Multiset.map_map]
  exact (Multiset.bind_singleton _ _).symm

theorem tensor_shiftedPowerSystem_eq_sum {k : Type} [Field k] [NumberField k] {A : ℕ} (e : ℕ → Pl k → ℂ) (s : ℕ) (z : Fin A → ℝ) (u : Pl k) (b : Multiset ℂ) : ten (shiftedPowerSystem e s z u) b = ∑ j : Fin A, b.map fun w : ℂ => w * (e (s + j.val) u * (q u ^ (-z j) : ℝ)) := by
  unfold ten shiftedPowerSystem
  rw [Multiset.bind_map]
  unfold Multiset.bind Multiset.join
  rw [Finset.sum]
  congr 2; funext j
  congr 1; funext w; ring

theorem mm (a : Multiset ℂ) (x y : ℂ) : (a.map (· * x)).map (fun w : ℂ => w * y) = a.map fun w : ℂ => w * (x * y) := by
  rw [Multiset.map_map]; congr 1; funext w; simp only [Function.comp]; ring

theorem main : RamifiedIsobaricSumCharacters := by
  intro k _ _ _ v S af e A B fj e1 z z' o_f o_1 hS hGf hG1
  obtain ⟨Y, o'', h1, h2, h3⟩ := exists_isobaric_sum_order_eq v S (Fin A × Option (Fin B)) (fun p => p.2.elim (fj p.1) fun _ => e1 p.1) (fun p => p.2.elim (z p.1) fun i => z p.1 + z' i)
    (fun p => p.2.elim (o_f p.1) fun _ => o_1 p.1) (fun p => p.2.elim (fun u => (af u).map (· * e p.1.val u)) fun _ u => {e p.1.val u})
    (fun p => by rcases p with ⟨j, _ | i⟩ <;> simp [hGf, hG1]) (fun p u hu => by
      rcases p with ⟨j, _ | i⟩
      · exact (hS j u hu).1
      · exact (hS j u hu).2)
  refine ⟨Y, o'', fun u hu => ?_, h2, fun t => ?_⟩
  · have := h1 u hu
    convert this using 1
    have hq0 := q_pos u
    rw [tensor_shiftedPowerSystem_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_option, Multiset.map_add, zero_add]
    simp only [Option.elim]
    rw [mm]
    congr 1
    rw [map_mul_powerSystem_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Multiset.map_singleton]
    rw [neg_add, Real.rpow_add hq0, Complex.ofReal_mul]
    congr 1; ring
  · rw [h3, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_option]
    simp only [Option.elim]

end GeneralLinearForms.Proofs₂.ResidueCardinalityPowersFourth
