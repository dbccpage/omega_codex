import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums

open NumberField IsDedekindDomain RamanujanSelberg Complex
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.ResidueCardinalityPowersThird

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero h0
  unfold q
  exact_mod_cast this

theorem exists_isobaric_order_sum_eq {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (S : Finset (Pl k)) (ι : Type) [Fintype ι] (F : ι → Form k) (x : ι → ℝ) (o : ι → ℂ → ℤ) (b : ι → Sys k)
    (hG : ∀ i, HasRationalZetaIntegral v (F i) (o i)) (hS : ∀ i, ∀ u ∉ S, Sat u (F i).φ (b i u)) :
    ∃ (Y : RealIsobaricSum k) (o'' : Fin Y.r → ℂ → ℤ), (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (∑ i, (b i u).map fun z : ℂ => z * (q u ^ (-x i) : ℝ))) ∧ (∀ i, HasRationalZetaIntegral v (Y.f i) (o'' i)) ∧
      ∀ t : ℂ, ∑ i, o'' i (t * (q v ^ Y.x i : ℝ)) = ∑ i, o i (t * (q v ^ x i : ℝ)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι, fun i => F (e i), fun i => x (e i)⟩, fun i => o (e i), fun u hu => ⟨fun i => b (e i) u, fun i => hS _ u hu, ?_⟩, fun i => hG _, fun t => ?_⟩
  · exact (Equiv.sum_comp e fun i => (b i u).map fun z : ℂ => z * (q u ^ (-x i) : ℝ)).symm
  · exact Equiv.sum_comp e fun i => o i (t * (q v ^ x i : ℝ))

theorem tensor_powerSystem_eq_sum {k : Type} [Field k] [NumberField k] {A : ℕ} (z : Fin A → ℝ) (u : Pl k) (b : Multiset ℂ) : ten (pw z u) b = ∑ j, b.map fun w : ℂ => w * (q u ^ (-z j) : ℝ) := by
  unfold ten pw
  rw [Multiset.bind_map]
  unfold Multiset.bind Multiset.join
  rw [Finset.sum]
  congr 2; funext j
  congr 1; funext w; ring

theorem powerSystem_map_mul_eq_sum {k : Type} [Field k] [NumberField k] {B : ℕ} (z' : Fin B → ℝ) (u : Pl k) (c : ℂ) : (pw z' u : Multiset ℂ).map (fun w : ℂ => w * c) = ∑ i, ({(((q u) ^ (-z' i) : ℝ) : ℂ) * c} : Multiset ℂ) := by
  unfold pw
  rw [Multiset.map_map]
  exact (Multiset.bind_singleton _ _).symm

theorem main : IsobaricSumCharactersTensorPadded := by
  intro k _ _ _ v S f e1 af A B z z' o_f o_1 hPar he1 hGf hG1
  obtain ⟨Y, o'', h1, h2, h3⟩ := exists_isobaric_order_sum_eq v S (Fin A × Option (Fin B)) (fun p => p.2.elim f fun _ => e1) (fun p => p.2.elim (z p.1) fun i => z p.1 + z' i)
    (fun p => p.2.elim o_f fun _ => o_1) (fun p => p.2.elim af fun _ _ => {1})
    (fun p => by rcases p with ⟨j, _ | i⟩ <;> simp [hGf, hG1]) (fun p u hu => by rcases p with ⟨j, _ | i⟩ <;> simp [hPar u hu, he1 u])
  refine ⟨Y, o'', fun u hu => ?_, h2, fun t => ?_⟩
  · have := h1 u hu
    convert this using 1
    have hq0 := q_pos u
    rw [tensor_powerSystem_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_option, Multiset.map_add]
    simp only [Option.elim]
    congr 1
    rw [powerSystem_map_mul_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Multiset.map_singleton, one_mul]
    rw [neg_add, Real.rpow_add hq0, Complex.ofReal_mul, mul_comm]
  · rw [h3, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_option]
    simp only [Option.elim]

end GeneralLinearForms.Proofs₂.ResidueCardinalityPowersThird
