import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace DualCharts
open Sh IsLocalRing Polynomial
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev}

theorem exists_chart {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A] (φ τ : Fin (n + 1) → Aˣ) (η : Fin (n + 1) → A) (a : ∀ i, ¬ IsUnit ((φ i)⁻¹.1 - 1)) (b : ∀ i, ¬ IsUnit ((τ i).1 - 1))
    (s : ∀ i, ¬ IsUnit (η i)) (h : ∀ i, (τ i).1 = 1 + ∑ k, η k * ((φ i).1 - 1) ^ k.1) :
    ∃ η : Fin (n + 1) → A, (∀ i, ¬ IsUnit (η i)) ∧ ∀ i, (τ i)⁻¹.1 = 1 + ∑ k, η k * ((φ i)⁻¹.1 - 1) ^ k.1 := by
  obtain ⟨g, inv⟩ : ∃ g : A[X], ∀ u : Aˣ, ¬ IsUnit (u.1 - 1) → g.eval (u.1 - 1) = u⁻¹.1 := by
    obtain ⟨m, z⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rw [jacobson_eq_maximalIdeal _ bot_ne_top] at z
    refine ⟨∑ k ∈ .range m, (-X) ^ k, fun u h => Units.eq_inv_of_mul_eq_one_left ?_⟩
    have z : (1 - u.1) ^ m = 0 := z.le (Ideal.pow_mem_pow (sub_mem_comm_iff.1 h) m)
    simpa [z, eval_finsetSum] using mul_neg_geom_sum (1 - u.1) m
  obtain ⟨P, z, e⟩ : ∃ P : A[X], P.map (residue A) = 0 ∧ ∀ i, P.eval ((φ i)⁻¹.1 - 1) = (τ i).1 - 1 :=
    ⟨∑ k, C (η k) * (g - 1) ^ k.1, by simp [Polynomial.map_sum, (residue_eq_zero_iff _).2 (s _)], fun i => by simp [eval_finsetSum, inv _ (a i), h]⟩
  obtain ⟨Q, m, d, r⟩ : ∃ Q : A[X], Q.Monic ∧ Q.natDegree = n + 1 ∧ ∀ i, Q.eval ((φ i)⁻¹.1 - 1) = 0 :=
    ⟨Lagrange.nodal .univ fun i => (φ i)⁻¹.1 - 1, Lagrange.nodal_monic, by simp, fun i => Lagrange.eval_nodal_at_node (v := fun i => (φ i)⁻¹.1 - 1) (Finset.mem_univ i)⟩
  refine ⟨fun k => (-P * g.comp P %ₘ Q).coeff k, fun k => (residue_eq_zero_iff _).1 ?_, fun i => ?_⟩
  · rw [← coeff_map, map_modByMonic _ m]; simp [z]
  have := eval_eq_sum_range' (d ▸ natDegree_modByMonic_lt (-P * g.comp P) m (by rintro rfl; simp at d)) ((φ i)⁻¹.1 - 1)
  rw [Finset.sum_range] at this
  rw [← this, modByMonic_eq_sub_mul_div]
  simp [r, e, inv _ (b i), sub_mul]

theorem exists_datum {R : ℕ → Type} [∀ j, CommRing (R j)] {y : Datum (n + 1) (StageRingProduct R) S} (ok : y.Ok) (nb : y.Numbered) :
    ∃ z : Datum (n + 1) (StageRingProduct R) S, z.Ok ∧ z.Numbered ∧ ∀ i, z.δ i = (y.δ i.rev)⁻¹ := by
  have sm (i k a) : ¬ IsUnit (((y.at_ i).δ k a)⁻¹.1 - 1) := by simpa only [map_inv] using (ok.small i).δ k a⁻¹
  have (j : ℕ) := (ok.ring j).isLocal
  have (j : ℕ) := (ok.ring j).artinian
  choose η s e using fun (i : StageIndex₂) (v : Tame S) => exists_chart ((y.at_ i).δ · v.φ) ((y.at_ i).δ · v.τ) ((y.at_ i).η v) (sm i · _) ((ok.small i).δ · _) ((ok.small i).η v)
    fun k => by simpa [Datum.poly, Datum.map, eval_finsetSum] using congrFun (nb.τ v k) i
  refine ⟨⟨fun k => (y.δ k.rev)⁻¹, fun v k i => η i v k, fun v => esym fun k => ((y.δ k.rev)⁻¹ v.φ).1⟩, ⟨ok.deep, ok.ring, fun i => ⟨fun k => sm i k.rev, s i⟩⟩,
    ⟨fun _ => rfl, fun v k => funext fun i => ?_⟩, fun _ => rfl⟩
  simpa [Datum.poly, Datum.map, eval_finsetSum] using e i v k.rev

end DualCharts

end ArtinAllFields.EF.BlockStep₂
