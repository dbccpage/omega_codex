import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.UnipotentMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.Reduction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (triangular_mul_entries s3O s3_X mk_cl)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V σ : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] [Finite σ]
theorem exists_universal_cocycle {z : σ → V} (hP : ProP p V) (sf : IsFreeProPOn₄ p z) (θ : σ → ℂ_[p]) (b : ∀ i, ‖θ i‖ ≤ 1 ∧ ‖θ i - 1‖ < 1) (j : σ) :
    ∃ (ch : V →* PS p σ) (c : V → PS p σ), ((∀ i, ch (z i) = C (θ i) + X i) ∧ ∀ I, Continuous fun v => ch v I) ∧
      (∀ I, Continuous fun v => c v I) ∧ (∀ x y, c (x * y) = c x + ch x * c y) ∧ ∀ k, c (z k) = if j = k then 1 else 0 := by
  have o : ∀ i, C (θ i) ∈ s3O p σ := fun i I => by rw [coeff_C]; split_ifs <;> simp [(b i).1]
  obtain ⟨ρ, ⟨r1, r2⟩, -⟩ := r1_main (σ := σ) hP sf (fun i => !![C (θ i) + X i, if j = i then (p : PS p σ) else 0; 0, 1]) fun i k l I => by
    refine ⟨(show _ ∈ s3O p σ from ?_) I, show ‖constantCoeff _‖ < 1 from ?_⟩ <;> fin_cases k <;> fin_cases l <;> split_ifs <;> simp [s3_X, add_mem, o, b, A.r1_p, one_apply]
  replace r2 : ∀ i, ρ (z i) = _ := congrFun r2
  have t : ∀ v, ρ v 1 0 = 0 ∧ ρ v 1 1 = 1 := mem_closed_submonoid_of_generators₂ hP sf ⟨⟨{v | ρ v 1 0 = 0 ∧ ρ v 1 1 = 1}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, map_mul]; exact (triangular_mul_entries _ _ t).2.2 s⟩, by simp⟩
    ((mk_cl (fun I => (r1 1 0 I).1) fun _ => continuous_const).inter (mk_cl (fun I => (r1 1 1 I).1) fun _ => continuous_const)) fun i => show _ ∧ _ by simp [r2]
  refine ⟨⟨⟨(ρ · 0 0), by simp⟩, fun x y => by simp only [map_mul]; exact (triangular_mul_entries _ _ (t y)).1⟩, fun v => (p : ℂ_[p])⁻¹ • ρ v 0 1,
    ⟨fun i => by simp [r2], fun I => (r1 0 0 I).1⟩, fun I => (r1 0 1 I).1.const_smul _, fun x y => ?_, fun k => ?_⟩
  · simp [map_mul, (triangular_mul_entries _ _ (t y)).2.1]
  · simp only [r2]; split_ifs <;> simp [inv_smul_eq_iff₀ (NeZero.ne (p : ℂ_[p])), Nat.cast_smul_eq_nsmul]
theorem universalCharacter_of_RP (_ : FamiliesFromGenerators₂) : UniversalCharacterExists₂ := by
  intro p _ Y V o
  obtain ⟨hP, d, _, z, sf⟩ := isFreeProPOn_open_subgroup Y V o
  have := OpenImageReduction.compactSpace_open_subgroup o
  refine ⟨d, z, fun θ l => ?_⟩
  obtain ⟨m, e⟩ := hP θ.ker (l.isOpen_fiber 1) inferInstance
  have r : ∀ v, θ v ^ p ^ m = 1 := fun v => by rw [← map_pow, ← e]; exact θ.ker.pow_index_mem v
  choose ch c k1 k2 k3 using exists_universal_cocycle hP sf (θ ∘ z) fun i => ⟨(pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ m))).1 (by simp [← norm_pow, r]), PadicSimpsonCocycles.rw_root m (by simp [r])⟩
  let j := Classical.arbitrary (Fin d)
  have h : ∀ v, ch j v 0 = θ v := mem_closed_submonoid_of_generators₂ hP sf ((constantCoeff.toMonoidHom.comp (ch j)).eqLocusM θ) (isClosed_eq ((k1 j).2 0) l.continuous)
    fun i => show constantCoeff (ch j (z i)) = _ by simp [(k1 j).1]
  refine ⟨ch j, c, ⟨o, sf, fun k => h _ ▸ (k1 j).1 k, fun I => ⟨(k1 j).2 I, (k2 · I)⟩, funext h ▸ l, fun i => ?_⟩, h⟩
  exact (show ch i = ch j from MonoidHom.ext (mem_closed_submonoid_of_generators₂ hP sf ((ch i).eqLocusM _) (mk_cl (k1 i).2 (k1 j).2) fun k => ((k1 i).1 k).trans ((k1 j).1 k).symm)) ▸ k3 i
end ProPGrothendieck.SurfaceGroupOuterActions.K
