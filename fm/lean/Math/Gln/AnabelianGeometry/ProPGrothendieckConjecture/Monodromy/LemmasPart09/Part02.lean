import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part07

namespace ProPGrothendieck.MonodromyTensorLemmas.V
open Module Filter Topology ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
theorem span_mul_conj_mem_and_isOpen_commute {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {ρ : Γ →* End k V} {S : Set (End k V)} {Z : Subfield k} (h1 : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ Submodule.span Z S)
    (h2 : ∀ a ∈ S, ∀ e, ρ e * a * ρ e⁻¹ ∈ Submodule.span Z S) (h3 : ∀ a ∈ S, ∀ᶠ e in 𝓝 1, Commute a (ρ e)) : ∀ B ∈ Submodule.span Z S, (∀ B' ∈ Submodule.span Z S, B * B' ∈ Submodule.span Z S) ∧ (∀ e, ρ e * B * ρ e⁻¹ ∈ Submodule.span Z S) ∧
      IsOpen {e | Commute B (ρ e)} := fun B m => by
  refine ⟨fun B' m' => ?_, fun e => ?_, (⟨⟨⟨{e | Commute B (ρ e)}, fun a b => by simpa using a.mul_right b⟩, by simp⟩, fun {e} h => Commute.units_inv_right (u := ρ.toHomUnits e) h⟩ : Subgroup Γ).isOpen_of_mem_nhds (g := 1) ?_⟩
  · induction m, m' using Submodule.span_induction₂ with
    | mem_mem _ _ a b => exact h1 _ a _ b
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact add_mem a b
    | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul_left c _ _ _ _ a => exact Submodule.smul_mem _ c a
    | smul_right c x y _ _ a => rw [show x * c • y = c • (x * y) from mul_smul_comm c.1 x y]; exact Submodule.smul_mem _ c a
  · induction m using Submodule.span_induction with
    | mem _ a => exact h2 _ a e
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | smul c x _ a => rw [show ρ e * c • x = c • (ρ e * x) from mul_smul_comm c.1 _ x]; exact Submodule.smul_mem _ c a
  change ∀ᶠ e in 𝓝 1, Commute B (ρ e)
  induction m using Submodule.span_induction with
  | mem _ b => exact h3 _ b
  | zero => simp
  | add _ _ _ _ a b => exact (a.and b).mono fun _ h => h.1.add_left h.2
  | smul c _ _ a => exact a.mono fun _ h => h.smul_left c.1
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem auxiliary_prime_statement_holds (p : ℕ) [Fact p.Prime] : CorrespondenceRingSmoothAction p := by
  rintro K Ω F Γ _ _ _ _ _ _ _ _ _ _ _ r C π ρ - - ⟨σ, a, m1, m2⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have cv := fun i => (m1 i).1
  obtain ⟨_, -, c, -⟩ := A.curve_action_continuous_rep_weight_le_one K m1 m2
  let φ := (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω).comp π
  have s : ∀ e, ActsOnGermsBySumsOver (φ e) (ρ e) := fun e => ⟨_, inferInstance, fun i => Pi.single (σ e i) 1, id, fun i => ⟨(a e i, φ e), (m2 e i).1⟩, fun _ => rfl, fun l => (σ e).surjective.forall.2 fun k => by
    rw [Finset.sum_eq_single k (fun j _ n => by simp [n.symm]) (by simp)]; simpa only [Pi.single_eq_same, one_smul, id] using cg_apply_eq_cc_cg_of_sy cv (m2 e) k (b := ⟨(a e k, φ e), (m2 e k).1⟩) rfl l⟩
  refine ⟨‹_›, fun B => ?_, fun Z => span_mul_conj_mem_and_isOpen_commute (fun _ a _ b => mem_span_co_of_rp_one cv Z (one_mul (1 : RingAut Ω) ▸ (rp_one_of_mem_co cv a).mul (rp_one_of_mem_co cv b))) (fun _ a e => mem_span_co_of_rp_one cv Z ?_) fun _ b => ?_⟩
  · simpa only [LinearMap.trace_mul_comm _ B] using A.continuous_trace_mul (fun y : Σ i, Ge (C i) => .proj y.2 ∘ₗ Submodule.subtype _ ∘ₗ .proj y.1) (fun l o => funext fun i => Subtype.ext (funext fun y => o ⟨i, y⟩)) (fun y l => c l y.1 y.2) B
  · have := ((s e).mul (rp_one_of_mem_co cv a)).mul (s e⁻¹)
    rwa [mul_one, ← map_mul φ, mul_inv_cancel, map_one] at this
  have o : ∀ i, ∀ z ∈ C i, ∀ᶠ e in 𝓝 (1 : Γ), σ e i = i ∧ a e i z = z := fun i z o => ((m1 i).2 z o).1.mem_nhds ⟨by simp, .symm (by simpa using ((m1 i).2 z o).2 1 1)⟩
  obtain ⟨J, hJ⟩ := exists_finset_commute_of_rp_one cv (rp_one_of_mem_co cv b)
  exact (eventually_all.2 fun i => (o i 0 (zero_mem _)).and ((J i).eventually_all.2 fun z _ => o i z z.2)).mono fun e h => hJ (φ e) _ _ ((show σ e = 1 from Equiv.ext fun i => (h i).1.1) ▸ m2 e) fun i z m => ((h i).2 z m).2
end ProPGrothendieck.MonodromyTensorLemmas.V
