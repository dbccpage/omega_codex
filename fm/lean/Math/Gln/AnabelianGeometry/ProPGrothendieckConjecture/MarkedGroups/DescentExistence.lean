import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NormalSubgroupDescentDefs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
def ExistsMarkedCurveFamily : Prop := ∀ (p : ℕ) [Fact p.Prime] (r k d : ℕ), p ≠ 2 → (r = 0 → 3 ≤ k) → 1 ≤ d → ¬ ForallProfiniteExtension ℚ_[p] fun Ω Q _ _ _ F _ _ _ _ _ R j π => ∀ (a b : Fin r → Q) (x : Fin (k + 1) → Q), CuspedSurfaceGroupWeights.MarkSys p a b x →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (∀ e c, ∃ q, e * j (x c) * e⁻¹ ∈ (Cyc (q * x c * q⁻¹)).map j) → MarkedSurfaceGroups.MovesEnough p a b x {k | ∃ e, π e ∈ ProPGrothendieck.Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} →
  Algebra.trdeg ℚ_[p] F = d → ¬ HoldsOnInertiaAtPoint p π R fun e => ∃ q w, MarkedGraphOfGroups.IsPadicPower₄ p (x 0) (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) w ∧ e * j (x 0) * e⁻¹ = j (q * w * q⁻¹)
theorem conj_apply_mem_procyclic_conj_apply_one {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (u : Multiplicative ℤ_[p] →* Q) (h : Continuous u) (q : Q) (s : ℤ_[p]) :
    q * u (.ofAdd s) * q⁻¹ ∈ Cyc (q * u (.ofAdd 1) * q⁻¹) := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => q * u (.ofAdd s) * q⁻¹ ∈ Cyc (q * u (.ofAdd 1) * q⁻¹)) s
    ((Subgroup.isClosed_topologicalClosure _).preimage ((continuous_const.mul (h.comp continuous_ofAdd)).mul continuous_const)) fun n => Subgroup.le_topologicalClosure _ ⟨n, ?_⟩
  simp [conj_pow, ← map_pow, ← ofAdd_nsmul]
theorem existsMarkedCurveFamily_of_lemma (xm : ExistsMemberAllMovingTypes) : ExistsMarkedCurveFamily := fun p _ r k d hp hr hd H => xm p r k d hp hr hd (by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g n a b x j π v h1 h2 s u c1 c2 c3 c4 c5 c6 c7 e e' t o
  subst e e'
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure R Ω)
  let ι : algebraicClosure ℚ_[p] Ω →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  refine H Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 a b x s u (fun e c => ((c7 c).2.2 e).imp fun q w => ⟨_, (c7 c).2.1 ▸ conj_apply_mem_procyclic_conj_apply_one (v c) (c7 c).1 q _, w.symm⟩) o t
    ⟨ι.toRingHom, m, ∅, hm, ?_, fun e _ _ _ => ((c7 0).2.2 e).imp fun q w => ⟨_, ⟨v 0, (c7 0).1, (c7 0).2.1, rfl⟩, w⟩⟩
  rw [IntermediateField.adjoin_eq_bot_iff.2 (by rintro _ ⟨c, rfl⟩; exact IntermediateField.mem_bot.2 ⟨c, (ι.commutes c).symm⟩)]
  infer_instance)
end ProPGrothendieck.MarkedSurfaceGroups
