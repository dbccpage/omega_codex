import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.ReductionContinuity

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {E : Type} [Group E] (κ : E →* MulAut Y.Q) (hκ : ∀ e, Continuous (κ e))
def movedCharacter (l : Y.ContinuousPadicHom) (e : E) : Y.ContinuousPadicHom := ⟨l.1.comp (κ e).toMonoidHom, l.2.comp (hκ e)⟩
def characterActionSaturation (H : Subgroup E) : Subgroup E where
  carrier := {e | ∃ h ∈ H, ∀ (l : Y.ContinuousPadicHom) q, l.1 (κ h q) = l.1 (κ e q)}
  one_mem' := ⟨1, H.one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro e f ⟨h, hh, a⟩ ⟨k, hk, b⟩
    refine ⟨h * k, H.mul_mem hh hk, fun l q => ?_⟩
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, ← a]
    exact b (movedCharacter κ hκ l h) q
  inv_mem' := by
    rintro e ⟨h, hh, a⟩
    refine ⟨h⁻¹, H.inv_mem hh, fun l q => ?_⟩
    have := a (movedCharacter κ hκ l h⁻¹) (κ e⁻¹ q)
    simpa [movedCharacter] using this.symm
theorem isClosed_setOf_prime_pow_dvd (n : ℕ) : IsClosed {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} := by
  have : {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} = {x | ‖x‖ ≤ (p : ℝ) ^ (-n : ℤ)} :=
    Set.ext fun x => Ideal.mem_span_singleton.symm.trans (PadicInt.norm_le_pow_iff_mem_span_pow x n).symm
  rw [this]
  exact isClosed_le continuous_norm continuous_const
theorem eq_zero_of_forall_prime_pow_dvd₂ (x : ℤ_[p]) (h : ∀ n, (p : ℤ_[p]) ^ n ∣ x) : x = 0 :=
  PadicInt.ext_of_toZModPow.1 fun n => by
    rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact h n
end
theorem oq_holds : OpenQuotientStatement := by
  intro p _ Y E _ _ _ _ κ G H hc hG hH _ hi ⟨N, hN⟩
  have hκ : ∀ e, Continuous (κ e) := fun e => hc.comp (Continuous.prodMk_right e)
  have he : ∀ q, Continuous fun e => κ e q := fun q => hc.comp (Continuous.prodMk_left q)
  let φ : E → Y.ContinuousPadicHom → Y.Q → Multiplicative ℤ_[p] := fun e l q => l.1 (κ e q)
  have φc : Continuous φ := continuous_pi fun l => continuous_pi fun q => l.2.comp (he q)
  have Sc : IsClosed (characterActionSaturation κ hκ H : Set E) := by
    have : (characterActionSaturation κ hκ H : Set E) = φ ⁻¹' (φ '' H) := Set.ext fun e =>
      exists_congr fun h => and_congr_right fun _ => ⟨fun a => funext fun l => funext (a l), fun a l q => congrFun (congrFun a l) q⟩
    rw [this]
    exact (hH.isCompact.image φc).isClosed.preimage φc
  have : (H.subgroupOf G).FiniteIndex := ⟨hi⟩
  have : ((characterActionSaturation κ hκ H).subgroupOf G).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := H.subgroupOf G) fun e a => ⟨e.1, a, fun _ _ => rfl⟩
  have So := Subgroup.isOpen_of_isClosed_of_finiteIndex ((characterActionSaturation κ hκ H).subgroupOf G) (Sc.preimage continuous_subtype_val)
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG.isCompact
  let B : ℕ → Set G := fun n => {e | ∀ (l : Y.ContinuousPadicHom) i, (p : ℤ_[p]) ^ n ∣ (l.1 (κ e (Sum.elim Y.a Y.b i) / Sum.elim Y.a Y.b i)).toAdd}
  have Bc : ∀ n, IsClosed (B n) := fun n => by
    simp only [B, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun i => (isClosed_setOf_prime_pow_dvd n).preimage
      (continuous_toAdd.comp (l.2.comp (((he _).comp continuous_subtype_val).div' continuous_const)))
  have Ba : Antitone B := fun m n a e b l i => (pow_dvd_pow _ a).trans (b l i)
  obtain ⟨n, hn⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (So.isClosed_compl.isCompact) B Bc (by
    refine Set.eq_empty_of_forall_notMem fun e ⟨a, b⟩ => a ⟨1, H.one_mem, fun l q => ?_⟩
    refine DFunLike.congr_fun (SurfaceGroupOuterActions.A.monoidHom_ext_surface_generators (p := p) (fun U o _ => Y.pro ⟨U, o⟩) Y.sf _ _ (movedCharacter κ hκ l 1).2 (movedCharacter κ hκ l e).2 fun i => ?_) q
    have := eq_zero_of_forall_prime_pow_dvd₂ _ fun n => Set.mem_iInter.1 b n l i
    rw [toAdd_eq_zero, map_div, div_eq_one] at this
    simpa [movedCharacter] using this.symm) Ba.directed_ge
  refine ⟨N + n, fun u v a b => ?_⟩
  obtain ⟨e, eG, c⟩ := hN u v a fun l i => ⟨(pow_dvd_pow _ (Nat.le_add_right _ _)).trans (b l i).1, (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (b l i).2⟩
  have eB : (⟨e, eG⟩ : G) ∈ B n := by
    rintro l (i | i)
    · have := (b l i).1
      rw [map_div, ← (c l i).1, ← map_div] at this
      exact (pow_dvd_pow _ (Nat.le_add_left _ _)).trans this
    · have := (b l i).2
      rw [map_div, ← (c l i).2, ← map_div] at this
      exact (pow_dvd_pow _ (Nat.le_add_left _ _)).trans this
  obtain ⟨h, hh, d⟩ : e ∈ characterActionSaturation κ hκ H := by
    by_contra x
    exact Set.eq_empty_iff_forall_notMem.1 hn ⟨e, eG⟩ ⟨x, eB⟩
  exact ⟨h, hh, fun l i => ⟨(d l _).trans (c l i).1, (d l _).trans (c l i).2⟩⟩
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
