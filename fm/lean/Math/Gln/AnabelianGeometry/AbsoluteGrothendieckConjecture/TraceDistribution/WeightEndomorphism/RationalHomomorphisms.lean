import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.Endomorphisms

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem mem_HQ_iff (N : Subgroup F) (lam : N → ℚ_[p]) :
    lam ∈ ContinuousPadicHoms p N ↔ Continuous lam ∧ ∀ x y, lam (x * y) = lam x + lam y := Iff.rfl

theorem exists_integral_pow_mul_padicHom [IsTopologicalGroup F] [CompactSpace F] (N : Subgroup F)
    (hN : IsOpen (N : Set F)) (lam : ContinuousPadicHoms p N) :
    ∃ (k : ℕ) (mu : F → ℤ_[p]), IsHom p N mu ∧
      ∀ x : N, ((mu x : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ k * (lam : N → ℚ_[p]) x := by
  classical
  obtain ⟨hcont, hadd⟩ := (mem_HQ_iff p N lam).1 lam.2
  have hcpt : CompactSpace N :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen N hN).isCompact
  obtain ⟨C, hC⟩ := (isCompact_univ (X := N)).exists_bound_of_continuousOn hcont.continuousOn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hp1
  have hb : ∀ x : N, ‖(p : ℚ_[p]) ^ k * (lam : N → ℚ_[p]) x‖ ≤ 1 := by
    intro x
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact (hC x (Set.mem_univ _)).trans hk.le
  let g0 : N → ℤ_[p] := fun x => ⟨(p : ℚ_[p]) ^ k * (lam : N → ℚ_[p]) x, hb x⟩
  let mu : F → ℤ_[p] := fun z => if hz : z ∈ N then g0 ⟨z, hz⟩ else 0
  have key : ∀ z (hz : z ∈ N),
      ((mu z : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ k * (lam : N → ℚ_[p]) ⟨z, hz⟩ := by
    intro z hz
    simp only [mu]
    rw [dif_pos hz]
  refine ⟨k, mu, ⟨?_, ?_⟩, fun x => key x x.2⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hr : (N : Set F).domRestrict mu =
        fun x : N => (⟨(p : ℚ_[p]) ^ k * (lam : N → ℚ_[p]) x, hb x⟩ : ℤ_[p]) := by
      funext x
      exact PadicInt.ext (key x x.2)
    rw [hr]
    exact (continuous_const.mul hcont).subtype_mk _
  · intro x hx y hy
    apply PadicInt.ext
    rw [PadicInt.coe_add, key _ (N.mul_mem hx hy), key x hx, key y hy, ← mul_add]
    congr 1
    exact hadd ⟨x, hx⟩ ⟨y, hy⟩

end Group

theorem HQ1_thm : PadicHomsFiniteDimensional p := by
  intro F _ _ _ _ _ _ N hN hAb
  obtain ⟨⟨h, π, -, -, hspan⟩, -⟩ := hAb
  let g : Fin h → (N → ℚ_[p]) := fun i x => ((π i x : ℤ_[p]) : ℚ_[p])
  have hle : ContinuousPadicHoms p N ≤ Submodule.span ℚ_[p] (Set.range g) := by
    intro lam hlam
    obtain ⟨k, mu, hmu, hmuk⟩ := exists_integral_pow_mul_padicHom p N hN ⟨lam, hlam⟩
    obtain ⟨c, hc⟩ := hspan mu hmu
    have hp0 : ((p : ℚ_[p]) ^ k) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have hlam' : lam = ∑ i, (((p : ℚ_[p]) ^ k)⁻¹ * (c i : ℚ_[p])) • g i := by
      funext x
      have h1 := hmuk x
      rw [hc x x.2, PadicInt.coe_sum] at h1
      simp only [PadicInt.coe_mul] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g]
      calc (lam x : ℚ_[p]) = ((p : ℚ_[p]) ^ k)⁻¹ * ((p : ℚ_[p]) ^ k * lam x) := by
            rw [← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
        _ = _ := by
            change _ = ∑ i, ((p : ℚ_[p]) ^ k)⁻¹ * (c i : ℚ_[p]) * ((π i x : ℤ_[p]) : ℚ_[p])
            rw [← h1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
    rw [hlam']
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range g)) :=
    FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range g)
  exact Submodule.finiteDimensional_of_le hle

theorem C1_thm : C1_Cut p := by
  intro F _ _ _ _ _ _ N _ d hd
  have hmem : ∀ x : N, d * (x : F) * d⁻¹ ∈ N := fun x =>
    (Subgroup.mem_normalizer_iff.1 hd x).1 x.2
  let cf : N → N := fun x => ⟨d * x * d⁻¹, hmem x⟩
  have hcf : Continuous cf :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hmul : ∀ x y : N, cf (x * y) = cf x * cf y := by
    intro x y
    apply Subtype.ext
    show d * ((x : F) * y) * d⁻¹ = d * x * d⁻¹ * (d * y * d⁻¹)
    group
  let c : Module.End ℚ_[p] (ContinuousPadicHoms p N) :=
    { toFun := fun lam => ⟨fun x => (lam : N → ℚ_[p]) (cf x),
        (mem_HQ_iff p N _).2 ⟨((mem_HQ_iff p N _).1 lam.2).1.comp hcf, fun x y => by
          simp only [hmul]; exact ((mem_HQ_iff p N _).1 lam.2).2 _ _⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨c, ?_, ?_⟩
  · intro lam x y hy
    show (lam : N → ℚ_[p]) (cf x) = (lam : N → ℚ_[p]) y
    have e : cf x = y := Subtype.ext (show ((cf x : N) : F) = y from hy.symm)
    rw [e]
  · intro c' hc'
    refine LinearMap.ext fun lam => Subtype.ext (funext fun x => ?_)
    rw [hc' lam x (cf x) rfl]
    rfl

end
end AbsoluteGrothendieck.SecondMomentModules
