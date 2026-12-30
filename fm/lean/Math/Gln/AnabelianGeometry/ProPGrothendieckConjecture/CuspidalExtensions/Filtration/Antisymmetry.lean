import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)

theorem filtration_pr_inv₂ (j k φ) (f) (hf : f ∈ Λ.H j) : Λ.pr j f⁻¹ k φ = - Λ.pr j f k φ := by
  have := Λ.mul j k φ f⁻¹ (inv_mem hf) f hf
  rw [inv_mul_cancel, (Λ.ker j 1 (one_mem _)).1 (one_mem _)] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem filtration_pr_conj₂ (j k φ ψ) (x : P) (f) (hf : f ∈ Λ.H j) (h : IsScaledPullback 1 (A.φ x • ·) φ ψ) : Λ.pr j (x * f * x⁻¹) k φ = Λ.pr j f k ψ := by
  have e : A.MovesKernelCusps (MulAut.conj x).toMonoidHom 1 (A.φ x * ·) := by
    refine ⟨?_, fun q => ⟨x * q, map_mul _ _ _, ?_⟩⟩
    · change Continuous fun y => x * y * x⁻¹
      fun_prop
    · change x * _ * x⁻¹ = _
      group
  exact (Λ.en _ _ _ e j f hf).2 k φ ψ (by rw [one_pow]; exact h)

theorem filtration_antitone₂ {i j : ℕ} (h : i ≤ j) : Λ.H j ≤ Λ.H i := antitone_nat_of_succ_le Λ.anti h
end

theorem antisymmetry_BM_of_QS_CU_TL_DU : FilledCuspLemma1 → HyperbolicSurfaceCuspLemma → ProcyclicSubgroupLemma → SurfaceMeasureCocycleLemma → FilledCuspLemma3 := by
  intro hQS hCU hTL hDU p _ g n P F _ _ _ _ _ _ A Λ j β ⟨b1, b2, b3, s, b4⟩ hβ
  change Continuous β at b1
  have b2 : ∀ q, A.φ (β q) = A.φ q := b2
  have b3 : β (A.c 1) = A.c 1 := by simpa using b3 1
  have b4 : ∀ i, IsConj (A.T.c (s i) (ofAdd 1)) (β (A.T.c i (ofAdd 1))) := b4
  have c1 : A.φ (A.c 1) = 1 := A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  have hq : Topology.IsQuotientMap A.φ := A.φ.continuous_toFun.isClosedMap.isQuotientMap A.φ.continuous_toFun A.onto
  constructor
  · intro i f hf
    have e : A.MovesKernelCusps β.toMonoidHom 1 id := ⟨b1, fun q => ⟨β q, b2 q, by
      change β _ = _
      rw [map_mul, map_mul, map_inv, b3]⟩⟩
    obtain ⟨h1, h2⟩ := Λ.en _ _ _ e i f hf
    refine (Λ.ker i _ (mul_mem h1 (inv_mem hf))).2 fun k φ => ?_
    rw [Λ.mul i k φ _ h1 _ (inv_mem hf), filtration_pr_inv₂ Λ _ _ _ _ hf, h2 k φ φ fun t => by simp, add_neg_cancel]
  obtain ⟨S, -, -, Sc⟩ := hQS p g n P F A
  obtain ⟨-, -, hc⟩ := hCU p g n F S A.hyp
  let O : P → TestFunctionFunctional p (Fin (j + 1) → F) := fun q => Λ.pr (j + 1) (β q * q⁻¹)
  have hO : ∀ x y k φ ψ, IsScaledPullback 1 (A.φ x • ·) φ ψ → O (x * y) k φ = O x k φ + O y k ψ := fun x y k φ ψ h => by
    have : β (x * y) * (x * y)⁻¹ = β x * x⁻¹ * (x * (β y * y⁻¹) * x⁻¹) := by rw [map_mul]; group
    simp only [O]
    rw [this, Λ.mul _ _ _ _ (hβ x) _ ((Λ.no _).conj_mem _ (hβ y) x), filtration_pr_conj₂ Λ _ _ _ _ _ _ (hβ y) h]
  let K : Subgroup P :=
    { carrier := {q | β q * q⁻¹ ∈ Λ.H (j + 2)}
      one_mem' := by simpa using one_mem (Λ.H (j + 2))
      mul_mem' := fun {x y} hx hy => by
        have : β (x * y) * (x * y)⁻¹ = β x * x⁻¹ * (x * (β y * y⁻¹) * x⁻¹) := by rw [map_mul]; group
        change _ ∈ Λ.H _
        rw [this]; exact mul_mem hx ((Λ.no _).conj_mem _ hy x)
      inv_mem' := fun {x} hx => by
        have : β x⁻¹ * x⁻¹⁻¹ = x⁻¹ * (β x * x⁻¹)⁻¹ * x⁻¹⁻¹ := by rw [map_inv]; group
        change _ ∈ Λ.H _
        rw [this]; exact (Λ.no _).conj_mem _ (inv_mem hx) _ }
  have hK : ∀ x, A.φ x = 1 → x ∈ K := fun x hx => by
    refine closure_minimal (t := (K : Set P)) ?_ ((Λ.cl (j + 2)).preimage (f := fun q => β q * q⁻¹) (by fun_prop)) (A.ker.le hx)
    refine (Subgroup.closure_le K).2 fun z hz => ?_
    obtain ⟨_, rfl, hz⟩ := Group.mem_conjugatesOfSet_iff.1 hz
    obtain ⟨y, rfl⟩ := isConj_iff.1 hz
    have hN : y * A.c 1 * y⁻¹ ∈ A.N := by
      change A.φ _ = 1
      simp [c1]
    have := inv_mem (Λ.comm _ _ hN _ (hβ y))
    change β (y * A.c 1 * y⁻¹) * (y * A.c 1 * y⁻¹)⁻¹ ∈ Λ.H _
    convert this using 1
    rw [map_mul, map_mul, map_inv, b3]; group
  have hE : ∀ x y, A.φ x = A.φ y → O x = O y := fun x y h => by
    funext k φ
    have h1 : A.φ (x * y⁻¹) = 1 := by simp [h]
    have := hO (x * y⁻¹) y k φ φ fun t => by simp [h1]
    rw [inv_mul_cancel_right] at this
    rw [this, show O (x * y⁻¹) k φ = 0 from (Λ.ker _ _ (hβ _)).1 (hK _ h1) k φ, zero_add]
  let o : F → TestFunctionFunctional p (Fin (j + 1) → F) := fun x => O (Function.surjInv A.onto x)
  have ho : ∀ q, o (A.φ q) = O q := fun q => hE _ _ (Function.surjInv_eq A.onto _)
  have := hDU p g n F S j o A.hyp ⟨fun x => Λ.ms _ _ (hβ _), fun k φ T => hq.isOpen_preimage.1 ?_, fun x y k φ ψ h => ?_⟩ fun i => ?_
  · convert this using 3 with m
    exact ⟨fun h x => by obtain ⟨q, rfl⟩ := A.onto x; rw [ho]; exact h q, fun h q => by have := h (A.φ q); rwa [ho] at this⟩
  · have := (Λ.lc (j + 1) k φ).comp_continuous (f := fun q => β q * q⁻¹) (by fun_prop) T
    convert this using 1
    ext q
    simp only [Set.mem_preimage, ho]
    rfl
  · obtain ⟨x, rfl⟩ := A.onto x
    obtain ⟨y, rfl⟩ := A.onto y
    rw [← map_mul, ho, ho, ho]
    exact hO x y k φ ψ h
  · obtain ⟨c1', c2, c3⟩ := hc i
    have h4 := b4 i.castSucc
    have h5 : IsConj (A.φ (A.T.c (s i.castSucc) (ofAdd 1))) (S.c i (ofAdd 1)) := by
      rw [Sc, ← b2 (A.T.c i.castSucc _)]
      exact A.φ.toMonoidHom.map_isConj h4
    have h6 : s i.castSucc = i.castSucc := by
      generalize s i.castSucc = l at h5
      revert h5
      refine Fin.lastCases (fun h5 => ?_) (fun l h5 => ?_) l
      · rw [show A.φ (A.T.c (Fin.last n) (ofAdd 1)) = 1 from c1, isConj_one_right] at h5
        have : (1 : ℤ_[p]) = 0 := c1' (h5.trans (map_one _).symm)
        exact absurd this one_ne_zero
      · rw [← Sc] at h5
        rw [(c3 l 1 h5).1]
    rw [h6] at h4
    obtain ⟨y, hy⟩ := isConj_iff.1 h4
    set d := A.T.c i.castSucc (ofAdd 1) with hd
    obtain ⟨t, ht⟩ := c2 (A.φ y) (by
      have := congrArg A.φ hy
      rw [b2, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at this
      rw [Sc]; exact this)
    let z := y * (A.T.c i.castSucc t)⁻¹
    have hz : β d * d⁻¹ = z * (d * z⁻¹ * d⁻¹) := by
      have : d * A.T.c i.castSucc t = A.T.c i.castSucc t * d := by rw [hd, ← map_mul, ← map_mul, mul_comm]
      rw [← hy]; simp only [z, mul_inv_rev, inv_inv]
      rw [← mul_assoc d, this]; group
    have key : ∀ l, z ∈ Λ.H l → ∀ k φ ψ, IsScaledPullback 1 (S.c i (ofAdd 1) • ·) φ ψ → Λ.pr l (β d * d⁻¹) k φ = Λ.pr l z⁻¹ k ψ - Λ.pr l z⁻¹ k φ := fun l hl k φ ψ h => by
      rw [Sc] at h
      rw [hz, Λ.mul _ _ _ _ hl _ ((Λ.no _).conj_mem _ (inv_mem hl) d), filtration_pr_conj₂ Λ _ _ _ _ _ _ (inv_mem hl) h, filtration_pr_inv₂ Λ _ _ φ _ hl]
      ring
    have hl : ∀ l, l ≤ j → z ∈ Λ.H (l + 1) := fun l => by
      induction l with
      | zero =>
        intro _
        rw [zero_add, Λ.one]
        change A.φ _ = 1
        simp only [z]
        rw [map_mul, map_inv, ht, Sc, mul_inv_cancel]
      | succ l ih =>
        intro h
        have h1 := ih (by omega)
        refine inv_mem_iff.1 ((Λ.ker _ _ (inv_mem h1)).2 (hTL p F (S.c i) l _ c1' (Λ.ms _ _ (inv_mem h1)) fun k φ ψ h2 => ?_))
        have := key _ h1 k φ ψ h2
        rw [(Λ.ker _ _ (filtration_antitone₂ Λ (by omega) (hβ d))).1 (filtration_antitone₂ Λ (by omega) (hβ d))] at this
        exact (sub_eq_zero.1 this.symm).symm
    refine ⟨_, Λ.ms _ _ (inv_mem (hl j le_rfl)), fun k φ ψ h => ?_⟩
    rw [Sc, ho]
    exact key _ (hl j le_rfl) k φ ψ h
end ProPGrothendieck.CuspidalExtension
