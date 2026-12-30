import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.LeadingTerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.ScaledTestFunction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical
theorem exists_symmetric_equivariant_locallyConstant (hT : FreeActionEquivariantMap) {F : Type} [Group F] [TopologicalSpace F] [Pf F] (tf : ∀ (x : F) (k : ℕ), 0 < k → x ^ k = 1 → x = 1) (j : ℕ) (U : OpenSubgroup F) :
    ∃ (Y : Type) (_ : Fintype Y) (θ : (Fin (j + 1) → F) → Y) (r : Y → F), IsLocallyConstant θ ∧ (∀ t (π : Equiv.Perm (Fin (j + 1))), θ (t ∘ π) = θ t) ∧
      ∀ (x : F) t, ∃ u ∈ U, r (θ (x • t)) = x * r (θ t) * u := by
  let : TopologicalSpace (Equiv.Perm (Fin (j + 1))) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin (j + 1))) := ⟨rfl⟩
  have : IsTopologicalGroup (Equiv.Perm (Fin (j + 1))) := {}
  have : Pf (F × Equiv.Perm (Fin (j + 1))) := {}
  let ac : MulAction (F × Equiv.Perm (Fin (j + 1))) (Fin (j + 1) → F) :=
    { smul := fun x t i => x.1 * t (x.2⁻¹ i)
      one_smul := fun t => funext fun i => one_mul _
      mul_smul := fun x y t => funext fun i => mul_assoc _ _ _ }
  have ap (x : F × Equiv.Perm (Fin (j + 1))) (t : Fin (j + 1) → F) (i) : (x • t) i = x.1 * t (x.2⁻¹ i) := rfl
  have : ContinuousSMul (F × Equiv.Perm (Fin (j + 1))) (Fin (j + 1) → F) := ⟨continuous_pi fun i => by
    simp only [ap]
    refine (continuous_fst.comp continuous_fst).mul ?_
    have : Continuous fun z : Equiv.Perm (Fin (j + 1)) × (Fin (j + 1) → F) => z.2 (z.1⁻¹ i) :=
      continuous_prod_of_discrete_left.2 fun π => continuous_apply (π⁻¹ i)
    exact this.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
  let U' : OpenSubgroup (F × Equiv.Perm (Fin (j + 1))) := U.comap (MonoidHom.fst _ _) continuous_fst
  obtain ⟨θ, h1, h2⟩ := hT (F × Equiv.Perm (Fin (j + 1))) (Fin (j + 1) → F) U' fun t => ⟨1, fun x hx => by
    rw [one_smul] at hx
    have h := congrFun ((MulAction.stabilizer _ t).pow_mem hx (orderOf x.2)) 0
    rw [ap, Prod.pow_snd, pow_orderOf_eq_one, Prod.pow_fst] at h
    have : x.1 = 1 := tf _ _ (orderOf_pos _) (by simpa using h)
    change x.1 ∈ U
    rw [this]; exact U.one_mem⟩
  have := Subgroup.quotient_finite_of_isOpen _ U'.isOpen
  refine ⟨_, Fintype.ofFinite _, θ, fun y => y.out.1, h1, fun t π => ?_, fun x t => ?_⟩
  · have : t ∘ π = ((1 : F), π⁻¹) • t := funext fun i => by rw [ap]; simp
    rw [this, h2]
    induction θ t using QuotientGroup.induction_on with
    | H y =>
      refine QuotientGroup.eq.2 ?_
      change _ ∈ U
      simp
  · have : x • t = (x, (1 : Equiv.Perm (Fin (j + 1)))) • t := funext fun i => by rw [ap]; simp
    rw [this, h2]
    generalize θ t = y
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U'.toSubgroup ((x, (1 : Equiv.Perm (Fin (j + 1)))) * y.out)
    refine ⟨u.1.1, u.2, ?_⟩
    have e : (x, (1 : Equiv.Perm (Fin (j + 1)))) • y = QuotientGroup.mk ((x, (1 : Equiv.Perm (Fin (j + 1)))) * y.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' y]
      rfl
    rw [e]; exact congrArg Prod.fst hu
theorem exists_openSubgroup_fixing_locallyConstant {F X R : Type} [Group F] [TopologicalSpace F] [Pf F] [TopologicalSpace X] [CompactSpace X] [MulAction F X] [ContinuousSMul F X]
    (φ : LocallyConstant X R) : ∃ U : OpenSubgroup F, ∀ u ∈ U, ∀ t, φ (u • t) = φ t := by
  have h : IsLocallyConstant fun z : F × X => (φ (z.1 • z.2), φ z.2) :=
    (φ.2.comp_continuous continuous_smul).prodMk (φ.2.comp_continuous continuous_snd)
  have hc := isClosedMap_fst_of_compactSpace _ (h {w | w.1 = w.2}).isClosed_compl
  refine ⟨⟨⟨⟨⟨{u | ∀ t, φ (u • t) = φ t}, fun ha hb t => by rw [mul_smul, ha, hb]⟩, fun t => by rw [one_smul]⟩,
    fun {u} hu t => by rw [← hu, smul_inv_smul]⟩, ?_⟩, fun u hu => hu⟩
  convert hc.isOpen_compl using 1
  ext u
  simp
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)
omit [Pf P] [Pf F] in
theorem filtration_pr_inv (j k φ) (f : P) (hf : f ∈ Λ.H j) : Λ.pr j f⁻¹ k φ = - Λ.pr j f k φ := by
  have h1 := Λ.mul j k φ 1 (one_mem _) 1 (one_mem _)
  have h2 := Λ.mul j k φ _ (inv_mem hf) _ hf
  rw [mul_one] at h1
  rw [inv_mul_cancel] at h2
  linear_combination - h1 - h2
theorem filtration_pr_conj (j k) (φ ψ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) (q f : P) (hf : f ∈ Λ.H j) (h : ∀ t, ψ t = φ (A.φ q • t)) :
    Λ.pr j (q * f * q⁻¹) k φ = Λ.pr j f k ψ :=
  (Λ.en _ _ _ (En_conj₂ A q) j f hf).2 k φ ψ fun t => by rw [one_pow, map_one, one_mul, h]; rfl
theorem key_mem_of_invariant_proj_eq_zero (hT : FreeActionEquivariantMap) (tf : ∀ (x : F) (k : ℕ), 0 < k → x ^ k = 1 → x = 1) (h1 : Λ.J1) (j : ℕ) (W : Subgroup P) (cl : IsClosed (W : Set P))
    (le : W ≤ Λ.H (j + 1)) (ge : Λ.H (j + 2) ≤ W) (cm : ∀ q, ∀ f ∈ Λ.H (j + 1), f * q * f⁻¹ * q⁻¹ ∈ W) (f : P) (hf : f ∈ Λ.H (j + 1))
    (kl : ∀ k (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))), (∀ (s : F) t, φ (s • t) = φ t) → Λ.pr (j + 1) f k φ = 0) : f ∈ W := by
  let C : OpenSubgroup F → Set P := fun U => W ∩ ⋂ (k) (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) (_ : ∀ u ∈ U, ∀ t, φ (u • t) = φ t),
    {s | Λ.pr (j + 1) s k φ = Λ.pr (j + 1) f k φ}
  have Cc (U) : IsClosed (C U) := cl.inter (isClosed_iInter fun k => isClosed_iInter fun φ => isClosed_iInter fun _ => (Λ.lc _ k φ).isClosed_fiber _)
  have hm := Λ.ms _ f hf
  have hp : KillsShuffles (Λ.pr (j + 1) f) := (h1 j _ hm).2 ⟨f, hf, rfl⟩
  have Cn (U) : (C U).Nonempty := by
    obtain ⟨Y, _, θ, r, t1, t2, t3⟩ := exists_symmetric_equivariant_locallyConstant hT tf j U
    let e (y : Y) {k : ℕ} (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) :=
      ⟨fun t => if θ t = y then φ t else 0, (t1.prodMk φ.2).comp fun w => if w.1 = y then w.2 else 0⟩
    have ee (y k φ t) : e y (k := k) φ t = if θ t = y then φ t else 0 := rfl
    let T (x : F) {k : ℕ} (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) := φ.comap ⟨(x • ·), continuous_const_smul x⟩
    have a (y : Y) : ∃ s ∈ W, ∀ k φ, Λ.pr (j + 1) s k φ = Λ.pr (j + 1) f k (e y φ) - Λ.pr (j + 1) f k (e y (T (r y)⁻¹ φ)) := by
      obtain ⟨f', hf', he⟩ := (h1 j (fun k φ => Λ.pr (j + 1) f k (e y φ)) ⟨fun k φ ψ => by
        refine Eq.trans (congrArg _ ?_) (hm.1 k _ _)
        ext t
        simp only [ee, LocallyConstant.add_apply]
        split_ifs <;> simp, fun k k' τ φ ψ h => hm.2 k k' τ _ _ fun t => by
          simp only [ee, h]
          split_ifs <;> simp⟩).1 fun a h0 h1 k φ ψ h => hp a h0 h1 k (e y φ) _ fun t => by
            simp only [ee, t2, h]
            split_ifs <;> simp
      obtain ⟨q, hq⟩ := A.onto (r y)⁻¹
      refine ⟨_, cm q f' hf', fun k φ => ?_⟩
      rw [mul_assoc f', mul_assoc f', Λ.mul _ _ _ _ hf' _ ((Λ.no _).conj_mem _ (inv_mem hf') q),
        filtration_pr_conj Λ _ _ φ (T (r y)⁻¹ φ) q _ (inv_mem hf') fun t => by rw [hq]; rfl, filtration_pr_inv Λ _ _ _ _ hf', he, sub_eq_add_neg]
    have b (I : Finset Y) : ∃ s ∈ W, ∀ k φ, Λ.pr (j + 1) s k φ = ∑ y ∈ I, (Λ.pr (j + 1) f k (e y φ) - Λ.pr (j + 1) f k (e y (T (r y)⁻¹ φ))) := by
      induction I using Finset.induction_on with
      | empty => exact ⟨1, one_mem _, (Λ.ker _ _ (one_mem _)).1 (one_mem _)⟩
      | insert y I hy ih =>
        obtain ⟨s, hs, h⟩ := a y
        obtain ⟨s', hs', h'⟩ := ih
        exact ⟨s * s', mul_mem hs hs', fun k φ => by rw [Finset.sum_insert hy, Λ.mul _ _ _ _ (le hs) _ (le hs'), h, h']⟩
    obtain ⟨s, hs, h⟩ := b Finset.univ
    refine ⟨s, hs, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro k φ hφ
    have sm (ψ : Y → LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) (t) : (∑ y, e y (ψ y)) t = ψ (θ t) t := by
      have : (∑ y, e y (ψ y)) t = ∑ y, e y (ψ y) t := map_sum (LocallyConstant.evalRingHom t) _ _
      simp [this, ee]
    rw [h, Finset.sum_sub_distrib, ← Mz_map_sum hm, ← Mz_map_sum hm, kl k (∑ y, e y (T (r y)⁻¹ φ)), sub_zero]
    · congr 1; ext t; exact sm (fun _ => φ) t
    · intro x t
      rw [sm, sm]
      obtain ⟨u, hu, h⟩ := t3 x t
      change φ ((r (θ (x • t)))⁻¹ • x • t) = φ ((r (θ t))⁻¹ • t)
      rw [h, ← hφ u hu, smul_smul, smul_smul]
      congr 2; group
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C (fun U V => by
    refine ⟨U ⊓ V, fun s hs => ⟨hs.1, ?_⟩, fun s hs => ⟨hs.1, ?_⟩⟩ <;>
    · have := hs.2
      simp only [Set.mem_iInter] at this ⊢
      exact fun k φ h => this k φ fun u hu => h u (by simp only [OpenSubgroup.mem_inf] at hu; tauto)) Cn (fun U => (Cc U).isCompact) Cc
  rw [Set.mem_iInter] at hs
  have hW : s ∈ W := (hs ⊤).1
  have : s⁻¹ * f ∈ Λ.H (j + 2) := (Λ.ker _ _ (mul_mem (inv_mem (le hW)) hf)).2 fun k φ => by
    obtain ⟨U, hU⟩ := exists_openSubgroup_fixing_locallyConstant (F := F) φ
    have := (hs U).2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
    rw [Λ.mul _ _ _ _ (inv_mem (le hW)) _ hf, filtration_pr_inv Λ _ _ _ _ (le hW), this k φ hU, neg_add_cancel]
  simpa using mul_mem hW (ge this)
end ProPGrothendieck.CuspidalExtension
