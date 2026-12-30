import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.InvariantVector

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cosetIndicator_one_inv_mul {Φ : Type} [Group Φ] (V : Subgroup Φ) (y q : Φ) :
    cosetIndicator₂ p V 1 (y⁻¹ * q) = cosetIndicator₂ p V y q := by
  unfold cosetIndicator₂
  have : (((y⁻¹ * q : Φ) : Φ ⧸ V) = ((1 : Φ) : Φ ⧸ V)) ↔ ((q : Φ ⧸ V) = (y : Φ ⧸ V)) := by
    rw [QuotientGroup.eq, QuotientGroup.eq, mul_one, mul_inv_rev, inv_inv]
  by_cases h : (q : Φ ⧸ V) = (y : Φ ⧸ V)
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg fun h' => h (this.1 h')]

theorem cosetIndicator_mul_right {Φ : Type} [Group Φ] (V : Subgroup Φ) (y : Φ) :
    ∀ q : Φ, ∀ v ∈ V, cosetIndicator₂ p V y (q * v) = cosetIndicator₂ p V y q := fun q v hv => by
  unfold cosetIndicator₂
  rw [QuotientGroup.mk_mul_of_mem q hv]

theorem lm_lev (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (Φ : Type) [Group Φ] [TopologicalSpace Φ]
    [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (g : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → G) (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G) (N : Subgroup G) (U : ℕ → Subgroup G) (c : ℕ)
    (hC : Cvr p s x pr) (hT : IsCofinalOpenNormalTower N U) (hB : BB p N c) (j : ℕ) (β : Φ → ℤ_[p])
    (hβ : Inv (N.comap pr) ((U j).comap pr) β) (n : ℕ) (hn : j ≤ n) :
    ∃ L : Φ → (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p],
      (∀ i ≤ n, ∀ y : Φ, ∃ C : Φ → lm_M p ((U i).comap pr) n, IsLocallyConstant C ∧
        (∀ y z : Φ, C (y * z) = C y + y • C z) ∧ ∀ r ∈ N.comap pr, ∀ q : Φ, C r (q : Φ ⧸ (U i).comap pr) =
          PadicInt.toZModPow n (L r fun t : Φ =>
            cosetIndicator₂ p ((U i).comap pr) y (t⁻¹ * q) - cosetIndicator₂ p ((U i).comap pr) 1 (t⁻¹ * q))) ∧
      PadicInt.toZModPow n (((p : ℤ_[p]) ^ c - L (ProPSurfaceGroupDuality.surfaceRelator₄ x) fun _ => 1) *
        cor ⊤ ((U j).comap pr) β (ProPSurfaceGroupDuality.surfaceRelator₄ x)) = 0 := by
  obtain ⟨hN, hNc, -, hU, -⟩ := hT
  have hC' := hC
  obtain ⟨hP, ⟨e, hF⟩, hc, -, -, hk⟩ := hC'
  let V : ℕ → Subgroup Φ := fun i => (U i).comap pr
  have hVn : ∀ i, (V i).Normal := fun i => (hU i).1.comap pr
  have hVo : ∀ i, IsOpen (V i : Set Φ) := fun i => (hU i).2.1.preimage hc
  have hVa : Antitone V := antitone_nat_of_succ_le fun i => Subgroup.comap_mono (hU i).2.2.1
  have hRV : ∀ i, N.comap pr ≤ V i := fun i => Subgroup.comap_mono (hU i).2.2.2
  have hR : (N.comap pr).Normal := hN.comap pr
  have hx : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ N.comap pr := by
    have : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ pr.ker := hk ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 this]
    exact N.one_mem
  have : ∀ i, Finite (Φ ⧸ V i) := fun i => Subgroup.quotient_finite_of_isOpen _ (hVo i)
  choose ψ ψ1 ψ2 ψ3 using fun (i : ℕ) (t : Φ ⧸ V i) =>
    lm_gen p hP x e hF (V i) (hVo i) n t.out (lm_red p (V i) n (cosetIndicator₂ p (V i) 1))
  obtain ⟨L, hL⟩ := finite_family_equivariant_homs p G Φ g s x pr N (U n) c n hC hN hNc (hU n).2.1 (hU n).2.2.2 hB
    (Option (Σ i : Fin (n + 1), Φ ⧸ V i))
    (fun a => match a with | none => V j | some b => V b.1)
    (fun a => match a with
      | none => ⟨hVn j, hVo j, hVa hn⟩
      | some b => ⟨hVn b.1, hVo b.1, hVa (Nat.le_of_lt_succ b.1.2)⟩)
    (fun a => match a with
      | none => fun q => β (q⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * q)
      | some b => fun q => cosetIndicator₂ p (V b.1) b.2.out q - cosetIndicator₂ p (V b.1) 1 q)
    (fun a => match a with | none => conjugateValuesVector p (V j) n β | some b => ψ b.1 b.2)
    (fun a => match a with
      | none => conjugateValuesVector_isLocallyConstant p hR (hVo j) hβ n
      | some b => (ψ1 b.1 b.2).comp_continuous continuous_subtype_val)
    (fun a => match a with
      | none => conjugateValuesVector_mul p hR hβ n
      | some b => fun r hr r' _ => (ψ2 b.1 b.2 r r').trans (by rw [lm_M_triv p _ n r (hRV _ hr)]))
    (fun a => match a with
      | none => conjugateValuesVector_conj p hR hβ n
      | some b => fun y r hr => show ψ b.1 b.2 _ = y • ψ b.1 b.2 r from by
        rw [ψ2, ψ2, mul_smul, lm_M_triv p _ n r (hRV _ hr), d2_inv (ψ2 b.1 b.2)]
        abel)
    (fun a => match a with
      | none => conjugateValuesVector_mk p hR hβ n hx
      | some b => fun q => show ψ b.1 b.2 _ (q : Φ ⧸ V b.1) = _ from by
        rw [ψ3, map_sub, ← cosetIndicator_one_inv_mul, ← lm_red_mk p n (cosetIndicator_mul_right p (V b.1) 1), ← lm_red_mk p n (cosetIndicator_mul_right p (V b.1) 1)]
        rfl)
  refine ⟨L, fun i hi y => ?_, ?_⟩
  · obtain ⟨T, t1, t2, t3⟩ := hL (some ⟨⟨i, Nat.lt_succ_of_le hi⟩, (y : Φ ⧸ V i)⟩)
    change Φ → lm_M p (V i) n at T
    refine ⟨fun z => p ^ c • ψ i (y : Φ ⧸ V i) z - T z, (ψ1 i _).comp₂ t1 fun a b => p ^ c • a - b,
      fun z z' => ?_, fun r hr q => (t3 r hr q).trans ?_⟩
    · have t2' : T (z * z') = T z + z • T z' := t2 z z'
      beta_reduce
      rw [ψ2, t2', smul_sub, smul_comm z (p ^ c), smul_add]
      abel
    · have : cosetIndicator₂ p (V i) (y : Φ ⧸ V i).out = cosetIndicator₂ p (V i) y := by
        funext q
        unfold cosetIndicator₂
        rw [QuotientGroup.out_eq']
      exact congrArg (fun f : Φ → ℤ_[p] => PadicInt.toZModPow n (L r fun t : Φ =>
        f (t⁻¹ * q) - cosetIndicator₂ p (V i) 1 (t⁻¹ * q))) this
  · obtain ⟨T, -, t2, t3⟩ := hL none
    exact lm_deg p hR (hVo j) hβ n c x hx (L _) T t2 (t3 _ hx)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
