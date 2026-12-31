import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.CentralLiftInfiniteIndex
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fr_basis {H : Type} [Group H] [TopologicalSpace H]
    [FiniteDimensional (ZMod p) (locallyConstantHomsZMod p H)] :
    ∃ (r : ℕ) (a : Fin r → H), (∀ ξ : Fin r → ZMod p, ∃ l ∈ locallyConstantHomsZMod p H, ∀ i, l (a i) = ξ i) ∧
      ∀ l ∈ locallyConstantHomsZMod p H, (∀ i, l (a i) = 0) → l = 0 := by
  classical
  let V := locallyConstantHomsZMod p H
  let ev : H → Module.Dual (ZMod p) V := fun x =>
    { toFun := fun v => (v : H → ZMod p) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hspan : Submodule.span (ZMod p) (Set.range ev) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨v, hv⟩ := (Module.evalEquiv (ZMod p) V).surjective φ
    apply hφ0
    have hv0 : v = 0 := by
      apply Subtype.ext
      funext x
      have h0 : φ (ev x) = 0 := LinearMap.mem_ker.1 (hφ (Submodule.subset_span ⟨x, rfl⟩))
      rw [← hv] at h0
      exact h0
    rw [← hv, hv0, map_zero]
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent (ZMod p) (Set.range ev)
  rw [hspan] at hbspan
  let B := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
  have : Finite b := Module.Finite.finite_basis B
  let r := Nat.card b
  let e : b ≃ Fin r := Finite.equivFin b
  have hb' : ∀ i : Fin r, ∃ x, ev x = (e.symm i : Module.Dual (ZMod p) V) := fun i => hbS (e.symm i).2
  choose a ha using hb'
  have hinj : ∀ l ∈ locallyConstantHomsZMod p H, (∀ i, l (a i) = 0) → l = 0 := by
    intro l hl h0
    have hall : ∀ φ : Module.Dual (ZMod p) V, φ ⟨l, hl⟩ = 0 := by
      intro φ
      have hφ : φ ∈ Submodule.span (ZMod p) b := by rw [hbspan]; trivial
      induction hφ using Submodule.span_induction with
      | mem x hx =>
        have hx' : ev (a (e ⟨x, hx⟩)) = x := by rw [ha, Equiv.symm_apply_apply]
        rw [← hx']
        exact h0 _
      | zero => rfl
      | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
    have := (Module.forall_dual_apply_eq_zero_iff (ZMod p) (⟨l, hl⟩ : V)).1 hall
    exact congrArg Subtype.val this
  let Ev : V →ₗ[ZMod p] (Fin r → ZMod p) :=
    { toFun := fun v i => (v : H → ZMod p) (a i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hEvi : Function.Injective Ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    exact hinj v.1 v.2 (fun i => congrFun hv i)
  have hrank : Module.finrank (ZMod p) V = Module.finrank (ZMod p) (Fin r → ZMod p) := by
    rw [Module.finrank_fin_fun, ← Subspace.dual_finrank_eq, Module.finrank_eq_nat_card_basis B]
  have hEvs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hEvi
  refine ⟨r, a, fun ξ => ?_, hinj⟩
  obtain ⟨v, hv⟩ := hEvs ξ
  exact ⟨v.1, v.2, fun i => congrFun hv i⟩

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]

theorem fr_gen (hP : ProP p H) {r : ℕ} (a : Fin r → H)
    (hinj : ∀ l ∈ locallyConstantHomsZMod p H, (∀ i, l (a i) = 0) → l = 0) {P : Type} [Group P] (t1 t2 : H →* P)
    (h1 : IsLocallyConstant t1) (h2 : IsLocallyConstant t2) (ha : ∀ i, t1 (a i) = t2 (a i)) :
    t1 = t2 := by
  classical
  let E : Subgroup H := MonoidHom.eqLocus t1 t2
  have hE : IsClosed (E : Set H) := by
    rw [← isOpen_compl_iff]
    exact (h1.prodMk h2) {q : P × P | q.1 ≠ q.2}
  by_contra hne
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hne
  obtain ⟨m, hm, ⟨x, hx⟩, hmE⟩ := frattini_exists_hom_zmod_vanishing_on_closed_proper p hP E hE (y := y) hy
  exact hx (by rw [hinj m hm (fun i => hmE _ (ha i))]; rfl)

theorem pow_val_add_of_pow_eq_one₂ {P : Type} [Group P] {z : P} (hzp : z ^ p = 1) (u v : ZMod p) :
    z ^ (u + v).val = z ^ u.val * z ^ v.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (u.val + v.val) p]
  rw [pow_add, pow_mul, hzp, one_pow, mul_one]

theorem pow_val_intCast_of_pow_eq_one {P : Type} [Group P] {z : P} (hzp : z ^ p = 1) (k : ℤ) :
    z ^ (k : ZMod p).val = z ^ k := by
  rw [← zpow_natCast, ZMod.val_intCast]
  conv_rhs => rw [← Int.emod_add_ediv_mul k p]
  rw [zpow_add, zpow_mul', zpow_natCast, hzp, one_zpow, mul_one]

theorem fr_core {r : ℕ} (a : Fin r → H)
    (hsurj : ∀ ξ : Fin r → ZMod p, ∃ l ∈ locallyConstantHomsZMod p H, ∀ i, l (a i) = ξ i)
    (hlift : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ z : P, (∀ q : P, q * z = z * q) →
      z ^ p = 1 → ∀ (_ : (Subgroup.zpowers z).Normal) (tb : H →* P ⧸ Subgroup.zpowers z),
      IsLocallyConstant tb →
      ∃ t : H →* P, IsLocallyConstant t ∧ ∀ x, ((t x : P) : P ⧸ Subgroup.zpowers z) = tb x) :
    ∀ (n : ℕ) (P : Type) [Group P] [Finite P], Nat.card P ≤ n → IsPGroup p P →
      ∀ α : Fin r → P, ∃ t : H →* P, IsLocallyConstant t ∧ ∀ i, t (a i) = α i := by
  classical
  intro n
  induction n with
  | zero =>
    intro P _ _ hc
    have : 0 < Nat.card P := Nat.card_pos
    omega
  | succ n ih =>
    intro P _ _ hc hPp α
    by_cases hnt : Nontrivial P
    · have hZ := hPp.center_nontrivial
      have hZp : IsPGroup p (Subgroup.center P) := hPp.to_subgroup _
      obtain ⟨k, hk0, hk⟩ := hZp.nontrivial_iff_card.1 hZ
      have hdvd : p ∣ Nat.card (Subgroup.center P) := by rw [hk]; exact dvd_pow_self p hk0.ne'
      obtain ⟨g0, hg0⟩ := exists_prime_orderOf_dvd_card' p hdvd
      let z : P := g0
      have hzo : orderOf z = p := by
        rw [← hg0]; exact orderOf_injective (Subgroup.center P).subtype Subtype.val_injective g0
      have hzp : z ^ p = 1 := by rw [← hzo]; exact pow_orderOf_eq_one z
      have hz : ∀ q : P, q * z = z * q := fun q => (Subgroup.mem_center_iff.1 g0.2 q)
      have hn : (Subgroup.zpowers z).Normal := zpowers_normal_of_central z hz
      have hcq : Nat.card (P ⧸ Subgroup.zpowers z) ≤ n := by
        have e := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers z)
        rw [Nat.card_zpowers, hzo] at e
        have hp2 := (Fact.out : p.Prime).two_le
        have : 0 < Nat.card (P ⧸ Subgroup.zpowers z) := Nat.card_pos
        nlinarith
      obtain ⟨tb, htb, htba⟩ := ih (P ⧸ Subgroup.zpowers z) hcq (hPp.to_quotient _)
        (fun i => (α i : P ⧸ Subgroup.zpowers z))
      obtain ⟨t0, ht0, ht0b⟩ := hlift P hPp z hz hzp hn tb htb
      have hk : ∀ i, ∃ k : ℤ, z ^ k = (t0 (a i))⁻¹ * α i := by
        intro i
        have e : ((t0 (a i) : P) : P ⧸ Subgroup.zpowers z) = (α i : P ⧸ Subgroup.zpowers z) := by
          rw [ht0b, htba]
        exact Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 e)
      choose kk hkk using hk
      obtain ⟨χ, hχ, hχa⟩ := hsurj (fun i => (kk i : ZMod p))
      have hχ1 : χ 1 = 0 := contHomZMod_map_one p ⟨χ, hχ⟩
      let t : H →* P :=
        { toFun := fun x => t0 x * z ^ (χ x).val
          map_one' := by simp [hχ1]
          map_mul' := fun x w => by
            rw [hχ.2 x w, pow_val_add_of_pow_eq_one₂ p hzp, map_mul]
            have hc : Commute (t0 w) (z ^ (χ x).val) := Commute.pow_right (hz (t0 w)) _
            calc t0 x * t0 w * (z ^ (χ x).val * z ^ (χ w).val)
                = t0 x * (t0 w * z ^ (χ x).val) * z ^ (χ w).val := by group
              _ = t0 x * (z ^ (χ x).val * t0 w) * z ^ (χ w).val := by rw [hc.eq]
              _ = t0 x * z ^ (χ x).val * (t0 w * z ^ (χ w).val) := by group }
      refine ⟨t, ?_, fun i => ?_⟩
      · exact (ht0.prodMk hχ.1).comp (fun q : P × ZMod p => q.1 * z ^ q.2.val)
      · show t0 (a i) * z ^ (χ (a i)).val = α i
        rw [hχa i, pow_val_intCast_of_pow_eq_one p hzp, hkk i, mul_inv_cancel_left]
    · have : Subsingleton P := not_nontrivial_iff_subsingleton.1 hnt
      exact ⟨1, IsLocallyConstant.const 1, fun i => Subsingleton.elim _ _⟩
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
