import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.ConditionalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.InertiaOnRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.Cocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.ActionOnPlaces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {C : Set (ValuationSubring M)} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  {k : ProPGrothendieck.Ge M →* Q}
theorem root_of_unit_fixed_by_nu (G : IsProPCurveGroup p C k) {y : X.Ω} {m : ℕ} (h : ∀ u ∈ MaxProPUnramifiedKernel M C p, u.1 (y ^ p ^ m) = y ^ p ^ m)
    (o : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → V.comap (algebraMap M X.Ω) ∉ C → V.valuation (y ^ p ^ m) = 1) : ∀ u ∈ MaxProPUnramifiedKernel M C p, u.1 y = y := by
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  have q : IsStableUnramifiedProPQuotient M C p k := ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M C p⟩
  obtain ⟨_, -, -⟩ := compact_totallyDisconnected_proP_of_qt M q
  obtain ⟨N, n, a, ⟨e, b⟩, c⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M q _ (k.isOpenMap_of_sigmaCompact G.2.2.1 G.2.1 _ ((isOpen_stabilizer_algEquiv M (y ^ p ^ m)).preimage continuous_subtype_val)) ⟨1, rfl, map_one k⟩
  have f : ∀ u, k u ∈ N → u.1 (y ^ p ^ m) = y ^ p ^ m := fun u hu => by
    obtain ⟨w, w1, w2⟩ := c hu
    exact (w.1.symm_apply_eq.1 (h (w⁻¹ * u) (G.2.2.2.le (by rw [MonoidHom.mem_ker, map_mul, map_inv, w2, inv_mul_cancel])))).trans w1
  let H := N.comap k ⊓ (MulAction.stabilizer (X.Ω ≃ₐ[M] X.Ω) y).comap (Ge M).subtype
  have ho : IsOpen (H : Set (Ge M)) := (a.preimage G.2.1).inter ((isOpen_stabilizer_algEquiv M y).preimage continuous_subtype_val)
  have := H.quotient_finite_of_isOpen ho
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  refine fun u hu => (H.normalCore_le (Subgroup.mem_sInf.1 hu H.normalCore ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen ho)),
    IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun x => ⟨e + m, ?_⟩), fun V v l s i g => ?_⟩)).2
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul]
    intro g
    have q : g * x ^ p ^ e * g⁻¹ ∈ N.comap k := (n.comap k).conj_mem _ (by rw [Subgroup.mem_comap, map_pow, ← b]; exact N.pow_index_mem _) g
    obtain ⟨c, c1, c2⟩ := exists_rootOfUnity_mul_of_map_pow_eq _ (f _ q)
    rw [← conj_pow]
    exact ⟨pow_mem q _, (pow_apply_of_eigenvector_const_mul _ c2 _).trans (by simp [c1])⟩
  · have v' := Pl_Qb_iff_Pl_padic.2 (Pl_smul_valuationSubring (Pl_Qb_iff_Pl_padic.1 v) (restrictScalarsAut₂ g))
    have l' : (restrictScalarsAut₂ g • V).comap (algebraMap M X.Ω) ∉ C := by
      convert l using 2
      ext z
      exact (iff_of_eq (congrArg (· ∈ _) (g.1.commutes z).symm)).trans (apply_mem_smul_valuationSubring_iff (s := restrictScalarsAut₂ g))
    have i' : FinitelyGeneratedFields.In _ (g * s * g⁻¹).1 := inertia_smul_of_intertwines (restrictScalarsAut₂ g) (fun x => congrArg (fun z => g.1 (s.1 z)) (g.1.symm_apply_apply x)) i
    have j : g * s * g⁻¹ ∈ MaxProPUnramifiedKernel M C p := Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 _ v' l' _ i'
    exact ⟨show k _ ∈ N from (G.2.2.2.ge j : k _ = 1) ▸ N.one_mem, inertia_fixes_root_of_valuation_eq_one v' i' (h _ j) (o _ v' l')⟩
theorem exists_curve_model_baseChange (rp : ExistsUnramifiedContinuousMap) (hp : p ≠ 2) (G : IsProPCurveGroup p C k) : ∃ A : Cu X Q, A.IsProPGroupOfCurve₂ ∧ (∀ u, restrictScalarsAut₂ u ∈ A.J ∧ A.π (restrictScalarsAut₂ u) = k u) ∧ (∀ s ∈ A.J, ∃ u : ProPGrothendieck.Ge M, restrictScalarsAut₂ u = s) ∧
    (∀ (s : X.Au) κ, A.IsCompatibleAutomorphismPair s κ → CarriesHomTo s k (κ ∘ k)) ∧ (HasNonconstantProPUnit p M C → ∃ u, A.IsUnitFunction ⊥ u) ∧ (MaxProPUnramifiedKernel M C p ≠ MaxProPUnramifiedKernel M ∅ p → ∃ V, A.IsCuspPlace V) := by
  obtain ⟨-, -, t, B, π, mp, id'⟩ := rp p X hp _ _ Q k G
  have fx : ∀ u : Ge M, restrictScalarsAut₂ u ∈ X.PointwiseFixingSubgroup M := fun u => mem_Fx_iff_forall_apply_eq.2 fun z hz => u.1.commutes ⟨z, hz⟩
  have pk : ∀ u, π (restrictScalarsAut₂ u) = k u := fun u => by
    obtain ⟨u', a, b⟩ := id' _ (fx u)
    rw [← b, show u' = u from Subtype.ext (AlgEquiv.ext fun z => (a z).symm)]
  have on : ∀ s ∈ X.PointwiseFixingSubgroup M, ∃ u : ProPGrothendieck.Ge M, restrictScalarsAut₂ u = s := fun s m => (id' s m).imp fun u a => AlgEquiv.ext fun z => (a.1 z).symm
  refine ⟨⟨t, B, _, π, mp⟩, ⟨_, _, k, G, rfl, id'⟩, fun u => ⟨fx u, pk u⟩, on, fun s κ ga u => ?_, fun ⟨u, tr, f, un⟩ => ⟨u, tr, fun s m => ?_, fun V v => or_iff_not_imp_right.2 fun n => ⟨v, ?_⟩⟩,
    fun n => by_contra fun c => n (le_antisymm (sInf_le_sInf fun U hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun V v _ => hU.2.2.2 V v id⟩)
      (sInf_le_sInf fun U hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun V v _ s i => Subgroup.mem_sInf.1 (G.2.2.2.le (by_contra fun e => c ⟨V, Pl_Qb_iff_Pl_padic.1 v, _, fx s,
        smul_valuationSubring_eq_iff₂.2 fun z => ((SurfaceActionLimitTower.GeometricIsomorphismCriterion.inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) _).1 i z).symm, fun o => e ((pk s).symm.trans o)⟩)) U hU⟩))⟩
  · obtain ⟨v, e⟩ := on _ (ga.2 _ (fx u)).2.1
    refine ⟨v, fun z => s.symm_apply_eq.1 (AlgEquiv.congr_fun e z).symm, ?_⟩
    have := (ga.2 _ (fx v)).2.2
    rw [show s * restrictScalarsAut₂ v * s⁻¹ = restrictScalarsAut₂ u by rw [e]; group] at this
    exact (congrArg κ (pk v)).symm.trans (this.symm.trans (pk u))
  · obtain ⟨w, rfl⟩ := on s m.1
    exact f w (G.2.2.2.le ((pk w).symm.trans m.2))
  obtain ⟨r, κ, rt, km, co, k0, -⟩ := exists_kummer_cocycle (u := u) fun e => tr (e ▸ isAlgebraic_zero)
  obtain ⟨g, g1, g2, g3, g4⟩ : ∃ g : X.Au, g u = u ∧ (∀ c, g (X.c c) = X.c c) ∧ g • V = V ∧ g (r 1) ≠ r 1 := by
    rcases lt_or_gt_of_ne n with l | l
    · exact exists_inertia_moves_root_at_zero tr v l (rt 1)
    · obtain ⟨g, a, b, c, d⟩ := exists_inertia_moves_root_at_zero (x := u⁻¹) (r := (r 1)⁻¹) (fun a => tr (IsAlgebraic.inv_iff.1 a)) v (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l) (by rw [inv_pow, rt])
      exact ⟨g, inv_injective ((map_inv₀ g _).symm.trans a), b, c, fun e => d (by rw [map_inv₀, e])⟩
  have := isAlgebraic_adjoin_transcendental tr
  have := compactSpace_Ge (Qb p)⟮u⟯
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut (X := X) (Qb p)⟮u⟯ .refl
  obtain ⟨γ, hγ⟩ := exists_galois_adjoin_of_fixes_constants g g1 g2
  obtain rfl : ι γ = g := AlgEquiv.ext fun z => (hι γ z).trans (hγ z)
  obtain ⟨m, m0, hm⟩ := fz_near (P := fun a => ι a ∈ X.PointwiseFixingSubgroup M) (tι (gm_mem_of_rc mp.rc)) γ
  rw [map_pow] at hm
  have x1 : X.χ (ι γ) = 1 := (congrArg AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicCyclotomicChar (res_eq_one_iff_fixes_Cs.2 (mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, e⟩ => e ▸ g2 a))).trans (map_one _)
  have pw : ∀ j : ℕ, κ (ι γ ^ j) = j * κ (ι γ) := fun j => by
    induction j with
    | zero => simpa using k0 1 fun _ => rfl
    | succ j ih => rw [pow_succ', co _ _ g1 (pow_mem (show ι γ ∈ MulAction.stabilizer X.Au u from g1) j :), ih, x1]; push_cast; ring
  refine ⟨_, hm, pow_mem (MulAction.mem_stabilizer_iff.2 g3) m, fun e => g4 ?_⟩
  obtain ⟨w, hw⟩ := on _ hm
  have z := k0 (restrictScalarsAut₂ w) fun j => root_of_unit_fixed_by_nu G (m := j) (by rwa [rt]) (by rwa [rt]) w (G.2.2.2.le ((pk w).symm.trans (hw ▸ e)))
  rw [hw, pw, mul_eq_zero, Nat.cast_eq_zero, or_iff_right m0] at z
  rw [km _ g1, z, rootOfUnityPadicPow_zero, map_one, one_mul]
theorem exists_algEquiv_carrying_over_closure (rp : ExistsUnramifiedContinuousMap) (hp : p ≠ 2) (G : IsProPCurveGroup p C k) {L : IntermediateField (Qb p) X.Ω} {D : Set (ValuationSubring L)} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] {g : ProPGrothendieck.Ge L →* P} (G₀ : IsProPCurveGroup p D g) {φ : P →* Q} {N : Subgroup (MulAut P × MulAut Q)} (hy : OneOfThreeCases (HasNonconstantProPUnit p M C) (MaxProPUnramifiedKernel M C p ≠ MaxProPUnramifiedKernel M ∅ p)) (c : Continuous φ)
    (na : ∃ a b, φ (a * b) ≠ φ (b * a)) (hN : ∀ n ∈ N, Continuous n.1 ∧ Continuous n.2 ∧ ∀ u, φ (n.1 u) = n.2 (φ u)) (ri : MulAut.conj.range.relIndex (N.map (MonoidHom.snd _ _)) = 0)
    (H : ∀ U : OpenSubgroup Q, HoldsNearIdentity₃ X fun s => ∀ (κ : MulAut P) (κ' : MulAut Q), CarriesHomTo s g (κ ∘ g) → CarriesHomTo s k (κ' ∘ k) →
      ∀ n ∈ N, ∃ q ∈ U, (κ * n.1 * κ⁻¹, MulAut.conj q * (κ' * n.2 * κ'⁻¹)) ∈ N) : ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, CarriesHomTo θ (φ ∘ g) k := by
  obtain ⟨_, _, -⟩ := rp p X hp _ _ Q k G
  obtain ⟨A, tg, pk, on, ca, ut, cs⟩ := exists_curve_model_baseChange rp hp G
  obtain ⟨A₀, tg₀, pk₀, -, ca₀, -⟩ := exists_curve_model_baseChange rp hp G₀
  let A₁ : Cu X Q := ⟨A₀.t, A₀.B, A₀.J, φ ∘ A₀.π, A₀.mp.rc, A₀.mp.ft, A₀.mp.ne, fun s a s' b => (congrArg φ (A₀.mp.mul s a s' b)).trans (map_mul φ _ _),
    fun U => A₀.mp.con (U.comap φ c), fun V v s a b => (congrArg φ (A₀.mp.ur V v s a b)).trans (map_one φ)⟩
  have n1 : A₁.CurveMapAuxCondition := by
    obtain ⟨a, b, e⟩ := na
    obtain ⟨a, rfl⟩ := G₀.2.2.1 a
    obtain ⟨b, rfl⟩ := G₀.2.2.1 b
    refine ⟨_, (pk₀ a).1, _, (pk₀ b).1, ?_⟩
    change φ (A₀.π _) * φ (A₀.π _) ≠ φ (A₀.π _) * φ (A₀.π _)
    rwa [(pk₀ a).2, (pk₀ b).2, ← map_mul φ, ← map_mul φ]
  have pa : A.IsIntertwinedPairGroup A₀ φ N := ⟨c, hN, fun U => (H U).imp fun S a => ⟨a.1, fun s m κ κ' x y => a.2 s m κ κ' (ca₀ s κ x) (ca s κ' y)⟩⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, A₁.Im A θ := by
    rcases hy with ⟨n, o⟩ | ⟨n, o⟩ | n
    · exact n p X hp Q A P A₀ A₁ φ tg tg₀ ⟨rfl, rfl, rfl, rfl⟩ c n1 (ut o) N pa ri
    · exact n p X hp Q A P A₀ A₁ φ tg tg₀ ⟨rfl, rfl, rfl, rfl⟩ c n1 (cs o) N pa ri
    · exact n p X hp Q A P A₀ A₁ φ tg tg₀ ⟨rfl, rfl, rfl, rfl⟩ c n1 trivial N pa ri
  refine ⟨θ, fun u => ?_⟩
  obtain ⟨s, m, a, b⟩ := hθ _ (pk₀ u).1
  obtain ⟨v, rfl⟩ := on s m
  exact ⟨v, a, (pk v).2.symm.trans (b.trans (congrArg φ (pk₀ u).2))⟩
end ProPGrothendieck.HyperbolicCurves
