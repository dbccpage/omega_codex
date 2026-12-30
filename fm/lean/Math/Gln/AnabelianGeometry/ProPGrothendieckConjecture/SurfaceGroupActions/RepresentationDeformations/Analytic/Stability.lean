import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix Topology
section
variable {Q Q' A B : Type} [Group Q] [Group Q'] [AddCommGroup A] [AddCommGroup B]
theorem a2_map (h : A →+ B) (l : List Q) (f : Q → A) : IteratedDifference₂ l (h ∘ f) = h ∘ IteratedDifference₂ l f := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, Function.comp, map_sub]
theorem a2_add (l : List Q) (f h : Q → A) : IteratedDifference₂ l (f + h) = IteratedDifference₂ l f + IteratedDifference₂ l h := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, Pi.add_apply]; abel
theorem a2_pre (κ : Q →* Q') (l : List Q) (f : Q' → A) : IteratedDifference₂ l (f ∘ κ) = IteratedDifference₂ (l.map κ) f ∘ κ := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, Function.comp, List.map_cons, map_mul]
theorem a2_app (l : List Q) (x : Q) (f : Q → A) : IteratedDifference₂ l (fun y => f (x * y) - f y) = IteratedDifference₂ (l ++ [x]) f := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, List.cons_append]
end
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) (O : Subgroup X.Q)
theorem a2_gen (hO : IsOpen (O : Set X.Q)) : ∃ G : Set X.Q, G.Finite ∧ G ⊆ O ∧ ∀ D : Subgroup X.Q, IsClosed (D : Set X.Q) → G ⊆ D → O ≤ D := by
  let Γ := Subgroup.closure (Set.range X.z)
  have dn : Dense (Γ : Set X.Q) := fun y => mem_of_isClosed_of_generators_mem₄ Γ.topologicalClosure Γ.isClosed_topologicalClosure
    (fun i => Γ.le_topologicalClosure (Subgroup.subset_closure ⟨i, rfl⟩)) y
  have : Finite (X.Q ⧸ O) := O.quotient_finite_of_isOpen hO
  have : O.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Group.FG Γ := Group.closure_finite_fg _
  obtain ⟨T, hT, fT⟩ := (Subgroup.fg_iff _).1 ((Group.fg_iff_subgroup_fg _).1 (Subgroup.fg_of_index_ne_zero (O.subgroupOf Γ)))
  refine ⟨Γ.subtype '' T, fT.image _, ?_, fun D cD h y hy => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hT.le (Subgroup.subset_closure ht) :)
  · have : O.subgroupOf Γ ≤ D.subgroupOf Γ := hT ▸ (Subgroup.closure_le _).2 fun t ht => h ⟨t, ht, rfl⟩
    exact closure_minimal (fun x hx => this (x := ⟨x, hx.2⟩) hx.1) cD (dn.open_subset_closure_inter hO hy)
theorem a2_fin (hO : IsOpen (O : Set X.Q)) (c : ℕ) : ∃ S : Set X.Q, S.Finite ∧ ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (W : AddSubgroup A) (f : X.Q → A),
    IsClosed (W : Set A) → Continuous f → (∀ l : List X.Q, l.length = c → (∀ x ∈ l, x ∈ O) → IteratedDifference₂ l f = 0) → (∀ s ∈ S, f s ∈ W) → ∀ y, f y ∈ W := by
  induction c with
  | zero => exact ⟨∅, Set.finite_empty, fun A _ _ _ W f _ _ h _ y => by rw [show f = 0 from h [] rfl (by simp)]; exact W.zero_mem⟩
  | succ c ih =>
    obtain ⟨S, fS, h⟩ := ih
    obtain ⟨G, fG, sG, hG⟩ := a2_gen X O hO
    have : Finite (X.Q ⧸ O) := O.quotient_finite_of_isOpen hO
    refine ⟨S ∪ Set.image2 (· * ·) G S ∪ Set.range fun q : X.Q ⧸ O => q.out⁻¹, (fS.union (fG.image2 _ fS)).union (Set.finite_range _), fun A _ _ _ W f cW cf k m y => ?_⟩
    let D : Subgroup X.Q := ⟨⟨⟨{x | ∀ y, f (x * y) - f y ∈ W}, fun {a b} u v y => by simpa [mul_assoc] using W.add_mem (u (b * y)) (v y)⟩, fun y => by simp⟩,
      fun {a} u y => by simpa using W.neg_mem (u (a⁻¹ * y))⟩
    have cD : IsClosed (D : Set X.Q) := by
      have : (D : Set X.Q) = ⋂ y, (fun x => f (x * y) - f y) ⁻¹' W := Set.ext fun x => by rw [Set.mem_iInter]; rfl
      rw [this]
      exact isClosed_iInter fun y => cW.preimage (by fun_prop)
    have o := hG D cD fun g hg => h A W _ cW (by fun_prop) (fun l a b => by
        rw [a2_app]; exact k _ (by simp [a]) fun x hx => (List.mem_append.1 hx).elim (b x) fun e => List.mem_singleton.1 e ▸ sG hg)
      fun s hs => W.sub_mem (m _ (.inl (.inr ⟨g, hg, s, hs, rfl⟩))) (m _ (.inl (.inl hs)))
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul O y⁻¹
    have := W.add_mem (o u.2 (QuotientGroup.mk y⁻¹ : X.Q ⧸ O).out⁻¹) (m _ (.inr ⟨QuotientGroup.mk y⁻¹, rfl⟩))
    simpa [hu] using this
theorem a2_st (hO : IsOpen (O : Set X.Q)) (c : ℕ) (st : ∀ e, ∀ q ∈ O, X.κ e q ∈ O) : ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsBy ρ φ ∧ LinearIndependent ℚ_[p] φ ∧
    (∀ f, IsKilledByAugmentationPower O c f → ∃ x, f = cb φ x) ∧ ∀ x, IsKilledByAugmentationPower O c (cb φ x) := by
  obtain ⟨S, fS, h⟩ := a2_fin X O hO c
  have := fS.to_subtype
  let P : Submodule ℚ_[p] (X.Q → ℚ_[p]) :=
    { carrier := {f | Continuous f ∧ ∀ l : List X.Q, l.length = c → (∀ x ∈ l, x ∈ O) → IteratedDifference₂ l f = 0}
      add_mem' := fun u v => ⟨u.1.add v.1, fun l a b => by rw [a2_add, u.2 l a b, v.2 l a b, add_zero]⟩
      zero_mem' := ⟨continuous_const, fun l _ _ => a2_map (0 : ℚ_[p] →+ ℚ_[p]) l 0⟩
      smul_mem' := fun r f u => ⟨u.1.const_smul r, fun l a b => by
        have := a2_map (AddMonoidHom.mulLeft r) l f
        rw [u.2 l a b] at this
        exact this.trans (funext fun _ => mul_zero r)⟩ }
  let r : P →ₗ[ℚ_[p]] (S → ℚ_[p]) := LinearMap.funLeft _ _ Subtype.val ∘ₗ P.subtype
  have hr : LinearMap.ker r = ⊥ := LinearMap.ker_eq_bot'.2 fun f e => Subtype.ext (funext fun y =>
    h ℚ_[p] ⊥ f isClosed_singleton f.2.1 f.2.2 (fun s hs => congrFun e ⟨s, hs⟩) y)
  have : FiniteDimensional ℚ_[p] P := Module.Finite.of_injective r (LinearMap.ker_eq_bot.1 hr)
  obtain ⟨s, hs⟩ := r.exists_leftInverse_of_injective hr
  have ck : ∀ e, Continuous (X.κ e) := fun e => X.con.2.2.comp (Continuous.prodMk_right e)
  let a : X.E → P →ₗ[ℚ_[p]] P := fun e => (LinearMap.funLeft _ _ (X.κ e⁻¹)).restrict fun f u => ⟨u.1.comp (ck _), fun l a b => by
    have := a2_pre (X.κ e⁻¹).toMonoidHom l f
    rw [u.2 _ (by simp [a]) fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact st _ _ (b y hy)] at this
    exact this⟩
  have ha : ∀ e f q, (a e f).1 q = f.1 (X.κ e⁻¹ q) := fun _ _ _ => rfl
  let b := Module.finBasis ℚ_[p] P
  let ρ : X.E →* Matrix (Fin _) (Fin _) ℚ_[p] := ⟨⟨fun e => LinearMap.toMatrix b b (a e), by
    rw [show a 1 = .id by ext f q; simp [ha], LinearMap.toMatrix_id]⟩, fun e e' => by
    rw [← LinearMap.toMatrix_comp b b b, ← show a (e * e') = a e ∘ₗ a e' by ext f q; simp [ha]]⟩
  have hρ : ∀ e k i, ρ e k i = b.repr (a e (b i)) k := fun e k i => LinearMap.toMatrix_apply _ _ _ _ _
  have ex : ∀ (f : P) q, f.1 q = ∑ k, b.repr f k * (b k).1 q := fun f q => by
    conv_lhs => rw [← b.sum_repr f]
    simp [-Module.Basis.sum_repr]
  refine ⟨_, ρ, fun i => (b i).1, ⟨continuous_pi fun k => continuous_pi fun i => ?_, fun i => ⟨(b i).2.1, fun e q => ?_⟩⟩,
    b.linearIndependent.map' P.subtype P.ker_subtype, fun f hf => ?_, fun x => ⟨?_, fun l u v => ?_⟩⟩
  · have : (fun e => ρ e k i) = (b.coord k ∘ₗ s) ∘ fun e (t : S) => (b i).1 (X.κ e⁻¹ t) := funext fun e => by
      rw [hρ]; exact congrArg (b.repr · k) (LinearMap.congr_fun hs _).symm
    rw [this]
    exact (LinearMap.continuous_on_pi _).comp (continuous_pi fun t => (b i).2.1.comp (X.con.2.2.comp (continuous_inv.prodMk continuous_const)))
  · simp only [hρ, ← ha, ← ex]
  · let W := Submodule.span ℚ_[p] (f '' S)
    have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (fS.image f)
    have m := h ℂ_[p] W.toAddSubgroup f W.closed_of_finiteDimensional hf.1 hf.2 fun s hs => Submodule.subset_span ⟨s, hs, rfl⟩
    let f' : X.Q → W := fun q => ⟨f q, m q⟩
    let w := Module.finBasis ℚ_[p] W
    let u : Fin _ → P := fun j => ⟨w.coord j ∘ f', (w.coord j).continuous_of_finiteDimensional.comp (hf.1.subtype_mk _), fun l a b => by
      have z : IteratedDifference₂ l f' = 0 := funext fun y => Subtype.ext (congrFun ((a2_map W.subtype.toAddMonoidHom l f').symm.trans (hf.2 l a b)) y)
      have := a2_map (w.coord j).toAddMonoidHom l f'
      rw [z] at this
      exact this.trans (funext fun _ => map_zero _)⟩
    refine ⟨fun i => ∑ j, b.repr (u j) i • (w j).1, funext fun q => ?_⟩
    have e : f q = ∑ j, (u j).1 q • (w j).1 := by simpa [u, f', -Module.Basis.sum_repr] using congrArg Subtype.val (w.sum_repr (f' q)).symm
    simp only [e, cb, ex (u _), Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm]
    exact Finset.sum_comm
  · exact continuous_finsetSum _ fun i _ => (b i).2.1.smul continuous_const
  · have z : IteratedDifference₂ l (fun q i => (b i).1 q) = 0 := funext fun y => funext fun i =>
      congrFun ((a2_map (Pi.evalAddMonoidHom _ i) l fun q i => (b i).1 q).symm.trans ((b i).2.2 l u v)) y
    have := a2_map (Fintype.linearCombination ℚ_[p] x).toAddMonoidHom l fun q i => (b i).1 q
    rw [z] at this
    exact this.trans (funext fun _ => map_zero _)
end
theorem a2_main : A2 := by
  intro p _ X O c hO
  let O' : Subgroup X.Q := ⨅ e, O.comap (X.κ e).toMonoidHom
  have m : ∀ q, q ∈ O' ↔ ∀ e, X.κ e q ∈ O := fun q => Subgroup.mem_iInf
  have o : IsOpen (O' : Set X.Q) := by
    refine O'.isOpen_of_mem_nhds (g := 1) ?_
    have : ∀ᶠ q in 𝓝 (1 : X.Q), ∀ e ∈ (Set.univ : Set X.E), X.κ e q ∈ O := isCompact_univ.eventually_forall_of_forall_eventually fun e _ =>
      (X.con.2.2.comp continuous_swap).continuousAt.eventually_mem (hO.mem_nhds (by simp))
    exact this.mono fun q h => (m q).2 fun e => h e trivial
  obtain ⟨d, ρ, φ, h1, h2, h3, h4⟩ := a2_st X O' o c fun e q h => (m _).2 fun e' => by simpa using (m q).1 h (e' * e)
  exact ⟨d, ρ, φ, h1, h2, fun f hf => h3 f ⟨hf.1, fun l a b => hf.2 l a fun x hx => by simpa using (m x).1 (b x hx) 1⟩,
    fun st x => ⟨(h4 x).1, fun l a b => (h4 x).2 l a fun y hy => (m y).2 fun e => st e y (b y hy)⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A
