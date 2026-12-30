import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.DyadicTree

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.GraphClasses
open Filter Topology Dyadic

variable {G : Type} [Group G] {A B C : Subgroup G} (k : Type) [CommRing k] [Nontrivial k]

theorem two_mul_index_le [C.FiniteIndex] (h : C < A) : 2 * A.index ≤ C.index := by
  obtain ⟨n, hn⟩ := Subgroup.index_dvd_of_le h.le
  have := Subgroup.index_strictAnti h
  rw [hn] at this ⊢
  have : 2 ≤ n := by by_contra! h; nlinarith
  nlinarith

theorem exists_cochain_of_finiteIndex [C.FiniteIndex] (hA : C < A) (hB : C < B) :
    ∃ μ : G ⧸ C → k, ∀ (α : G ⧸ A → k) (β : G ⧸ B → k), ∃ g : G, β g - α g ≠ μ g := by
  by_contra! h
  have := Subgroup.finiteIndex_of_le hA.le
  have := Subgroup.finiteIndex_of_le hB.le
  have rank (D : Subgroup G) [D.FiniteIndex] : Module.finrank k (G ⧸ D → k) = D.index :=
    Module.finrank_eq_nat_card_basis (Pi.basisFun k _)
  let d := (-LinearMap.funLeft k k (Subgroup.quotientMapOfLE hA.le)).coprod
    (LinearMap.funLeft k k (Subgroup.quotientMapOfLE hB.le))
  have hd := OrzechProperty.bijective_of_surjective_of_finrank_le d
    (fun μ => let ⟨α, β, h⟩ := h μ
      ⟨(α, β), funext (QuotientGroup.forall_mk.2 fun g => (neg_add_eq_sub _ _).trans (h g))⟩)
    (by
      rw [Module.finrank_prod, rank, rank, rank]
      linarith [two_mul_index_le hA, two_mul_index_le hB])
  exact one_ne_zero (hd.1 (a₁ := 1) (a₂ := 0) (by ext; simp [d]))

structure IsBiinvariant {k : Type} (N D : Subgroup G) (f : G → k) : Prop where
  left : ∀ n ∈ N, ∀ g, f (n * g) = f g
  right : ∀ g, ∀ d ∈ D, f (g * d) = f g

theorem IsBiinvariant.out {k : Type} {N D : Subgroup G} [hN : N.Normal] {f : G → k}
    (h : IsBiinvariant N D f) (g : G) : f (g : G ⧸ N ⊔ D).out = f g := by
  obtain ⟨⟨_, hx⟩, e⟩ := QuotientGroup.mk_out_eq_mul (N ⊔ D) g
  obtain ⟨n, hn, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hx
  rw [e, ← mul_assoc, h.right _ d hd]
  simpa using h.left _ (hN.conj_mem n hn g) g

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_cochain (hC : IsClosed (C : Set G)) (hA : C < A) (hB : C < B) :
    ∃ (N : OpenNormalSubgroup G) (μ : G → k), IsLocallyConstant μ ∧ IsBiinvariant N.toSubgroup C μ ∧
      ∀ α β, IsBiinvariant N.toSubgroup A α → IsBiinvariant N.toSubgroup B β → β - α ≠ μ := by
  have near {D} (h : C < D) : ∃ x ∈ D, ∀ᶠ n in 𝓝 1, n * x ∉ C :=
    (SetLike.exists_of_lt h).imp fun x hx => ⟨hx.1,
      (hC.isOpen_compl.preimage (by fun_prop : Continuous (· * x))).mem_nhds (by simpa using hx.2)⟩
  obtain ⟨a, ha, ha'⟩ := near hA
  obtain ⟨b, hb, hb'⟩ := near hB
  obtain ⟨N, hN⟩ := exists_openNormal (ha'.and hb')
  have lt {D x} (h : C ≤ D) (hx : x ∈ D) (hn : ∀ n ∈ N.toSubgroup, n * x ∉ C) :
      N.toSubgroup ⊔ C < N.toSubgroup ⊔ D := (sup_le_sup_left h _).lt_of_not_ge fun le => by
    obtain ⟨n, h, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (le (Subgroup.mem_sup_right hx))
    exact hn n⁻¹ (inv_mem h) (by simpa)
  have ho := Subgroup.isOpen_mono (H₂ := N.toSubgroup ⊔ C) le_sup_left N.isOpen
  have := QuotientGroup.discreteTopology ho
  have := Subgroup.quotient_finite_of_isOpen _ ho
  have : (N.toSubgroup ⊔ C).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨μ, hμ⟩ := exists_cochain_of_finiteIndex k (lt hA.le ha fun n h => (hN n h).1)
    (lt hB.le hb fun n h => (hN n h).2)
  refine ⟨N, fun g => μ g,
    (IsLocallyConstant.of_discrete μ).comp_continuous QuotientGroup.continuous_mk,
    ⟨fun n hn g => congrArg μ (QuotientGroup.eq.2 (Subgroup.mem_sup_left ?_)), fun g c hc =>
      congrArg μ (QuotientGroup.mk_mul_of_mem g (Subgroup.mem_sup_right hc))⟩, fun α β hα hβ h => ?_⟩
  · exact mul_inv_rev n g ▸ N.isNormal'.conj_mem' _ (inv_mem hn) g
  · obtain ⟨g, hg⟩ := hμ (α ·.out) (β ·.out)
    exact hg (by rw [hα.out, hβ.out]; exact congrFun h g)

variable {Γ : Cut G}

theorem not_group_le (R : Γ.IsRigid) (e : Γ.Edge) (s : Bool) :
    ¬ Γ.group (Γ.vertex (.inl (e, s))) ≤ procyclicClosure (Γ.loop (.inl (e, s))) := fun h => by
  obtain ⟨hv, ht⟩ := R.vertex (Γ.vertex (.inl (e, s))) _ (Tree.cross Γ e s)⁻¹ fun x hx =>
    Tree.procyclicClosure_le_group Γ (.inl (e, !s)) <| by
      simpa using (Tree.conj_cross_mem Γ (e := e) (s := s) (g := 1) (x := x)).2 (by simpa using h hx)
  obtain ⟨ν, -, hr, he⟩ := Tree.acyclic Γ (fun _ _ => (1 : ZMod 2)) (fun _ => .const _) fun _ _ => rfl
  have same (s') : Γ.vertex (.inl (e, s')) = Γ.vertex (.inl (e, s)) := by
    obtain rfl | rfl := Bool.eq_or_eq_not s' s
    exacts [rfl, hv.symm]
  have := he e 1
  rw [same false, same true, hr _ 1 _ (by cases s <;> simpa [Tree.cross] using ht)] at this
  simp at this

theorem exists_shift (R : Γ.IsRigid) (e : Γ.Edge) (p : ℕ) [Fact p.Prime] :
    ∃ (ν : Γ.Vertex → G → ℤ_[p]) (N : OpenNormalSubgroup G), IsVertexFunction Γ ν ∧
      (∀ e, IsLocallyConstant (difference Γ ν e)) ∧
      (∀ m ∈ N.toSubgroup, ∀ v g, ν v (m * g) = ν v g + (ν Γ.root m - ν Γ.root 1)) ∧
      ∃ m ∈ N.toSubgroup, ν Γ.root m ≠ ν Γ.root 1 := by
  classical
  obtain ⟨N, μ, hc, hμ, H⟩ := exists_cochain ℤ_[p] (isClosed_procyclicClosure _)
    (B := (Γ.group (Γ.vertex (.inl (e, false)))).comap (MulAut.conj (Γ.path e)).symm.toMonoidHom)
    ((Tree.procyclicClosure_le_group Γ _).lt_of_not_ge (not_group_le R e true))
    (lt_of_le_not_ge (fun _ => conj_path_mem Γ) fun h => not_group_le R e false fun x hx => by
      simpa using (Tree.conj_cross_mem Γ (e := e) (s := false) (g := 1) (x := x)).1
        (h (by simpa [Tree.cross, mul_assoc] using hx)))
  have hc' (e') : IsLocallyConstant fun g => if e' = e then μ g else 0 :=
    hc.comp fun x => if e' = e then x else 0
  obtain ⟨ν, hν, hd⟩ := exists_vertexFunction Γ _ hc' fun e' g =>
    ite_congr rfl (fun h => h ▸ hμ.right g _ (mem_procyclicClosure_self _)) fun _ => rfl
  have shift (m) (hm : m ∈ N.toSubgroup) := hν.shift (m := m) (by simp [hd, hμ.left m hm])
  refine ⟨ν, N, hν, hd ▸ hc', shift, ?_⟩
  by_contra! h0
  refine H (ν _) (fun g => ν (Γ.vertex (.inl (e, false))) (g * Γ.path e))
    ⟨fun n hn g => by simp [shift n hn, h0 n hn], hν.mul_right _⟩
    ⟨fun n hn g => by simp [mul_assoc, shift n hn, h0 n hn], fun g d h => ?_⟩
    ((congrFun hd e).trans (by simp))
  simpa [mul_assoc] using hν.mul_right _ (g * Γ.path e) _ (Subgroup.mem_comap.1 h)

theorem exists_invariant_character {K : Type} [Field K] {X : Extension K} {Γ : Cut X.Δ}
    (hΓ : X.Keeps Γ) (R : Γ.IsRigid) (p : ℕ) [Fact p.Prime] :
    ∃ (U : OpenSubgroup X.E) (χ : X.Δ → ℤ_[p]), Continuous χ ∧
      (∀ x y : X.Δ, x.1 ∈ U → χ (x * y) = χ x + χ y) ∧ (∃ x : X.Δ, x.1 ∈ U ∧ χ x ≠ 0) ∧
      ∀ σ ∈ U, ∀ x : X.Δ, x.1 ∈ U → χ (MulAut.conjNormal σ x) = χ x := by
  obtain ⟨ν, N, hν, hd, shift, m, hm, h0⟩ := exists_shift R hΓ.edge.some p
  obtain ⟨U, hU⟩ := exists_openNormal ((hν.eventually_shift_eq hΓ R hd).and <|
    (eventually_comap (p := (· ∈ N.toSubgroup))).1 ((nhds_subtype _ _).ge N.mem_nhds_one))
  have shiftU (x : X.Δ) (hx : x.1 ∈ U.toSubgroup) := shift x ((hU x hx).2 x rfl) Γ.root
  have pow (n : ℕ) : ν Γ.root (m ^ n) = ν Γ.root 1 + n * (ν Γ.root m - ν Γ.root 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', shift m hm, ih]; push_cast; ring
  exact ⟨U.toOpenSubgroup, fun x => ν Γ.root x - ν Γ.root 1, (hν.1 _).sub continuous_const,
    fun x y hx => by linear_combination shiftU x hx y,
    ⟨m ^ U.toSubgroup.index, U.toSubgroup.pow_index_mem m.1, by
      simp [pow, sub_ne_zero.2 h0, U.toSubgroup.index_ne_zero_of_finite]⟩,
    fun σ hσ x hx => (hU σ hσ).1 x _ _ (shiftU x hx) (shiftU _ (U.isNormal'.conj_mem _ hx σ))⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.GraphClasses
