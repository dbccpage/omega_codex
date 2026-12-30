import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part06.Statements

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension ProPGrothendieck.FourPuncturedLine.Z Filter Topology Submodule
theorem mem_span_eigenvectors_inter {C V I N : Type} [Field C] [AddCommGroup V] [Module C V] (F : Filter I) (σ : I → C →+* C) (T : ∀ a, V →ₛₗ[σ a] V) (χ : I → N → C) (χ0 : ∀ a m, χ a m ≠ 0) (W : Submodule C V) (st : ∀ a, ∀ w ∈ W, T a w ∈ W)
    {f} (m : f ∈ W) (h : f ∈ span C {s | ∃ m, ∀ᶠ a in F, s = χ a m • T a s}) : f ∈ span C {s ∈ W | ∃ m, ∀ᶠ a in F, s = χ a m • T a s} := by
  classical
  replace h := mem_span_finite_of_mem_span h
  obtain ⟨t, k, h⟩ := h
  induction t using Finset.induction_on generalizing f with
  | empty => exact (show f = 0 by simpa using h) ▸ zero_mem _
  | insert b t _ ih =>
    rw [Finset.coe_insert] at h k
    obtain ⟨⟨n, hb⟩, k⟩ := Set.insert_subset_iff.1 k
    obtain ⟨r, g, o, rfl⟩ := mem_span_insert.1 h
    rcases eq_or_ne r 0 with rfl | r0
    · exact ih m k (by simpa using o)
    obtain ⟨u, -, ⟨ut, w, w1, w2⟩, mn⟩ := exists_minimal_le_of_wellFoundedLT (fun u : Finset V => u ⊆ t ∧ ∃ w ∈ W, w - b ∈ span C (u : Set V)) t ⟨le_rfl, _, smul_mem _ r⁻¹ m, by simpa [r0] using smul_mem _ r⁻¹ o⟩
    rw [← add_sub_cancel (r • w) (r • b + g)]
    refine add_mem (smul_mem _ _ (subset_span ⟨w1, n, ?_⟩)) (ih (sub_mem m (smul_mem _ _ w1)) k (by convert sub_mem o (smul_mem _ r (span_mono ut w2)) using 1; rw [smul_sub]; abel))
    filter_upwards [hb, u.eventually_all.2 fun s o => (k (ut o)).elim fun m e => e.mono fun a e => (⟨m, e⟩ : ∃ m, s = χ a m • T a s)] with a a1 a2
    have : w - χ a n • T a w ∈ span C (u : Set V) := by
      convert sub_mem w2 (smul_mem _ (χ a n) ((span_le (p := (span C (u : Set V)).comap (T a))).2 (fun s o => (a2 s o).elim fun m e => show T a s ∈ span C (u : Set V) from (smul_mem_iff _ (χ0 a m)).1 (show χ a m • T a s ∈ span C (u : Set V) by rw [← e]; exact subset_span o)) w2)) using 1
      rw [map_sub, smul_sub, ← a1]; abel
    obtain ⟨x, -, e⟩ := mem_span_finset.1 this
    obtain ⟨y, -, e'⟩ := mem_span_finset.1 w2
    refine sub_eq_zero.1 (e ▸ Finset.sum_eq_zero fun c o => by_contra fun q => ?_)
    have x0 := left_ne_zero_of_smul q
    refine Finset.notMem_erase c u (mn (y := u.erase c) ⟨(u.erase_subset c).trans ut, w - (y c / x c) • _, sub_mem w1 (smul_mem _ _ (sub_mem w1 (smul_mem _ (χ a n) (st a w w1)))), ?_⟩ (u.erase_subset c) o)
    rw [sub_right_comm, ← e, ← e', Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ o, smul_smul, div_mul_cancel₀ _ x0, sub_self, zero_add]
    exact sum_mem fun s o => sub_mem (smul_mem _ _ (subset_span o)) (smul_mem _ _ (smul_mem _ _ (subset_span o)))
theorem fillingKeepsWeights_holds (p : ℕ) [Fact p.Prime] : FillingKeepsWeights p := by
  intro K P E _ _ _ _ _ _ _ _ _ M ι _ _ P₀ E₀ _ _ _ _ _ _ M₀ d A ⟨_, _, d1, _, a2, a3⟩ h O f c ad
  have fj : ∀ q, A.f (M.j q) = M₀.j (A.φ q) := fun q => a2 ▸ A.fj q
  have fπ : ∀ e, M₀.π (A.f e) = M.π e := fun e => by rw [A.base, d1, a3]
  have fs : Function.Surjective A.f := fun x => by
    obtain ⟨e, k⟩ := M.surj (M₀.π x)
    obtain ⟨q, w⟩ := (M₀.ex ((A.f e)⁻¹ * x)).1 (by simp [fπ, k])
    obtain ⟨q, rfl⟩ := A.onto q
    exact ⟨e * M.j q, by rw [map_mul, fj, w, mul_inv_cancel_left]⟩
  let O' := O.comap A.φ.toMonoidHom A.φ.continuous
  let r : O' → O := fun u => ⟨A.φ u, u.2⟩
  have rc : Continuous r := (A.φ.continuous.comp continuous_subtype_val).subtype_mk _
  have rm : ∀ u v, r (u * v) = r u * r v := fun u v => Subtype.ext (map_mul A.φ u.1 v.1)
  have rs : Function.Surjective r := fun y => (A.onto y).elim fun u e => ⟨⟨u, show A.φ u ∈ O from e ▸ y.2⟩, Subtype.ext e⟩
  have : CompactSpace O' := isCompact_iff_compactSpace.1 O'.isClosed.isCompact
  let I := {a : E × (ℂ_[p] ≃+* ℂ_[p]) × (O' → O') // LiesOverAtPlace M ι a.1 a.2.1 ∧ ∀ v : O', M.j v = a.1 * M.j (a.2.2 v) * a.1⁻¹}
  let W : Submodule ℂ_[p] (O' → ℂ_[p]) := ⟨⟨⟨{ψ | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∀ u v, r u = r v → ψ u = ψ v}, fun a b => ⟨a.1.add b.1, fun u v => by simp [a.2.1, b.2.1, add_add_add_comm],
    fun u v e => congrArg₂ (· + ·) (a.2.2 u v e) (b.2.2 u v e)⟩⟩, continuous_zero, by simp, by simp⟩, fun s _ a => ⟨a.1.const_smul s, fun u v => by simp [a.2.1, mul_add], fun u v e => congrArg (s • ·) (a.2.2 u v e)⟩⟩
  have iv : ∀ (a : I) v, M.j (a.1.2.2 v) = a.1.1⁻¹ * M.j v * a.1.1 := fun a v => by simp [a.2.2 v, mul_assoc]
  have := mem_span_eigenvectors_inter (comap (fun a : I => a.1.1) (𝓝 1)) (fun a => a.1.2.1) (fun a => ⟨⟨fun ψ => a.1.2.1 ∘ ψ ∘ a.1.2.2, fun _ _ => funext fun _ => map_add a.1.2.1 _ _⟩, fun _ _ => funext fun _ => map_mul a.1.2.1 _ _⟩)
    (fun a (m : {m : ℕ // m ≤ 1}) => algebraMap ℚ_[p] ℂ_[p] (cy p ℚ K (M.π a.1.1) : ℤ_[p]) ^ m.1) (fun a m => by simp) W (f := f ∘ r) (fun a ψ k => ⟨a.2.1.1.continuous.comp (k.1.comp (continuous_induced_rng.2
      ((M.j.continuous.isClosedEmbedding M.inj).isInducing.continuous_iff.2 (Continuous.congr (by fun_prop) fun v => (iv a v).symm)))), fun u v => (congrArg (fun x => a.1.2.1 (ψ x)) (Subtype.ext (M.inj (by simp [iv, mul_assoc])))).trans
      ((congrArg _ (k.2.1 (a.1.2.2 u) (a.1.2.2 v))).trans (map_add _ _ _)), fun u v e => congrArg a.1.2.1 (k.2.2 _ _ (Subtype.ext (M₀.inj (by
        simp only [r, ← fj, iv, map_mul]; rw [fj, fj, show A.φ u = A.φ v from congrArg Subtype.val e]))))⟩)
    ⟨c.comp rc, fun u v => (congrArg f (rm u v)).trans (ad _ _), fun _ _ e => congrArg f e⟩ (span_mono (by exact fun ψ ⟨_, _, m, l, U, k⟩ => ⟨⟨m, l⟩, (tendsto_comap.eventually (U.isOpen.mem_nhds (one_mem U))).mono fun a o =>
      funext fun v => k _ o _ a.2.1 _ v (a.2.2 v)⟩) (h O' _ (c.comp rc) fun u v => (congrArg f (rm u v)).trans (ad _ _)))
  obtain ⟨s, hs⟩ := rs.hasRightInverse
  rw [show f = LinearMap.funLeft ℂ_[p] ℂ_[p] s (f ∘ r) from funext fun y => congrArg f (hs y).symm]
  refine (span_le (p := (span _ _).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] s))).2 (fun ψ k => ?_) this
  obtain ⟨⟨b1, b2, b3⟩, m, k⟩ := k
  refine subset_span ⟨(rc.isClosedMap.isQuotientMap rc rs).continuous_iff.2 (b1.congr fun u => b3 _ _ (hs _).symm),
    fun u v => (b3 _ _ (by rw [rm, hs, hs, hs])).trans (b2 (s u) (s v)), m.1, m.2, ?_⟩
  obtain ⟨B, B1, B2⟩ := (M₀.j.continuous.isClosedEmbedding M₀.inj).isInducing.isOpen_iff.1 O.isOpen
  have nb : ∀ᶠ e in 𝓝 (1 : E), ∀ v ∈ (O : Set P₀), (A.f e)⁻¹ * M₀.j v * A.f e ∈ B := O.isClosed.isCompact.eventually_forall_of_forall_eventually fun v o =>
    Continuous.tendsto' (f := fun z : E × P₀ => (A.f z.1)⁻¹ * M₀.j z.2 * A.f z.1) (by fun_prop) (1, v) _ (by simp) (B1.mem_nhds (B2.ge o))
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 ((eventually_comap.1 k).and nb))
  have : U.toSubgroup.FiniteIndex := have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen; Subgroup.finiteIndex_of_finite_quotient
  have : (U.toSubgroup.map A.f.toMonoidHom).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero this.1 (Subgroup.index_map_dvd _ fs)⟩
  refine ⟨⟨U.toSubgroup.map A.f.toMonoidHom, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.isClosed.isCompact.image A.f.continuous).isClosed⟩, ?_⟩
  rintro _ ⟨e, o, rfl⟩ σ w x y q
  obtain ⟨o1, o2⟩ := interior_subset (u o)
  choose κ hκ using fun v : O' => (M.ex (e⁻¹ * M.j v * e)).1 (by simp [(M.ex _).2 ⟨v.1, rfl⟩])
  have fκ : ∀ v, M₀.j (A.φ (κ v)) = (A.f e)⁻¹ * M₀.j (r v) * A.f e := fun v => by rw [← fj, hκ, map_mul, map_mul, map_inv, fj]
  refine (congrFun (o1 ⟨(e, σ, fun v => ⟨κ v, B2.le (show M₀.j (A.φ (κ v)) ∈ B from fκ v ▸ o2 _ v.2)⟩), ⟨w.1, fun z => fπ e ▸ w.2 z⟩, fun v => by simp [hκ, mul_assoc]⟩ rfl) (s y)).trans (congrArg₂ (· * ·) (by rw [← fπ]; rfl)
    (congrArg σ (b3 _ _ (Subtype.ext (M₀.inj ((fκ _).trans ?_))))))
  rw [hs, hs, q]; simp [mul_assoc]
end ProPGrothendieck.GrothendieckReductions.T
