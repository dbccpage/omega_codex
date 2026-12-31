import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.SkolemNoether

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
theorem continuous_trace_mul {C V X Γ : Type} [Field C] [TopologicalSpace C] [IsTopologicalRing C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [TopologicalSpace Γ] (ev : X → Dual C V) (h : ∀ v, (∀ x, ev x v = 0) → v = 0) {ρ : Γ → End C V}
    (c : ∀ x v, Continuous fun e => ev x (ρ e v)) (B : End C V) : Continuous fun e => (B * ρ e).trace C V := by
  obtain ⟨n, x, b, hb⟩ := a_ev ev h
  simp only [LinearMap.trace_eq_matrix_trace C b, LinearMap.toMatrix_mul]
  exact (continuous_const.matrix_mul (continuous_matrix fun i j => by simpa only [LinearMap.toMatrix_apply, hb] using c _ _)).matrix_trace
theorem finiteOrderPointsDense_holds : B.MonodromyStatementFour := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x sg te O N Δ _ H ϖ η h1 h2 h3 h4 h5
  obtain ⟨F, _, _, _, r, C, ρ, ε, S, ⟨σ, a, m1, m2⟩, e1, e2, e3, t, d⟩ := te O N Δ H ϖ η h1 h2 h3 h4 h5
  obtain ⟨_, -, c, -⟩ := curve_action_continuous_rep_weight_le_one K m1 m2
  obtain rfl : H = additiveMapsSubmodule p ∅ := SetLike.coe_injective h3
  have := MonodromyTensorLemmas.E.fd_fin (p := p) (.inl sg) O
  refine ⟨F, _, _, ‹_›, r, C, ρ, ε, _, ⟨σ, a, m1, m2⟩, e1, e2, e3, fun e _ => congrFun (Continuous.ext_on d (continuous_trace_mul (fun y => .proj y ∘ₗ Submodule.subtype _) (fun l o => Subtype.ext (funext o)) (fun y l => (QuotientGroup.isQuotientMap_mk Δ).continuous_iff.2 ?_) 1)
    (continuous_trace_mul (fun y : Σ i, Ge (C i) => .proj y.2 ∘ₗ Submodule.subtype _ ∘ₗ .proj y.1) (fun l o => funext fun i => Subtype.ext (funext fun y => o ⟨i, y⟩)) (fun y l => c l y.1 y.2) ε) t) e, rfl⟩
  choose c hc using fun e : N => (h1 _).1 (inv_mem e.2) y
  have := x.1
  exact (l.2.1.comp (((x.1.isClosedEmbedding x.2.1).isInducing.comp .subtypeVal).continuous_iff.2 (.congr (by fun_prop) fun e => (hc e).symm))).congr fun e => (h5 e l _ y (by rw [hc]; group)).symm
theorem monodromyLemma1_holds : B.MonodromyLemma4 := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x _ te O
  obtain ⟨N, Δ, _, H, ϖ, η, h1, h2, h3, h4, h5⟩ := k_dat (p := p) x O
  rw [M.m_hc] at h3
  obtain ⟨F, _, _, _, r, C, ρ, ε, _, ⟨σ, a, m1, m2⟩, -, -, -, t, rfl⟩ := te O N Δ H ϖ η h1 h2 h3 h4 h5
  refine ⟨N, F, _, _, CuspidalExtension.profinite_openSubgroup ⟨N, isOpen_layer_stabilizer x O N h1⟩, _, _, ‹_›, N.subtype, r, C, σ.comp (QuotientGroup.mk' Δ), (a ·), (ρ ·), ε, continuous_subtype_val, N.range_subtype.symm ▸ isOpen_layer_stabilizer x O N h1,
    fun i => ⟨(m1 i).1, fun z o => ⟨((m1 i).2 z o).1.preimage QuotientGroup.continuous_mk, fun e e' => ((m1 i).2 z o).2 e e'⟩⟩, fun e => ⟨(h4 e ▸ m2 e :), (h1 _).1 e.2, fun H' η' o => ?_⟩⟩
  obtain rfl : H' = H := SetLike.coe_injective (o.1.trans h3.symm)
  refine .trans (congrArg _ (LinearMap.ext fun l => Subtype.ext (funext fun y => ((h1 _).1 (inv_mem e.2) y).elim fun z w => ?_))) (t e trivial)
  have : j y = e * j z * e.1⁻¹ := by rw [w]; group
  exact (o.2 l z y this).trans (h5 e l z y this).symm
section
variable {k V W H G D Γ : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W] [AddCommGroup H] [Module k H]
theorem trace_mul_projection_eq_trace {i : H →ₗ[k] W} (n : Function.Injective i) {Q X : End k W} {Y : End k H} (a : ∀ w, ∃ l, i l = Q w) (b : ∀ l, Q (i l) = i l) (c : ∀ l, i (Y l) = X (i l)) : (X * Q).trace k W = Y.trace k H := by
  have := FiniteDimensional.of_injective i n
  obtain ⟨q, o⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 n)
  replace o l : q (i l) = l := LinearMap.congr_fun o l
  rw [show X * Q = i ∘ₗ Y ∘ₗ q ∘ₗ Q from LinearMap.ext fun w => (a w).elim fun l e => by simp [← e, o, c], LinearMap.trace_comp_comm']
  exact congrArg _ (LinearMap.ext fun l => by simp [b, o])
theorem t_lin [CharZero k] [Group G] [Group D] [Group Γ] {η : G →* End k W} {ρ : G →* End k V} {ε : End k V} (e1 : ε * ε = ε) (cm : ∀ e, Commute ε (ρ e)) (t : ∀ e, (η e).trace k W = (ε * ρ e).trace k V) {ψ : D →* k} [Finite (D ⧸ ψ.ker)] {g : D →* G}
    (g1 : ∀ y, ψ y = 1 → g y = 1) {f : Γ →* G} (c : ∀ e y, Commute (f e) (g y)) {θ : Γ →* End k H} {i : H →ₗ[k] W} (n : Function.Injective i) (iw : ∀ e l, i (θ e l) = η (f e) (i l)) (f1 : ∀ l y, ψ y • η (g y) (i l) = i l)
    (f2 : ∀ x, (∀ y, ψ y • η (g y) x = x) → ∃ l, i l = x) (s : Algebra.adjoin k (Set.range θ) = ⊤) : ∃ ε' ∈ Submodule.span (Subfield.closure (Set.range ψ)) (Set.range fun y => ε * ρ (g y)), ε' * ε' = ε' ∧ ∃ T : H →ₗ[k] V, Function.Injective T ∧
      ε'.range = T.range ∧ ∀ e, Commute ε' (ρ (f e)) ∧ T ∘ₗ θ e = ρ (f e) ∘ₗ T := by
  have := Fintype.ofFinite (D ⧸ ψ.ker)
  have := FiniteDimensional.of_injective i n
  let μ : D ⧸ ψ.ker →* MonoidAlgebra k G := QuotientGroup.lift _ ⟨⟨fun y => .single (g y) (ψ y), by simp [MonoidAlgebra.one_def]⟩, by simp [MonoidAlgebra.single_mul_single]⟩ fun y o => by simp [g1 y o, show ψ y = 1 from o, MonoidAlgebra.one_def]
  have hμ (y : D) : μ y = .single (g y) (ψ y) := rfl
  obtain ⟨u, hu⟩ : ∃ u, u = (Fintype.card (D ⧸ ψ.ker) : k)⁻¹ • ∑ q, μ q := ⟨_, rfl⟩
  have av {M : Type} [AddCommGroup M] [Module k M] (F : MonoidAlgebra k G →ₗ[k] M) x (o : ∀ y : D, F (μ y) = x) : F u = x := by
    simp [hu, show ∀ q, F (μ q) = x from Quotient.ind o, ← Nat.cast_smul_eq_nsmul k]
  have u1 q : μ q * u = u := by rw [hu, mul_smul_comm, Finset.mul_sum]; exact congrArg _ (Fintype.sum_equiv (.mulLeft q) _ _ fun _ => (map_mul ..).symm)
  let A := MonoidAlgebra.lift k _ G η
  let B := MonoidAlgebra.lift k _ G ρ
  have cu X (o : ∀ y, Commute X (ρ (g y))) : Commute X (B u) := sub_eq_zero.1 (av ((LinearMap.mulLeft k X - .mulRight k X) ∘ₗ B.toLinearMap) 0 fun y => by simp [hμ, B, (o y).eq])
  have c1 := cu ε fun _ => cm _
  have c2 e : Commute (ε * B u) (ρ (f e)) := (cm _).mul_left (cu _ fun y => (c e y).map ρ).symm
  have id : ε * B u * (ε * B u) = ε * B u := by rw [c1.symm.mul_mul_mul_comm, e1, ← map_mul, show u * u = u from av (.mulRight k u) u fun _ => u1 _]
  let θ' : Γ →* End k (ε * B u).range := ⟨⟨fun e => (ρ (f e)).restrict (by rintro _ ⟨v, rfl⟩; exact ⟨_, LinearMap.congr_fun (c2 e) v⟩), by ext; simp⟩, fun _ _ => by ext; simp⟩
  have tr e : (θ e).trace k H = (θ' e).trace k _ := by
    rw [← trace_mul_projection_eq_trace n (Q := A u) (fun w => f2 _ fun y => by simpa [hμ, A] using LinearMap.congr_fun (congrArg A (u1 y)) w) (fun l => av (LinearMap.applyₗ (i l) ∘ₗ A.toLinearMap) _ fun y => by simp [hμ, A, f1]) (iw e),
      ← trace_mul_projection_eq_trace (ε * B u).range.injective_subtype (Q := ε * B u) (Y := θ' e) (X := ρ (f e)) (fun w => ⟨⟨_, w, rfl⟩, rfl⟩) (by rintro ⟨_, v, rfl⟩; exact LinearMap.congr_fun id v) fun _ => rfl, ← mul_assoc, ← (cm _).eq, mul_assoc]
    simpa [A, B] using LinearMap.congr_fun (MonoidAlgebra.lhom_ext' (f := LinearMap.trace k W ∘ₗ A.toLinearMap) (g := LinearMap.trace k V ∘ₗ .mulLeft k ε ∘ₗ B.toLinearMap) fun e => LinearMap.ext_ring (by simp [A, B, t])) (.single (f e) 1 * u)
  let b := finBasis k H
  let b' := finBasisOfFinrankEq k (ε * B u).range (n := finrank k H) (by simpa using (tr 1).symm)
  obtain ⟨F, hF⟩ := IR.equalTracesIntertwiner_holds k Γ _ ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp θ) ((LinearMap.toMatrixAlgEquiv b').toMonoidHom.comp θ') (by
    have := congrArg (Submodule.map (LinearMap.toMatrix b b).toLinearMap ·.toSubmodule) s
    rwa [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq, MonoidHom.coe_mrange, Submodule.map_span, ← Set.range_comp, Algebra.top_toSubmodule, Submodule.map_top, LinearEquiv.range] at this)
    fun e => (LinearMap.trace_eq_matrix_trace k b _).symm.trans ((tr e).trans (LinearMap.trace_eq_matrix_trace k b' _))
  let T := Matrix.toLinOfInv b b' F.mul_inv F.inv_mul
  refine ⟨_, ?_, id, Submodule.subtype _ ∘ₗ T.toLinearMap, Subtype.val_injective.comp T.injective, by simp [LinearMap.range_comp], fun e => ⟨c2 e, congrArg (Submodule.subtype _ ∘ₗ ·) (show T.toLinearMap ∘ₗ θ e = θ' e ∘ₗ T.toLinearMap from
    (LinearMap.toMatrix b b').injective (by rw [LinearMap.toMatrix_comp b b, LinearMap.toMatrix_comp b b', show T.toLinearMap.toMatrix b b' = F.1 from LinearMap.toMatrix_toLin ..]; exact (hF _).2 ⟨1, (one_smul ..).symm⟩ e))⟩⟩
  rw [hu, map_smul, map_sum, mul_smul_comm, Finset.mul_sum]
  refine Submodule.smul_mem _ (⟨_, inv_mem (natCast_mem _ _)⟩ : Subfield.closure (Set.range ψ)) (sum_mem (Quotient.ind fun y _ => ?_))
  rw [show B (μ y) = ψ y • ρ (g y) by simp [hμ, B], mul_smul_comm]
  exact Submodule.smul_mem _ (⟨ψ y, Subfield.subset_closure ⟨y, rfl⟩⟩ : Subfield.closure (Set.range ψ)) (Submodule.subset_span ⟨y, rfl⟩)
end
theorem monodromyLemma2_holds : B.MonodromyLemma5 := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x sg te O ψ Γ H η lc _ hΓ hH hη h0 sp
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have ko : IsOpen (ψ.ker : Set O) := lc.isOpen_fiber 1
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  have := ψ.ker.quotient_finite_of_isOpen ko
  let ι : ψ.ker →* P := O.toSubgroup.subtype.comp ψ.ker.subtype
  have ie : Topology.IsOpenEmbedding ι := O.isOpen.isOpenEmbedding_subtypeVal.comp ko.isOpenEmbedding_subtypeVal
  let U : OpenSubgroup P := ⟨ι.range, ie.isOpen_range⟩
  let φ : ψ.ker → U := fun y => ⟨ι y, y, rfl⟩
  have φc : Continuous φ := ie.continuous.subtype_mk _
  choose φ' hφ using fun x : U => (x.2 : ∃ y, ι y = x.1)
  have φ'c : Continuous φ' := ie.isEmbedding.continuous_iff.2 (by
    rw [show ι ∘ φ' = Subtype.val from funext hφ]
    exact continuous_subtype_val)
  have φφ : ∀ x, φ (φ' x) = x := fun x => Subtype.ext (hφ x)
  have φ'φ : ∀ y, φ' (φ y) = y := fun y => ie.injective (hφ _)
  have φ'm : ∀ x y, φ' (x * y) = φ' x * φ' y := fun x y => ie.injective (by rw [map_mul, hφ, hφ, hφ]; rfl)
  have φm : ∀ x y, φ (x * y) = φ x * φ y := fun x y => Subtype.ext (map_mul ι x y)
  have cj : ∀ (y : O) (z : ψ.ker), j (ι (MulAut.conjNormal y z)) = j y.1 * j (ι z) * (j y.1)⁻¹ := fun y z => by simp [ι, MulAut.conjNormal_apply]
  obtain ⟨N, Δ, _, Hh, ϖ, ηh, hN, hΔ, hh, hϖ, hτ⟩ := k_dat (p := p) x U
  obtain rfl : Hh = additiveMapsSubmodule p ∅ := SetLike.coe_injective (hh.trans (M.m_hc U))
  let Hh := additiveMapsSubmodule p (∅ : Set U)
  have hinc : ∀ l ∈ H, l ∘ φ' ∈ Hh := fun l m => ⟨((hH l).1 m).1.1.comp φ'c, fun x y => by simp only [Function.comp, φ'm, ((hH l).1 m).1.2.1], nofun⟩
  let inc : H →ₗ[ℂ_[p]] Hh := (LinearMap.funLeft ℂ_[p] ℂ_[p] φ').restrict hinc
  have hi : ∀ (l : H) x, (inc l).1 x = l.1 (φ' x) := fun _ _ => rfl
  obtain ⟨Ω', _, _, _, r, C, ρ, ε, _, ⟨σ, a, h1, h2⟩, h3, h4, h5, h6, rfl⟩ := te U N Δ Hh ϖ ηh hN hΔ rfl hϖ hτ
  obtain ⟨_, ⟨ρ, rfl⟩, -⟩ := curve_action_continuous_rep_weight_le_one K h1 h2
  have := MonodromyTensorLemmas.E.fd_fin (p := p) (.inl sg) U
  have ΓN : Γ ≤ N := fun e m => (hN e).2 fun x => by
    obtain ⟨y, a, b⟩ := (hΓ e).1 m (φ' x).1
    refine ⟨φ ⟨y, b.trans (φ' x).2⟩, ?_⟩
    rw [← hφ x]
    exact a
  let f : Γ →* N ⧸ Δ := (QuotientGroup.mk' Δ).comp (Subgroup.inclusion ΓN)
  have fc : Continuous f := QuotientGroup.continuous_mk.comp (Continuous.subtype_mk continuous_subtype_val fun e => ΓN e.2)
  have ON : ∀ y : O, j y ∈ N := fun y => (hN _).2 fun x => ⟨φ (MulAut.conjNormal y (φ' x)), by rw [← hφ x]; exact cj y _⟩
  let g₀ : O →* N := (j.comp O.toSubgroup.subtype).codRestrict N ON
  let gD : O →* N ⧸ Δ := (QuotientGroup.mk' Δ).comp g₀
  have g1 : ∀ y, ψ y = 1 → gD y = 1 := fun y m => (QuotientGroup.eq_one_iff _).2 ((hΔ _).2 ⟨φ ⟨y, m⟩, rfl⟩)
  have cmm : ∀ (e : Γ) y, Commute (f e) (gD y) := fun e y => by
    obtain ⟨y', a, b⟩ := (hΓ _).1 (inv_mem e.2) y
    refine QuotientGroup.eq.2 ((hΔ _).2 ⟨φ ⟨y⁻¹ * y', by rw [MonoidHom.mem_ker, map_mul, b, ← map_mul, inv_mul_cancel, map_one]⟩, ?_⟩)
    show j (y⁻¹ * y' : O).1 = (e.1 * j y.1)⁻¹ * (j y.1 * e.1)
    rw [Subgroup.coe_mul, map_mul, a]
    simp [mul_assoc]
  have fx1 : ∀ (l : H) (y : O), ψ y • ηh (gD y) (inc l) = inc l := fun l y => Subtype.ext (funext fun x => by
    have w := hτ (g₀ y) (inc l) (φ (MulAut.conjNormal y⁻¹ (φ' x))) x (by
      show j x.1 = j y.1 * j (ι (MulAut.conjNormal y⁻¹ (φ' x))) * (j y.1)⁻¹
      rw [cj, hφ]
      simp [mul_assoc])
    show ψ y * (ηh (g₀ y) (inc l)).1 x = l.1 (φ' x)
    rw [w, hi, φ'φ, ((hH _).1 l.2).2, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul])
  have fx2 : ∀ x : Hh, (∀ y, ψ y • ηh (gD y) x = x) → ∃ l : H, inc l = x := fun x h => by
    have xm := x.2
    refine ⟨⟨x.1 ∘ φ, (hH _).2 ⟨⟨xm.1.comp φc, fun a b => by simp only [Function.comp, φm, xm.2.1], nofun⟩, fun d z => ?_⟩⟩, Subtype.ext (funext fun y => congrArg x.1 (φφ y))⟩
    have w := hτ (g₀ d) x (φ z) (φ (MulAut.conjNormal d z)) (cj d z)
    have := congrFun (congrArg Subtype.val (h d)) (φ (MulAut.conjNormal d z))
    exact this.symm.trans (congrArg (ψ d * ·) w)
  have iw : ∀ (e : Γ) (l : H), inc (η e l) = ηh (f e) (inc l) := fun e l => Subtype.ext (funext fun y => by
    obtain ⟨x, w⟩ := (hN _).1 (inv_mem (ΓN e.2)) y
    have w' : j y = e.1 * j x * e.1⁻¹ := by rw [w]; simp [mul_assoc]
    refine Eq.trans ?_ (hτ (Subgroup.inclusion ΓN e) (inc l) x y w').symm
    exact hη e l (φ' x) (φ' y) (by
      show j (ι (φ' y)) = e.1 * j (ι (φ' x)) * e.1⁻¹
      rw [hφ, hφ]
      exact w'))
  obtain ⟨ε', s1, s2, T, s3, s4, s5⟩ := t_lin h4 h5 (h6 · trivial) g1 cmm (fun l m o => Subtype.ext (funext fun y => by simpa only [hi, φ'φ] using congrArg (·.1 (φ y)) o)) iw fx1 fx2 sp
  refine ⟨Ω', _, _, ‹_›, r, C, ε', {T}, σ.comp f, fun e => a (f e), fun e => ρ (f e), fun i => ⟨(h1 i).1, fun z m => ⟨((h1 i).2 z m).1.preimage fc, fun e e' => ((h1 i).2 z m).2 (f e) (f e')⟩⟩,
    fun e => ⟨(hϖ ⟨e, ΓN e.2⟩ ▸ h2 (f e) :), (s5 e).1, by simpa using (s5 e).2⟩, Submodule.span_le.2 (Set.range_subset_iff.2 fun y => mul_mem_span_correspondences (h2 (gD y)) (fun c => (congrFun (hϖ (g₀ y)) c).trans (DFunLike.congr_fun (x.2.2.2.2.ge ⟨_, rfl⟩ : π (j y.1) = 1) c)) _ h3) s1, s2,
    fun z => h0 (bot_unique fun l m => congrArg Subtype.val (s3 (a₁ := ⟨l, m⟩) (a₂ := 0) (((z ▸ s4).ge ⟨⟨l, m⟩, rfl⟩).elim fun _ o => o.symm.trans (map_zero T).symm))), by simpa⟩
end ProPGrothendieck.MonodromyTensorLemmas.A
