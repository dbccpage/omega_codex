import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part08

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Filter Topology Module Matrix Pointwise AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [hp : Fact p.Prime] {K κ P E Γ : Type} [Field K] [Field κ] [Algebra K κ] [Group Γ] [TopologicalSpace Γ]
open Cardinal in
theorem nonempty_padicAlgClosure_ringEquiv_complex : Nonempty (Qb p ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _)) (Cardinal.eq.1 (mk_complex ▸ le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le (mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))) aleph0_le_continuum)) (continuum_le_cardinal_of_module ℚ_[p] _)))
theorem eventually_smul_eq_of_values_in_finite_extension {L : IntermediateField ℚ_[p] (Qb p)} (_ : FiniteDimensional ℚ_[p] L) {X : Type} {θ : X → ℂ_[p]} (h : ∀ e, ∃ x ∈ L, θ e = x) : ∀ᶠ z : Γ × padicAbsGaloisGroup p in 𝓝 1, ∀ e, z.2 • θ e = θ e :=
  mem_of_superset (continuous_snd.continuousAt.preimage_mem_nhds (L.fixingSubgroup_isOpen.mem_nhds (one_mem _))) fun z o e => let ⟨x, m, q⟩ := h e; q ▸ (padicAbsGalois_smul_coe ..).trans (congrArg _ (o ⟨x, m⟩))
theorem mem_span_weightAtMost_inter {π : Γ →* κ ≃ₐ[K] κ} {ι a} {W : Submodule ℂ_[p] (Γ → ℂ_[p])} (h : ∀ v ∈ W, ∀ᶠ z : Γ × padicAbsGaloisGroup p in 𝓝 1, (fun e => z.2 • v (z.1⁻¹ * e)) ∈ W) {w} (m : w ∈ W) (o : w ∈ Submodule.span ℂ_[p] (FunctionsOfWeightAtMost π ι a)) : w ∈ Submodule.span ℂ_[p] (FunctionsOfWeightAtMost π ι a ∩ W) :=
  mem_span_inter_of_eventually_eigenvector (𝓕 := 𝓝 1 ⊓ 𝓟 (PairsOverPlace π ι)) (c := fun (m : Set.Iic a) z => (zC p (padicCyclotomicChar z.2 : ℤ_[p]ˣ) ^ m.1)⁻¹) (T := fun z => .mk' (fun (F : Γ → ℂ_[p]) e => z.2 • F (z.1⁻¹ * e)) fun _ _ => funext fun _ => smul_add z.2 ..)
    (s := fun z => (MulSemiringAction.toRingHom _ ℂ_[p] z.2).toMonoidHom) (fun z _ _ => funext fun _ => smul_mul' z.2 ..) (fun _ => .rfl) (fun v m => (h v m).filter_mono inf_le_left) m o
variable [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [NumberField K] [IsAlgClosure K κ] {j : P →* E} {π : E →* κ ≃ₐ[K] κ} {α : E →* MulAut P} (x : IsGaloisExtensionByGroup j π) (hα : ∀ e d, j (α e d) = e * j d * e⁻¹)
include x hα
omit [NumberField K] [IsAlgClosure K κ] hp in
theorem continuous_action_uncurry₃ : Continuous fun z : E × P => α z.1 z.2 := (x.1.isClosedEmbedding x.2.1).isInducing.continuous_iff.2 (.congr (by have := x.1; fun_prop) fun z => (hα z.1 z.2).symm)
theorem layer_matrices_simple_entries_weights (p2 : p ≠ 2) (sp : MonodromyTensorLemmas.E.IsProPSurfaceGroup₃ p P) (sq : MonodromyTensorLemmas.E.B.LayerTraceIsCurveCoefficient p j π) (O : OpenSubgroup P) : ∃ (Δ : Type) (_ : Group Δ) (_ : TopologicalSpace Δ) (_ : Pf Δ) (f : Δ →* E) (st : ∀ e, ∀ y ∈ O, α (f e) y ∈ O) (n : ℕ) (b : Basis (Fin (n + 1)) ℂ_[p] (additiveMapsSubmodule p (∅ : Set O)))
    (ρ : Δ →* Matrix _ _ ℚ_[p]) (R : Δ → End ℂ_[p] (additiveMapsSubmodule p (∅ : Set O))), Continuous f ∧ IsOpenMap f ∧ (∀ e, (∀ l y, (R e l).1 y = l.1 ⟨_, st e y y.2⟩) ∧ bc (ρ e) = ((R e).toMatrix b b)ᵀ) ∧
      ∀ ι (U : Subgroup Δ) (a m : ℕ) (σ : U →* Matrix (Fin m) (Fin m) ℂ_[p]), Submodule.span ℂ_[p] (Set.range σ) = ⊤ → MatrixEntrySpan σ ≤ MatrixEntrySpan (fun e : U => bc (ρ e)) ^ a → MatrixEntrySpan σ ≤ .span _ (FunctionsOfWeightAtMost ((π.comp f).comp U.subtype) ι a) := by
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, a, η, B, cf, o, m1, m2⟩ := sq O
  have st e y (m : y ∈ O) : α (f e) y ∈ O := ((m2 e).2.1 ⟨y, m⟩).elim fun z w => x.2.1 (w.trans (hα ..).symm) ▸ z.2
  obtain ⟨n, _, b, ρ, R, -, h⟩ := exists_basis_bc_eq_transpose_toMatrix (α := α.comp f) ((continuous_action_uncurry₃ x hα).comp (cf.prodMap continuous_id)) sp O st
  refine ⟨Δ, _, _, ‹_›, f, st, n, b, ρ, R, cf, M.isOpenMap_of_isOpen_range₄ cf o, fun e => ⟨(h e).1, (h e).2.1⟩, fun ι U k m τ s l => ?_⟩
  obtain ⟨_, ⟨η', e⟩, -, w⟩ := curve_action_continuous_rep_weight_le_one K (σ := σ.comp U.subtype) (a := (a ·)) (ρ := (η ·)) (fun i => ⟨(m1 i).1, fun z o => ⟨((m1 i).2 z o).1.preimage continuous_subtype_val, fun e e' => ((m1 i).2 z o).2 e e'⟩⟩) fun e => (m2 e).1
  obtain ⟨d, y, c, hc⟩ := a_ev (V := AbsoluteGenusZero.CurveHomProduct p C) (fun y : Σ i, Ge (C i) => .proj y.2 ∘ₗ Submodule.subtype _ ∘ₗ .proj y.1) fun l o => funext fun i => Subtype.ext (funext fun y => o ⟨i, y⟩)
  refine (matrixCoeff_le_pow_of_trace_mem (ρ := ((algebraMap _ ℂ_[p]).mapMatrix.toMonoidHom.comp ρ).comp U.subtype) (ρ' := ⟨⟨fun e => ((η' e⁻¹).toMatrix c c)ᵀ, by simp⟩, by simp [LinearMap.toMatrix_mul]⟩) ?_ s l).trans
    ((pow_le_pow_left' (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)) k).trans (span_ef_one_pow_le_span_ef _ ι k))
  · convert linear_comp_mem_matrixCoeff _ (LinearMap.trace _ _ ∘ₗ .mulLeft _ B ∘ₗ (toLin c c).toLinearMap ∘ₗ (transposeLinearEquiv ..).toLinearMap) using 2 with u
    refine (congrArg trace (h u).2.1).trans ((trace_transpose _).trans ((LinearMap.trace_eq_matrix_trace _ b _).symm.trans (((m2 u⁻¹).2.2 _ _ ⟨rfl, fun l v z o => ((h u).1 l z).trans (congrArg l.1 (Subtype.ext (x.2.1 ((hα ..).trans (by simp [o, mul_assoc])))))⟩).trans (by simp [e]))))
  convert w p2 ((π.comp f).comp U.subtype) (fun _ => rfl) ι (c i.1) _ (y i.2).2 using 2 with u
  simp [LinearMap.toMatrix_apply, hc, e]
omit x hα
theorem characterNorm_of_normToRationals (kk : NormToRationals) (te : MonodromyTensorLemmas.E.B.LayerRootLemma1) (ep : MonodromyTensorLemmas.E.B.LayerRootLemma2) : B.NormOfCharacter := by
  intro p hp K κ P E _ _ _ _ _ _ _ _ _ _ _ j π p2 x sp sq α hα G
  classical
  have := CuspidalExtension.profinite_openSubgroup G
  obtain ⟨d, t, c, c0, h⟩ := kk p K κ G (π.comp G.toSubgroup.subtype) p2 (x.2.2.1.comp continuous_subtype_val) (M.m_op x (G.toSubgroup.range_subtype.symm ▸ G.isOpen))
  refine ⟨d, t, c, c0, fun w θ cθ ⟨F, hF, eF⟩ => ?_⟩
  obtain ⟨I, u, g, rfl⟩ := Submodule.mem_span_set'.1 hF
  choose k O l y s h1 h2 h3 using fun i => (g i).2
  obtain ⟨O₀, le⟩ := Finite.exists_ge fun i : Σ i, Fin (k i) => O i.1 i.2
  obtain ⟨Δ, _, _, _, f, st, n, b, ρ, R, cf, fo, hR, ht⟩ := layer_matrices_simple_entries_weights x hα p2 sp sq O₀
  let ρ' : Δ →* Matrix _ _ ℂ_[p] := (algebraMap _ _).mapMatrix.toMonoidHom.comp ρ
  let δ := detMonoidHom.comp ρ'
  have hδ : ⇑δ ∈ MatrixEntrySpan ρ' ^ (n + 1) := (Fintype.card_fin (n + 1) ▸ a_det (entry_mem_matrixCoeff ρ') :)
  let Q (w : ℤ) (F : Δ → ℂ_[p]) (a b : ℕ) := w + b * (n + 1) = a ∧ ∃ g ∈ MatrixEntrySpan ρ' ^ a, ∀ᶠ e in 𝓝 1, F e * δ e ^ b = g e
  have qm {w w' F F' a a' b b'} : Q w F a b → Q w' F' a' b' → Q (w + w') (F * F') (a + a') (b + b') := fun ⟨a, g, m, o⟩ ⟨a', g', m', o'⟩ =>
    ⟨by push_cast; linarith, _, pow_add (MatrixEntrySpan ρ') _ _ ▸ Submodule.mul_mem_mul m m', (o.and o').mono fun e o => by rw [Pi.mul_apply, Pi.mul_apply, ← o.1, ← o.2]; ring⟩
  have q0 b : Q 0 1 ((n + 1) * b) b := ⟨by push_cast; ring, _, pow_mul (MatrixEntrySpan ρ') _ b ▸ Submodule.pow_mem_pow _ hδ b, .of_forall fun _ => one_mul _⟩
  have := O₀.toSubgroup.quotient_finite_of_isOpen O₀.isOpen
  have q1 i r : ∃ a b, Q (s i r) (fun e => l i r (α (f e ^ (s i r : ℤ)) (y i r))) a b := by
    obtain ⟨φ, hφ⟩ : ∃ φ : _ →ₗ[ℂ_[p]] ℂ_[p], ∀ᶠ e in 𝓝 1, l i r (α (f e) (y i r)) = φ (ρ' e) := by
      have tb := eventually_act_mul_inv_mem_openSubgroup (α := α.comp f) ((continuous_action_uncurry₃ x hα).comp (cf.prodMap continuous_id)) (O i r)
      by_cases m : y i r ∈ O i r
      swap
      · exact ⟨0, tb.mono fun e o => (h1 i r).2.1 _ fun m' => m (inv_mem_iff.1 ((mul_mem_cancel_left m').1 (o _)))⟩
      obtain ⟨N, N0, -, o⟩ := O₀.toSubgroup.exists_pow_mem_of_index_ne_zero O₀.toSubgroup.index_ne_zero_of_finite (y i r)
      refine ⟨(N : ℂ_[p])⁻¹ • .proj ⟨_, o⟩ ∘ₗ Submodule.subtype _ ∘ₗ LinearMap.applyₗ ⟨(l i r ·), (h1 i r).1.comp continuous_subtype_val, fun a b => (h1 i r).2.2 _ (le ⟨i, r⟩ a.2) _ (le ⟨i, r⟩ b.2), nofun⟩ ∘ₗ (toLin b b).toLinearMap ∘ₗ (transposeLinearEquiv ..).toLinearMap,
        tb.mono fun e v => (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 N0.ne')).2 ?_⟩
      have := congrArg Multiplicative.toAdd (map_pow (MonoidHom.mk' (fun a : O i r => Multiplicative.ofAdd (l i r a)) fun a b => (h1 i r).2.2 _ a.2 _ b.2) ⟨_, (mul_mem_cancel_right (inv_mem m)).1 (v _)⟩ N)
      exact ((nsmul_eq_mul ..).symm.trans this.symm).trans (.symm (by simp [show ρ' e = _ from (hR e).2, (hR e).1]; rfl))
    obtain o | o := Int.units_eq_one_or (s i r) <;> rw [o]
    · exact ⟨1, 0, by simp, _, (pow_one (MatrixEntrySpan ρ')).ge (linear_comp_mem_matrixCoeff ρ' φ), by simpa using hφ⟩
    refine ⟨n, 1, by simp, _, Submodule.span_le.2 (Set.range_subset_iff.2 fun z => ?_) (linear_comp_mem_matrixCoeff (fun e => (ρ' e).adjugate) φ), ((continuous_inv.tendsto' 1 1 inv_one).eventually hφ).mono fun e o => ?_⟩
    · simp only [adjugate_fin_succ_eq_det_submatrix]
      exact Submodule.smul_mem _ _ (Fintype.card_fin n ▸ a_det (σ := fun e => (ρ' e).submatrix z.2.succAbove z.1.succAbove) fun _ _ => entry_mem_matrixCoeff ρ' _ _ :)
    rw [← mul_one (adjugate _), ← map_one ρ', ← mul_inv_cancel e, map_mul ρ', ← mul_assoc, adjugate_mul, smul_one_mul, map_smul, ← o]
    simp [δ, mul_comm]
  choose a₀ b₀ q2 using fun i => show ∃ a b, Q w ((g i).1 ∘ f) a b by
    obtain ⟨a, b, e, v, m, o⟩ := Finset.univ.cons_induction (motive := fun S => ∃ a b, Q (∑ r ∈ S, s i r) (∏ r ∈ S, fun e => l i r (α (f e ^ (s i r : ℤ)) (y i r))) a b) ⟨_, _, q0 0⟩ fun r S _ ⟨_, _, h⟩ => by
      rw [Finset.sum_cons, Finset.prod_cons]; exact (q1 i r).elim fun _ o => o.elim fun _ o => ⟨_, _, qm o h⟩
    exact ⟨a, b, h2 i ▸ e, v, m, (o.and ((cf.tendsto' 1 1 f.map_one).eventually (h3 i))).mono fun e o => by rw [← o.1, Function.comp_apply, o.2, Finset.prod_apply]⟩
  obtain ⟨B, hB⟩ := Finite.exists_le b₀
  choose a q3 using fun i => show ∃ a, Q w ((g i).1 ∘ f) a B from ⟨_, by simpa only [add_zero, mul_one, Nat.add_sub_of_le (hB i)] using qm (q2 i) (q0 (B - b₀ i))⟩
  obtain ⟨i₀⟩ : Nonempty (Fin I) := not_isEmpty_iff.1 fun _ => by simpa using eF 1
  choose v v1 v2 using fun i => (Nat.cast_injective ((q3 i).1.symm.trans (q3 i₀).1) ▸ q3 i : Q _ _ (a i₀) B).2
  obtain ⟨U, hU⟩ := HyperbolicCurves.exists_openSubgroup_of_eventually_nhds_one₂ ((eventually_all.2 v2).and ((cf.tendsto' 1 1 f.map_one).eventually (G.isOpen.mem_nhds G.one_mem)))
  let φ : U.toSubgroup →* G := (f.comp U.toSubgroup.subtype).codRestrict _ fun e => (hU e e.2).2
  have φo : IsOpenMap φ := (fo.comp U.isOpen.isOpenMap_subtype_val).codRestrict _
  let θ₂ := δ.comp U.toSubgroup.subtype ^ B
  have m1 : ⇑(θ.comp φ * θ₂) ∈ MatrixEntrySpan (ρ' ∘ (↑)) ^ a i₀ := by
    convert comp_mem_matrixCoeff_pow _ (sum_mem fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (u i) (v1 i)) using 1
    ext e
    simp [← (hU e e.2).1, eF, Finset.sum_mul, mul_assoc, θ₂, show (φ e).1 = f e from rfl]
  have m2 : ⇑θ₂ ∈ MatrixEntrySpan (ρ' ∘ (↑)) ^ ((n + 1) * B) := by rw [pow_mul]; convert Submodule.pow_mem_pow _ (comp_mem_matrixCoeff_pow _ hδ) B using 1; ext; simp [θ₂]
  have t0 e : θ₂ e ≠ 0 := ((Group.isUnit e).map θ₂).ne_zero
  have ch {a} {θ : U.toSubgroup →* ℂ_[p]} (m : ⇑θ ∈ MatrixEntrySpan (ρ' ∘ (↑)) ^ a) : (∃ L : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] L ∧ ∀ e, ∃ x ∈ L, θ e = x) ∧ ∀ ι, ∃ m : ℕ, HasWeightAtEmbedding ((π.comp f).comp U.toSubgroup.subtype) θ ι m := by
    obtain ⟨W, w1, w2⟩ := exists_fg_values_of_mem_matrixCoeff_pow (ρ := fun e : U.toSubgroup => ρ e) m
    obtain ⟨L, l1, l2⟩ := exists_finite_extension_containing_values θ w1 w2
    refine ⟨⟨L, l1, l2⟩, fun ι => by_contra fun o => one_ne_zero ((map_one θ).symm.trans (congrFun ((Submodule.span_le (p := ⊥)).2 ?_ (mem_span_weightAtMost_inter (W := ℂ_[p] ∙ ⇑θ) (fun v m => (eventually_smul_eq_of_values_in_finite_extension l1 l2).mono fun z q => ?_) (Submodule.mem_span_singleton_self _)
      (ht ι _ a 1 ((scalar _).toMonoidHom.comp θ) (top_unique fun M _ => (show M 0 0 • scalar _ (θ 1) = M by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => Subsingleton.elim (0, 0) i ▸ m)) (entry_mem_matrixCoeff _ 0 0)))) 1))⟩
    · rintro _ ⟨⟨r, q⟩, m⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
      exact smul_eq_zero_of_left (by_contra fun c0 => o ⟨r, c, c0, (eventually_inf_principal.1 q).mono fun z q m => by
        simpa [mul_comm c, -map_mul] using (congrFun ((eq_inv_smul_iff₀ (pow_ne_zero _ ((padicCyclotomicChar z.2).isUnit.map (zC p)).ne_zero)).1 (q m)) z.1).symm⟩) _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
    exact Submodule.mem_span_singleton.2 ⟨z.2 • c * θ z.1⁻¹, funext fun e => (((smul_mul' z.2 ..).trans (congrArg _ ((q _).trans (map_mul ..)))).trans (mul_assoc ..).symm).symm⟩
  obtain ⟨⟨L, _, l1⟩, w1⟩ := ch m1
  obtain ⟨⟨L', _, l2⟩, w2⟩ := ch m2
  refine h w θ (L ⊔ L') cθ inferInstance (mem_of_superset (map_one φ ▸ φo.range_mem_nhds 1) (Set.range_subset_iff.2 fun e => ?_)) (fun ι => ?_) fun T V o => ?_
  · obtain ⟨x, a, b⟩ := l1 e
    obtain ⟨x', a', b'⟩ := l2 e
    exact ⟨x / x', div_mem (le_sup_left (a := L) a) (le_sup_right (a := L) a'), (eq_div_of_mul_eq (t0 e) b).trans (b' ▸ (map_div₀ (algebraMap _ ℂ_[p]) x x').symm)⟩
  · obtain ⟨m, b, b0, q⟩ := w1 ι
    obtain ⟨m', b', b1, q'⟩ := w2 ι
    refine ⟨m - m', b / b', div_ne_zero b0 b1, mem_of_superset ((show Prod.map φ id 1 = (1 : G × padicAbsGaloisGroup p) from Prod.ext (map_one φ) rfl) ▸ (φo.prodMap .id).image_mem_nhds (q.and q') :) ?_⟩
    rintro _ ⟨z, ⟨q, q'⟩, rfl⟩ o
    refine .trans ?_ ((congrArg₂ (· / ·) (q o) (q' o)).trans ((mul_div_mul_comm ..).trans (congrArg₂ (· * ·) (by simp [_root_.zpow_sub, div_eq_mul_inv]) (map_div₀ (MulSemiringAction.toRingHom _ ℂ_[p] z.2) ..).symm)))
    rw [MonoidHom.mul_apply, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (t0 _)]; rfl
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have := Algebra.IsAlgebraic.trans ℚ K κ
  obtain ⟨S, hS⟩ := (ep p K κ P E j π p2 x (.inr sp) (te p K κ P E j π p2 x (.inr sp) sq)).1 O₀ T _ (G.isOpen.isOpenMap_subtype_val.image_mem_nhds (x := (1 : G)) (inter_mem o (map_one φ ▸ φo.range_mem_nhds 1)))
  obtain ⟨A, a1, a2⟩ := exists_valuationSubring_ne_top_superset S
  obtain ⟨γ, q, q1, -, q2, hγ⟩ := hS A a1 a2
  obtain ⟨ι⟩ : Nonempty (Qb p →+* ℂ) := nonempty_padicAlgClosure_ringEquiv_complex.map (·.toRingHom)
  refine ⟨γ, ι, q, q1, q2, fun τ m => ?_⟩
  obtain ⟨_, ⟨_, ⟨m, e, rfl⟩, rfl⟩, r1, r2⟩ := hγ τ m
  have pw (a : ℕ) : ∀ z ∈ {β : ℂ_[p] | ∃ x ≠ 0, x ᵥ* ρ' e = β • x} ^ a, ∃ β : Qb p, z = algebraMap _ _ β ∧ ‖ι β‖ ^ 2 = q ^ a := a.rec (fun z o => ⟨1, o.trans (map_one _).symm, by simp⟩) fun a i => by
    rintro _ ⟨z, o, β, ⟨v, v0, hv⟩, rfl⟩
    obtain ⟨z, rfl, hz⟩ := i z o
    have β0 : β ≠ 0 := fun o => v0 (by simpa [o, ← map_mul] using congrArg (· ᵥ* ρ' e.1⁻¹) hv)
    rw [show ρ' e = _ from (hR e).2, vecMul_transpose, ← b.equivFun.apply_symm_apply v, Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr, ← Finsupp.coe_smul, ← map_smul] at hv
    obtain ⟨β', e1, e2⟩ := r2 β⁻¹ ⟨_, (b.equivFun.symm v).2, fun o => v0 (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext o)), fun y y' o => (eq_inv_mul_iff_mul_eq₀ β0).2
      ((congrArg (·.1 y) (b.repr.injective (DFunLike.coe_injective hv))).symm.trans (((hR e).1 _ y).trans (congrArg _ (Subtype.ext (x.2.1 ((hα ..).trans o.symm))))))⟩
    exact ⟨z * β'⁻¹, by rw [map_mul, map_inv₀, ← show β⁻¹ = algebraMap _ _ β' from e1, inv_inv], by rw [map_mul, norm_mul, mul_pow, hz, map_inv₀, norm_inv, inv_pow, inv_eq_of_mul_eq_one_right (e2 ι), pow_succ]⟩
  obtain ⟨β, b1, b2⟩ := pw _ _ (character_mem_eigenvalues_pow (ρ'.comp U.toSubgroup.subtype) m1 e)
  obtain ⟨β', b3, b4⟩ := pw _ _ (character_mem_eigenvalues_pow (ρ'.comp U.toSubgroup.subtype) m2 e)
  exact ⟨_, m, r1, β / β', (eq_div_of_mul_eq (t0 e) b1).trans (b3 ▸ (map_div₀ ..).symm), by
    rw [map_div₀, norm_div, div_pow, b2, b4, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by positivity), ← (q3 i₀).1]; congr 1; push_cast; ring⟩
end ProPGrothendieck.MonodromyTensorLemmas.A
