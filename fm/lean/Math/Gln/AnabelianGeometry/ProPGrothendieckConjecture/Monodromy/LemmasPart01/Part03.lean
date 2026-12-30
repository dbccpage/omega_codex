import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.TangentMaps

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Filter Topology Module Matrix ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MarkedExtensions₂.B
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open Submodule in
theorem matrixCoeff_le_pow_of_trace_mem {C Γ n k m : Type} [Field C] [CharZero C] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] [Monoid Γ] {a : ℕ} {ρ : Γ →* Matrix n n C} {ρ' : Γ →* Matrix k k C} {σ : Γ →* Matrix m m C} (t : (fun e => (ρ e).trace) ∈ MatrixEntrySpan ρ') (s : span C (Set.range σ) = ⊤) (h : MatrixEntrySpan σ ≤ MatrixEntrySpan ρ ^ a) : MatrixEntrySpan σ ≤ MatrixEntrySpan ρ' ^ a := by
  replace t : (fun e => (kp ρ a e).trace) ∈ MatrixEntrySpan ρ' ^ a := (funext fun e => Fintype.sum_pow _ a : (fun e => (ρ e).trace) ^ a = _) ▸ pow_mem_pow _ t a
  rw [← ce_kp_eq_ce_pow] at h t ⊢
  generalize kp ρ a = ρ, kp ρ' a = ρ' at t h
  let A := MonoidAlgebra.lift C _ Γ ρ
  let A' := MonoidAlgebra.lift C _ Γ ρ'
  let B := MonoidAlgebra.lift C _ Γ σ
  let φ : Dual C (MonoidAlgebra C Γ) →ₗ[C] Γ → C := .pi fun e => LinearMap.applyₗ (.single e 1)
  have φ0 f g (o : φ f = φ g) : f = g := MonoidAlgebra.lhom_ext' fun e => LinearMap.ext_ring (congrFun o e)
  have q {k : Type} [Fintype k] [DecidableEq k] (ρ : Γ →* Matrix k k C) : MatrixEntrySpan ρ = (span C (Set.range fun x : k × k => entryLinearMap C C x.1 x.2 ∘ₗ (MonoidAlgebra.lift C _ Γ ρ).toLinearMap)).map φ := by
    rw [map_span, ← Set.range_comp]; exact congrArg (span C <| Set.range ·) (funext fun x => funext fun e => by simp [φ])
  obtain ⟨f, f1, f2⟩ := (q _).le t
  obtain rfl := φ0 f (traceLinearMap _ C C ∘ₗ A.toLinearMap) (f2.trans (funext fun e => by simp [φ, A]))
  rw [q, q] at h ⊢
  refine Submodule.map_mono (span_le.2 (Set.range_subset_iff.2 fun i => mem_span_of_iInf_ker_le_ker fun x o => congrFun₂ (?_ : B x = 0) i.1 i.2))
  replace o : A' x = 0 := Matrix.ext fun i j => (mem_iInf _).1 o (i, j)
  refine ext_iff_trace_mul_right.2 fun y => ?_
  obtain ⟨y, rfl⟩ : y ∈ B.toLinearMap.range := (span_le (p := B.toLinearMap.range)).2 (Set.range_subset_iff.2 fun e => ⟨.single e 1, by simp [B]⟩) (s.ge trivial)
  obtain ⟨N, z⟩ := a_nil (x := A (x * y)) fun i => by
    simpa using (span_le (p := (LinearMap.applyₗ ((x * y) ^ (i + 1))).ker)).2 (Set.range_subset_iff.2 fun j => congrFun₂ (show A' ((x * y) ^ (i + 1)) = 0 by simp [o]) j.1 j.2) f1
  rw [zero_mul, trace_zero]
  refine (isNilpotent_trace_of_isNilpotent ⟨N, Matrix.ext fun i j => ?_⟩).eq_zero
  simpa using (span_le (p := (LinearMap.applyₗ ((x * y) ^ N)).ker)).2 (Set.range_subset_iff.2 fun i => congrFun₂ ((map_pow A _ N).trans z) i.1 i.2) ((map_le_map_iff_of_injective φ0 ..).1 h (subset_span ⟨(i, j), rfl⟩))
theorem exists_linear_extension_restrict {C V : Type} [Field C] [AddCommGroup V] [Module C V] (S : Submodule C V) : ∃ Φ : End C V →ₗ[C] End C S, ∀ X h, Φ X = X.restrict h :=
  let ⟨q, o⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype; ⟨LinearMap.llcomp C _ _ _ q ∘ₗ LinearMap.lcomp C _ S.subtype, fun _ h => LinearMap.ext fun v => LinearMap.congr_fun o ⟨_, h v v.2⟩⟩
theorem exists_valuationSubring_ne_top_superset {κ : Type} [Field κ] [CharZero κ] [Algebra.IsAlgebraic ℚ κ] (c : Finset κ) : ∃ A ≠ (⊤ : ValuationSubring κ), ↑c ⊆ (A : Set κ) := by
  have := IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := κ).2 ‹_›
  obtain ⟨N, N0, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ c
  obtain ⟨l, l1, l2⟩ := (N.natAbs + 1).exists_infinite_primes
  have := Fact.mk l2
  let ι : κ →ₐ[ℚ] Qb l := IsAlgClosed.lift
  have k (n : ℤ) : ‖(n : Qb l)‖ < 1 ↔ ↑l ∣ n := by rw [← map_intCast (algebraMap ℚ_[l] (Qb l)), norm_algebraMap', Padic.norm_intCast_lt_one_iff]
  refine ⟨NormedField.valuation.valuationSubring.comap ι.toRingHom, fun o => ?_, fun x m => ?_⟩
  · have : ‖ι (l : ℤ)⁻¹‖ ≤ 1 := o.ge (ValuationSubring.mem_top _)
    rw [map_inv₀, map_intCast, norm_inv, inv_le_one₀ (by simp [l2.ne_zero])] at this
    exact this.not_gt ((k l).2 dvd_rfl)
  have : ‖ι (N • x)‖ ≤ 1 := (Valuation.integer.integers NormedField.valuation).mem_of_integral ((h x m).map (ι.restrictScalars ℤ)).tower_top
  rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul] at this
  exact (le_mul_of_one_le_left (norm_nonneg (ι x)) (not_lt.1 fun o => (Nat.le_of_dvd (Int.natAbs_pos.2 N0) (Int.natCast_dvd.1 ((k N).1 o))).not_gt l1)).trans this
variable {p : ℕ} [hp : Fact p.Prime]
theorem a_tau : ∃ τ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], ∀ q, τ (algebraMap _ _ q) = q := ((Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)).imp fun _ => LinearMap.congr_fun
theorem exists_finite_extension_containing_values {Γ : Type} [Monoid Γ] (θ : Γ →* ℂ_[p]) {W : Submodule ℚ_[p] ℂ_[p]} (f : W.FG) (h : ∀ e, θ e ∈ W) : ∃ L : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] L ∧ ∀ e, ∃ x ∈ L, θ e = x := by
  let i := (IsScalarTower.toAlgHom ℚ_[p] (Qb p) ℂ_[p]).toLinearMap
  obtain ⟨t, ht⟩ := Submodule.fg_of_fg_map_injective i (algebraMap (Qb p) ℂ_[p]).injective (f.of_le (W.map_comap_le i))
  refine ⟨.adjoin _ t, IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _, fun e => ?_⟩
  obtain ⟨x, o⟩ := (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure (Qb p) ℂ_[p])).le (mem_algebraicClosure_iff'.2 (isIntegral_of_smul_mem_submodule (.span ℚ_[p] (Set.range θ))
    (fun o => one_ne_zero (o.le (Submodule.subset_span ⟨1, map_one θ⟩))) (f.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 h))) (θ e) fun _ m => (Submodule.span_le (p := .comap (LinearMap.mulLeft ℚ_[p] (θ e)) (.span _ (Set.range θ)))).2
      (Set.range_subset_iff.2 fun y => Submodule.subset_span ⟨e * y, map_mul ..⟩) m).tower_top)
  exact ⟨x, (Submodule.span_le (p := (IntermediateField.adjoin ℚ_[p] (t : Set (Qb p))).toSubmodule)).2 (IntermediateField.subset_adjoin _ _) (ht.ge (show i x ∈ W from (show i x = θ e from o) ▸ h e)), o.symm⟩
theorem exists_fg_values_of_mem_matrixCoeff_pow {Γ n : Type} {ρ : Γ → Matrix n n ℚ_[p]} {a : ℕ} {f} (h : f ∈ MatrixEntrySpan (bc <| ρ ·) ^ a) : ∃ W : Submodule ℚ_[p] ℂ_[p], W.FG ∧ ∀ e, f e ∈ W := by
  let S : Subalgebra ℂ_[p] (Γ → ℂ_[p]) :=
    { carrier := {f | ∃ W : Submodule ℚ_[p] ℂ_[p], W.FG ∧ ∀ e, f e ∈ W}
      mul_mem' := fun ⟨W, a, b⟩ ⟨W', c, d⟩ => ⟨_, a.mul c, fun e => Submodule.mul_mem_mul (b e) (d e)⟩
      add_mem' := fun ⟨W, a, b⟩ ⟨W', c, d⟩ => ⟨_, a.sup c, fun e => Submodule.add_mem_sup (b e) (d e)⟩
      algebraMap_mem' c := ⟨_, Submodule.fg_span_singleton c, fun _ => Submodule.mem_span_singleton_self c⟩ }
  exact Submodule.pow_induction_on_left (C := (· ∈ S)) _ S.algebraMap_mem (fun _ _ => add_mem) (fun _ m _ => mul_mem ((Submodule.span_le (p := S.toSubmodule)).2 (Set.range_subset_iff.2 fun _ =>
    ⟨_, Submodule.fg_span_singleton 1, fun _ => Submodule.mem_span_singleton.2 ⟨_, (Algebra.algebraMap_eq_smul_one _).symm⟩⟩) m)) h
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
theorem a_rho {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : Set G} (fD : D.Finite) (d : ∀ V : Subgroup G, IsClosed (V : Set G) → D ⊆ V → ∀ y, y ∈ V) (k : Γ →* Monoid.End G) (c : Continuous fun z : Γ × G => k z.1 z.2)
    {H : Submodule ℂ_[p] (G → ℂ_[p])} (h : ↑H = AbsoluteGenusZero.PadicComplexHoms p (∅ : Set G)) : ∃ (n : ℕ) (x : Fin n → G) (b : Basis (Fin n) ℂ_[p] H) (ρ : Γ →* Matrix (Fin n) (Fin n) ℚ_[p]) (R : Γ → End ℂ_[p] H), Continuous ρ ∧ ∀ e, (∀ l y, (R e l).1 y = l.1 (k e y)) ∧
      bc (ρ e) = ((R e).toMatrix b b)ᵀ ∧ ∀ i j, bc (ρ e) i j = (b i).1 (k e (x j)) := by
  have w (l : H) (W : AddSubgroup ℂ_[p]) (cl : IsClosed (W : Set ℂ_[p])) : (∀ y ∈ D, l.1 y ∈ W) → ∀ y, l.1 y ∈ W := d (W.toSubgroup.comap (.mk' (Multiplicative.ofAdd ∘ l.1) (h.le l.2).2.1)) (cl.preimage (h.le l.2).1)
  have := fD.to_subtype
  have := FiniteDimensional.of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] ((↑) : D → G) ∘ₗ H.subtype) ((injective_iff_map_eq_zero _).2 fun l o => Subtype.ext (funext (w l ⊥ isClosed_singleton fun y m => congrFun o ⟨y, m⟩)))
  obtain ⟨n, x, b, hb⟩ := a_ev (fun y => LinearMap.proj y ∘ₗ H.subtype) fun l o => Subtype.ext (funext o)
  obtain ⟨τ, hτ⟩ := a_tau (p := p)
  have ct (l : H) : Continuous (τ <| l.1 ·) := by
    have := FiniteDimensional.span_of_finite ℚ_[p] (fD.image l.1)
    exact (τ.domRestrict (.span _ (l.1 '' D))).continuous_of_finiteDimensional.comp ((h.le l.2).1.subtype_mk (w l (Submodule.span ℚ_[p] (l.1 '' D)).toAddSubgroup (Submodule.closed_of_finiteDimensional _) fun y m => Submodule.subset_span ⟨y, m, rfl⟩))
  have q i : ∀ y, algebraMap _ _ (τ ((b i).1 y)) = (b i).1 y := congrFun (congrArg Subtype.val (b.ext_elem (x := ⟨_, h.ge ⟨(continuous_algebraMap _ _).comp (ct _), fun y z => by simp [(h.le (b i).2).2.1], by simp⟩⟩) fun j => (hb _ j).trans (by
    show algebraMap _ _ (τ ((LinearMap.proj (x j) ∘ₗ H.subtype) (b i))) = _
    rw [← hb]; simp [Finsupp.single_apply, apply_ite, show τ 1 = 1 by simpa using hτ 1])))
  choose R hR using fun e => (⟨(LinearMap.funLeft _ _ (k e)).restrict fun l m => h.ge ⟨(h.le m).1.comp (c.comp (.prodMk_right e)), fun y z => (congrArg l (map_mul (k e) y z)).trans ((h.le m).2.1 _ _), nofun⟩, fun _ _ => rfl⟩ :
    ∃ R : End ℂ_[p] H, ∀ l y, (R l).1 y = l.1 (k e y))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Γ → Matrix (Fin n) (Fin n) ℚ_[p], ∀ e i j, ρ e i j = τ ((b i).1 (k e (x j))) := ⟨_, fun _ _ _ => rfl⟩
  have u e i j : bc (ρ e) i j = (b i).1 (k e (x j)) := (congrArg _ (hρ ..)).trans (q ..)
  have t e : (ρ e).map (algebraMap _ _) = ((R e).toMatrix b b)ᵀ := Matrix.ext fun i j => (u e i j).trans (by rw [transpose_apply, LinearMap.toMatrix_apply, hb, ← hR]; rfl)
  have i := Matrix.map_injective (m := Fin n) (n := Fin n) (algebraMap ℚ_[p] ℂ_[p]).injective
  exact ⟨n, x, b, ⟨⟨ρ, i ((t 1).trans (by simp [show R 1 = 1 by ext; simp [hR]]))⟩, fun e e' => i ((t _).trans (by simp only [show R (e * e') = R e' * R e by ext; simp [hR], Matrix.map_mul, t, LinearMap.toMatrix_mul, transpose_mul]))⟩, R,
    continuous_matrix fun i j => ((ct _).comp (c.comp (.prodMk_left _))).congr fun e => (hρ e i j).symm, fun e => ⟨hR e, t e, u e⟩⟩
variable {P : Type} [Group P] [TopologicalSpace P] [Pf P] {α : Γ →* MulAut P} (c : Continuous fun z : Γ × P => α z.1 z.2)
include c in
theorem eventually_act_mul_inv_mem_openSubgroup (O : OpenSubgroup P) : ∀ᶠ e in 𝓝 1, ∀ y, α e y * y⁻¹ ∈ O :=
  (isCompact_univ.eventually_forall_of_forall_eventually (P := fun e y => α e y * y⁻¹ ∈ O) fun d _ => (O.isOpen.preimage (c.mul continuous_snd.inv)).mem_nhds (by simp)).mono fun _ o y => o y trivial
include c in
theorem exists_basis_bc_eq_transpose_toMatrix (sp : E.IsProPSurfaceGroup₃ p P) (O : OpenSubgroup P) (st : ∀ e, ∀ y ∈ O, α e y ∈ O) : ∃ (n : ℕ) (x : Fin (n + 1) → O) (b : Basis (Fin (n + 1)) ℂ_[p] (additiveMapsSubmodule p (∅ : Set O))) (ρ : Γ →* Matrix _ _ ℚ_[p]) (R : Γ → End ℂ_[p] (additiveMapsSubmodule p (∅ : Set O))),
    Continuous ρ ∧ ∀ e, (∀ l y, (R e l).1 y = l.1 ⟨_, st e y y.2⟩) ∧ bc (ρ e) = ((R e).toMatrix b b)ᵀ ∧ ∀ i j, bc (ρ e) i j = (b i).1 ⟨_, st e _ (x j).2⟩ := by
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  obtain ⟨r, g, a, b, s⟩ := id sp
  let S : CuspidalExtension.ProPSurfaceGroup p g 0 P := ⟨a, b, Fin.elim0, r, by simpa [CuspidalExtension.rel, rel] using s.2.1, fun D _ _ o x y z r => by simpa [funext_iff] using s.2.2 D o x y (by simpa [CuspidalExtension.rel, rel] using r)⟩
  obtain ⟨G, g1, g2, g3⟩ := VirtuallySolubleAction.exists_finite_topological_generators (z := Sum.elim a b) (fun V o m y => o.closure_subset_iff.2 ((Subgroup.closure_le V).2 (by rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩); exacts [m (.inl i), m (.inr i), i.elim0])) (S.dense y)) O.isOpen
  obtain ⟨n, x, b, h⟩ := a_rho (G := O) (H := additiveMapsSubmodule p ∅) (g1.preimage Subtype.val_injective.injOn) (fun V o m y => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (g3 (V.map O.toSubgroup.subtype) (O.isClosed.isClosedMap_subtype_val _ o) (fun z w => ⟨⟨z, g2 w⟩, m w, rfl⟩) y.2))
    ⟨⟨fun e => .mk' (fun y => ⟨_, st e y y.2⟩) fun _ _ => Subtype.ext (map_mul ..), MonoidHom.ext fun y => Subtype.ext (congrArg (· y.1) (map_one α))⟩, fun a b => MonoidHom.ext fun y => Subtype.ext (congrArg (· y.1) (map_mul α a b))⟩ ((c.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _) rfl
  have := E.fd_ne (.inr sp) O
  cases n
  · exact b.index_nonempty.elim (·.elim0)
  exact ⟨_, x, b, h⟩
end ProPGrothendieck.MonodromyTensorLemmas.A
