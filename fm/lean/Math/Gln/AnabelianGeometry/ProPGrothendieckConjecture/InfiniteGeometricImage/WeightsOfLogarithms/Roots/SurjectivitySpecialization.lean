import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.UnitCocycle

noncomputable section
namespace ProPGrothendieck.SO.F
open Module MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Filter Topology
open scoped MvPowerSeries.WithPiTopology
section
variable {R R' U : Type} [CommRing R] [CommRing R']
theorem tr_map (φ : R →+* R') (κ : U → U) (l : List R) (c : U → R) : φ ∘ trF (· ∘ κ) l c = trF (· ∘ κ) (l.map φ) (φ ∘ c) := by
  induction l with
  | nil => rfl
  | cons a l i => exact funext fun y => (map_sub φ _ _).trans (congrArg₂ (· - ·) (congrFun i _) ((map_mul φ _ _).trans (congrArg (φ a * ·) (congrFun i y))))
theorem tr_lin {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (π : M →ₗ[R] N) {f : M → M} {g : N → N} (h : ∀ v, π (f v) = g (π v)) (l : List R) (v) : π (trF f l v) = trF g l (π v) := by
  induction l with
  | nil => rfl
  | cons a l i => exact (map_sub π _ _).trans (by rw [h, map_smul, show π (List.foldr _ _ _) = _ from i]; rfl)
theorem tr_prod {M : Type} [AddCommGroup M] [Module R M] (f : End R M) (l : List R) (v) : trF f l v = Polynomial.aeval f (l.map fun a => Polynomial.X - Polynomial.C a).prod v := by
  induction l with
  | nil => simp [trF]
  | cons a l i => rw [List.map_cons, List.prod_cons, map_mul, End.mul_apply, ← i]; simp [trF]
end
variable {p h : ℕ} [Fact p.Prime] {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U] {x : Fin h ⊕ Fin h → U}
  (pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p U) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr))
include pp sf
theorem tr_z {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {ψ : U →* R} {c} (m : c ∈ ContinuousTwistedCocycles ψ) (z : ∀ i, c (x i) = 0) : c = 0 :=
  have a := mem_Zc_iff_continuous_cocycle.1 m
  funext (SurfaceGroupOuterActions.M.mk_dense pp sf ⟨⟨⟨{y | c y = 0}, fun (u : c _ = 0) (v : c _ = 0) => show c _ = 0 by rw [a.2, u, v]; simp⟩, twistedCocycle_one a.2⟩, fun (u : c _ = 0) => show c _ = 0 by rw [twistedCocycle_inv a.2, u]; simp⟩
    (isClosed_eq a.1 continuous_const) (by rintro (i | i) <;> exact z _))
section
variable {ψ : U →* ℂ_[p]} {κ : U → U} (cκ : Continuous κ) (mκ : ∀ u v, κ (u * v) = κ u * κ v) (e : ∀ y, ψ (κ y) = ψ y)
include cκ mκ e
theorem tr_nil (n : ∀ c ∈ ContinuousTwistedCocycles ψ, ∃ n, (fun d => d ∘ κ - d)^[n] c = 0) : ∀ c ∈ ContinuousTwistedCocycles ψ, trF (· ∘ κ) (List.replicate (h + h) (1 : ℂ_[p])) c = 0 := fun c m => by
  let K : End ℂ_[p] (ContinuousTwistedCocycles ψ) := (LinearMap.funLeft _ _ κ).restrict fun _ => comp_mem_continuousTwistedCocycles₂ cκ mκ e
  have i : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles ψ).subtype) := (injective_iff_map_eq_zero _).2 fun c z => Subtype.ext (tr_z pp sf c.2 (congrFun z))
  have := Module.Finite.of_injective _ i
  have : IsNilpotent (K - 1) := End.isNilpotent_iff_of_finite.2 fun c => (n c c.2).imp fun n o => Subtype.ext (.trans (by
    clear o
    induction n with
    | zero => rfl
    | succ n i => rw [pow_succ', End.mul_apply, Function.iterate_succ_apply', ← i]; rfl) o)
  have z := (K - 1).aeval_self_charpoly
  rw [this.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at z
  refine (tr_lin (ContinuousTwistedCocycles ψ).subtype (f := K) (fun _ => rfl) _ ⟨c, m⟩).symm.trans ?_
  rw [tr_prod, List.map_replicate, List.prod_replicate, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one, pow_eq_zero_of_le (by simpa using LinearMap.finrank_le_finrank_of_injective i) z]
  rfl
theorem tr_spl {r : ℕ} {τ : Fin r → ℂ_[p]} (n : ∀ A a, IsActionOnCohomology ψ κ A → LinearMap.det (a • 1 - A) = ∏ i, (a - τ i)) : (∀ c ∈ ContinuousTwistedCocycles ψ, trF (· ∘ κ) (1 :: List.ofFn τ) c = 0) ∧
    ∀ i, ¬ ContinuousTwistedCocycles ψ ≤ (ContinuousTwistedCocycles ψ).map (LinearMap.funLeft _ _ κ - τ i • 1 : End ℂ_[p] _) ⊔ TwistedCoboundaries ψ := by
  let K : End ℂ_[p] (ContinuousTwistedCocycles ψ) := (LinearMap.funLeft _ _ κ).restrict fun _ => comp_mem_continuousTwistedCocycles₂ cκ mκ e
  have := Module.Finite.of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles ψ).subtype) ((injective_iff_map_eq_zero _).2 fun c z => Subtype.ext (tr_z pp sf c.2 (congrFun z)))
  have b : ∀ c ∈ TwistedCoboundaries ψ, c ∘ κ = c := fun c m => let ⟨s, o⟩ := Submodule.mem_span_singleton.1 m; o ▸ funext fun y => by simp [e]
  let A : End ℂ_[p] (IR.TwistedFirstCohomology ψ) := Submodule.mapQ _ _ K fun c m => show c.1 ∘ κ ∈ TwistedCoboundaries ψ by rw [b c.1 m]; exact m
  replace n := fun a => n A a fun c => ⟨K c, rfl, rfl⟩
  have : Module.Free ℂ_[p] (IR.TwistedFirstCohomology ψ) := .of_divisionRing _ _
  refine ⟨fun c m => ?_, fun i o => ?_⟩
  · have z := A.aeval_self_charpoly
    rw [show A.charpoly = ((List.ofFn τ).map fun a => Polynomial.X - Polynomial.C a).prod from Polynomial.funext fun a => by
      rw [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one, n, List.map_ofFn, List.prod_ofFn, Polynomial.eval_prod]; simp] at z
    have := (tr_lin (Submodule.mkQ _) (f := K) (g := A) (fun _ => rfl) _ ⟨c, m⟩).trans ((tr_prod ..).trans (DFunLike.congr_fun z _))
    have := b (trF K (List.ofFn τ) ⟨c, m⟩).1 ((Submodule.Quotient.mk_eq_zero ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ))).1 this)
    rw [show (trF K (List.ofFn τ) ⟨c, m⟩).1 = _ from tr_lin (ContinuousTwistedCocycles ψ).subtype (f := K) (g := (· ∘ κ)) (fun _ => rfl) _ _] at this
    exact sub_eq_zero.2 (this.trans (one_smul _ _).symm)
  refine ((LinearMap.isUnit_iff_isUnit_det _).1 ((LinearMap.isUnit_iff_range_eq_top _).2 (LinearMap.range_eq_top.2 ((Submodule.mkQ_surjective _).forall.2 fun c => ?_)))).ne_zero ((n (τ i)).trans (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)))
  obtain ⟨_, ⟨w, m, rfl⟩, b, u, e⟩ := Submodule.mem_sup.1 (o c.2)
  rw [eq_sub_of_add_eq' e] at u
  exact ⟨-Submodule.mkQ _ ⟨w, m⟩, .trans (by rw [map_neg, LinearMap.sub_apply, neg_sub]; rfl) ((Submodule.Quotient.eq _ (y := K ⟨w, m⟩ - τ i • ⟨w, m⟩)).2 u).symm⟩
end
variable {I : Type} [Finite I]
omit pp sf in
theorem mvPowerSeries_eq_zero_of_torsion_points {f : MvPowerSeries I ℤ_[p]} (h : ∀ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous ev → (∃ n : ℕ, ∀ i, (1 + ev (X i)) ^ p ^ n = 1) → ev f = 0) : f = 0 := MvPowerSeries.ext fun d => by
  have := seriesVanishingAtTorsionPoints_holds p I Unit (fun _ => f) 1 (by simpa using h) d
  simpa [← norm_eq_zero, SenTheoryCharts.norm_zC₂] using this
variable {ψ : U →* MvPowerSeries I ℤ_[p]} (cψ : Continuous ψ)
omit pp sf [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U] [Finite I] in
theorem eval_comp_mem_cocycles₂ {c} (m : c ∈ ContinuousTwistedCocycles ψ) {ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (k : Continuous ev) : ev ∘ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp ψ) := mem_Zc_iff_continuous_cocycle.2 ⟨k.comp (mem_Zc_iff_continuous_cocycle.1 m).1, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩
omit [Finite I] in
theorem tr_on {ψ : U →* ℂ_[p]} {r} (hr : r = symplecticRow fun i => ψ (x i) - 1) {j} (n : r j ≠ 0) {c : _ → U → ℂ_[p]} (c1 : ∀ i, c i ∈ ContinuousTwistedCocycles ψ) (c2 : ∀ i l, c i (x l) = (if l = i then r j else 0) - if l = j then r i else 0) {G} (g : ∀ i, c i ∈ G) : ContinuousTwistedCocycles ψ ≤ G := fun z m => by
  have rz : ∑ i, r i * z (x i) = 0 := by
    have := twistedCocycle_rel (mem_Zc_iff_continuous_cocycle.1 m).2 (x ∘ .inl) (x ∘ .inr)
    rw [sf.2.1, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 m).2] at this
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) this.symm
    simp [hr, symplecticRow]; ring
  rw [sub_eq_zero.1 (tr_z pp sf (sub_mem m (sum_mem fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (z (x i) / r j) (c1 i))) fun l => ?_)]
  · exact sum_mem fun i _ => G.smul_mem _ (g i)
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, c2, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, div_mul_cancel₀ _ n, sub_sub_cancel]
  split_ifs
  · simp only [div_mul_comm (z _), div_mul_eq_mul_div, ← Finset.sum_div, rz, zero_div]
  · exact Finset.sum_const_zero
include cψ
omit [Finite I] in
theorem tr_ex {w} (h : SurfaceGroupOuterActions.mu (fun i => ψ (x i) - 1) w = 0) : ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w := by
  have : CompactSpace (MvPowerSeries I ℤ_[p]) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : TotallyDisconnectedSpace (MvPowerSeries I ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace (_ → ℤ_[p]))
  have : CompactSpace (⊤ : AddSubgroup (MvPowerSeries I ℤ_[p])) := isCompact_iff_compactSpace.1 isCompact_univ
  exact exists_cocycle_with_values₂ (A := ⊤) (fun _ _ _ => trivial) cψ (by
    simpa [Function.comp_def] using (WithPiTopology.continuous_C.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)))) pp sf
    (fun m => ⟨w m, trivial⟩) h
theorem exists_point_surjective_of_generic_surjective {j} (n : symplecticRow (fun i => ψ (x i) - 1) j ≠ 0) {κ : U → U} {τ : MvPowerSeries I ℤ_[p]} (o : ∀ c ∈ ContinuousTwistedCocycles ψ, ∃ b ≠ 0, ∃ a ∈ ContinuousTwistedCocycles ψ, ∃ β : MvPowerSeries I ℤ_[p], ∀ y, b * c y = a (κ y) - τ * a y + β * (ψ y - 1)) :
    ∃ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous ev ∧ ev (symplecticRow (fun i => ψ (x i) - 1) j) ≠ 0 ∧
      ContinuousTwistedCocycles (ev.toMonoidHom.comp ψ) ≤ (ContinuousTwistedCocycles (ev.toMonoidHom.comp ψ)).map (LinearMap.funLeft _ _ κ - ev τ • 1 : End ℂ_[p] _) ⊔ TwistedCoboundaries (ev.toMonoidHom.comp ψ) := by
  obtain ⟨r, hr⟩ : ∃ r, r = symplecticRow fun i => ψ (x i) - 1 := ⟨_, rfl⟩
  rw [← hr] at n ⊢
  choose c c1 c2 using fun i => tr_ex pp sf cψ (w := Pi.single i (r j) - Pi.single j (r i)) (by rw [mu_eq_symplecticRow_dotProduct, ← hr]; simp [mul_comm])
  choose b b0 a a1 β e using fun i => o _ (c1 i)
  obtain ⟨ev, k, n⟩ : ∃ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous ev ∧ ev (r j * ∏ i, b i) ≠ 0 := by
    by_contra! z
    exact mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => b0 i) (mvPowerSeries_eq_zero_of_torsion_points fun ev k _ => z ev k)
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at n
  refine ⟨ev, k, n.1, tr_on pp sf (r := ev ∘ r) (funext (by rintro (i | i) <;> simp [hr, symplecticRow])) n.1 (fun i => eval_comp_mem_cocycles₂ (c1 i) k) (fun i l => by
    rw [Function.comp_apply, show c i (x l) = _ from congrFun (c2 i) l]; simp [Pi.single_apply, apply_ite ev]) fun i => (Submodule.smul_mem_iff _ (n.2 i (Finset.mem_univ i))).1
      (Submodule.mem_sup.2 ⟨_, ⟨_, eval_comp_mem_cocycles₂ (a1 i) k, rfl⟩, _, Submodule.mem_span_singleton.2 ⟨ev (β i), rfl⟩, funext fun y => ?_⟩)⟩
  have q := congrArg ev (e i y)
  simp only [map_mul, map_add, map_sub, map_one] at q
  exact q.symm
end ProPGrothendieck.SO.F
