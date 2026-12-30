import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.AutomorphicLocus.LocusDimension
open ArtinSoluble.CA IsLocalRing Function Smo SerAux
variable {p : ℕ} [Fact p.Prime] {O R B σ ι : Type} [CommRing O] [CommRing R] [CommRing B]

theorem flat_quot {f : R →+* B} (h : f.Flat) {I : Ideal R} {J} (e : I.map f = J) :
    ∃ j : R ⧸ I →+* B ⧸ J, j.Flat ∧ ∀ a, j (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (f a) := by
  subst e
  refine ⟨Ideal.quotientMap (I.map f) f Ideal.le_comap_map, ?_, fun _ => rfl⟩
  algebraize [f]
  exact RingHom.flat_algebraMap_iff.2 (Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv)

variable [IsNoetherianRing R]

open MvPowerSeries in
theorem flat_of_series (j : R →+* B) (h : ∀ l (x : Fin l → B), ∃ (m : ℕ) (α : B →+* PS m R) (β : PS m R →+* B),
    (∀ a, α (j a) = C a) ∧ (∀ a, β (C a) = j a) ∧ ∀ i, β (α (x i)) = x i) : j.Flat := by
  let := j.toAlgebra
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} (z : ∑ i, j (f i) * x i = 0) => ?_
  obtain ⟨m, α, β, a, b, c⟩ := h l x
  obtain ⟨k, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (Fintype.linearCombination R f).ker)
  choose y hy using fun d => (Submodule.mem_span_range_iff_exists_fun R (x := fun i => coeff d (α (x i)))).1 (e.ge (by
    simpa [Fintype.linearCombination_apply, a, mul_comm] using congrArg (fun z => coeff d (α z)) z))
  obtain ⟨Y, hY⟩ : ∃ Y : Fin k → PS m R, ∀ d i, coeff d (Y i) = y d i := ⟨fun i d => y d i, fun _ _ => rfl⟩
  refine ⟨k, fun i a => g a i, fun a => β (Y a), fun i => ?_, fun a => by simpa [Fintype.linearCombination_apply, mul_comm] using e.le (Submodule.subset_span ⟨a, rfl⟩)⟩
  have : α (x i) = ∑ a, C (g a i) * Y a := MvPowerSeries.ext fun d => by simpa [hY, mul_comm] using (congrFun (hy d) i).symm
  rw [← c, this]; simp only [map_sum, map_mul, b]; rfl

theorem flat_var [IsCNL O] [Finite ι] {v : ι → σ} (inj : Injective v) (j : Ser O ι →ₐ[O] Ser O σ) (hj : ∀ k, j (Ser.X O k) = Ser.X O (v k)) : j.toRingHom.Flat := by
  have cnl (ι : Type) [Finite ι] : IsCNL (MvPowerSeries ι O) := {}
  obtain ⟨e, -⟩ := Ser.exists_equiv (O := O) (σ := ι)
  have : IsCNL (Ser O ι) := isCNL_of_surjective_of_nontrivial e.symm.toRingHom e.symm.surjective
  refine flat_of_series _ fun l x => ?_
  obtain ⟨s, hx, hv⟩ := ((Filter.eventually_all.2 fun i => inc_res (x i)).and (Filter.eventually_all.2 fun k => ev_mem (v k))).exists
  have hX {R τ : Type} [CommRing R] [Nontrivial R] (i : τ) : ¬ IsUnit (.X i : MvPowerSeries τ R) := by simp [MvPowerSeries.isUnit_iff_constantCoeff]
  have : IsLocalHom (algebraMap O (PS s.card (Ser O ι))) := ⟨fun a u => by simpa [MvPowerSeries.algebraMap_apply] using (u.map MvPowerSeries.constantCoeff).map (Ser.const O)⟩
  obtain ⟨β, βC, βX⟩ := Smo.ev ((res O s).comp j).toRingHom (maximalIdeal _) (fun i => .X (s.equivFin.symm i)) fun _ => hX _
  have (i : σ) : ∃ a ∈ maximalIdeal (PS s.card (Ser O ι)), (∀ k, v k = i → a = .C (Ser.X O k)) ∧ ∀ m, β a = .X ⟨i, m⟩ := by
    by_cases h : ∃ k, v k = i
    · obtain ⟨k, rfl⟩ := h
      exact ⟨.C (Ser.X O k), fun u => Ser.X_mem (O := O) k (u.map MvPowerSeries.constantCoeff), fun _ e => by rw [inj e], fun m => by simp [βC, hj, res_X m]⟩
    by_cases m : i ∈ s
    exacts [⟨.X (s.equivFin ⟨i, m⟩), hX _, fun k e => (h ⟨k, e⟩).elim, by simp [βX]⟩, ⟨0, zero_mem _, fun k e => (h ⟨k, e⟩).elim, (absurd · m)⟩]
  choose a m av aβ using this
  obtain ⟨α, hα⟩ := AnalyticLocalRing.ex (O := O) a m
  have := (Ser.isLocalHom_iff α).2 fun i => hα i ▸ m i
  obtain ⟨γ, hγ⟩ : ∃ γ : _ →ₐ[O] Ser O σ, ∀ x, γ x = inc O s (β x) := ⟨(inc O s).comp ⟨β, by simp [MvPowerSeries.algebraMap_apply, βC]⟩, fun _ => rfl⟩
  refine ⟨_, α.toRingHom, γ.toRingHom, AlgHom.congr_fun (φ₁ := α.comp j) (φ₂ := IsScalarTower.toAlgHom O _ _) ?_, fun r => ?_, fun i => ?_⟩
  · have : IsLocalHom (α.comp j) := ⟨fun r u => .of_map j r (.of_map α _ u)⟩
    exact Ser.hom_ext _ _ fun k => by rw [AlgHom.comp_apply, hj, hα, av _ k rfl]; rfl
  · simpa [hγ, βC] using (AlgHom.congr_fun (Ser.hom_ext j ((inc O s).comp ((res O s).comp j)) fun k => by simp [hj, res_X (hv k)]) r).symm
  · rw [← hx]
    have := AnalyticLocalRing.sep (O := O) (B := Ser O σ)
    exact (AlgHom.congr_fun (alg_ext (maximalIdeal _) (F := inc O s) (G := γ.comp (α.comp (inc O s))) (fun i => by rw [inc_X]; exact Ser.X_mem _)
      fun i => by simp [hγ, hα, aβ _ i.2]) _).symm

theorem exists_normal [IsDomain B] (φ : R →+* B) : ∃ (c : ℕ) (e : Fin c → R), (RingHom.ker φ).height ≤ c ∧ (∀ i, φ (e i) = 0) ∧
    ∀ i, ∃ l, Fn φ (RingHom.ker φ) l ∧ l (e i) ≠ 0 ∧ ∀ k ≠ i, l (e k) = 0 := by
  have pr := RingHom.ker_isPrime φ
  have krull {c} {e : Fin c → R} (z : ∀ i, φ (e i) = 0) {v} (hv : φ v ≠ 0) (mv : ∀ x ∈ RingHom.ker φ, v * x ∈ Ideal.span (.range e)) : (RingHom.ker φ).height ≤ c := by
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := .image e .univ) ?_).trans (Nat.cast_le.2 (Finset.card_image_le.trans (by simp)))
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact ⟨⟨pr, Ideal.span_le.2 (Set.range_subset_iff.2 z)⟩, fun Q q l x m => (q.1.mem_or_mem (q.2 (mv x m))).resolve_left fun h => hv (l h)⟩
  obtain ⟨c, e, z, v, hv, mv⟩ : ∃ (c : ℕ) (e : Fin c → R), (∀ i, φ (e i) = 0) ∧ ∃ v, φ v ≠ 0 ∧ ∀ x ∈ RingHom.ker φ, v * x ∈ Ideal.span (.range e) := by
    obtain ⟨c, e, q⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (RingHom.ker φ))
    exact ⟨c, e, fun i => q.le (Submodule.subset_span ⟨i, rfl⟩), 1, by simp, fun x m => by rw [one_mul]; exact q.ge m⟩
  induction c generalizing v with
  | zero => exact ⟨0, e, krull z hv mv, z, nofun⟩
  | succ c ih =>
  have sp (i) : Ideal.span (.range e) ≤ .span (insert (e i) (.range (e ∘ i.succAbove))) :=
    Ideal.span_mono (Set.range_subset_iff.2 ((Fin.forall_iff_succAbove i).2 ⟨.inl rfl, fun k => .inr ⟨k, rfl⟩⟩))
  choose! a ha using fun i x m => (Ideal.mem_span_insert' ..).1 (sp i (mv x m))
  by_cases! mi : ∃ i b, b * e i ∈ Ideal.span (.range (e ∘ i.succAbove)) ∧ φ b ≠ 0
  · obtain ⟨i, b, k, hb⟩ := mi
    exact ih (e ∘ i.succAbove) (fun _ => z _) (b * v) (by simp [hb, hv]) fun x m => by
      convert sub_mem (Ideal.mul_mem_left _ b (ha i x m)) (Ideal.mul_mem_left _ (a i x) k) using 1; ring
  refine ⟨_, e, krull z hv mv, z, fun i => ?_⟩
  have key {x} (m : x ∈ RingHom.ker φ) (b) (k : v * x + b * e i ∈ Ideal.span (.range (e ∘ i.succAbove))) : φ (a i x) = φ b :=
    (RingHom.sub_mem_ker_iff φ).1 (mi i _ (by convert sub_mem (ha i x m) k using 1; ring))
  refine ⟨fun x => φ (a i x), ⟨fun x m y k => ?_, fun x y k => ?_, fun _ => id⟩, (key (z i) (-v) (by simp)).trans_ne (by simpa), fun k ne => ?_⟩
  · simpa using key (add_mem m k) (a i x + a i y) (by convert add_mem (ha i x m) (ha i y k) using 1; ring)
  · simpa using key (Ideal.mul_mem_left _ x k) (x * a i y) (by convert Ideal.mul_mem_left _ x (ha i y k) using 1; ring)
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ne
  exact (key (z _) 0 (by rw [zero_mul, add_zero]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))).trans φ.map_zero

theorem height_add_le [IsScal p O] [IsDomain B] [CharZero B] [Algebra O B] [Fintype ι] (π : Ser O σ →+* R) (su : Surjective π) (φ : R →+* B) (g : Ser O σ →ₐ[O] B)
    (eq : ∀ a, φ (π a) = g a) (x : ι → Ser O σ) (co : ∀ d ∈ Tan g (RingHom.ker π), (∀ i, d (x i) = 0) → d = 0)
    {m} (D : Fin m → _) (tan : ∀ a, D a ∈ Tan g (RingHom.ker g)) (ind : LinearIndependent B D) : ∃ c : ℕ, (RingHom.ker φ).height ≤ c ∧ c + m ≤ Fintype.card ι := by
  obtain ⟨c, e, ht, z, H⟩ := exists_normal φ
  obtain ⟨e, rfl⟩ := su.comp_left e
  simp only [comp_apply, eq] at z H
  have le : RingHom.ker π ≤ RingHom.ker g.toRingHom := fun a (m : π a = 0) => (eq a).symm.trans (by rw [m, map_zero])
  have := isNoetherianRing_of_ringEquiv _ (π.quotientKerEquivOfSurjective su).symm
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective le)
  have := Ser.isCompleteNoetherianLocal_series_quotient (RingHom.ker_ne_top g.toRingHom)
  have (i : Fin c) : ∃ d ∈ Tan g (RingHom.ker π), d (e i) ≠ 0 ∧ ∀ k ≠ i, d (e k) = 0 := by
    obtain ⟨l, fn, a, b⟩ := H i
    obtain ⟨u, hu, d, hd, c, q⟩ := (VerticalConstants.res_ser (O := O)).normal p g.toRingHom (fn.comp π eq fun a m => (eq a).trans m)
    obtain ⟨d', m, q'⟩ := hd.tan (s := RingHom.ker π) c fun a (m : π a = 0) => by rw [q a (le m), m, fn.ker.zero_mem.2, mul_zero]
    exact ⟨d', m, by simp +contextual [q', q _ (z _), hu, a, b]⟩
  choose d hd a b using this
  suffices LinearIndependent B fun a i => Sum.elim d D a (x i) from ⟨c, ht, by simpa using this.fintype_card_le_finrank⟩
  refine Fintype.linearIndependent_iff.2 fun t o => ?_
  have o := co (∑ a, t a • Sum.elim d D a) (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (a.rec hd fun a => ⟨(tan a).1, fun r m => (tan a).2 r (le m)⟩))
    fun i => by simpa using congrFun o i
  have left i : t (.inl i) = 0 := by
    have : ∑ k, t (.inl k) * d k (e i) = 0 := by simpa [(tan _).2 _ (z i)] using LinearMap.congr_fun o (e i)
    rw [Fintype.sum_eq_single i fun k ne => by rw [b k i ne.symm, mul_zero]] at this
    simpa [a] using this
  exact Sum.rec left (Fintype.linearIndependent_iff.1 ind _ (by simpa [left] using o))

end ArtinAllFields.EF.Sh.AutomorphicLocus.LocusDimension
