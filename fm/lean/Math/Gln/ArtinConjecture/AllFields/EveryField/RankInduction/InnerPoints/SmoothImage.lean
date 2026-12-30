import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinAllFields.EF.RankInduction₂.InnerPoints
open IsLocalRing ArtinSoluble.CA Ideal.Quotient Smo Function

theorem exists_minor {A B : Type} [CommRing A] [CommRing B] [IsCNL B] [IsDomain B] {a} (φ : PS a A →+* B) (hX : ∀ i, φ (.X i) ∈ maximalIdeal B) (I : Set (PS a A)) :
    ∃ (c : ℕ) (e : Fin c → PS a A) (E : Fin c → Derivation A (PS a A) (PS a A)), (∀ i, e i ∈ I) ∧ φ (Matrix.of fun i k => E i (e k)).det ≠ 0 ∧
      ∀ d, Der φ d → (∀ x, d (.C x) = 0) → (∀ i, d (e i) = 0) → ∀ x ∈ I, d x = 0 := by
  let K := FractionRing B
  let gr (x : PS a A) (i : Fin a) := algebraMap B K (φ (CompatibilityTheory.MvPowerSeries.pderiv A i x))
  obtain ⟨c, M, m, sp, li⟩ : ∃ (c : ℕ) (M : Fin c → Fin a → K), (∀ i, M i ∈ gr '' I) ∧ Submodule.span K (.range M) = .span K (gr '' I) ∧ LinearIndependent K M :=
    ⟨_, Submodule.exists_fun_fin_finrank_span_eq K (gr '' I)⟩
  choose e m eq using m
  have := Submodule.exists_fun_fin_finrank_span_eq K (.range (Matrix.of M).col)
  rw [← Matrix.rank_eq_finrank_span_cols, LinearIndependent.rank_matrix (M := .of M) li, Fintype.card_fin] at this
  obtain ⟨N, n, -, li⟩ := this
  choose s hs using n
  refine ⟨c, e, fun i => CompatibilityTheory.MvPowerSeries.pderiv A (s i), m, fun z => ?_, fun d hd dc de x hx => ?_⟩
  · refine ((Matrix.isUnit_iff_isUnit_det (.of N)).1 (Matrix.linearIndependent_rows_iff_isUnit.1 li)).ne_zero ?_
    rw [← map_zero (algebraMap B K), ← z, RingHom.map_det, RingHom.map_det]
    congr 1; ext i k; simp [← hs, ← eq, gr]
  let l := Fintype.linearCombination K fun i => algebraMap B K (d (.X i))
  have key x : l (gr x) = algebraMap B K (d x) := by
    rw [hd.ext hX (d' := fun x => ∑ i, φ (CompatibilityTheory.MvPowerSeries.pderiv A i x) * d (.X i))
      ⟨by simp [add_mul, Finset.sum_add_distrib], by simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]⟩ (by simp [dc])
      (by simp [MvPowerSeries.pderiv_X, Pi.single_apply]) x]
    simp [l, gr, Fintype.linearCombination_apply]
  simpa [key] using (Submodule.span_le (p := LinearMap.ker l)).2 (Set.range_subset_iff.2 fun i => by simp [← eq, key, de]) (sp.ge (Submodule.subset_span ⟨x, hx, rfl⟩))

variable {O σ τ : Type} [CommRing O] [IsCNL O] {Y 𝔭 : Ideal (Ser O τ)}

theorem smooth_image (f : Ser O σ →ₐ[O] Ser O τ) [IsNoetherianRing (_ ⧸ Y.comap f)] (h : SmoothAt (Algebra.ofId O _) ⊥ Y 𝔭)
    (H : ∀ d ∈ Tan ((mkₐ O 𝔭).comp f) (Y.comap f), ∃ u ≠ 0, ∃ d' ∈ Tan (mkₐ O 𝔭) Y, ∀ r, d' (f r) = u * d r) :
    SmoothAt (Algebra.ofId O _) ⊥ (Y.comap f) (𝔭.comap f) ∧ SmoothAt f (Y.comap f) Y 𝔭 := by
  have cp {ρ : Type} (f : Ser O ρ →ₐ[O] Ser O τ) : SmoothAt (f.comp (Algebra.ofId O _)) ⊥ Y 𝔭 := by rwa [Algebra.comp_ofId]
  refine (and_iff_left_of_imp fun s => (cp f).of_tan s le_rfl fun d hd =>
    let ⟨u, a, d', b, e⟩ := H d ⟨hd.1, fun x m => hd.2 x (.inl m)⟩; ⟨d', b, u, a, e⟩).2 ?_
  have q := h.prime
  have := h.isCompleteNoetherianLocal_quotient₄
  have := h.cnl
  have : IsCNL (_ ⧸ 𝔭) := isCompleteNoetherianLocal_quotient_of_le h.mem le_rfl q
  have le : Y.comap f ≤ 𝔭.comap f := Ideal.comap_mono h.mem
  have := Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top (q.comap f).1 le)
  obtain ⟨a, π, sj, hC⟩ := pres (f := Algebra.ofId O _) (I := Y.comap f) bot_le
  obtain ⟨ε, εC, εX⟩ : ∃ ε : PS a (O ⧸ (⊥ : Ideal O)) ≃+* Ser O (Fin a), (∀ x, ε (.C (Ideal.Quotient.mk ⊥ x)) = algebraMap O _ x) ∧ ∀ i, ε (.X i) = Ser.X O i := by
    obtain ⟨e, he⟩ := Ser.exists_equiv (O := O) (σ := Fin a)
    let b := RingEquiv.quotientBot O
    refine ⟨(RingEquiv.ofBijective (MvPowerSeries.map b.toRingHom) ⟨fun x y e => MvPowerSeries.ext fun d => b.injective (congrArg (MvPowerSeries.coeff d) e),
      map_surj b.surjective⟩).trans e.symm.toRingEquiv, fun x => e.injective ?_, fun i => e.injective ?_⟩ <;> simp [he, b, MvPowerSeries.algebraMap_apply]
  obtain ⟨ι, rfl⟩ : ∃ ι : Ser O (Fin a) →ₐ[O] Ser O σ, π = (Ideal.Quotient.mk _).comp (ι.toRingHom.comp ε.toRingHom) := by
    choose x hx using fun i => mk_surjective (π (.X i))
    exact ⟨Ser.ev O x, RingHom.ext (ps_ext _ _ (X_mem sj) (mk_surjective.forall.2 fun c => by simp [hC, εC]) fun i => by
      simp [εX, hx, Ser.ev_X (O := O) (a := x) fun i u => X_mem sj i (hx i ▸ u.map _)])⟩
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔭) mk_surjective
  obtain ⟨c, e, E, m, dt, sp⟩ := exists_minor (((mkₐ O 𝔭).comp (f.comp ι)).toRingHom.comp ε.toRingHom)
    (fun i u => Ser.X_mem (O := O) i (εX i ▸ (IsUnit.of_map (Ideal.Quotient.mk 𝔭) (f.comp ι (ε (.X i))) u).of_map)) {x | f (ι (ε x)) ∈ Y}
  have make {ρ : Type} (g : Ser O (Fin a) →ₐ[O] Ser O ρ) {I 𝔮 : Ideal _} (q : 𝔮.IsPrime) (l : I ≤ 𝔮) (sj : Surjective fun x => Ideal.Quotient.mk I (g (ε x)))
      (m : ∀ i, g (ε (e i)) ∈ I) (k : ∀ x, g (ε x) ∈ I → ∃ u, g (ε u) ∉ 𝔮 ∧ u * x ∈ Ideal.span (.range e))
      (dt : g (ε (Matrix.of fun i k => E i (e k)).det) ∉ 𝔮) : SmoothAt (Algebra.ofId O _) ⊥ I 𝔮 :=
    have := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk I) mk_surjective (I := 𝔮) (by rwa [Ideal.mk_ker])
    ⟨h.cnl, q, l, bot_le, a, c, (Ideal.Quotient.mk I).comp (g.toRingHom.comp ε.toRingHom), e, E, sj, RingHom.ext (mk_surjective.forall.2 fun x => by simp [εC]),
      fun i => eq_zero_iff_mem.2 (m i), fun x z => sat_iff.2 ((k x (eq_zero_iff_mem.1 z)).imp fun _ => .imp_left (mt (Ideal.mem_quotient_iff_mem l).1)),
      mt (Ideal.mem_quotient_iff_mem l).1 dt⟩
  have l : (Ideal.span (.range e)).map ε ≤ Y.comap (f.comp ι) := Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.range_subset_iff.2 m))
  replace dt : f (ι (ε (Matrix.of fun i k => E i (e k)).det)) ∉ 𝔭 := mt eq_zero_iff_mem.2 dt
  have s := (cp (f.comp ι)).of_tan (make (.id O _) (q.comap (f.comp ι)) (l.trans (Ideal.comap_mono h.mem)) (mk_surjective.comp ε.surjective)
    (fun i => Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)) (fun x k => ⟨1, by simpa using q.one_notMem, by simpa using k⟩) dt) l fun d hd => by
      have der : Der ((mkₐ O 𝔭).comp (f.comp ι)).toRingHom d := ⟨map_add d, hd.1⟩
      obtain ⟨δ, hδ, e, z⟩ := glue (φ := ((mkₐ O 𝔭).comp f).toRingHom) (K := Y.comap f) (l := fun _ => 0) ι.toRingHom
        (fun r => let ⟨x, e⟩ := sj (Ideal.Quotient.mk _ r); ⟨ε x, Ideal.Quotient.eq.1 e.symm⟩) der ⟨by simp, by simp, fun x m => eq_zero_iff_mem.2 (h.mem m)⟩
        (ε.surjective.forall.2 (sp (fun x => d (ε x)) (der.comp ε.toRingHom fun _ => rfl) (mk_surjective.forall.2 fun x => εC x ▸ SerAux.tan_const hd x)
          fun i => hd.2 _ (.inl (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)))))
      obtain ⟨d₁, t, e₁⟩ := hδ.tan (s := Y.comap f) (fun x => by simpa [SerAux.tan_const hd] using e (algebraMap O _ x)) z
      obtain ⟨u, a, d', b, k⟩ := H d₁ t
      exact ⟨d', b, u, a, fun x => (k (ι x)).trans (congrArg _ ((e₁ _).trans (e x)))⟩
  refine make ι (q.comap f) le sj m (fun x k => ?_) dt
  obtain ⟨u, a, b⟩ := ε.surjective.exists.1 ((sat_iff (r := ε x)).1 (s.comap_sat.le (Ideal.mem_comap.2 (sat_iff.2 ⟨1, q.one_notMem, by rwa [one_mul]⟩))))
  exact ⟨u, a, by rwa [← map_mul, Ideal.apply_mem_of_equiv_iff] at b⟩

end ArtinAllFields.EF.RankInduction₂.InnerPoints
