import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.CompleteField
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.Torus
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.NullConeSmoothness

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.I
section
variable {F F' σ : Type} [Field F] [Field F'] [Fintype σ] (e : F ≃+* F') {S : Set (MP σ F)}
omit [Fintype σ] in
theorem ev_tr (x : σ → F) (f : MP σ F) : eval (e ∘ x) (map e.toRingHom f) = e (eval x f) := by
  rw [eval_map]; exact (eval₂_comp_left e.toRingHom (RingHom.id F) x f).symm
omit [Fintype σ] in
theorem mem_zeroSet_map_iff (x : σ → F) : e ∘ x ∈ Zs (map e.toRingHom '' S) ↔ x ∈ Zs S := by
  simp only [Zs, Set.mem_setOf_eq, Set.forall_mem_image, ev_tr, map_eq_zero]
  exact and_congr_left fun _ => not_congr (by simp [funext_iff])
omit [Fintype σ] in
theorem pt_tr (x : σ → F') : ∃ y : σ → F, x = e ∘ y := ⟨e.symm ∘ x, by ext; simp⟩
omit [Fintype σ] in
theorem irr_tr (h : Irr S) : Irr (map e.toRingHom '' S) := by
  have v : ∀ f, Van (map e.toRingHom '' S) (map e.toRingHom f) ↔ Van S f := fun f =>
    ⟨fun h x hx => by simpa only [ev_tr, map_eq_zero] using h _ ((mem_zeroSet_map_iff e x).2 hx), fun h x hx => by
      obtain ⟨y, rfl⟩ := pt_tr e x
      rw [ev_tr, h y ((mem_zeroSet_map_iff e y).1 hx), map_zero]⟩
  obtain ⟨⟨x, hx⟩, h⟩ := h
  refine ⟨⟨_, (mem_zeroSet_map_iff e x).2 hx⟩, fun f g => ?_⟩
  obtain ⟨f, rfl⟩ := map_surjective e.toRingHom e.surjective f
  obtain ⟨g, rfl⟩ := map_surjective e.toRingHom e.surjective g
  rw [← map_mul, v, v, v]; exact h f g
omit [Fintype σ] in
theorem dimensionCondition_of_image_map {r} (h : Dm (map e.toRingHom '' S) r) : Dm S r := by
  obtain ⟨t, h1, h2⟩ := h
  refine ⟨fun i => map e.symm.toRingHom (t i), fun i => (h1 i).map _, Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  have := (mem_zeroSet_map_iff e x).2 hx
  rw [Set.image_union, ← Set.range_comp] at this
  rw [show map e.toRingHom ∘ (fun i => map e.symm.toRingHom (t i)) = t from funext fun i => by
    ext d; simp [coeff_map]] at this
  exact Set.eq_empty_iff_forall_notMem.1 h2 _ this
theorem smoothAt_map_ringEquiv {r x} (h : Smt S r x) : Smt (map e.toRingHom '' S) r (e ∘ x) := by
  let L : (σ → F) →ₛₗ[(e : F →+* F')] σ → F' := ⟨⟨fun v => e ∘ v, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have inj : Function.Injective L := fun v w h => funext fun i => e.injective (congrFun h i)
  rw [Smt, ← h, Set.image_image, show (fun f => fun i => eval (e ∘ x) (pderiv i (map e.toRingHom f))) = L ∘ fun f i => eval x (pderiv i f) from
    funext₂ fun f i => by rw [pderiv_map, ev_tr]; rfl, Set.image_comp, ← Submodule.map_span]
  congr 2
  generalize Submodule.span F ((fun f i => eval x (pderiv i f)) '' S) = p
  have bij : Function.Bijective (L.submoduleMap p) := ⟨LinearMap.submoduleMap_injective inj p, L.submoduleMap_surjective p⟩
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv e (AddEquiv.ofBijective (L.submoduleMap p).toAddMonoidHom bij) e.bijective
    fun r m => (L.submoduleMap p).map_smulₛₗ r m).symm
end

theorem ev_small {F σ : Type} [NormedField F] [IsUltrametricDist F] [Fintype σ] {x : σ → F} (hx : ‖x‖ ≤ 1) {ε : ℝ} (h0 : 0 ≤ ε) {f : MP σ F}
    (h : ∀ d, ‖f.coeff d‖ ≤ ε) : ‖eval x f‖ ≤ ε := by
  rw [eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun d _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((ClosedUnitBallSubring₁₆ F).prod_mem fun i _ => pow_mem ((norm_le_pi_norm x i).trans hx) _)).trans (h d)

variable {g p : ℕ} [Fact p.Prime]
def cl (β δ : CharacteristicVector₂ (g + g)) : CharacteristicVector₂ (g + g) := β + δ + δ

theorem alg (hK : Stk) (hB : BertRow) (hS : SmoRow) (hM : ModStmt) (hD : DimX) (io : ℂ ≃+* ℂ_[p]) {Ω : Mat ℂ g} (s : Sieg Ω) (h : SheetPt io Ω)
    (c₀ : Set Qb) (hc : c₀.Finite) {b₀ : ℕ} (hb : b₀ ≠ 0) :
    ∃ (m : ℕ) (K : IntermediateField ℚ ℂ) (b : ℕ) (D : ProjectionData₂ (IntegersAwayFrom₂ K b) (CharacteristicVector₂ (g + g)) (dm g) m), FiniteDimensional ℚ K ∧ b ≠ 0 ∧ b₀ ∣ b ∧
      (∀ x ∈ c₀, x.1 ∈ IntegersAwayFrom₂ K b) ∧ D.Alg cl ∧ D.IsNormalisedPoint (io.toRingHom.comp (IntegersAwayFrom₂ K b).subtype) (io ∘ nul Ω) ∧
      ∀ x, (∀ k, eval₂ (IntegersAwayFrom₂ K b).subtype x (D.s k) = 0) ↔ ∀ f ∈ IX g, aeval x f = 0 := by
  classical
  obtain ⟨e, ε, t, e0, ε0, ht, hp⟩ := h
  obtain ⟨m, u, hu⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (Ideal.span (IX g)))
  let S := map io.toRingHom '' XC g
  have hom : ∀ f ∈ S, ∃ e, f.IsHomogeneous e := by
    rintro _ ⟨f, hf, rfl⟩; exact (Z.isHomogeneous_and_eval_thetaNull_eq_zero hf).1.imp fun _ h => h.map _
  let Hp : (CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g)) → MP (CharacteristicVector₂ (g + g)) ℂ_[p] := fun δ => ∏ β, X (cl β (δ β))
  have zj : ∀ x ∈ Zs S, x ∉ Zs (S ∪ Set.range Hp) ↔ ∀ β, ∃ δ, x (cl β δ) ≠ 0 := fun x hx => by
    have : x ∈ Zs (S ∪ Set.range Hp) ↔ ∀ δ, eval x (Hp δ) = 0 :=
      ⟨fun h δ => h.2 _ (.inr ⟨δ, rfl⟩), fun h => ⟨hx.1, by rintro f (hf | ⟨δ, rfl⟩); exacts [hx.2 f hf, h δ]⟩⟩
    rw [this, Classical.skolem, not_forall]
    exact exists_congr fun δ => by simp [Hp, Finset.prod_eq_zero_iff]
  obtain ⟨o, ho⟩ := Z.exists_thetaNull_ne_zero hK s
  have z0 : nul Ω ∈ Zs (XC g) := Z.mem_zeroSet_of_mem_nullCone ⟨Ω, s, 1, (one_smul _ _).symm⟩ (Function.ne_iff.2 ⟨o, ho⟩)
  have z1 := (mem_zeroSet_map_iff io _).2 z0
  obtain ⟨t', -, h1, h2⟩ := hB p _ ⊤ S (S ∪ Set.range Hp) (dm g) (io ∘ nul Ω) Set.subset_union_left
    (by
      rintro f (hf | ⟨δ, rfl⟩)
      · exact ⟨hom f hf, fun _ => trivial⟩
      · exact ⟨⟨_, IsHomogeneous.prod _ _ (fun _ => 1) fun _ _ => isHomogeneous_X _ _⟩, fun _ => trivial⟩)
    (irr_tr io (hS g Ω).1) (fun h => hD g (dimensionCondition_of_image_map io h))
    (fun x hx => by
      obtain ⟨x, rfl⟩ := pt_tr io x
      have a := (mem_zeroSet_map_iff io x).1 hx.1
      obtain ⟨Ω', c, s', rfl⟩ := hM g x (fun e f h1 h2 => by
        rw [aeval_def, ← eval_map]; exact a.2 _ ⟨f, ⟨⟨e, h1⟩, h2⟩, rfl⟩) fun β => by simpa [cl] using (zj _ hx.1).1 hx.2 β
      exact smoothAt_map_ringEquiv io (H.smoothPoint_smul_of_isHomogeneous (fun f hf => (Z.isHomogeneous_and_eval_thetaNull_eq_zero hf).1) (left_ne_zero_of_smul a.1) ((hS g Ω').2 s')))
    ⟨z1, (zj _ z1).2 fun β => by
      obtain ⟨δ, hδ⟩ := hp _ z0 (fun i => by rw [(ht i).2, norm_zero]; exact mul_pos ε0 (pow_pos (norm_pos_iff.2 z1.1) _)) β o
      exact ⟨δ, norm_pos_iff.1 ((norm_pos_iff.2 ((_root_.map_ne_zero io).2 ho)).trans_le hδ)⟩⟩
    (fun _ => trivial) (e * 2) (by omega) (ε ^ 2 / 2) (by positivity) (fun i => t i ^ 2)
    (by rintro _ ⟨i, rfl⟩; exact ⟨⟨_, (ht i).1.pow 2⟩, fun _ => trivial⟩) fun i => ⟨(ht i).1.pow 2, by simp [(ht i).2]⟩
  obtain ⟨D, d1, d2, d3⟩ := fibre hom (fun k => map (io.toRingHom.comp (algebraMap Qb ℂ)) (u k)) (by
      have := congrArg (Ideal.map (map (io.toRingHom.comp (algebraMap Qb ℂ)))) hu
      rw [Ideal.submodule_span_eq, Ideal.map_span, Ideal.map_span, ← Set.range_comp] at this
      refine Eq.trans ?_ this.symm
      simp only [S, XC, Set.image_image, map_map])
    (by omega : 0 < e * 2) (fun i => (h1 i).1) cl (fun x hx => ⟨(h2 x hx).2, fun n β => by
      obtain ⟨x, rfl⟩ := pt_tr io x
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖io (x i)‖) ⟨o, Finset.mem_univ _⟩
      obtain ⟨δ, hδ⟩ := hp x ((mem_zeroSet_map_iff io x).1 ⟨hx.1, fun f hf => hx.2 f (.inl hf)⟩) (fun i => by
        have := ev_small n.le (by positivity) fun d => ((h1 i).2.2 d).le
        rw [map_sub, hx.2 _ (.inr ⟨i, rfl⟩), zero_sub, norm_neg, map_pow, norm_pow] at this
        rw [n, one_pow, mul_one]
        exact lt_of_pow_lt_pow_left₀ 2 ε0.le (this.trans_lt (half_lt_self (by positivity)))) β i
      exact ⟨δ, le_antisymm (n ▸ norm_le_pi_norm _ _) (n ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
        (hi j (Finset.mem_univ _)).trans hδ)⟩⟩)
    (x₀ := io ∘ nul Ω) ⟨z1.1, by rintro f (hf | ⟨i, rfl⟩); exacts [z1.2 f hf, (h1 i).2.1]⟩
  obtain ⟨K, b, D', a1, a2, a3, a4, a5, a6, a7⟩ := ProjectionData₂.descend io d2 d3 u (congrFun d1) c₀ hc hb
  refine ⟨m, K, b, D', a1, a2, a3, a4, a5, a6, fun x => ?_⟩
  simp only [← eval_map, a7]
  simp only [eval_map, ← aeval_def]
  have := congrArg (fun I => x ∈ zeroLocus ℂ I) hu
  simpa only [Ideal.submodule_span_eq, zeroLocus_span, Set.mem_setOf_eq, Set.forall_mem_range, eq_iff_iff] using this

end MumfordTateTateForms.LG.LevelRing.I
