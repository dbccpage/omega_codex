import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Hyperplanes
noncomputable section
namespace ArtinSoluble.C.Spread
open P PadicHodge Filter

variable {p : ℕ} [Fact p.Prime] {𝕂 𝕃 σ m : Type} [NormedField 𝕂] [NormedAlgebra (Qp p) 𝕂] [NormedField 𝕃] [NormedAlgebra (Qp p) 𝕃]
  [Fintype σ] [Fintype m] {X : Set (Chars p σ)} {S : Set (m → Qp p)}

variable (𝕂 S) in
def ann : Submodule 𝕂 (m → 𝕂) where
  carrier := {y | ∀ v ∈ S, y ⬝ᵥ algebraMap _ 𝕂 ∘ v = 0}
  zero_mem' := by simp
  add_mem' a b v h := by simp [a v h, b v h]
  smul_mem' _ _ a v h := by simp [a v h]

theorem rat_mem_ann {y : m → Qp p} (h : ∀ v ∈ S, y ⬝ᵥ v = 0) : algebraMap _ 𝕂 ∘ y ∈ ann 𝕂 S := fun v k => by
  rw [← RingHom.map_dotProduct, h v k, map_zero]

theorem ann_le {W : Submodule 𝕂 (m → 𝕂)} (h : ∀ y, (∀ v ∈ S, y ⬝ᵥ v = 0) → algebraMap _ 𝕂 ∘ y ∈ W) : ann 𝕂 S ≤ W := fun y hy => by
  classical
  have b := Module.Basis.ofVectorSpace (Qp p) 𝕂
  have : y = ∑ i ∈ Finset.univ.biUnion fun k => (b.repr (y k)).support, b i • algebraMap _ 𝕂 ∘ fun k => b.repr (y k) i := funext fun k => by
    refine ((b.linearCombination_repr _).symm.trans (Finsupp.linearCombination_apply_of_mem_supported _
      (Finset.subset_biUnion_of_mem (fun k => (b.repr (y k)).support) (Finset.mem_univ k)))).trans ?_
    rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  rw [this]
  refine sum_mem fun i _ => W.smul_mem _ (h _ fun v hv => ?_)
  simpa [dotProduct, Algebra.algebraMap_eq_smul_one, mul_comm] using congrArg (b.coord i) (hy v hv)

theorem van_ann {Λ α : Type} [CommRing Λ] {N : α → Type} [∀ a, Fintype (N a)] (S : ∀ a, Set (N a → Qp p)) (e : 𝕂 →ₐ[Qp p] 𝕃)
    (Φ) (φ : Λ →+* 𝕂) : Van Φ (e.toRingHom.comp φ) (fun a => ann 𝕃 (S a)) ↔ Van Φ φ fun a => ann 𝕂 (S a) := by
  choose n M hM using fun a => Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (ann (Qp p) (S a)))
  have k (𝕂 : Type) [NormedField 𝕂] [NormedAlgebra (Qp p) 𝕂] (a) : ann 𝕂 (S a) = rows fun i j => algebraMap _ 𝕂 (M a i j) := by
    refine le_antisymm (ann_le fun y hy => ?_) (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
      rat_mem_ann ((hM a).le (Submodule.subset_span ⟨i, rfl⟩))))
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((hM a).ge hy)
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨algebraMap _ _ ∘ c, by ext; simp [Algebra.smul_def]⟩
  have := Infinite.of_injective _ (algebraMap (Qp p) 𝕂).injective
  have := Infinite.of_injective _ (algebraMap (Qp p) 𝕃).injective
  simp only [k, van_iff]
  rw [← map_eq_zero_iff _ (MvPolynomial.map_injective _ e.toRingHom.injective), map_generic]; simp

theorem summable_of_mem {a : MvPowerSeries σ (Qp p)} (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E]
    (h : ∀ m, a.coeff m ∈ E) (b : Bdd a) (χ : Chars p σ) : Summable fun m => a.coeff m * Disc.mon (Qp p) χ m := by
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := Set.range (P.coord χ)) fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨F, fin, le⟩ : ∃ F : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] F ∧ E ⊔ .adjoin _ (Set.range (P.coord χ)) ≤ F :=
    ⟨E ⊔ .adjoin _ (Set.range (P.coord χ)), inferInstance, le_rfl⟩
  rw [sup_le_iff, IntermediateField.adjoin_le_iff] at le
  have : FiniteDimensional ℚ_[p] F.toSubalgebra.toSubmodule := fin
  exact (cauchySeq_tendsto_of_isComplete F.toSubalgebra.toSubmodule.complete_of_finiteDimensional
    (fun _ => F.sum_mem fun m _ => mul_mem (le.1 (h m)) (prod_mem fun s _ => pow_mem (le.2 ⟨s, rfl⟩) _))
    (cauchySeq_finset_of_summable_norm (Disc.summable_norm b χ))).imp fun _ => And.right

theorem ev_map (e : 𝕂 →ₐ[Qp p] 𝕃) (he : ∀ x, ‖e x‖ = ‖x‖) {a : MvPowerSeries σ 𝕂} {χ : Chars p σ}
    (h : CompleteSpace 𝕂 ∨ Summable fun m => a.coeff m * Disc.mon 𝕂 χ m) : ev (a.map e.toRingHom) χ = e (ev a χ) := by
  have i := AddMonoidHomClass.isometry_of_norm e he
  rw [Disc.ev_eq, Disc.ev_eq]
  rcases h with h | h
  · rw [i.isClosedEmbedding.map_tsum]; simp [Disc.mon]
  · rw [h.map_tsum e i.continuous]; simp [Disc.mon]

variable [CompleteSpace 𝕃]

theorem map_mem_hol [CompleteSpace 𝕂] (e : 𝕂 →ₐ[Qp p] 𝕃) (he : ∀ x, ‖e x‖ = ‖x‖) {y : Chars p σ → 𝕂} {Y} (h : HolOn Y y) (k : X ⊆ Y) :
    (fun χ => e (y χ)) ∈ hol 𝕃 X := fun r a b => (h r a b).elim fun a c =>
  ⟨a.map e.toRingHom, by simpa [ConvOn, he] using c.1, fun χ x l => by rw [ev_map e he (.inl inferInstance), ← c.2 χ (k x) l]⟩

theorem mem_hol_of_isIwasawa {y : Chars p σ → Qp p} (h : IsIwasawa y) : (fun χ => algebraMap _ 𝕃 (y χ)) ∈ hol 𝕃 X := by
  obtain ⟨a, E, _, h, b, rfl⟩ := h
  have := ev_mem_hol (X := X) (a := a.map (Algebra.ofId _ 𝕃).toRingHom) (by simpa [Bdd] using b)
  rwa [funext (f := ev (a.map (Algebra.ofId _ 𝕃).toRingHom)) fun χ => ev_map (Algebra.ofId _ 𝕃) (norm_algebraMap' 𝕃) (.inr (summable_of_mem E h b χ))] at this

variable (X) in
def sect (W : Chars p σ → Submodule 𝕃 (m → 𝕃)) (ψ : Chars p σ) : Submodule 𝕃 (m → 𝕃) where
  carrier := {y | ∃ Y : m → hol 𝕃 X, (∀ ξ ∈ X, (fun k => (Y k).1 ξ) ∈ W ξ) ∧ (fun k => (Y k).1 ψ) = y}
  zero_mem' := ⟨0, fun _ _ => zero_mem _, rfl⟩
  add_mem' := by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨a + b, fun ξ x => add_mem (h ξ x) (k ξ x), rfl⟩
  smul_mem' := by rintro c _ ⟨a, h, rfl⟩; exact ⟨c • a, fun ξ x => (W ξ).smul_mem c (h ξ x), rfl⟩

theorem ann_le_sect {I : Type} [Fintype I] {w : Chars p σ → I → m → Qp p} {ψ} (hψ : ψ ∈ X) (ind : LinearIndependent (Qp p) (w ψ))
    (h : ∀ i, ∃ v : m → hol 𝕃 X, ∀ ξ ∈ X, ∃ c ≠ 0, ∀ k, (v k).1 ξ = c * algebraMap _ 𝕃 (w ξ i k)) (s : Finset I) :
    ann 𝕃 (w ψ '' s) ≤ sect X (fun ξ => ann 𝕃 (w ξ '' s)) ψ := by
  classical
  induction s using Finset.induction with
  | empty => exact fun y _ => ⟨fun k => algebraMap _ _ (y k), fun _ _ _ => by simp, rfl⟩
  | insert i s hi ih =>
    simp only [Finset.coe_insert, Set.image_insert_eq]
    intro y hy
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((span_flip_eq_top_iff_linearIndependent.2 ind).ge (x := Pi.single i 1) trivial)
    replace ht (j) : t ⬝ᵥ w ψ j = if j = i then 1 else 0 := by simpa [Pi.single_apply, flip, dotProduct] using congrFun ht j
    obtain ⟨T, T1, T2⟩ := ih (rat_mem_ann (y := t) (Set.forall_mem_image.2 fun j hj => by rw [ht, if_neg (ne_of_mem_of_not_mem hj hi)]))
    obtain ⟨Y, Y1, Y2⟩ := ih fun v k => hy v (.inr k)
    obtain ⟨v, hv⟩ := h i
    choose! c c0 hv using hv
    have dot (Y : m → hol 𝕃 X) (ξ) (x : ξ ∈ X) : (Y ⬝ᵥ v).1 ξ = c ξ * (fun k => (Y k).1 ξ) ⬝ᵥ algebraMap _ 𝕃 ∘ w ξ i := by
      simp [dotProduct, hv ξ x, Finset.mul_sum, mul_left_comm]
    obtain ⟨Z, e⟩ : ∃ Z : m → hol 𝕃 X, ∀ ξ, (fun k => (Z k).1 ξ) =
        (c ψ)⁻¹ • ((T ⬝ᵥ v).1 ξ • (fun k => (Y k).1 ξ) - (Y ⬝ᵥ v).1 ξ • fun k => (T k).1 ξ) :=
      ⟨fun k => (c ψ)⁻¹ • (T ⬝ᵥ v * Y k - Y ⬝ᵥ v * T k), fun _ => rfl⟩
    refine ⟨Z, fun ξ x u hu => ?_, ?_⟩
    · rw [e, dot _ ξ x, dot _ ξ x]
      simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul]
      rcases hu with rfl | hu
      · ring
      · simp [Y1 ξ x u hu, T1 ξ x u hu]
    · rw [e, dot _ ψ hψ, dot _ ψ hψ, T2, Y2, hy _ (.inl rfl), ← RingHom.map_dotProduct, ht]; simp [c0 ψ hψ]

end ArtinSoluble.C.Spread
