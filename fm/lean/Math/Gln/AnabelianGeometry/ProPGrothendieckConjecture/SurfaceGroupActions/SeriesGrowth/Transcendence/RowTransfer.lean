import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
theorem sy_comp_eq_map_sy {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (φ : R →+* S) (u v : Ix h → R) :
    sy (φ ∘ u) (φ ∘ v) = φ (sy u v) := by
  simp [sy]
theorem countable_subfield_closure {E : Type} [Field E] {T : Set E} (hT : T.Countable) : Countable (Subfield.closure T) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max T).trans (max_le ?_ le_rfl)
  exact Cardinal.mk_le_aleph0_iff.2 hT
theorem countable_algebraicClosure₂ (k : Type) [Field k] [Countable k] : Countable (AlgebraicClosure k) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.IsAlgebraic.cardinalMk_le_max k (AlgebraicClosure k)).trans (max_le ?_ le_rfl)
  exact Cardinal.mk_le_aleph0
theorem isUltrametricDist_of_norm_map_eq {D E : Type} [NormedField D] [NormedField E] [IsUltrametricDist E] (e : D →+* E) (he : ∀ x, ‖e x‖ = ‖x‖) :
    IsUltrametricDist D := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  rw [← he, ← he x, ← he y, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _
theorem exists_ringHom_lift_of_mem_range {X K E : Type} [CommRing X] [Field K] [Field E] (κ : K →+* E) (ρ : X →+* E) (H : ∀ x, ρ x ∈ Set.range κ) :
    ∃ σ : X →+* K, ∀ x, κ (σ x) = ρ x := by
  choose s hs using H
  have hi := κ.injective
  exact ⟨{ toFun := s
           map_one' := hi (by simp [hs])
           map_mul' := fun a b => hi (by simp [hs])
           map_zero' := hi (by simp [hs])
           map_add' := fun a b => hi (by simp [hs]) }, hs⟩
theorem exists_normedField_isometric_embeddings {D E : Type} [NormedField D] [NormedField E] [IsUltrametricDist E] (e : D →+* E) (he : ∀ x, ‖e x‖ = ‖x‖)
    (hs : Sat D) {S : Set D} {T : Set E} (hS : S.Countable) (hT : T.Countable) :
    ∃ (K : Type) (_ : NormedField K) (κ : K →+* E) (g : K →+* D), T ⊆ Set.range κ ∧ (∀ x, ‖κ x‖ = ‖x‖) ∧ (∀ x, ‖g x‖ = ‖x‖) ∧
      ∀ x ∈ S, ∀ a, κ a = e x → g a = x := by
  have h1 := countable_subfield_closure hS
  have h2 : (T ∪ Set.range (e.comp (Subfield.closure S).subtype)).Countable := hT.union (Set.countable_range _)
  have h3 := countable_subfield_closure h2
  set K := Subfield.closure (T ∪ Set.range (e.comp (Subfield.closure S).subtype))
  have hκ : ∀ x : K, ‖K.subtype x‖ = ‖x‖ := fun x => rfl
  have := isUltrametricDist_of_norm_map_eq K.subtype hκ
  obtain ⟨f, hf⟩ := exists_ringHom_lift_of_mem_range K.subtype (e.comp (Subfield.closure S).subtype) fun x =>
    ⟨⟨_, Subfield.subset_closure (Or.inr ⟨x, rfl⟩)⟩, rfl⟩
  obtain ⟨g, hg, hg'⟩ := hs (Subfield.closure S) K f h3 fun x => by rw [← hκ, hf]; exact he _
  refine ⟨K, inferInstance, K.subtype, g, fun x hx => ⟨⟨x, Subfield.subset_closure (Or.inl hx)⟩, rfl⟩, hκ, hg, fun x hx a ha => ?_⟩
  have : a = f ⟨x, Subfield.subset_closure hx⟩ := K.subtype.injective (by rw [ha, hf]; rfl)
  rw [this, hg']
theorem eval_mul_of_isHomogeneous₃ {D σ : Type} [Field D] {f : MvPolynomial σ D} {d : ℕ} (hf : f.IsHomogeneous d) (t : D) (y : σ → D) :
    MvPolynomial.eval (fun i => t * y i) f = t ^ d * MvPolynomial.eval y f := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := hf (MvPolynomial.mem_support_iff.1 hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at h1
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring
theorem eval2_eq_zero_of_eval_comp_eq_zero {D E K σ : Type} [Field D] [Field E] [Field K] (e : D →+* E) (κ : K →+* E) (g : K →+* D) (f : MvPolynomial σ D)
    (y : σ → K) (H : ∀ m, ∃ a, κ a = e (f.coeff m) ∧ g a = f.coeff m) (h0 : MvPolynomial.eval (g ∘ y) f = 0) :
    MvPolynomial.eval₂ e (κ ∘ y) f = 0 := by
  choose a ha ha' using H
  have h1 : ∑ m ∈ f.support, a m * ∏ i ∈ m.support, y i ^ m i = 0 := by
    apply g.injective
    rw [map_zero, ← h0, MvPolynomial.eval_eq]
    simp [ha']
  have h2 := congrArg κ h1
  rw [MvPolynomial.eval₂_eq]
  simpa [ha] using h2
theorem sy_eq_zero_and_iff_exists_sum_mul (hB : TwoFormsKernelSpanned) {C L E : Type} [Field C] [Field L] [Field E] {h : ℕ} (e : C →+* E) (j : L →+* E) (y y' : Ix h → C) (x x' : Ix h → L)
    (H : e ∘ y = j ∘ x) (H' : e ∘ y' = j ∘ x') : ∃ (s : ℕ) (β : Fin s → Ix h → C) (γ : Fin s → Ix h → L), (∀ l i, e (β l i) = j (γ l i)) ∧
      ∀ (D : Type) [Field D] (φ : L →+* D) (w : Ix h → D), (sy (φ ∘ x) w = 0 ∧ sy (φ ∘ x') w = 0) ↔ ∃ a : Fin s → D, ∀ i, w i = ∑ l, a l * φ (γ l i) := by
  let K := e.fieldRange.comap j
  obtain ⟨s, β, hβ⟩ := hB K h (fun i => ⟨x i, ⟨y i, congrFun H i⟩⟩) (fun i => ⟨x' i, ⟨y' i, congrFun H' i⟩⟩)
  have h1 : ∀ l i, ∃ b, e b = j (β l i) := fun l i => (β l i).2
  choose b hb using h1
  exact ⟨s, b, fun l i => β l i, hb, fun D _ φ w => hβ D (φ.comp K.subtype) w⟩
theorem sy_eq_zero_of_mem_span {E : Type} [Field E] {h : ℕ} (u : Ix h → E) (T : Set (Ix h → E)) (H : ∀ v ∈ T, sy u v = 0) :
    ∀ v ∈ Submodule.span E T, sy u v = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact H x hx
  | zero => simp [sy]
  | add x y _ _ hx hy =>
    rw [← add_zero 0, ← hx, add_left_cancel_iff.2 (hx.trans hy.symm)]
    simp only [sy, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  | smul a x _ hx =>
    rw [← mul_zero a, ← hx]
    simp only [sy, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
theorem exists_row_comp (hR : RowsTransportAlongIsometry) {p h : ℕ} (hp : p.Prime) {C D E K : Type} [NormedField C] [CharZero C] [Algebra Ab C] [NormedField D] [CharZero D] [Algebra Ab D]
    [NormedField E] [CharZero E] [Algebra Ab E] [NormedField K] (e : C →+* E) (κ : K →+* E) (g : K →+* D)
    (he : ∀ x, ‖e x‖ = ‖x‖) (hκ : ∀ x, ‖κ x‖ = ‖x‖) (hg : ∀ x, ‖g x‖ = ‖x‖) (ha : ∀ x, e (algebraMap Ab C x) = algebraMap Ab E x)
    (hb : ∀ x, ∃ a, κ a = algebraMap Ab E x ∧ g a = algebraMap Ab D x) {α y : Ix h → C} {Φ Ψ} {θ b : ℝ} {F} (hF : Row p α y Φ θ b F)
    (hc : ∀ i j ζ n, e (coeff n (F i j ζ)) ∈ Set.range κ) (α' y' : Ix h → K) (hα : κ ∘ α' = e ∘ α) (hy : κ ∘ y' = e ∘ y)
    (ht : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∃ T : Set (Ix h → D), Submodule.span D T = Ψ ζ ∧ ∀ w ∈ T, ∃ v : Ix h → K, g ∘ v = w ∧ κ ∘ v ∈ Submodule.span E ((e ∘ ·) '' Φ ζ)) :
    ∃ G, Row p (g ∘ α') (g ∘ y') Ψ θ b G := by
  have : CharZero K := κ.charZero
  obtain ⟨σ, hσ⟩ := exists_ringHom_lift_of_mem_range κ (algebraMap Ab E) fun x => (hb x).imp fun _ h => h.1
  let _ : Algebra Ab K := σ.toAlgebra
  have hσ' : ∀ x, g (algebraMap Ab K x) = algebraMap Ab D x := fun x => by
    obtain ⟨a, h1, h2⟩ := hb x
    rw [← h2, κ.injective (h1.trans (hσ x).symm)]; rfl
  choose a ha' using hc
  let G : Ix h → Ix h → (Ix h → Ab) → K⟦X⟧ := fun i j ζ => PowerSeries.mk (a i j ζ)
  have hG : (fun i j ζ => PowerSeries.map κ (G i j ζ)) = fun i j ζ => PowerSeries.map e (F i j ζ) := by
    funext i j ζ; ext n; simp [G, ha']
  have h0 : Row p α y (fun _ => ⊥) θ b F := { hF with tor := fun m ζ hζ i v hv => hF.tor m ζ hζ i v (by rw [(Submodule.mem_bot C).1 hv]; exact zero_mem _) }
  have h1 := (hR p h C E e α y θ b F hp he ha).2 h0
  rw [← hG, ← hα, ← hy] at h1
  have h2 := (hR p h K D g α' y' θ b G hp hg hσ').2 ((hR p h K E κ α' y' θ b G hp hκ hσ).1 h1)
  refine ⟨_, { h2 with tor := fun m ζ hζ i => ?_ }⟩
  obtain ⟨T, hT, hT'⟩ := ht m ζ hζ
  rw [← hT]
  refine sy_eq_zero_of_mem_span _ T fun w hw => ?_
  obtain ⟨v, rfl, hv⟩ := hT' w hw
  have h3 : sy (fun j => a i j ζ 0) v = 0 := by
    apply κ.injective
    rw [map_zero, ← sy_comp_eq_map_sy]
    refine sy_eq_zero_of_mem_span _ _ ?_ _ hv
    rintro _ ⟨x, hx, rfl⟩
    have h4 : (κ ∘ fun j => a i j ζ 0) = e ∘ fun j => coeff 0 (F i j ζ) := funext fun j => ha' i j ζ 0
    rw [h4, sy_comp_eq_map_sy, hF.tor m ζ hζ i x hx, map_zero]
  have h5 : (fun j => coeff 0 (PowerSeries.map g (G i j ζ))) = g ∘ fun j => a i j ζ 0 := by
    funext j; simp [G]
  rw [h5, sy_comp_eq_map_sy, h3, map_zero]
end ProPGrothendieck.SeriesGrowthTranscendence
