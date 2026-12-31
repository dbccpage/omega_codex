import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Transcendence.AlgebraicIndependence

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
theorem genericPoint_transfer_of_coeff_mem (hD : DoubleZeroExcludesGoodForm) (hT : GenericTangentHyperplaneAbstract) (hM : ParametrisedCurveBaseChange) (hB : TwoFormsKernelSpanned) (hR : RowsTransportAlongIsometry) (hG : GenericElementsExist) {p h s : ℕ} {C D E k L : Type}
    [NormedField C] [CharZero C] [Algebra Ab C] [NormedField D] [CharZero D] [Algebra Ab D]
    [NormedField E] [IsUltrametricDist E] [CharZero E] [Algebra Ab E] [Field k] [Field L] [Algebra k L] [Algebra L E] [Algebra k E] [IsScalarTower k L E]
    (hp : p.Prime) (hn : ‖(p : E)‖ = (p : ℝ)⁻¹) (e : C →+* E) (e' : D →+* E) (he : ∀ x, ‖e x‖ = ‖x‖) (he' : ∀ x, ‖e' x‖ = ‖x‖)
    (ha : ∀ x, e (algebraMap Ab C x) = algebraMap Ab E x) (ha' : ∀ x, e' (algebraMap Ab D x) = algebraMap Ab E x)
    (hU : Uncountable C) (hs : Sat D) (hL : Countable L) {Φ Ψ} {c' : Fin s → AffineCurveWithVectorField D h} {N} (hΨ : CurvesCarryingRows p Ψ c' N)
    (hΦ : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ w ∈ Ψ ζ, e' ∘ w ∈ Submodule.span E ((e ∘ ·) '' (Φ ζ : Submodule C (Ix h → C))))
    {f : MvPolynomial (Ix h) D} {d : ℕ} (hf : f.IsHomogeneous d) (h0 : ∀ v (z : _ → D), (c' v).LiesOnAffineCurve z → MvPolynomial.eval ((c' v).jt z 0) f = 0)
    {S : Set D} (hS : S.Countable) (S0 : ∀ x ∈ S, e' x ∈ Set.range (algebraMap k E)) (S1 : ∀ x, algebraMap Ab D x ∈ S)
    (S2 : ∀ v (ψ : k →+* D), S ⊆ Set.range ψ → ∃ c₀ : AffineCurveWithVectorField k h, c₀.mp ψ = c' v) (S3 : ∀ n ∈ N, ∀ i, n i ∈ S) (S4 : ∀ m, f.coeff m ∈ S)
    (S5 : ∀ ζ, ∃ T : Set (Ix h → D), Submodule.span D T = Ψ ζ ∧ ∀ w ∈ T, ∀ i, w i ∈ S)
    (c : AffineCurveWithVectorField k h) (z : Fin (c.m + 1) → L) (z1 : IntermediateField.adjoin k (Set.range z) = ⊤) (z2 : c.LiesOnAffineCurve z) (z3 : c.IsSmoothCurvePoint z) (z4 : c.JetsLinearIndependent z) (z5 : Transcendental k (z 0))
    (y y' : Ix h → C) (hy : e ∘ y = algebraMap L E ∘ c.jt z 0) (hy' : e ∘ y' = algebraMap L E ∘ c.jt z 1)
    (hdb : ∀ α : Ix h → C, ‖α‖ ≤ 1 → α ≠ 0 → sy y α = 0 → sy y' α = 0 → ∃ b, HasDoubleZeroRow p α y Φ b) :
    MvPolynomial.eval₂ e' (e ∘ y) f = 0 := by
  have : CharZero k := (algebraMap k E).charZero
  have : CharZero L := (algebraMap L E).charZero
  have := isUltrametricDist_of_norm_map_eq e' he'
  have : Countable Ab := countable_algebraicClosure₂ ℚ
  have hpC : ‖(p : C)‖ < 1 := by
    rw [← he, map_natCast, hn]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hpD : ‖(p : D)‖ = (p : ℝ)⁻¹ := by rw [← he', map_natCast, hn]
  obtain ⟨r, β, γ, hβ, hγ⟩ := sy_eq_zero_and_iff_exists_sum_mul hB e (algebraMap L E) y y' _ _ hy hy'
  obtain ⟨ε, hε, hε'⟩ := exists_pos_norm_sum_mul_le_one β
  obtain ⟨-, u, hu, hu'⟩ := hG C E L e p r ε hU hL hp.ne_zero hpC hε
  have h1 := hε' u hu
  set α : Ix h → C := fun i => ∑ l, u l * β l i with hα
  have h2 : ∀ i, (e ∘ α) i = ∑ l, (e ∘ u) l * algebraMap L E (γ l i) := fun i => by simp [hα, hβ]
  have h3 : α ≠ 0 := by
    intro h3
    refine (hT k L E h r c z _ γ _ z1 z2 z3 z4 z5 hu' (hγ E _) h2).1 fun i j => ?_
    simp [h3]
  have h4 := (hγ E _ _).2 ⟨_, h2⟩
  rw [← hy, ← hy', sy_comp_eq_map_sy, sy_comp_eq_map_sy, _root_.map_eq_zero, _root_.map_eq_zero] at h4
  obtain ⟨b, F, hF⟩ := hdb α h1 h3 h4.1 h4.2
  obtain ⟨K, _, κ, g, hK, hκ, hg, hgS⟩ := exists_normedField_isometric_embeddings e' he' hs hS (T := Set.range (algebraMap L E) ∪ Set.range (e ∘ u) ∪
    Set.range fun q : Ix h × Ix h × (Ix h → Ab) × ℕ => e (coeff q.2.2.2 (F q.1 q.2.1 q.2.2.1)))
    (((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _))
  obtain ⟨σ, hσ⟩ := exists_ringHom_lift_of_mem_range κ (algebraMap L E) fun x => hK (Or.inl (Or.inl ⟨x, rfl⟩))
  have h5 : ∀ l, ∃ a, κ a = e (u l) := fun l => hK (Or.inl (Or.inr ⟨l, rfl⟩))
  choose a ha1 using h5
  let _ : Algebra L D := (g.comp σ).toAlgebra
  let _ : Algebra k D := ((g.comp σ).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h6 : ∀ x ∈ S, ∃ t : k, κ (σ (algebraMap k L t)) = e' x ∧ g (σ (algebraMap k L t)) = x := fun x hx => by
    obtain ⟨t, ht⟩ := S0 x hx
    have h7 : κ (σ (algebraMap k L t)) = e' x := by rw [hσ, ← IsScalarTower.algebraMap_apply, ht]
    exact ⟨t, h7, hgS x hx _ h7⟩
  have h7 : ∀ x ∈ S, ∃ t : K, κ t = e' x ∧ g t = x := fun x hx => (h6 x hx).elim fun t ht => ⟨_, ht⟩
  have h8 : S ⊆ Set.range (algebraMap k D) := fun x hx => (h6 x hx).imp fun t ht => ht.2
  let α' : Ix h → K := fun i => ∑ l, a l * σ (γ l i)
  have h9 : κ ∘ α' = e ∘ α := funext fun i => by rw [h2]; simp [α', ha1, hσ]
  have h10 : κ ∘ σ ∘ c.jt z 0 = e ∘ y := by rw [hy]; exact funext fun i => hσ _
  have h11 : HasDoubleZeroRow p (g ∘ α') (g ∘ σ ∘ c.jt z 0) Ψ b :=
    exists_row_comp hR hp e κ g he hκ hg ha (fun x => by rw [← ha']; exact h7 _ (S1 x)) hF
      (fun i j ζ n => hK (Or.inr ⟨(i, j, ζ, n), rfl⟩)) α' _ h9 h10 fun m ζ hζ => by
        obtain ⟨T, hT1, hT2⟩ := S5 ζ
        refine ⟨T, hT1, fun w hw => ?_⟩
        choose t ht ht' using fun i => h7 _ (hT2 w hw i)
        refine ⟨t, funext ht', ?_⟩
        rw [show κ ∘ t = e' ∘ w from funext ht]
        exact hΦ m ζ hζ w (hT1 ▸ Submodule.subset_span hw)
  have h12 : ‖g ∘ α'‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Function.comp_apply, hg, ← hκ, show κ (α' i) = e (α i) from congrFun h9 i, he]
    exact (norm_le_pi_norm α i).trans h1
  have h13 : AlgebraicIndependent L (g ∘ a) :=
    algebraicIndependent_comp_transfer σ κ g hσ (fun _ => rfl) a (by rw [show κ ∘ a = e ∘ u from funext ha1]; exact hu')
  have h14 := hT k L D h r c z _ γ (g ∘ α') z1 z2 z3 z4 z5 h13 (hγ D _) fun i => by
    simp only [α', Function.comp_apply, map_sum, map_mul]; rfl
  have h15 := eval_eq_zero_of_forall_eval_jt_eq_zero hD hM hp hpD hΨ h12 h11 (fun v => S2 v _ h8) (fun n hn i => h8 (S3 n hn i)) h14 hf h0
  rw [← h10]
  exact eval2_eq_zero_of_eval_comp_eq_zero e' κ g f _ (fun m => h7 _ (S4 m)) h15
end ProPGrothendieck.SeriesGrowthTranscendence
