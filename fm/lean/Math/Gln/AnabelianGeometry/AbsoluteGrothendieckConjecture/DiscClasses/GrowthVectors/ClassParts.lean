import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.NormalForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.Independence

namespace AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}

variable {μ : ℝ}

def localizationAwaySSubring₂ (H : growthVectorHypotheses L r μ) : Subring (LeafSeriesFractionField m CC) where
  carrier := {x | MemLocalizationAwayS L.β r x}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, NLe_mul H.hr H.hβ a b⟩
  one_mem' := ⟨_, by simpa only [map_one] using localizedNormLe_C (r := r) L H.hβ 1⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, NLe_add H.hr a b⟩
  zero_mem' := ⟨0, NLe_zero⟩
  neg_mem' := fun ⟨_, a⟩ => ⟨_, NLe_neg a⟩

def normalRepresentativeLinearMap (hh : Fin R → PS m CC) : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin R → LeafSeriesFractionField m CC) where
  toFun := nr L hh
  map_add' := fun ψ φ => by
    funext j
    simp only [nr, mn, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 2; funext i; ring
  map_smul' := fun c ψ => by
    funext j
    simp only [nr, mn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1; funext i; ring

variable {L} {π : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin R → LeafSeriesFractionField m CC)} {e : Fin R → Fin R → LeafSeriesFractionField m CC} {C : ℝ}

theorem growthVectorSums_independent_mod_W0 (H : growthVectorHypotheses L r μ) (XX : Finset CC) (hX : ∀ x ∈ XX, ∀ x' ∈ XX, Near (L.β 0) μ x x' → x = x')
    (u : CC → Fin R → LeafSeriesFractionField m CC) (hu : ∀ x ∈ XX, u x ∈ growthVectorSums₂ L r μ {y | Near (L.β 0) μ x y})
    (h0 : ∑ x ∈ XX, u x ∈ L.W0) : ∀ x ∈ XX, u x ∈ L.W0 := by
  classical
  intro x hx
  rw [← Finset.add_sum_erase XX u hx] at h0
  refine th_cl_sep H x (hu x hx) (AddSubgroup.sum_mem _ fun x' hx' => ?_) h0
  obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx'
  exact growthVectorSums_mono (fun y hy hn => hne (hX x' hx' x hx (th_Near_trans H hy (th_Near_symm H hn)))) (hu x' hx')

theorem classPart_independent_mod_W0 (H : growthVectorHypotheses L r μ) (N : th_Nf L r π e C) (XX : Finset CC)
    (hX : ∀ x ∈ XX, ∀ x' ∈ XX, Near (L.β 0) μ x x' → x = x')
    (φ : CC → Fin R → LeafSeriesFractionField m CC) (hφ : ∀ x ∈ XX, φ x ∈ L.GrowthClassSpan r μ x) (h0 : ∑ x ∈ XX, φ x ∈ L.W0) :
    ∀ x ∈ XX, φ x ∈ L.W0 := by
  intro x hx
  refine (N.ker _).mp (th_indep (localizationAwaySSubring₂ L H) XX
    (fun x => (growthVectorSums₂ L r μ {y | Near (L.β 0) μ x y}).map π.toAddMonoidHom) ?_ ?_ ?_ (fun x => π (φ x)) ?_ ?_ x hx)
  · rintro x _ ⟨u, hu, rfl⟩ j
    obtain ⟨-, K, hK⟩ := isCocycleWithLocalizedMinors_of_mem_growthVectorSums H hu
    exact ⟨_, N.bd u K hK j⟩
  · rintro x c hc _ ⟨u, hu, rfl⟩
    exact ⟨c • u, smul_mem_growthVectorSums₂ H (th_cl_shift H x) hc hu, π.map_smul c u⟩
  · intro n hn hs
    choose! u hu hun using hn
    intro y hy
    rw [← hun y hy]
    refine (N.ker _).mpr (growthVectorSums_independent_mod_W0 H XX hX u hu ((N.ker _).mp ?_) y hy)
    rw [map_sum, ← hs]
    exact Finset.sum_congr rfl hun
  · intro y hy
    have := Submodule.mem_map_of_mem (f := π) (hφ y hy)
    rw [LeafModule₂.GrowthClassSpan, Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, mem_growthVectorSums_of_growthVector (y := y) (th_Near_refl H y) hu, rfl⟩
  · rw [← map_sum]
    exact (N.ker _).mpr h0

theorem growth_class_part_properties (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.BTh p := by
  intro hBase hRun hMul CC _ _ _ _ _ m h R f L r μ hSt hCond
  classical
  have hM := hMul CC m h R f L r μ hSt hCond
  obtain ⟨hh, U, hD⟩ := hSt
  obtain ⟨-, ru2, ru3, ru4⟩ := hRun CC μ hD.rg.np hCond.1
  obtain ⟨-, -, hW0, hd0, le01, -, -, hT1, hT0, -, sep, ⟨C, hC, -, hb⟩, hn, hMO, -⟩ :=
    hBase CC m h R f L r hh U hD
  have H : growthVectorHypotheses L r μ := ⟨fun i => (hD.rg.gen i).1.le, (hD.rg.gen 0).1, hD.rg.add, hCond.1,
    fun P ψ hψ => connectionPolynomial_mem_of_stable L L.W1 (fun ψ hψ => nabla_mem_of_theta_stable L L.W1 hT1 hψ) P hψ,
    fun P ψ hψ => connectionPolynomial_mem_of_stable L L.W0 (fun ψ hψ => nabla_mem_of_theta_stable L L.W0 hT0 hψ) P hψ, le01, sep,
    fun γ v K hK hv => (hM γ v K hK hv).1, fun γ v K hK hv => (hM γ v K hK hv).2.1,
    fun γ v K hK hv => (hM γ v K hK hv).2.2.2, ru2, ru4⟩
  have N : th_Nf L r (normalRepresentativeLinearMap L hh) (fun j => pj L U (Pi.single j 1)) C := by
    refine ⟨hC, fun ψ => ⟨fun h0 => ?_, fun h0 => ?_⟩, fun ψ K hK => ((hb ψ K).1 hK).2, fun j => ⟨(hn _).2.1, ?_⟩,
      fun ψ hψ => ?_⟩
    · have := (hn ψ).1
      rwa [show nr L hh ψ = 0 from h0, sub_zero] at this
    · funext j
      show nr L hh ψ j = 0
      simp only [nr, (hW0 ψ).mp h0, mul_zero, Finset.sum_const_zero]
    · refine ⟨_, ((hb _ _).2 ((hb (Pi.single j 1) 1).2 fun i => ?_).2).1⟩
      by_cases hi : i = j
      · subst hi
        simpa only [map_one, norm_one, Pi.single_eq_same] using localizedNormLe_C (r := r) L H.hβ 1
      · rw [Pi.single_eq_of_ne hi]; exact NLe_zero
    · have h1 : nr L hh ψ ∈ L.W1 := by
        have := L.W1.sub_mem hψ (le01 (hn ψ).1)
        rwa [sub_sub_cancel] at this
      have h2 := (hn (nr L hh ψ)).2.2
      have h3 := (hn ψ).1
      rw [← h2.1 h1, h2.2] at h3
      exact h3
  refine ⟨fun ⟨Γ, l, hS⟩ => ?_, fun q v γ G => ⟨?_, classPart_eq_W0_sup_span H G, th_W1_eq H N G, growthVectors_mem_classPart H, fun XX hX =>
    ⟨classPart_independent_mod_W0 H N XX hX, ?_⟩⟩⟩
  · choose a ha using fun j => (hMO _).mp (N.mr j).2
    choose φ h1 h2 using fun j => hS _ (N.mr j).1 (a j) (ha j)
    exact th_gens_of N Γ φ (fun j γ hγ => (h1 j γ hγ).1) h2
  · obtain ⟨C0, hC0⟩ := hD.rg.bdd
    obtain ⟨Z, hZ⟩ := th_cover (hD.rg.add 0) hD.rg.np (hC0 0) hCond.1
    obtain ⟨Γ, -, hF, hΓ⟩ := ru3 ((Finset.univ ×ˢ Z).image fun x : Fin q × CC => γ x.1 + x.2)
    obtain ⟨C2, hC2, h2⟩ := exists_boundedDecomposition_of_bounded H N G (Γ := Γ) fun k a => by
      obtain ⟨z, hz, h1⟩ := hZ a
      obtain ⟨y', hy', h3⟩ := hΓ (γ k + z) (Finset.mem_image.mpr ⟨(k, z), by simpa using hz, rfl⟩)
      refine ⟨y', hy', ?_⟩
      rw [norm_sub_rev, show γ k + L.β 0 a - y' = (L.β 0 a - z) + (γ k + z - y') by ring]
      exact norm_add_le_of_norm_le_of_norm_le h1 h3
    exact ⟨Γ, hF, th_Acts H hC2 h2, C2, h2⟩
  · have h1 : Module.finrank (LeafSeriesFractionField m CC) L.W0 = 1 := finrank_span_singleton hd0
    rw [th_finrank L.W0 (L.GrowthClassSpan r μ) (W0_le_classPart H) XX (classPart_independent_mod_W0 H N XX hX), h1]

end
end AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
