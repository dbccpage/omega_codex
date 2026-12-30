import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Connected
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Extension
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Frames
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Integrals
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Links
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Scalars
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Rational
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Inertia
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open Matrix MumfordTateTateForms.LG Family ProP.Count TensorProduct

namespace Fontaine
variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ ≃+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}

def largeFields (p : ℕ) [Fact p.Prime] : Filter (IntermediateField ℚ_[p] ℂ_[p]) where
  sets := {s | ∃ L : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] L ∧ ∀ K ≥ L, K ∈ s}
  univ_sets := ⟨⊥, inferInstance, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨L, fin, h⟩ le => ⟨L, fin, fun K hK => le (h K hK)⟩
  inter_sets := fun ⟨L, _, h⟩ ⟨L', _, h'⟩ =>
    ⟨L ⊔ L', inferInstance, fun K hK => ⟨h K (le_sup_left.trans hK), h' K (le_sup_right.trans hK)⟩⟩

theorem exists_large_field (formal : FormalMapExists p) (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z) {F U}
    (M : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U)
    (alg : ∀ β β', IsAlgebraic ℚ_[p] (ι (null (Z y) β / null (Z y) β'))) {N : Set (ℂ ≃+* ℂ)}
    (hN : N ∈ decomposition ι) {S : Finset (Mx g ℤ)} (hS : ∀ φ ∈ S, IsHom (Z y) (Z y) φ) :
    ∃ K : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] K ∧ Normal ℚ_[p] K ∧
      (∀ f ∈ Φ.Reg, ι (f y) ∈ K) ∧ (∀ σ ∈ galoisGroup ι K, σ ∈ N ∧ IsConjugate σ (Z y) (Z y)) ∧
      ∀ φ ∈ S, ∃ m : ℕ, m ≠ 0 ∧ ∃ Q ψ, IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y F U (m • φ) Q ψ ∧
        ∀ a, ∃ h, MvPowerSeries.constantCoeff h = 0 ∧ HasCoeffsIn (integers K) h ∧
          BoundedBy (p : ℝ)⁻¹ (ψ a - h) := by
  have key {P : IntermediateField ℚ_[p] ℂ_[p] → Prop} (h : ∀ᶠ K in largeFields p, P K) :
      ∃ K : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] K ∧ Normal ℚ_[p] K ∧ P K := by
    obtain ⟨L, _, h⟩ := h
    obtain ⟨K, le, fin, normal⟩ := Rational.exists_normal_ge L
    exact ⟨K, fin, normal, h K le⟩
  have mem := G.integral.mem
  refine key (.and ?_ (.and ?_ (S.eventually_all.2 fun φ hφ => ?_)))
  · obtain ⟨L, fin, -, -, -, h⟩ := Rational.exists_field G alg
    exact ⟨L, fin, fun K le f hf => le (h f hf)⟩
  · have variety : IsVarietyOver {c | IsAlgebraic ℚ_[p] (ι c)} (Z y) := ⟨(G.std.sieg y mem).1, fun β β' =>
      isAlgebraic_algebraMap (R := IntermediateField.adjoin ℚ {c | IsAlgebraic ℚ_[p] (ι c)})
        ⟨_, IntermediateField.subset_adjoin _ _ (alg β β')⟩⟩
    exact exists_galoisGroup_subset (Filter.inter_mem hN
      (decomposition_le_fixing (fun _ => id) (Varieties.eventually_isConjugate variety)))
  · obtain ⟨l, -, hΦ⟩ := G.fam
    obtain ⟨m, hm, h⟩ := formal _ _ _ Φ ι r y Z G F U φ M
      ((Rational.hom_iff_isHom G.std hΦ mem mem).2 (hS φ hφ))
    obtain ⟨Q, ψ, h⟩ := h 1
    obtain ⟨L, fin, hL⟩ := h.finite (Rational.isAlgebraic_coordinate G alg)
    exact ⟨L, fin, fun K le => ⟨_, by simpa, Q, ψ, h, fun a => (hL a).imp fun _ k =>
      ⟨k.1, fun d => ⟨le (k.2.1 d).1, (k.2.1 d).2⟩, k.2.2⟩⟩⟩

theorem hasPeriodMatrices (ring : PeriodRingExists) (map : PeriodMapExists) (formal : FormalMapExists p)
    (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z) {F U} (M : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U)
    (alg : ∀ β β', IsAlgebraic ℚ_[p] (ι (null (Z y) β / null (Z y) β'))) {τ : ℂ ≃+* ℂ}
    (hτ : IsInertial ι τ) {e : ℕ} {f : ℕ → Mx g ℂ}
    (hf : ∀ k ≤ e, ∃ w F' U', ∃ T : Mx g ℂ_[p], IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r w Z ∧
      IsModel Φ (ι : ℂ →+* ℂ_[p]) r w F' U' ∧ IsConjugate (τ ^ k) (Z y) (Z w) ∧
      (f k).map ι = T * (Φ.per y).map ι ∧ ∀ i, IsBounded (F'.quasiLog i - ∑ j, T i j • F.quasiLog j)) :
    HasPeriodMatrices ι (Z y) e f τ := by
  intro N hN S hS
  obtain ⟨K, fin, normal, reg, small, maps⟩ := exists_large_field formal G M alg hN hS
  obtain ⟨ε, D, hε, hD⟩ := exists_isConnectedPart G M
  obtain ⟨P⟩ := ring p K ε G.ne_two fin normal hε
  have hF := (M.isOver K reg).1
  obtain ⟨π, hπ⟩ := map p g K ε F P D hε hF
  have per := isSimilitude_per G
  suffices ∃ X, IsPeriodMatrixOn ι (Z y) e f (periodAlgebra P hτ) S (complexSpan D.T) X from
    let ⟨X, hX⟩ := this
    ⟨_, _, _, _, _, _, X, galoisGroup_mem_decomposition, fun σ h => (small σ h).1, hX⟩
  let j : P.B →+* ℂ_[p] ⊗[K] P.B := Algebra.TensorProduct.includeRight.toRingHom
  have smul (c : ℤ_[p]) (b : P.B) : j (ofInt K c • b) = toComplex p c • j b := tmul_smul ..
  refine exists_isPeriodMatrixOn _ (fun t => j ∘ π t) _ (per.inv.map (ι : ℂ →+* ℂ_[p]))
    (fun σ h => (small σ h).2)
    (fun σ h σ' h' => hD.commutator_mem σ σ' h.1 h'.1 (small σ h).2 (small σ' h').2)
    (fun s t => ?_) (fun c t => ?_) (fun s t => ?_) (fun σ h s => ?_) (fun φ hφ => ?_) fun k hk t => ?_
  · rw [hπ.map_add, map_comp_add]
  · rw [hπ.map_smul]
    exact funext fun _ => smul ..
  · rw [← Transport.map_riemannForm j, ← comp_mulVec, ← RingHom.map_dotProduct, hπ.legendre]
    exact smul ..
  · obtain ⟨t, ht, pt⟩ := hD.gal σ h.1 (small σ h).2
      (fun a i => h.2 _ (reg _ (Φ.Reg.algebraMap_mem (r a i)))) s
    refine ⟨t, ht, ?_⟩
    rw [← hπ.gal _ s t (fixes_transfer.2 h) fun m => funext (pt m)]
    rfl
  · obtain ⟨m, hm, Q, ψ, h, near⟩ := maps φ hφ
    refine ⟨m, hm, (deRham Φ y (m • φ)).map (ι : ℂ →+* ℂ_[p]), ?_, fun s => ?_⟩
    · rw [← Matrix.map_mul, deRham, mul_assoc, nonsing_inv_mul_cancel_left _ _ per.isUnit_det,
        Matrix.map_mul, map_map_intCast]
    obtain ⟨t, ht, pt⟩ := hD.map _ Q ψ h s
    refine ⟨t, ht, funext fun i => (tmul_period_eq hπ hF h.constantCoeff_eq h.integral near
      (fun i => (h.quasiLog i).isBounded fun i => ⟨1, M.boundedBy i⟩) pt i).trans ?_⟩
    exact Finset.sum_congr rfl fun a _ => by simp [j]
  · obtain ⟨w, F', U', T, G', M', conj, hT, bounded⟩ := hf k hk
    have inertial := Varieties.isInertial_pow hτ k
    obtain ⟨ρ, hρ, zeros⟩ := hD.conjugate _ w F' U' inertial G' M' conj
    have eq : (f k).map ι * (Φ.per y)⁻¹.map (ι : ℂ →+* ℂ_[p]) = T := by
      rw [hT, mul_assoc, ← RingHom.coe_coe ι, ← Matrix.map_mul, mul_nonsing_inv _ per.isUnit_det]
      simp
    ext a
    change ∑ i, ((f k).map ι * (Φ.per y)⁻¹.map (ι : ℂ →+* ℂ_[p])) (a.castAdd g) i *
      (1 * P.θ (P.gal (transfer ι (τ ^ k)) (π t i))) = 0
    simp only [eq, one_mul]
    refine sum_θ_period_eq_zero hπ hF (fixesResidues_transfer inertial)
      (isBounded_pderiv_quasiLog M'.isOver_top _) (bounded (a.castAdd g)) hρ fun m => ?_
    rw [Periods.quasiLog_castAdd]
    exact (zeros m t).imp fun _ h => ⟨h.1 a, h.2⟩

end Fontaine

open Fontaine in
theorem fontaine_of (p : ℕ) [Fact p.Prime] (ring : PeriodRingExists) (map : PeriodMapExists)
    (model : ModelExists p) (formal : FormalMapExists p) (horizontal : Horizontal p) : Fontaine p := by
  intro K₀ n g Φ ι r z Z τ e y w G slow hy alg hτ hw
  have Gy := G.of_inDisc hy
  obtain ⟨F, U, M⟩ := model _ _ _ Φ ι r y Z Gy
  choose F' U' M' using fun k hk => model _ _ _ Φ ι r _ Z (G.of_inDisc (hw k hk).1)
  choose T hT eq bounded using fun k hk => exists_transport model horizontal G slow hy (hw k hk).1 M (M' k hk)
  refine (hasPeriodMatrices ring map formal Gy M alg hτ fun k hk =>
    ⟨_, _, _, _, G.of_inDisc (hw k hk).1, M' k hk, (hw k hk).2, eq k hk, bounded k hk⟩).compares
    G.ne_two (G.std.sieg y hy.1).1 hτ.1 fun k hk => ?_
  rw [eq k hk]
  exact (hT k hk).mul ((isSimilitude_per Gy).map (ι : ℂ →+* ℂ_[p]))

end MainClauses.AnabelianReciprocity.ProP.Comparison
