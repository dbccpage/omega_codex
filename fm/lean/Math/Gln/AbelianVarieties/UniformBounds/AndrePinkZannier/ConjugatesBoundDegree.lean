import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.FieldDegrees

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P.ConjugatesBoundDegree
open SiegelZilberPink SiegelEffective MvPolynomial

theorem parallel_of_dim_eq_zero (k2 : F.K2) (kr : F.KrullDimensionRank) (n1 : F.N1) {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : F.Model Y θ 𝒯)
    {W : Set A} (hW : F.Subvariety Y (F.fm θ) W) (d : F.dim Y (F.fm θ) W = 0) {p q : A} (hp : p ∈ W) (hq : q ∈ W) : Par (θ p) (θ q) := by
  obtain ⟨T, hT, e⟩ := hW.1
  have mem : ∀ τ, τ ∈ W ↔ τ ∈ Y ∧ ∀ f ∈ T, f τ = 0 := fun τ => Set.ext_iff.1 e τ
  have s := (k2 A κ Y θ 𝒯 m).1 {p} (Set.singleton_subset_iff.2 ((mem p).1 hp).1) ⟨p, rfl⟩ fun f _ f' _ h =>
    (mul_eq_zero.1 (h p rfl)).imp (fun a τ (t : τ = p) => by rw [t]; exact a) fun a τ (t : τ = p) => by rw [t]; exact a
  have sub : {τ ∈ Y | ∀ f ∈ F.fm θ, (∀ y ∈ ({p} : Set A), f y = 0) → f τ = 0} ⊆ W := fun τ h =>
    (mem τ).2 ⟨h.1, fun f t => h.2 f (hT t) fun y (u : y = p) => by rw [u]; exact ((mem p).1 hp).2 f t⟩
  have hq' : q ∈ {τ ∈ Y | ∀ f ∈ F.fm θ, (∀ y ∈ ({p} : Set A), f y = 0) → f τ = 0} := by_contra fun h => by
    have := ((n1 A Y _ (kr A κ Y θ 𝒯 m).1).2.2.2.2 _ s).2 W hW ⟨sub, fun t => h (t hq)⟩
    omega
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (m.ne p ((mem p).1 hp).1)
  replace hj : θ p j ≠ 0 := hj
  have k : θ q = (θ q j / θ p j) • θ p := funext fun i => by
    have := hq'.2 _ ⟨1, C (θ p j) * X i - C (θ p i) * X j, ((isHomogeneous_X ℂ i).C_mul _).sub ((isHomogeneous_X ℂ j).C_mul _), fun _ => trivial, rfl⟩
      fun y (u : y = p) => by simp [u, mul_comm]
    simp only [map_sub, map_mul, eval_C, eval_X] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination this
  exact ⟨_, fun z => m.ne q hq'.1 (by rw [k, z, zero_smul]), k⟩

theorem cnt (aut : F.ComplexAutOfAlgIndependent) (E : Subfield ℂ) (hE : Countable E) {κ ι : Type} [Fintype κ] {x : κ → ℂ} (x0 : x ≠ 0) {𝒲 : Set ι} (fin : 𝒲.Finite)
    (R : (ℂ ≃+* ℂ) → ι → Prop) (h1 : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∃ W ∈ 𝒲, R σ W)
    (h2 : ∀ σ σ' W, R σ W → R σ' W → Par (fun c => σ (x c)) fun c => σ' (x c)) : F.DegLe E 𝒲.ncard x := by
  obtain ⟨-, a2, a3⟩ := aut E hE
  obtain ⟨d, σ, fx, -, ⟨L, l1, l2, l3⟩, inj⟩ := a3 κ x x0 fun c₀ c => a2 _ (by
    have s : ∀ W, {y | ∃ σ, R σ W ∧ y = σ (x c / x c₀)}.Subsingleton := by
      rintro W _ ⟨σ, r, rfl⟩ _ ⟨σ', r', rfl⟩
      obtain ⟨t, t0, e⟩ := h2 σ σ' W r r'
      have e' : ∀ i, σ' (x i) = t * σ (x i) := fun i => congrFun e i
      rw [map_div₀, map_div₀, e', e', mul_div_mul_left _ _ t0]
    refine (fin.countable.biUnion fun W _ => (s W).countable).mono ?_
    rintro _ ⟨σ, f, rfl⟩
    obtain ⟨W, m, r⟩ := h1 σ f
    exact Set.mem_iUnion₂.2 ⟨W, m, σ, r, rfl⟩)
  choose W m r using fun i => h1 (σ i) (fx i)
  have := Set.ncard_le_ncard_of_injOn (s := Set.univ) W (fun i _ => m i) (fun i _ i' _ e => inj i i' (h2 _ _ (W i') (e ▸ r i) (r i'))) fin
  exact ⟨L, l1, l2.trans (by simpa using this), l3⟩

theorem parallel_of_parallel_of_parallel {κ : Type} {x y u v : κ → ℂ} (a : Par x u) (b : Par y v) (c : Par u v) : Par x y := by
  obtain ⟨a, a0, rfl⟩ := a
  obtain ⟨b, b0, rfl⟩ := b
  obtain ⟨c, c0, e⟩ := c
  exact ⟨b⁻¹ * (c * a), mul_ne_zero (inv_ne_zero b0) (mul_ne_zero c0 a0), by rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ b0]⟩

theorem main (gal : OptimalGaloisInvariance) (f : SiegelBackgroundResults) : OptimalPointDegreeBound := by
  intro g h N l1 l2 s hs K δ ω V τ ⟨𝒢, hG, hV⟩ hK fw op
  have hmod := f.firstAuxiliaryFact g N _ l1.1
  have hsp := f.fTS g N _ l1.1 l1.2
  have N0 := l1.1.1
  have hζ : zt N ^ (2 * N ^ 2) = 1 := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
    rw [zt, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  obtain ⟨t, t1, t2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒢).1 (IsNoetherian.noetherian (Ideal.span 𝒢))
  obtain ⟨B, hB⟩ : ∃ B : Set ℂ, B = ((⋃ P ∈ (t : Set (MvPolynomial (LevelCharacteristic g N) ℂ)), Set.range fun m => P.coeff m) ∪
    Set.range fun c : LevelCharacteristic h N × LevelCharacteristic h N => ratio N c.1 s c.2) ∪ {zt N} := ⟨_, rfl⟩
  have cB : B.Countable := by
    rw [hB]
    exact ((t.countable_toSet.biUnion fun P _ => Set.countable_range _).union (Set.countable_range _)).union (Set.countable_singleton _)
  have cE : Countable (Subfield.closure B) :=
    Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max B).trans (max_le cB.le_aleph0 le_rfl))
  have b1 : ∀ P ∈ t, ∀ m, P.coeff m ∈ B := fun P p m => by
    rw [hB]
    exact .inl (.inl (Set.mem_iUnion₂.2 ⟨P, p, m, rfl⟩))
  have b2 : ∀ c₀ c, ratio N c₀ s c ∈ B := fun c₀ c => by
    rw [hB]
    exact .inl (.inr ⟨(c₀, c), rfl⟩)
  have b3 : zt N ∈ B := by
    rw [hB]
    exact .inr rfl
  have cut : IsCutOutByForms (siegel g) (thetaNull₂ N) B δ V := by
    refine ⟨t, fun P p => ⟨(hG P (t1 p)).1, b1 P p⟩, hV.trans (Set.ext fun p => and_congr_right fun _ => ⟨fun k P m => k P (t1 m), fun k P m => ?_⟩)⟩
    exact (t2.le.trans (Submodule.span_le.2 k : _ ≤ RingHom.ker (eval (thetaNull₂ N p)))) (Submodule.subset_span m)
  have hτ : τ ∈ siegel g := by
    obtain ⟨W, o, m, -⟩ := op
    have := o.2.1 m
    rw [hV] at this
    exact this.1
  obtain ⟨L, a1, a2, a3⟩ := cnt f.complexAutOfAlgIndependent₂ _ cE (hmod.ne τ hτ) fw.1
    (fun σ W => U.Sub N W ∧ U.dm N W = 0 ∧ ∃ p ∈ W, Par (fun c => σ (thetaNull₂ N τ c)) (thetaNull₂ N p)) (fun σ fx => by
      have fx' : ∀ y ∈ B, σ y = y := fun y m => fx y (Subfield.subset_closure m)
      obtain ⟨p, cj, -⟩ := hsp.gal σ (fx' _ b3) τ hτ
      obtain ⟨W, o, m, d⟩ := gal g h N l1 l2 s hs σ B V τ p (fx' _ b3) fx' b2 (cut.closed subset_rfl) cj op
      exact ⟨W, o, o.1, d, p, m, cj.2.2⟩)
    fun σ σ' W ⟨o, d, p, m, a⟩ ⟨_, _, q, m', b⟩ => parallel_of_parallel_of_parallel a b (parallel_of_dim_eq_zero f.fK2 f.fKR f.fN1 hmod o d m m')
  have g0 : IsFiniteOverPurelyTranscendental.Gen (Subfield.closure B) ω (Set.range fun c : LevelCharacteristic g N × LevelCharacteristic g N => ratio N c.1 τ c.2) :=
    ⟨L, a1, a2.trans fw.2.1, Set.range_subset_iff.2 fun c => a3 c.1 c.2⟩
  obtain ⟨L₀, c1, c2, c3⟩ := hK
  have g1 : IsFiniteOverPurelyTranscendental.Gen K 1 (L₀ : Set ℂ) := ⟨L₀, c1, c2, subset_rfl⟩
  obtain ⟨M, d1, d2, d3⟩ := g1.trans fun L₁ u => (IsFiniteOverPurelyTranscendental.gen_root (A := L₁) (by positivity) hζ).trans fun L₂ v => g0.over (E := L₂) fun a => by
    refine (Subfield.closure_le.2 fun y m => ?_ : Subfield.closure B ≤ (algebraMap L₂ ℂ).fieldRange) a.2
    refine ⟨⟨y, ?_⟩, rfl⟩
    rw [hB] at m
    rcases m with (m | ⟨c, rfl⟩) | m
    · obtain ⟨P, p, i, rfl⟩ := Set.mem_iUnion₂.1 m
      exact L₂.algebraMap_mem ⟨_, L₁.algebraMap_mem ⟨_, (hG P (t1 p)).2 i⟩⟩
    · exact L₂.algebraMap_mem ⟨_, u (c3 c.1 c.2)⟩
    · exact v m
  exact ⟨M, d1, d2.trans (one_mul _).le, fun c₀ c => d3 ⟨(c₀, c), rfl⟩⟩
end AndrePinkZannierTheory.P.ConjugatesBoundDegree

theorem AndrePinkZannierTheory.P.dgp (gal : AndrePinkZannierTheory.OptimalGaloisInvariance) (f : SiegelEffective.SiegelBackgroundResults) : AndrePinkZannierTheory.OptimalPointDegreeBound := AndrePinkZannierTheory.P.ConjugatesBoundDegree.main gal f
