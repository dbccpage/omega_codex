import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.CrystallineComparison

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Matrix MumfordTateTateForms.LG Family ProP.Count TensorProduct Comparison Comparison.Fontaine

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ ≃+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}
  (axSenTate : ∀ (p : ℕ) [Fact p.Prime], AnabelianReciprocityLaw.DeRham.AxSenTate p)
include axSenTate

theorem hasSemilinearPeriods
    (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z) {F U} (M : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U)
    (alg : ∀ β β', IsAlgebraic ℚ_[p] (ι (null (Z y) β / null (Z y) β'))) {τ : ℂ ≃+* ℂ}
    (hτ : IsInertial ι τ) {e : ℕ} {f : ℕ → Mx g ℂ}
    (hf : ∀ k ≤ e, ∃ w F' U', ∃ T : Mx g ℂ_[p], IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r w Z ∧
      IsModel Φ (ι : ℂ →+* ℂ_[p]) r w F' U' ∧ IsConjugate (τ ^ k) (Z y) (Z w) ∧
      (f k).map ι = T * (Φ.per y).map ι ∧ ∀ i, IsBounded (F'.quasiLog i - ∑ j, T i j • F.quasiLog j)) :
    HasSemilinearPeriods ι (Z y) τ e f := by
  intro N hN S hS
  obtain ⟨K, fin, normal, reg, small, maps⟩ := exists_large_field (formalMapExists p) G M alg hN hS
  obtain ⟨ε, D, hε, hD⟩ := exists_isConnectedPart G M
  obtain ⟨P⟩ := periodRingExists axSenTate p K ε G.ne_two fin normal hε
  have hF := (M.isOver K reg).1
  obtain ⟨π, hπ⟩ := periodMapExists p g K ε F P D hε hF
  have per := isSimilitude_per G
  suffices ∃ X, IsPeriodMatrixOn ι (Z y) e f (periodAlgebra P hτ) S (complexSpan D.T) X from
    let ⟨X, hX⟩ := this
    ⟨_, _, _, _, _, _, X, galoisGroup_mem_decomposition, fun σ h => (small σ h).1,
      isSemilinear_periodAlgebra (axSenTate p) P hτ, hX⟩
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

theorem fontaine_comparesEndomorphisms_frame {τ : ℂ ≃+* ℂ} {e : ℕ} {w : ℕ → Fin n → ℂ}
    (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z) (slow : ∃ C, Φ.Slow (ι : ℂ →+* ℂ_[p]) C y)
    (alg : ∀ β β', IsAlgebraic ℚ_[p] (ι (null (Z y) β / null (Z y) β'))) (hτ : IsInertial ι τ)
    (hw : ∀ i, InDisc Φ (ι : ℂ →+* ℂ_[p]) y (w i)) (conj : ∀ i, IsConjugate (τ ^ i) (Z y) (Z (w i))) :
    ComparesEndomorphisms ι (Z y) τ e fun i => frame Φ ι y y (w i) := by
  obtain ⟨F, U, M⟩ := modelExists p _ _ _ Φ ι r y Z G
  choose F' U' M' using fun k => modelExists p _ _ _ Φ ι r _ Z (G.of_inDisc (hw k))
  choose T hT eq bounded using fun k =>
    exists_transport (modelExists p) (horizontal p) G slow ⟨G.integral.mem, by simp⟩ (hw k) M (M' k)
  refine (hasSemilinearPeriods axSenTate G M alg hτ fun k _ =>
    ⟨_, _, _, _, G.of_inDisc (hw k), M' k, conj k, eq k, bounded k⟩).comparesEndomorphisms
    G.ne_two (G.std.sieg y G.integral.mem).1 (fun k _ => ?_) (axSenTate p)
  rw [eq k]
  exact (hT k).mul ((isSimilitude_per G).map (ι : ℂ →+* ℂ_[p]))

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
