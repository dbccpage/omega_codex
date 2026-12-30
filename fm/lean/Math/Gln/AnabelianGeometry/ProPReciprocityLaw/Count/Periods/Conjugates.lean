import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Power
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Disc

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Periods
open MumfordTateTateForms.LG Family Family.Varieties Index.Package
open Index (Specialisations decompositionSet moduli)

variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact l.Prime] [Fact p.Prime] {Φ : Raw K₀ n g}
  {Z : LevelRing.Lin n g} {ι : ℂ ≃+* ℂ_[p]} {y w : Fin n → ℂ} {σ τ : ℂ ≃+* ℂ} {Ω Ω' : Mat g ℂ}

theorem isVarietyOver_conjugate_iff (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω')
    (k : IsConjugate τ Ω Ω') {S : Set ℂ} : IsVarietyOver S Ω' ↔ τ '' moduli Ω ⊆ algebraicOver S := by
  obtain ⟨c, hc⟩ := k.2
  replace hc (β) : τ (null Ω β) = c * null Ω' β := congrFun hc β
  have c0 : c ≠ 0 := fun e => null_ne_zero h (funext fun β => by simpa [e] using hc β)
  have e (β β') : τ (null Ω β / null Ω β') = null Ω' β / null Ω' β' := by
    rw [map_div₀, hc, hc, mul_div_mul_left _ _ c0]
  refine ⟨?_, fun H => ⟨h', fun β β' => H ⟨_, ⟨β, β', rfl⟩, e β β'⟩⟩⟩
  rintro H _ ⟨_, ⟨β, β', rfl⟩, rfl⟩
  exact (e β β').symm ▸ H.2 β β'

section
variable (hS : LevelRing.Std Φ Z 0) (hF : Φ.Fam l) (hy : IsIntegralPoint Φ ι.toRingHom y)
  (hw : InDisc Φ ι.toRingHom y w) (hτ : IsInertial ι τ) (k : IsConjugate τ (Z y) (Z w))
include hS hF hy hw hτ k

theorem val_torsion (a m) : ∃ c ≠ 0, ∀ i,
    Φ.val ι.toRingHom y (ι ∘ Φ.y w) (Φ.Y (l ^ a) m i) = ι (c * τ (Φ.Y (l ^ a) m i y)) := by
  have h : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  have hΩ := isPeriodMatrix_fibre hS hy.mem
  obtain ⟨γ, hγ⟩ := exists_isTateMatrix l hΩ (isPeriodMatrix_fibre hS hw.1) k
  have tr := (tr_iff_isSpecialisationMatrix hS hF hy hw).2 (isSpecialisationMatrix_of_isInertial hτ hΩ hγ)
  obtain ⟨m', e⟩ := LevelRing.C.exists_isMulVecModPow a γ m
  obtain ⟨c, hc⟩ := tr.2.2.2 a m m' e
  obtain ⟨d, hd⟩ := (sends_iff_isTateMatrix hS hy.mem hw.1).2 hγ a m m' e
  obtain ⟨i, hi⟩ := ((LevelRing.C.pt_val h (isIntegralPoint_iff.1 hy) tr.2.1).sep h a m).1
  obtain ⟨j, hj⟩ := ((LevelRing.C.pt_ev τ.toRingHom hy.mem).sep h a m).1
  have c0 : c ≠ 0 := left_ne_zero_of_mul ((hc i).symm.trans_ne hi)
  have d0 : d ≠ 0 := left_ne_zero_of_mul ((hd j).symm.trans_ne hj)
  refine ⟨ι.symm c * d⁻¹, by simp [c0, d0], fun i => (hc i).trans ?_⟩
  beta_reduce at hd
  rw [hd, mul_assoc, inv_mul_cancel_left₀ d0]
  simp

theorem acts_conjugate (hσ : IsConjugate (τ⁻¹ * σ * τ) (Z y) (Z y)) :
    Acts Φ ι y (ι ∘ Φ.y w) σ (tate l (Z y) (τ⁻¹ * σ * τ)) := fun a m m' e => by
  obtain ⟨c, -, hc⟩ := val_torsion hS hF hy hw hτ k a m
  obtain ⟨c', c0, hc'⟩ := val_torsion hS hF hy hw hτ k a m'
  obtain ⟨d, hd⟩ := (sends_iff_isTateMatrix hS hy.mem hy.mem).2
    (isTateMatrix_tate l (isPeriodMatrix_fibre hS hy.mem) hσ) a m m' e
  refine ⟨ι (σ c * τ d / c'), fun i => ?_⟩
  have : σ (τ (Φ.Y (l ^ a) m i y)) = τ (d * Φ.Y (l ^ a) m' i y) := τ.symm_apply_eq.1 (hd i)
  beta_reduce
  rw [hc, hc', ι.symm_apply_apply, ← map_mul ι, map_mul σ, this, map_mul τ]
  congr 1
  field_simp

end

theorem exists_pow_fixes (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ m, 0 < m ∧ ∀ σ : ℂ ≃+* ℂ, ∀ c ∈ K, (σ ^ m) c = c := by
  have : NumberField K := {}
  let _ : MulAction (ℂ ≃+* ℂ) (K →+* ℂ) :=
    { smul := fun σ f => σ.toRingHom.comp f, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  refine ⟨Nat.card (Equiv.Perm (K →+* ℂ)), Nat.card_pos, fun σ c hc => ?_⟩
  exact congrArg (fun e : Equiv.Perm (K →+* ℂ) => e K.val.toRingHom ⟨c, hc⟩)
    ((map_pow (MulAction.toPermHom _ (K →+* ℂ)) σ _).trans pow_card_eq_one')

theorem HasBound.bounds {S G : Set ℂ} {Ψ : Specialisations ι S} {f : ℕ → Mx g ℂ} {d : ℕ}
    (H : HasBound Ψ G (IsHom Ω Ω) (fun i : Fin (n + 1) => shift τ i (tate l Ω)) (f ·) d) (hl : l ≠ 2)
    (hΩ : IsPeriodMatrix Ω) (hG : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ G, σ c = c) → FixesConjugates Ω τ n σ)
    {M : Monodromy l Ω n} (filter : M.filter = Ψ.filter) (scale : M.scale = Ψ.scale)
    (image : ∀ᶠ j in Ψ.filter, ∀ γ ∈ M.group j, ∃ σ ∈ decompositionSet G (Ψ.map j),
      ∀ i, (γ i).val = shift τ i (tate l Ω) σ) : M.Bounds f d := fun Θ => by
  obtain ⟨C, hC⟩ := H Θ
  refine ⟨C, fun δ t source target φ _ hφ => ?_⟩
  obtain ⟨K, _, hK⟩ := hC δ t source target φ hφ
  obtain ⟨m, pos, fixes⟩ := exists_pow_fixes K
  refine ⟨m, pos, fun ρ s orbit => hK ρ s ?_⟩
  rw [filter, scale] at orbit
  filter_upwards [orbit, image] with j orbit image
  let D := decompositionGroup G (Ψ.map j)
  have le : M.powers m j ≤ ((fixingSubgroup (ℂ ≃+* ℂ) (K : Set ℂ)).subgroupOf D).map
      (action hl hΩ D fun σ ⟨_, k⟩ => hG σ k.1) := by
    refine (Subgroup.closure_le _).2 (Set.image_subset_iff.2 fun γ hγ => ?_)
    obtain ⟨σ, hσ, e⟩ := image γ hγ
    refine ⟨⟨σ, hσ⟩ ^ m, fun c => fixes σ c c.2, ?_⟩
    rw [map_pow]
    exact congrArg (· ^ m) (funext fun i => Units.ext (e i).symm)
  refine HasExponent.mono orbit ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨σ, hσ, rfl⟩ := le hγ
  exact ⟨σ, ⟨σ.2, fun c hc => hσ ⟨c, hc⟩⟩, rfl⟩

end MainClauses.AnabelianReciprocity.ProP.Count.Periods
