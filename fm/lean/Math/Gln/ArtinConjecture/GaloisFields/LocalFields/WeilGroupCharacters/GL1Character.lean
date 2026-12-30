import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.TateConductor
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5e_gl1rep
open LocalCorrespondence

theorem exists_unif (y : LocalCorrespondence.LF) : ∃ ϖ : y.Kˣ, RamanujanSelberg.Unif y.v ϖ := by
  obtain ⟨a, ha⟩ := y.v.valuedAdicCompletion_surjective y.F (WithZero.exp (-1 : ℤ))
  have h0 : a ≠ 0 := by
    intro h; rw [h, map_zero] at ha; exact WithZero.exp_ne_zero ha.symm
  exact ⟨Units.mk0 a h0, ha⟩

theorem one_lt_q (y : LocalCorrespondence.LF) : 1 < y.q := by
  rw [LocalCorrespondence.LF.q, Nat.one_lt_iff_ne_zero_and_ne_one]
  exact ⟨fun h => y.v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h),
    fun h => y.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)⟩

theorem deg_of_norm {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {y : LocalCorrespondence.LF} (w : y.W) (h : ‖(a y w : y.K)‖ = 1) :
    LocalCorrespondence.LF.deg w = 0 := by
  rw [(ha y).2.1 w] at h
  have hq : (1 : ℝ) < y.q := by exact_mod_cast one_lt_q y
  exact zpow_right_injective₀ (by linarith) (ne_of_gt hq) (show (y.q : ℝ) ^ LocalCorrespondence.LF.deg w = (y.q : ℝ) ^ (0 : ℤ) by simpa using h)

theorem irr_one {G : Type} [Monoid G] (ρ : Representation ℂ G ℂ) : ρ.IsIrreducible := by
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨fun S => ?_⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top S.toSubmodule with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

def detCharacterRep {y : LocalCorrespondence.LF} (ω : y.Kˣ →* ℂˣ) : Representation ℂ (y.G 1) ℂ where
  toFun g := (ω (Matrix.GeneralLinearGroup.det g) : ℂ) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' g h := by
    apply LinearMap.ext; intro v
    simp [mul_assoc, mul_left_comm]

theorem ker_open {y : LocalCorrespondence.LF} (ω : y.Kˣ →* ℂˣ) (r : ℝ) (hr : 0 < r)
    (h : ∀ z : y.Kˣ, ‖(z : y.K) - 1‖ < r → ω z = 1) (v : ℂ) : IsOpen {g : y.G 1 | detCharacterRep ω g v = v} := by
  let H : Subgroup (y.G 1) := (ω.comp Matrix.GeneralLinearGroup.det).ker
  have hH : IsOpen (H : Set (y.G 1)) := by
    apply Subgroup.isOpen_of_mem_nhds H (g := 1)
    have hc : Continuous fun g : y.G 1 => ‖g.val.det - 1‖ :=
      (Units.continuous_val.matrix_det.sub continuous_const).norm
    refine Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds (show ‖(1 : y.G 1).val.det - 1‖ < r by simpa using hr)) ?_
    intro g hg
    exact MonoidHom.mem_ker.2 (h _ (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hg))
  by_cases hv : v = 0
  · simp [hv]
  convert hH using 1
  ext g
  simp [detCharacterRep, H, hv, MonoidHom.mem_ker]

theorem gl1rep (hA : ArtinGalois.EllipticWhittakerLocal.WeilCharacterSmooth) : ArtinGalois.EllipticWhittakerLocal.GL1RepSt := by
  intro a εf rr hL y χ
  obtain ⟨ϖ, hϖ⟩ := exists_unif y
  obtain ⟨f, hf⟩ := hA a εf rr hL y χ ϖ hϖ
  have ha : LocalCorrespondence.IsArt a := hL.1
  let δ : y.W →* ℂˣ := (Matrix.detMonoidHom.comp χ.ρ).toHomUnits
  have hk : (a y).ker ≤ δ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    have h1 : χ.ρ w = 1 := by
      apply hf w
      · rw [hw]; simp [ArtinGalois.EllipticPrimeRank.Congr]
      · exact deg_of_norm ha w (by rw [hw]; simp)
    apply Units.ext
    simp [δ, h1]
  let ω : y.Kˣ →* ℂˣ := (a y).liftOfSurjective (ha y).1 ⟨δ, hk⟩
  have hω : ∀ w, ω (a y w) = δ w := fun w => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hr : 0 < min ‖(ϖ : y.K) ^ f‖ 1 := lt_min (norm_pos_iff.2 (pow_ne_zero _ ϖ.ne_zero)) one_pos
  have htriv : ∀ z : y.Kˣ, ‖(z : y.K) - 1‖ < min ‖(ϖ : y.K) ^ f‖ 1 → ω z = 1 := by
    intro z hz
    obtain ⟨w, rfl⟩ := (ha y).1 z
    have hn : ‖(a y w : y.K)‖ = 1 := by
      have h1 : ‖(a y w : y.K) - 1‖ < ‖(1 : y.K)‖ := by rw [norm_one]; exact lt_of_lt_of_le hz (min_le_right _ _)
      have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
      rw [sub_add_cancel, max_eq_right h1.le, norm_one] at h2
      exact h2
    have h1 : χ.ρ w = 1 := hf w (le_of_lt (lt_of_lt_of_le hz (min_le_left _ _))) (deg_of_norm ha w hn)
    rw [hω]
    apply Units.ext
    simp [δ, h1]
  refine ⟨{ V := ℂ, π := detCharacterRep ω, smooth := ker_open ω _ hr htriv, irr := irr_one _ }, ω, fun w => ?_, fun g v => rfl⟩
  rw [hω]; rfl

end ArtinGaloisProofs.a5e_gl1rep

theorem ArtinGalois.EllipticWhittakerLocal.gl1RepOfSmoothCharacter_holds : ArtinGalois.EllipticWhittakerLocal.GL1RepOfSmoothCharacter := by
  unfold ArtinGalois.EllipticWhittakerLocal.GL1RepOfSmoothCharacter
  exact ArtinGaloisProofs.a5e_gl1rep.gl1rep
