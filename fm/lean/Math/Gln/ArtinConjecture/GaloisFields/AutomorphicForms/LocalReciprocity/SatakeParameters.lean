import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.SphericalCuspForm
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.SatakeNormalisation
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SatakeLocalReciprocity
open LocalCorrespondence (lf)

section glob
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem sat_unique {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} (h0 : φ ≠ 0) {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) : a = b := by
  obtain ⟨ϖ, hϖ⟩ := (RamanujanSelberg.hkL F n v).2.2.1
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := not_forall.1 fun h => h0 (funext h)
  have hq : (0 : ℝ) < RamanujanSelberg.q v := by
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot)
  have hs : ∀ i ≤ n, a.esymm i = b.esymm i := fun i hi => by
    have h3 := (ha.2.2 ϖ hϖ i hi g).symm.trans (hb.2.2 ϖ hϖ i hi g)
    have h4 : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ (i * (n - i)) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')
    exact mul_left_cancel₀ h4 (mul_right_cancel₀ hg h3)
  have hp : (a.map fun z => Polynomial.X - Polynomial.C z).prod =
      (b.map fun z => Polynomial.X - Polynomial.C z).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha.1, hb.1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hs j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have := congrArg Polynomial.roots hp
  simpa [Polynomial.roots_multiset_prod_X_sub_C] using this

theorem sph_of {φ χ : RamanujanSelberg.G F n → ℂ} (hφ : ArtinGalois.Aut.Sph φ)
    (hχ : ∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u φ b → RamanujanSelberg.Sat u χ b) : ArtinGalois.Aut.Sph χ := by
  filter_upwards [hφ, hχ] with u ⟨a, ha⟩ h
  exact ⟨a, h a ha⟩

theorem loc_of {v : RamanujanSelberg.Pl F} {φ χ : RamanujanSelberg.G F n → ℂ} (hφ : ArtinGalois.Aut.Sph φ) (hc : RamanujanSelberg.IsCuspForm χ)
    (hχ : ∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u φ b → RamanujanSelberg.Sat u χ b) {σ : LocalCorrespondence.Irr (lf v) n}
    (h : ArtinGalois.Aut.Loc v φ σ) : ArtinGalois.Aut.Loc v χ σ := by
  obtain ⟨-, T, hT0, hTe, hTc⟩ := h
  refine ⟨sph_of hφ hχ, T, hT0, hTe, fun y hy => ⟨(hTc y hy).1, ?_⟩⟩
  filter_upwards [hφ, hχ, (hTc y hy).2] with u ⟨a, ha⟩ h1 h2
  intro b hb
  have e := sat_unique hc.ne hb (h1 a ha)
  subst e
  exact h2 _ ha

theorem loc_inj {v : RamanujanSelberg.Pl F} {σ : LocalCorrespondence.Irr (lf v) n} {T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ)}
    (hT0 : T ≠ 0) (hTe : ∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding v g)) : Function.Injective T := by
  rw [← LinearMap.ker_eq_bot]
  have hst : ∀ (g : (lf v).G n) ⦃y : σ.V⦄, y ∈ LinearMap.ker T → σ.π g y ∈ LinearMap.ker T := fun g y hy => by
    simp only [LinearMap.mem_ker] at hy ⊢
    funext x
    rw [hTe, hy]
    rfl
  rcases σ.irr.eq_bot_or_eq_top ⟨LinearMap.ker T, hst⟩ with e | e
  · exact congrArg Subrepresentation.toSubmodule e
  · exfalso
    apply hT0
    have e' := congrArg Subrepresentation.toSubmodule e
    ext y : 1
    have hy : y ∈ LinearMap.ker T := by
      change y ∈ (⟨LinearMap.ker T, hst⟩ : Subrepresentation σ.π).toSubmodule
      rw [e']
      trivial
    exact hy

theorem sat_T {v : RamanujanSelberg.Pl F} {σ : LocalCorrespondence.Irr (lf v) n} {T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ)}
    (hTe : ∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding v g)) {a : Multiset ℂ} {y0 : σ.V}
    (hc : a.card = n) (hK : ∀ k ∈ RamanujanSelberg.KO v n, σ.π k y0 = y0)
    (hH : ∀ ϖ, RamanujanSelberg.Unif v ϖ → ∀ i ≤ n, ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n)
      ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n), σ.π h.out y0 =
        ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * a.esymm i) • y0) : RamanujanSelberg.Sat v (T y0) a := by
  refine ⟨hc, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [← hTe, hK k hk]
  · have hfin : (MulAction.orbit (RamanujanSelberg.KO v n)
        ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n)).Finite :=
      ((RamanujanSelberg.hkL F n v).2.2.2 ϖ hϖ i hi).1
    have h1 := congrArg (fun y => T y g) (hH ϖ hϖ i hi)
    simp only [finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h1
    unfold RamanujanSelberg.hecke
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [← hTe]
    exact h1
end glob

end ArtinGaloisProofs.SatakeLocalReciprocity
