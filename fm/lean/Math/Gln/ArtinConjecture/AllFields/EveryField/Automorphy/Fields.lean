import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CountDefs
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Hermite
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L NumberField
variable {p : ℕ} [Fact p.Prime] {M k k' : DworkFamily.St.Fld} [NumberField M] [NumberField k] [NumberField k']

theorem towSetting (hM : Normal ℚ M) (le : k ≤ k') (ab : IsAbelianGalois ℚ k') {K₀} (h : K₀ ≤ M) : ArtinGalois.FieldTowers.Setting k k' (M ⊔ k') (K₀ ⊔ k') := by
  have top {a b : DworkFamily.St.Fld} (l : a ≤ b) (g : IsGalois ℚ b) : letI := ArtinGalois.alg l; IsGalois a b := by
    let _ := ArtinGalois.alg l
    exact .tower_top_of_isGalois ℚ a b
  have : Normal ℚ ↥(M ⊔ k') := @IntermediateField.normal_sup ℚ Qb _ _ _ M k' hM ab.to_normal
  have g : IsGalois ℚ ↥(M ⊔ k') := {}
  let _ := ArtinGalois.alg le
  exact ⟨le, le_sup_right, sup_le_sup_right h _, inferInstance, top _ ab.toIsGalois, (IsAbelianGalois.tower_top ℚ k k').is_comm.comm, top _ g, top _ g⟩

theorem degrees_of_split {l : ℕ} (hl : l.Prime) (ne : l ≠ p) (ab : IsAbelianGalois ℚ k')
    (h : ∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → (l : AlgebraicIntegers₃) ∈ P → ∀ g ∈ DworkFamily.St.DecompositionGroupAt P, (∀ ζ : Qb, ζ ^ p = 1 → g ζ = ζ) → g ∈ k'.fixingSubgroup)
    (v : RamanujanSelberg.Pl k') (hv : (l : 𝓞 k') ∈ v.asIdeal) : v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ ∣ orderOf (l : ZMod p) := by
  have := Fact.mk hl
  have : v.asIdeal.LiesOver (.span {(l : ℤ)}) := (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.1 hl)).2 (by simpa)
  obtain ⟨P, e⟩ := Main.LayerFamilies.place_surjective₃ (k := k') v
  obtain rfl : P.char = l := QPlace.char_eq_of_mem hl (by
    subst e; simpa using show algebraMap (𝓞 k') AlgebraicIntegers₃ l ∈ P.ideal from hv)
  have co := (Nat.coprime_primes Fact.out hl).2 ne.symm
  have H g (m : g ∈ P.D) := h P.ideal P.isMaximal P.char_mem g (P.D_eq.le m)
  have := P.isMaximal
  constructor
  · have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) := .of_surjective (Algebra.ofId _ _) (Rat.int_algebraMap_surjective _)
    rw [Ideal.ramificationIdx_tower (q := v.asIdeal.under (𝓞 ℚ)), Ideal.ramificationIdx_eq_one (v.asIdeal.under (𝓞 ℚ)), one_mul, ← e]
    exact (FrobeniusInertiaGalois₂.dict (K := ℚ) (N := k') P.ideal).1.2 fun g m => H g (P.I_le_D m.1) fun _ => QPlace.apply_root_of_mem_I m.1 co
  obtain ⟨φ, fr⟩ := P.exists_isFrob
  obtain ⟨a, b⟩ := Main.LayerFamilies.resDeg_spec (k := k') fr
  rw [e, ← Ideal.pow_inertiaDeg P.char] at a
  rw [Nat.pow_right_injective hl.two_le a, ← b, ← inv_mem_iff, ← inv_pow]
  have m := pow_mem (inv_mem fr.mem_D) (orderOf (P.char : ZMod p))
  refine Subgroup.mem_sup_left ⟨m, H _ m fun ζ hζ => ?_⟩
  have (j : ℕ) : (φ⁻¹ ^ j) ζ = ζ ^ P.char ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, fr.inv_apply_root co hζ, map_pow, ih, pow_succ, pow_mul]
  rw [this, pow_eq_pow_of_modEq (b := 1) ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by simp [pow_orderOf_eq_one])) hζ, pow_one]

end ArtinAllFields.EF.EveryFieldAutomorphy
