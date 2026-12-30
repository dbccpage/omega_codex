import Gln.GaussianModel.AbcAndZeta.Lift.Residue.Main
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Module
  IsDedekindDomain PadicInt
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] [DecidableEq κ]

theorem entropy_eq_profileInner {p : ℕ} (hp : p.Prime) {e : κ → ℕ} {g : κ → ℝ → ℕ}
    (stack : ∀ k, IsIndicatorSum p (e k) (g k)) {E : SampleSpace → ∀ k, ZMod (p ^ e k)}
    [∀ k, NeZero (p ^ e k)] (uniform : Uniform E) : letI a (k) := ofCount _ (stack k).measurable
    entropy E = profileInner a a := by
  simp [uniform.entropy_eq, profileInner, (stack _).logInner_ofCount hp, Real.log_prod, hp.ne_zero]

variable (A : FiltrationCone F) (v : PadicPoint (𝓞 F))

theorem red_digitPoint_ofCount {r : ℕ} {g : ℝ → ℕ} (stack : IsIndicatorSum v.p r g)
    {V : SampleSpace → 𝓞 F}
    (hV : IsLocal V) (uniform : Uniform (v.toZModPow r ∘ V)) : letI Q := v.toResiduePoint
    Q.red (A.digitPoint (fun _ : Unit => ofCount _ stack.measurable) fun o _ => V o) =
      Q.red (info A (v.toZModPow r ∘ V)) := by
  let identity : SplittingHoms F (𝓞 F) Unit :=
    { hom := Pi.constRingHom ..
      surjective w n z := by
        obtain ⟨x, eq⟩ := ZMod.ringHom_surjective (w.toZModPow n) (z ())
        exact ⟨x, funext fun _ => eq⟩ }
  let Φ : LocalFrame A (𝓞 F) Unit _ :=
    { toSplittingHoms := identity, place := v, basis := finBasis ℤ _ }
  let 𝔮 := RingHom.ker (toZMod.comp v.toPadicInt)
  let ρ (j) := (v.toZModPow j).toAddMonoidHom
  have card (j) : Fintype.card (ZMod (v.p ^ j)) = (v.p ^ j) ^ Fintype.card Unit := by simp
  have reduces (j) : IsReduction (ρ j) (𝔮 ^ j) :=
    { surjective := ZMod.ringHom_surjective _
      eq_zero_iff _ := ker_toZModPow_comp v.toPadicInt j ▸ .rfl }
  have mem : ↑v.p ∈ 𝔮 := by simp [𝔮]
  obtain ⟨ϖ, span_eq⟩ : ∃ ϖ, Ideal.span {(v.p ^ 2 : 𝓞 F), ϖ} = 𝔮 := by
    have le : Ideal.span {(v.p ^ 2 : 𝓞 F)} ≤ 𝔮 := by simpa using 𝔮.pow_mem_of_mem mem 2 two_pos
    have ne : Ideal.span {(v.p ^ 2 : 𝓞 F)} ≠ ⊥ := by simpa using v.prime.out.ne_zero
    simpa only [Ideal.span_insert] using IsDedekindDomain.exists_sup_span_eq le ne
  have vanishes : v.toResidue ϖ = 0 := by
    have ϖ_mem : ϖ ∈ 𝔮 := span_eq.le (Ideal.subset_span (by simp))
    simpa [PadicPoint.toResidue, 𝔮] using ϖ_mem
  have uniformizer {j i} (lt : j < i) : Φ.IsResidueStep (ρ (j + 1)) (ρ j) (𝔮 ^ j) ϖ ϖ (v.p ^ i) :=
    Φ.isResidueStep_pow span_eq mem (reduces (j + 1)) (reduces j) lt (fun _ => rfl) vanishes
  exact Φ.reducedDigitPoint_ofCount_eq_reducedInfo card uniformizer stack hV uniform

theorem hasFullNorm_ofCount_and_reduce_eq {e : κ → ℕ} {g : κ → ℝ → ℕ}
    (stack : ∀ k, IsIndicatorSum v.p (e k) (g k))
    {V : SampleSpace → κ → 𝓞 F} (hV : IsLocal V)
    (uniform : Uniform fun o k => v.toZModPow (e k) (V o k)) :
    letI a (k) := ofCount _ (stack k).measurable
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  let Q := v.toResiduePoint
  let E (k : κ) (o : SampleSpace) := v.toZModPow (e k) (V o k)
  have each (k) : Uniform (E k) := uniform.apply k
  set a := fun k => ofCount _ (stack k).measurable
  have compact (k) : (a k).IsCompactlySupported := (stack k).isCompactlySupported_ofCount
  let x := A.digitPoint a V
  have sees (k) : profileInner (fun _ : Unit => a k) (fun _ => a k) ≤
      ⟪Q.red x, Q.red (info A (E k))⟫ := by
    let y := A.digitPoint (fun _ : Unit => a k) fun o _ => V o k
    have reads : Q.red y = Q.red (info A (E k)) :=
      red_digitPoint_ofCount A v (stack k) (hV.comp (· k)) (each k)
    have long : ‖y‖ ^ 2 = profileInner (fun _ : Unit => a k) fun _ => a k := by
      rw [← Q.norm_red, reads, Q.norm_red, norm_info_sq (each k).isLocal]
      simp [a, profileInner, (each k).entropy_eq, (stack k).logInner_ofCount v.prime.out]
    calc _ ≤ ⟪x, y⟫ := profileInner_le_inner_digitPoint compact hV (fun _ => k) rfl rfl long.ge
      _ ≤ _ := by grw [Q.inner_le_inner_red, reads]
  let z := Q.red (info A (tuple E))
  have all : profileInner a a ≤ ⟪Q.red x, z⟫ := by
    grw [show z = _ from Q.red_info_tuple uniform, ← sum_inner_le_inner_coneSum, ← sees]
    simp [profileInner]
  have norm_z : ‖z‖ ^ 2 = profileInner a a := by
    rw [Q.norm_red, norm_info_sq uniform.isLocal,
      ← entropy_eq_profileInner v.prime.out stack uniform]
  apply hasFullNorm_and_reduce_eq compact hV
  rw [← Q.norm_red]
  linarith [dist_sq_eq (Q.red x) z, sq_nonneg (dist (Q.red x) z)]

end FiltrationCone
