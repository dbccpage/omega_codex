import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.FiniteFamily

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
  {R W : Subgroup Φ} {β : Φ → ℤ_[p]}

omit [IsTopologicalGroup Φ] [CompactSpace Φ] in
theorem invariantHom_conj_mul_right (hR : R.Normal) (hβ : Inv R W β) {r : Φ} (hr : r ∈ R) :
    ∀ q : Φ, ∀ v ∈ W, β ((q * v)⁻¹ * r * (q * v)) = β (q⁻¹ * r * q) := fun q v hv => by
  rw [← hβ.2 v⁻¹ (W.inv_mem hv) (q⁻¹ * r * q) (hR.conj_mem' r hr q)]
  congr 1
  group

def conjugateValuesVector (W : Subgroup Φ) (n : ℕ) (β : Φ → ℤ_[p]) (r : Φ) : lm_M p W n :=
  lm_red p W n fun q : Φ => β (q⁻¹ * r * q)

omit [IsTopologicalGroup Φ] [CompactSpace Φ] in
theorem conjugateValuesVector_mk (hR : R.Normal) (hβ : Inv R W β) (n : ℕ) {r : Φ} (hr : r ∈ R) (q : Φ) :
    conjugateValuesVector p W n β r (q : Φ ⧸ W) = PadicInt.toZModPow n (β (q⁻¹ * r * q)) :=
  lm_red_mk p n (f := fun q : Φ => β (q⁻¹ * r * q)) (invariantHom_conj_mul_right p hR hβ hr) q

theorem conjugateValuesVector_isLocallyConstant (hR : R.Normal) (hW : IsOpen (W : Set Φ)) (hβ : Inv R W β) (n : ℕ) :
    IsLocallyConstant fun r : R => conjugateValuesVector p W n β r := by
  have : Finite (Φ ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  have h : ∀ t : Φ ⧸ W, IsLocallyConstant fun r : R => PadicInt.toZModPow n (β (t.out⁻¹ * r * t.out)) := fun t =>
    (IsLocallyConstant.iff_continuous _).2 ((LatticeCellBound.toZMod_cont n).comp
      (hβ.1.1.comp_continuous (f := fun r : R => t.out⁻¹ * (r : Φ) * t.out) (by fun_prop)
        fun r => hR.conj_mem' r r.2 _))
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun r => ?_
  filter_upwards [Filter.eventually_all.2 fun t => (IsLocallyConstant.iff_eventually_eq _).1 (h t) r] with r' h
  exact funext h

omit [IsTopologicalGroup Φ] [CompactSpace Φ] in
theorem conjugateValuesVector_mul (hR : R.Normal) (hβ : Inv R W β) (n : ℕ) :
    ∀ r ∈ R, ∀ r' ∈ R, conjugateValuesVector p W n β (r * r') = conjugateValuesVector p W n β r + conjugateValuesVector p W n β r' := fun r hr r' hr' => by
  funext t
  show PadicInt.toZModPow n (β _) = PadicInt.toZModPow n (β _) + PadicInt.toZModPow n (β _)
  rw [← map_add, ← hβ.1.2 _ (hR.conj_mem' r hr _) _ (hR.conj_mem' r' hr' _)]
  congr 2
  group

omit [IsTopologicalGroup Φ] [CompactSpace Φ] in
theorem conjugateValuesVector_conj (hR : R.Normal) (hβ : Inv R W β) (n : ℕ) (y : Φ) :
    ∀ r ∈ R, conjugateValuesVector p W n β (y * r * y⁻¹) = y • conjugateValuesVector p W n β r := fun r hr => by
  refine lm_M_ext p fun q => ?_
  rw [lm_M_smul, conjugateValuesVector_mk p hR hβ n hr, conjugateValuesVector_mk p hR hβ n (hR.conj_mem r hr y)]
  congr 2
  group

theorem lm_deg (hR : R.Normal) (hW : IsOpen (W : Set Φ)) (hβ : Inv R W β) (n c : ℕ) {g : ℕ}
    (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (hx : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ R) (l : (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]) (T : Φ → lm_M p W n)
    (hT : ∀ y z : Φ, T (y * z) = T y + y • T z)
    (h : ∀ q : Φ, (p ^ c • conjugateValuesVector p W n β (ProPSurfaceGroupDuality.surfaceRelator₄ x) - T (ProPSurfaceGroupDuality.surfaceRelator₄ x)) (q : Φ ⧸ W) =
      PadicInt.toZModPow n (l fun t : Φ => β ((t⁻¹ * q)⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * (t⁻¹ * q)))) :
    PadicInt.toZModPow n (((p : ℤ_[p]) ^ c - l fun _ => 1) * cor ⊤ W β (ProPSurfaceGroupDuality.surfaceRelator₄ x)) = 0 := by
  have : Finite (Φ ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  have : Fintype (Φ ⧸ W) := Fintype.ofFinite _
  have hi := invariantHom_conj_mul_right p hR hβ hx
  obtain ⟨u, hu⟩ : ∃ u : Φ ⧸ W → ZMod (p ^ n), u = T (ProPSurfaceGroupDuality.surfaceRelator₄ x) := ⟨_, rfl⟩
  have hu0 : ∑ t : Φ ⧸ W, u t = 0 := by
    subst hu
    exact lm_eps p W n T hT x
  have h1 : ∀ t : Φ ⧸ W, (p : ZMod (p ^ n)) ^ c * PadicInt.toZModPow n (β (t.out⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * t.out)) -
      u t =
      PadicInt.toZModPow n (l fun s : Φ => β ((s⁻¹ * t.out)⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * (s⁻¹ * t.out))) := fun t => by
    subst hu
    rw [← h, QuotientGroup.out_eq', ← Nat.cast_pow, ← nsmul_eq_mul]
    rfl
  have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun t _ => h1 t
  rw [Finset.sum_sub_distrib, hu0, sub_zero, ← Finset.mul_sum, ← map_sum, ← map_sum, ← map_sum,
    ← d2_cor W β _ hi] at h2
  have h3 : (∑ t : Φ ⧸ W, fun s : Φ => β ((s⁻¹ * t.out)⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * (s⁻¹ * t.out))) =
      cor ⊤ W β (ProPSurfaceGroupDuality.surfaceRelator₄ x) • fun _ : Φ => (1 : ℤ_[p]) := by
    funext s
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, d2_cor W β _ hi]
    exact lm_sum_inv p W (fun q => β (q⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * q)) hi s⁻¹
  rw [h3, map_smul, smul_eq_mul] at h2
  rw [sub_mul, map_sub, mul_comm (l _), ← h2, map_mul, map_pow, map_natCast, sub_self]
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
