import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence
open AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem th_hom_one {G : Type*} [Group G] {f : G → ℂ_[p]}
    (hf : ∀ u v, f (u * v) = f u + f v) : f 1 = 0 := by
  have h := hf 1 1
  rw [mul_one] at h
  linear_combination -h

theorem th_hom_inv {G : Type*} [Group G] {f : G → ℂ_[p]}
    (hf : ∀ u v, f (u * v) = f u + f v) (u : G) : f u⁻¹ = -f u := by
  have h := hf u u⁻¹
  rw [mul_inv_cancel, th_hom_one hf] at h
  linear_combination -h

theorem th_hom_pow {G : Type*} [Group G] {f : G → ℂ_[p]}
    (hf : ∀ u v, f (u * v) = f u + f v) (u : G) (n : ℕ) : f (u ^ n) = (n : ℂ_[p]) * f u := by
  induction n with
  | zero => simp [th_hom_one hf]
  | succ n ih => rw [pow_succ, hf, ih]; push_cast; ring

theorem th_hom_conj {G : Type*} [Group G] {f : G → ℂ_[p]}
    (hf : ∀ u v, f (u * v) = f u + f v) (u v : G) : f (u * v * u⁻¹) = f v := by
  rw [hf, hf, th_hom_inv hf]; ring

def th_ball {G : Type*} [Group G] (φ : G → ℂ_[p]) (hf : ∀ u v, φ (u * v) = φ u + φ v)
    (r : ℝ) (hr : 0 < r) : Subgroup G where
  carrier := {u | ‖φ u‖ < r}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, hf] at *
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  one_mem' := by
    simp only [Set.mem_ofPred_eq, th_hom_one hf, norm_zero]
    exact hr
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, th_hom_inv hf, norm_neg] at *
    exact ha

theorem th_zero_of_surf {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (N : Subgroup F) (hN : IsOpen (N : Set F)) {h : ℕ} (a b : Fin h → N)
    (ha : SurfSys p N h a b) (φ : N → ℂ_[p]) (hφ : isContinuousHomToCp p N φ) (h0 : ∀ i, φ (a i) = 0)
    (h1 : ∀ i, φ (b i) = 0) :
    φ = 0 := by
  classical
  funext x
  by_contra hx
  have hr : 0 < ‖φ x‖ := norm_pos_iff.2 hx
  set K := th_ball φ hφ.2 ‖φ x‖ hr with hK
  have hKo : IsOpen (K : Set N) :=
    (isOpen_lt (continuous_norm.comp hφ.1) continuous_const)
  have : CompactSpace N :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen N hN).isCompact
  have : K.Normal := ⟨fun n hn g => by
    change ‖φ (g * n * g⁻¹)‖ < ‖φ x‖
    rw [th_hom_conj hφ.2]; exact hn⟩
  have : Finite (N ⧸ K) := Subgroup.quotient_finite_of_isOpen K hKo
  have hpg : IsPGroup p (N ⧸ K) := by
    intro g
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
    have hp1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    by_cases hu : φ u = 0
    · refine ⟨0, ?_⟩
      rw [pow_zero, pow_one, QuotientGroup.eq_one_iff]
      change ‖φ u‖ < ‖φ x‖
      rw [hu, norm_zero]; exact hr
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (show 0 < ‖φ x‖ / ‖φ u‖ from div_pos hr (norm_pos_iff.2 hu)) hp1
    refine ⟨n, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    change ‖φ (u ^ p ^ n)‖ < ‖φ x‖
    rw [th_hom_pow hφ.2, norm_mul]
    push_cast
    rw [norm_pow]
    have hu' : 0 < ‖φ u‖ := norm_pos_iff.2 hu
    calc ‖(p : ℂ_[p])‖ ^ n * ‖φ u‖ < ‖φ x‖ / ‖φ u‖ * ‖φ u‖ :=
          mul_lt_mul_of_pos_right hn hu'
      _ = ‖φ x‖ := div_mul_cancel₀ _ hu'.ne'
  have hlc1 : IsLocallyConstant (QuotientGroup.mk' K : N →* N ⧸ K) := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro y
    have : (QuotientGroup.mk' K : N → N ⧸ K) ⁻¹' {QuotientGroup.mk' K y} =
        (fun z : N => z⁻¹ * y) ⁻¹' (K : Set N) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.mk'_apply,
        QuotientGroup.eq, SetLike.mem_coe]
    rw [this]
    exact hKo.preimage (continuous_inv.mul continuous_const)
  have hlc2 : IsLocallyConstant ((1 : N →* N ⧸ K) : N → N ⧸ K) :=
    IsLocallyConstant.const 1
  have hmem : ∀ i, (QuotientGroup.mk' K : N →* N ⧸ K) (a i) = 1 := by
    intro i
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change ‖φ (a i)‖ < ‖φ x‖
    rw [h0 i, norm_zero]; exact hr
  have hmemb : ∀ i, (QuotientGroup.mk' K : N →* N ⧸ K) (b i) = 1 := by
    intro i
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change ‖φ (b i)‖ < ‖φ x‖
    rw [h1 i, norm_zero]; exact hr
  have hrel : (List.ofFn fun i : Fin h =>
      (fun _ => (1 : N ⧸ K)) i * (fun _ => (1 : N ⧸ K)) i * ((fun _ => (1 : N ⧸ K)) i)⁻¹ *
        ((fun _ => (1 : N ⧸ K)) i)⁻¹).prod = 1 := by
    simp
  have huniq := (ha.2.2 (N ⧸ K) hpg (fun _ => 1) (fun _ => 1) hrel).unique
    ⟨hlc1, hmem, hmemb⟩ ⟨hlc2, fun i => rfl, fun i => rfl⟩
  have hxK : (QuotientGroup.mk' K : N →* N ⧸ K) x = 1 := by rw [huniq]; rfl
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hxK
  exact lt_irrefl _ (show ‖φ x‖ < ‖φ x‖ from hxK)

theorem th_fd {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hyp : GalHypS p H0 F ρ) (N : Subgroup F) (hN : IsOpen (N : Set F)) :
    FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) := by
  obtain ⟨h, a, b, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hyp.2.2.1 hyp.2.2.2.1 N hN
  let L : ContinuousPadicComplexHoms p N →ₗ[ℂ_[p]] (Fin h ⊕ Fin h → ℂ_[p]) :=
    { toFun := fun f i => (f : N → ℂ_[p]) (Sum.elim a b i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact th_zero_of_surf N hN a b ha _ f.2 (fun i => congrFun hf (Sum.inl i))
      (fun i => congrFun hf (Sum.inr i))
  exact Module.Finite.of_injective L hinj

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence
