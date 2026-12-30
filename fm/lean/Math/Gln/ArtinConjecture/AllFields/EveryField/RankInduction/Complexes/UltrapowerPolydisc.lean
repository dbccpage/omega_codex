import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.ClosedConditions
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Fr
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} (W A σ : Type) [CommRing W] [CommRing A] [IsCNL A] [Finite σ]

scoped instance isCNL_ultrapower : IsCNL (OO A) := show IsCNL (UltraRing (UltraRing A)) from {}
scoped instance completeNoetherianLocal_powerSeries : IsCNL (MvPowerSeries σ A) := {}

def const : A →+* OO A := (ultraLimitHom A).comp (Pi.constRingHom StageIndex₂ A)

instance local_const : IsLocalHom (const A) :=
  inferInstanceAs (IsLocalHom ((algebraMap _ (UltraRing (UltraRing A))).comp (algebraMap A (UltraRing A))))

theorem max_eq : maximalIdeal (OO A) = (maximalIdeal A).map (const A) := by
  have := UltraRing.maximalIdeal_eq (A := UltraRing A)
  rwa [UltraRing.maximalIdeal_eq (A := A), Ideal.map_map] at this

variable {A σ}

theorem lim_mem {a : StageIndex₂ → A} (h : ∀ i, a i ∈ maximalIdeal A) : ultraLimitHom A a ∈ maximalIdeal _ := fun u => by
  obtain ⟨j, u⟩ := ((UltraRing.isUnit_mk (A := UltraRing A)).1 u).exists
  obtain ⟨m, u⟩ := (UltraRing.isUnit_mk.1 u).exists
  exact h _ u

theorem X_mem (i : σ) : MvPowerSeries.X i ∈ maximalIdeal (MvPowerSeries σ A) := by simp [MvPowerSeries.isUnit_iff_constantCoeff]

variable (σ) in
theorem exists_ser [IsCNL W] : ∃ e : OO (MvPowerSeries σ W) ≃+* Ser (OO W) σ,
    (∀ c : StageIndex₂ → W, e (ultraLimitHom _ (MvPowerSeries.C ∘ c)) = algebraMap _ _ (ultraLimitHom W c)) ∧ ∀ k, e (const _ (.X k)) = Ser.X _ k := by
  let a : W →+* MvPowerSeries σ W := MvPowerSeries.C
  have : IsLocalHom a := ⟨fun c u => u.map MvPowerSeries.constantCoeff⟩
  have dec f : ∃ c, f - a c ∈ Ideal.span (.range MvPowerSeries.X) := by
    obtain ⟨e, h⟩ := Ser.exists_equiv (O := W) (σ := σ)
    have := Ideal.mem_map_of_mem e (Ser.sub_const_mem (e.symm f))
    rw [map_sub, e.commutes, e.apply_symm_apply, Ideal.map_span, ← Set.range_comp, comp_def, funext h] at this
    exact ⟨_, this⟩
  choose c hc using dec
  have res f : f - a (c f) ∈ maximalIdeal _ := Ideal.span_le.2 (Set.range_subset_iff.2 X_mem) (hc f)
  obtain ⟨_, _, sc⟩ : ∃ _ : Algebra (OO W) (OO (MvPowerSeries σ W)), IsLocalHom (algebraMap (OO W) (OO (MvPowerSeries σ W))) ∧
      ∀ w, algebraMap _ _ (ultraLimitHom W w) = ultraLimitHom _ (a ∘ w) :=
    ⟨(UltraRing.map (UltraRing.map a)).toAlgebra, inferInstanceAs (IsLocalHom (UltraRing.map (UltraRing.map a))), fun _ => rfl⟩
  have m (k : σ) := map_nonunit (const _) _ (X_mem (A := W) k)
  obtain ⟨φ, hφ⟩ := AnalyticLocalRing.ex (O := OO W) _ m
  have : IsLocalHom φ.toRingHom := ⟨((Ser.isLocalHom_iff φ).2 fun k => hφ k ▸ m k).1⟩
  suffices b : Bijective φ from ⟨(RingEquiv.ofBijective φ b).symm, fun w => (RingEquiv.symm_apply_eq _).2 ((φ.commutes _).trans (sc w)).symm,
    fun k => (RingEquiv.symm_apply_eq _).2 (hφ k).symm⟩
  obtain ⟨e, he⟩ := Ser.exists_equiv (O := OO W) (σ := σ)
  constructor
  · obtain ⟨ψ, ⟨(x : ∀ z, ψ (const _ z) = _), y⟩, -⟩ := Sh.existsUnique_point a (residue_surjective.forall.2 fun f => ⟨c f, (Ideal.Quotient.eq.2 (res f)).symm⟩)
      (MvPowerSeries.map (const W)) MvPowerSeries.C fun w => (MvPowerSeries.map_C (const W) w).symm
    have := Ser.hom_ext (e.symm.toAlgHom.comp (.comp ⟨ψ, Sh.Tot.ultralimit_surjective.forall.2 fun w => (congrArg ψ (sc w)).trans (y w)⟩ φ)) (.id _ _)
      fun k => by simp [hφ, x, ← he]
    exact LeftInverse.injective (g := e.symm ∘ ψ) (AlgHom.congr_fun this)
  have := isCNL_of_surjective_of_nontrivial e.symm.toRingHom e.symm.surjective
  have eq : (maximalIdeal _).map φ.toRingHom = maximalIdeal _ := by
    refine (map_maximalIdeal_le _).antisymm ?_
    rw [max_eq, Ideal.map_le_iff_le_comap]
    refine fun f m => (Submodule.sub_mem_iff_left _ ?_).1 (Ideal.span_le.2 (Set.range_subset_iff.2 fun k => ?_) (hc f))
    · rw [Ideal.mem_comap, show const _ (a (c f)) = φ.toRingHom (algebraMap _ _ (const W (c f))) from ((φ.commutes _).trans (sc _)).symm]
      refine Ideal.mem_map_of_mem _ fun u => (Submodule.sub_mem_iff_right _ m).1 (res f) ?_
      exact (((AnalyticLocalRing.loc (O := OO W)).1 _ u).of_map (const W) _).map a
    · rw [SetLike.mem_coe, Ideal.mem_comap, ← hφ]; exact Ideal.mem_map_of_mem φ.toRingHom (Ser.X_mem k)
  have : IsHausdorff ((maximalIdeal _).map φ.toRingHom) (OO (MvPowerSeries σ W)) := by rw [eq]; infer_instance
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal _) φ.toRingHom (Ideal.Quotient.mk_surjective.forall.2 (Sh.Tot.ultralimit_surjective.forall.2 fun f => ?_))
  refine ⟨algebraMap _ _ (ultraLimitHom W (c ∘ f)), (Ideal.Quotient.eq.2 (eq.ge ?_)).symm⟩
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ.commutes, sc, ← map_sub]
  exact lim_mem fun i => res (f i)

end ArtinAllFields.EF.RankInduction₂.Fr
