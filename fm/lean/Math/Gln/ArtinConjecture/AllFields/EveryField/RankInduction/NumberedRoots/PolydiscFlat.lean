import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Algebra
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.NumberedRoots
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Fr
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W A B σ ι : Type} [CommRing W] [CommRing A] [CommRing B]
  [IsScal p W] {O Γ : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
open Iwasawa

variable (W) in
theorem isFFinite : FFinite p W := .of_completeNoetherianLocal p W

theorem pt_factor [IsCNL A] [IsCNL B] (s : A →+* B) (hp : (p : B) ∈ maximalIdeal B) (res : ∀ b, ∃ a, b - s a ∈ maximalIdeal B) (δ : ArtinAllFields.Pt O Γ B) (ψ : Γ →* A)
    (e : δ.toMonoidHom.comp (of O) = s.toMonoidHom.comp ψ) : ∃ δ₀ : ArtinAllFields.Pt O Γ A, (∀ g, δ₀ (of O g) = ψ g) ∧ s.comp δ₀ = δ := by
  have := Sheet.isFFinite_coef (p := p) O
  have pa := IsPatch.iwasawa Γ (Sheet.etale_coef (p := p) (O := O))
  have su : Surjective ((residue B).comp s) := residue_surjective.forall.2 fun b => (res b).imp fun _ m => (Ideal.Quotient.eq.2 m).symm
  have : IsAdicComplete (RingHom.ker ((residue B).comp s)) A := by rw [ker_eq_maximalIdeal _ su]; infer_instance
  obtain ⟨d, ⟨a, b⟩, -⟩ := pa.lift _ su (by rw [← map_natCast (residue B), (residue_eq_zero_iff _).2 hp]; exact .zero) ψ ((residue B).comp δ) fun g => congr(residue B ($e g))
  exact ⟨d, a, pa.ext (maximalIdeal B) (Ideal.le_radical hp) (fun g => (congrArg s (a g)).trans congr($e g).symm) fun x => Ideal.Quotient.eq.1 (RingHom.congr_fun b x)⟩

include p in
variable (O Γ) in
theorem regular_tors : IsRegularLocalRing (Iwasawa O Γ ⧸ tors O Γ) := by
  have : IsPrincipalIdealRing O := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain O).out 5 1).1 (show (maximalIdeal O).IsPrincipal from ⟨_, IsCoef.maximalIdeal_eq⟩)
  let q : Γ →ₜ* _ ⧸ CommGroup.torsion Γ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have := RegularLocalRings.iwasawa O (p := p) (_ ⧸ CommGroup.torsion Γ)
  exact .of_ringEquiv (((Ideal.quotientKerAlgEquivOfSurjective (push_surjective (A := O) (φ := q) QuotientGroup.mk_surjective)).toRingEquiv.symm).trans
    (Ideal.quotEquivOfEq ((ker_push q).trans (congrArg (augIdeal O) (Set.ext QuotientGroup.eq_one_iff)))))

theorem flat_dim [IsRegularLocalRing A] [IsRegularLocalRing B] (f : A →+* B) (l : IsLocalHom f)
    (h : ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map f) ≤ ringKrullDim B) : f.Flat :=
  letI := f.toAlgebra; haveI : IsLocalHom (algebraMap A B) := l; haveI := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ B; RegularLocalRings.flat A B h

include p in
theorem flat_std [Fintype σ] (δ : ArtinAllFields.Pt O Γ (MvPowerSeries σ W)) (tf : tors O Γ ≤ RingHom.ker δ) (w : σ) (γ : σ → Γ) (x : ∀ k ≠ w, δ (of O (γ k)) = 1 + .X k)
    (gen : ∀ K : Subgroup Γ, IsClosed (K : Set Γ) → (∀ a, IsOfFinOrder a → a ∈ K) → (∀ k ≠ w, γ k ∈ K) → ∀ a, a ∈ K) : (Ideal.Quotient.lift _ δ tf).Flat := by
  have := regular_tors O Γ
  have hp := p_of (MvPowerSeries.C (σ := σ) (R := W))
  obtain ⟨a, aw, ak⟩ : ∃ a : σ → Iwasawa O Γ, a w = p ∧ ∀ k ≠ w, a k = of O (γ k) - 1 := ⟨update (of O <| γ ·) w (p + 1) - 1, by simp, by simp +contextual⟩
  replace x (k) (ne : k ≠ w) : δ (a k) = .X k := by simp [ak k ne, x k ne]
  have m (k) : δ (a k) ∈ maximalIdeal _ := if h : k = w then by rwa [h, aw, map_natCast] else x k h ▸ X_mem k
  have top (P : Ideal (Iwasawa O Γ)) (t : tors O Γ ≤ P) (h : ∀ k, a k ∈ P) : maximalIdeal _ ≤ P := fun b nu => by
    have le : {g | of O g - 1 ∈ P} ⊆ (Subgroup.closure {g | of O g - 1 ∈ P}).topologicalClosure := Subgroup.subset_closure.trans subset_closure
    have k : RingHom.ker (aug O Γ) ≤ P := by
      rw [ker_aug, ← Set.eq_univ_of_forall (s := SetLike.coe _) (gen _ (Subgroup.isClosed_topologicalClosure _) (fun g o => le (augIdeal_le.1 t g o))
        fun k ne => le (show _ - _ ∈ P from ak k ne ▸ h k)), augIdeal_topologicalClosure, augIdeal_le]
      exact fun _ => id
    obtain ⟨c, e⟩ : (p : O) ∣ aug _ _ b := by rw [← Ideal.mem_span_singleton, ← IsCoef.maximalIdeal_eq]; exact mt (Iwasawa.isUnit_iff b).2 nu
    exact (P.sub_mem_iff_left (P.mul_mem_right (algebraMap O _ c) (h w))).1 (k (by simp [aw, e]))
  refine flat_dim _ ⟨Ideal.Quotient.mk_surjective.forall.2 fun b u => IsUnit.map _ (by_contra fun nu => top ((maximalIdeal _).comap δ) (tf.trans (Ideal.ker_le_comap _)) m nu u)⟩ ?_
  refine (add_le_add (dim_le _ a (fun k u => m k (u.map δ)) fun P _ => top P) (dim_le _ (fun _ : Unit => .X w) (fun _ => X_mem w) fun P _ le h => ?_)).trans ?_
  · have this (k) : δ (a k) ∈ P := le (Ideal.mem_map_of_mem (Ideal.Quotient.lift _ δ tf) (x := Ideal.Quotient.mk _ (a k)) fun u => m k (u.map (Ideal.Quotient.lift _ δ tf)))
    exact ps_le (scal_le _ (by simpa [aw] using this w)) fun k => if e : k = w then e ▸ h () else x k e ▸ this k
  · rw [ringKrullDim_mvPowerSeries, IsDiscreteValuationRing.ringKrullDim_eq_one]; simp [add_comm]

end ArtinAllFields.EF.RankInduction₂.NumberedRoots
