import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Basic
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Evaluation
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p)

theorem chr_zero {τ : Type} {f : MvPowerSeries τ (ResidueField O)} (hf : MvPowerSeries.constantCoeff f = 0) :
    chr O (0 : ℤ_[p]) f = 1 := by
  unfold chr
  rw [PowerSeries.binomialSeries_zero, map_one, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero hf), map_one]

variable {O} in
theorem constantCoeff_fv_rootSolution (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := by
  unfold fv
  split_ifs <;> simp

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem root_sol (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (a n : ℕ) :
    parallelDiagonalIdeal O (disc n) (quiet D (a + n)) s.S ≤ RingHom.ker ((rootPt O s l h a n).hom O) := by
  have : IsCNL (R0 O n) := {}
  have : IsCNL (RootPowerSeriesRing O n) := {}
  have : IsLocalHom (algebraMap O (RootPowerSeriesRing O n)) := ⟨fun x u => by
    have u' := (u.map MvPowerSeries.constantCoeff).map MvPowerSeries.constantCoeff
    simp [MvPowerSeries.algebraMap_apply] at u'
    exact u'⟩
  set P := rootPt O s l h a n with hP
  obtain ⟨ev, small⟩ := root_ev (O := O) s l h a n
  have m : ∀ i, P.co i ∈ maximalIdeal (RootPowerSeriesRing O n) := fun i u => by
    have u' := (MvPowerSeries.isUnit_iff_constantCoeff.1 u).map MvPowerSeries.constantCoeff
    rw [small i] at u'
    exact not_isUnit_zero u'
  have : IsLocalHom (P.hom O) := (Ser.isLocalHom_iff (P.hom O)).2 fun i => by rw [ev]; exact m i
  have hm : (uP O D Unit n).map (P.hom O) = P := Pl.map_hom m
  have std : Std D (disc n) D.F := { toOk := disc_ok, grp := .inr rfl }
  have ps : plainSolutionIdeal O (disc n) D.F s.S ≤ RingHom.ker (P.hom O) :=
    (std.plainSolutionIdeal_le (P.hom O)).2 (hm.symm ▸ isPl_rootPt (O := O) s l h a n)
  have hδ : ∀ v g i, P.hom O ((uP O D Unit n).δ v g i) =
      rootChi O s a n (RootBound₂ O s h a n) i g.1.1 := fun v g i =>
    (congrArg (fun Q : Pl D Unit n (RootPowerSeriesRing O n) => Q.δ v g i) hm :)
  have hc : ∀ v g, ((uP O D Unit n).c v g).y.map (P.hom O) = (P.c v g).y := fun v g =>
    (congrArg (fun Q : Pl D Unit n (RootPowerSeriesRing O n) => (Q.c v g).y) hm :)
  have he : ∀ v g j, P.hom O (((uP O D Unit n).c v g).e j) = (P.c v g).e j := fun v g j =>
    (congrArg (fun Q : Pl D Unit n (RootPowerSeriesRing O n) => (Q.c v g).e j) hm :)
  have hc' : ∀ v g i k, P.hom O (((uP O D Unit n).c v g).y i k) =
      if i = k then rootChi O s a n (RootBound₂ O s h a n) i g.1.1 else 0 := fun v g i k =>
    (congrFun (congrFun (hc v g) i) k).trans (Matrix.diagonal_apply ..)
  have off : ∀ {i k : Fin (n + 1)}, i.1 ≠ k.1 → ∀ v g,
      P.hom O (((uP O D Unit n).c v g).y i k) = 0 := fun e v g => by
    rw [hc', if_neg fun q => e (congrArg Fin.val q)]
  refine sup_le (sup_le ps ?_) ?_
  · refine Ideal.span_le.2 ?_
    intro r hr
    rw [SetLike.mem_coe, RingHom.mem_ker]
    cases hr with
    | w => exact (congrArg (fun Q : Pl D Unit n (RootPowerSeriesRing O n) => Q.w) hm :)
    | tri v g i k o => exact off (by rintro e; unfold Out at o; split at o <;> omega) v g
    | chr v g i => rw [map_sub, hδ, hc', if_pos rfl, sub_self]
    | tors v g j _ => exact he v g j
    | wt v g i x e _ => simp [Cond.diag] at e
    | zero j _ => exact (congrArg (fun Q : Pl D Unit n (RootPowerSeriesRing O n) => Q.t j) hm :)
    | cut v g i k o => exact off (by rintro e; obtain ⟨j, -, q⟩ := o; omega) v g
    | half v g i k t _ => simp [Cond.diag] at t
    | tie v g i k t => simp [Cond.diag] at t
    | modp x _ nu =>
      rw [AlgHom.commutes]
      simp [MvPowerSeries.algebraMap_apply, (IsLocalRing.residue_eq_zero_iff x).2 nu]
  · refine Ideal.span_le.2 ?_
    rintro r ⟨v, hv, g, i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, hδ, sub_eq_zero]
    have z : kindOf s (a + i.1) g.1.1 = 0 := by
      have hg : g.1.1 ∈ v.1.place.D ⊓ s.F'.toSubgroup :=
        ⟨g.2, s.galois.le (D.K_le_F g.1.2)⟩
      unfold kindOf
      split_ifs with c
      · exact s.triv' _ v.2 _ hg
      · rcases hv with hv | hv | hv
        · exact s.triv _ (.inl hv) _ hg
        · exact s.triv _ (.inr hv) _ hg
        · have := i.2; omega
    simp only [rootChi, z, chr_zero O (constantCoeff_fv_rootSolution (O := O) D a n (RootBound₂ O s h a n) i), map_one]

end ArtinAllFieldsProofs.GrowthAtP
end
end
