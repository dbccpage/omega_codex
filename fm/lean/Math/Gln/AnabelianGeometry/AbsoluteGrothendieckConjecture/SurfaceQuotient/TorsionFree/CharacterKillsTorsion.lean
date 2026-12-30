import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Transfer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.RelativeTheta

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem aug_eq_sum_coeff {H : Type} [Group H] (U : Subgroup H) [U.Normal] [Fintype (H ⧸ U)] (x : QuotientGroupAlgebra p U) :
    aug p U x = ∑ t, x.coeff t := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, MonoidAlgebra.coeff_add, Finset.sum_add_distrib]
  | single q r => simp [aug, MonoidAlgebra.lift_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
  [T2Space Φ] [TotallyDisconnectedSpace Φ]

omit [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ] in
theorem isOpen_K_of_freeSys (V : Subgroup Φ) {n : ℕ} {a : Fin n → V} (ha : FreeSys p V n a) (S : Set V)
    (j : ℕ) : IsOpen (commonCharacterKernel p S j : Set V) := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hP : IsPGroup p (Multiplicative (ZMod (p ^ j))) := IsPGroup.of_card (n := j) (by simp)
  have hfin : Set.Finite {t : V →* Multiplicative (ZMod (p ^ j)) | IsLocallyConstant t} :=
    Set.Finite.of_injOn (f := fun t m => t (a m)) (Set.mapsTo_univ _ _)
      (fun t ht t' ht' e => (ha _ hP fun m => t (a m)).unique ⟨ht, fun _ => rfl⟩
        ⟨ht', fun m => (congrFun e m).symm⟩) Set.finite_univ
  refine Subgroup.isOpen_mono (H₁ := zmodPowCharacterKernel p j) (fun g hg t ht _ => hg t ht) ?_
  have e : (zmodPowCharacterKernel p (H := V) j : Set V) =
      ⋂ t ∈ {t : V →* Multiplicative (ZMod (p ^ j)) | IsLocallyConstant t}, {g | t g = 1} := by
    ext g
    simp [mem_zmodPowCharacterKernel]
  rw [e]
  exact hfin.isOpen_biInter fun t ht => IsLocallyConstant.isOpen_fiber ht 1

theorem character_kills_torsion_of_transfer (R V : Subgroup Φ) (hR : R.Normal) (hVo : IsOpen (V : Set Φ)) (hRV : R ≤ V)
    {n : ℕ} {a : Fin n → V} (ha : FreeSys p V n a) (χ : Φ → ZMod p)
    (hlift : ∀ O : Subgroup Φ, IsOpen (O : Set Φ) → R ≤ O → ∃ (W : Subgroup Φ) (_ : W.Normal),
      IsOpen (W : Set Φ) ∧ R ≤ W ∧ W ≤ O ∧ ∃ φ : Φ → ZMod p, IsContinuousHomOn W φ ∧
        (∀ r ∈ R, φ r = 0) ∧ ∀ g ∈ V, χ g = subgroupTransfer W V φ g) :
    ∀ g ∈ V, ∀ k : ℕ, (∀ t : Φ → ZMod (p ^ (k + 1)), IsContinuousHomOn V t → (∀ r ∈ R, t r = 0) →
      t (g ^ p ^ k) = 0) → χ g = 0 := by
  classical
  intro g hg k hk
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hVo).isCompact
  let S : Set V := {r | (r : Φ) ∈ R}
  obtain ⟨W, _, hWo, hRW, hWO, φ, hφ, hφR, hχ⟩ := hlift ((commonCharacterKernel p S (k + 1)).map V.subtype)
    (hVo.isOpenMap_subtype_val _ (isOpen_K_of_freeSys p V ha S (k + 1)))
    fun r hr => ⟨⟨r, hRV hr⟩, fun t _ hs => hs _ hr, rfl⟩
  have := finite_quotient_subgroupOf_of_isOpen V W hWo
  have := Fintype.ofFinite (V ⧸ W.subgroupOf V)
  have key := aug_crossedHom_eq_zero_of_pow_mem_K p S (W.subgroupOf V) (inducedCrossedHom₂ p (W.subgroupOf V) fun y : V => φ y) ?_
    (inducedCrossedHom_mul p _ le_rfl fun x hx y hy => hφ.2 _ hx _ hy) ?_ k ?_ ⟨g, hg⟩ ?_
  · rw [hχ g hg, transfer_coe_eq_sum W V φ ⟨g, hg⟩, ← key, aug_eq_sum_coeff]
    rfl
  · have h1 : IsLocallyConstant fun (y : V) (t : V ⧸ W.subgroupOf V) =>
        φ (transversalCocycle₂ (W.subgroupOf V) y t : V) :=
      (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun t =>
        hφ.1.comp_continuous (continuous_transferFactor W V hWo t) fun y => transferFactor_mem W V y t)
    exact h1.comp fun f => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)
  · intro r hr
    rw [← MonoidAlgebra.coeff_inj]
    ext t
    rw [c_coeff, transversalCocycle_of_mem _ (Subgroup.mem_subgroupOf.2 (hRW hr))]
    exact hφR _ (inv_mul_mul_mem_of_normal hR hr _)
  · intro u hu
    obtain ⟨v, hv, e⟩ := hWO (Subgroup.mem_subgroupOf.1 hu)
    rwa [← Subtype.ext e]
  · intro t ht hs
    have e : ∀ y : V, (if h : (y : Φ) ∈ V then (t ⟨y, h⟩).toAdd else 0) = (t y).toAdd :=
      fun y => dif_pos y.2
    have h2 := hk (fun y => if h : y ∈ V then (t ⟨y, h⟩).toAdd else 0) ⟨?_, fun y hy z hz => ?_⟩
      fun r hr => ?_
    · exact (e (⟨g, hg⟩ ^ p ^ k)).symm.trans h2
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (ht.comp Multiplicative.toAdd).continuous.congr fun y => (e y).symm
    · refine (e (⟨y, hy⟩ * ⟨z, hz⟩)).trans ?_
      beta_reduce
      rw [map_mul, toAdd_mul, dif_pos hy, dif_pos hz]
    · exact (e ⟨r, hRV hr⟩).trans (congrArg _ (hs _ hr))
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
