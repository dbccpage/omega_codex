import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.RestrictionField.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Eigenforms.RestrictionKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.BaseLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.RestrictionField
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
open AbsoluteGrothendieck.L0 (Qb)
open scoped IntermediateField
noncomputable section

set_option maxHeartbeats 1000000 in
theorem qc_q (p : ℕ) [Fact p.Prime] (hQ : LocalLinesDensityOne.Quo_Cut p) : Q_Cut p := by
  intro k _ _ E _ _ _ _ _ _ pr m x ι x' hm hon hx ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hW, _⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, -, q13, q14⟩ := hW
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have ha : Acts ρ (Φ.comp (prT pr p ι).ker.subtype) := q10
  obtain ⟨O, o1, o2, o3⟩ := restrictionField_places_trivial_stabilizer q4 q5 ha q3 q6 q13 q14
  have hq : ∀ c : Qb p, algebraMap (Qb p) (KernelFixedField₃ ρ) c = algebraMap M (KernelFixedField₃ ρ) (algebraMap (Qb p) M c) :=
    fun c => Subtype.ext (IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M) c)
  have semi : ∀ (g : Gam pr p ι) (s : Qb p), Φ g (algebraMap (Qb p) (KernelFixedField₃ ρ) s) =
      algebraMap (Qb p) (KernelFixedField₃ ρ) ((g : E × padicAbsGaloisGroup p).2 s) := fun g s => by rw [hq, q11, (q7 _).1, hq]; rfl
  have kr : ∀ g : Gam pr p ι, (g : E × padicAbsGaloisGroup p).2 = 1 → g ∈ (prT pr p ι).ker := fun g h => Subtype.ext h
  have hbot : (prG pr p ι).ker.map (a.comp (prT pr p ι)) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.mem_bot, MonoidHom.comp_apply, show prT pr p ι g = 1 from kr g hg, map_one]
  obtain ⟨t, y, t1, t2, t3, t4, t5, t6, t7, -⟩ := hQ M (Gam pr p ι) (prG pr p ι) (a.comp (prT pr p ι)) m (m + 3) b id
    (fun τ => (hon ⟨τ, trivial⟩).imp fun _ h => congrArg Subtype.val h) (fun e => (q7 _).1)
    (by rw [hbot]; infer_instance) q2 Function.surjective_id (fun e i => ⟨i, rfl, (q7 _).2 i⟩)
    (fun i j h => ⟨1, one_mem _, fun z => by rw [show i = j from h, map_one]; rfl⟩)
    (by rw [hbot, q1, Subgroup.card_bot]; omega)
  have hs : ∀ c : Qb p, algebraMap M (KernelFixedField₃ ρ) t - algebraMap (Qb p) (KernelFixedField₃ ρ) c =
      algebraMap M (KernelFixedField₃ ρ) (t - algebraMap (Qb p) M c) := fun c => by rw [map_sub, hq]
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1 (MarkedExtensions.ker_closed hm.cont).isCompact
  have : CompactSpace (prT pr p ι).ker := ⟨by
    rw [← (Function.RightInverse.surjective ks_kt_apply).range_eq]; exact isCompact_range continuous_ks⟩
  have stb : ∀ c : Fin (m + 3), IsKernelPlaceStabiliser pr p ι ⊥ Φ (O c).1 1 (x c) := fun c => ⟨one_mem _, fun g e h1 h2 => by
    rw [one_mul, inv_one, mul_one] at h2
    have h3 := ProfiniteSurfaceGroupLocal.Malnormality.procyclic_map_of_continuous (pr.ker.subtype.comp kt) (continuous_subtype_val.comp continuous_padicRestrictionKerMap) (x' c)
    rw [show (pr.ker.subtype.comp kt) (x' c) = x c from hx c] at h3
    refine (o2.1 c ⟨g, kr g h1⟩).trans ?_
    rw [sup_bot_eq, sup_bot_eq, ← h2]
    refine Iff.trans ?_ (SetLike.ext_iff.1 h3 _)
    exact (Subgroup.mem_map_iff_mem (f := pr.ker.subtype.comp kt) (x := ⟨g, kr g h1⟩)
      fun _ _ h => padicRestrictionKerMap_injective (Subtype.ext h)).symm⟩
  refine ⟨KernelFixedField₃ ρ, _, _, Φ, algebraMap M (KernelFixedField₃ ρ) t, y, ⟨semi, q9, ⟨fun f s => ?_, fun z => (q9 z).preimage
    continuous_subtype_val⟩, fun f => ?_, ⟨M, _, _, inferInstance, _, inferInstance,
      IsScalarTower.toAlgHom (Qb p) M (KernelFixedField₃ ρ), fixed_iff_mem_range_algebraMap_kernelField q5 ha, q1⟩, O, o2⟩, semi, fun e => by rw [q11]; exact congrArg _ (t4 e),
    (transcendental_algebraMap_iff (algebraMap M (KernelFixedField₃ ρ)).injective).2 t2, isAlgebraic_adjoin_simple_algebraMap t, fun z hz => ?_,
    fun g hg => ?_, q9, t1, fun O' c hO h1 h2 g g1 g2 => ?_, fun c => ?_, ?_⟩
  · have := semi f s
    rwa [snd_eq_one_of_mem_ker_prT f] at this
  · rw [Subgroup.mem_bot]
    exact map_eq_one_iff _ (injective_of_acts_kernelField q4 q5 ha)
  · obtain ⟨w, rfl⟩ := (fixed_iff_mem_range_algebraMap_kernelField q5 ha z).1 fun d => hz d (snd_eq_one_of_mem_ker_prT d)
    exact algebraMap_mem_adjoin_simple t (t5 w fun e he => (algebraMap M (KernelFixedField₃ ρ)).injective ((q11 e w).symm.trans (hz e he)))
  · rw [Subgroup.mem_bot, map_eq_one_iff Φ q8]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext (Prod.ext h hg)⟩
  · rw [hs, ← mem_nonunits_comap_algebraMap_iff] at h1
    have h3 : O' ≠ ⊤ := by
      rintro rfl
      rcases (ValuationSubring.mem_nonunits_iff_or _).1 h1 with h4 | h4
      · exact t2 (sub_eq_zero.1 h4 ▸ isAlgebraic_algebraMap c)
      · exact h4 trivial
    have h7 := o3 ⟨O', hO, h3⟩ (fun i h4 => ?_) ⟨g, kr g g1⟩ g2
    · rw [Subgroup.mem_bot, show g = 1 from congrArg Subtype.val h7]; rfl
    rw [show O'.comap (algebraMap M (KernelFixedField₃ ρ)) = (b i).1 from h4] at h1
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, hj⟩ | hj
    · have h5 := (b i).1.nonunits.sub_mem h1 ((t6 (b i) j).2 ⟨i, hj, rfl⟩)
      rw [sub_sub_sub_cancel_left, ← map_sub] at h5
      rcases (ValuationSubring.mem_nonunits_iff_or _).1 h5 with h6 | h6
      · exact h2 j (sub_eq_zero.1 ((map_eq_zero _).1 h6)).symm
      · exact h6 (map_inv₀ (algebraMap (Qb p) M) _ ▸ (b i).2.1 _)
    · refine (t7 (b i)).2 ⟨i, hj, rfl⟩ ?_
      have h5 := add_mem ((b i).1.nonunits_subset h1 : t - algebraMap (Qb p) M c ∈ (b i).1) ((b i).2.1 c)
      rwa [sub_add_cancel] at h5
  · exact ⟨(O c.castSucc).1, 1, (O _).2.1, by rw [hs, ← mem_nonunits_comap_algebraMap_iff, o1]; exact (t6 _ c).2 ⟨_, rfl, rfl⟩, stb _⟩
  · exact ⟨(O (Fin.last _)).1, 1, (O _).2.1, fun h3 => (t7 _).2 ⟨_, rfl, rfl⟩ (o1 _ ▸ h3), stb _⟩

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.RestrictionField
