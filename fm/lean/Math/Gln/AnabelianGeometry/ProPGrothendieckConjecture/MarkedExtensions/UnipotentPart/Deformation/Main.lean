import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Deformation.PairingCoefficients

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem s5_of (r0 : R0) (_ : SubstitutionsAndPoints) (zv : CocyclesFromValues) (bc : UniversalCharacterBaseChange) (sv : PowerSeriesCharacterStatement) (sg : SpansForUniversalCharacter) (bu : BU) (n3 : N3) (nl : NextLayerExists) (sh : RestrictionToNextLayer) (ab : FirstOrderTermsJoinBlocks) : S5 := by
  intro p _ E _ _ _ W hp ax L o Φ L' i n N ζ D m nx ok fx hζ hD gen
  classical
  have : IsDomain (MvPowerSeries (Fin L.d) o) := NoZeroDivisors.to_isDomain _
  obtain ⟨n1, n2, -⟩ := (nl p E W hp ax L).2 L' i nx.1
  obtain ⟨cs1, fin, x, nt⟩ := s5_fin nx Φ hζ
  have ti : Continuous (Φ.θ.comp i.toMonoidHom) := Φ.ct.1.comp i.continuous
  obtain ⟨η, ηc, hη⟩ := s5_def (r0.2 p o 0 Φ.oi).2.2.2.1 ti (ξ := fun x => ∑ g : D, m g (i x)) (continuous_finsetSum _ fun g _ => (hD _ g.2).2.2.2.1.1.comp i.continuous)
    fun x y => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ => by rw [map_mul, (hD _ g.2).2.2.2.1.2, (hD _ g.2).1, one_mul]
  have ηk : ∀ x, L'.l x = 1 → η x = 1 := fun x a => (hη x).2 ((Φ.val _).1 (n2 x a)) (Finset.sum_eq_zero fun g _ => (hD _ g.2).2.2.2.2.1 x a)
  let ω := (optionEquivLeft (Fin L.d) o).toRingEquiv.toRingHom
  have gi := IsFractionRing.injective (MvPowerSeries (Fin L.d) o) (FractionRing (MvPowerSeries (Fin L.d) o))
  have : CharZero (FractionRing (MvPowerSeries (Fin L.d) o)) := ((ge _ o).comp C).charZero_iff (gi.comp C_injective) |>.1 inferInstance
  obtain ⟨s1, s2⟩ := sh p E W hp ax L L' i n _ _ Φ.θ (ge _ o) fin.toFinset _ nx Φ.ct.1 gi (hζ.map_of_injective (f := (C : o →+* MvPowerSeries (Fin L.d) o)) C_injective) fun _ => fin.mem_toFinset
  have zm : ∀ g : D, IsContinuousCocycle₃ (cs g.1) (C ∘ m g) := fun g => ⟨WithPiTopology.continuous_C.comp (hD _ g.2).2.2.2.1.1, fun x y => by simp [(hD _ g.2).2.2.2.1.2]⟩
  have H : s5D ω η (Φ.θ.comp i.toMonoidHom) (fun x => (p : MvPowerSeries (Fin L.d) o) * ∑ g : D, (C ∘ m g) (i.toMonoidHom x)) L'.z := pairing_coefficient_condition_of_ne_one zv hp ax Φ.oi ti ηc (fun x => ⟨(hη x).1.1, (hη x).1.2.trans (by simp)⟩) nt
  have key := s5_core bu ab (K := FractionRing (MvPowerSeries (Fin L.d) o)) (D := fin.toFinset) (κ := L.κ.comp N.subtype) (κ' := L'.κ.comp N.subtype) (χ := fun g : D => cs g.1) (m := fun g => C ∘ m g) (q := p) (n := 2 * L.h + 2) H
    (fun e => (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) ((map_natCast (ge _ o) p).symm.trans (by rw [e, map_zero]))) i.continuous Φ.ct.1 (fun _ => fin.mem_toFinset)
    (fun u => ⟨profiniteLayer_continuous_action L u.1, profiniteLayer_continuous_action L' u.1, fun x => ⟨n1 u.1 x, apply_action_eq_of_trivial_on_ker_of_mem ηk fx u.2 x⟩, apply_action_eq_of_trivial_on_ker_of_mem (fun x => (Φ.val x).1) ok.2.2.1 u.2⟩) nt
  refine sv p E W hp ax L' N o (Option (Fin L.d)) _ η _ Φ.oi fx ηc ηk ⟨x, fun e => nt ?_⟩ (key (fun ψ a => ?_) (fun g => ?_) (fun g g' e => ?_) (fun ψ a => ?_) s1 s2)
  · rw [RingHom.comp_apply, map_eq_one_iff _ (IsFractionRing.injective _ _)] at e
    have := congrArg PowerSeries.constantCoeff e
    rw [s5_cc, map_one, map_eq_one_iff _ gi] at this
    exact (hη x).1.1.symm.trans this
  · have a := fin.mem_toFinset.1 a
    have c : Continuous ψ := (p4_lc ⟨n, apply_eq_one_of_pow_dvd_coord nx a⟩).continuous
    have c' : Continuous (ψ * Φ.θ : _ →* _) := c.mul Φ.ct.1
    refine ⟨c, fun u => congrFun (character_comp_action_eq_of_mem ⟨n, apply_eq_one_of_pow_dvd_coord nx a⟩ ok.2.2.1 u.2), ((bc p E W hp ax L o Φ _ _ c' c').1 o _ _ (.id _) (ge _ o) Φ.oi continuous_id
      ⟨i x, by simpa [a x, map_eq_one_iff _ gi] using nt⟩).2.1, ?_⟩
    obtain ⟨χ, rfl, b⟩ := cs1 a
    refine ⟨(sg p E W hp ax L o Φ N χ ok.2.2.1 ok.2.2.2 ⟨n, apply_eq_one_of_pow_dvd_coord nx b⟩).1, fun ψ a' ne => ?_, fun g => ⟨(hD _ g.2).2.2.2.2.2 χ ⟨n, apply_eq_one_of_pow_dvd_coord nx b⟩, exists_mem_extensionCocycleSpan_of_mem_cocycleSpan nx Φ zv hp ax b (hD _ g.2).1 (zm g) nt⟩⟩
    obtain ⟨χ', rfl, b'⟩ := cs1 (fin.mem_toFinset.1 a')
    exact n3 p E W hp ax L o Φ N χ χ' ok ⟨n, apply_eq_one_of_pow_dvd_coord nx b⟩ ⟨n, apply_eq_one_of_pow_dvd_coord nx b'⟩ (ne <| congrArg _ ·)
  · exact ⟨fin.mem_toFinset.2 fun x => by simp [(hD _ g.2).1], zm g, fun u x => congrArg C (Subtype.ext (congrFun ((hD _ g.2).2.2.1 u u.2 (Subtype.val ∘ m g)
      ⟨continuous_subtype_val.comp (hD _ g.2).2.2.2.1.1, fun x y => congrArg Subtype.val ((hD _ g.2).2.2.2.1.2 x y)⟩) x))⟩
  · exact Subtype.ext (MonoidHom.ext fun x => C_injective (DFunLike.congr_fun e x))
  · obtain ⟨χ, rfl, b⟩ := cs1 (fin.mem_toFinset.1 a)
    refine Submonoid.closure_induction (motive := fun χ _ => cs χ ∈ Submonoid.closure (Set.range fun g : D => cs g.1)) (fun g a => Submonoid.subset_closure ⟨⟨g, a⟩, rfl⟩) ?_ (fun u v _ _ s t => ?_) (gen χ b)
    · rw [cs, MonoidHom.comp_one]; exact one_mem _
    · rw [cs, MonoidHom.comp_mul]; exact mul_mem s t
end ProPGrothendieck.MarkedExtensions₂.B
