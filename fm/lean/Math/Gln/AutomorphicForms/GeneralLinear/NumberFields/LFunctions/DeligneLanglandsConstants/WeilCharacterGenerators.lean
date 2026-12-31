import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.BrauerInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.WeilCharactersFactor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open QuaternionForms.Local.Fields
open scoped Classical Nat

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions

namespace WeilCharacterGenerators
open LocalArtinMap₄
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {d : ℕ}

theorem commute_pow {G : Type} [Group G] [Finite (commutatorSet G)] (a x : G) : Commute (a ^ (Nat.card (commutatorSet G))!) x :=
  have e := Subgroup.quotientCentralizerEmbedding x
  have := Finite.of_injective _ e.injective
  Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.index_ne_zero_of_finite a fun _ m le =>
    Nat.dvd_factorial m (le.trans (Nat.card_le_card_of_injective _ e.injective)))

theorem isCompact_deg (j : ℤ) : IsCompact {w : Weil t | WeilGroup.deg w.1 = j} :=
  (Subgroup.isClosed_of_isOpen _ isOpen_weil).isClosedEmbedding_subtypeVal.isCompact_preimage (QuaternionForms.Weil.Numbers.isCompact_deg j)
omit [NumberField K] in
theorem isOpen_inertia : IsOpen ((WeilGroup.inertia p).subgroupOf (Weil t) : Set (Weil t)) := QuaternionForms.Local.Fields.isOpen_inertia.preimage continuous_subtype_val
theorem isOpen_ker (r : Weil t →* unitaryGroup (Fin d) ℂ) (c : Continuous r) : IsOpen (r.ker : Set (Weil t)) := by
  let C := (WeilGroup.inertia p).subgroupOf (Weil t)
  have : CompactSpace C := isCompact_iff_compactSpace.1 (isCompact_deg 0)
  obtain ⟨V, v, h⟩ := GaussianFoundations.Motives.Local.noSmall_unitary (ι := Fin d)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := C) (U := (fun x : C => r x) ⁻¹' interior V)
    (isOpen_interior.preimage (by fun_prop)) (by simpa [mem_interior_iff_mem_nhds])
  refine Subgroup.isOpen_mono (H₁ := H.toSubgroup.map C.subtype) ((Subgroup.map_eq_bot_iff _).1 (h _ ?_)) (isOpen_inertia.isOpenMap_subtype_val _ H.isOpen)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact interior_subset (hH hx)
theorem finite_image {M : Type} [Monoid M] {r : Weil t →* M} (o : IsOpen (r.ker : Set (Weil t))) (j : ℤ) : (r '' {w | WeilGroup.deg w.1 = j}).Finite := by
  have := isCompact_iff_compactSpace.1 (isCompact_deg (t := t) j)
  rw [Set.image_eq_range]
  refine (((IsLocallyConstant.iff_exists_open r).2 fun x => ⟨_, o.preimage (continuous_const_mul x⁻¹), by simp, fun y m => ?_⟩).comp_continuous continuous_subtype_val).range_finite
  rw [← mul_inv_cancel_left x y, map_mul, m, mul_one]

omit [NumberField K] in
theorem normPow_mul (y : ℝ) (u w : Weil t) : normPow t y (u * w) = normPow t y u * normPow t y w := by
  simp only [normPow, ← exp_add, Subgroup.coe_mul, deg_mul]; congr 1; push_cast; ring
omit [NumberField K] in
theorem normPow_neg (y : ℝ) (w : Weil t) : normPow t y w * normPow t (-y) w = 1 := by simp [normPow, ← exp_add]

theorem exists_twist [(Weil t).FiniteIndex] (ρ : Weil t →* Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (c : Continuous ρ) (u : ∀ g, ρ g⁻¹ = star (ρ g)) (s : Automorphic.Curve.Schur ρ) :
    ∃ (y : ℝ) (r : Weil t →* Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ), IsOpen (r.ker : Set (Weil t)) ∧ (Set.range r).Finite ∧ ∀ g, ρ g = normPow t y g • r g := by
  replace u (g) : ρ g * star (ρ g) = 1 := by rw [← u, ← map_mul, mul_inv_cancel, map_one]
  have o : IsOpen (ρ.ker : Set (Weil t)) :=
    Subgroup.isOpen_mono (fun _ => congrArg Subtype.val) (isOpen_ker (ρ.codRestrict _ fun g => mem_unitaryGroup_iff.2 (u g)) (c.subtype_mk _))
  have : Finite (commutatorSet ρ.toHomUnits.range) := ((finite_image o 0).preimage (f := fun x : ρ.toHomUnits.range => x.1.1) (Units.val_injective.comp Subtype.val_injective).injOn).subset (by
    rintro _ ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, rfl⟩
    exact ⟨a * b * a⁻¹ * b⁻¹, by simp [deg_mul, deg_inv], by simp only [map_mul]; rfl⟩)
  obtain ⟨Ψ, h, z, hz⟩ : ∃ Ψ : Weil t, WeilGroup.deg Ψ.1 ≠ 0 ∧ ∃ z : ℂ, ρ Ψ = z • 1 := by
    obtain ⟨Φ, hΦ⟩ := QuaternionForms.Local.deg_surjective (p := p) 1
    obtain ⟨k, k0, -, m⟩ := (Weil t).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero Φ
    refine ⟨⟨_, m⟩ ^ (Nat.card (commutatorSet ρ.toHomUnits.range))!, by simp [deg_pow, hΦ, k0.ne', Nat.factorial_ne_zero], s _ fun g => ?_⟩
    rw [map_pow]
    simpa using (commute_pow (ρ.toHomUnits.rangeRestrict ⟨_, m⟩) (ρ.toHomUnits.rangeRestrict g)).map ((Units.coeHom _).comp (Subgroup.subtype _))
  obtain ⟨θ, rfl⟩ := (norm_eq_one_iff z).1 ((sq_eq_sq₀ (norm_nonneg z) zero_le_one).1 (by simpa [hz, ← sq] using congrArg (‖· 0 0‖) (u Ψ)))
  obtain ⟨y, hy⟩ : ∃ y, normPow t y Ψ = exp (θ * I) := ⟨-θ / (WeilGroup.deg Ψ.1 * Real.log (p : ℕ)), by
    rw [normPow, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (Int.cast_ne_zero.2 h) (Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt)).ne')]; simp⟩
  let r : Weil t →* Matrix _ _ ℂ := ⟨⟨fun g => normPow t (-y) g • ρ g, by simp [normPow, deg_one]⟩, fun a b => by simp [normPow_mul, smul_smul, mul_comm]⟩
  have o' : IsOpen (r.ker : Set (Weil t)) := Subgroup.isOpen_mono (H₁ := ρ.ker ⊓ _) (fun g m => show normPow t (-y) g • ρ g = 1 by simp [normPow, (mem_inertia (w := g.1)).1 m.2, ρ.mem_ker.1 m.1]) (o.inter isOpen_inertia)
  have k : Ψ ∈ r.ker := show normPow t (-y) Ψ • ρ Ψ = 1 by rw [hz, ← hy, smul_smul, mul_comm, normPow_neg, one_smul]
  refine ⟨y, r, o', ((Set.finite_Ico 0 |WeilGroup.deg Ψ.1|).biUnion fun j _ => finite_image o' j).subset ?_, fun g => show _ = _ • normPow t (-y) g • ρ g by rw [smul_smul, normPow_neg, one_smul]⟩
  rintro _ ⟨g, rfl⟩
  refine Set.mem_biUnion ⟨Int.emod_nonneg (WeilGroup.deg g.1) h, Int.emod_lt_abs _ h⟩ ⟨g * Ψ ^ (-(WeilGroup.deg g.1 / WeilGroup.deg Ψ.1)), ?_, by rw [map_mul, zpow_mem k _, mul_one]⟩
  simp [deg_mul, deg_inv, deg_zpow, Int.emod_def, mul_comm, sub_eq_add_neg]

theorem exists_piece [Footing] [AdeleTopologyProperties K] {N H : Subgroup (Weil t)} [N.Normal] [N.FiniteIndex] (o : IsOpen (N : Set (Weil t))) {l : H →* Circle} (h : ∀ g ∈ N, ∃ m : g ∈ H, l ⟨g, m⟩ = 1) :
    ∃ P : Piece t, IsOfFinOrder P.ξ ∧ P.char = Automorphic.ind fun x => (l x : ℂ) - 1 := by
  have le : N ≤ H := fun g m => (h g m).1
  have := Subgroup.finiteIndex_of_le le
  obtain ⟨E, _, _, _, t', he, hE⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (t' : E →+* PadicAlgCl p),
      t'.comp (algebraMap K E) = t ∧ Weil t' = H.map (Weil t).subtype := by
    obtain ⟨_, -, F⟩ := s_fields K p t
    obtain ⟨M, _, _, _, _, e, he, ge⟩ := (F _ (Subgroup.map_subtype_le H)).1 (isOpen_weil.isOpenMap_subtype_val _ (Subgroup.isOpen_mono (G := Weil t) le o))
      ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
    obtain ⟨E, hE, -⟩ := (F _ (Subgroup.map_subtype_le H)).2 M e he ge
    exact ⟨E, _, inferInstance, _, _, he, hE⟩
  have sub := hE.trans_le (Subgroup.map_subtype_le H)
  obtain rfl : (Weil t').subgroupOf (Weil t) = H := by rw [hE]; exact H.comap_map_eq_self_of_injective (Weil t).subtype_injective
  obtain ⟨u, hu⟩ := PlaceOfEmbedding₆.place t'
  have := Main.Top.s_Ra_adelesLocallyCompact E
  obtain ⟨⟨a, ha, -⟩, A⟩ := s_onto E p _ u hu
  obtain ⟨su, -, A⟩ := A a ha
  let l' := l.comp (Subgroup.subgroupOfEquivOfLe sub).symm.toMonoidHom
  have c : (fun _ => 1) =ᶠ[nhds 1] l' := by
    filter_upwards [(o.preimage (f := Subgroup.inclusion sub) (continuous_inclusion sub)).mem_nhds N.one_mem] with w m using (h _ m).2.symm
  obtain ⟨ξ, hξ⟩ := A ⟨l', continuous_of_continuousAt_one l' (continuousAt_const.congr c)⟩
  replace hξ (w) : ξ (a w) = l ⟨⟨w, sub w.2⟩, w.2⟩ := DFunLike.congr_fun hξ w
  have f : ξ ^ N.index = 1 := ContinuousMonoidHom.ext fun x => by
    obtain ⟨w, rfl⟩ := su x
    rw [pow_apply, hξ, ← map_pow]
    exact (h _ (N.pow_index_mem ⟨w, sub w.2⟩)).2
  exact ⟨⟨E, t', he, u, a, ha, ξ⟩, isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, f⟩, by simp only [Piece.char, induce, hξ]⟩

end WeilCharacterGenerators
open WeilCharacterGenerators BrauerDimensionZero

theorem s_generators [Footing] (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_generators K := fun p t d σ h => by
  refine Automorphic.Curve.char_induction (P := fun _ f => f ∈ AddSubgroup.closure _) h (zero_mem _) (fun _ _ => add_mem) fun {d} ρ c u s => ?_
  have := (s_fields K p t).1
  obtain ⟨y, r, o, f, e⟩ := exists_twist ρ c u s
  have : r.ker.FiniteIndex := by
    have := f.to_subtype
    exact @Subgroup.finiteIndex_of_finite_quotient _ _ _ (.of_injective (fun x => (⟨r x.out, _, rfl⟩ : Set.range r)) fun x z e => by
      rw [← x.out_eq, ← z.out_eq]
      exact QuotientGroup.eq.2 (by rw [MonoidHom.mem_ker, map_mul, ← show r x.out = r z.out from congrArg Subtype.val e, ← map_mul, inv_mul_cancel, map_one]))
  rw [show (fun g => (ρ g).trace) = (normPow t y * fun g => (toRep r).character g - (toRep r).character 1) + (d + 1) • normPow t y by ext; simp [e, character_toRep]; ring]
  refine add_mem ((AddSubgroup.mem_comap (f := .mulLeft (normPow t y))).1 ((AddSubgroup.closure_le _).2 ?_ (s_brauer _ _ (toRep r) ((f.image _).subset (Set.range_comp toLinAlgEquiv' r).le))))
    (nsmul_mem (AddSubgroup.subset_closure (by exact ⟨y, .inl rfl⟩)) _)
  rintro _ ⟨H, l, k, rfl⟩
  obtain ⟨P, a, b⟩ := exists_piece o (l := l) fun g m => k g ((congrArg toLinAlgEquiv' m).trans (map_one _))
  exact AddSubgroup.subset_closure ⟨y, .inr ⟨P, a, b ▸ rfl⟩⟩

end GeneralLinearForms.Deligne
