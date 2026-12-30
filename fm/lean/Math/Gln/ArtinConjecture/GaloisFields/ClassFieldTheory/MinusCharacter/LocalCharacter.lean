import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.MinusCharacter.RealSubfield
set_option autoImplicit false
open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.GlobalMinusCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement

abbrev pt (k : Fld) [NumberField k] (P : Ideal Zb) [hP : P.IsMaximal] : WeilDeligneTheory.Pt :=
  ⟨k, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P, P, hP, rfl⟩

theorem B1_of_pow {p : ℕ} [hp : Fact p.Prime] {z : (Ql p)ˣ} {a : ℕ} (h : z ^ p ^ a = 1) :
    z ∈ LocalCoefficients.Lift.B1 p := by
  have pa : p ^ a ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have n1 : ‖(z : Ql p)‖ = 1 := by
    have : ‖(z : Ql p)‖ ^ p ^ a = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) pa).1 this
  have n2 : ‖((z⁻¹ : (Ql p)ˣ) : Ql p)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, n1, inv_one]
  let u : (Ol p)ˣ := ⟨⟨z, (mem_padicClosureIntegers_iff_norm_le_one₂).2 n1.le⟩, ⟨((z⁻¹ : (Ql p)ˣ) : Ql p), (mem_padicClosureIntegers_iff_norm_le_one₂).2 n2.le⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have hu : u ^ p ^ a = 1 := Units.ext (Subtype.ext (by
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u]
    rw [SubmonoidClass.coe_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one]; rfl))
  refine ⟨u, ?_, Units.ext rfl⟩
  show LocalCoefficients.Lift.rU p u = 1
  have hr : (LocalCoefficients.Lift.rU p u) ^ p ^ a = 1 := by rw [← map_pow, hu, map_one]
  have h0 : ((LocalCoefficients.Lift.rU p u : kl p) - 1) ^ p ^ a = 0 := by
    rw [sub_pow_char_pow, ← Units.val_pow_eq_pow_val, hr, Units.val_one, one_pow, sub_self]
  exact Units.ext (sub_eq_zero.1 ((pow_eq_zero_iff pa).1 h0))


theorem loc_char (p : ℕ) [hp : Fact p.Prime] (K : Fld) [NumberField K] (P : Ideal Zb) [hP : P.IsMaximal]
    (hcyc : Dec P ⊓ Gal K ≤ Gal (AutomorphyLiftingStatement.cyc p)) :
    ∃ (φ : AutomorphyLiftingStatement.loc K P →* (Ql p)ˣ) (a : ℕ), Continuous φ ∧ (∀ g, φ g ^ p ^ a = 1) ∧
      ∃ w : (pt K P).W, (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup K P ∧ (∀ hw : (w : G) ∈ AutomorphyLiftingStatement.loc K P, φ ⟨w, hw⟩ ≠ 1) ∧
        ((WeilDeligneTheory.weilReciprocityMap (pt K P) w : (pt K P).K)) ^ p = 1 := by
  classical
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  have fC : FiniteDimensional ℚ (AutomorphyLiftingStatement.cyc p) := AutomorphyLiftingStatement.fd_cyc hp.out.pos
  let K' : Fld := K ⊔ AutomorphyLiftingStatement.cyc p
  have fK' : FiniteDimensional ℚ K' := AutomorphyLiftingStatement.fd_sup inferInstance fC
  let _ : NumberField K' := { to_charZero := inferInstance, to_finiteDimensional := fK' }
  let x := pt K P
  let y := pt K' P
  have xy : x.IsLocalExtension y := ⟨le_sup_left, rfl⟩
  have hD : y.D = x.D := by
    ext g
    show g ∈ Dec P ⊓ Gal K' ↔ g ∈ Dec P ⊓ Gal K
    simp only [Subgroup.mem_inf, K', AutomorphyLiftingStatement.mem_Gal_sup]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hcyc ⟨h1, h2⟩⟩
  have zK' : z ∈ K' := (le_sup_right : AutomorphyLiftingStatement.cyc p ≤ K') (IntermediateField.subset_adjoin ℚ _ (show z ^ p = 1 from hz.pow_eq_one))
  let ζ : y.K := algebraMap y.k y.K ⟨z, zK'⟩
  have hζp : ζ ^ p = 1 := by
    rw [← map_pow, show (⟨z, zK'⟩ : K') ^ p = 1 from Subtype.ext hz.pow_eq_one, map_one]
  have hζ1 : ζ ≠ 1 := fun e => hz.ne_one hp.out.one_lt (congrArg Subtype.val
    ((algebraMap y.k y.K).injective (e.trans (map_one _).symm)))
  have ζ0 : ζ ≠ 0 := fun e => by rw [e, zero_pow hp.out.ne_zero] at hζp; exact zero_ne_one hζp
  let u : y.Kˣ := Units.mk0 ζ ζ0
  have up : u ^ p = 1 := Units.ext (by simp [u, hζp])
  obtain ⟨w₁, hw₁⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity y u
  have od0 : WeilDeligneTheory.F.od u = 0 := by
    have h1 := WeilDeligneTheory.F.completion_ord_zpow u (p : ℤ)
    rw [zpow_natCast, up] at h1
    have h0 : WeilDeligneTheory.F.od (1 : y.Kˣ) = 0 := WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 (one_mem _)
    rw [h0] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast hp.out.ne_zero)
  have dg : WeilDeligneTheory.deg y.k y.P w₁ = 0 := by
    have := WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity y w₁
    rw [hw₁, od0] at this; omega
  have hI' : (w₁ : G) ∈ WeilDeligneTheory.LocalInertiaGroup K' P := (WeilDeligneTheory.deg_eq_zero w₁.2).1 dg
  have hI : (w₁ : G) ∈ WeilDeligneTheory.LocalInertiaGroup K P := ⟨hI'.1, CharactersWithLocalConditions.Gal_anti le_sup_left hI'.2⟩
  let w : x.W := ⟨w₁, WeilDeligneTheory.weilGroup_le_of_le le_sup_left w₁.2⟩
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.liesOver_inclusion_of_le xy).ex
  have hn : ((WeilDeligneTheory.weilReciprocityMap x w : x.K)) ^ p = 1 := by
    rw [WeilDeligneTheory.F.rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x y xy w w₁ rfl, WeilDeligneTheory.F.localNorm_eq₂ xy.1 hf, ← map_pow, hw₁,
      show ((u : y.K) ^ p = 1) from hζp, map_one]
  have hne : WeilDeligneTheory.toAb (WeilDeligneTheory.F.weilGroupInclusion y w₁) ≠ 1 := fun e => by
    have h1 := WeilDeligneTheory.F.localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity y w₁
    have h2 : WeilDeligneTheory.localArtinMap₂ y (WeilDeligneTheory.weilReciprocityMap y w₁) = WeilDeligneTheory.localArtinMap₂ y 1 := by
      rw [h1, map_one, WeilDeligneTheory.F.toAb_inv, e, inv_one]
    have h3 := WeilDeligneTheory.F.phi_inj ClassFieldsTheory.classFieldTheory_of_reciprocity.le (WeilDeligneTheory.F.phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr y) h2
    rw [hw₁] at h3
    exact hζ1 (congrArg Units.val h3)
  have hpow : WeilDeligneTheory.toAb ((WeilDeligneTheory.F.weilGroupInclusion y w₁) ^ p) = 1 := by
    have h1 := WeilDeligneTheory.F.localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity y (w₁ ^ p)
    rw [map_pow, hw₁, up, map_one, WeilDeligneTheory.F.toAb_inv, map_pow] at h1
    exact inv_eq_one.1 h1.symm
  obtain ⟨V, N, fN, hV1, hV2, hV3, hV4⟩ := WeilDeligneTheory.F.sep hne
  have hVp : ((WeilDeligneTheory.F.weilGroupInclusion y w₁ : G)) ^ p ∈ V := by
    have := WeilDeligneTheory.F.mem_of_toAb hV2 hV3 (a := 1) (b := (WeilDeligneTheory.F.weilGroupInclusion y w₁) ^ p) (by rw [hpow]; rfl)
    simpa using this
  rw [hD] at hV1 hV2 hV3
  let D : Subgroup G := AutomorphyLiftingStatement.loc K P
  let Vd : Subgroup D := V.subgroupOf D
  have nVd : Vd.Normal := ⟨fun v hv g => by
    show ((g : G) * v * (g : G)⁻¹) ∈ V
    have := mul_mem (hV3 g g.2 v v.2) (show (v : G) ∈ V from hv)
    rwa [show (g : G) * v * (g : G)⁻¹ * (v : G)⁻¹ * v = g * v * (g : G)⁻¹ by group] at this⟩
  let _ : CommGroup (D ⧸ Vd) := { (QuotientGroup.Quotient.group Vd) with
    mul_comm := fun a b => by
      induction a using QuotientGroup.induction_on with | H a => ?_
      induction b using QuotientGroup.induction_on with | H b => ?_
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      show (((a * b)⁻¹ * (b * a) : D) : G) ∈ V
      have := hV3 _ (inv_mem b.2) _ (inv_mem a.2)
      rwa [show (b : G)⁻¹ * (a : G)⁻¹ * ((b : G)⁻¹)⁻¹ * ((a : G)⁻¹)⁻¹ = (((a * b)⁻¹ * (b * a) : D) : G) by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group] at this }
  have op : IsOpen ((Gal N).subgroupOf D : Set D) := (CharactersWithLocalConditions.isOpen_Gal N).preimage continuous_subtype_val
  have le1 : (Gal N).subgroupOf D ≤ Vd := fun g hg => hV2 ⟨g.2, hg⟩
  have : ((Gal N).subgroupOf D).FiniteIndex := by
    have : (Gal N).FiniteIndex := by
      have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (CharactersWithLocalConditions.isOpen_Gal N)
      exact Subgroup.finiteIndex_of_finite_quotient
    infer_instance
  have : Vd.FiniteIndex := Subgroup.finiteIndex_of_le le1
  have fQ : Finite (D ⧸ Vd) := Subgroup.finite_quotient_of_finiteIndex
  have wD : (w₁ : G) ∈ D := by
    show (w₁ : G) ∈ x.D
    rw [← hD]; exact (WeilDeligneTheory.F.weilGroupInclusion y w₁).2
  let a₀ : D ⧸ Vd := QuotientGroup.mk ⟨w₁, wD⟩
  have a1 : a₀ ≠ 1 := fun e => hV4 ((QuotientGroup.eq_one_iff (N := Vd) (⟨w₁, wD⟩ : D)).1 e)
  have ap : a₀ ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hVp
  have : NeZero ((Monoid.exponent (D ⧸ Vd) : ℕ) : Ql p) :=
    ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite)⟩
  obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (D ⧸ Vd) (Ql p) a1
  set n := Nat.card (D ⧸ Vd)
  have n0 : n ≠ 0 := Nat.card_ne_zero.2 ⟨inferInstance, fQ⟩
  set m := n / p ^ n.factorization p
  have nm : m * p ^ n.factorization p = n := by rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  have pm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out n0
  let φ : D →* (Ql p)ˣ := (χ₀ ^ m).comp (QuotientGroup.mk' Vd)
  refine ⟨φ, n.factorization p, ?_, fun g => ?_, w, hI, fun hw => ?_, hn⟩
  · refine continuous_of_continuousAt_one φ ?_
    refine (continuousAt_const (y := (1 : (Ql p)ˣ))).congr ?_
    refine Filter.eventually_of_mem (op.mem_nhds (one_mem _)) fun g hg => ?_
    show (1 : (Ql p)ˣ) = (χ₀ ^ m) (QuotientGroup.mk g)
    rw [(QuotientGroup.eq_one_iff g).2 (le1 hg), map_one]
  · show ((χ₀ (QuotientGroup.mk g)) ^ m) ^ p ^ n.factorization p = 1
    rw [← pow_mul, nm, ← map_pow, pow_card_eq_one', map_one]
  · show (χ₀ a₀) ^ m ≠ 1
    intro e
    have o : orderOf (χ₀ a₀) = p := orderOf_eq_prime (by rw [← map_pow, ap, map_one]) hχ₀
    exact pm (o ▸ orderOf_dvd_of_pow_eq_one e)

end ArtinGaloisProofs.GlobalMinusCharacter
