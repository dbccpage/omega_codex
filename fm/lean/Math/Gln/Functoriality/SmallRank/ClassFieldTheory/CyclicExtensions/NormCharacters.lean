import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.KernelIndex
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem pow_of_ker {A : Type} [CommGroup A] (η' χ : A →* ℂˣ) {d : ℕ} (hd0 : 0 < d) (hη : η' ^ d = 1)
    (hk : η'.ker ≤ χ.ker) : ∃ i : ℕ, χ = η' ^ i := by
  have hR : ∀ z ∈ η'.range, z ^ d = 1 := by
    rintro _ ⟨b, rfl⟩; rw [← MonoidHom.pow_apply, hη]; rfl
  have : NeZero d := ⟨hd0.ne'⟩
  have fin : (η'.range : Set ℂˣ).Finite :=
    (@Set.toFinite _ ((rootsOfUnity d ℂ : Subgroup ℂˣ) : Set ℂˣ) (inferInstanceAs (Finite (rootsOfUnity d ℂ)))).subset fun z hz => (mem_rootsOfUnity d z).2 (hR z hz)
  have : Finite η'.range := fin.to_subtype
  have : IsCyclic η'.range := isCyclic_of_subgroup_isDomain ((Units.coeHom ℂ).comp η'.range.subtype)
    (fun a b e => Subtype.ext (Units.ext e))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := η'.range)
  obtain ⟨b0, hb0⟩ := g.2
  have hm : (χ b0) ^ orderOf (η' b0) = 1 := by
    have : b0 ^ orderOf (η' b0) ∈ η'.ker := by rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
    have := hk this; rwa [MonoidHom.mem_ker, map_pow] at this
  have : NeZero (orderOf (η' b0)) := ⟨(orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
    ⟨d, hd0, hR _ ⟨b0, rfl⟩⟩)).ne'⟩
  have prim : IsPrimitiveRoot ((η' b0 : ℂˣ) : ℂ) (orderOf (η' b0)) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf _)
  obtain ⟨i, -, hi⟩ := prim.eq_pow_of_pow_eq_one (ξ := ((χ b0 : ℂˣ) : ℂ))
    (by rw [← Units.val_pow_eq_pow_val, hm]; rfl)
  have hi' : η' b0 ^ i = χ b0 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hi)
  refine ⟨i, MonoidHom.ext fun b => ?_⟩
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨η' b, b, rfl⟩)
  have e1 : η' (b0 ^ t) = η' b := by
    have := congrArg Subtype.val ht
    rw [Subgroup.coe_zpow, ← hb0] at this
    rw [map_zpow]; exact this
  have hkr : (b0 ^ t)⁻¹ * b ∈ η'.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, e1, inv_mul_cancel]
  have c1 : χ b = χ b0 ^ t := by
    have := hk hkr
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, inv_mul_eq_one] at this
    exact this.symm
  rw [c1, MonoidHom.pow_apply, ← e1, map_zpow, ← hi', ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    mul_comm]

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem cN_eq_one_iff_eq_loc_pow (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) (w : Pl k') (e : und C.le w = v)
    (χ : BaseChangeAndInduction.Chr (ptV k v)) : BaseChangeAndInduction.cN C.le w χ = 1 ↔ ∃ i : ℕ, χ = η.loc v ^ i := by
  constructor
  · intro h1
    refine pow_of_ker (η.loc v : BaseChangeAndInduction.Chr (ptV k v)) χ hd.pos (loc_pow C v) fun a ha => ?_
    obtain ⟨b, rfl⟩ := (mem_ker_iff C hd v w e a).1 ha
    rw [MonoidHom.mem_ker]
    exact congrArg (fun f : BaseChangeAndInduction.Chr (ptV k' w) => f b) h1
  · rintro ⟨i, rfl⟩
    ext b
    have hb := (mem_ker_iff C hd v w e _).2 ⟨b, rfl⟩
    rw [MonoidHom.mem_ker] at hb
    show (((η.loc v ^ i) (LocalCoefficients.BaseChangeRankOne.nmP (xv C.le v w e) (ptV k' w) C.le b) : ℂˣ) : ℂ) = 1
    have := congrArg (fun u : ℂˣ => ((u ^ i : ℂˣ) : ℂ)) hb
    rw [MonoidHom.pow_apply]
    exact this.trans (by simp)

theorem residueCard_eq_absNorm₅ (v : Pl k) : (ptV k v).q = Ideal.absNorm v.asIdeal := by
  have e1 : (ptV k v).P.under (𝓞 k) = v.asIdeal := (ptV k v).ov
  show Nat.card (𝓞 k ⧸ (ptV k v).P.under (𝓞 k)) = _
  rw [e1, absNorm_eq_card]

theorem nu_comp_norm (h : k ≤ k') (v : Pl k) (w : Pl k') (e : und h w = v) (z : ℂ) :
    BaseChangeAndInduction.cN h w (BaseChangeAndInduction.nu (ptV k v) z) = BaseChangeAndInduction.nu (ptV k' w) z := by
  subst e
  ext b
  have e := order_localNorm_eq_inertiaDegree_mul h (und h w) w rfl b
  have e' : WeilDeligneTheory.E.F.od (LocalCoefficients.BaseChangeRankOne.nmP (ptV k (und h w)) (ptV k' w) h b) = fd h w * WeilDeligneTheory.E.F.od b := e
  show ((WeilDeligneTheory.E.om (ptV k (und h w)) z) (LocalCoefficients.BaseChangeRankOne.nmP _ _ h b) : ℂ) = (WeilDeligneTheory.E.om (ptV k' w) z b : ℂ)
  rw [WeilDeligneTheory.E.coe_normQuasicharacter, WeilDeligneTheory.E.coe_normQuasicharacter, e', residueCard_eq_absNorm₅, residueCard_eq_absNorm₅, (absNorm_eq_absNorm_placeUnder_pow h w).1, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul]
  congr 1; push_cast; ring

theorem surj_of_finrank_one {F E : Type} [Field F] [Field E] (f : F →+* E)
    (h : (letI := f.toAlgebra; Module.finrank F E) = 1) : Function.Surjective f := by
  letI := f.toAlgebra
  have bt : (⊥ : Subalgebra F E) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  intro y
  have : y ∈ (⊥ : Subalgebra F E) := bt ▸ Algebra.mem_top
  obtain ⟨x, hx⟩ := Algebra.mem_bot.1 this
  exact ⟨x, hx⟩

theorem inertiaDegree_eq_one_and_completion_equiv_of_split (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) (w : Pl k') (e : und C.le w = v)
    (hs : SplitIn C.le v) : fd C.le w = 1 ∧ ∃ e', BaseChangeAndInduction.IsSplitCompletionIso (incl C.le) v w e' := by
  have h1 := (splitIn_iff C hd v).1 hs
  have idx1 : (η.loc v).ker.index = 1 := by rw [h1, MonoidHom.ker_one, Subgroup.index_top]
  obtain ⟨r, -, hn, -⟩ := idx_eq C hd v w e
  refine ⟨?_, ?_⟩
  · rw [idx1] at hn; exact (mul_eq_one.1 hn.symm).2
  · have ov : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (incl C.le) v w := (below_eq_iff _ _ _).1 e
    obtain ⟨f, hf⟩ := ov.ex
    have fr := local_degree_eq_index_ker C hd v w e f hf
    rw [idx1] at fr
    have surj : Function.Surjective f := surj_of_finrank_one f fr
    exact ⟨RingEquiv.ofBijective f ⟨f.injective, surj⟩, hf.1, hf.2⟩

end
end AutomorphicTensorProduct
