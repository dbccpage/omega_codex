import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Units
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.SimpleZeroStability
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Transport
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.UnitBasisTransfer
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageLimitDictionary
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.EF ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.Cx (part princ IsClassFn IsChar)

section Basis
open ArtinAllFields ArtinSoluble Filter
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E}

theorem kummerClass_pow {S : F.Lev} (hU : S.HasSplitArtinAndInjectiveUnits) {s : S.H} (hs : s ∈ S.U) (k : ℕ) :
    S.kummerClass (s ^ k) = (k : ZMod p) • S.kummerClass s := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul]
    exact (BaseChange₃.kummerClass_eq_zero_iff_of_hypU hU S.U.one_mem).2 ⟨1, S.U.one_mem, one_pow _⟩
  | succ k ih =>
    rw [pow_succ, BaseChange₃.kummerClass_mul_of_hypU hU (S.U.pow_mem hs k) hs, ih, Nat.cast_succ, add_smul, one_smul]

theorem exists_unitBasis_from_stages {S : F.Lev} (h : S.Ample) {a : S.H} (ha : a ∈ S.U) (ind : ∀ c : ZMod p, S.kummerClass a ≠ c • F.σ) :
    ∃ (r : ℕ) (u : Fin (r + 1) → ∀ m, (F.StageField m)ˣ) (a₀ : Fin r), (∀ b, u b ∈ Pat.UnitBasis.units S) ∧ u 0 ^ F.q = 1 ∧
      S.IsUBasis (fun b => Pat.UnitBasis.unitReciprocityHom S (u b)) ∧ S.kummerClass (Pat.UnitBasis.unitReciprocityHom S (u 0)) = F.σ ∧ Pat.UnitBasis.unitReciprocityHom S (u a₀.succ) = a := by
  classical
  have hU : S.HasSplitArtinAndInjectiveUnits := h.hypU
  obtain ⟨r, u, hu, root, e, e0, es⟩ := Pat.UnitBasis.exists_basis h
  simp only at e0 es
  obtain ⟨s, hsU, so, stor, skum, -⟩ := h.exists_root
  have qpos : 0 < F.q := (BaseChange₃.UnitsAndCharacters.one_lt_q F).le
  have : NeZero F.q := ⟨qpos.ne'⟩
  have sq : (⟨s, hsU⟩ : S.U) ^ F.q = 1 := Subtype.ext (by simp [← so])
  have sv2 : (Multiplicative.toAdd (e.symm ⟨s, hsU⟩)).2 = 0 := by
    have k := congrArg (fun z => (Multiplicative.toAdd (e.symm z)).2) sq
    simp only [map_pow, map_one, toAdd_pow, toAdd_one, Prod.smul_snd, Prod.snd_zero] at k
    funext i
    have ki := congrFun k i
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at ki
    exact (mul_eq_zero.1 ki).resolve_left (Nat.cast_ne_zero.2 qpos.ne')
  set tr : ZMod F.q := (Multiplicative.toAdd (e.symm ⟨s, hsU⟩)).1 with htr
  have svE : e.symm ⟨s, hsU⟩ = Multiplicative.ofAdd (tr, 0) := Multiplicative.toAdd.injective (Prod.ext rfl sv2)
  have one_q : (Multiplicative.ofAdd ((1 : ZMod F.q), (0 : Fin r → ℤ_[p]))) ^ F.q = 1 :=
    Multiplicative.toAdd.injective (by simp)
  have hgenFinOrder : IsOfFinOrder ((e (Multiplicative.ofAdd (1, 0)) : S.U) : S.H) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨F.q, qpos, by rw [← SubmonoidClass.coe_pow, ← map_pow, one_q, map_one, OneMemClass.coe_one]⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (stor _ (e _).2 hgenFinOrder)
  have hk' : (⟨s, hsU⟩ : S.U) ^ k = e (Multiplicative.ofAdd (1, 0)) := Subtype.ext (by simpa using hk)
  have ktr : (k : ZMod F.q) * tr = 1 := by
    have := congrArg (fun z => (Multiplicative.toAdd (e.symm z)).1) hk'
    simp only [map_zpow, svE, ContinuousMulEquiv.symm_apply_apply, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at this
    exact this
  have trU : IsUnit tr := isUnit_iff_exists_inv.2 ⟨k, by rw [mul_comm]; exact ktr⟩
  set ta : ZMod F.q := (Multiplicative.toAdd (e.symm ⟨a, ha⟩)).1 with hta
  set x : Fin r → ℤ_[p] := (Multiplicative.toAdd (e.symm ⟨a, ha⟩)).2 with hx
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (x j) := by
    by_contra! hn
    have dv : ∀ i, (p : ℤ_[p]) ∣ x i := fun i => (PadicInt.norm_lt_one_iff_dvd _).1
      (lt_of_le_of_ne (PadicInt.norm_le_one _) fun e1 => hn i (PadicInt.isUnit_iff.2 e1))
    choose y hy using dv
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, (k' : ZMod F.q) = ta * ↑(trU.unit⁻¹) := ⟨_, ZMod.natCast_zmod_val _⟩
    have dec : e.symm ⟨a, ha⟩ = (e.symm ⟨s, hsU⟩) ^ k' * (Multiplicative.ofAdd ((0 : ZMod F.q), y)) ^ p := by
      apply Multiplicative.toAdd.injective
      rw [svE, toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd]
      refine Prod.ext ?_ ?_
      · show ta = (k' • (tr, (0 : Fin r → ℤ_[p])) + p • ((0 : ZMod F.q), y)).1
        rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_zero, add_zero, nsmul_eq_mul, hk', mul_assoc, IsUnit.val_inv_mul,
          mul_one]
      · show x = (k' • (tr, (0 : Fin r → ℤ_[p])) + p • ((0 : ZMod F.q), y)).2
        rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_zero, zero_add]
        funext i
        rw [Pi.smul_apply, nsmul_eq_mul]
        exact hy i
    have ae : (⟨a, ha⟩ : S.U) = ⟨s, hsU⟩ ^ k' * (e (Multiplicative.ofAdd ((0 : ZMod F.q), y))) ^ p := by
      rw [← e.apply_symm_apply ⟨a, ha⟩, dec, map_mul, map_pow, map_pow, e.apply_symm_apply]
    have ae' : a = s ^ k' * ((e (Multiplicative.ofAdd ((0 : ZMod F.q), y)) : S.U) : S.H) ^ p := by
      simpa using congrArg Subtype.val ae
    apply ind (k' : ZMod p)
    rw [ae', BaseChange₃.kummerClass_mul_of_hypU hU (S.U.pow_mem hsU _) (S.U.pow_mem (e _).2 _), kummerClass_pow hU hsU, skum,
      (BaseChange₃.kummerClass_eq_zero_iff_of_hypU hU (S.U.pow_mem (e _).2 _)).2 ⟨_, (e _).2, rfl⟩, add_zero]
  have fi : S.art.toMonoidHom.range.FiniteIndex := by rw [MonoidHom.range_eq_top.2 (Fld.Lev.Ample.surj h)]; infer_instance
  obtain ⟨w, hw, hwa⟩ := (S.mem_U_iff_st fi a).1 ha
  obtain ⟨n, -, hn⟩ := F.q_spec
  let c : ℤ_[p] →+* ZMod F.q := (ZMod.castHom (show F.q ∣ p ^ n from hn ▸ dvd_rfl) (ZMod F.q)).comp (PadicInt.toZModPow n)
  let d : Fin r → ℤ_[p] := x - Pi.single j 1
  let f : ZMod F.q × (Fin r → ℤ_[p]) →+ ZMod F.q × (Fin r → ℤ_[p]) :=
    AddMonoidHom.mk' (fun z => (z.1 * tr + c (z.2 j) * ta, z.2 + z.2 j • d)) (fun z z' => by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; ring
      · simp only [Prod.snd_add, Pi.add_apply, add_smul]; abel)
  have fapp : ∀ z, f z = (z.1 * tr + c (z.2 j) * ta, z.2 + z.2 j • d) := fun _ => rfl
  have xj : x j ≠ 0 := hj.ne_zero
  have finj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [fapp] at hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    have h2j := congrFun h2 j
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, d, Pi.sub_apply,
      Pi.single_eq_same] at h1 h2j
    have zj : z.2 j = 0 := by
      have : z.2 j * x j = 0 := by linear_combination h2j
      exact (mul_eq_zero.1 this).resolve_right xj
    have z2 : z.2 = 0 := by simpa only [zj, zero_smul, add_zero, Prod.snd_zero] using h2
    have z1 : z.1 = 0 := by
      rw [zj, map_zero, zero_mul, add_zero] at h1
      exact trU.mul_left_eq_zero.1 h1
    exact Prod.ext z1 z2
  have fsurj : Function.Surjective f := by
    intro v
    let sj := v.2 j * ↑(hj.unit⁻¹)
    have hsj : sj * x j = v.2 j := by simp only [sj, mul_assoc, IsUnit.val_inv_mul, mul_one]
    have zj : (v.2 - sj • d) j = sj := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d, Pi.single_eq_same]
      linear_combination (-1 : ℤ_[p]) * hsj
    refine ⟨((v.1 - c sj * ta) * ↑(trU.unit⁻¹), v.2 - sj • d), ?_⟩
    rw [fapp]
    refine Prod.ext ?_ ?_
    · simp only [zj, mul_assoc, IsUnit.val_inv_mul, mul_one, sub_add_cancel]
    · simp only [zj, sub_add_cancel]
  let fe := AddEquiv.ofBijective f ⟨finj, fsurj⟩
  let φ : Multiplicative (ZMod F.q × (Fin r → ℤ_[p])) ≃* Multiplicative (ZMod F.q × (Fin r → ℤ_[p])) :=
    AddEquiv.toMultiplicative fe
  have : IsFiniteZpModule p (Multiplicative (ZMod F.q × (Fin r → ℤ_[p]))) :=
    IsFiniteZpModule.of_surjective ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩ e.symm.surjective
  let φ' : Multiplicative (ZMod F.q × (Fin r → ℤ_[p])) ≃ₜ* Multiplicative (ZMod F.q × (Fin r → ℤ_[p])) :=
    { toMulEquiv := φ
      continuous_toFun := by exact IsFiniteZpModule.continuous φ.toMonoidHom
      continuous_invFun := by exact IsFiniteZpModule.continuous φ.symm.toMonoidHom }
  let e' := φ'.trans e
  have e'app : ∀ z, e' (Multiplicative.ofAdd z) = e (Multiplicative.ofAdd (f z)) := fun _ => rfl
  let u' : Fin (r + 1) → ∀ m, (F.StageField m)ˣ := fun b => if b = 0 then u 0 ^ tr.val else if b = j.succ then w else u b
  have u'0 : u' 0 = u 0 ^ tr.val := if_pos rfl
  have u'j : u' j.succ = w := by simp only [u', Fin.succ_ne_zero, if_false, if_true]
  have u'i : ∀ i, i ≠ j → u' i.succ = u i.succ := fun i hi => by
    simp only [u', Fin.succ_ne_zero, if_false, Fin.succ_inj, hi]
  have hw' : w ∈ Pat.UnitBasis.units S := Pat.UnitBasis.mem_units.2 hw
  have wH : Pat.UnitBasis.unitReciprocityHom S w = a := hwa
  have pow1 : (Multiplicative.ofAdd ((1 : ZMod F.q), (0 : Fin r → ℤ_[p]))) ^ tr.val = Multiplicative.ofAdd (tr, 0) :=
    Multiplicative.toAdd.injective (by simp)
  have root0 : Pat.UnitBasis.unitReciprocityHom S (u' 0) = s := by
    rw [u'0, map_pow, e0, ← SubmonoidClass.coe_pow, ← map_pow, pow1, ← svE, ContinuousMulEquiv.apply_symm_apply]
  refine ⟨r, u', j, fun b => ?_, ?_, ⟨e', ?_, fun i => ?_⟩, ?_, ?_⟩
  · by_cases b0 : b = 0
    · subst b0; rw [u'0]; exact pow_mem (hu 0) _
    by_cases bj : b = j.succ
    · subst bj; rw [u'j]; exact hw'
    · simp only [u', b0, bj, if_false]; exact hu b
  · rw [u'0, ← pow_mul, mul_comm, pow_mul, root, one_pow]
  · show Pat.UnitBasis.unitReciprocityHom S (u' 0) = _
    rw [root0, e'app]
    have : f (1, 0) = (tr, 0) := by rw [fapp]; refine Prod.ext ?_ ?_ <;> simp
    rw [this, ← svE, ContinuousMulEquiv.apply_symm_apply]
  · show Pat.UnitBasis.unitReciprocityHom S (u' i.succ) = _
    by_cases ij : i = j
    · subst ij
      rw [u'j, wH, e'app]
      have : f (0, Pi.single i 1) = Multiplicative.toAdd (e.symm ⟨a, ha⟩) := by
        rw [fapp]; refine Prod.ext ?_ ?_
        · simp [hta]
        · simp [d, hx]
      rw [this, ofAdd_toAdd, ContinuousMulEquiv.apply_symm_apply]
    · rw [u'i i ij, es i, e'app]
      have : f (0, Pi.single i 1) = (0, Pi.single i 1) := by
        rw [fapp]; refine Prod.ext ?_ ?_ <;> simp [Ne.symm ij]
      rw [this]
  · rw [root0, skum]
  · rw [u'j, wH]

open scoped Classical in
theorem eventually_isBasis_of_unitBasis {S : F.Lev} (h : S.Ample) {r : ℕ} (u : Fin (r + 1) → ∀ m, (F.StageField m)ˣ) (hu : ∀ a, u a ∈ Pat.UnitBasis.units S)
    (root : u 0 ^ F.q = 1) (hb : S.IsUBasis fun a => Pat.UnitBasis.unitReciprocityHom S (u a)) :
    ∃ (τ : Fin (r + 1) → S.H →* Multiplicative (ZMod F.q)) (ψ : Fin (r + 1) → S.LevelClassGroup →* Multiplicative (ZMod p)),
      (∀ a, IsLocallyConstant (ψ a)) ∧ (∀ a g, S.kummerClass (Pat.UnitBasis.unitReciprocityHom S (u a)) g = (ψ a (S.toCl g)).toAdd) ∧
      ∀ᶠ m in ArtinSoluble.NatHyperfilter, ArtinAllFields.Zeta.IsBasis (S.st m) (fun a => u a m) 0 (fun a => S.stageCharacter (τ a) m) fun a => S.chrCl (ψ a) m := by
  have s := Fld.Lev.Ample.surj h
  choose τ sτ dual using Pat.UnitBasis.exists_dual (Fld.Lev.Ample.hypU h) hb
  obtain ⟨ζ, hζ, H⟩ := Pat.UnitBasis.exists_zeta s
  choose ψ sψ kum res using fun a => H _ (hu a)
  refine ⟨τ, ψ, sψ, kum, ?_⟩
  filter_upwards [S.pic_st s, F.deg_st, S.bijOn_st, eventually_all.2 res,
    eventually_all.2 fun a => eventually_all.2 fun b => (S.isChrH (sτ a)).lim fun m => princ (u b m)] with m ⟨n, hn, pic⟩ deg bij res lim
  refine ⟨?_, ⟨n, hn, fun x => (pic x).elim fun a h => ⟨a⁻¹, by rwa [map_inv, ← div_eq_mul_inv]⟩⟩, ?_, fun a => Pat.UnitBasis.mem_units.1 (hu a) m,
    congrFun root m, fun a => ?_, fun a b => ((S.isChrH (sτ a)).part m _).trans ((lim a b).trans (dual a b)),
    fun a => (S.isChrCl (sψ a)).cls m, ζ m, hζ m, res⟩
  · obtain ⟨k, pos, e⟩ := F.q_spec
    exact ⟨k - 1, by rwa [Nat.sub_add_cancel pos]⟩
  · rw [ArtinAllFields.Zeta.rk, deg, ← bij.image_eq, bij.injOn.ncard_image, Set.ncard_coe_finset, ← Pat.UnitBasis.card_basis h hb]; rfl
  · simpa only [Function.comp_def, (S.isChrH (sτ a)).part] using (S.isChrH (sτ a)).smooth m

end Basis

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]

theorem nonempty_stageUnitBasis (C : Ctx F W) {𝔯 : Rings p W} (pos : n ≠ 0) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok)
    (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) {a : C.S.H} (ha : a ∈ C.S.U₀) (ind : ∀ c : ZMod p, C.S.kummerClass a ≠ c • F.σ) :
    Nonempty (StageUnitBasis C y a) := by
  classical
  have h : C.S.Ample := ArtinAllFields.Fld.Lev.Full.ample C.large.toFull
  obtain ⟨r, u, a₀, hu, root, hb, hkum, hua⟩ := exists_unitBasis_from_stages h ha.1 ind
  obtain ⟨τ, ψ, sψ, kum, stage⟩ := eventually_isBasis_of_unitBasis h u hu root hb
  obtain ⟨ησ, hησ⟩ := (ArtinAllFields.EF.BlockStep₂.Dv.cls_σ (S := C.S)).hom
  obtain ⟨ηa, hηa⟩ := (ArtinAllFields.EF.BlockStep₂.Dv.cls_kum_of_large C.large ha).hom
  obtain ⟨nq, -, hnq⟩ := F.q_spec
  obtain ⟨ζ, hζ⟩ := (C.D.roots nq).2 (hnq ▸ dvd_rfl)
  let us : ℕ → Fin (r + 1) → C.D.Kˣ := fun k b => ArtinAllFieldsProofs.ClassFunctionLimit.unitCast (F.field k) C.D.fld (u b k)
  have up_princ : ∀ (K L : IntermediateField ℚ ArtinSoluble.Qb) [NumberField K] [NumberField L] (e : L = K) (z : (FieldType₂ L)ˣ),
      FieldType₂.ideleTransport K L (princ (ArtinAllFieldsProofs.ClassFunctionLimit.unitCast L K z)) = princ z := by
    intro K L _ _ e z
    subst e
    simp only [ArtinAllFieldsProofs.ClassFunctionLimit.unitCast_self, id, FieldType₂.idl_self_eq_id, MonoidHom.id_apply]
  have lim_us : ∀ b, C.D.lim C.S (fun m => princ (us m b)) = ArtinAllFields.Pat.UnitBasis.unitReciprocityHom C.S (u b) := fun b =>
    FixedFieldPlaces.lim_eq_of C.D C.S ((FixedFieldPlaces.ae C.D).mono fun m e => up_princ C.D.fld (F.field m) e (u b m))
  have lim_part : ∀ b, C.D.lim C.S (fun m => part (C.D.lev C.S m) (princ (us m b))) = ArtinAllFields.Pat.UnitBasis.unitReciprocityHom C.S (u b) := fun b =>
    (FixedFieldPlaces.lim_congr C.D C.S (.of_forall fun m => by rw [ArtinAllFields.Cx.part_part, Set.inter_self])).trans (lim_us b)
  have ψσ : ∀ z : C.S.LevelClassGroup, (ψ 0 z).toAdd = (ησ (ClassGroupModTorsion.mk C.S z)).toAdd := fun z => by
    obtain ⟨g, rfl⟩ := ArtinSoluble.toCl_surjective F.G C.S.set z
    rw [← kum 0 g, hkum, hησ]; rfl
  have ψa : ∀ z : C.S.LevelClassGroup, (ψ a₀.succ z).toAdd = (ηa (ClassGroupModTorsion.mk C.S z)).toAdd := fun z => by
    obtain ⟨g, rfl⟩ := ArtinSoluble.toCl_surjective F.G C.S.set z
    rw [← kum a₀.succ g, hua, hηa]; rfl
  have kumlim : ∀ (c : Fin (r + 1)) (b : ℕ → (ArtinSoluble.Z.K.Af C.D.K)ˣ), ∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ),
      ((C.S.chrCl (ψ c) k).comp (FixedFieldPlaces.up F C.D.fld k) (b k)).toAdd = (ψ c (C.D.limCl C.S b)).toAdd := fun c b => by
    filter_upwards [(C.S.isChrCl (sψ c)).lim fun k => FixedFieldPlaces.up F C.D.fld k (b k)] with k hk
    rw [MonoidHom.comp_apply, hk, C.D.limCl_eq C.S b]
  have fin0 : IsOfFinOrder (ArtinAllFields.Pat.UnitBasis.unitReciprocityHom C.S (u 0)) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨F.q, (ArtinAllFields.BaseChange₃.UnitsAndCharacters.one_lt_q F).le, by rw [← map_pow, root, map_one]⟩
  refine ⟨⟨F.q, r, fun b => ⟨ArtinAllFields.Pat.UnitBasis.unitReciprocityHom C.S (u b.succ), ArtinAllFields.Pat.UnitBasis.unitReciprocityHom_mem (hu _)⟩, a₀, us,
    fun k b => (C.S.stageCharacter (τ b) k).comp (FixedFieldPlaces.up F C.D.fld k), fun k b => (C.S.chrCl (ψ b) k).comp (FixedFieldPlaces.up F C.D.fld k),
    ησ, ηa, (ArtinAllFields.BaseChange₃.UnitsAndCharacters.one_lt_q F).ne_bot, ⟨ζ, hnq ▸ hζ⟩, hua,
    fun g => (congrFun hησ g).symm, fun g => (congrFun hηa g).symm, fun b => ?_, ?_, fun b => ?_, fun b => ?_, ?_, ?_⟩⟩
  · rw [← map_one 𝔯.x, ← map_sub]
    refine 𝔯.lim.congr ?_
    filter_upwards [C.D.chrs_eq_delta_lim ok fun i => part (C.D.lev C.S i.2) (princ (us i.2 b.succ))] with i hi
    show ((C.D.stageCharacter₂ y i (.last n) (part (C.D.lev C.S i.2) (princ (us i.2 b.succ))) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) - 1 = _
    rw [hi (.last n), lim_part]
    rfl
  · filter_upwards [stage, FixedFieldPlaces.ae C.D, FixedFieldPlaces.placeToStage_lev C.D C.S] with k st e lev
    exact ArtinAllFieldsProofs.ClassFunctionLimit.isBasis_tr C.D.fld (F.field k) e lev st
  · filter_upwards [kumlim 0 b] with k hk
    exact hk.trans (ψσ _)
  · filter_upwards [kumlim a₀.succ b] with k hk
    exact hk.trans (ψa _)
  · filter_upwards [C.D.chrs_eq_delta_lim ok fun i => part (C.D.lev C.S i.2) (princ (us i.2 0))] with i hi
    rw [hi (.last n), lim_part]
    show (Units.map (Pi.evalRingHom _ i).toMonoidHom).comp (y.δ (.last n)) _ = 1
    rw [MonoidHom.comp_apply, tors _ fin0, map_one]
  · have e : (fun b => C.D.lim C.S fun m => princ (us m b)) = fun b => ArtinAllFields.Pat.UnitBasis.unitReciprocityHom C.S (u b) := funext lim_us
    rw [e]
    exact hb

end ArtinAllFieldsProofs.StageLimitDictionary
