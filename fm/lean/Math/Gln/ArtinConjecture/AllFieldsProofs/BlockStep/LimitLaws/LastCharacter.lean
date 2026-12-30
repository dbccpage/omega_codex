import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.StageCharacters
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.LimitClasses
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.DiscLetters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageLimitDictionary
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.EF ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.Cx (part princ IsClassFn IsChar)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]
open IsLocalRing

section Psi
variable (C : Ctx F W) {𝔯 : Rings p W} (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S)

def lastCharSection : C.S.LevelClassGroup →* StageRingProduct 𝔯.R := (Units.coeHom (StageRingProduct 𝔯.R)).comp ((y.δ (.last n)).comp C.S.sec.toMonoidHom)

theorem lastCharSection_apply (c : C.S.LevelClassGroup) : lastCharSection C y c = ((y.δ (.last n) (C.S.sec c) : (StageRingProduct 𝔯.R)ˣ) : StageRingProduct 𝔯.R) := rfl

variable {C y}

theorem lastCharSection_mem (ok : y.Ok) (c : C.S.LevelClassGroup) (i : StageIndex₂) :
    (letI := (𝔯.st i.1).isLocal; lastCharSection C y c i - 1 ∈ maximalIdeal (𝔯.R i.1)) := by
  let _ := (𝔯.st i.1).isLocal
  exact (mem_maximalIdeal _).2 (mem_nonunits_iff.2 ((ok.small i).δ (.last n) (C.S.sec c)))

theorem lastCharSection_pow (ok : y.Ok) (i : StageIndex₂) : ∃ N : ℕ, ∀ c, lastCharSection C y c i ^ p ^ N = 1 := by
  let _ := (𝔯.st i.1).isLocal
  obtain ⟨N, hN⟩ := @ArtinAllFieldsProofs.ClassFunctionLimit.LcChi.exists_max_pow_eq_bot p (𝔯.R i.1) _ (𝔯.st i.1)
  refine ⟨N, fun c => ?_⟩
  have e := Ideal.pow_le_pow_right (Nat.le_succ N) (ArtinAllFieldsProofs.ClassFunctionLimit.LcChi.pow_sub_one_mem (Fact.out : p.Prime)
    (@ArtinAllFieldsProofs.ClassFunctionLimit.LcChi.p_mem_max p (𝔯.R i.1) _ (𝔯.st i.1)) (lastCharSection_mem ok c i) N)
  rw [show maximalIdeal (𝔯.R i.1) ^ N = ⊥ from hN, Ideal.mem_bot, sub_eq_zero] at e
  exact e

theorem tor_le_ker_lastCharSection (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) : tor C.S ≤ (lastCharSection C y).ker := by
  have : IsTopologicalGroup C.S.LevelClassGroup := ArtinSoluble.IsFiniteZpModule.isTopologicalGroup (p := p)
  let K : StageIndex₂ → Subgroup C.S.LevelClassGroup := fun i => ((Pi.evalMonoidHom (fun i : StageIndex₂ => 𝔯.R i.1) i).comp (lastCharSection C y)).ker
  have op : ∀ i, IsOpen (K i : Set C.S.LevelClassGroup) := fun i => by
    obtain ⟨N, hN⟩ := lastCharSection_pow ok i
    refine Subgroup.isOpen_mono (H₁ := (powMonoidHom (p ^ N) : C.S.LevelClassGroup →* C.S.LevelClassGroup).range) ?_ (ArtinSoluble.IsFiniteZpModule.isOpen_range_pow C.S.LevelClassGroup N)
    rintro _ ⟨c, rfl⟩
    simp [K, MonoidHom.mem_ker, hN]
  have cl : IsClosed ((lastCharSection C y).ker : Set C.S.LevelClassGroup) := by
    have : ((lastCharSection C y).ker : Set C.S.LevelClassGroup) = ⋂ i, (K i : Set C.S.LevelClassGroup) := by
      ext c; simp [K, MonoidHom.mem_ker, funext_iff]
    rw [this]; exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (op i)
  refine Subgroup.topologicalClosure_minimal _ (fun c hc => ?_) cl
  have h : IsOfFinOrder (C.S.sec c) := MonoidHom.isOfFinOrder C.S.sec.toMonoidHom ((CommGroup.mem_torsion c).1 hc)
  rw [MonoidHom.mem_ker, lastCharSection_apply, tors _ h, Units.val_one]

def lastCharSectionLift (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) : ClassGroupModTorsion C.S →* StageRingProduct 𝔯.R :=
  QuotientGroup.lift (tor C.S) (lastCharSection C y) (tor_le_ker_lastCharSection ok tors)

theorem lastCharSectionLift_mk (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) (c : C.S.LevelClassGroup) :
    lastCharSectionLift ok tors (ClassGroupModTorsion.mk C.S c) = lastCharSection C y c := rfl

theorem lastCharSectionLift_small (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) (g : ClassGroupModTorsion C.S) (i : StageIndex₂) :
    ¬ IsUnit (lastCharSectionLift ok tors g i - 1) := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective g
  exact (ok.small i).δ (.last n) (C.S.sec c)

theorem lastCharSectionLift_chi (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) (g : F.G) :
    (lastChr (y.map 𝔯.x) g : 𝔯.Λ) = 𝔯.x (lastCharSectionLift ok tors (toG C.S g)) := rfl

end Psi

section Chi
open ArtinAllFields _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.ClassFunctionLimit.LcChi
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable (C : Ctx F W) {𝔯 : Rings p W} {T : F.Lev}

theorem exists_lastCharacter_eventually_pow_eq_one (ψ : ClassGroupModTorsion T →* StageRingProduct 𝔯.R) (small : ∀ g i, ¬ IsUnit (ψ g i - 1)) {χ : F.G →* 𝔯.Λˣ}
    (hχ : ∀ g, χ g = 𝔯.x (ψ (toG T g))) :
    ∃ χ' : ∀ i : StageIndex₂, (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ, (∀ i, IsClassFn (C.D.lev T i.2) (χ' i)) ∧
      C.D.Approx 𝔯.x (fun g => (χ (ClassGroupModTorsion.mk T g).out : 𝔯.Λ)) (fun i a => (χ' i a : 𝔯.R i.1)) ∧
      C.D.Approx 𝔯.x (derivativeLetter T χ 1 ∘ ClassGroupModTorsion.mk T) (fun i a => (χ' i a⁻¹ : 𝔯.R i.1)) ∧
      (∀ (j : ℕ) (a : ℕ → (Af C.D.K)ˣ), ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ),
        (χ' (j, m) (a m) : 𝔯.R j) = ψ (ClassGroupModTorsion.mk T (C.D.limCl T a)) (j, m)) ∧
      (∀ j, ∃ N : ℕ, ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), χ' (j, m) ^ p ^ N = 1) := by
  classical
  have hp : p.Prime := Fact.out
  have : ∀ j, IsLocalRing (𝔯.R j) := fun j => (𝔯.st j).isLocal
  have mem (g : ClassGroupModTorsion T) (i : StageIndex₂) : ψ g i - 1 ∈ maximalIdeal (𝔯.R i.1) := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 (small g i))
  have powk (g : ClassGroupModTorsion T) (i : StageIndex₂) (k : ℕ) : ψ g i ^ p ^ k - 1 ∈ maximalIdeal (𝔯.R i.1) ^ (k + 1) :=
    pow_sub_one_mem hp (@p_mem_max p (𝔯.R i.1) _ (𝔯.st i.1)) (mem g i) k
  let φ : ∀ j : ℕ, ClassGroupModTorsion T →* (ℕ → 𝔯.R j) := fun j => MonoidHom.pi fun m => (Pi.evalMonoidHom (fun i : StageIndex₂ => 𝔯.R i.1) (j, m)).comp ψ
  have hpow (j : ℕ) : ∃ N : ℕ, ∀ g, (φ j).toHomUnits g ^ p ^ N = 1 := by
    obtain ⟨N, hN⟩ := @exists_max_pow_eq_bot p (𝔯.R j) _ (𝔯.st j)
    exact ⟨N, fun g => Units.ext (funext fun m => by
      have e : ψ g (j, m) ^ p ^ N - 1 ∈ maximalIdeal (𝔯.R j) ^ N := Ideal.pow_le_pow_right (Nat.le_succ N) (powk g (j, m) N)
      rw [show maximalIdeal (𝔯.R j) ^ N = ⊥ from hN, Ideal.mem_bot, sub_eq_zero] at e
      simpa [φ] using e)⟩
  have hloc (j : ℕ) : IsLocallyConstant ((φ j).toHomUnits.comp (ClassGroupModTorsion.mk T).toMonoidHom) := by
    obtain ⟨N, hN⟩ := hpow j
    exact (isLocallyConstant_of_pow (p := p) _ N hN).comp_continuous (ClassGroupModTorsion.mk T).continuous
  choose χs hcls hlim using fun j => Num.exists_chrCl C.D T (hloc j)
  let χ' : ∀ i : StageIndex₂, (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ := fun i => (Units.map (Pi.evalMonoidHom (fun _ : ℕ => 𝔯.R i.1) i.2)).comp (χs i.1 i.2)
  have cl : ∀ i, IsClassFn (C.D.lev T i.2) (χ' i) := fun i => classFn_comp (hcls i.1 i.2) (Units.map (Pi.evalMonoidHom (fun _ : ℕ => 𝔯.R i.1) i.2))
  have ap1 : C.D.Approx 𝔯.x (fun g => (χ (ClassGroupModTorsion.mk T g).out : 𝔯.Λ)) (fun i a => (χ' i a : 𝔯.R i.1)) := by
    refine ⟨fun i => classFn_comp (cl i) Units.val, fun a => ?_⟩
    let c : ℕ → T.LevelClassGroup := fun j => C.D.limCl T fun m => a (j, m)
    let L : T.LevelClassGroup := Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) c
    show 𝔯.x (fun i => (χ' i (a i) : 𝔯.R i.1)) = (χ (ClassGroupModTorsion.mk T L).out : 𝔯.Λ)
    have st1 : 𝔯.x (fun i => (χ' i (a i) : 𝔯.R i.1)) = 𝔯.x (fun i => ψ (ClassGroupModTorsion.mk T (c i.1)) i) := by
      rw [← sub_eq_zero, ← map_sub]
      refine factorsThroughGerm_of_isLim 𝔯.lim _ (Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun j => (hlim j fun m => a (j, m)).mono fun m e => ?_))
      rw [Pi.sub_apply, sub_eq_zero]
      show ((χs j m (a (j, m)) : (ℕ → 𝔯.R j)) m) = _
      rw [e]; rfl
    have st2 : (χ (ClassGroupModTorsion.mk T L).out : 𝔯.Λ) = 𝔯.x (ψ (ClassGroupModTorsion.mk T L)) := by
      rw [hχ]; congr 2; exact Function.surjInv_eq (toG_surjective T) _
    rw [st1, st2]
    obtain ⟨c0, -, hc0⟩ := isCompact_univ.ultrafilter_le_nhds (ArtinSoluble.NatHyperfilter.map c) (by simp)
    have tc : Filter.Tendsto c (ArtinSoluble.NatHyperfilter : Filter ℕ) (nhds L) :=
      tendsto_nhds_limUnder ⟨c0, by rw [Filter.Tendsto, ← Ultrafilter.coe_map]; exact hc0⟩
    have te : Filter.Tendsto (fun j => ClassGroupModTorsion.mk T (c j) * (ClassGroupModTorsion.mk T L)⁻¹) (ArtinSoluble.NatHyperfilter : Filter ℕ) (nhds 1) := by
      simpa using (((ClassGroupModTorsion.mk T).continuous.tendsto L).comp tc).mul_const (ClassGroupModTorsion.mk T L)⁻¹
    refine eq_of_max (fun j => 𝔯.st j) 𝔯.lim fun k => ?_
    have hk : ∀ᶠ j in (ArtinSoluble.NatHyperfilter : Filter ℕ), ClassGroupModTorsion.mk T (c j) * (ClassGroupModTorsion.mk T L)⁻¹ ∈ (((powMonoidHom (p ^ k)).range : Subgroup (ClassGroupModTorsion T)) : Set (ClassGroupModTorsion T)) :=
      te.eventually_mem ((IsFiniteZpModule.isOpen_range_pow (ClassGroupModTorsion T) k).mem_nhds ⟨1, by simp⟩)
    refine Pat.eventually_stageUltrafilter_iff.2 (hk.mono fun j hj => .of_forall fun m => ?_)
    obtain ⟨y, hy⟩ := hj
    have hmk : ClassGroupModTorsion.mk T (c j) = y ^ p ^ k * ClassGroupModTorsion.mk T L := by
      rw [powMonoidHom_apply] at hy; rw [hy]; simp
    show ψ (ClassGroupModTorsion.mk T (c j)) (j, m) - ψ (ClassGroupModTorsion.mk T L) (j, m) ∈ maximalIdeal (𝔯.R j) ^ k
    rw [hmk, map_mul, Pi.mul_apply, map_pow, Pi.pow_apply]
    have : ψ y (j, m) ^ p ^ k * ψ (ClassGroupModTorsion.mk T L) (j, m) - ψ (ClassGroupModTorsion.mk T L) (j, m) =
        ψ (ClassGroupModTorsion.mk T L) (j, m) * (ψ y (j, m) ^ p ^ k - 1) := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_succ k) (powk y (j, m) k))
  have spec : ∀ (j : ℕ) (a : ℕ → (Af C.D.K)ˣ), ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ),
      (χ' (j, m) (a m) : 𝔯.R j) = ψ (ClassGroupModTorsion.mk T (C.D.limCl T a)) (j, m) := fun j a =>
    (hlim j a).mono fun m e => by
      show ((χs j m (a m) : (ℕ → 𝔯.R j)) m) = _
      rw [e]; rfl
  have ord : ∀ j, ∃ N : ℕ, ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), χ' (j, m) ^ p ^ N = 1 := fun j => by
    obtain ⟨N, hN⟩ := hpow j
    refine ⟨N, ?_⟩
    have k := Pat.los (𝒰 := (ArtinSoluble.NatHyperfilter : Filter ℕ)) (X := fun _ => (Af C.D.K)ˣ) (P := fun m z => χs j m z ^ p ^ N = 1) fun a =>
      (hlim j a).mono fun m e => by rw [e]; exact hN _
    filter_upwards [k] with m h
    refine MonoidHom.ext fun z => ?_
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    show Units.map _ (χs j m z) ^ p ^ N = 1
    rw [← map_pow, h z, map_one]
  refine ⟨χ', cl, ap1, ⟨fun i => ?_, fun a => ?_⟩, spec, ord⟩
  · have e : (fun z => (χ' i z⁻¹ : 𝔯.R i.1)) = fun z => (((χ' i z)⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1) :=
      funext fun z => by rw [map_inv]
    rw [e]; exact classFn_comp (cl i) fun u : (𝔯.R i.1)ˣ => ((u⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1)
  · have : Fact (1 < p) := ⟨hp.one_lt⟩
    have e1 := ap1.lim a
    simp only [Function.comp_apply, derivativeLetter, Pi.one_apply, ZMod.val_one, Nat.cast_one, one_mul, MonoidHom.inv_apply] at e1 ⊢
    symm
    apply Units.inv_eq_of_mul_eq_one_right
    rw [← e1, ← map_mul]
    convert 𝔯.x.map_one using 2
    funext i
    simp [map_inv]

end Chi

section UBasis
open ArtinAllFields.Cx (IsSUnit)

theorem exists_last_delta_pow_prime_pow_eq_one {C : Ctx F W} {𝔯 : Rings p W} {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) (i : StageIndex₂) :
    ∃ N : ℕ, ∀ h, (y.at_ i).δ (.last n) h ^ p ^ N = 1 := by
  let _ := (𝔯.st i.1).isLocal
  obtain ⟨N, hN⟩ := @ArtinAllFieldsProofs.ClassFunctionLimit.LcChi.exists_max_pow_eq_bot p (𝔯.R i.1) _ (𝔯.st i.1)
  refine ⟨N, fun h => Units.ext ?_⟩
  have m : (((y.at_ i).δ (.last n) h : (𝔯.R i.1)ˣ) : 𝔯.R i.1) - 1 ∈ maximalIdeal (𝔯.R i.1) :=
    (mem_maximalIdeal _).2 (mem_nonunits_iff.2 ((ok.small i).δ (.last n) h))
  have e := Ideal.pow_le_pow_right (Nat.le_succ N) (ArtinAllFieldsProofs.ClassFunctionLimit.LcChi.pow_sub_one_mem (Fact.out : p.Prime)
    (@ArtinAllFieldsProofs.ClassFunctionLimit.LcChi.p_mem_max p (𝔯.R i.1) _ (𝔯.st i.1)) m N)
  rw [show maximalIdeal (𝔯.R i.1) ^ N = ⊥ from hN, Ideal.mem_bot, sub_eq_zero] at e
  rw [Units.val_pow_eq_pow_val, e, Units.val_one]

theorem character_sub_one_mem_of_unitBasis {S : F.Lev} {r : ℕ} {b : Fin (r + 1) → S.H} (hb : S.IsUBasis b) {R : Type} [CommRing R] (I : Ideal R)
    (δ' : S.H →* Rˣ) (N : ℕ) (hN : ∀ h, δ' h ^ p ^ N = 1) (tors : ∀ h, IsOfFinOrder h → δ' h = 1)
    (hs : ∀ k : Fin r, ((δ' (b k.succ) : Rˣ) : R) - 1 ∈ I) {u : S.H} (hu : u ∈ S.U) : ((δ' u : Rˣ) : R) - 1 ∈ I := by
  obtain ⟨e, e0, es⟩ := hb
  have hp : p.Prime := Fact.out
  obtain ⟨kq, -, hkq⟩ := F.q_spec
  have : NeZero F.q := ⟨by rw [hkq]; exact pow_ne_zero _ hp.ne_zero⟩
  rw [← Ideal.Quotient.eq, map_one]
  let Q : S.H →* (R ⧸ I)ˣ := (Units.map (Ideal.Quotient.mk I).toMonoidHom).comp δ'
  let G : (ZMod F.q × (Fin r → ℤ_[p])) →+ Additive (R ⧸ I)ˣ :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (Q (e (Multiplicative.ofAdd x) : S.H))) fun x y => by
      simp only [ofAdd_add, map_mul, Subgroup.coe_mul, ofMul_mul]
  have hG : ∀ x, G x = Additive.ofMul (Q (e (Multiplicative.ofAdd x) : S.H)) := fun _ => rfl
  have hQ : ∀ h, ((Q h : (R ⧸ I)ˣ) : R ⧸ I) = Ideal.Quotient.mk I ((δ' h : Rˣ) : R) := fun _ => rfl
  have hQN : ∀ h, Q h ^ p ^ N = 1 := fun h => by
    show (Units.map (Ideal.Quotient.mk I).toMonoidHom (δ' h)) ^ p ^ N = 1
    rw [← map_pow, hN, map_one]
  have pN : ∀ x, p ^ N • G x = 0 := fun x => by
    rw [hG, ← ofMul_pow, hQN, ofMul_one]
  have g0 : G ((1 : ZMod F.q), (0 : Fin r → ℤ_[p])) = 0 := by
    have fo : IsOfFinOrder ((e (Multiplicative.ofAdd ((1 : ZMod F.q), (0 : Fin r → ℤ_[p]))) : S.U) : S.H) := by
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨F.q, Nat.pos_of_ne_zero (NeZero.ne _), ?_⟩
      rw [← Subgroup.coe_pow, ← map_pow, ← ofAdd_nsmul, Prod.smul_mk, nsmul_eq_mul, mul_one, ZMod.natCast_self, smul_zero]
      simp
    rw [hG, show Q _ = 1 from Units.ext (by rw [hQ, tors _ fo, Units.val_one, map_one, Units.val_one]), ofMul_one]
  have gs : ∀ k : Fin r, G ((0 : ZMod F.q), Pi.single k (1 : ℤ_[p])) = 0 := fun k => by
    rw [hG, show Q _ = 1 from Units.ext (by rw [hQ, ← es k, Ideal.Quotient.eq.2 (hs k), map_one, Units.val_one]), ofMul_one]
  set x := Multiplicative.toAdd (e.symm ⟨u, hu⟩) with hx
  have hux : u = (e (Multiplicative.ofAdd x) : S.H) := by simp [x]
  let nn : Fin r → ℕ := fun k => (PadicInt.toZModPow N (x.2 k)).val
  have hw : ∀ k, ∃ w : ℤ_[p], x.2 k = (nn k : ℤ_[p]) + p ^ N * w := fun k => by
    have : x.2 k - (nn k : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ N} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨w, by rw [mul_comm, hw]; ring⟩
  choose w hw using hw
  have dec : x = x.1.val • ((1 : ZMod F.q), (0 : Fin r → ℤ_[p])) + ∑ k, nn k • ((0 : ZMod F.q), Pi.single k (1 : ℤ_[p])) +
      p ^ N • ((0 : ZMod F.q), w) := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, hw j]
  have : G x = 0 := by
    rw [dec]
    simp only [map_add, map_sum, map_nsmul, g0, gs, pN, smul_zero, Finset.sum_const_zero, add_zero]
  have hq : Q u = 1 := by
    rw [hux]
    have := congrArg Additive.toMul this
    simpa [hG] using this
  rw [← hQ, hq, Units.val_one]

end UBasis

section Cong
open ArtinAllFields.Cx (IsSUnit)
variable {C : Ctx F W} {𝔯 : Rings p W} {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S}

theorem lim_part_eq_lim (a : ℕ → (ArtinSoluble.Z.K.Af C.D.K)ˣ) :
    C.D.lim C.S (fun m => part (C.D.lev C.S m) (a m)) = C.D.lim C.S a := by
  rw [FixedFieldPlaces.lim_part]
  convert ArtinAllFields.Fld.Lev.part_univ C.S (C.D.lim C.S a)
  exact Set.eq_univ_of_forall fun v => .of_forall fun m => ⟨v, v.2, rfl⟩

theorem delta_sub_mem_stageCongruenceIdeal (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) {a : C.S.H} (D : StageUnitBasis C y a)
    (χ' : ∀ i : StageIndex₂, (ArtinSoluble.Z.K.Af C.D.K)ˣ →* (𝔯.R i.1)ˣ)
    (spec : ∀ (j : ℕ) (b : ℕ → (ArtinSoluble.Z.K.Af C.D.K)ˣ), ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ),
      (χ' (j, m) (b m) : 𝔯.R j) = lastCharSectionLift ok tors (ClassGroupModTorsion.mk C.S (C.D.limCl C.S b)) (j, m))
    (art_sec : ∀ c, C.S.art (C.S.sec c) = c)
    (sunit : ∀ m (z : (ArtinSoluble.Z.K.Af C.D.K)ˣ), IsSUnit (C.D.lev C.S m) (part (C.D.lev C.S m) z)) :
    ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), ∀ z, ((C.D.stageCharacter₂ y i (.last n) (part (C.D.lev C.S i.2) z) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) -
      ((χ' i (part (C.D.lev C.S i.2) z) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) ∈ stageCongruenceIdeal C y D.us i := by
  refine ArtinAllFields.Pat.los (𝒰 := (StageUltrafilter₃ : Filter StageIndex₂)) (X := fun _ => (ArtinSoluble.Z.K.Af C.D.K)ˣ) fun z => ?_
  let az : StageIndex₂ → (ArtinSoluble.Z.K.Af C.D.K)ˣ := fun i => part (C.D.lev C.S i.2) (z i)
  let ag : Fin D.r → StageIndex₂ → (ArtinSoluble.Z.K.Af C.D.K)ˣ := fun k i => part (C.D.lev C.S i.2) (princ (D.us i.2 k.succ))
  have h1 := FixedFieldPlaces.eventually_isChr_and_chrs_eq_delta_lim C.D ok az
  have h2 := Filter.eventually_all.2 fun k => FixedFieldPlaces.eventually_isChr_and_chrs_eq_delta_lim C.D ok (ag k)
  have h3 : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), (χ' i (az i) : 𝔯.R i.1) =
      lastCharSectionLift ok tors (ClassGroupModTorsion.mk C.S (C.D.limCl C.S fun m => az (i.1, m))) i :=
    ArtinAllFields.Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun j => spec j fun m => az (j, m))
  filter_upwards [h1, h2, h3] with i e1 e2 e3
  obtain ⟨N, hN⟩ := exists_last_delta_pow_prime_pow_eq_one ok i
  set h := C.D.lim C.S (fun m => az (i.1, m)) with hh
  have hl : C.D.limCl C.S (fun m => az (i.1, m)) = C.S.art h :=
    (ArtinAllFields.EF.Sh.Num.isLimCl C.D C.S).unram _ (.of_forall fun m => sunit m _)
  have hu : C.S.sec (C.S.art h) * h⁻¹ ∈ C.S.U := by
    show C.S.art (C.S.sec (C.S.art h) * h⁻¹) = 1
    rw [map_mul, map_inv, art_sec, mul_inv_cancel]
  have hm := character_sub_one_mem_of_unitBasis D.limitIsUnitBasis (stageCongruenceIdeal C y D.us i) ((y.at_ i).δ (.last n)) N hN
    (fun g hg => by show Units.map _ (y.δ (.last n) g) = 1; rw [tors g hg, map_one]) (fun k => ?_) hu
  · have e4 : lastCharSectionLift ok tors (ClassGroupModTorsion.mk C.S (C.D.limCl C.S fun m => az (i.1, m))) i =
        (((y.at_ i).δ (.last n) (C.S.sec (C.S.art h) * h⁻¹) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) *
          (((y.at_ i).δ (.last n) h : (𝔯.R i.1)ˣ) : 𝔯.R i.1) := by
      rw [lastCharSectionLift_mk, lastCharSection_apply, hl, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]; rfl
    show ((C.D.stageCharacter₂ y i (.last n) (az i) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) - ((χ' i (az i) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) ∈ _
    rw [(e1 (.last n)).2, e3, e4]
    have : (((y.at_ i).δ (.last n) h : (𝔯.R i.1)ˣ) : 𝔯.R i.1) -
        (((y.at_ i).δ (.last n) (C.S.sec (C.S.art h) * h⁻¹) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) *
          (((y.at_ i).δ (.last n) h : (𝔯.R i.1)ˣ) : 𝔯.R i.1) =
        -((((y.at_ i).δ (.last n) (C.S.sec (C.S.art h) * h⁻¹) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) - 1) *
          (((y.at_ i).δ (.last n) h : (𝔯.R i.1)ˣ) : 𝔯.R i.1) := by ring
    rw [this]
    exact Ideal.mul_mem_right _ _ ((Ideal.neg_mem_iff _).2 hm)
  · have e := (e2 k (.last n)).2
    have g : stageIdealGenerators C y (fun i => D.us i.2) i (some k) ∈ stageCongruenceIdeal C y D.us i := Ideal.subset_span ⟨some k, rfl⟩
    have : stageIdealGenerators C y (fun i => D.us i.2) i (some k) =
        (((y.at_ i).δ (.last n) (C.D.lim C.S fun m => princ (D.us m k.succ)) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) - 1 := by
      show ((C.D.stageCharacter₂ y i (.last n) (ag k i) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) - 1 = _
      rw [e]
      exact congrArg (fun t => ((((y.at_ i).δ (.last n)) t : (𝔯.R i.1)ˣ) : 𝔯.R i.1) - 1) (lim_part_eq_lim _)
    rw [← this]; exact g

end Cong

section Mdl
variable {C : Ctx F W} {𝔯 : Rings p W} {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S}

theorem isClassFn_mono {K : Type} [Field K] [NumberField K] {S T : Set (ArtinAllFields.Cx.Pl K)} {Y : Type} {la : (ArtinSoluble.Z.K.Af K)ˣ → Y}
    (h : IsClassFn S la) (le : S ⊆ T) : IsClassFn T la where
  smooth := h.smooth
  princ := h.princ
  unram x u hu := by
    have hu' : ArtinAllFields.Cx.IsSUnit S (part Tᶜ u) := (FixedFieldPlaces.sunit_iff _).2 fun v hv => by
      rw [FixedFieldPlaces.lg_part_eq_ite]; split_ifs with h1
      · exact (FixedFieldPlaces.sunit_iff _).1 hu v h1
      · rfl
    have k := h.unram x (part Tᶜ u) hu'
    rwa [ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 le)] at k

theorem lower_limCl₂ (D : Sh.Num F) {S T : F.Lev} (_hS : S.Ample) (le : S ≤ T) (a : ℕ → (ArtinSoluble.Z.K.Af D.K)ˣ) :
    ArtinAllFields.Fld.Lev.lower le (D.limCl T a) = D.limCl S a := by
  rw [Num.limCl_eq, Num.limCl_eq]; exact lower_recCl₂ le _

theorem stageCharacters_of_modulus_le (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) (χS : ∀ i : StageIndex₂, (ArtinSoluble.Z.K.Af C.D.K)ˣ →* (𝔯.R i.1)ˣ)
    (cls : ∀ i, IsClassFn (C.D.lev C.S i.2) (χS i))
    (app : C.D.Approx 𝔯.x (fun g => ((lastChr (y.map 𝔯.x) (ClassGroupModTorsion.mk C.S g).out : 𝔯.Λˣ) : 𝔯.Λ))
      (fun i z => ((χS i z : (𝔯.R i.1)ˣ) : 𝔯.R i.1)))
    (T : F.Lev) (m : IsDeepModulus C.S T) :
    IsLetter (fun g : ClassGroupModTorsion T => ((lastChr (y.map 𝔯.x) g.out : 𝔯.Λˣ) : 𝔯.Λ)) ∧
    C.D.Approx 𝔯.x (fun g : T.LevelClassGroup => ((lastChr (y.map 𝔯.x) (ClassGroupModTorsion.mk T g).out : 𝔯.Λˣ) : 𝔯.Λ))
      (fun i z => ((χS i z : (𝔯.R i.1)ˣ) : 𝔯.R i.1)) := by
  have le : C.S ≤ T := m.toDeepLE.le
  refine ⟨Dv.letter_chr (lastChr_sub_one_not_isUnit_and_eq_one ok tors le),
    ⟨fun i => isClassFn_mono (ArtinAllFieldsProofs.ClassFunctionLimit.LcChi.classFn_comp (cls i) Units.val) (C.D.lev_mono C.S le i.2), fun a => ?_⟩⟩
  obtain ⟨π, hπ⟩ := exists_lower le
  have hπ' : ∀ c : T.LevelClassGroup, π (ClassGroupModTorsion.mk T c) = ClassGroupModTorsion.mk C.S (ArtinAllFields.Fld.Lev.lower le c) := fun c => by
    obtain ⟨g, rfl⟩ := ArtinSoluble.toCl_surjective F.G T.set c
    exact (hπ g).trans (congrArg (ClassGroupModTorsion.mk C.S) (ArtinAllFields.Fld.Lev.Sd.lower_toCl le g).symm)
  set c : ℕ → T.LevelClassGroup := fun j => C.D.limCl T fun m => a (j, m) with hc
  set L : T.LevelClassGroup := Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) c with hL
  obtain ⟨c0, -, hc0⟩ := isCompact_univ.ultrafilter_le_nhds (ArtinSoluble.NatHyperfilter.map c) (by simp)
  have tc : Filter.Tendsto c (ArtinSoluble.NatHyperfilter : Filter ℕ) (nhds L) :=
    tendsto_nhds_limUnder ⟨c0, by rw [Filter.Tendsto, ← Ultrafilter.coe_map]; exact hc0⟩
  have eS : (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl C.S fun m => a (j, m)) = ArtinAllFields.Fld.Lev.lower le L := by
    have e : (fun j => C.D.limCl C.S fun m => a (j, m)) = (ArtinAllFields.Fld.Lev.lower le) ∘ c :=
      funext fun j => (lower_limCl₂ C.D (ArtinAllFields.Fld.Lev.Full.ample C.large.toFull) le _).symm
    rw [e]
    exact (((ArtinAllFields.Fld.Lev.lower le).continuous.tendsto L).comp tc).limUnder_eq
  refine (app.lim a).trans ?_
  rw [eS, lastCharSectionLift_chi ok tors, lastCharSectionLift_chi ok tors]
  have o1 : toG C.S (ClassGroupModTorsion.mk C.S (ArtinAllFields.Fld.Lev.lower le L)).out = ClassGroupModTorsion.mk C.S (ArtinAllFields.Fld.Lev.lower le L) :=
    Function.surjInv_eq (toG_surjective C.S) _
  have o2 : toG C.S (ClassGroupModTorsion.mk T L).out = ClassGroupModTorsion.mk C.S (ArtinAllFields.Fld.Lev.lower le L) := by
    rw [← hπ, show toG T (ClassGroupModTorsion.mk T L).out = ClassGroupModTorsion.mk T L from Function.surjInv_eq (toG_surjective T) _, hπ']
  rw [o1, o2]

end Mdl

end ArtinAllFieldsProofs.StageLimitDictionary
