import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical Pointwise
namespace ThetaMeasures.EfAuto.CharacteristicZeroChains.Shrink
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule

theorem lift_comm {A I : Type} [CommRing A] {C C' : ArtinAllFields.OperatorCalculus.Cx A} (a : C ⟶ C') (t : I → End C) (t' : I → End C')
    (h : ∀ i, t i ≫ a = a ≫ t' i) (T : FreeAlgebra A I) :
    FreeAlgebra.lift A t T ≫ a = a ≫ FreeAlgebra.lift A t' T := by
  refine FreeAlgebra.induction A I (fun r => ?_) (fun i => ?_) (fun x y hx hy => ?_) (fun x y hx hy => ?_) T
  · simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, End.one_def]
    erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  · simpa using h i
  · simp only [map_mul, End.mul_def, Category.assoc, hx]
    rw [← Category.assoc, hy, Category.assoc]
  · rw [map_add, map_add]
    erw [Preadditive.add_comp, Preadditive.comp_add, hx, hy]

theorem absent_of_retract {A 𝕋 K : Type} [Field A] [CharZero A] [Zero K] {C C' : ArtinAllFields.OperatorCalculus.Cx A}
    (a : C ⟶ C') (b : C' ⟶ C) (n : ℕ) (hn : n ≠ 0) (hab : a ≫ b = n • 𝟙 C)
    (act : 𝕋 → End C) (act' : 𝕋 → End C') (ha : ∀ T, act T ≫ a = a ≫ act' T) (θ : 𝕋 → K)
    (h : Absent C' act' θ) : Absent C act θ := by
  intro k
  obtain ⟨T, hT, h0⟩ := h k
  refine ⟨T, hT, ?_⟩
  have e : n • (act T : C ⟶ C) = a ≫ act' T ≫ b := by
    rw [← reassoc_of% (ha T), hab, Preadditive.comp_nsmul, Category.comp_id]
  have h1 : n • HomologicalComplex.homologyMap (act T) k = 0 := by
    have := (HomologicalComplex.homologyFunctor (ModuleCat.{0} A) (ComplexShape.up ℤ) k).map_nsmul
      (f := (act T : C ⟶ C)) (n := n)
    simp only [HomologicalComplex.homologyFunctor_map] at this
    rw [e, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, h0, Limits.zero_comp,
      Limits.comp_zero] at this
    exact this.symm
  have h2 : (n : A) • HomologicalComplex.homologyMap (act T) k = 0 := (Nat.cast_smul_eq_nsmul A n _).trans h1
  have hn' : (n : A) ≠ 0 := Nat.cast_ne_zero.2 hn
  calc HomologicalComplex.homologyMap (act T) k
      = (n : A)⁻¹ • ((n : A) • HomologicalComplex.homologyMap (act T) k) := by
        rw [smul_smul, inv_mul_cancel₀ hn', one_smul]
    _ = 0 := by rw [h2, smul_zero]

section groups
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem isCompactOpenSubgroupAt_inf_cong {T : Set (ArtinAllFields.Cx.Pl K)} {J : Subgroup (ArtinAllFields.Cx.GA K N)} (hJ : Sh.IsCompactOpenSubgroupAt T J) :
    Sh.IsCompactOpenSubgroupAt T (J ⊓ ArtinAllFields.Cx.cong p K N) where
  compact := by
    rw [Subgroup.coe_inf]
    exact hJ.compact.inter_right (Subgroup.isClosed_of_isOpen _ (ArtinAllFields.Cx.isLv_congruence_group (p := p) (K := K) (N := N)).isOpen)
  isOpen := by
    rw [Subgroup.coe_inf, Set.preimage_inter]
    exact hJ.isOpen.inter ((ArtinAllFields.Cx.isLv_congruence_group (p := p) (K := K) (N := N)).isOpen.preimage (ArtinAllFields.Cx.Lc.continuous_part T))
  at_ j hj := hJ.at_ j hj.1

theorem finite_quot {J : Subgroup (ArtinAllFields.Cx.GA K N)} (hc : IsCompact (J : Set (ArtinAllFields.Cx.GA K N))) :
    Finite (J ⧸ (J ⊓ ArtinAllFields.Cx.cong p K N).subgroupOf J) := by
  haveI : CompactSpace J := isCompact_iff_compactSpace.mp hc
  refine Subgroup.quotient_finite_of_isOpen _ ?_
  have e : (((J ⊓ ArtinAllFields.Cx.cong p K N).subgroupOf J : Subgroup J) : Set J) =
      Subtype.val ⁻¹' (ArtinAllFields.Cx.cong p K N : Set (ArtinAllFields.Cx.GA K N)) := by
    ext x; simp [Subgroup.mem_subgroupOf, x.2]
  rw [e]
  exact (ArtinAllFields.Cx.isLv_congruence_group (p := p) (K := K) (N := N)).isOpen.preimage continuous_subtype_val
end groups

section rep
variable {R G : Type} [CommRing R] [Group G] {J J' : Subgroup G} (h : J' ≤ J)

abbrev restrictToSubgroupRep₂ (W : Rep.{0} R J) : Rep.{0} R J' := Rep.of (W.ρ.comp (Subgroup.inclusion h))

def semiRes {R' : Type} [CommRing R'] {φ : R →+* R'} {V : Rep.{0} R J} {V' : Rep.{0} R' J} (w : Sh.Semi φ V V') :
    Sh.Semi φ (restrictToSubgroupRep₂ h V) (restrictToSubgroupRep₂ h V') :=
  ⟨w.f, fun g v => w.eqv (Subgroup.inclusion h g) v⟩
end rep

theorem algAt_res {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K) (ι : PadicAlgCl p ≃+* ℂ) {N : ℕ}
    {J J' : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) N)} (h : J' ≤ J) {W : Rep.{0} ℂ J} (hW : AlgAt 𝔫 ι J W) :
    AlgAt 𝔫 ι J' (restrictToSubgroupRep₂ h W) := by
  obtain ⟨fin, m, d, k, σ, bs, P, hc, hP⟩ := hW
  exact ⟨fin, m, d, k, σ, bs, P, hc, fun j a c => hP (Subgroup.inclusion h j) a c⟩

section cind
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R]
  (T : Set (ArtinAllFields.Cx.Pl K)) {J J' : Subgroup (ArtinAllFields.Cx.GA K N)} (h : J' ≤ J)

abbrev cB (J : Subgroup (ArtinAllFields.Cx.GA K N)) (R : Type) [CommRing R] : Set (ArtinAllFields.Cx.GA K N × J × R) :=
  {b | ArtinAllFields.Cx.part T b.1 = b.2.1 ∧ b.2.2 = 1}

variable {T}

theorem mem_incl (hJ : Sh.IsCompactOpenSubgroupAt T J) (W : Rep.{0} R J) {f : ArtinAllFields.Cx.GA K N → W}
    (hf : f ∈ Sh.indSub (cB T J R) W) : f ∈ Sh.indSub (cB T J' R) (restrictToSubgroupRep₂ h W) := by
  obtain ⟨a, c, C, k, e⟩ := hf
  refine ⟨fun b hb g => a (b.1, Subgroup.inclusion h b.2.1, b.2.2) hb g, c, C * (J : Set (ArtinAllFields.Cx.GA K N))⁻¹,
    k.mul hJ.compact.inv, fun g hg => e g fun b hb hC => hg (b.1 * (b.2.1 : ArtinAllFields.Cx.GA K N)⁻¹, 1, 1) ⟨?_, rfl⟩ ?_⟩
  · rw [map_mul, map_inv, hb.1, hJ.at_ _ b.2.1.2, mul_inv_cancel]; rfl
  · rw [← mul_assoc]; exact Set.mul_mem_mul hC (Set.inv_mem_inv.2 b.2.1.2)

theorem mem_tr (hJ : Sh.IsCompactOpenSubgroupAt T J) [Fintype (J ⧸ J'.subgroupOf J)] (W : Rep.{0} R J) {f : ArtinAllFields.Cx.GA K N → W}
    (hf : f ∈ Sh.indSub (cB T J' R) (restrictToSubgroupRep₂ h W)) :
    (fun g => ∑ q : J ⧸ J'.subgroupOf J, W.ρ q.out (f (g * (q.out : ArtinAllFields.Cx.GA K N)))) ∈ Sh.indSub (cB T J R) W := by
  obtain ⟨a, c, C, k, e⟩ := hf
  refine ⟨fun b hb g => ?_, c.mono fun x hx g => by simp only [mul_assoc, hx], C, k,
    fun g hg => Finset.sum_eq_zero fun q _ => ?_⟩
  · rw [hb.2, one_smul, map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm b.2.1 : Equiv.Perm (J ⧸ J'.subgroupOf J)) _ _ fun q => ?_
    simp only [MulAction.toPerm_apply]
    have hq : (QuotientGroup.mk (b.2.1 * q.out) : J ⧸ J'.subgroupOf J) = b.2.1 • q := by
      nth_rewrite 2 [← QuotientGroup.out_eq' q]; rfl
    have hr : ((b.2.1 • q).out)⁻¹ * (b.2.1 * q.out) ∈ J'.subgroupOf J :=
      QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', hq])
    have key := a (((b.2.1 • q).out : ArtinAllFields.Cx.GA K N)⁻¹ * b.1 * (q.out : ArtinAllFields.Cx.GA K N),
      ⟨(((b.2.1 • q).out)⁻¹ * (b.2.1 * q.out) : J), Subgroup.mem_subgroupOf.1 hr⟩, 1) ⟨?_, rfl⟩
      (g * ((b.2.1 • q).out : ArtinAllFields.Cx.GA K N))
    · have eg : g * ((b.2.1 • q).out : ArtinAllFields.Cx.GA K N) * (((b.2.1 • q).out : ArtinAllFields.Cx.GA K N)⁻¹ * b.1 *
          (q.out : ArtinAllFields.Cx.GA K N)) = g * b.1 * (q.out : ArtinAllFields.Cx.GA K N) := by group
      rw [eg, one_smul] at key
      rw [← key]
      show W.ρ b.2.1 (W.ρ q.out _) = W.ρ (b.2.1 • q).out (W.ρ (((b.2.1 • q).out)⁻¹ * (b.2.1 * q.out)) _)
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    · rw [map_mul, map_mul, map_inv, hb.1, hJ.at_ _ (b.2.1 • q).out.2, hJ.at_ _ q.out.2]
      simp [mul_assoc]
  · rw [e _ fun b' hb' hC => hg ((q.out : ArtinAllFields.Cx.GA K N) * b'.1, q.out * Subgroup.inclusion h b'.2.1, 1)
      ⟨by rw [map_mul, hb'.1, hJ.at_ _ q.out.2]; rfl, rfl⟩ (by rwa [← mul_assoc])]
    exact map_zero _

variable (T)

def inclHom (hJ : Sh.IsCompactOpenSubgroupAt T J) (W : Rep.{0} R J) : (Sh.compactInductionFunctor R T J).obj W ⟶ (Sh.compactInductionFunctor R T J').obj (restrictToSubgroupRep₂ h W) :=
  Rep.ofHom ⟨{ toFun := fun f => ⟨f.1, mem_incl h hJ W f.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    fun _ => LinearMap.ext fun _ => rfl⟩

def trF (J' : Subgroup (ArtinAllFields.Cx.GA K N)) [Fintype (J ⧸ J'.subgroupOf J)] (W : Rep.{0} R J) (f : ArtinAllFields.Cx.GA K N → W) :
    ArtinAllFields.Cx.GA K N → W :=
  fun g => ∑ q : J ⧸ J'.subgroupOf J, W.ρ q.out (f (g * (q.out : ArtinAllFields.Cx.GA K N)))

theorem transfer_add₂ [Fintype (J ⧸ J'.subgroupOf J)] (W : Rep.{0} R J) (f f' : ArtinAllFields.Cx.GA K N → W) :
    trF J' W (f + f') = trF J' W f + trF J' W f' := by
  funext g; simp [trF, Finset.sum_add_distrib]

theorem transfer_smul₂ [Fintype (J ⧸ J'.subgroupOf J)] (W : Rep.{0} R J) (r : R) (f : ArtinAllFields.Cx.GA K N → W) :
    trF J' W (r • f) = r • trF J' W f := by
  funext g; simp [trF, Finset.smul_sum]

theorem transfer_left_translate [Fintype (J ⧸ J'.subgroupOf J)] (W : Rep.{0} R J) (x : ArtinAllFields.Cx.GA K N) (f : ArtinAllFields.Cx.GA K N → W) :
    trF J' W (fun g => f (x⁻¹ * g)) = fun g => trF J' W f (x⁻¹ * g) := by
  funext g; simp [trF, mul_assoc]

def trL (hJ : Sh.IsCompactOpenSubgroupAt T J) [Fintype (J ⧸ J'.subgroupOf J)] (W : Rep.{0} R J) :
    Sh.indSub (cB T J' R) (restrictToSubgroupRep₂ h W) →ₗ[R] Sh.indSub (cB T J R) W where
  toFun f := ⟨trF J' W f.1, mem_tr h hJ W f.2⟩
  map_add' f f' := Subtype.ext (transfer_add₂ W f.1 f'.1)
  map_smul' r f := Subtype.ext (transfer_smul₂ W r f.1)

def trHom (hJ : Sh.IsCompactOpenSubgroupAt T J) [Fintype (J ⧸ J'.subgroupOf J)] (W : Rep.{0} R J) :
    (Sh.compactInductionFunctor R T J').obj (restrictToSubgroupRep₂ h W) ⟶ (Sh.compactInductionFunctor R T J).obj W :=
  Rep.ofHom ⟨trL T h hJ W, fun x => LinearMap.ext fun f => Subtype.ext (transfer_left_translate W x f.1)⟩

theorem incl_tr (hJ : Sh.IsCompactOpenSubgroupAt T J) [Fintype (J ⧸ J'.subgroupOf J)] (W : Rep.{0} R J) :
    inclHom T h hJ W ≫ trHom T h hJ W = Fintype.card (J ⧸ J'.subgroupOf J) • 𝟙 _ := by
  apply Rep.hom_ext
  ext f : 2
  apply Subtype.ext
  funext g
  obtain ⟨a, -, -⟩ := f.2
  have e1 : ∀ q : J ⧸ J'.subgroupOf J, W.ρ q.out (f.1 (g * (q.out : ArtinAllFields.Cx.GA K N))) = f.1 g := fun q => by
    simpa using a ((q.out : ArtinAllFields.Cx.GA K N), q.out, 1) ⟨hJ.at_ _ q.out.2, rfl⟩ g
  simp [inclHom, trHom, trL, trF, e1, Rep.nsmul_hom, Rep.hom_id]
  rfl
end cind

theorem piMap_nsmul {I : Type} {A : I → Type} [∀ i, CommRing (A i)] (Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (A i)) (n : ℕ) :
    ArtinAllFields.OperatorCalculus.piMap (fun i => n • 𝟙 (Y i)) = n • 𝟙 (ArtinAllFields.OperatorCalculus.pi Y) := by
  refine HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
  simp [ArtinAllFields.OperatorCalculus.piMap, ArtinAllFields.OperatorCalculus.piMod, HomologicalComplex.nsmul_f_apply, ModuleCat.hom_nsmul]
  rfl

section tower
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K)

theorem patch_map_nsmul {K A H : Type} [Group H] [Field K] [NumberField K] [CommRing A] {N : ℕ}
    {R : ℕ → Type} [∀ j, CommRing (R j)] (X : ArtinAllFields.Cx.Side p K) (Sv : ℕ → Set (ArtinAllFields.Cx.Pl K)) (x : Sh.StageRingProduct R →+* A)
    (𝔅 : ∀ i : ArtinAllFields.Pat.StageIndex₂, Set (ArtinAllFields.Cx.GA K N × H × R i.1)) (𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos K))
    (Tw : ∀ i : ArtinAllFields.Pat.StageIndex₂, Sh.RepCochainComplex (R i.1) H) (n : ℕ) :
    (Sh.patch X Sv x 𝔅 𝒜).map (fun i => n • 𝟙 (Tw i) : Tw ⟶ Tw) = n • 𝟙 ((Sh.patch X Sv x 𝔅 𝒜).obj Tw) := by
  have e : ((Functor.pi fun i : ArtinAllFields.Pat.StageIndex₂ => Sh.tot (Sh.chains X (Sv i.2) (𝔅 i) (𝒜 i.2))).map
      (fun i => n • 𝟙 (Tw i) : Tw ⟶ Tw)) = fun i => n • 𝟙 _ :=
    funext fun i => by
      change (Sh.tot (Sh.chains X (Sv i.2) (𝔅 i) (𝒜 i.2))).map (n • 𝟙 (Tw i)) = n • 𝟙 _
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
      rfl
  unfold Sh.patch
  rw [Functor.comp_map, e]
  change (ArtinAllFields.OperatorCalculus.tens x).cx.map (ArtinAllFields.OperatorCalculus.piMap fun i => n • 𝟙 _) = _
  rw [piMap_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

theorem wildPatchedComplex_map_nsmul {R : ℕ → Type} [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* PadicAlgCl p)
    (Tw : Sh.Tower D.N 𝔫.K R) (n : ℕ) :
    (wildPatchedComplex 𝔫 x).map (fun i => n • 𝟙 (Tw i) : Tw ⟶ Tw) = n • 𝟙 ((wildPatchedComplex 𝔫 x).obj Tw) :=
  patch_map_nsmul _ _ x _ _ Tw n

theorem heckeW_comm (S : D.K.Lev) {R : ℕ → Type} [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* PadicAlgCl p)
    {Tw Tw' : Sh.Tower D.N 𝔫.K R} (a : Tw ⟶ Tw') (k : FixedTameHeckeIndex S) :
    heckeW 𝔫 S x Tw k ≫ (wildPatchedComplex 𝔫 x).map a = (wildPatchedComplex 𝔫 x).map a ≫ heckeW 𝔫 S x Tw' k :=
  ((Sh.patchOp _ _ x _ ⊥ _).naturality a).symm
end tower

end ThetaMeasures.EfAuto.CharacteristicZeroChains.Shrink

namespace ThetaMeasures.EfAuto.CharacteristicZeroChains
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule ThetaMeasures.EfAuto.CharacteristicZeroChains.Shrink

set_option maxHeartbeats 1000000 in
theorem s2Shrink_holds : ThetaMeasures.EfAuto.CharacteristicZeroChains.S2Shrink := by
  intro p _ D 𝔫 S E B b xP ι ρ _ hC J hJ W₀ hfree hfin Wc wc hbc halg Ws ws hbcs
  have hle : J ⊓ ArtinAllFields.Cx.cong p (UnderlyingNumberField 𝔫) D.N ≤ J := inf_le_left
  have hCO : Sh.IsCompactOpenSubgroupAt (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) (J ⊓ ArtinAllFields.Cx.cong p (UnderlyingNumberField 𝔫) D.N) := isCompactOpenSubgroupAt_inf_cong hJ
  haveI : Finite (J ⧸ (J ⊓ ArtinAllFields.Cx.cong p (UnderlyingNumberField 𝔫) D.N).subgroupOf J) := finite_quot hJ.compact
  letI : Fintype (J ⧸ (J ⊓ ArtinAllFields.Cx.cong p (UnderlyingNumberField 𝔫) D.N).subgroupOf J) := Fintype.ofFinite _
  have hA := hC _ hCO inf_le_right (restrictToSubgroupRep₂ hle W₀) hfree hfin (restrictToSubgroupRep₂ hle Wc) (semiRes hle wc) hbc
    (algAt_res 𝔫 ι hle halg) (fun j => restrictToSubgroupRep₂ hle (Ws j)) (fun j => semiRes hle (ws j)) hbcs
  let a : LatTw 𝔫 B J Ws ⟶ LatTw 𝔫 B _ (fun j => restrictToSubgroupRep₂ hle (Ws j)) := fun i => Sh.one.map (inclHom _ hle hJ (Ws i.1))
  let c : LatTw 𝔫 B _ (fun j => restrictToSubgroupRep₂ hle (Ws j)) ⟶ LatTw 𝔫 B J Ws := fun i => Sh.one.map (trHom _ hle hJ (Ws i.1))
  have hac : a ≫ c = (fun i => Fintype.card (J ⧸ (J ⊓ ArtinAllFields.Cx.cong p (UnderlyingNumberField 𝔫) D.N).subgroupOf J) • 𝟙 _ :
      LatTw 𝔫 B J Ws ⟶ LatTw 𝔫 B J Ws) := by
    funext i
    change Sh.one.map (inclHom _ hle hJ (Ws i.1)) ≫ Sh.one.map (trHom _ hle hJ (Ws i.1)) = _
    rw [← Functor.map_comp, incl_tr, Functor.map_nsmul]
    exact congrArg (Fintype.card _ • ·) (Sh.one.map_id _)
  refine absent_of_retract ((wildPatchedComplex 𝔫 xP).map a) ((wildPatchedComplex 𝔫 xP).map c)
    (Fintype.card (J ⧸ (J ⊓ ArtinAllFields.Cx.cong p (UnderlyingNumberField 𝔫) D.N).subgroupOf J)) Fintype.card_ne_zero ?_ _ _
    (lift_comm _ _ _ fun k => heckeW_comm 𝔫 S xP a k) _ hA
  rw [← Functor.map_comp, hac, wildPatchedComplex_map_nsmul]

end ThetaMeasures.EfAuto.CharacteristicZeroChains
