import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.InertiaAtSmallPlaces

set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8E_8b
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGalois.Data (LieOverSamePlace Over)
open LocalCorrespondence (lf)
variable {B : Base} {D : Datum B} (A : F0 D)

lemma exists_residueCard_eq_prime_pow₄ {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {p : ℕ} [Fact p.Prime] (hp : (p : 𝓞 F) ∈ v.asIdeal)
    {P : Ideal Zb} (e : v.asIdeal = P.under (𝓞 F)) : ∃ m : ℕ, DworkFamily.St.qN F P = p ^ m := by
  rw [show DworkFamily.St.qN F P = Nat.card (𝓞 F ⧸ v.asIdeal) by rw [e]; rfl]
  haveI := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  haveI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  haveI : CharP (𝓞 F ⧸ v.asIdeal) p := by
    refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 F ⧸ v.asIdeal) p
  exact ⟨n, by rw [Nat.card_eq_fintype_card, hn]⟩

lemma deg_unit {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a)
    (x : (v.adicCompletionIntegers F)ˣ) : ∃ u : (lf v).W, LocalCorrespondence.LF.deg u = 0 ∧
      ((a (lf v) u : (lf v).Kˣ) : (lf v).K) = (x : v.adicCompletionIntegers F) := by
  let xu : (lf v).Kˣ := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom x
  obtain ⟨u, hu⟩ := (ha (lf v)).1 xu
  refine ⟨u, ?_, by rw [hu]; rfl⟩
  have hq : (1 : ℝ) < ((lf v).q : ℝ) := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isMaximal.ne_top (Ideal.absNorm_eq_one_iff.1 h)
    show (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ)
    exact_mod_cast (show 1 < Ideal.absNorm v.asIdeal by omega)
  have le : ∀ y : v.adicCompletionIntegers F, ‖((y : v.adicCompletion F) : (lf v).K)‖ ≤ 1 := fun y =>
    Valued.toNormedField.norm_le_one_iff.2 y.2
  have h1 : ‖(xu : (lf v).K)‖ = 1 := by
    refine le_antisymm (le x.1) ?_
    have hm : (xu : (lf v).K) * ((xu⁻¹ : (lf v).Kˣ) : (lf v).K) = 1 := Units.mul_inv xu
    have hb := congrArg norm hm
    rw [norm_mul, norm_one] at hb
    calc (1 : ℝ) = _ := hb.symm
      _ ≤ ‖(xu : (lf v).K)‖ * 1 := mul_le_mul_of_nonneg_left (le x.2) (norm_nonneg _)
      _ = _ := mul_one _
  have := (ha (lf v)).2.1 u
  rw [hu, h1] at this
  exact (zpow_eq_one_iff_right₀ (by linarith) hq.ne').1 this.symm

lemma exists_inertia_element_a_eq (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j) (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ) :
    ∃ (P : Ideal Zb) (g : AbsGaloisRat), P.IsMaximal ∧ LieOverSamePlace A.Gv P A.Pv ∧ g ∈ Ine P ⊓ Gal D.F ∧
      A.a g = Multiplicative.toAdd (j (QuotientGroup.mk (atv v x))) := by
  have key : ∀ v0, v0 ∈ D.P → ∃ w : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w v0 ∧
      (∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ ArtinGalois.Fam.Ind (B.jp.comp (algebraMap B.E Qb)) e) ∧ PlaceLiesAbove w D.vv := by
    intro v0 h0
    unfold Datum.P at h0
    rw [if_pos A.usesPlaceSet] at h0
    exact h0
  have hv := key v.1 v.2
  obtain ⟨w, ⟨P1, hP1, e1k, nearOneFilter₂⟩, -, ⟨P0, hP0, e0k, e0v⟩⟩ := hv
  obtain ⟨P', hP', es, hsm, -⟩ := A.small P0 ⟨hP0, e0v⟩
  have hPF : P'.under (𝓞 D.F) = v.1.asIdeal := by
    rw [← nearOneFilter₂]
    exact (samePl_mono le_sup_right (show LieOverSamePlace D.kF P' P1 from es.symm.trans (e0k.trans e1k.symm)))
  have hp := ArtinGaloisProofs.GroupRingAugmentation₂.P_p D v.2
  obtain ⟨hLLC, hloc⟩ := RegularReciprocity.LocalGlobal₂.locSan
  obtain ⟨ar, ε, r, hL⟩ := hLLC.2.2.1
  obtain ⟨-, ⟨i, hi⟩, -, -, hpl⟩ := hloc D.F v.1
  obtain ⟨σ, P, hSP, eP, hγ⟩ := hpl B.p i hi hp
  obtain ⟨u, hu0, hux⟩ := deg_unit hL.1 x
  obtain ⟨γ, ⟨hγl, hγi, hγd⟩, -⟩ := hγ u
  obtain ⟨m, hm⟩ := exists_residueCard_eq_prime_pow₄ hp eP
  have hd := hγd m 0 0 hm (by rw [hu0]; simp)
  set g0 := DworkFamily.St.res σ γ
  have hspec : ∀ z : Qb, σ (g0 z) = γ (σ z) := PadicHodge.res_spec σ γ
  have hI : g0 ∈ Ine P := fun z => by
    refine (hSP.1 _).2 ?_
    show ‖σ (g0 (z : Qb) - (z : Qb))‖ < 1
    have := hd (σ (z : Qb)) (LocalLiftingRing.B.norm_int σ z)
    rw [map_sub, hspec]
    simpa using this
  have hF : g0 ∈ Gal D.F := (Subgroup.mem_inf.1 hγl).2
  haveI : P.IsPrime := by
    constructor
    · intro h
      have := (hSP.1 1).1 (h ▸ Submodule.mem_top)
      simp at this
    · intro a b hab
      rw [hSP.1, hSP.1]
      have h := (hSP.1 _).1 hab
      by_contra hc
      simp only [not_or, not_lt] at hc
      have : (1 : ℝ) ≤ ‖σ ((a * b : Zb) : Qb)‖ := by
        push_cast
        rw [map_mul, norm_mul]
        nlinarith [hc.1, hc.2]
      linarith
  haveI := hP'.isPrime
  obtain ⟨τ, hτ, eτ⟩ := CharactersWithLocalConditions.trans_primes D.F P P' (eP.symm.trans hPF.symm)
  have hτi : ∀ a : D.F, τ⁻¹ (a : Qb) = a := fun a => CharactersWithLocalConditions.mem_Gal.1 (inv_mem (show τ ∈ Gal D.F from hτ)) _ a.2
  refine ⟨P', τ * g0 * τ⁻¹, hP', hsm, ⟨?_, (Gal D.F).mul_mem ((Gal D.F).mul_mem hτ hF) ((Gal D.F).inv_mem hτ)⟩, ?_⟩
  · intro z
    show (τ * g0 * τ⁻¹) • z - z ∈ P'
    rw [eτ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, ← mul_smul,
      show τ⁻¹ * (τ * g0 * τ⁻¹) = g0 * τ⁻¹ by group, mul_smul]
    exact hI (τ⁻¹ • z)
  · have hmem : ∀ z : Zb, z ∈ P' ↔ τ⁻¹ • z ∈ P := fun z => by
      rw [eτ, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have := hj.2 ar ε r hL v (i.comp ((τ⁻¹ : AbsGaloisRat) : Qb →+* Qb)) (σ.comp ((τ⁻¹ : AbsGaloisRat) : Qb →+* Qb)) P'
      (fun a => by show i (τ⁻¹ (a : Qb)) = _; rw [hτi]; exact hi a)
      ⟨fun z => (hmem z).trans (hSP.1 _), fun z => (hmem z).trans (hSP.2 _)⟩ hsm x u (τ * g0 * τ⁻¹)
      (fun z => by
        show i (τ⁻¹ (τ (g0 (τ⁻¹ z)))) = u.1.1 (i (τ⁻¹ z))
        rw [show τ⁻¹ (τ (g0 (τ⁻¹ z))) = g0 (τ⁻¹ z) from τ.symm_apply_apply _]
        exact hγi _)
      hux
    rw [this]
    rfl

lemma a_mul {g h : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) (hh : h ∈ Gal (D.kF ⊔ A.M)) :
    A.a (g * h) = A.a g + A.a h := A.isW.hom g hg h hh

lemma a_one : A.a 1 = 0 := by
  have h := a_mul A (one_mem _) (one_mem _)
  rw [one_mul] at h
  exact left_eq_add.1 h

lemma t_conj (x : Fin B.p) {g : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) : (A.t x)⁻¹ * g * A.t x ∈ Gal A.TildeCompositumField :=
  conj_mem_gal_Kt A (A.cos.1 x) hg

def Phi : Gal A.TildeCompositumField →* Multiplicative (Fin B.p → Fin A.dW → ℤ_[B.p]) where
  toFun g := Multiplicative.ofAdd fun x => A.xj x g
  map_one' := congrArg Multiplicative.ofAdd (funext fun x => by
    show A.a _ = 0
    rw [OneMemClass.coe_one, mul_one, inv_mul_cancel, a_one])
  map_mul' g h := congrArg Multiplicative.ofAdd (funext fun x => by
    show A.a _ = A.a _ + A.a _
    rw [← a_mul A (mem_gal_kF_sup_M_of_mem_gal_Kt A (t_conj A x g.2)) (mem_gal_kF_sup_M_of_mem_gal_Kt A (t_conj A x h.2)), Subgroup.coe_mul]
    congr 1
    group)

lemma image_big (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j) (hf : j.range.FiniteIndex) (K1 : Fld) [NumberField K1] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ y : Fin B.p → Fin A.dW → ℤ_[B.p],
      ∃ h ∈ Gal A.TildeCompositumField ⊓ Gal K1, ∀ x, A.xj x h = N • y x := by
  let S := (Phi A).range
  let ι : Fin B.p → (A.Wax →* Multiplicative (Fin B.p → Fin A.dW → ℤ_[B.p])) := fun x =>
    AddMonoidHom.toMultiplicative (AddMonoidHom.single (fun _ : Fin B.p => Fin A.dW → ℤ_[B.p]) x)
  have h1 : ∀ x w, ι x (j w) ∈ S := by
    intro x w
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective _ w
    haveI := ArtinGaloisProofs.GroupRingAugmentation₂.P_finite D
    haveI := Fintype.ofFinite D.P
    rw [← Finset.univ_prod_mulSingle f, map_prod, map_prod, map_prod]
    refine Subgroup.prod_mem _ fun v _ => ?_
    obtain ⟨P, g, hP, hs, hg, ha⟩ := exists_inertia_element_a_eq A j hj v (f v)
    have hK : g ∈ Gal A.TildeCompositumField := A.unr P hP hg
    have hK' : A.t x * g * (A.t x)⁻¹ ∈ Gal A.TildeCompositumField := by
      simpa using conj_mem_gal_Kt A (inv_mem (A.cos.1 x)) hK
    refine ⟨⟨_, hK'⟩, congrArg Multiplicative.ofAdd (funext fun k => ?_)⟩
    show A.xj k (A.t x * g * (A.t x)⁻¹) = Pi.single (M := fun _ : Fin B.p => Fin A.dW → ℤ_[B.p]) x (Multiplicative.toAdd (j (QuotientGroup.mk (atv v (f v))))) k
    by_cases hk : k = x
    · subst hk
      rw [Pi.single_eq_same, ← ha]
      show A.a _ = _
      congr 1
      group
    · rw [Pi.single_eq_of_ne hk]
      exact xj_conj_inertia_eq_zero_of_ne A hP hs hg hk
  haveI := hf
  haveI : Finite (AbsGaloisRat ⧸ Gal K1) := Subgroup.quotient_finite_of_isOpen _ (CharactersWithLocalConditions.isOpen_Gal K1)
  haveI : (Gal K1).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨j.range.index * (Gal K1).normalCore.index,
    mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun y => ?_⟩
  have h2 : ∀ x, ι x (Multiplicative.ofAdd (y x) ^ j.range.index) ∈ S := by
    intro x
    obtain ⟨w, hw⟩ := Subgroup.pow_index_mem j.range (Multiplicative.ofAdd (y x))
    rw [← hw]
    exact h1 x w
  obtain ⟨g, hg⟩ := Subgroup.prod_mem S (t := Finset.univ) fun x _ => h2 x
  refine ⟨((g ^ (Gal K1).normalCore.index : Gal A.TildeCompositumField) : AbsGaloisRat), ⟨(g ^ _).2, ?_⟩, fun x => ?_⟩
  · rw [Subgroup.coe_pow]
    exact Subgroup.normalCore_le _ (Subgroup.pow_index_mem _ _)
  · have e := congrArg Multiplicative.toAdd (map_pow (Phi A) g (Gal K1).normalCore.index)
    rw [toAdd_pow, hg, toAdd_prod] at e
    refine (congrFun e x).trans ?_
    rw [Pi.smul_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single x (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ x) h)]
    · show _ • Pi.single (M := fun _ : Fin B.p => Fin A.dW → ℤ_[B.p]) x (j.range.index • y x) x = _
      rw [Pi.single_eq_same, smul_smul, mul_comm]
    · show Pi.single (M := fun _ : Fin B.p => Fin A.dW → ℤ_[B.p]) k (j.range.index • y k) x = 0
      rw [Pi.single_eq_of_ne hk.symm]

lemma unit_free {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {p : ℕ} [Fact p.Prime] (hp : (p : 𝓞 F) ∈ v.asIdeal) :
    ∃ u : (v.adicCompletionIntegers F)ˣ, ∀ n, n ≠ 0 → u ^ n ≠ 1 := by
  have hv : Valued.v ((((1 + p : ℕ) : 𝓞 F) : F) : v.adicCompletion F) = 1 := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    refine le_antisymm (v.valuation_le_one _) (le_of_not_gt fun h => ?_)
    have := sub_mem ((v.valuation_lt_one_iff_mem _).1 h) hp
    refine v.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    simpa using this
  set x : v.adicCompletion F := ((((1 + p : ℕ) : 𝓞 F) : F) : v.adicCompletion F) with hxdef
  have h0 : x ≠ 0 := fun h => by simp [h] at hv
  refine ⟨⟨⟨x, hv.le⟩, ⟨x⁻¹, (show Valued.v x⁻¹ ≤ 1 by rw [map_inv₀, hv, inv_one])⟩,
    Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, fun n hn e => ?_⟩
  have e1 := congrArg (fun z : (v.adicCompletionIntegers F)ˣ => ((z : v.adicCompletionIntegers F) : v.adicCompletion F)) e
  have e2 : x ^ n = 1 := by simpa using e1
  have h3 : algebraMap F (v.adicCompletion F) (((1 + p) ^ n : ℕ) : F) = algebraMap F _ ((1 : ℕ) : F) := by
    rw [Nat.cast_one, map_one, Nat.cast_pow, map_pow]
    refine (congrArg (· ^ n) ?_).trans e2
    rw [hxdef, show (((1 + p : ℕ) : 𝓞 F) : F) = ((1 + p : ℕ) : F) from map_natCast (algebraMap (𝓞 F) F) _]
    rfl
  have h4 := Nat.cast_injective ((algebraMap F (v.adicCompletion F)).injective h3)
  have := Nat.one_lt_pow hn (show 1 < 1 + p by have := (Fact.out : p.Prime).pos; omega)
  omega

lemma under_ne (F : Fld) [NumberField F] : A.Pv.under (𝓞 F) ≠ ⊥ := fun h => by
  have : (B.p : 𝓞 F) ∈ A.Pv.under (𝓞 F) := by
    rw [Ideal.mem_comap, map_natCast]; exact (over_residuePrime_of_lies A.hPv).2
  rw [h, Ideal.mem_bot] at this
  exact B.fp.out.ne_zero (Nat.cast_eq_zero.1 this)

include A in
lemma mem_P_of {v : RamanujanSelberg.Pl D.F} (w : RamanujanSelberg.Pl D.kF) (h : PlaceLiesAbove w v) (e : RamanujanSelberg.Pl B.E) (he : PlaceLiesAbove w e)
    (hI : ArtinGalois.Fam.Ind (B.jp.comp (algebraMap B.E Qb)) e) (hw : PlaceLiesAbove w D.vv) : v ∈ D.P := by
  unfold Datum.P
  rw [if_pos A.usesPlaceSet]
  exact ⟨w, h, ⟨e, he, hI⟩, hw⟩

include A in
lemma P_nonempty : ∃ v, v ∈ D.P := by
  obtain ⟨P0, -, -, hI⟩ := TotallyRealModularity.GoodModelTransport.ind_ex B.jp
  have hvp := A.vp A.Pv P0 A.hPv hI
  haveI : A.Pv.IsPrime := A.hPv.1.isPrime
  haveI : FiniteDimensional ℚ D.kF := IntermediateField.finiteDimensional_sup B.E D.F
  haveI : NumberField D.kF := ⟨⟩
  refine ⟨⟨A.Pv.under (𝓞 D.F), Ideal.IsPrime.under _ _, under_ne A _⟩, mem_P_of A
    ⟨A.Pv.under (𝓞 D.kF), Ideal.IsPrime.under _ _, under_ne A _⟩ ⟨A.Pv, A.hPv.1, rfl, rfl⟩
    ⟨A.Pv.under (𝓞 B.E), Ideal.IsPrime.under _ _, under_ne A _⟩ ⟨A.Pv, A.hPv.1, rfl, rfl⟩ (fun x => ?_)
    ⟨A.Pv, A.hPv.1, rfl, A.hPv.2⟩⟩
  refine (SetLike.ext_iff.1 hvp x).trans ?_
  exact (hI _)

lemma isOfFinOrder_of_single_unit {v : D.P} {u : (v.1.adicCompletionIntegers D.F)ˣ} (h : IsOfFinOrder (atv v u)) : IsOfFinOrder u := by
  obtain ⟨n, hn0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn0, ?_⟩
  have h2 := congrFun hpow v
  rw [Pi.pow_apply, atv, Pi.mulSingle_eq_same] at h2
  exact h2

set_option maxHeartbeats 400000 in
lemma nonempty_fin_weightRank_of_injective (j : WeightGroup D →* A.Wax) (hj : Function.Injective j) : Nonempty (Fin A.dW) := by
  by_contra hn
  haveI : IsEmpty (Fin A.dW) := not_nonempty_iff.1 hn
  obtain ⟨v, hv⟩ := P_nonempty A
  obtain ⟨u, hu⟩ := unit_free (p := B.p) (v := v) (ArtinGaloisProofs.GroupRingAugmentation₂.P_p D hv)
  have hs : ∀ a b : A.Wax, a = b := fun a b => Multiplicative.toAdd.injective (funext isEmptyElim)
  generalize hv0 : (⟨v, hv⟩ : D.P) = v0
  cases hv0
  have hmem : atv (⟨v, hv⟩ : D.P) u ∈ CommGroup.torsion _ :=
    (QuotientGroup.eq_one_iff _).1 (hj (hs (j (QuotientGroup.mk (atv (⟨v, hv⟩ : D.P) u))) (j 1)))
  obtain ⟨n, hn0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_single_unit (v := ⟨v, hv⟩) (u := u) hmem)
  exact hu n hn0.ne' hpow

end ArtinGaloisProofs.F8E_8b
