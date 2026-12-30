import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.RestrictedSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.OpenImageStatement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}


section Char

variable (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)

def openImageBinomialProduct (a : padicRationalSpace p S.h) : S.PS :=
  subst (openImageBasisSubOne O Y) (MvPowerSeries.map S.ι
    (∏ j : Fin (d + 1 + e), onePlusXPadicPow p j (latticeCoord a (Fin.cast O.hh.symm j))))

theorem subst_one_of_hasSubst {a : Fin (d + 1 + e) → S.PS} (ha : HasSubst a) :
    subst a (1 : MvPowerSeries (Fin (d + 1 + e)) Cp) = 1 := by
  rw [← coe_substAlgHom ha, map_one]

theorem norm_coord_le_one_of_mem_lat_zero {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) : ∀ i, ‖a i‖ ≤ 1 :=
  fun i => by simpa using ha i

theorem openImageBinomialProduct_add {a b : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (hb : b ∈ S.lat 0) :
    openImageBinomialProduct O Y (a + b) = openImageBinomialProduct O Y a * openImageBinomialProduct O Y b := by
  unfold openImageBinomialProduct
  rw [← subst_mul (hasSubst_openImageBasisSubOne O Y), ← map_mul, ← Finset.prod_mul_distrib]
  congr 3
  funext j
  rw [latticeCoord_add₂ (norm_coord_le_one_of_mem_lat_zero ha) (norm_coord_le_one_of_mem_lat_zero hb), padicBinomialPow_add]

theorem openImageBinomialProduct_zero : openImageBinomialProduct O Y 0 = 1 := by
  unfold openImageBinomialProduct
  simp only [latticeCoord_zero, padicBinomialPow_zero, Finset.prod_const_one, map_one]
  exact subst_one_of_hasSubst (hasSubst_openImageBasisSubOne O Y)

theorem openImageBinomialProduct_single (i : Fin S.h) :
    openImageBinomialProduct O Y (Pi.single i 1) = Y.ua (Pi.single i 1) := by
  unfold openImageBinomialProduct
  have hprod : (∏ j : Fin (d + 1 + e), onePlusXPadicPow p j
      (latticeCoord (Pi.single i 1 : padicRationalSpace p S.h) (Fin.cast O.hh.symm j))) = 1 + X (Fin.cast O.hh i) := by
    rw [Finset.prod_eq_single (Fin.cast O.hh i)]
    · rw [latticeCoord_single, if_pos (show Fin.cast O.hh.symm (Fin.cast O.hh i) = i from Fin.ext rfl), padicBinomialPow_one]
    · intro j _ hji
      rw [latticeCoord_single, if_neg, padicBinomialPow_zero]
      intro hc
      exact hji (Fin.ext (by simpa [Fin.ext_iff] using hc))
    · intro hi; exact absurd (Finset.mem_univ _) hi
  rw [hprod, map_add, map_one, map_X, ← coe_substAlgHom (hasSubst_openImageBasisSubOne O Y), map_add, map_one,
    coe_substAlgHom, subst_X (hasSubst_openImageBasisSubOne O Y)]
  unfold openImageBasisSubOne
  have : (Fin.cast O.hh.symm (Fin.cast O.hh i)) = i := Fin.ext rfl
  rw [this]
  ring

include O in
theorem norm_iota_padicInt_le_one (x : ℤ_[p]) : ‖S.ι x‖ ≤ 1 := by
  rw [O.ι_eq, O.io_norm, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  exact x.2

theorem openImageBinomialProduct_int (a : padicRationalSpace p S.h) : openImageBinomialProduct O Y a ∈ S.integralPowerSeries := by
  intro I
  unfold openImageBinomialProduct
  refine norm_coeff_subst_le_one (openImageBasisSubOne_const O Y) (openImageBasisSubOne_int O Y) (fun J => ?_) I
  rw [coeff_map]
  exact norm_iota_padicInt_le_one O _

theorem openImageBinomialProduct_const (a : padicRationalSpace p S.h) : constantCoeff (openImageBinomialProduct O Y a) = 1 := by
  unfold openImageBinomialProduct
  set F := MvPowerSeries.map S.ι
    (∏ j : Fin (d + 1 + e), onePlusXPadicPow p j (latticeCoord a (Fin.cast O.hh.symm j))) with hF
  have hF1 : constantCoeff (F - 1) = 0 := by
    rw [map_sub, hF, constantCoeff_map, constantCoeff_prod_padicBinomialPow, map_one, map_one, sub_self]
  have h0 := constantCoeff_subst_eq_zero (hasSubst_openImageBasisSubOne O Y) (openImageBasisSubOne_const O Y) hF1
  rw [subst_sub (hasSubst_openImageBasisSubOne O Y), subst_one_of_hasSubst (hasSubst_openImageBasisSubOne O Y), map_sub, map_one,
    sub_eq_zero] at h0
  exact h0

theorem map_nsmul_eq_pow_of_mem_lat (Φ : padicRationalSpace p S.h → S.PS) (hΦ0 : Φ 0 = 1)
    (hΦ : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, Φ (a + b) = Φ a * Φ b) {a : padicRationalSpace p S.h}
    (ha : a ∈ S.lat 0) (m : ℕ) : Φ (m • a) = Φ a ^ m := by
  induction m with
  | zero => rw [zero_smul, hΦ0, pow_zero]
  | succ m ih =>
    rw [succ_nsmul, hΦ _ (AddSubgroup.nsmul_mem _ ha m) _ ha, ih, pow_succ]

theorem map_sum_eq_prod_of_mem_lat (Φ : padicRationalSpace p S.h → S.PS) (hΦ0 : Φ 0 = 1)
    (hΦ : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, Φ (a + b) = Φ a * Φ b) {ι : Type*} (s : Finset ι)
    (v : ι → padicRationalSpace p S.h) (hv : ∀ i, v i ∈ S.lat 0) :
    Φ (∑ i ∈ s, v i) = ∏ i ∈ s, Φ (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, hΦ0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      hΦ _ (hv i) _ (AddSubgroup.sum_mem _ fun j _ => hv j), ih]

theorem pi_single_one_mem_lat_zero₂ (i : Fin S.h) : (Pi.single i 1 : padicRationalSpace p S.h) ∈ S.lat 0 := by
  intro k
  rcases eq_or_ne k i with rfl | hk
  · simp
  · simp [hk]

theorem ua_eq_openImageBinomialProduct {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) : Y.ua a = openImageBinomialProduct O Y a := by
  classical
  set G := openImageBinomialProduct O Y with hGdef
  have hG0 : G 0 = 1 := openImageBinomialProduct_zero O Y
  have hGa : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, G (a + b) = G a * G b :=
    fun a ha b hb => openImageBinomialProduct_add O Y ha hb
  have hGneg : ∀ a ∈ S.lat 0, G a * G (-a) = 1 := fun a ha => by
    rw [← hGa a ha (-a) (neg_mem ha), add_neg_cancel, hG0]
  set Q : padicRationalSpace p S.h → S.PS := fun a => Y.ua a * G (-a) with hQ
  have hQ0 : Q 0 = 1 := by simp only [hQ, neg_zero, Y.unit_zero₂, hG0, mul_one]
  have hQa : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, Q (a + b) = Q a * Q b := by
    intro a ha b hb
    simp only [hQ]
    rw [Y.unit_add₂ a ha b hb, neg_add, hGa _ (neg_mem ha) _ (neg_mem hb)]
    ring
  have hQs : ∀ i : Fin S.h, Q (Pi.single i 1) = 1 := fun i => by
    simp only [hQ]
    rw [← openImageBinomialProduct_single O Y i, hGneg _ (pi_single_one_mem_lat_zero₂ i)]
  have hQmem : ∀ b ∈ S.lat 0, Q b ∈ S.integralPowerSeries := fun b hb =>
    S.integralPowerSeries.mul_mem (Y.unit_integral b hb) (openImageBinomialProduct_int O Y _)
  have hQconst : ∀ b ∈ S.lat 0, constantCoeff (Q b) = 1 := fun b hb => by
    simp only [hQ]
    rw [map_mul, Y.unit_constantCoeff b hb, openImageBinomialProduct_const, mul_one]
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hQ1 : Q a = 1 := by
    refine eq_one_of_forall_integral_pow_prime_pow hp1 S.norm_p (Q a) fun k => ?_
    have ha' : ∀ i, ‖a i‖ ≤ 1 := fun i => by simpa using ha i
    set x : Fin S.h → ℤ_[p] := fun i => ⟨a i, ha' i⟩ with hx
    set n : Fin S.h → ℕ := fun i => (PadicInt.toZModPow k (x i)).val with hn
    have hdiv : ∀ i, ∃ y : ℤ_[p], x i - (n i : ℤ_[p]) = (p : ℤ_[p]) ^ k * y := by
      intro i
      have hker : x i - (n i : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, hn, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
      obtain ⟨y, hy⟩ := hker
      exact ⟨y, hy⟩
    choose y hy using hdiv
    set b : padicRationalSpace p S.h := fun i => (y i : ℚ_[p]) with hb
    have hbm : b ∈ S.lat 0 := fun i => by
      simp only [hb, pow_zero]
      exact (y i).2
    set nv : padicRationalSpace p S.h := ∑ i, n i • (Pi.single i 1 : padicRationalSpace p S.h) with hnv
    have hnvm : nv ∈ S.lat 0 :=
      AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ (pi_single_one_mem_lat_zero₂ i) _
    have hpb : (p ^ k) • b ∈ S.lat 0 := AddSubgroup.nsmul_mem _ hbm _
    have hnvj : ∀ j, nv j = (n j : ℚ_[p]) := fun j => by
      simp [hnv, Finset.sum_apply, Pi.single_apply]
    have hpbj : ∀ j, ((p ^ k) • b) j = (p : ℚ_[p]) ^ k * (y j : ℚ_[p]) := fun j => by
      simp [hb, nsmul_eq_mul]
    have hdec : a = nv + (p ^ k) • b := by
      funext j
      have hyj := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (hy j)
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at hyj
      have hxj : ((x j : ℤ_[p]) : ℚ_[p]) = a j := rfl
      rw [hxj] at hyj
      rw [Pi.add_apply, hnvj, hpbj]
      linear_combination hyj
    refine ⟨Q b - 1, ?_, ?_, ?_⟩
    · rw [map_sub, hQconst b hbm, map_one, sub_self]
    · intro I
      exact S.integralPowerSeries.sub_mem (hQmem b hbm) S.integralPowerSeries.one_mem I
    · rw [add_sub_cancel, hdec, hQa _ hnvm _ hpb, map_nsmul_eq_pow_of_mem_lat Q hQ0 hQa hbm,
        hnv, map_sum_eq_prod_of_mem_lat Q hQ0 hQa _ _
          (fun i => AddSubgroup.nsmul_mem _ (pi_single_one_mem_lat_zero₂ i) _)]
      rw [Finset.prod_eq_one fun i _ => by
        rw [map_nsmul_eq_pow_of_mem_lat Q hQ0 hQa (pi_single_one_mem_lat_zero₂ i), hQs i, one_pow], one_mul]
  have : Y.ua a = Q a * G a := by
    simp only [hQ]
    rw [mul_assoc, mul_comm (G (-a)), hGneg a ha, mul_one]
  rw [this, hQ1, one_mul]

end Char

section Act

variable (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)

theorem smul_coeff_eq_map_toRingHom (σ : G) (F : S.PS) :
    (fun I => σ • coeff I F : S.PS) = MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) F := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_map]
  rfl

theorem X_mem_integralPowerSeries (i : Fin S.g) : (X i : S.PS) ∈ S.integralPowerSeries := by
  intro I
  rw [coeff_X]
  split_ifs <;> simp

theorem hasSubst_leaf_act_X (σ : G) : HasSubst (fun i : Fin S.g => Y.act σ (X i)) :=
  hasSubst_of_constantCoeff_zero fun i => by
    show constantCoeff (Y.act σ ((⟨X i, X_mem_integralPowerSeries i⟩ : S.integralPowerSeries) : S.PS)) = 0
    rw [Y.act_int]
    exact L.actR_X σ _ (constantCoeff_X i)

theorem leaf_act_eq_subst_map (σ : G) (F : S.PS) :
    Y.act σ F = subst (fun i => Y.act σ (X i))
      (MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) F) := by
  rw [Y.act_subst, smul_coeff_eq_map_toRingHom]

theorem leaf_act_one (σ : G) : Y.act σ 1 = 1 := by
  rw [leaf_act_eq_subst_map Y σ 1, map_one, ← coe_substAlgHom (hasSubst_leaf_act_X Y σ), map_one]

theorem leaf_act_sub (σ : G) (F F' : S.PS) : Y.act σ (F - F') = Y.act σ F - Y.act σ F' := by
  rw [leaf_act_eq_subst_map Y σ (F - F'), leaf_act_eq_subst_map Y σ F, leaf_act_eq_subst_map Y σ F', map_sub,
    subst_sub (hasSubst_leaf_act_X Y σ)]

theorem leaf_act_subst_openImageBasisSubOne (σ : G) (F : MvPowerSeries (Fin (d + 1 + e)) Cp) :
    Y.act σ (subst (openImageBasisSubOne O Y) F) =
      subst (fun i => Y.act σ (openImageBasisSubOne O Y i))
        (MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) F) := by
  rw [leaf_act_eq_subst_map Y σ, map_subst (hasSubst_openImageBasisSubOne O Y),
    subst_comp_subst_apply ((hasSubst_openImageBasisSubOne O Y).map _) (hasSubst_leaf_act_X Y σ)]
  congr 1
  funext i
  rw [leaf_act_eq_subst_map Y σ (openImageBasisSubOne O Y i)]

theorem pi_single_cast_eq_comp_cast (i : Fin (d + 1 + e)) :
    (Pi.single (Fin.cast O.hh.symm i) 1 : padicRationalSpace p S.h) =
      (Pi.single i 1 : padicRationalSpace p (d + 1 + e)) ∘ Fin.cast O.hh := by
  funext m
  simp only [Function.comp_apply, Pi.single_apply]
  exact if_congr (by simp [Fin.ext_iff]) rfl rfl

theorem openImage_latticeCoord_act_single_eq_mat (σ : G) (i j : Fin (d + 1 + e)) :
    latticeCoord (S.act σ (Pi.single (Fin.cast O.hh.symm i) 1)) (Fin.cast O.hh.symm j) =
      latticeActionMatrixEntry p act (O.res σ) i j := by
  rw [pi_single_cast_eq_comp_cast O i, O.act_eq]
  unfold latticeCoord latticeActionMatrixEntry
  rfl

theorem leaf_act_openImageBasisSubOne (σ : G) (i : Fin (d + 1 + e)) :
    Y.act σ (openImageBasisSubOne O Y i) =
      subst (openImageBasisSubOne O Y) (MvPowerSeries.map S.ι (∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act (O.res σ) i j))) - 1 := by
  have hm : S.act σ (Pi.single (Fin.cast O.hh.symm i) 1) ∈ S.lat 0 := by
    intro k
    rw [pow_zero]
    exact S.act_lat σ _ (norm_coord_le_one_of_mem_lat_zero (pi_single_one_mem_lat_zero₂ _)) k
  rw [show openImageBasisSubOne O Y i = Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1 from rfl, leaf_act_sub,
    leaf_act_one, Y.act_unit₂ σ _ (pi_single_one_mem_lat_zero₂ _), ua_eq_openImageBinomialProduct O Y hm]
  unfold openImageBinomialProduct
  simp only [openImage_latticeCoord_act_single_eq_mat O σ i]

theorem hasSubst_map_prod_binomial_sub_one (ρ : padicInertiaSubgroup p) :
    HasSubst (fun i : Fin (d + 1 + e) => MvPowerSeries.map (rankOneBaseCp p).ι
      ((∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act ρ i j)) - 1)) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [constantCoeff_map, map_sub, constantCoeff_prod_padicBinomialPow, map_one, sub_self, map_zero]

theorem openImage_map_io_map_iota (F : padicIntMvPowerSeries p (d + 1 + e)) :
    MvPowerSeries.map O.io (MvPowerSeries.map (rankOneBaseCp p).ι F) = MvPowerSeries.map S.ι F := by
  ext I
  simp only [coeff_map, O.ι_eq]

theorem inertia_act_eq_subst_map (ρ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p (d + 1 + e)) :
    inertiaPowerSeriesAction p act ρ f = subst (fun i => MvPowerSeries.map (rankOneBaseCp p).ι
        ((∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act ρ i j)) - 1))
      (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] ρ) f) := by
  have hc : (fun I => ρ • coeff I f : padicComplexPowerSeries p (d + 1 + e)) =
      MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] ρ) f := by
    refine MvPowerSeries.ext fun I => ?_
    rw [coeff_map]
    rfl
  rw [← hc]
  rfl

end Act

theorem act_openImagePadicComplexPullback_aux (_hHT : isHodgeTateDatum p d e act c up) (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)
    (σ : G) (f : padicComplexPowerSeries p (d + 1 + e)) :
    Y.act σ (openImagePadicComplexPullback O Y f) = openImagePadicComplexPullback O Y (inertiaPowerSeriesAction p act (O.res σ) f) := by
  rw [openImagePadicComplexPullback_eq_subst, openImagePadicComplexPullback_eq_subst, leaf_act_subst_openImageBasisSubOne O Y σ, inertia_act_eq_subst_map]
  rw [map_subst (hasSubst_map_prod_binomial_sub_one (O.res σ)),
    subst_comp_subst_apply ((hasSubst_map_prod_binomial_sub_one (O.res σ)).map _) (hasSubst_openImageBasisSubOne O Y)]
  congr 1
  · funext i
    rw [leaf_act_openImageBasisSubOne O Y σ i]
    simp only [map_sub, map_one]
    rw [openImage_map_io_map_iota, subst_sub (hasSubst_openImageBasisSubOne O Y), subst_one_of_hasSubst (hasSubst_openImageBasisSubOne O Y)]
  · ext I
    rw [coeff_map, coeff_map, coeff_map, coeff_map]
    exact O.io_equiv σ (coeff I f)

theorem act_openImagePadicIntPullback_aux (_hHT : isHodgeTateDatum p d e act c up) (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)
    (σ : G) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    Y.act σ (openImagePadicIntPullback O Y f) = openImagePadicIntPullback O Y (latticeActionSubst p act (O.res σ) f) := by
  show Y.act σ (subst (openImageBasisSubOne O Y) (MvPowerSeries.map S.ι f)) =
    subst (openImageBasisSubOne O Y) (MvPowerSeries.map S.ι (latticeActionSubst p act (O.res σ) f))
  rw [leaf_act_subst_openImageBasisSubOne O Y σ]
  unfold latticeActionSubst
  rw [map_subst (sub_hs p _),
    subst_comp_subst_apply ((sub_hs p _).map _) (hasSubst_openImageBasisSubOne O Y)]
  congr 1
  · funext i
    rw [leaf_act_openImageBasisSubOne O Y σ i]
    simp only [map_sub, map_one]
    rw [subst_sub (hasSubst_openImageBasisSubOne O Y), subst_one_of_hasSubst (hasSubst_openImageBasisSubOne O Y)]
  · ext I
    rw [coeff_map, coeff_map]
    exact ι_fix S σ _

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
