import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.PositiveElements
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ}

abbrev NN (x : LocalCorrespondence.LF) (m : ℕ) : Subgroup (GeneralLinearSucc x m) := NO (x := x) (n := m + 1) m
abbrev LOm (x : LocalCorrespondence.LF) (m : ℕ) : Subgroup (GeneralLinearSucc x m) := IntegralLeviSubgroup (x := x) (n := m + 1) m

theorem idx_card (g : GeneralLinearSucc x m) : idx (x := x) (n := m + 1) m g = Nat.card (ConjugateSubgroupQuotient (NN x m) g) := rfl

theorem card_conjugateSubgroupQuotient_integralLevi (hu : RamanujanSelberg.Unif x.v ϖ) {l : GeneralLinearSucc x m} (hl : l ∈ LOm x m) : Nat.card (ConjugateSubgroupQuotient (NN x m) l) = 1 := by
  have : Subsingleton (ConjugateSubgroupQuotient (NN x m) l) := ⟨fun a b => by
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_map_conj_iff₂]
    have := (PP.of_integralLevi (c := 1) hu le_rfl (inv_mem hl)).2.1 _ (((a.out)⁻¹ * b.out : NN x m)).2
    rwa [inv_inv] at this⟩
  exact Nat.card_unique

theorem v_le_unif (hu : RamanujanSelberg.Unif x.v ϖ) {z : x.K} (h : Valued.v z < 1) : Valued.v z ≤ Valued.v (ϖ : x.K) := by
  by_cases hz : z = 0
  · simp [hz]
  have e : Valued.v z = WithZero.exp (WithZero.log (Valued.v z)) := (WithZero.exp_log (by simpa using hz)).symm
  rw [e, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [e, show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from hu, WithZero.exp_le_exp]
  omega

def cy (u : NN x m) (a : Fin m) : x.v.adicCompletionIntegers x.F :=
  ⟨(u.1 : GeneralLinearSucc x m).val a.castSucc (LastIndex₄ m), by
    obtain ⟨y, hy, e⟩ := mem_integralUnipotent_succ_iff.1 u.2
    rw [e, HeightOneSpectrum.mem_adicCompletionIntegers]
    simpa [upperUnipotent_apply₂, (Fin.castSucc_lt_last a).ne] using hy a⟩

theorem coe_eq_upperUnipotent_coord (u : NN x m) : (u.1 : GeneralLinearSucc x m) = uu fun a => (cy u a : x.K) := by
  obtain ⟨y, hy, e⟩ := mem_integralUnipotent_succ_iff.1 u.2
  rw [e]; congr 1; funext a
  show y a = (u.1 : GeneralLinearSucc x m).val a.castSucc (LastIndex₄ m)
  simp [e, upperUnipotent_apply₂, (Fin.castSucc_lt_last a).ne]

theorem act_lp {j : ℕ} (hj : j ≤ m) (y : Fin m → x.K) :
    act (lp j ϖ : GeneralLinearSucc x m) y = fun a => (if a.val < j then (ϖ : x.K) else 1) * y a := by
  funext a
  rw [act, lp_apply, if_pos rfl, if_neg (by simpa using hj), div_one, Finset.sum_eq_single a]
  · simp [lp_apply]
  · intro b _ hb
    rw [lp_apply, if_neg (fun h => hb (Fin.castSucc_injective _ h).symm), zero_mul]
  · simp

theorem upperUnipotent_mem_map_conj_leviElement_iff (hu : RamanujanSelberg.Unif x.v ϖ) {j : ℕ} (hj : j ≤ m) {y : Fin m → x.K} (hy : ∀ a, Valued.v (y a) ≤ 1) :
    uu y ∈ (NN x m).map (MulAut.conj (lp j ϖ : GeneralLinearSucc x m)).toMonoidHom ↔ ∀ a : Fin m, a.val < j → Valued.v (y a) < 1 := by
  have hne : (ϖ : x.K) ≠ 0 := ϖ.ne_zero
  have conjeq : ∀ z, (lp j ϖ : GeneralLinearSucc x m) * uu z * (lp j ϖ)⁻¹ = uu (fun a => (if a.val < j then (ϖ : x.K) else 1) * z a) :=
    fun z => by rw [lev_conj' (PP.of_lp hu hj).1, act_lp hj]
  constructor
  · rintro ⟨g, hg, e⟩ a ha
    obtain ⟨z, hz, rfl⟩ := mem_integralUnipotent_succ_iff.1 hg
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, conjeq] at e
    rw [← uu_injective e]
    simp only [if_pos ha, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hz a)) (Unif.lt_one hu)
  · intro h
    refine ⟨uu fun a => y a / (if a.val < j then (ϖ : x.K) else 1), mem_integralUnipotent_succ_iff.2 ⟨_, fun a => ?_, rfl⟩, ?_⟩
    · split_ifs with ha
      · rw [map_div₀]; exact div_le_one_of_le₀ (v_le_unif hu (h a ha)) zero_le'
      · simpa using hy a
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, conjeq]
      congr 1; funext a
      split_ifs <;> field_simp

theorem card_conjugateSubgroupQuotient_leviElement (hu : RamanujanSelberg.Unif x.v ϖ) {j : ℕ} (hj : j ≤ m) :
    Nat.card (ConjugateSubgroupQuotient (NN x m) (lp j ϖ : GeneralLinearSucc x m)) = x.q ^ j := by
  let R := IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.F)
  let f : ConjugateSubgroupQuotient (NN x m) (lp j ϖ : GeneralLinearSucc x m) → (Fin j → R) := fun q a => IsLocalRing.residue _ (cy q.out (a.castLE hj))
  have hRc : Nat.card R = x.q := AutomorphyLiftingStatement.card_res x.v
  have key : ∀ (u w : NN x m), (u⁻¹ * w : NN x m) ∈ ((NN x m).map (MulAut.conj (lp j ϖ : GeneralLinearSucc x m)).toMonoidHom).subgroupOf (NN x m) ↔
      ∀ a : Fin m, a.val < j → IsLocalRing.residue _ (cy u a) = IsLocalRing.residue _ (cy w a) := by
    intro u w
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, coe_eq_upperUnipotent_coord u, coe_eq_upperUnipotent_coord w, ← upperUnipotent_neg₃, ← upperUnipotent_add₃,
      upperUnipotent_mem_map_conj_leviElement_iff hu hj (y := (-fun a => (cy u a : x.K)) + fun a => (cy w a : x.K))
        (fun a => Valuation.map_add_le _ (by rw [Pi.neg_apply, Valuation.map_neg]; exact (cy u a).2) (cy w a).2)]
    refine forall₂_congr fun a _ => ?_
    rw [← sub_eq_zero (a := IsLocalRing.residue _ (cy u a)), ← map_sub, AutomorphyLiftingStatement.nonunit_iff, ← Valuation.map_neg]
    simp [neg_add_eq_sub]
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun g => ?_⟩
    · rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q, QuotientGroup.eq, key]
      exact fun a ha => congrFun h ⟨a.val, ha⟩
    · choose s hs using fun a : Fin j => IsLocalRing.residue_surjective (g a)
      let y : Fin m → x.K := fun a => if ha : a.val < j then (s ⟨a.val, ha⟩ : x.K) else 0
      have hy : ∀ a, Valued.v (y a) ≤ 1 := fun a => by
        simp only [y]; split_ifs with ha
        · exact (s ⟨a.val, ha⟩).2
        · simp
      let u : NN x m := ⟨uu y, mem_integralUnipotent_succ_iff.2 ⟨y, hy, rfl⟩⟩
      refine ⟨(u : ConjugateSubgroupQuotient (NN x m) (lp j ϖ : GeneralLinearSucc x m)), funext fun a => ?_⟩
      obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul (((NN x m).map (MulAut.conj (lp j ϖ : GeneralLinearSucc x m)).toMonoidHom).subgroupOf (NN x m)) u
      have := (key u (Quotient.out (u : ConjugateSubgroupQuotient (NN x m) (lp j ϖ : GeneralLinearSucc x m)))).1
        (by rw [hr, inv_mul_cancel_left]; exact r.2) (a.castLE hj) a.isLt
      show IsLocalRing.residue _ _ = g a
      rw [← this, ← hs a]
      congr 1
      refine Subtype.ext ?_
      show (uu y).val (a.castLE hj).castSucc (LastIndex₄ m) = (s a : x.K)
      rw [upperUnipotent_apply₂, if_neg (Fin.castSucc_lt_last _).ne, if_pos rfl, Fin.snoc_castSucc, zero_add]
      simp [y]
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_pi, Finset.prod_const, hRc, Finset.card_univ, Fintype.card_fin]

theorem q_pos : 0 < x.q := Nat.pos_of_ne_zero fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem finite_conjugateSubgroupQuotient_leviElement (hu : RamanujanSelberg.Unif x.v ϖ) {j : ℕ} (hj : j ≤ m) : Finite (ConjugateSubgroupQuotient (NN x m) (lp j ϖ : GeneralLinearSucc x m)) :=
  Nat.finite_of_card_ne_zero (by rw [card_conjugateSubgroupQuotient_leviElement hu hj]; exact (pow_pos q_pos j).ne')

theorem positive_and_card_of_memDoubleCoset (hu : RamanujanSelberg.Unif x.v ϖ) {j : ℕ} (hj : j ≤ m) {g : GeneralLinearSucc x m} (hg : MemDoubleCoset₄ (LOm x m) (lp j ϖ) g) :
    PP ϖ g ∧ Nat.card (ConjugateSubgroupQuotient (NN x m) g) = x.q ^ j := by
  obtain ⟨k, hk, k', hk', rfl⟩ := hg
  have pk := PP.of_integralLevi (c := 1) hu le_rfl hk
  have pk' := PP.of_integralLevi (c := 1) hu le_rfl hk'
  have pa := PP.of_lp (m := m) hu hj
  refine ⟨(pk.mul hu pa).mul hu pk', ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ (comb_bij (pk.mul hu pa).2.1 pk'.2.1)), Nat.card_prod,
    ← Nat.card_congr (Equiv.ofBijective _ (comb_bij pk.2.1 pa.2.1)), Nat.card_prod,
    card_conjugateSubgroupQuotient_integralLevi hu hk, card_conjugateSubgroupQuotient_integralLevi hu hk', card_conjugateSubgroupQuotient_leviElement hu hj, one_mul, mul_one]

theorem orb_finite (hu : RamanujanSelberg.Unif x.v ϖ) {g : GeneralLinearSucc x m} (hg : IsLev m g) :
    (MulAction.orbit (LOm x m) (g : GeneralLinearSucc x m ⧸ LOm x m)).Finite := by
  let K : Subgroup (GeneralLinearSucc x m) := RamanujanSelberg.KO x.v (m + 1)
  have hKo : IsOpen (K : Set (GeneralLinearSucc x m)) := by simp only [K]; rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open
  have hKc : IsCompact ((fun k => k * g) '' (K : Set (GeneralLinearSucc x m))) := by
    refine IsCompact.image ?_ (continuous_mul_const g)
    simp only [K]; rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun γ : GeneralLinearSucc x m ⧸ K => (fun y => γ.out⁻¹ * y) ⁻¹' (K : Set (GeneralLinearSucc x m)))
    (fun γ => hKo.preimage (continuous_const_mul _))
    (fun y _ => Set.mem_iUnion.2 ⟨(y : GeneralLinearSucc x m ⧸ K), by
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K y
      show _ ∈ K
      simp only [hu, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact inv_mem u.2⟩)
  refine Set.Finite.of_injOn (f := fun δ : GeneralLinearSucc x m ⧸ LOm x m => ((δ.out : GeneralLinearSucc x m) : GeneralLinearSucc x m ⧸ K)) ?_ ?_ t.finite_toSet
  · intro δ hδ
    obtain ⟨k, hk, k', hk', e⟩ := (mem_orb.1 hδ)
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 (ht (Set.mem_image_of_mem _ ((mem_integralLevi_succ_iff hu).1 hk).2))
    obtain ⟨hγt, hγ⟩ := Set.mem_iUnion.1 hγ
    have : ((δ.out : GeneralLinearSucc x m) : GeneralLinearSucc x m ⧸ K) = γ := by
      rw [e, QuotientGroup.mk_mul_of_mem _ ((mem_integralLevi_succ_iff hu).1 hk').2, ← QuotientGroup.out_eq' γ, eq_comm, QuotientGroup.eq]
      exact hγ
    rw [Finset.mem_coe]
    show ((δ.out : GeneralLinearSucc x m) : GeneralLinearSucc x m ⧸ K) ∈ t
    rw [this]; exact hγt
  · intro δ hδ δ' hδ' e
    have hl : ∀ {δ : GeneralLinearSucc x m ⧸ LOm x m}, δ ∈ MulAction.orbit (LOm x m) (g : GeneralLinearSucc x m ⧸ LOm x m) → IsLev m δ.out := by
      intro δ hδ
      obtain ⟨k, hk, k', hk', e⟩ := (mem_orb.1 hδ)
      rw [e]
      exact (lev_iff_comm hu).2 (mul_mem (mul_mem ((lev_iff_comm hu).1 ((mem_integralLevi_succ_iff hu).1 hk).1) ((lev_iff_comm hu).1 hg))
        ((lev_iff_comm hu).1 ((mem_integralLevi_succ_iff hu).1 hk').1))
    rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' δ', QuotientGroup.eq]
    exact (mem_integralLevi_succ_iff hu).2 ⟨(lev_iff_comm hu).2 (mul_mem (inv_mem ((lev_iff_comm hu).1 (hl hδ))) ((lev_iff_comm hu).1 (hl hδ'))),
      QuotientGroup.eq.1 e⟩

def tr (g : GeneralLinearSucc x m) : GeneralLinearSucc x m := LocalHarmonicAnalysis.GelfandKazhdan.trG (F := x.F) (v := x.v) g

theorem tr_val (g : GeneralLinearSucc x m) : (tr g).val = g.valᵀ := rfl
theorem tr_mul (g h : GeneralLinearSucc x m) : tr (g * h) = tr h * tr g := Units.ext (Matrix.transpose_mul g.val h.val)
theorem tr_tr (g : GeneralLinearSucc x m) : tr (tr g) = g := Units.ext (Matrix.transpose_transpose g.val)
theorem tr_last (g : GeneralLinearSucc x m) : (tr g).val (LastIndex₄ m) (LastIndex₄ m) = g.val (LastIndex₄ m) (LastIndex₄ m) := rfl

theorem tr_lev {g : GeneralLinearSucc x m} (hg : IsLev m g) : IsLev m (tr g) := fun a b h => hg b a (by tauto)

theorem transpose_mem_integralLevi₂ (hu : RamanujanSelberg.Unif x.v ϖ) {g : GeneralLinearSucc x m} (hg : g ∈ LOm x m) : tr g ∈ LOm x m := by
  obtain ⟨h1, h2⟩ := (mem_integralLevi_succ_iff hu).1 hg
  refine (mem_integralLevi_succ_iff hu).2 ⟨tr_lev h1, ?_⟩
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h2 ⊢
  exact LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL _ h2

theorem transpose_mem_doubleCoset_integralLevi (hu : RamanujanSelberg.Unif x.v ϖ) (hm : 1 ≤ m) {g : GeneralLinearSucc x m} (hg : IsLev m g) :
    ∃ k ∈ LOm x m, ∃ k' ∈ LOm x m, tr g = k * g * k' := by
  let β : SymplecticTransfer.Blocks (m + 1) :=
    { r := 2
      blk := fun a => if a.val < m then 0 else 1
      mono := fun a b h => by
        have : a.val ≤ b.val := h
        dsimp only
        split_ifs <;> first | exact le_rfl | (exfalso; omega) | decide
      surj := fun i => by
        fin_cases i
        · refine ⟨0, ?_⟩
          show (if (0 : Fin (m + 1)).val < m then (0 : Fin 2) else 1) = _
          rw [if_pos (by simp; omega)]
          rfl
        · exact ⟨LastIndex₄ m, by simp⟩ }
  have mem : ∀ y : GeneralLinearSucc x m, y ∈ LocalHarmonicAnalysis.Sph.LL β x.v ↔ IsLev m y := fun y => by
    rw [LocalHarmonicAnalysis.Sph.mem_LL_iff]
    refine forall₂_congr fun a b => imp_congr ?_ Iff.rfl
    simp only [β]
    by_cases ha : a.val < m <;> by_cases hb : b.val < m <;> simp [ha, hb]
  have memK : ∀ y : LocalHarmonicAnalysis.Sph.LL β x.v, y ∈ LocalHarmonicAnalysis.Sph.LeviIntegralPoints β x.v → (y.1 : GeneralLinearSucc x m) ∈ LOm x m := fun y hy =>
    (mem_integralLevi_succ_iff hu).2 ⟨(mem _).1 y.2, by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact Subgroup.mem_subgroupOf.1 hy⟩
  obtain ⟨k, hk, k', hk', e⟩ := LocalHarmonicAnalysis.Sph.exists_trL_eq_mul_mul (β := β) (v := x.v) ⟨g, (mem g).2 hg⟩
  exact ⟨k.1, memK k hk, k'.1, memK k' hk', congrArg Subtype.val e⟩
end ArtinGaloisProofs.f42
