import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.InductionBaseChangeParameters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_b91
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement

variable {p n : ℕ} [Fact p.Prime]

def FrobeniusParameters (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.Rep p n) (g : G) : Multiset ℂ := ((r g⁻¹).val.charpoly.roots).map ι

variable {ι : DworkFamily.St.Ql p ≃+* ℂ} {r : DworkFamily.St.Rep p n} {L : Fld}

theorem rep_mono {K : Fld} (h : L ≤ K) (hr : DworkFamily.St.IsRep L r) : DworkFamily.St.IsRep K r :=
  ⟨fun a ha b hb => hr.1 a (Gal_anti h ha) b (Gal_anti h hb), hr.2.mono (Gal_anti h)⟩

theorem r_one (hr : DworkFamily.St.IsRep L r) : r 1 = 1 := by
  have := hr.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem r_pow (hr : DworkFamily.St.IsRep L r) {g : G} (hg : g ∈ Gal L) (k : ℕ) : r (g ^ k) = r g ^ k := by
  induction k with
  | zero => simp [r_one hr]
  | succ k ih => rw [pow_succ, hr.1 _ (Subgroup.pow_mem _ hg k) _ hg, ih, pow_succ]

theorem frobeniusParameters_eq_roots (g : G) : FrobeniusParameters ι r g = ((r g⁻¹).val.map ι.toRingHom).charpoly.roots := by
  rw [Matrix.charpoly_map, (IsAlgClosed.splits _).roots_map]
  rfl

theorem frobeniusParameters_pow (hr : DworkFamily.St.IsRep L r) {g : G} (hg : g ∈ Gal L) (k : ℕ) :
    FrobeniusParameters ι r (g ^ k) = (FrobeniusParameters ι r g).map (· ^ k) := by
  rw [frobeniusParameters_eq_roots, frobeniusParameters_eq_roots, ← inv_pow, r_pow hr ((Gal L).inv_mem hg), Units.val_pow_eq_pow_val]
  have : ((r g⁻¹).val ^ k).map ι.toRingHom = ((r g⁻¹).val.map ι.toRingHom) ^ k :=
    map_pow ι.toRingHom.mapMatrix _ k
  rw [this]
  exact DworkFamily.WeilCharacterSupport.roots_pow _ k

theorem frobeniusParameters_conj (hr : DworkFamily.St.IsRep L r) {g h : G} (hg : g ∈ Gal L) (hh : h ∈ Gal L) :
    FrobeniusParameters ι r (h * g * h⁻¹) = FrobeniusParameters ι r g := by
  have hg' := (Gal L).inv_mem hg
  have hh' := (Gal L).inv_mem hh
  have e1 : r h * r h⁻¹ = 1 := by rw [← hr.1 h hh _ hh', mul_inv_cancel, r_one hr]
  have e2 : r (h * g * h⁻¹)⁻¹ = r h * r g⁻¹ * (r h)⁻¹ := by
    rw [show (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ by group, hr.1 _ ((Gal L).mul_mem hh hg') _ hh', hr.1 _ hh _ hg',
      eq_inv_of_mul_eq_one_right e1]
  unfold FrobeniusParameters
  rw [e2, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem frobeniusParameters_eq_of_isFrob [NumberField L] (hr : DworkFamily.St.IsRep L r) {P : Ideal Zb} [P.IsMaximal] (hu : RegularReciprocity.St.UnrAt L P r) {g g' : G}
    (h : IsFrob L P g) (h' : IsFrob L P g') : FrobeniusParameters ι r g = FrobeniusParameters ι r g' := by
  have hi := ClassFieldsTheory.A.frob_eq h h'
  have hg : g⁻¹ * g' ∈ Gal L := (Gal L).mul_mem ((Gal L).inv_mem h.1) h'.1
  have e : g' = g * (g⁻¹ * g') := by group
  have : r g'⁻¹ = r g⁻¹ := by
    rw [e, mul_inv_rev, hr.1 _ ((Gal L).inv_mem hg) _ ((Gal L).inv_mem h.1),
      hu _ ⟨(Ine P).inv_mem hi, (Gal L).inv_mem hg⟩, one_mul]
  unfold FrobeniusParameters
  rw [this]

def FormalSumMatchesAt (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.Rep p n) (K : Fld) [NumberField K] (M : Multiset (Cl K)) (Q : Ideal Zb) :
    Prop := RegularReciprocity.St.UnrAt K Q r ∧
  ∀ hQ : Q.IsMaximal, GoodM M (pl K Q hQ) ∧ ∀ g, IsFrob K Q g → P M (pl K Q hQ) = FrobeniusParameters ι r g

theorem formalSumMatchesAt_of_param_eq {K : Fld} [NumberField K] {M : Multiset (Cl K)} {Q : Ideal Zb} (hr : DworkFamily.St.IsRep K r)
    (hQ : Q.IsMaximal) (hu : RegularReciprocity.St.UnrAt K Q r) (hg : GoodM M (pl K Q hQ)) {g : G} (h : IsFrob K Q g)
    (e : P M (pl K Q hQ) = FrobeniusParameters ι r g) : FormalSumMatchesAt ι r K M Q :=
  ⟨hu, fun _ => ⟨hg, fun g' h' => e.trans (frobeniusParameters_eq_of_isFrob hr hu h h')⟩⟩

theorem formalSumMatchesAt_of_matches {K : Fld} [NumberField K] {S : RamanujanSelberg.RealIsobaricSum K} (hs : ∀ i, Sph (S.f i).φ) {Q : Ideal Zb}
    {v : RamanujanSelberg.Pl K} (h : ArtinGalois.Aut.Matches ι S r Q v) : FormalSumMatchesAt ι r K (cls S hs) Q := by
  obtain ⟨hU, hQ, hv, hu, a, ha, hc⟩ := h
  obtain rfl := eq_place_of_asIdeal_eq hQ hv
  refine ⟨hu, fun _ => ⟨(good_and_param_class_of_sumSatake hU hs ha).1, fun g hg => (good_and_param_class_of_sumSatake hU hs ha).2.trans ?_⟩⟩
  unfold FrobeniusParameters
  rw [hc g hg]
  have : ((a.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom =
      ((a.map ι.symm).map fun z => Polynomial.X - Polynomial.C z).prod := by
    simp [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def]
  rw [this, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  simp

theorem matches_of_formalSumMatchesAt {K : Fld} [NumberField K] {M : Multiset (Cl K)} {Q : Ideal Zb} {v : RamanujanSelberg.Pl K}
    (hQ : Q.IsMaximal) (hv : v.asIdeal = Q.under (𝓞 K)) (h : FormalSumMatchesAt ι r K M Q) :
    ArtinGalois.Aut.Matches ι (toIsobaricSum M) r Q v := by
  obtain rfl := eq_place_of_asIdeal_eq hQ hv
  refine ⟨fun _ => rfl, hQ, hv, h.1, _, sumSatake_toIsobaricSum (h.2 hQ).1, fun g hg => ?_⟩
  rw [show P M (pl K Q hQ) = FrobeniusParameters ι r g from (h.2 hQ).2 g hg]
  unfold FrobeniusParameters
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)).trans ?_
  exact congrArg _ (Multiset.map_congr rfl fun x _ => by simp)

theorem root_near {A : Matrix (Fin n) (Fin n) (DworkFamily.St.Ql p)} {ε : ℝ}
    (hA : ∀ i j, ‖(A - 1) i j‖ ≤ ε) {x : DworkFamily.St.Ql p} (hx : x ∈ A.charpoly.roots) : ‖x - 1‖ ≤ ε := by
  have hd : (Matrix.scalar (Fin n) x - A).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact (Polynomial.mem_roots'.1 hx).2
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hv
  haveI : Nonempty (Fin n) := ⟨j0⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ‖v j‖
  have hpos : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.2 hj0) (hi j0)
  have hAv : A.mulVec v i = x * v i := by
    have := congrFun e i
    rw [Matrix.sub_mulVec] at this
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal] at this
    linear_combination -this
  have e' : (x - 1) * v i = ∑ j, (A - 1) i j * v j := by
    have : (A - 1).mulVec v i = (x - 1) * v i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hAv]; ring
    exact this.symm
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hA i i)
  have : ‖x - 1‖ * ‖v i‖ ≤ ε * ‖v i‖ := by
    rw [← norm_mul, e']
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hε hpos.le) fun j _ => by
      rw [norm_mul]; exact mul_le_mul (hA i j) (hi j) (norm_nonneg _) hε
  exact le_of_mul_le_mul_right this hpos

theorem frob_near {F E₁ : Fld} [NumberField E₁] (hF : F ≤ E₁) (hr : DworkFamily.St.IsRep F r) {τ : G}
    (hτ : τ ∈ Gal F) (hrτ : r τ = 1) (B : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : Ideal Zb) (φ : G), Q.IsMaximal ∧ Off B Q ∧ IsFrob F Q φ ∧ φ⁻¹ * τ ∈ Gal E₁ ∧
      ∀ x ∈ (r φ⁻¹).val.charpoly.roots, ‖x - 1‖ ≤ ε := by
  have h1 : {g : G | ∀ i j, ‖((r g).val - 1) i j‖ < ε} ∈ nhdsWithin (1 : G) (Gal F : Set G) := by
    have hc := hr.2 1 (one_mem _)
    have hr1 : (r (1 : G)).val = 1 := by rw [r_one hr]; rfl
    rw [show {g : G | ∀ i j, ‖((r g).val - 1) i j‖ < ε} = ⋂ i, ⋂ j, {g : G | ‖((r g).val - 1) i j‖ < ε} by
      ext; simp]
    refine Filter.iInter_mem.2 fun i => Filter.iInter_mem.2 fun j => ?_
    have c' : Continuous fun m : Matrix (Fin n) (Fin n) (DworkFamily.St.Ql p) => (m - 1) i j :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_id.sub continuous_const))
    have hij : ContinuousWithinAt (fun g : G => ((r g).val - 1) i j) (Gal F) 1 :=
      c'.continuousAt.comp_continuousWithinAt hc
    have := hij.norm.tendsto.eventually (gt_mem_nhds (show ‖((r (1 : G)).val - 1) i j‖ < ε by
      rw [hr1, sub_self]; simpa using hε))
    exact this
  obtain ⟨U, hU, hU1, hUs⟩ := mem_nhdsWithin.1 h1
  obtain ⟨E₀, hE₀, hE₀U⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 (hU.mem_nhds hU1)
  haveI := hE₀
  let M : Fld := E₁ ⊔ E₀
  let N : Fld := IntermediateField.normalClosure ℚ M Qb
  haveI : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup E₁ E₀
  have hMN : M ≤ N := IntermediateField.le_normalClosure M
  have hN : GalOver F N := ⟨hF.trans ((le_sup_left : E₁ ≤ M).trans hMN), fun g _ h hh => mem_Gal.2 fun x hx => by
    show g (h (g⁻¹ x)) = x
    have : g⁻¹ x ∈ N := (IntermediateField.normal_iff_forall_map_le'.1 inferInstance g⁻¹) ⟨x, hx, rfl⟩
    rw [mem_Gal.1 hh _ this]
    exact g.apply_symm_apply x⟩
  obtain ⟨Q, hQ, hB, -, φ, hφ, hd⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ F N inferInstance hN τ hτ (B.filter Nat.Prime)
    fun q hq => (Finset.mem_filter.1 hq).2
  refine ⟨Q, φ, hQ, fun q hq hqp => hB q (Finset.mem_filter.2 ⟨hq, hqp⟩), hφ,
    Gal_anti ((le_sup_left : E₁ ≤ M).trans hMN) hd, fun x hx => ?_⟩
  have hdF : φ⁻¹ * τ ∈ Gal F := Gal_anti hN.1 hd
  have e : r φ⁻¹ = r (φ⁻¹ * τ) := by rw [hr.1 _ ((Gal F).inv_mem hφ.1) _ hτ, hrτ, mul_one]
  rw [e] at hx
  exact root_near (fun i j => (hUs ⟨hE₀U (Gal_anti ((le_sup_right : E₀ ≤ M).trans hMN) hd), hdF⟩ i j).le) hx

end ArtinGaloisProofs.b1_b91
