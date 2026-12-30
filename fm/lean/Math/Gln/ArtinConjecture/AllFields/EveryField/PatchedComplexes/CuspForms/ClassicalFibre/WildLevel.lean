import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.ClassicalFibre.PatchedReductions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Finiteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.ClassicalFibre
open CategoryTheory IsLocalRing Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
open ArtinSoluble (UltraRing NatHyperfilter)
open ArtinSoluble.CA (IsCNL)

theorem exists_lim (U : Type) [CommRing U] [IsCNL U] [Finite (ResidueField U)] : ∃ x : StageRingProduct (TruncatedStageRing U) →+* U, FactorsThroughGerm x ∧ x.comp (algebraMap U _) = .id U := by
  have s (A : Type) [CommRing A] [IsCNL A] [Finite (ResidueField A)] : Function.Bijective (algebraMap A (UltraRing A)) := by
    have : IsHausdorff ((maximalIdeal A).map (algebraMap A (UltraRing A))) (UltraRing A) := by rw [← ArtinSoluble.UltraRing.maximalIdeal_eq]; infer_instance
    refine ⟨FaithfulSMul.algebraMap_injective _ _, surjective_of_mk_map_comp_surjective (I := maximalIdeal A) _
      (Ideal.Quotient.mk_surjective.forall.2 (ArtinSoluble.UltraRing.mk_surjective.forall.2 fun a => ?_))⟩
    obtain ⟨c, h⟩ := residue_surjective.exists.1 (Ultrafilter.eventually_exists_iff.1 (Filter.Eventually.of_forall (f := NatHyperfilter) fun i => exists_eq (a' := residue A (a i))))
    have := (ArtinSoluble.UltraRing.mk_mem_maximalIdeal (a := (fun _ => c) - a)).2 (h.mono fun _ => Ideal.Quotient.eq.1)
    rw [map_sub, ArtinSoluble.UltraRing.maximalIdeal_eq] at this
    exact ⟨c, Ideal.Quotient.eq.2 this⟩
  have : IsCNL (UltraRing U) := ⟨⟩
  have := Module.Finite.of_surjective (Algebra.linearMap U (UltraRing U)) (s U).2
  have := ResidueField.finite_of_finite (R := U) (S := UltraRing U) ‹_›
  let e := RingEquiv.ofBijective ((Pat.ultraLimitHom U).comp (Pi.constRingHom StageIndex₂ U)) ((s (UltraRing U)).comp (s U))
  exact ⟨e.symm.toRingHom.comp (Sh.lim U), (HomotopyMultiplicities.ae_lim U).comp _, RingHom.ext fun a => e.symm_apply_eq.2 (lim_red U fun _ => a)⟩

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Num F) {S : F.Lev} {O C κ : Type} [Field C] [CommRing O]

theorem like_sop_oop [IsEmpty (Tame S)] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {x : StageRingProduct R →+* O} (ae : FactorsThroughGerm x)
    {𝒜} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (T : κ → 𝔫.Ops N S R) : HomotopyMultiplicities.Like (fun a => 𝔫.sop 𝒜 x y (T a)) fun a => 𝔫.patchedOperatorEnd x 𝒜 (T a) y := by
  obtain ⟨c, k, h, i⟩ := 𝔫.compare_ord ok ae h𝒜 ⟨isEmptyElim, isEmptyElim⟩
  rw [Datum.disc, Sh.disc, Finset.prod_of_isEmpty, map_one, one_pow] at i
  have key {X Y : ArtinAllFields.OperatorCalculus.Cx O} {c : X ⟶ Y} (i : Isog 1 c) {a : κ → _} {b} (h : Carries c a b) : HomotopyMultiplicities.Like a b :=
    ⟨HomotopyMultiplicities.conj_of h _ (HomotopyCategory.quotient_inverts_homotopyEquivalences _ _ c (i.isHomotopyEquivalence_of_isog_of_isUnit isUnit_one))⟩
  exact key i fun a => h (T a)

variable (S) in
theorem lev_wild [IsEmpty (Tame S)] (m) : 𝔫.lev S m = wild p _ := (Set.diff_eq_empty.1 ((𝔫.lev_diff S m).trans (Set.range_eq_empty _))).antisymm (𝔫.isLev S m).wild

theorem wild_of_mem (dp : S.IsDeep) {v w} (c : ∀ m, 𝔫.pl v m = w) (h : v ∈ S.primes) : w ∈ wild p _ := by
  obtain k | k := dp _ (S.mem_primes.1 h)
  · exact c 0 ▸ (𝔫.stagePlace_wild v 0).1.2 k
  · have := fun j => (FixedFieldPlaces.le_depth 𝔫 k j).exists
    simp only [c, exists_const] at this
    exact (Nat.not_succ_le_self _ (this _)).elim

variable [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]

variable (p O) in
theorem base [Module.Finite ℤ_[p] O] : IsCNL O ∧ Finite (ResidueField O) ∧ ¬ IsUnit (p : O) := by
  have : IsCNL ℤ_[p] := {}
  have : IsLocalHom (algebraMap ℤ_[p] O) := ⟨fun a => not_imp_not.1 fun n =>
    (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) (maximalIdeal O))).ge n⟩
  exact ⟨ArtinSoluble.CA.isCNL_of_finite_of_isLocalRing (algebraMap ℤ_[p] O) (RingHom.finite_algebraMap.2 ‹_›), ResidueField.finite_of_finite (.of_injective _ (PadicInt.residueField (p := p)).injective),
    fun u => PadicInt.p_nonunit (.of_map (algebraMap ℤ_[p] O) _ (by rwa [map_natCast]))⟩

variable [NeZero N]

theorem red_stage {K : Type} [Field K] [NumberField K] {X : Side p K} {T T' : Set (Pl K)} {δ} {D : HidaTheory.Dat p N O C T} (h : D.For X δ) {A} (hA : A = ∅ ∨ A = .univ)
    {I : Ideal O} (ne : I ≠ ⊥) (eT : T' = T) (δ' : Fin N → (Af K)ˣ →* (O ⧸ I)ˣ) (eδ : ∀ i a, δ' i (part T a) = HidaTheory.characterModIdeal δ I i (part T a)) (v v' : κ → Pl K) (ev : v' = v)
    (hv : ∀ a, v a ∉ T) (n : κ → ℕ) :
    Nonempty (Red (fun a => hecke (v a) (n a) (X.sys D.ps A)) (Ideal.Quotient.mk I) fun a => (Oper.hecke X T' (v' a) (n a)).on (X.principalSeriesAt (O ⧸ I) T' δ') A) := by
  subst eT ev
  have e : X.wt T' δ' = X.wt T' (HidaTheory.characterModIdeal δ I) := Finset.prod_congr rfl fun k _ => MonoidHom.ext fun t => by
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, eδ]
  have su : X.IsSupp T' A := by obtain rfl | rfl := hA <;> exact fun _ m _ _ => m
  have V := valid X A (𝒮 := D.ps) D.left_I
  rw [show X.principalSeriesAt (O ⧸ I) T' δ' = X.principalSeriesAt (O ⧸ I) T' (HidaTheory.characterModIdeal δ I) by simp only [Side.principalSeriesAt, e]]
  have on (a) : (Oper.hecke X T' (v' a) (n a)).on (X.principalSeriesAt (O ⧸ I) T' (HidaTheory.characterModIdeal δ I)) A = IsDifferentialGraded.toHom _ _ (hecke (v' a) (n a) (X.ord T' (HidaTheory.characterModIdeal δ I) A (O ⧸ I))) :=
    (dif_pos su).trans (Oper.hecke_apply X h.lev (hv a) _ ⟨_, _, A, su⟩)
  rw [funext on]
  exact red_of V.isDifferentialGraded₂ _ (isRed h hA ne) _ (fun a => (isMap_hecke h hA (hv a) _).isHom V V) fun a => reduce_hecke h hA ne (hv a) _

theorem mult_wild [Module.Finite ℤ_[p] O] [IsEmpty (Tame S)] {e : Eig N S O} (dp : S.IsDeep) (sm : e.Small) {T B : Set (Pl 𝔫.K)} (hT : T = wild p 𝔫.K) (le : T ⊆ B)
    {D : HidaTheory.Dat p N O C T} {δ} (h : D.For 𝔫.X δ) (hδ : ∀ i a, δ i a = e.δ i (𝔫.toH S a)) {A} (hA : A = ∅ ∨ A = .univ) {V : Set F.Prime} {Q : Pl 𝔫.K → Polynomial O}
    (hQ : ∀ w ∉ B, ∃ v ∈ V, (∀ m, 𝔫.pl v m = w) ∧ e.hecke v = Q w) (k) : 𝔫.mult (fun _ => A) V e ⊥ k ≤ rank (𝔫.X.sys D.ps A) B Q (-k) := by
  obtain ⟨_, _, hp⟩ := base p O
  obtain ⟨x, ae, hx⟩ := exists_lim O
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra O L), IsFractionRing O L := ⟨FractionRing O, inferInstance, inferInstance, inferInstance⟩
  have h𝒜 : (fun _ : ℕ => A) = ⊥ ∨ (fun _ : ℕ => A) = ⊤ := hA.imp (fun e => funext fun _ => e) fun e => funext fun _ => e
  obtain ⟨Y, U, m⟩ := 𝔫.exists_model h𝒜 dp hp sm
  obtain ⟨_, b⟩ := m.betti
  have ok := sm.ok dp hp
  choose v mv pv qv using fun w : {w // w ∉ B} => hQ w w.2
  have off (w : {w // w ∉ B}) : w.1 ∉ T := fun k => w.2 (le k)
  have same : e.st.map x = e.toDatum.map (.id O) := congrArg e.toDatum.map hx
  have l := ((m.like (.id O) ae ok (by rw [same]; exact ⟨fun _ _ => rfl, rfl, rfl⟩) (algebraMap O L)).comp fun a : _ × Fin N => (v a.1, a.2.1 + 1)).symm.trans
    (like_sop_oop 𝔫 ok (ae.comp _) h𝒜 _)
  rw [← (RingHom.injective_iff_ker_eq_bot ((algebraMap O L).comp (.id O))).1 (IsFractionRing.injective O L), m.mult_eq]
  refine (HomotopyMultiplicities.mu_comp (κ := (V \ S.primes : Set _) × ℕ) (HomotopyMultiplicities.finite_homology (b.coeff (ArtinAllFields.OperatorCalculus.tens _)) (by simp) k).1 _ _
    fun a : _ × Fin N => (⟨v a.1, mv _, fun k => off a.1 (hT.ge (wild_of_mem 𝔫 dp (pv _) k))⟩, a.2.1 + 1)).trans ((l.mu _ k).trans_le ?_)
  have W := valid 𝔫.X A (𝒮 := D.ps) D.left_I
  have r (i : StageIndex₂) : Red (fun a : {w // w ∉ B} × Fin N => hecke a.1.1 (a.2.1 + 1) (𝔫.X.sys D.ps A)) (algebraMap O (TruncatedStageRing O i.1))
      fun a => (𝔫.hecke N S (TruncatedStageRing O) (v a.1) (a.2.1 + 1) i).on (𝔫.X.principalSeriesAt (TruncatedStageRing O i.1) (𝔫.lev S i.2) (𝔫.stageCharacter₂ e.st i)) A :=
    (red_stage (κ := {w // w ∉ B} × Fin N) h hA (I := maximalIdeal O ^ (i.1 + 1)) (pow_ne_zero _ (IsDiscreteValuationRing.not_a_field O)) ((lev_wild 𝔫 S i.2).trans hT.symm) (𝔫.stageCharacter₂ e.st i)
      (fun j a => by rw [MonoidHom.comp_apply, hδ, hT, FixedFieldPlaces.wildPartLimit_part]; exact 𝔫.stageCharacter_part_wild ok i j a) (·.1.1) (fun a => 𝔫.pl (v a.1) i.2) (funext fun _ => pv _ _) (fun _ => off _) (·.2.1 + 1)).some
  refine (mu_le (φ := fun j => algebraMap O (TruncatedStageRing O j)) (x := x) (RingHom.congr_fun hx) (ξ := (algebraMap O L).comp x) (fun _ => rfl) W.isDifferentialGraded₂ (torsionFree h hA) (finite h hA) r
    (fun a => (isMap_hecke h hA (off _) _).isHom W W) (fun a => (e.hecke (v a.1)).coeff (a.2.1 + 1)) k).trans_eq ?_
  refine congrArg (fun Z => Module.finrank O (Submodule.span O ((𝔫.X.sys D.ps A).D.range.mkQ '' Z))) (Set.ext fun z => and_assoc.trans (and_congr .rfl (and_congr .rfl ?_)))
  simp only [qv, Prod.forall, Subtype.forall]
  exact forall₃_congr fun _ _ _ => exists₂_congr fun _ _ => eq_comm

end ArtinAllFields.EF.Sh.PatchedCuspForms.ClassicalFibre
