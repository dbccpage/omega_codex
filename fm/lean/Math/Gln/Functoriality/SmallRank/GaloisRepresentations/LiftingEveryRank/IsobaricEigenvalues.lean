import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.hv hiding tI tw_stab hasFrobenius_of_weakBaseChange isobaricInner_tower_eq_relIndex_mul frobeniusEigenvalues_isobaric_sum dec frobeniusEigenvalues_isobaric_singleton hasFrobenius_of_isAttachedIntegerExponent frobeniusEigenvalues_eq_sum_of_eq_map attached_of_twist harrisField_normal_over_quadratic rel_c tr_W isUnitaryConjSelfDual_of_twist_conjHecke comm_cc regularAlgebraic_of_infChar_int_nodup
open HalfExponentBaseChange (sq tF sq_ne sq_add sq_two sq_pow isAttachedHalfExponent_iff)
variable {K K' a a' Mt L₂ : Fld} [NumberField K] [NumberField K'] [NumberField a] [NumberField a'] [NumberField Mt]
  [NumberField L₂] {n c : ℕ} {σ : Fin c → G} {l : ℕ} [Fact l.Prime]

def tI (A : Isob K) (e : ℤ) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (satI A (pt K P hP).v).map fun α => sq K P e * α else 0

theorem tw_stab (S : da.Sp) {d s σ' η} (C : CycExt a a' d s σ' η) (hd : d.Prime) {A : Isob a} (uA : AutomorphicTensorProduct.Unit A)
    {ι : Ql l ≃+* ℂ} {m : ℕ} {T : Rep m (Ql l)} {e : ℤ} (rT : AutomorphicRepresentationsGL.IsRepQ (Gal a) T) (f : AutomorphicRepresentationsGL.HasFr a ι T (tI A e))
    (h0 : ∀ g ∈ Gal a, g ∉ Gal a' → (T g).val.trace = 0) : AutomorphicTensorProduct.twI η A = A := by
  obtain ⟨χ, hχ, ar⟩ := C.eta
  have hc : Continuous χ := AutomorphicRepresentationsGL.cont_fin (N := a') inferInstance fun g hg => (hχ g).2 hg
  refine S.smo _ _ _ (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist (BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C hd) uA) uA ?_
  have key : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, (satI A (pt a P hP).v).map (· * (η.loc (pt a P hP).v (SymplecticTransfer.unif _) : ℂ)) =
      satI A (pt a P hP).v := by
    refine ((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and f (AutomorphicRepresentationsGL.ae_Ine_le_gal (N := a') inferInstance)).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eta_unr_ae η))).mono
      fun P hP' H hP => ?_
    obtain ⟨⟨f1, i⟩, u⟩ := H
    have u := u hP
    have := hP
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob a P
    have q0 : sq a P e ≠ 0 := sq_ne a hP e
    obtain ⟨hw, hi⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
    have e1 := artin_local_uniformizer_eq_frobenius hc ar hP u hw
    have e2 : χ ⟨φ, hφ.1⟩ * χ ⟨_, hw⟩ = 1 := by
      rw [← map_mul]; exact (hχ _).2 (i hi.1)
    set c₀ : ℂˣ := χ ⟨_, hw⟩ with hc₀
    have e3 : ∀ m : ℕ, φ ^ m ∈ Gal a' → (c₀ : ℂ) ^ m = 1 := fun m hm => by
      have h1 : χ ⟨φ, hφ.1⟩ ^ m = 1 := by
        rw [← map_pow]; exact (hχ _).2 hm
      have h2 : c₀ ^ m = 1 := by
        have := congrArg (· ^ m) e2
        simpa [mul_pow, h1] using this
      rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]
    set M := tI A e P with hM
    have hM' : M = (satI A (pt a P hP).v).map fun α => sq a P e * α := dif_pos hP
    have ps : M.map (· * (c₀ : ℂ)) = M := AutomorphicRepresentationsGL.psum_inj fun m => by
      simp only [Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right]
      by_cases hm : φ ^ m ∈ Gal a'
      · rw [e3 m hm, mul_one]
      · have t := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (f1.2 φ hφ) m
        have g1 : ((φ⁻¹) ^ m) ∉ Gal a' := fun q => hm (by simpa using inv_mem q)
        have t0 := h0 _ (pow_mem (inv_mem hφ.1) m) g1
        rw [rT.1.pow (inv_mem hφ.1)] at t0
        have t1 : ((T φ⁻¹).val ^ m).trace = 0 := by rw [← Units.val_pow_eq_pow_val]; exact t0
        rw [t1, map_zero] at t
        rw [← t, zero_mul]
    rw [e1]
    refine Multiset.map_injective (mul_right_injective₀ q0) ?_
    rw [← hM', ← ps, hM', Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun α _ => by simp [mul_assoc]
  have k2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof (k := a) key
  filter_upwards [BaseChangeAndInduction.ae_tw S.glob A η, k2] with v e1 e2
  have e3 := e2 (ptV a v).max
  rw [ka.place_point_of_place] at e3
  rw [e1, e3]

theorem hasFr_of_weakBaseChange {ι : Ql l ≃+* ℂ} {m : ℕ} {T : Rep m (Ql l)} {e : ℤ} {A : Isob K} {A' : Isob K'} (h : K ≤ K')
    (rT : AutomorphicRepresentationsGL.IsRepQ (Gal K) T) (f : AutomorphicRepresentationsGL.HasFr K ι T (tI A e)) (b : WBC h A A') : AutomorphicRepresentationsGL.HasFr K' ι T (tI A' e) := by
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps m l K ι T _ inferInstance rT f
  refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps m l K' ι T _ inferInstance (isRepQ_mono_subgroup (Gal_anti h) rT) (F.2.2.2.1 K' h inferInstance)).2.1 _ ?_
  refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance b).mono fun P hP H => ?_
  have a3 : satI A' (pt K' P hP).v = (satI A (und h (pt K' P hP).v)).map (· ^ fd h (pt K' P hP).v) := H hP
  rw [ka.under_place_point, ka.fd_pt] at a3
  have := hP
  obtain ⟨f', -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
  have e1 : ∀ α : ℂ, (sq K P e * α) ^ f' = sq K' P e * α ^ f' := fun α => by
    rw [mul_pow, sq_pow hq hP]
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq] at a3 ⊢
  rw [tI, tI, dif_pos hP, dif_pos hP, a3, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun α _ => e1 α


theorem ipI_eq_relIndex_mul_of_weakBaseChange (S : da.Sp) (t : FieldTower₃ K K') (h : K ≤ K') {ι : Ql l ≃+* ℂ} {m : ℕ} {T : Rep m (Ql l)} {e : ℤ}
    (rT : AutomorphicRepresentationsGL.IsRepQ (Gal K) T) (h0 : ∀ g ∈ Gal K, g ∉ Gal K' → (T g).val.trace = 0) {A : Isob K} {A' : Isob K'}
    (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (f : AutomorphicRepresentationsGL.HasFr K ι T (tI A e)) (b : WBC h A A') :
    ipI A' A' = (Gal K').relIndex (Gal K) * ipI A A := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => AutomorphicRepresentationsGL.IsRepQ (Gal a) T → (∀ g ∈ Gal a, g ∉ Gal K' → (T g).val.trace = 0) →
      ∀ {A : Isob a}, AutomorphicTensorProduct.Unit A → AutomorphicRepresentationsGL.HasFr a ι T (tI A e) → WBC h A A' → ipI A' A' = (Gal K').relIndex (Gal a) * ipI A A)
    (fun _ _ A uA _ b => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih rT h0 A uA f b => ?_) t h rT h0 uA f b
  · rw [da.weakBaseChange_unique₃ S uA' uA b (da.weakBaseChange_refl _ _), Subgroup.relIndex_self, one_mul]
  · obtain ⟨A₁, uA₁, b₁, -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
    obtain ⟨A₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t h A₁ uA₁
    obtain rfl := da.weakBaseChange_unique₃ S uA' u₃ b (da.weakBaseChange_trans S b₁ b₃)
    have st' := tw_stab S C st.2.2.1 uA rT f fun g hg hn => h0 g hg fun m => hn (Gal_anti h m)
    rw [ih (isRepQ_mono_subgroup (Gal_anti C.le) rT) (fun g hg hn => h0 g (Gal_anti C.le hg) hn) uA₁ (hasFr_of_weakBaseChange C.le rT f b₁) b₃,
      isobaricInner_baseChange_of_twist_eq S C st.2.2.1 uA uA₁ b₁ st', ← Subgroup.relIndex_mul_relIndex _ _ _ (Gal_anti h) (Gal_anti C.le),
      rel_step C st.2.2.1, mul_assoc]

lemma isobaricTrace_sum {I : Type} (s : Finset I) (A : I → Isob K) (e : ℤ) {P : Ideal Zb} (hP : P.IsMaximal) :
    tI (∑ i ∈ s, A i) e P = ∑ i ∈ s, tI (A i) e P := by
  simp only [tI, dif_pos hP, da.satake_isobaric_sum₂, da.multiset_map_finset_sum₂₃]

theorem dec (S : da.Sp) (N : da.Nor L₂ Mt) (h1 : ∀ j, σ j ∈ Gal L₂) (h2 : ∀ g ∈ Gal L₂, ∃! j, (σ j)⁻¹ * g ∈ Gal Mt)
    {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)} {R : Rep n (Ol l)} (I : TensorProductLifting.IsInd L₂ Mt σ θ W) (le : L₂ ≤ Mt)
    (rR : IsRep (Gal Mt) R) (rW : IsRep (Gal Mt) W) {κ : Hecke Mt} (uκ : BaseChangeAndInduction.UH κ) {ι : Ql l ≃+* ℂ} {e e' : ℤ} (aκ : PolarisedDeformation.IsAttachedIntegerExponent κ.cusp ι e' (c1 θ))
    {A₀ C₀ : Isob Mt} (uA : AutomorphicTensorProduct.Unit A₀) (uC : AutomorphicTensorProduct.Unit C₀) (fA : AutomorphicRepresentationsGL.HasFr Mt ι (gen R) (tI A₀ e))
    (fC : AutomorphicRepresentationsGL.HasFr Mt ι (gen (tn R W)) (tI C₀ (e + 2 * e'))) : C₀ = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀ := by
  obtain ⟨r1, -, f1⟩ := ka.isAttachedIntegerExponent_iff.1 aκ
  have uj : ∀ j, BaseChangeAndInduction.UH (kj κ σ j) := fun j x => uκ _
  have uB : AutomorphicTensorProduct.Unit (∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀) := da.unit_sum _ fun j _ => BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist (uj j) uA
  have rq := AutomorphicRepresentationsGL.isRep_genericFibre r1
  have fj : ∀ j, AutomorphicRepresentationsGL.HasFr Mt ι (fun g => gen (c1 θ) ((σ j)⁻¹ * g * ((σ j)⁻¹)⁻¹)) (ka.tF (kj κ σ j).cusp e') := fun j => by
    have := hasFrobenius_conj S.glob N (inv_mem (h1 j)) one_pos rq f1
    rwa [LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp] at this
  have key : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, tI C₀ (e + 2 * e') P = tI (∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀) (e + 2 * e') P := by
    refine (((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and fA fC).and (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.all Finset.univ fun j => fj j)).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance
      (eventually_all.2 fun j => sat_tens S.glob A₀ (kj κ σ j)))).mono fun P hP' H hP => ?_
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := H
    have := hP
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob Mt P
    have a4 : ∀ j, satI _ (pt Mt P hP).v = AutomorphicTensorProduct.tens (satI A₀ (pt Mt P hP).v) (satI {cf (kj κ σ j).cusp one_pos} (pt Mt P hP).v) := a4 hP
    have e1 : tI (∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀) (e + 2 * e') P = ∑ j, AutomorphicTensorProduct.tens (tI A₀ e P) (ka.tF (kj κ σ j).cusp e' P) := by
      rw [isobaricTrace_sum _ _ _ hP]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tI, tI, ka.tF, dif_pos hP, dif_pos hP, dif_pos hP, a4 j, ka.tens_map, ka.satake_isobaric_singleton, sq_add Mt hP, sq_two]
    rw [e1]
    refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
    have hφ' := inv_mem hφ.1
    have hg : φ⁻¹ ^ m ∈ Gal Mt := pow_mem hφ' m
    have rT := AutomorphicRepresentationsGL.isRep_genericFibre (ka.isRep_tensorRep rR rW)
    have t1 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a2.2 φ hφ) m
    have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ) m
    rw [← Units.val_pow_eq_pow_val, ← rT.1.pow hφ'] at t1
    rw [← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre rR).1.pow hφ'] at t2
    rw [← t1, da.multiset_map_finset_sum₂₃, Multiset.sum_sum]
    simp only [ka.psum_tens, ← t2]
    have t3 : ∀ j, ((ka.tF (kj κ σ j).cusp e' P).map (· ^ m)).sum = ι ((θ ((σ j)⁻¹ * φ⁻¹ ^ m * σ j) : Ol l) : Ql l) := fun j => by
      have y : (σ j)⁻¹ * φ⁻¹ * ((σ j)⁻¹)⁻¹ ∈ Gal Mt := N _ (inv_mem (h1 j)) _ hφ'
      have t := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom ((a3 j (Finset.mem_univ _)).2 φ hφ) m
      rw [← Units.val_pow_eq_pow_val, ← rq.1.pow y, conj_pow, inv_inv] at t
      rw [← t, Matrix.trace_fin_one, quotientKrullDim.c1_val]
      rfl
    simp only [t3]
    have t4 : (gen (tn R W) (φ⁻¹ ^ m)).val.trace = (gen R (φ⁻¹ ^ m)).val.trace * (gen W (φ⁻¹ ^ m)).val.trace := by
      rw [kf.generic_tensorRep, ka.tensorRep_val₃, ka.trace_kr₂]
    rw [t4, da.ind_diag N le h1 h2 I hg, Matrix.trace_diagonal, map_mul, map_sum, Finset.mul_sum]
    rfl
  refine S.smo _ _ _ uC uB ?_
  filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof (k := Mt) key] with v H
  have H' := H (ptV Mt v).max
  rw [tI, tI, dif_pos (ptV Mt v).max, dif_pos (ptV Mt v).max, ka.place_point_of_place] at H'
  exact Multiset.map_injective (mul_right_injective₀ (sq_ne Mt (ptV Mt v).max (e + 2 * e'))) H'

lemma tI_singleton {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (e : ℤ) : tI {cf π hn} e = tF π e := by
  funext P
  by_cases hP : P.IsMaximal
  · rw [tI, tF, dif_pos hP, dif_pos hP, ka.satake_isobaric_singleton]
  · rw [tI, tF, dif_neg hP, dif_neg hP]

lemma hasFr_of_isAttachedHalfExponent {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (hn : 0 < n) {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)}
    (h : IsAttachedHalfExponent π ι e R) : AutomorphicRepresentationsGL.HasFr K ι (gen R) (tI {cf π hn} e) := by
  rw [tI_singleton]; exact (isAttachedHalfExponent_iff.1 h).2.2

lemma tI_eq_sum_tF {K : Fld} [NumberField K] {m : ℕ} {C : Isob K} {p : Fin m → AutomorphicTensorProduct.CF K} {q : Fin m → Cusp K (Fin n)} (hn : 0 < n)
    (ep : C = Finset.univ.val.map p) (hq : ∀ j, p j = cf (q j) hn) (e : ℤ) {P : Ideal Zb} (hP : P.IsMaximal) :
    tI C e P = ∑ j, tF (q j) e P := by
  have : C = ∑ j, ({cf (q j) hn} : Isob K) := by
    rw [ep, sum_single, show p = fun j => cf (q j) hn from funext hq]
  rw [this, isobaricTrace_sum _ _ _ hP]
  exact Finset.sum_congr rfl fun j _ => congrFun (tI_singleton _ hn e) P

theorem attached_untwist_of_trace_eq (S : da.Sp) (hn : 0 < n) {ι : Ql l ≃+* ℂ} {e e' : ℤ} {q : Cusp Mt (Fin n)} {Q : Hecke Mt} {U : Rep n (Ql l)}
    {ρ : Rep n (Ol l)} {θ₀ : G → (Ol l)ˣ} (rU : AutomorphicRepresentationsGL.IsRepQ (Gal Mt) U) (fU : AutomorphicRepresentationsGL.HasFr Mt ι U (tF q (e + 2 * e')))
    (rρ : IsRep (Gal Mt) ρ) (hθ : IsHom (Gal Mt) (gen (c1 θ₀))) (iT : Irr (Gal Mt) (gen (TensorProductLifting.tw ρ θ₀)))
    (hT : IsHom (Gal Mt) (gen (TensorProductLifting.tw ρ θ₀))) (tr : ∀ g ∈ Gal Mt, (U g).val.trace = (gen (TensorProductLifting.tw ρ θ₀) g).val.trace)
    (fQ : AutomorphicRepresentationsGL.HasFr Mt ι (gen (c1 θ₀)) (ka.tF Q.cusp e')) : IsAttachedHalfExponent (q.tw (Q.pow (-1))) ι e ρ := by
  set Ψ := q.tw (Q.pow (-1)) with hΨ
  have eq : Ψ.tw Q = q := tw_inv_tw q Q
  have iU := ka.irr_of_tr hn rU.1 hT iT tr
  have iso : Iso (Gal Mt) U (gen (TensorProductLifting.tw ρ θ₀)) := brauer_nesbitt hn rU.1 hT iU iT tr
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l Mt ι U _ inferInstance rU fU
  have fT := F.1 _ iso
  have un : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => Unram Mt P (gen ρ) := (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and fT fQ).mono fun P hP H g hg => by
    obtain ⟨a1, a2⟩ := H
    have t1 := a1.1 g hg
    have t2 := a2.1 g hg
    have c0 : ((θ₀ g : Ol l) : Ql l) = 1 := by
      have := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) t2
      simpa [quotientKrullDim.c1_val] using this
    refine Units.ext ?_
    have := congrArg Units.val t1
    rw [hu.gen_tw_val, c0, one_smul] at this
    exact this
  obtain ⟨t, ft, -⟩ := AutomorphicRepresentationsGL.exists_fr WeilDeligneTheory.weil inferInstance ι (AutomorphicRepresentationsGL.isRep_genericFibre rρ).1 un
  refine isAttachedHalfExponent_iff.2 ⟨rρ, ka.sph_AE _, ?_⟩
  refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l Mt ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rρ) ft).2.1 _ ?_
  refine (((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and ft fT).and fQ).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (sat_tens S.glob {cf Ψ hn} Q))).mono fun P hP' H => ?_
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := H
  have hP := hP'
  have := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob Mt P
  have a4 : satI {cf (Ψ.tw Q) hn} (pt Mt P hP).v = AutomorphicTensorProduct.tens (satI {cf Ψ hn} (pt Mt P hP).v) (satI {cf Q.cusp one_pos} (pt Mt P hP).v) := a4 hP
  have a5 : AutomorphicTensorProduct.sat (q.loc (pt Mt P hP).v) = AutomorphicTensorProduct.tens (AutomorphicTensorProduct.sat (Ψ.loc (pt Mt P hP).v)) (AutomorphicTensorProduct.sat (Q.cusp.loc (pt Mt P hP).v)) := by
    rw [ka.satake_isobaric_singleton, ka.satake_isobaric_singleton, ka.satake_isobaric_singleton, eq] at a4
    exact a4
  have e1 : tF q (e + 2 * e') P = AutomorphicTensorProduct.tens (tF Ψ e P) (ka.tF Q.cusp e' P) := by
    rw [tF, tF, ka.tF, dif_pos hP, dif_pos hP, dif_pos hP, ka.tens_map, a5, sq_add Mt hP, sq_two]
  refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
  have hφ' := inv_mem hφ.1
  have t1 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ) m
  have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a2.2 φ hφ) m
  have t3 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a3.2 φ hφ) m
  rw [← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre rρ).1.pow hφ'] at t1
  rw [← Units.val_pow_eq_pow_val, ← hT.pow hφ', e1, ka.psum_tens, hu.gen_tw_val, Matrix.trace_smul, smul_eq_mul, map_mul] at t2
  rw [← Units.val_pow_eq_pow_val, ← hθ.pow hφ', Matrix.trace_fin_one, quotientKrullDim.c1_val] at t3
  rw [t3] at t2
  have z : ((ka.tF Q.cusp e' P).map (· ^ m)).sum ≠ 0 := by
    rw [← t3]
    exact fun h0 => (θ₀ (φ⁻¹ ^ m)).ne_zero (Subtype.ext (ι.injective (h0.trans (map_zero _).symm)))
  rw [← t1]
  exact mul_right_cancel₀ z (by rw [mul_comm]; exact t2)
end AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
