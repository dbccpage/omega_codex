import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.QuotientFibres
import Gln.ArtinConjecture.GaloisFields.Families.ControlTheorem.IntegralFormTensorSpan
set_option autoImplicit false
open scoped Classical
open Module
noncomputable section
namespace ArtinGaloisProofs.LatticeProjectionDescent
open ArtinGalois.Fam ArtinGaloisProofs.CoefficientLatticeFiniteness
open DworkFamily.St (Ql)

variable {B : Base} {c : Coef B}

lemma exists_proj {V ι : Type} [AddCommGroup V] [Module (Ql B.p) V] [Fintype ι] (b : Basis ι (Ql B.p) V)
    (s : Finset V) (hs : ∀ x ∈ s, ∀ k, b.repr x k ∈ CoeffIntegerSubring c) :
    ∃ P : V →ₗ[Ql B.p] V, (∀ y, P y ∈ Submodule.span (Ql B.p) (s : Set V)) ∧
      (∀ k l, b.repr (P (b k)) l ∈ CoeffIntegerSubring c) ∧ ∀ y ∈ Submodule.span (Ql B.p) (s : Set V), P y = y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, fun y hy => by simp_all⟩
  | insert x s hxs ih =>
    obtain ⟨P, hP1, hP2, hP3⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    have hle : Submodule.span (Ql B.p) (s : Set V) ≤ Submodule.span (Ql B.p) ((insert x s : Finset V) : Set V) :=
      Submodule.span_mono (by simp)
    have hx : x ∈ Submodule.span (Ql B.p) ((insert x s : Finset V) : Set V) :=
      Submodule.subset_span (by simp)
    have hcoord : ∀ l, b.repr (P x) l ∈ CoeffIntegerSubring c := by
      intro l
      rw [← b.sum_repr x, map_sum, map_sum, Finsupp.finsetSum_apply]
      refine sum_mem fun k _ => ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_mem (hs x (Finset.mem_insert_self x s) k) (hP2 k l)
    have hd : ∀ l, b.repr (x - P x) l ∈ CoeffIntegerSubring c := fun l => by
      rw [map_sub, Finsupp.sub_apply]
      exact sub_mem (hs x (Finset.mem_insert_self x s) l) (hcoord l)
    by_cases hz : x - P x = 0
    · refine ⟨P, fun y => hle (hP1 y), hP2, fun y hy => ?_⟩
      have : Submodule.span (Ql B.p) ((insert x s : Finset V) : Set V) ≤ Submodule.span (Ql B.p) (s : Set V) := by
        refine Submodule.span_le.2 ?_
        intro z hz'
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz') with h | h
        · rw [h, sub_eq_zero.1 hz]; exact hP1 x
        · exact Submodule.subset_span h
      exact hP3 y (this hy)
    · haveI : Nonempty ι := by
        by_contra h
        exact hz (b.ext_elem fun k => (h ⟨k⟩).elim)
      obtain ⟨j, hj⟩ := Finite.exists_max fun k => (Valued.v : Valuation (Ql B.p) NNReal) (b.repr (x - P x) k)
      have ha : b.repr (x - P x) j ≠ 0 := by
        intro h0
        refine hz (b.ext_elem fun k => ?_)
        have h1 := hj k
        simp only [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h1
        rw [h1, map_zero, Finsupp.zero_apply]
      generalize hw : (b.repr (x - P x) j)⁻¹ • (x - P x) = w
      have hwO : ∀ l, b.repr w l ∈ CoeffIntegerSubring c := by
        intro l
        rw [← hw, map_smul, Finsupp.smul_apply, smul_eq_mul, inv_mul_eq_div]
        refine (ArtinGaloisProofs.WeightLatticeComparison.mem_O c _).2 ⟨div_mem ((ArtinGaloisProofs.WeightLatticeComparison.mem_O c _).1 (hd l)).1
          ((ArtinGaloisProofs.WeightLatticeComparison.mem_O c _).1 (hd j)).1, ?_⟩
        rw [map_div₀]
        exact div_le_one_of_le₀ (hj l) zero_le
      have hwj : b.coord j w = 1 := by
        rw [Basis.coord_apply, ← hw, map_smul, Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ ha]
      have hPw : P w = 0 := by
        rw [← hw, LinearMap.map_smul, LinearMap.map_sub, hP3 _ (hP1 x), sub_self, smul_zero]
      have hwS : w ∈ Submodule.span (Ql B.p) ((insert x s : Finset V) : Set V) := by
        rw [← hw]; exact Submodule.smul_mem _ _ (sub_mem hx (hle (hP1 x)))
      obtain ⟨P', hP'⟩ : ∃ P' : V →ₗ[Ql B.p] V, ∀ u, P' u = P u + b.repr (u - P u) j • w :=
        ⟨P + ((b.coord j).comp ((LinearMap.id : V →ₗ[Ql B.p] V) - P)).smulRight w, fun u => rfl⟩
      refine ⟨P', fun y => ?_, fun k l => ?_, fun y hy => ?_⟩
      · rw [hP']
        exact add_mem (hle (hP1 y)) (Submodule.smul_mem _ _ hwS)
      · simp only [hP', map_add, map_smul, map_sub, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.sub_apply, smul_eq_mul, Basis.repr_self]
        refine add_mem (hP2 k l) (mul_mem (sub_mem ?_ (hP2 k j)) (hwO l))
        rw [Finsupp.single_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _
      · refine LinearMap.eqOn_span (g := LinearMap.id) ?_ hy
        intro z hz'
        have e1 : ∀ u ∈ Submodule.span (Ql B.p) (s : Set V), P' u = u := fun u hu => by
          simp [hP', hP3 u hu]
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz') with h | h
        · have e2 : P x + b.repr (x - P x) j • w = x := by
            rw [← hw, smul_smul, mul_inv_cancel₀ ha, one_smul, add_sub_cancel]
          have e3 : P' w = w := by
            rw [hP', hPw, sub_zero, zero_add, show b.repr w j = 1 from hwj, one_smul]
          show P' z = z
          rw [h]
          conv_lhs => rw [← e2]
          rw [LinearMap.map_add, LinearMap.map_smul, e1 _ (hP1 x), e3, e2]
        · exact e1 z (Submodule.subset_span h)

variable {D : Datum B}

lemma proj_lat (W0 : BasicWeightData D) (c : Coef B) :
    ∃ P : TensorPowerDetModel (Ql B.p) D.N W0.m →ₗ[Ql B.p] TensorPowerDetModel (Ql B.p) D.N W0.m,
      (∀ k, P (bT (Ql B.p) D.N W0.m k) ∈ W0.lat (CoeffIntegerSubring c)) ∧ ∀ y ∈ W0.S, P y = y := by
  let T : Set (TensorPowerDetModel (Ql B.p) D.N W0.m) := {x | x ∈ W0.S ∧ x ∈ TensorPowerLattice (Ql B.p) D.N W0.m (CoeffIntegerSubring c)}
  haveI : Module.Finite (Ql B.p) (TensorPowerDetModel (Ql B.p) D.N W0.m) := Module.Finite.of_basis (bT (Ql B.p) D.N W0.m)
  obtain ⟨t, ht, htsp, hli⟩ := exists_linearIndependent (Ql B.p) T
  have hfin : t.Finite := LinearIndependent.setFinite hli
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_proj (c := c) (bT (Ql B.p) D.N W0.m) hfin.toFinset
    (fun x hx k => bT_repr_mem_of_mem_tensorPowerLattice _ (ht (hfin.mem_toFinset.1 hx)).2 k)
  rw [hfin.coe_toFinset] at hP1 hP3
  have hS : Submodule.span (Ql B.p) t ≤ W0.S := Submodule.span_le.2 fun y hy => (ht hy).1
  refine ⟨P, fun k => Submodule.subset_span ⟨hS (hP1 _), ArtinGaloisProofs.WeightLatticeComparison.int_of_coord _ (hP2 k)⟩, fun y hy => hP3 y ?_⟩
  rw [htsp]
  have h := ArtinGaloisProofs.WeightLatticeComparison.S_le_span W0 (CoeffIntegerSubring c) hy
  refine (Submodule.span_le.2 ?_) h
  exact (Submodule.span_le (p := (Submodule.span (Ql B.p) T).restrictScalars (CoeffIntegerSubring c))).2 Submodule.subset_span

lemma galoisClosure_le_coefficientField (hK : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) {y : Ql B.p} (hy : y ∈ CoefficientGaloisClosure D c) : y ∈ c.Ep := by
  have h0 : M0 D c ≤ ⊥ := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro z hz
    obtain ⟨i, k, rfl⟩ := Set.mem_iUnion.1 hz
    exact IntermediateField.mem_bot.2 ⟨⟨_, hK i.res _⟩, rfl⟩
  have h1 : CoefficientGaloisClosure D c ≤ ⊥ := by
    unfold CoefficientGaloisClosure
    refine normalClosure_le_iff.2 fun φ => ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨e, he⟩ := IntermediateField.mem_bot.1 (h0 u.2)
    refine IntermediateField.mem_bot.2 ⟨e, ?_⟩
    have hu : u = algebraMap c.Ep (M0 D c) e := Subtype.ext he.symm
    show _ = φ u
    rw [hu, φ.commutes]
  obtain ⟨e, he⟩ := IntermediateField.mem_bot.1 (h1 hy)
  rw [← he]
  exact e.2

lemma bV_eq_tprod_bT (W0 : BasicWeightData D) (K : Fac D → ∀ j : Fin W0.m ⊕ Unit, κ D.N j) :
    bV W0 K = (PiTensorProduct.tprod (Ql B.p) (fun i => bT (Ql B.p) D.N W0.m (K i)) : AmbientWeightTensorSpace (WFb W0)) :=
  Basis.piTensorProduct_apply (fun _ : Fac D => bT (Ql B.p) D.N W0.m) K

theorem Vlam_eq_descendedBasicLattice (W0 : BasicWeightData D) (hK : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) :
    WeylModuleLattice (CoeffIntegerSubring c) (WFb W0) = DescendedBasicLattice c W0 := by
  haveI := Fintype.ofFinite (Fac D)
  apply le_antisymm
  · intro x hx
    refine Submodule.subset_span ⟨?_, fun s f hf => ?_⟩
    · have hO : ∀ y ∈ CoeffIntegerSubring c, y ∈ Zbp B := fun y hy => ((ArtinGaloisProofs.WeightLatticeComparison.mem_O c y).1 hy).2
      have hT : ∀ z ∈ TensorPowerLattice (Ql B.p) D.N W0.m (CoeffIntegerSubring c), z ∈ TensorPowerLattice (Ql B.p) D.N W0.m (Zbp B) := fun z hz =>
        ArtinGaloisProofs.WeightLatticeComparison.int_of_coord _ fun k => hO _ (bT_repr_mem_of_mem_tensorPowerLattice _ hz k)
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, hg, rfl⟩ := hy
        refine Submodule.subset_span ⟨g, fun i => Submodule.subset_span ⟨?_, hT _ ?_⟩, rfl⟩
        · exact (Submodule.span_le (p := W0.S.restrictScalars (CoeffIntegerSubring c))).2 (fun z hz => hz.1) (hg i)
        · exact (Submodule.span_le (p := TensorPowerLattice (Ql B.p) D.N W0.m (CoeffIntegerSubring c))).2 (fun z hz => hz.2) (hg i)
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul a y _ hy => exact Submodule.smul_mem _ (⟨a, hO _ a.2⟩ : Zbp B) hy
    · have hs : ∀ y ∈ CoefficientGaloisClosure D c, s y = y := fun y hy => s.commutes ⟨y, galoisClosure_le_coefficientField hK hy⟩
      have hb : ∀ K, f (bV W0 K) = bV W0 K := by
        intro K
        have hr : ∀ i, (bT (Ql B.p) D.N W0.m (K i)) ∈ Submodule.span ℚ (rationalPureTensors (Ql B.p) D.N W0.m) := fun i =>
          tensorPowerLattice_le _ _ _ (ArtinGaloisProofs.WeightLatticeComparison.bT_mem_tensorPowerLattice (algebraMap ℚ (Ql B.p)).range (K i))
        rw [bV_eq_tprod_bT]
        exact (gal_rat hf _ hr).trans (congrArg _ (funext fun i => by rw [act_fix c hs i]))
      conv_lhs => rw [← (bV W0).sum_repr x]
      conv_rhs => rw [← (bV W0).sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [hf.1, hb K]
      congr 1
      exact s.commutes ⟨_, ((ArtinGaloisProofs.WeightLatticeComparison.mem_O c _).1 (ArtinGaloisProofs.WeightLatticeComparison.piTensorStandardBasis_repr_mem _ (WFb W0) hx K)).1⟩
  · refine Submodule.span_le.2 ?_
    rintro x ⟨hx, hinv⟩
    obtain ⟨P, hP1, hP2⟩ := proj_lat W0 c
    let Q : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0) := PiTensorProduct.map fun _ : Fac D => P
    have hQ : Q x = x := by
      clear hinv
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, hg, rfl⟩ := hy
        refine (PiTensorProduct.map_tprod _ _).trans (congrArg _ (funext fun i => hP2 _ ?_))
        exact (Submodule.span_le (p := W0.S.restrictScalars (Zbp B))).2 (fun z hz => hz.1) (hg i)
      | zero => exact map_zero _
      | add y z _ _ hy hz => rw [map_add, hy, hz]
      | smul a y _ hy => rw [Subring.smul_def, map_smul, hy]
    have e : Q x = ∑ K, (bV W0).repr x K • Q (bV W0 K) := by
      conv_lhs => rw [← (bV W0).sum_repr x]
      rw [map_sum]
      simp only [map_smul]
    show x ∈ WeylModuleLattice (CoeffIntegerSubring c) (WFb W0)
    rw [← hQ, e]
    refine Submodule.sum_mem _ fun K _ => ?_
    have hc : (bV W0).repr x K ∈ CoeffIntegerSubring c :=
      (ArtinGaloisProofs.WeightLatticeComparison.mem_O c _).2 ⟨galoisClosure_le_coefficientField hK (coord_mem hinv K), bV_repr_mem_Zbp_of_mem_Vlam hx K⟩
    refine Submodule.smul_mem (WeylModuleLattice (CoeffIntegerSubring c) (WFb W0)) (⟨_, hc⟩ : CoeffIntegerSubring c) (Submodule.subset_span
      ⟨fun i => P (bT (Ql B.p) D.N W0.m (K i)), fun i => hP1 _, ?_⟩)
    rw [bV_eq_tprod_bT]
    exact PiTensorProduct.map_tprod _ _

lemma tw_congr {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {L1 L2 : Submodule c.O (AmbientWeightTensorSpace W)} (h : L1 = L2) (R : Type) [CommRing R]
    [Algebra c.O R] :
    ∃ e : MaW D c L1 R ≃ₗ[R] MaW D c L2 R, ∀ (c' : ℕ) (u : LevelSubgroup D 0 c'),
      e.toLinearMap ∘ₗ twAct L1 R (fun u : LevelSubgroup D 0 c' => pPart D u.1) (fun _ => 1) u =
        twAct L2 R (fun u : LevelSubgroup D 0 c' => pPart D u.1) (fun _ => 1) u ∘ₗ e.toLinearMap := by
  subst h
  exact ⟨LinearEquiv.refl R _, fun c' u => rfl⟩

end ArtinGaloisProofs.LatticeProjectionDescent

namespace ArtinGalois.Fam

theorem descA_holds : DescendedLatticeAgrees := by
  unfold DescendedLatticeAgrees
  intro _ _ _ _ B D c W0 C _ _ χ f0 _ hK _ _ _ I _ _ _ W ε εA cc U Uw _ _ m R _ _ φR _
  exact ArtinGaloisProofs.LatticeProjectionDescent.tw_congr (ArtinGaloisProofs.LatticeProjectionDescent.Vlam_eq_descendedBasicLattice W0 hK.2) R

end ArtinGalois.Fam
