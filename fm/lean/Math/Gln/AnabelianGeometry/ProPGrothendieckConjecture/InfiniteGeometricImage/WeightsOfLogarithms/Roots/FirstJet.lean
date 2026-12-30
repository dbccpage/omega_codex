import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.RootCocycle
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology

noncomputable section
namespace ProPGrothendieck.SO.F
open Module MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.U Filter Topology Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U B : Subgroup Y.Q}
def trE {I : Type} [Fintype I] (w : I → ℂ_[p]) : MvPowerSeries I ℤ_[p] →+* DualNumber ℂ_[p] where
  toFun f := .inl (zC p (constantCoeff f)) + .inr (∑ i, zC p (coeff (.single i 1) f) * w i)
  map_one' := by classical exact TrivSqZeroExt.ext (by simp) (by simp [coeff_one])
  map_zero' := by simp
  map_add' _ _ := TrivSqZeroExt.ext (by simp) (by simp [add_mul, Finset.sum_add_distrib])
  map_mul' f g := TrivSqZeroExt.ext (by simp) (by
    simp [mvPowerSeries_coeff_single_one_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring)
theorem continuous_first_jet_evaluation {I : Type} [Fintype I] (w : I → ℂ_[p]) : Continuous (trE w) := (TrivSqZeroExt.continuous_inl.comp (SurfaceActionWeightCriterion.continuous_zC.comp (WithPiTopology.continuous_constantCoeff _))).add
  (TrivSqZeroExt.continuous_inr.comp (continuous_finsetSum _ fun _ _ => (SurfaceActionWeightCriterion.continuous_zC.comp (WithPiTopology.continuous_coeff _ _)).mul continuous_const))
theorem tr_f {I : Type} [Fintype I] (w : I → ℂ_[p]) (f) : (trE w f).fst = zC p (constantCoeff f) ∧ (trE w f).snd = ∑ i, zC p (coeff (.single i 1) f) * w i := by simp [trE]
omit [Fact p.Prime] in
theorem dualNumber_log_derivative_mul {K : Type} [Field K] {a b : DualNumber K} (h : a.fst ≠ 0) (k : b.fst ≠ 0) : (a * b).snd / (a * b).fst = a.snd / a.fst + b.snd / b.fst := by
  rw [DualNumber.snd_mul, TrivSqZeroExt.fst_mul]; field_simp; ring
theorem tr_l {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) (a b : U) (m n : ℕ) : l (a ^ m * (b ^ n)⁻¹ : U) = m * l a - n * l b := by
  have := h.2.2 _ (a ^ m * (b ^ n)⁻¹).2 _ (b ^ n).2
  rw [← Subgroup.coe_mul, inv_mul_cancel_right, Subgroup.coe_pow, Subgroup.coe_pow, u_n h a.2, u_n h b.2, nsmul_eq_mul, nsmul_eq_mul] at this
  exact eq_sub_of_add_eq this.symm
theorem tr_set (o : IsOpen (U : Set Y.Q)) (st : IsSaturatedLatticePreimage U B) : ∃ (n : ℕ) (ψ : U →* MvPowerSeries (Unit × Fin n) ℤ_[p]) (z : _ → U), Continuous ψ ∧ (∀ i, ψ (z i) = 1 + X i) ∧ B.subgroupOf U ≤ ψ.ker ∧
    (∀ H : Subgroup U, IsClosed (H : Set U) → B.subgroupOf U ≤ H → (∀ i, z i ∈ H) → ∀ y, y ∈ H) ∧ ∀ a : Unit × Fin n → ℤ_[p], ∃ y : U, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → l y = ∑ i, zC p (a i) * l (z i) := by
  classical
  obtain ⟨h, x, χ, u⟩ := u_as universalStatement_holds Y U o
  have ub := ub_of_uv proP_surfaceGroup₂ u
  have := ub.1
  obtain ⟨L, l1, l2, -, -, l5⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p U h _ _ ub.2.2.1 u.2.1
  rw [Sum.elim_comp_inl_inr] at l1
  have l4 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → ∀ y : U, l y = ∑ i, zC p (L i y).toAdd * l (x i) := fun l a => mem_closed_subgroup_of_generators_mem₄ ub (MonoidHom.eqLocus (.mk' (fun y => ofAdd (l y)) fun u v => a.2.2 _ u.2 _ v.2)
    (.mk' (fun y => ofAdd (∑ i, zC p (L i y).toAdd * l (x i))) fun u v => by simp [add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type, -ofAdd_sum])) (isClosed_eq (X := ℂ_[p]) (g := fun y => ∑ i, zC p (L i y).toAdd * l (x i)) (a.1.comp continuous_subtype_val)
      (continuous_finsetSum _ fun i _ => (SurfaceActionWeightCriterion.continuous_zC.comp (l1 i).1).mul continuous_const)) fun i => congrArg ofAdd (by simp [(l1 _).2, apply_ite (zC p), -Fintype.sum_sum_type])
  let S : Submodule ℤ_[p] (Fin h ⊕ Fin h → ℤ_[p]) := ⟨⟨⟨{v | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → ∑ i, zC p (v i) * l (x i) = 0}, fun a b l c d => by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a l c d, b l c d, add_zero]⟩, by simp⟩, fun c v a l d e => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a l d e, mul_zero]⟩
  have : Module.IsTorsionFree ℤ_[p] (_ ⧸ S) := .of_smul_eq_zero fun c => (Submodule.mkQ_surjective S).forall.2 fun v z => or_iff_not_imp_left.2 fun c0 => (Submodule.Quotient.mk_eq_zero _).2 fun l d e => by
    have := (Submodule.Quotient.mk_eq_zero S).1 z l d e
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (by rwa [← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero])
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p]) (M := _ ⧸ S)
  obtain ⟨π, cπ, sπ, kπ⟩ : ∃ π : U →* Fin n → Multiplicative ℤ_[p], Continuous π ∧ Function.Surjective π ∧ B.subgroupOf U = π.ker := ⟨.mk' (fun y => (b.equivFun.toLinearMap ∘ₗ S.mkQ) fun i => (L i y).toAdd)
    fun u v => (congrArg _ (funext fun i => map_mul (L i) u v)).trans (map_add (b.equivFun.toLinearMap ∘ₗ S.mkQ) (fun i => (L i u).toAdd) fun i => (L i v).toAdd), (b.equivFun.toLinearMap ∘ₗ S.mkQ).continuous_on_pi.comp (continuous_pi fun i => continuous_toAdd.comp (l1 i).1),
    (b.equivFun.surjective.comp (Submodule.mkQ_surjective S)).comp (f := fun y i => (L i y).toAdd) fun v => (l2 v).imp fun _ => funext, Subgroup.ext fun y => (st y).trans ((and_iff_right y.2).trans
      (.trans (.trans (forall₂_congr fun l a => by rw [l4 l a]) (Submodule.Quotient.mk_eq_zero S).symm) b.equivFun.map_eq_zero_iff.symm))⟩
  obtain ⟨f, uz⟩ := monicFamily_exists_ub (p := p)
  obtain ⟨χ', w⟩ := exists_isUniversalCharacterBasis_pi uz (Fin n)
  choose z hz using fun i : Unit × Fin n => sπ (Pi.mulSingle i.2 (ofAdd 1))
  have dn : ∀ H : Subgroup U, IsClosed (H : Set U) → B.subgroupOf U ≤ H → (∀ i, z i ∈ H) → ∀ y, y ∈ H := fun H c l m y => (Subgroup.comap_map_eq_self (kπ.ge.trans l)).le
    (mem_closed_subgroup_of_generators_mem₄ w (H.map π) (cπ.isClosedMap _ c) (fun i => ⟨_, m i, by convert hz i; skip⟩) _)
  refine ⟨n, χ'.comp π, z, w.2.2.2.1.comp cπ, fun i => by rw [← w.2.2.2.2.1 i, MonoidHom.comp_apply, hz]; congr!, fun y m => show χ' (π y) = 1 by rw [kπ.le m, map_one], dn, fun a => (sπ fun i => ofAdd (a ((), i))).imp fun y e l h k => ?_⟩
  refine (dn (MonoidHom.eqLocus (.mk' (fun y => ofAdd (l y)) fun u v => h.2.2 _ u.2 _ v.2) (.mk' (fun y => ofAdd (∑ i, zC p (π y i.2).toAdd * l (z i))) fun u v => by simp [add_mul, Finset.sum_add_distrib, -ofAdd_sum]))
    (isClosed_eq (X := ℂ_[p]) (g := fun y => ∑ i, zC p (π y i.2).toAdd * l (z i)) (h.1.comp continuous_subtype_val) (continuous_finsetSum _ fun i _ => (SurfaceActionWeightCriterion.continuous_zC.comp ((continuous_apply _).comp cπ)).mul continuous_const))
    (fun y m => congrArg ofAdd (by simp [k y.1 m, show π y = 1 from kπ.le m])) (fun i => congrArg ofAdd ?_) y).trans (congrArg ofAdd (Finset.sum_congr rfl fun i _ => by rw [e]; rfl))
  rw [Finset.sum_eq_single i (fun j _ q => by rw [hz, Pi.mulSingle_eq_of_ne fun r => q (Prod.ext rfl r)]; simp) (by simp)]
  simp [hz]
theorem tr_holds : RootDifferencesExtendToCocycles := by
  intro p _ Y Z D U B P S o st nD eD hP hS hU k mk r t i j rt
  classical
  obtain ⟨h, x, χ, u⟩ := u_as universalStatement_holds Y U o
  have ub := ub_of_uv proP_surfaceGroup₂ u
  have := ub.1
  obtain ⟨n, ψ, z, cψ, hz, kB, dn, sec⟩ := tr_set o st
  have Eψ (l : Y.Q → ℂ_[p]) (a : IsZeroExtendedHom U l) (b : ∀ b ∈ B, l b = 0) : ∀ y, trE (fun i => l (z i)) (ψ y) = .inl 1 + .inr (l y) := by
   have := dn (((trE fun i => l (z i)).toMonoidHom.comp ψ).eqLocus
    ⟨⟨fun y : U => (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (l y) : DualNumber ℂ_[p]), by simp [b 1 B.one_mem]⟩, fun u v => TrivSqZeroExt.ext (by simp) (by simp [a.2.2 _ u.2 _ v.2, add_comm])⟩) (isClosed_eq ((continuous_first_jet_evaluation _).comp cψ) (continuous_const.add (TrivSqZeroExt.continuous_inr.comp (a.1.comp continuous_subtype_val))))
    (fun y m => by change trE (fun i => l (z i)) (ψ y) = .inl 1 + .inr (l y); rw [kB m, map_one, b y.1 m]; simp) fun i => by
      change trE (fun i => l (z i)) (ψ (z i)) = .inl 1 + .inr (l (z i)); exact TrivSqZeroExt.ext (by simp [hz, tr_f]) (by simp [hz, tr_f, coeff_X, Finsupp.single_left_inj])
   exact this
  by_cases n0 : symplecticRow (fun i => ψ (x i) - 1) = 0
  · have : ∀ y, ψ y = 1 := mem_closed_subgroup_of_generators_mem₄ ub ψ.ker (isClosed_eq cψ continuous_const) (by rintro (i | i); exacts [sub_eq_zero.1 (congrFun n0 (.inr i)), sub_eq_zero.1 (neg_eq_zero.1 (congrFun n0 (.inl i)))])
    refine ⟨P, le_rfl, 1, 1, one_ne_zero, fun l a b => ?_⟩
    have q (y : U) : l y = 0 := by simpa [this] using congrArg TrivSqZeroExt.snd (Eψ l a b y).symm
    simp [q, show l 1 = 0 from q 1, continuous_const]
  obtain ⟨j₀, n0⟩ := Function.ne_iff.1 n0
  let Γ : Subgroup Z.E := ⟨⟨⟨{g | ∀ y, (Z.κ g y ∈ U ↔ y ∈ U) ∧ (Z.κ g y ∈ B ↔ y ∈ B)}, fun a b y => by simp [a _, b _]⟩, by simp⟩, fun {g} a y => by simpa [iff_comm] using a (Z.κ g⁻¹ y)⟩
  have PΓ : P.toSubgroup ≤ Γ := fun e m y => ⟨⟨fun a => by simpa using (hP _ (inv_mem m) _).1 a, (hP e m y).1⟩, fun a => by simpa using (hP _ (inv_mem m) _).2 a, (hP e m y).2⟩
  have oΓ : IsOpen (Γ : Set Z.E) := Subgroup.isOpen_mono PΓ P.isOpen
  have cκ y : Continuous fun g => Z.κ g y := (k_con Z).comp (.prodMk_left y)
  have cB : IsClosed (B : Set Y.Q) := by
    rw [show (B : Set Y.Q) = (U : Set Y.Q) ∩ ⋂ l : {l : Y.Q → ℂ_[p] // IsZeroExtendedHom U l ∧ ∀ b ∈ B, l b = 0}, {y | l.1 y = 0} from Set.ext fun y => (st y).trans (by simp)]
    exact (U.isClosed_of_isOpen o).inter (isClosed_iInter fun l => isClosed_eq l.2.1.1 continuous_const)
  have D0 : ∀ g ∈ D, ∀ y, (Z.κ g y ∈ U ↔ y ∈ U) ∧ (y ∈ U → Z.κ g y * y⁻¹ ∈ B) := eD.le.trans (Subgroup.topologicalClosure_minimal _ (t := ⟨⟨⟨{g | ∀ y, (Z.κ g y ∈ U ↔ y ∈ U) ∧ (y ∈ U → Z.κ g y * y⁻¹ ∈ B)},
    fun a b y => ⟨by simp [a _, b _], fun m => by simpa using mul_mem ((a _).2 ((b y).1.2 m)) ((b y).2 m)⟩⟩, by simp⟩, fun {g} a y => have q := a (Z.κ g⁻¹ y)
      ⟨by simpa [iff_comm] using q.1, fun m => by simpa using inv_mem (q.2 (q.1.1 (by simpa)))⟩⟩) ((Subgroup.closure_le _).2 fun e m => (hS e m).1.2) (by
    refine (congrArg IsClosed (Set.ofPred_forall _)).mpr (isClosed_iInter fun y => ?_)
    by_cases m : y ∈ U
    · simp only [m, iff_true, true_imp_iff]; exact ((U.isClosed_of_isOpen o).preimage (cκ y)).inter (cB.preimage ((cκ y).mul continuous_const))
    · simp only [m, iff_false, false_imp_iff, and_true]; exact o.isClosed_compl.preimage (cκ y)))
  have DΓ : D ≤ Γ := fun g m y => ⟨(D0 g m y).1, fun a => by simpa using mul_mem (inv_mem ((D0 g m y).2 ((D0 g m y).1.1 ((st _).1 a).1))) a, fun a => by simpa using mul_mem ((D0 g m y).2 ((st _).1 a).1) a⟩
  have SD : S ⊆ D := eD ▸ Subgroup.subset_closure.trans (Subgroup.le_topologicalClosure _)
  let _ : MulDistribMulAction Γ U :=
    { smul g y := ⟨Z.κ g y, (g.2 y).1.2 y.2⟩
      one_smul y := Subtype.ext (show Z.κ 1 y = y by simp)
      mul_smul g g' y := Subtype.ext (show Z.κ (g * g') y = Z.κ g (Z.κ g' y) by simp)
      smul_mul g _ _ := Subtype.ext (map_mul (Z.κ g) _ _)
      smul_one g := Subtype.ext (map_one (Z.κ g)) }
  have : ContinuousSMul Γ U := ⟨((k_con Z).comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _⟩
  obtain ⟨_, _, eq⟩ := tr_act (Γ := Γ) cψ hz kB (fun g y m => (g.2 y).2.2 m) dn
  have lD (l : Y.Q → ℂ_[p]) (a : IsZeroExtendedHom U l) (b : ∀ b ∈ B, l b = 0) g (m : g ∈ D) (y : U) : l (Z.κ g y) = l y := by
    have := (D0 g m y).2 y.2
    simpa [b _ this] using a.2.2 _ ((st _).1 this).1 _ y.2
  have lκ (l : Y.Q → ℂ_[p]) (a : IsZeroExtendedHom U l) (b : ∀ b ∈ B, l b = 0) (g : Γ) : IsZeroExtendedHom U (l ∘ Z.κ g) ∧ ∀ b ∈ B, (l ∘ Z.κ g) b = 0 := ⟨⟨a.1.comp ((k_con Z).comp (.prodMk_right _)), fun y m => a.2.1 _ (mt (g.2 y).1.1 m),
    fun u v w s => (congrArg l (map_mul _ u w)).trans (a.2.2 _ ((g.2 u).1.2 v) _ ((g.2 w).1.2 s))⟩, fun y m => b _ ((g.2 y).2.2 m)⟩
  have ke (ev : _ →+* ℂ_[p]) : B.subgroupOf U ≤ (ev.toMonoidHom.comp ψ).ker := fun y m => show ev (ψ y) = 1 by rw [kB m, map_one]
  let κ : Γ := ⟨k, DΓ (SD mk)⟩
  have key i : ∃ (K : Subgroup Γ) (c : Γ → U) (d : ℕ), IsOpen (K : Set Γ) ∧ d ≠ 0 ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → ContinuousOn (l <| c ·) K ∧ (∀ n : ℕ, l (c (κ ^ n)) = -(n * d * l (t i))) ∧
      ∀ g ∈ K, (∀ g' ∈ K, l (c (g * g')) = l (c g) + l (Z.κ g (c g'))) ∧ ∀ q ∈ U, Z.κ g = MulAut.conj q → l (c g) = -(d * l q) := by
    obtain ⟨K, u, d, k1, k2, k3, k4, k5, k6⟩ := tr_root ub.2.2.1 u.2.1 cψ hz eq n0 (D := D.subgroupOf Γ) (fun g m y => by rw [← inv_mul_cancel_right (g • y) y, map_mul, kB (show g • y * y⁻¹ ∈ _ from (D0 g m y).2 y.2), one_mul])
      (S := {g | g.1⁻¹ ∈ S}) (fun g m => inv_mem_iff.1 (SD m)) (fun K c s g m => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (Subgroup.topologicalClosure_minimal _ (t := K.map Γ.subtype)
        ((Subgroup.closure_le _).2 fun e m => ⟨⟨e, DΓ (SD m)⟩, inv_mem_iff.1 (s (by simpa)), rfl⟩) ((Γ.isClosed_of_isOpen oΓ).isClosedMap_subtype_val _ c) (eD.le m)))
      (fun c m ev q => hU _ (q.comp cψ) (ke ev) (Z.κ c⁻¹) (by
        have l : (D.subgroupOf Γ).map (Z.κ.comp Γ.subtype) ≤ D.map Z.κ := by rintro _ ⟨g, m, rfl⟩; exact ⟨g, m, rfl⟩
        exact Subgroup.commutator_mono l l ((Subgroup.map_commutator _ _ _).le ⟨c⁻¹, inv_mem m, rfl⟩)) _ fun _ => rfl)
      (fun e r t => SO.U.HasRootsOnCharacters U (Z.κ e⁻¹) B t) (fun e r t q ev c w A a on => q _ _ A a (fun _ => rfl) (c.comp cψ) w (ke ev) on) (fun e m => (hS _ m).2) (k := κ⁻¹) (inv_mem (SD mk)) (t := t) (by simpa [κ] using rt) i
    choose c hc using fun g => sec fun i => coeff (.single i 1) (u g) * Ring.inverse (constantCoeff (u g))
    have f0 (w : _ → ℂ_[p]) g (m : g ∈ K) : (trE w (u g)).fst ≠ 0 := (tr_f w _).1 ▸ (((k6 g m).1.map constantCoeff).map (zC p)).ne_zero
    have lc (l : Y.Q → ℂ_[p]) (a : IsZeroExtendedHom U l) (b : ∀ b ∈ B, l b = 0) g (m : g ∈ K) : l (c g) = (trE (fun i => l (z i)) (u g)).snd / (trE (fun i => l (z i)) (u g)).fst := by
      rw [eq_div_iff (f0 _ g m), hc g l a b, Finset.sum_mul, (tr_f _ _).1, (tr_f _ _).2]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_right_comm, ← map_mul, mul_assoc, Ring.inverse_mul_cancel _ ((k6 g m).1.map constantCoeff), mul_one]
    refine ⟨K, c, d, k1, k2, fun l a b => ?_⟩
    have co g (m : g ∈ K) g' (m' : g' ∈ K) : l (c (g * g')) = l (c g) + l (Z.κ g (c g')) := by
      have e : trE (fun i => l (z i)) (g • u g') = trE (fun i => l (Z.κ g (z i))) (u g') := DFunLike.congr_fun (continuous_ringHom_ext_of_eq_on_generators hz (e := (trE _).comp (MulSemiringAction.toRingHom Γ _ g)) ((continuous_first_jet_evaluation _).comp (continuous_const_smul g)) (continuous_first_jet_evaluation _)
        fun i => ((congrArg _ (eq g _)).trans (Eψ l a b _)).trans (Eψ _ (lκ l a b g).1 (lκ l a b g).2 _).symm) _
      rw [lc l a b _ (mul_mem m m'), lc l a b g m, show l (Z.κ g (c g')) = _ from lc _ (lκ l a b g).1 (lκ l a b g).2 g' m', (k6 g m).2.1 g' m', map_mul, e]
      exact dualNumber_log_derivative_mul (f0 _ g m) (f0 _ g' m')
    have pw g (m : g ∈ K) (y : U) (e : u g = ψ y ^ d) : l (c g) = d * l y := by rw [lc l a b g m, e, ← map_pow, Eψ l a b]; simpa using u_n a y.2 d
    have c1 : l (c 1) = 0 := by simpa using co 1 K.one_mem 1 K.one_mem
    have mκ := inv_mem_iff.1 k3
    refine ⟨ContinuousOn.congr ((TrivSqZeroExt.continuous_snd.comp_continuousOn ((continuous_first_jet_evaluation _).comp_continuousOn k4)).div (TrivSqZeroExt.continuous_fst.comp_continuousOn ((continuous_first_jet_evaluation _).comp_continuousOn k4)) (f0 _)) (lc l a b), fun n => ?_,
      fun g m => ⟨co g m, fun q w e => ?_⟩⟩
    · induction n with
      | zero => simpa using c1
      | succ n s =>
        have := co _ k3 _ (pow_mem mκ (n + 1))
        rw [pow_succ', inv_mul_cancel_left, s, pw _ k3 _ k5, lD l a b κ⁻¹.1 (inv_mem (SD mk)), ← pow_succ'] at this
        push_cast; linear_combination -this
    · rw [pw g m (⟨q, w⟩⁻¹) ((k6 g m).2.2 _ fun y => Subtype.ext (show Z.κ g.1⁻¹ y = _ by simp [e]))]
      rw [show l (⟨q, w⟩⁻¹ : U) = -l q by simpa using tr_l a ⟨q, w⟩ ⟨q, w⟩ 0 1, mul_neg]
  obtain ⟨K, c, d, k1, k2, k3⟩ := key i
  obtain ⟨K', c', d', k4, k5, k6⟩ := key j
  let P' : OpenSubgroup Z.E := ⟨(K ⊓ K').map Γ.subtype, oΓ.isOpenMap_subtype_val _ (k1.inter k4)⟩ ⊓ P
  let ι : P' → Γ := fun g => ⟨g, PΓ g.2.2⟩
  have m g : ι g ∈ K ⊓ K' := (Subgroup.mem_map_iff_mem Subtype.val_injective).1 g.2.1
  have cι : Continuous ι := continuous_subtype_val.subtype_mk _
  refine ⟨P', inf_le_right, fun g => c' (ι g) ^ d * (c (ι g) ^ d')⁻¹, _, mul_ne_zero k2 k5, fun l a b => ?_⟩
  obtain ⟨a1, a2, a3⟩ := k3 l a b
  obtain ⟨b1, b2, b3⟩ := k6 l a b
  simp only [tr_l a]
  refine ⟨(continuous_const.mul (b1.comp_continuous cι fun g => (m g).2)).sub (continuous_const.mul (a1.comp_continuous cι fun g => (m g).1)), fun g => ⟨fun g' => ?_, fun q w e => ?_, fun n e => ?_⟩⟩
  · rw [show l (Z.κ g _) = _ from tr_l (lκ l a b (ι g)).1 _ _ _ _, show ι (g * g') = ι g * ι g' from rfl, (a3 _ (m g).1).1 _ (m g').1, (b3 _ (m g).2).1 _ (m g').2]
    simp only [Function.comp_apply]; ring
  · rw [(a3 _ (m g).1).2 q w e, (b3 _ (m g).2).2 q w e]; ring
  · rw [show ι g = κ ^ n from Subtype.ext e, a2, b2]; push_cast; ring
end ProPGrothendieck.SO.F
