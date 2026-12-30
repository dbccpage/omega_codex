import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.BlockMatrices
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.DistributionFamilies
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
noncomputable section
open scoped Classical
open Matrix Function NumberField Topology
namespace ArtinAllFields.EF.Op.KernelFaces
open Ch ArtinAllFields.Cx KernelFaceDefs
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈)
variable {K A : Type} {p a b N : ℕ} [Fact p.Prime] [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] (X : Side p K) (T : Set (Pl K))

section
variable {Q Q' : Type} [AddCommGroup Q] [TopologicalSpace Q] [AddCommGroup Q'] [TopologicalSpace Q'] [IsTopologicalAddGroup Q'] {e : Q →+ Fin N → ℚ_[p]} (φ : Q' ≃ₜ+ Q)

theorem isAdic_comp (h : IsAdic p e) : IsAdic p (e.comp φ.toAddMonoidHom) := by
  obtain ⟨g, _, _, _, ho, q, t⟩ := h
  let f := φ.toHomeomorph
  refine ⟨⟨fun U m => ?_⟩, f.symm.t2Space, f.isClosedEmbedding.locallyCompactSpace, f.secondCountableTopology, ?_, q.comp f.isOpenQuotientMap, fun L x z => ?_⟩
  · obtain ⟨V, le⟩ := g.is_nonarchimedean (φ '' U) (map_zero φ ▸ f.isOpenMap.image_mem_nhds m)
    exact ⟨V.comap φ.toAddMonoidHom f.continuous, fun x m => φ.injective.mem_set_image.1 (le m)⟩
  · convert f.symm.isHomeomorph.comp (ho.comp f.isHomeomorph) with x
    exact f.eq_symm_apply.2 (map_nsmul φ ..)
  · obtain ⟨n, a, (b : φ.symm (n • φ x) ∈ L)⟩ := t (L.comap φ.symm.toAddMonoidHom f.symm.continuous) (φ x) z
    exact ⟨n, a, by simpa using b⟩

theorem actsOnOrientationBy_comp (h : Q' →+ Q') {u} (k : ActsOnOrientationBy e ((φ.toAddMonoidHom.comp h).comp φ.symm.toAddMonoidHom) u) : ActsOnOrientationBy (e.comp φ.toAddMonoidHom) h u := by
  obtain ⟨M, L, hM, t, k⟩ := k
  refine ⟨M, L.map φ.symm.toAddMonoidHom, fun x => (congrArg (fun x => e (φ (h x))) (φ.symm_apply_apply x)).symm.trans (hM (φ x)), t.image φ.symm.toHomeomorph (Set.mapsTo_univ _ _), ?_⟩
  have : (L.map φ.symm.toAddMonoidHom).map h = (L.map ((φ.toAddMonoidHom.comp h).comp φ.symm.toAddMonoidHom)).map φ.symm.toAddMonoidHom := by
    rw [AddSubgroup.map_map, AddSubgroup.map_map]; congr 1; ext; exact (φ.symm_apply_apply _).symm
  simpa only [this, AddSubgroup.relIndex_map_map_of_injective (f := φ.symm.toAddMonoidHom) _ _ φ.symm.injective] using k
end

theorem eps_part (x : (Af K)ˣ) : eps p .univ A (part T x) = eps p T A x := by simp [eps, Lc.part_univ]

include X in
theorem eps_neg_one : eps p T A (-1) = 1 := by
  obtain ⟨ζ, h⟩ := X.mu
  have d := X.dvd_eps (R := ℤ_[p]) T (m := 1) (fun v _ => ⟨_, by rw [pow_one]; exact h.map_of_injective (algebraMap K _).injective⟩) (-1)
  have s : (eps p T ℤ_[p] (-1)).val * eps p T ℤ_[p] (-1) = 1 := by rw [← Units.val_mul, ← map_mul]; simp
  rcases mul_self_eq_one_iff.1 s with e | e
  · exact Units.ext (by rw [EpsilonCharacter.val_eps, e, map_one]; rfl)
  rw [e, show (-1 - 1 : ℤ_[p]) = (-2 : ℤ) by norm_num, PadicInt.pow_p_dvd_int_iff, pow_one, dvd_neg] at d
  exact (X.odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 (mod_cast d))).elim

theorem smooth_alg (nil : IsNilpotent (p : A)) : IsLocallyConstant (algebraMap ℤ_[p] A) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  obtain ⟨n, h⟩ := nil
  filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 (NeZero.pos p)) (-n))] with y m
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (mem_closedBall_iff_norm.1 m))
  rw [← sub_eq_zero, ← map_sub, e]; simp [h]

theorem card_dir [IsTotallyComplex K] : Fintype.card (Dir K a b) = 2 * (deg K * a * b) := by
  simp only [Fintype.card_prod, Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, IsTotallyComplex.finrank, deg,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
  ring

variable (K a b) in
def lat : AddSubgroup (Rad K a b) := (integralFiniteAdeles₈ K).toAddSubgroup.matrix
theorem test_lat : IsTest .univ (lat K a b : Set (Rad K a b)) := ⟨ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.matrix, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix, Set.subset_univ _⟩
theorem idem_mem : idem T ∈ integralFiniteAdeles₈ K := fun v => by rw [ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem]; split_ifs <;> simp

def ra : Matrix (Fin a) (Fin b) K →+ Rad K a b := (algebraMap K (Af K)).toAddMonoidHom.mapMatrix
theorem ra_eq_map_algebraMap (m : Matrix (Fin a) (Fin b) K) : ra m = m.map (algebraMap K _) := rfl
theorem denseRange_rationalRadical : DenseRange (ra : _ → Rad K a b) := DenseRange.piMap fun _ => DenseRange.piMap fun _ => ArtinSoluble.Z.K.Ad.denseRange_algebraMap
theorem dir_mem (d : Dir K a b) : ra (dir d) ∈ lat K a b := fun i j => by
  simp only [ra_eq_map_algebraMap, dir, map_apply, single_apply, integralBasis_apply]
  split_ifs; exacts [ArtinSoluble.Z.K.Ad.alg_mem _, by simp]

theorem lat_le {L : AddSubgroup (Rad K a b)} (c : IsClosed (L : Set (Rad K a b))) (h : ∀ d, ra (dir d) ∈ L) : lat K a b ≤ L := by
  refine ArtinSoluble.Z.K.Ad.of_dense denseRange_rationalRadical test_lat.2 c fun m k => ?_
  rw [matrix_eq_sum_single m]
  refine (L.comap ra).sum_mem fun i _ => sum_mem fun j _ => ?_
  have := (mem_span_integralBasis K).2 (ArtinSoluble.Z.K.Ad.of_alg_mem (k i j))
  exact (Submodule.span_le (p := ((L.comap ra).comap (singleAddMonoidHom i j)).toIntSubmodule)).2 (Set.range_subset_iff.2 fun x => h (i, j, x)) this

variable (p A) in
def ch : GA K a × GA K b →* Aˣ := (eps p .univ A).comp (GeneralLinearGroup.det.comp (.snd _ _) ^ a / GeneralLinearGroup.det.comp (.fst _ _) ^ b)
theorem blockCharacter_apply (g : GA K a × GA K b) : ch A p g = eps p .univ A g.2.det ^ a / eps p .univ A g.1.det ^ b := by simp [ch]

include X in
variable (a b) in
theorem exists_adic_rad : ∃ e : Rad K a b →+ Fin (Fintype.card (Dir K a b)) → ℚ_[p], IsAdic p e ∧ (∀ x, e (idem (wild p K) • x) = e x) ∧
    ∀ g, ActsOnOrientationBy e (ad g).toAddMonoidHom (ch ℤ_[p] p g) := by
  have := X.totallyComplex
  have fin : (support (locDeg (K := K) p)).Finite := (Lc.finite_wild p K).subset <| support_subset_iff'.2 fun v h => by simp [locDeg, Lc.valuation_tame h]
  obtain ⟨e, h, ker, ori⟩ := exists_adic (p := p) (K := K) (g := Fintype.card (Dir K a b)) (fun _ : Fin a × Fin b => .univ) ⊤ (by simp [Lc.idem_univ]) <| by
    rw [card_dir, ← Set.union_compl_self X.P, finsum_mem_union' disjoint_compl_right (fin.inter_of_right _) (fin.inter_of_right _), X.sum_locDeg.1, X.sum_locDeg.2]
    simp; ring
  let φ : Rad K a b ≃ₜ+ (⊤ : Submodule (Af K) (Fin a × Fin b → Af K)) :=
    { toFun x := ⟨fun i => x i.1 i.2, trivial⟩, invFun x := .of fun i j => x.1 (i, j), map_add' _ _ := rfl
      continuous_toFun := (continuous_pi fun i => continuous_id.matrix_elem _ _).subtype_mk _
      continuous_invFun := continuous_matrix fun i j => (continuous_apply (i, j)).comp continuous_subtype_val }
  refine ⟨_, isAdic_comp φ h, fun x => ?_, fun g => actsOnOrientationBy_comp φ _ ?_⟩
  · change e (idem (wild p K) • φ x) = e (φ x)
    rw [← sub_eq_zero, ← map_sub, ker, smul_sub, smul_smul, Lc.idem_sq, sub_self]
  have d : (kroneckerMap (· * ·) g.1.val g.2⁻¹.valᵀ).det = (g.1.det ^ b * g.2⁻¹.det ^ a : (Af K)ˣ) := by rw [det_kronecker, det_transpose]; simp only [Fintype.card_fin]; rfl
  obtain ⟨M, hM⟩ := (isUnit_iff_isUnit_det _).2 ⟨_, d.symm⟩
  rw [show ch ℤ_[p] p g = eps p .univ ℤ_[p] (GeneralLinearGroup.det M)⁻¹ by
    rw [show GeneralLinearGroup.det M = _ from Units.ext ((congrArg det hM).trans d)]; simp [blockCharacter_apply, div_eq_mul_inv]]
  refine ori M _ (fun _ => trivial) fun x => funext fun i => ?_
  change (g.1.val * Matrix.of (fun i j => x.1 (i, j)) * g.2⁻¹.val) i.1 i.2 = _
  simp only [hM, Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm ..

include X in
variable (a b) in
theorem exists_std : ∃ e : Rad K a b →+ Fin (Fintype.card (Dir K a b)) → ℚ_[p], IsAdic p e ∧ (∀ x, e (idem (wild p K) • x) = e x) ∧
    e '' lat K a b = {x | ‖x‖ ≤ 1} ∧ ∀ j, e (ra (dir ((Fintype.equivFin _).symm j))) = Pi.single j 1 := by
  obtain ⟨e, h, w, -⟩ := exists_adic_rad a b X
  generalize (Fintype.equivFin (Dir K a b)).symm = σ
  generalize Fintype.card (Dir K a b) = n at *
  let V := Submodule.span ℚ_[p] (.range fun j => e (ra (dir (σ j))))
  have le := lat_le (L := V.toAddSubgroup.comap e) (V.closed_of_finiteDimensional.preimage h.quot.continuous) (σ.surjective.forall.2 fun j => Submodule.subset_span ⟨j, rfl⟩)
  let B := basisOfTopLeSpanOfCardEqFinrank _ (V.eq_top_of_nonempty_interior' ⟨_, _, ⟨h.quot.isOpenMap _ test_lat.2, Set.image_subset_iff.2 le⟩, 0, zero_mem _, rfl⟩).ge (by simp)
  obtain ⟨f, k, w, one⟩ : ∃ f : Rad K a b →+ Fin n → ℚ_[p], IsAdic p f ∧ (∀ x, f (idem (wild p K) • x) = f x) ∧ ∀ j, f (ra (dir (σ j))) = Pi.single j 1 :=
    ⟨B.equivFun.toAddMonoidHom.comp e, ⟨h.1, h.2, h.3, h.4, h.5, B.equivFun.toContinuousLinearEquiv.toHomeomorph.isOpenQuotientMap.comp h.quot,
      fun L x z => h.tame L x (B.equivFun.map_eq_zero_iff.1 z)⟩, fun x => congrArg B.equivFun (w x), fun j => B.equivFun.eq_symm_apply.1 (by simp [B])⟩
  refine ⟨f, k, w, (Set.image_subset_iff.2 fun x m => ?_).antisymm fun x m => ?_, one⟩
  · let O := IsUltrametricDist.closedBall_openAddSubgroup (Fin n → ℚ_[p]) one_pos
    exact mem_closedBall_zero_iff.1 (lat_le (L := O.1.comap f) (O.isClosed.preimage k.quot.continuous)
      (σ.surjective.forall.2 fun j => mem_closedBall_zero_iff.2 (by simp [one, Pi.norm_single])) m)
  refine (DenseRange.piMap fun _ : Fin n => PadicInt.denseRange_natCast (p := p)).induction_on (p := fun z => (fun j => (z j).1) ∈ f '' lat K a b)
    (fun j => ⟨x j, (norm_le_pi_norm x j).trans m⟩) ((test_lat.1.image k.quot.continuous).isClosed.preimage
      (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))) fun c =>
    ⟨∑ j, c j • ra (dir (σ j)), sum_mem fun _ _ => nsmul_mem (dir_mem _) _, ?_⟩
  ext; simp [one, Pi.single_apply]

variable (p) in
structure IsTr (tr : List (Rad K a b × GA K a × GA K b) → Set (Rad K a b) → A) : Prop where
  deg : ∀ s, s.length ≠ Fintype.card (Dir K a b) + 1 → tr s = 0
  dist : ∀ s, IsDist .univ (tr s)
  closed : ∀ s U, IsTest .univ U → cob (tr · U) s = 0
  sym : ∀ x g s U, IsTest .univ U → ch A p g * tr (s.map fun v => (x + ad g v.1, g * v.2)) ((x + ad g ·) '' U) = tr s U
  smooth : ∀ {I Y : Type} [TopologicalSpace Y] (f : Y → I → _), (∀ i, Continuous (f · i)) → ∀ s U, IsLocallyConstant fun y => tr (.map (f y) s) U
  blindTraceWildIdempotentInvariant : ∀ s, tr (s.map fun v => (idem (wild p K) • v.1, v.2)) = tr s
  period : ∀ y g x, cube (tr · ((x + ·) '' lat K a b)) (fun I : Set (Dir K a b) => (ra (∑ d with d ∈ I, dir d) + y, g)) = 1

theorem test_aff {U : Set (Rad K a b)} (t : IsTest .univ U) (x g) : IsTest .univ ((x + ad g ·) '' U) := t.image (affHomeo x g) (Set.mapsTo_univ _ _)

include X in
variable (a b) in
theorem exists_tr (nil : IsNilpotent (p : A)) : ∃ tr, IsTr (K := K) (A := A) (a := a) (b := b) p tr := by
  obtain ⟨e, h, w, ori⟩ := exists_adic_rad a b X
  let : DistribMulAction (GA K a × GA K b) (Rad K a b) :=
    { smul g := ad g, one_smul := ad_one, mul_smul _ _ _ := ad_mul .., smul_zero g := map_zero (ad g), smul_add g := map_add (ad g) }
  have : ContinuousSMul (GA K a × GA K b) (Rad K a b) := ⟨continuous_ad continuous_fst continuous_snd⟩
  have := h.group
  have de : IsDense p (Multiplicative.toAdd (α := Rad K a b)) := ⟨h.homeo.bijective, fun _ _ => rfl, Multiplicative.toAdd.surjective.denseRange⟩
  obtain ⟨C⟩ := AffTr.nonempty_chart h.quot h.tame
  obtain ⟨tr, co, ct, un, inv⟩ := AffTr.main C ((Units.coeHom _).comp (ch (K := K) (a := a) (b := b) ℤ_[p] p)) ori fun m c hc => by
    let _ := (PadicInt.toZModPow (p := p) m).toAlgebra
    obtain ⟨r, P⟩ := h.exists_period (R := ZMod (p ^ m)) ⟨m, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩ de (MulAction.toPermHom _ (Rad K a b)) (c := c) hc C.L C.test C.std
    refine ⟨r, fun L t a b => (P L (fun j => .ofAdd (t j)) a b).imp fun z k => ⟨k.1, fun x => .trans ?_ (k.2 0 x)⟩⟩
    exact congrArg (kuhn _) (funext fun T => by rw [Finset.prod_map_toList]; exact (add_zero _).symm)
  have sym (x g s U) (t : IsTest .univ U) : ch ℤ_[p] p g * tr (List.map (fun v => (x + ad g v.1, g * v.2)) s) ((x + ad g ·) '' U) = tr s U := co.sym _ ⟨(x, g), rfl⟩ s U trivial t
  obtain ⟨f, k, w', st, one⟩ := exists_std a b X
  let act : Multiplicative (Rad K a b) →* Equiv.Perm (Rad K a b × GA K a × GA K b) :=
    .mk' (fun x => (Equiv.addLeft x.toAdd).prodCongr (.refl _)) fun _ _ => Equiv.ext fun _ => Prod.ext (add_assoc ..) rfl
  have co' : (transSite A (act ·) Multiplicative.toAdd).IsCocycle (Fintype.card (Dir K a b)) fun s U => algebraMap _ A (tr s U) :=
    ⟨⟨by ext; simp [co.nil], fun s o => (co.dist s o).map (algebraMap ℤ_[p] A).toAddMonoidHom, fun s U o t d => by rw [co.supp s U o t d, map_zero],
      Set.forall_mem_range.2 fun x s U _ t => by rw [← sym x.toAdd 1 s U t]; simp only [map_one, Units.val_one, one_mul, ad_one]; rfl⟩,
      fun s l => by ext; simp [co.deg s l], fun s U o t => by rw [← ArtinSoluble.Z.K.map_cob, co.closed s U o t, map_zero]⟩
  obtain ⟨r, P⟩ := k.exists_period nil de act co' _ test_lat st
  have tor (t : Fin (Fintype.card (Dir K a b)) → Rad K a b) (i) (c : _ → A) :
    torus (act ·) i (fun j => .ofAdd (t j)) c = kuhn c fun T => (∑ j ∈ T, t j + i.1, i.2) := by simp only [torus, Finset.prod_map_toList]; rfl
  obtain ⟨z, -, hz⟩ := P C.L (fun j => .ofAdd (C.t j)) C.test fun _ => C.mem _
  replace hz := hz (0, 1) 0
  simp only [tor, add_zero, zero_add, Set.image_id', ← Kron.map_kuhn, un, map_one, Algebra.smul_def] at hz
  refine ⟨fun s U => algebraMap _ A z * algebraMap _ A (tr (s.map fun v => (idem (wild p K) • v.1, v.2)) U), fun s l => ?_, fun s => (co'.dist _ trivial).const_mul _,
    fun s U t => ?_, fun x g s U t => ?_, fun f c s U => ?_, fun s => by simp [comp_def, smul_smul, Lc.idem_sq], fun y g x => ?_⟩
  · ext; rw [co.deg _ (by rwa [List.length_map])]; simp
  · rw [ArtinSoluble.Z.K.cob_mul, ← ArtinSoluble.Z.K.cob_map _ fun s => algebraMap _ A (tr s U), co'.closed _ U trivial t, mul_zero]
  · rw [← sym (idem (wild p K) • x) g _ U t, ← inv _ _ (x - idem (wild p K) • x) (test_aff t (_ • x) g) (by rw [map_sub, w, sub_self]), map_mul, mul_left_comm, Set.image_image]
    simp only [List.map_map, comp_def, smul_add, map_smul, ← add_assoc, sub_add_cancel]; rfl
  · refine ((smooth_alg nil).comp (_ * ·)).comp_continuous ?_
    by_cases l : s.length = Fintype.card (Dir K a b) + 1
    · obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn l
      simp only [List.map_ofFn]
      exact (ct U).comp (continuous_pi fun i => ((c _).fst.const_smul (idem (wild p K))).prodMk (c _).snd)
    · exact continuous_zero.congr fun y => (congrFun (co.deg _ (by rwa [List.length_map, List.length_map])) U).symm
  obtain ⟨u, hu, per⟩ := P _ (fun j => .ofAdd (idem (wild p K) • ra (dir ((Fintype.equivFin _).symm j)))) test_lat fun _ i j => (integralFiniteAdeles₈ K).mul_mem (idem_mem _) (dir_mem _ i j)
  have I {n} : Matrix.of (fun j : Fin n => Pi.single j (1 : ℚ_[p])) = 1 := by ext; exact one_eq_pi_single.symm
  simp only [toAdd_ofAdd, w', one, I, det_one, AddSubgroup.relIndex_self, Nat.cast_one, mul_one] at hu
  rw [show u = 1 from Subtype.ext hu, one_smul] at per
  rw [cube_const_mul, cube_map _ fun s => algebraMap _ A (tr s _), hz, ← per (idem (wild p K) • y, g) x, tor, cube]
  simp only [smul_add, map_sum, Finset.smul_sum]
  congr! 5
  exact Finset.sum_equiv (Fintype.equivFin _) (by simp) (by simp)

variable (A) in
def rho (γ : GeneralLinearOver K N × GeneralLinearOver K N) : Aˣ := eps p X.P A (princ (γ.2.det / γ.1.det))
theorem ori_emb_eq_rho_pow (γ δ : GeneralLinearOver K N) : X.orientationGenerator A (X.emb γ) (X.emb δ) = (rho A X (γ, δ) ^ N : Aˣ) := by simp only [Side.orientationGenerator, Side.cls_emb, rho, map_div, map_pow, div_pow]
theorem rho_eq {γ} (h : γ ∈ PP K a b) : rho A X γ = rho A X (lv₁ γ) * rho A X (lv₂ γ) := by
  simp only [rho, ← map_mul, det_parts h.1, det_parts h.2, lv₁, lv₂, mul_div_mul_comm]
theorem blockCharacter_lin (γ : GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)) : ch A p (lin X γ) = rho A X (lv₁ γ) ^ b * rho A X (lv₂ γ) ^ a := by
  have k {N} (g h : GeneralLinearOver K N) : eps p .univ A (GeneralLinearGroup.det (mix X.P (rat g, rat h))) = eps p X.P A (princ g.det) / eps p X.P A (princ h.det) := by
    have d (g : GeneralLinearOver K N) : (rat g).det = princ g.det := GeneralLinearGroup.map_det ..
    simp only [Lc.mix_eq, map_mul, Lc.det_part, eps_part, d, eq_inv_of_mul_eq_one_right (eps_princ (p := p) (R := A) X.P h.det), div_eq_mul_inv]
  simp only [blockCharacter_apply, lin, k, rho, map_div]
  rw [div_eq_inv_mul, ← inv_pow, inv_div]

variable (tr : List (Rad K a b × GA K a × GA K b) → Set (Rad K a b) → A)
def trP (s : List (GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b))) (l : LeviMatrix₄ K a b) : Set (Rad K a b) → A := tr (s.map fun γ => (org X γ l, lin X γ))

namespace IsTr
variable {tr} (h : IsTr p tr)
include h

theorem period' (g) (v : Set (Dir K a b) → _) (y g') (e : ∀ I, idem (wild p K) • v I = idem (wild p K) • (ad g (ra (∑ d with d ∈ I, dir d)) + y)) (x) :
    ch A p g * cube (tr · ((x + ad g ·) '' lat K a b)) (v ·, g') = 1 := by
  have k := h.period (ad g⁻¹ (y - x)) (g⁻¹ * g') 0
  simp only [zero_add, Set.image_id'] at k
  rw [← k, ← funext (h.sym x g · _ test_lat), cube_const_mul, cube_map _ (tr · _), ← funext h.blindTraceWildIdempotentInvariant, cube_map _ (tr · _), cube_map _ (tr · _)]
  simp only [e, map_add, ← ad_mul, mul_inv_cancel, ad_one, mul_inv_cancel_left, add_left_comm x, add_sub_cancel]

theorem smoothP (s V) : IsLocallyConstant (trP X tr s · V) := h.smooth _ (fun γ => (continuous_org_apply X γ).prodMk continuous_const) s V
theorem closedP (s l) {V} (t : IsTest .univ V) : cob (trP X tr · l V) s = 0 := (ArtinSoluble.Z.K.cob_map _ (tr · V) s).symm.trans (h.closed _ V t)

theorem alongRad_equivariant_parabolic {γ} (m : γ ∈ PP K a b) {s : List _} (hs : ∀ δ ∈ s, δ ∈ PP K a b) (l) {U} (t : IsTest .univ U) :
    ch A p (lin X γ) * alongRad X (trP X tr) (s.map (γ * ·)) (X.mvMat γ '' U) (mvL X γ l) = alongRad X (trP X tr) s U l := by
  simp only [alongRad, trP]
  rw [← h.sym (org X γ (mvL X γ l)) (lin X γ) _ _ (slice_test (isClosedEmbedding_blockMat X) t l), List.map_map, List.map_map]
  refine congrArg _ (congrArg₂ tr (List.map_congr_left fun δ k => ?_) ?_)
  · simp only [comp_def, origin_mul_eq_add X m (hs δ k), lin_mul X m (hs δ k)]
  have bij (x : Rad K a b) (g) : Bijective (x + ad g ·) := (affHomeo x g).bijective
  refine (Set.preimage_eq_iff_eq_image (bij _ _)).1 (Set.ext fun z => ?_)
  simp only [Set.mem_preimage]
  rw [← mvMat_blockMat X m]; exact (Tr.mvHomeo X γ).injective.mem_set_image

theorem isRadTrace : IsRadTrace X fun s => trP X tr (s.map toParabolicPair) := by
  have := X.totallyComplex
  refine ⟨fun s l => funext fun _ => h.deg _ (by rwa [card_dir, List.length_map, List.length_map]), fun _ _ => h.dist _, fun _ _ _ => h.smoothP X _ _,
    fun s l V t => (ArtinSoluble.Z.K.cob_map _ (trP X tr · l V) s).symm.trans (h.closedP X _ l t), fun s l V z t e => ?_, fun γ m δ m' s l U t => ?_, ?_⟩
  · rw [trP, trP, ← h.sym z 1 _ V t, ← funext h.blindTraceWildIdempotentInvariant]
    simp only [List.map_map, comp_def, map_one, Units.val_one, one_mul, ad_one, smul_add, e, zero_add, org_map_smul, smul_smul, Lc.idem_sq]
  · have k : (γ, δ) ∈ PP K a b := ⟨m, m'⟩
    refine .trans ?_ (congrArg _ (h.alongRad_equivariant_parabolic X k (s := s.map toParabolicPair) (List.forall_mem_map.2 fun _ _ => toPP_mem_PP _) l t))
    simp only [ori_emb_eq_rho_pow, blockCharacter_lin, rho_eq X k, alongRad, List.map_map, comp_def, toPP_mul_eq_mul_toPP k, mvL, lv₁, lv₂, Prod.map]
    push_cast; ring
  have k (m) : (Op.rad m, 1) ∈ PP K a b := ⟨rad_mem m, one_mem _⟩
  have e (m : Matrix (Fin a) (Fin b) K) := toPP_mul_eq_mul_toPP (k m) (δ := 1)
  simp only [mul_one] at e
  have l (m : Matrix (Fin a) (Fin b) K) : lin X (Op.rad m, 1) = 1 ∧ mvL X (Op.rad m, 1) 1 = 1 := by simp [lin, mvL, lv₁, lv₂, Prod.mk_one_one, Prod.map]
  have o (m) := origin_mul_eq_add X (k m) (toPP_mem_PP 1) 1
  simp only [l, ad_one] at o
  simp only [trP, List.map_map]
  rw [cube_map _ (tr · _)]
  simp only [comp_def, e, o, lin_mul X (k _) (toPP_mem_PP 1), l]
  let u : (Af K)ˣ := part X.Pᶜ (-1)
  let g : GA K a × GA K b := (GeneralLinearGroup.scalar _ u, 1)
  have hg (z) : ad g z = u.val • z := by ext1; simp [ad_apply, g]
  have mem {z} (m : z ∈ lat K a b) : u.val • z ∈ lat K a b := fun i j =>
    (integralFiniteAdeles₈ K).mul_mem (add_mem (mul_mem (idem_mem _) (neg_mem (one_mem _))) (mul_mem (idem_mem _) (one_mem _))) (m i j)
  have im : (0 + ad g ·) '' lat K a b = lat K a b := by
    simp only [zero_add, hg]
    exact (Set.image_subset_iff.2 @mem).antisymm fun z m => ⟨_, mem m, by simp [smul_smul, ← Units.val_mul, u, ← map_mul]⟩
  have P := fun v y g' e => h.period' g v y g' e 0
  simp only [im, show ch A p g = 1 by simp [blockCharacter_apply, g, u, eps_part, eps_neg_one X], Units.val_one, one_mul] at P
  refine P _ (org X (toParabolicPair 1) 1) _ fun I => ?_
  congr 2
  simp [hg, u, org, radicalOriginMap, leviTranspose_apply, sp, Lc.val_part, ra_eq_map_algebraMap, add_smul, add_comm, -map_sum]

end ArtinAllFields.EF.Op.KernelFaces.IsTr
