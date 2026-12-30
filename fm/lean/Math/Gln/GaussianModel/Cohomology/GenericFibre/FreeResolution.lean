import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Main
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProductWithSpace
import Gln.GaussianModel.Cohomology.GenericFibre.RationalFunctionField.ApproximateLocalisation

noncomputable section
namespace GaussianCohomology.Extend
open RamanujanBound Variety GaussianFoundations.Laurent CategoryTheory Limits Function Filter Cut TensorProduct Module

variable {k : Type} [Field k] {X : Variety k} {R : Type} [OpField R] [Algebra k R] {M N : X.Rep R} {n : ℕ} {g b : X.G}

structure Based (M : X.Rep R) (n : ℕ) (g : X.G) where
  iso : X.freeOn R (Fin n → R) (-g) ≅ M

namespace Based
variable (B : Based M n g)
include B

def v (a : Fin n) : M := B.iso.hom ((1 : X.A) ⊗ₜ Pi.single a 1)

theorem mem (a) : B.v a ∈ M.deg g := B.iso.hom.mod.map_mem (Mod.tmul_mem_times (M := X.O) (by simpa using X.one_mem) _)

theorem iso_tmul (f : X.A) (r : Fin n → R) : B.iso.hom (f ⊗ₜ r) = ∑ a, M.act (r a) (f • B.v a) := by
  simp only [v, ← map_smul, ← B.iso.hom.comm, ← map_sum]
  congr 1
  simp [smul_tmul', Mod.actTimes_tmul X.O, ← tmul_sum, ← Pi.single_smul, Finset.univ_sum_single]

theorem hom_ext {u w : M ⟶ N} (e : ∀ a, u (B.v a) = w (B.v a)) : u = w := Variety.Rep.hom_ext <| (Variety.Rep.bijective_iso B.iso).2.forall.2 fun m =>
  m.inductionOn (fun f r => by rw [iso_tmul]; simp [e]) fun _ _ a b => by simp only [map_add, a, b]

theorem exists_desc (w : Fin n → N) (h : ∀ a, w a ∈ N.deg g) : ∃ u : M ⟶ N, ∀ a, u (B.v a) = w a :=
  ⟨B.iso.inv ≫ N.fromFree (Fintype.linearCombination R fun a => ⟨w a, h a⟩), fun a =>
    congr($(B.iso.hom_inv_id_assoc _) _).trans ((N.fromFree_tmul ..).trans (by simp))⟩

theorem isZero (e : n = 0) : IsZero M := (IsZero.iff_id_eq_zero M).2 (B.hom_ext fun a => (e ▸ a).elim0)

def part (b : X.G) : (Fin n → R) ⊗[k] X.deg (b + -g) ≃ₗ[R] M.Part b :=
  X.O.timesPart R _ _ ≪≫ₗ (Variety.Rep.twistPart ..).symm ≪≫ₗ ((partF R b).mapIso B.iso).toLinearEquiv

theorem projective : Module.Projective R M :=
  let e : (Fin n → R) ⊗[k] X.A →ₗ[R] M := ⟨⟨fun x => B.iso.hom (TensorProduct.comm k _ _ x), by simp⟩, fun r x => by
    refine .trans (congrArg B.iso.hom.mod.hom ?_) (B.iso.hom.comm r _)
    exact x.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [smul_add, map_add, a, b]⟩
  .of_equiv (LinearEquiv.ofBijective e ((Variety.Rep.bijective_iso B.iso).comp (TensorProduct.comm k _ _).bijective))

theorem good (h : X.O.Good (b - g)) : M.Good b :=
  (Mod.good_congr B.iso.hom.mod (Variety.Rep.bijective_iso B.iso)).1 (Mod.good_twist.2 (ClassSpace.Line.good_copies _ (by rwa [← sub_eq_add_neg])))

variable [X.Projective]

def coords (b : X.G) : (Fin (finrank k (X.deg (b + -g))) → Fin n → R) ≃ₗ[R] M.Part b :=
  let f := finBasis k (X.deg (b + -g))
  let e := equivFinsuppOfBasisRight (M := Fin n → R) f ≪≫ₗ Finsupp.linearEquivFunOnFinite ..
  (e.toAddEquiv.toLinearEquiv fun (r : R) x => x.inductionOn (fun _ _ => funext (by simp [e, smul_tmul', smul_comm r])) (by simp +contextual)).symm ≪≫ₗ B.part b

theorem finite (b : X.G) : Module.Finite R (M.Part b) := .equiv (B.coords b)

theorem isSheaf : M.IsSheaf := Variety.Rep.IsFree.isSheaf ⟨Fin n → R, _, _, _, _, inferInstance, inferInstance, _, Variety.Rep.like_of_iso B.iso.symm⟩

theorem realModuleDim_part (b : X.G) : rdim R (M.Part b) = n * finrank k (X.deg (b - g)) := by
  rw [← realModuleDim_congr (B.coords b), sub_eq_add_neg]
  simp [mul_comm]

theorem erank_le (u : M ⟶ N) (b : X.G) : erank ((partF R b).map u) ≤ .ofReal (finrank k (X.deg (b + -g)) * ∑ a, wt R (u (B.v a))) := by
  let f := finBasis k (X.deg (b + -g))
  let val : N.Part b →ₗ[R] N := ⟨⟨Rep.Part.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (moduleLength_congr (Submodule.equivMapOfInjective val Rep.Part.val_injective (u.part b).range)).trans_le <|
    (moduleLength_mono ?_).trans ((moduleLength_iSup_le fun p : _ × _ => R ∙ (f p.1).1 • u (B.v p.2)).trans ?_)
  · rw [← LinearMap.range_comp]
    refine Set.range_subset_iff.2 ((B.part b).surjective.forall.2 fun x => x.inductionOn (fun r c => ?_) fun _ _ a b => by simpa only [map_add] using! add_mem a b)
    change u (B.iso.hom (c.1 ⊗ₜ r)) ∈ _
    rw [iso_tmul, ← f.sum_repr c]
    simp only [Submodule.coe_sum, Finset.sum_smul, map_sum, u.comm, Submodule.coe_smul, smul_assoc, LinearMap.map_smul_of_tower u.mod.hom]
    exact sum_mem fun a _ => sum_mem fun l _ => Submodule.smul_mem _ (r a)
      (Submodule.smul_of_tower_mem _ _ (Submodule.mem_iSup_of_mem (l, a) (Submodule.mem_span_singleton_self _)))
  · simp only [tsum_fintype, moduleDim_eq_realDim, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => realModuleDim_nonneg]
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun p _ => wt_map_le (DistribSMul.toLinearMap R N (f p.1).1) (u (B.v p.2))).trans ?_)
    simp [Fintype.sum_prod_type]

end Based

variable [X.Projective]

theorem exists_cover (s : M.IsSheaf) (h : M.Regular X.pol g) :
    ∃ (n : ℕ) (b : X.G) (u : X.freeOn R (Fin n → R) (-b) ⟶ M), X.Null (M ⧸ u.hom.range) ∧ (Variety.Rep.ker u).IsSheaf ∧ ∃ g, (Variety.Rep.ker u).Regular X.pol g := by
  let b := g + X.width • X.pol
  have := s.finite 0 b
  have := Module.Finite.equiv (LinearEquiv.ofBijective _ (Variety.Rep.bijective_toCohomology_part (h X.width))).symm
  obtain ⟨n, f, onto⟩ := Module.Finite.exists_fin' R (M.Part b)
  have le : M.spanDeg {b} ≤ (M.fromFree f).hom.range := Mod.spanDeg_le.2 <| by
    rintro _ rfl m hm
    obtain ⟨r, e⟩ := onto ⟨m, hm⟩
    exact ⟨(1 : X.A) ⊗ₜ r, (M.fromFree_tmul ..).trans (by simp [e])⟩
  have mem {t} (l : X.width ≤ t) m (hm : m ∈ M.deg (g + t • X.pol)) := le (h.mem_spanDeg (S := X.coordinates) (by simp) l hm)
  have null : X.Null (M ⧸ (M.fromFree f).hom.range) := Mod.null_of_ray (M := .coker (M.fromFree f).mod) (g := b) X.ample_pol fun t =>
    Mod.quot_deg_eq_bot fun m hm => mem (Nat.le_add_right _ t) m (by rwa [add_smul, ← add_assoc])
  let B : Based (X.freeOn R (Fin n → R) (-b)) n b := ⟨.refl _⟩
  obtain ⟨t, reg⟩ := (X.polarises_pol.eventually_regular X.O 0).exists
  exact ⟨n, b, _, null, (Variety.Rep.short_ker _ ((Mod.surjOn_univ (M.fromFree f).mod).2 null)).isSheaf₁ B.isSheaf s, _, (h.add t).ker (S := X.coordinates) X.ample_pol (r := X.width) (by simp)
    (M.fromFree f).mod (fun l => B.good (by convert reg l using 1; module)) fun m hm => mem (Nat.le_add_left _ t) m (by rwa [add_smul, ← add_assoc])⟩

structure IsFreeComplex (K : CochainComplex (X.Rep R) ℤ) (m : ℕ) (n : ℤ → ℕ) (g : ℤ → X.G) : Prop where
  based (p) : Nonempty (Based (K.X p) (n p) (g p))
  zero {p : ℤ} : p < -m ∨ 0 < p → n p = 0

set_option backward.isDefEq.respectTransparency false in
theorem exists_chain (s : M.IsSheaf) (h : M.Regular X.pol g) (m : ℕ) : ∃ C : ChainComplex (X.Rep R) ℕ,
    (∀ p, ∃ n g, Nonempty (Based (C.X p) n g) ∧ (m + 1 < p → n = 0)) ∧ (∀ p < m, negligible X R (C.homology (p + 1))) ∧
      ∃ u : C.homology 0 ⟶ M, (negligible X R).isoModSerre u := by
  let P (M : X.Rep R) := M.IsSheaf ∧ ∃ g, M.Regular X.pol g
  let q := Serre.q (negligible X R)
  have (p : ℕ) (M : X.Rep R) : ∃ (L : X.Rep R) (u : L ⟶ M), (∃ n g, Nonempty (Based L n g) ∧ (m + 1 < p → n = 0)) ∧
      (p ≤ m + 1 → P M → Epi (q.map u) ∧ P (.ker u)) := by
    by_cases c : p ≤ m + 1 ∧ P M
    · obtain ⟨n, b, u, z, h⟩ := exists_cover c.2.1 c.2.2.choose_spec
      exact ⟨_, u, ⟨n, b, ⟨⟨.refl _⟩⟩, by omega⟩, fun _ _ => ⟨(ObjectProperty.SerreClassLocalization.epi_map_iff q (negligible X R) u).2
        ((negligible X R).prop_of_iso (cokernelIso u).symm (negligible_of_torsion z)), h⟩⟩
    · exact ⟨_, 0, ⟨0, 0, ⟨⟨.refl _⟩⟩, by simp⟩, fun a b => (c ⟨a, b⟩).elim⟩
  choose L u based step using this
  let Z (p : ℕ) : X.Rep R := Nat.rec (motive := fun _ => X.Rep R) M (fun p M => Variety.Rep.ker (u p M)) p
  have good p (l : p ≤ m + 1) : P (Z p) := by
    induction p with
    | zero => exact ⟨s, g, h⟩
    | succ p ih => exact (step p _ (by omega) (ih (by omega))).2
  let d p : L (p + 1) (Z (p + 1)) ⟶ L p (Z p) := u (p + 1) (Z (p + 1)) ≫ Variety.Rep.fromKer (u p (Z p))
  have ker {L M N : X.Rep R} (u : M ⟶ N) (v : L ⟶ .ker u) : (v ≫ Variety.Rep.fromKer u) ≫ u = 0 := Variety.Rep.hom_ext fun x => (v x).2
  have zero p : d p ≫ u p (Z p) = _ := ker (u p (Z p)) (u (p + 1) (Z (p + 1)))
  have exact p (l : p ≤ m) : ((ShortComplex.mk _ _ (zero p)).map q).Exact := by
    have e := Mod.exact_incl (u p (Z p)).mod
    let φ := q.mapShortComplex.map (⟨u (p + 1) (Z (p + 1)), 𝟙 _, 𝟙 _, rfl, rfl⟩ : ⟨_, _, zero p⟩ ⟶ ShortComplex.mk (Variety.Rep.fromKer _) _ (comp_eq_zero e))
    exact (@ShortComplex.exact_iff_of_epi_of_isIso_of_mono _ _ _ _ _ φ (step (p + 1) _ (by omega) (good (p + 1) (by omega))).1 (q.map_isIso (𝟙 _)) (q.map_mono (𝟙 _))).2
      (((exact_rep _).2 e).map q)
  let C := ChainComplex.of (fun p => L p (Z p)) d fun p => (reassoc_of% zero (p + 1)) _ |>.trans zero_comp
  have Cd p : C.d (p + 1) p = d p := ChainComplex.of_d (fun p => L p (Z p)) d p
  refine ⟨C, fun _ => based .., fun p l => ?_, (C.isoHomologyι₀).hom ≫ C.descOpcycles (u 0 M) 1 (by simp) (Cd 0 ▸ zero 0), ?_⟩
  · let φ := q.mapShortComplex.map (⟨𝟙 _, 𝟙 _, Variety.Rep.fromKer (u p (Z p)), Cd (p + 1), Cd p⟩ : ⟨_, _, zero (p + 1)⟩ ⟶ C.sc' (p + 2) (p + 1) p)
    have := (mono_rep (Variety.Rep.fromKer (u p (Z p)))).2 Subtype.val_injective
    have := (@ShortComplex.exact_iff_of_epi_of_isIso_of_mono _ _ _ _ _ φ (q.map_epi (𝟙 _)) (q.map_isIso (𝟙 _)) (q.map_mono (Variety.Rep.fromKer _))).1 (exact _ l)
    exact (Serre.isZero_q _).1 (((ShortComplex.exact_iff_isZero_homology _).1 this).of_iso
      (q.mapIso (C.homologyIsoSc' (p + 2) _ p (by simp) (by simp)) ≪≫ (ShortComplex.mapHomologyIso _ q).symm))
  · have e := (exact 0 m.zero_le)
    have : Epi ((ShortComplex.mk _ _ (zero 0)).map q).g := (step 0 M (by omega) (good 0 (by omega))).1
    rw [← Serre.isIso_q, q.map_comp, isIso_comp_left_iff]
    have a : q.map (u 0 M) ≫ _ = _ := e.g_desc (q.map (C.pOpcycles 0)) ((q.map_comp (d 0) _).symm.trans 
      ((congrArg q.map (Cd 0 ▸ C.d_pOpcycles 1 0 : d 0 ≫ C.pOpcycles 0 = 0)).trans (q.map_zero ..)))
    refine ⟨_, (cancel_epi (q.map (C.pOpcycles 0))).1 (by rw [← q.map_comp_assoc, C.p_descOpcycles, a, Category.comp_id]), this.left_cancellation _ _ ?_⟩
    exact ((reassoc_of% a) _).trans (by rw [← q.map_comp, C.p_descOpcycles]; exact (Category.comp_id _).symm)

theorem exists_isFreeComplex (s : M.IsSheaf) (m : ℕ) : ∃ K n g F, IsFreeComplex K (m + 1) n g ∧ IsExt F ((Cx.Q X R).obj K) ((Cx.of X R).obj M) ∧ ∀ j ≥ (-m : ℤ), F.ExactAt j := by
  obtain ⟨t, r⟩ := (s.eventually X.ample_pol 0).exists
  obtain ⟨C, based, exact, u, iso⟩ := exists_chain (M.like_H.isSheaf s) (fun n => (r n).good) m
  let K := C.extend ComplexShape.embeddingDownNat
  have zero {p : ℤ} (l : 0 < p) : IsZero (K.X p) := C.isZero_extend_X _ _ fun n => by simp; omega
  have (p : ℤ) : ∃ n g, Nonempty (Based (K.X p) n g) ∧ (p < -(m + 1 : ℕ) ∨ 0 < p → n = 0) := by
    obtain l | l := lt_or_ge 0 p
    · exact ⟨0, 0, ⟨⟨(Based.isZero (n := 0) ⟨.refl _⟩ rfl).iso (zero l)⟩⟩, by simp⟩
    obtain ⟨p, rfl⟩ := Int.exists_eq_neg_ofNat l
    obtain ⟨n, g, ⟨B⟩, z⟩ := based p
    exact ⟨n, g, ⟨⟨B.iso ≪≫ (C.extendXIso _ rfl).symm⟩⟩, by omega⟩
  choose n g based z using this
  have T := Derived.isTri_Q (negligible X R) (CochainComplex.shortComplexTruncLE_shortExact K (-1))
  have := (Derived.isIso_of_iff u).2 iso
  let G := CochainComplex.truncGE K 0
  have := (Derived.isIso_of_iff _).2 (Cx.isoModSerre_toCohomology G 0)
  obtain ⟨e⟩ := Cx.nonempty_iso_H (E := (Cx.Q X R).obj G) fun j n => (negligible X R).prop_of_isZero <| by
    obtain l | l := n.lt_or_gt
    · exact G.isZero_of_isGE 0 j l
    · have : CochainComplex.IsStrictlyLE K 0 := (CochainComplex.isStrictlyLE_iff ..).2 fun _ => zero
      exact G.isZero_of_isLE 0 j l
  have := CochainComplex.quasiIsoAt_πTruncGE K 0 0 le_rfl
  refine ⟨K, n, g, _, ⟨based, z _⟩, T.isExt.iso₃ (asIso ((Cx.Q X R).map (CochainComplex.shortComplexTruncLEX₃ToTruncGE K (-1) 0 rfl)) ≪≫ e ≪≫
    (asIso ((Cx.of X R).map ((Cx.toH X R 0).app G))).symm ≪≫ (Cx.of X R).mapIso ((isoOfQuasiIsoAt (CochainComplex.πTruncGE K 0) 0).symm ≪≫
      C.extendHomologyIso _ (j := 0) rfl) ≪≫ asIso ((Cx.of X R).map u) ≪≫ (Cx.iso_of_like M.like_H).some.symm), fun j l => ?_⟩
  obtain c | c := lt_or_ge (-1) j
  · exact (negligible X R).prop_of_isZero ((CochainComplex.truncLE K (-1)).isZero_of_isLE (-1) j c)
  have := CochainComplex.quasiIsoAt_ιTruncLE K (-1) j c
  exact (negligible X R).prop_of_iso (isoOfQuasiIsoAt (CochainComplex.ιTruncLE K (-1)) j ≪≫ C.extendHomologyIso _ (by simp; omega)).symm (exact (-j - 1).toNat (by omega))

end GaussianCohomology.Extend
