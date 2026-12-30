import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
import Mathlib.RingTheory.Polynomial.IsIntegral
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
theorem int_alg {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (R : Subalgebra ℂ A) (a : Finset (Fin n) → A)
    (h0 : a ∅ = 1) (B : Finset (Fin n)) (hm : ∀ S ⊆ B, ∀ S' ⊆ Bᶜ, a (S ∪ S') = a S * a S')
    (hR : ∀ r, ∑ S ∈ powersetCard r univ, a S ∈ R) : IsIntegral R (a B) := by
  let Q : Finset (Fin n) → A[X] := fun U => ∑ S ∈ powerset U, monomial (U.card - S.card) (a S)
  have cf : ∀ U k, (Q U).coeff k = ∑ S ∈ powerset U, if U.card - S.card = k then a S else 0 := fun U k => by
    simp [Q, coeff_monomial]
  have mo : ∀ U, (Q U).Monic := fun U => monic_of_natDegree_le_of_coeff_eq_one U.card
    (natDegree_sum_le_of_forall_le _ _ fun S _ => (natDegree_monomial_le _).trans (Nat.sub_le _ _)) (by
      rw [cf, sum_eq_single ∅ (fun S x y => if_neg (by
        have := card_le_card (mem_powerset.1 x); have := card_pos.2 (nonempty_iff_ne_empty.2 y); omega)) (by simp)]
      simp [h0])
  have mu : Q univ = Q B * Q Bᶜ := by
    simp only [Q, sum_mul_sum, monomial_mul_monomial]
    rw [← sum_product']
    refine (sum_nbij' (fun p => p.1 ∪ p.2) (fun T => (T ∩ B, T ∩ Bᶜ)) (by simp) (by simp) (fun p hp => ?_)
      (fun T _ => by simp [← inter_union_distrib_left]) fun p hp => ?_).symm
    · simp only [mem_product, mem_powerset] at hp
      have a1 := hp.1; have a2 := hp.2
      ext x <;> have := @a1 x <;> have := @a2 x <;> simp at * <;> tauto
    · simp only [mem_product, mem_powerset] at hp
      have := card_le_card hp.1; have := card_le_card hp.2; have := card_add_card_compl B
      rw [hm _ hp.1 _ hp.2, card_union_of_disjoint (disjoint_of_subset_left hp.1 (disjoint_of_subset_right hp.2
        disjoint_compl_right)), card_univ]
      congr 2; omega
  obtain ⟨p, p1, -, p2⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap R A) ((lifts_iff_coeff_lifts _).2 fun k => by
    refine ⟨⟨(Q univ).coeff k, ?_⟩, rfl⟩
    rw [cf, ← sum_filter]
    rcases le_or_gt k n with l | l
    · convert hR (n - k) using 2
      ext S; have := card_le_univ S; simp at this ⊢; omega
    · rw [filter_false_of_mem fun S _ => by simp; omega]; exact zero_mem _) (mo univ)
  have := isIntegral_coeff_of_dvd p (Q B) p2 (mo B) (p1 ▸ ⟨_, mu⟩) 0
  rwa [cf, sum_eq_single B (fun S x y => if_neg (by
    have := card_lt_card (lt_of_le_of_ne (mem_powerset.1 x) y); omega)) (by simp), if_pos (by simp)] at this
open scoped IsMulCommutative in
theorem int_end {n : ℕ} {X : Type} [AddCommGroup X] [Module ℂ X] {T : Set (Module.End ℂ X)}
    (cm : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x) (Y : Submodule ℂ X) (w : Finset (Fin n) → ℂ)
    (a : Finset (Fin n) → Module.End ℂ X) (ha : ∀ S, a S ∈ T)
    (h0 : w ∅ • a ∅ = 1) (B : Finset (Fin n)) (hm : ∀ S ⊆ B, ∀ S' ⊆ Bᶜ, w (S ∪ S') • a (S ∪ S') = (w S • a S) * (w S' • a S'))
    (hR : ∀ r, ∀ y ∈ Y, ∑ S ∈ powersetCard r univ, w S • a S y ∈ Y) (hw : w B ≠ 0) {c} (hc : c ∈ T)
    (cY : ∀ y ∈ Y, c y ∈ Y) : ∃ (N : ℕ) (b : ℕ → Module.End ℂ X), (∀ j, ∀ y ∈ Y, b j y ∈ Y) ∧
      (c * a B) ^ N + ∑ j ∈ range N, (c * a B) ^ j * b j = 0 := by
  have := Algebra.isMulCommutative_adjoin ℂ (s := T) fun x hx y hy _ => cm x hx y hy
  let R : Subalgebra ℂ (Algebra.adjoin ℂ T) :=
    { carrier := {x | ∀ y ∈ Y, x.1 y ∈ Y}
      mul_mem' := fun p q y h => p _ (q y h)
      add_mem' := fun p q y h => Y.add_mem (p y h) (q y h)
      algebraMap_mem' := fun c y h => Y.smul_mem c h }
  have i1 := int_alg R (fun S => w S • ⟨a S, Algebra.subset_adjoin (ha S)⟩) (Subtype.ext h0) B
    (fun S p S' q => Subtype.ext (hm S p S' q)) fun r y h => by simpa using hR r y h
  obtain ⟨p, p1, p2⟩ := (isIntegral_algebraMap (x := (⟨(w B)⁻¹ • ⟨c, Algebra.subset_adjoin hc⟩,
    R.smul_mem (by exact cY) _⟩ : R))).mul i1
  rw [← aeval_def, aeval_eq_sum_range, sum_range_succ, p1.coeff_natDegree, one_smul, add_comm,
    show algebraMap R _ _ = (w B)⁻¹ • (⟨c, Algebra.subset_adjoin hc⟩ : Algebra.adjoin ℂ T) from rfl,
    smul_mul_smul_comm, inv_mul_cancel₀ hw, one_smul] at p2
  simp only [Algebra.smul_def, mul_comm (algebraMap R _ _)] at p2
  exact ⟨p.natDegree, fun j => (p.coeff j).1.1, fun j => (p.coeff j).2, by simpa using congrArg Subtype.val p2⟩
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n}
def HS (n : ℕ) (v : Pl F) : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ) where
  carrier := {f | FSmooth f ∧ HasCompactSupport f ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, f (k * g) = f g}
  zero_mem' := ⟨FSmooth.zero, HasCompactSupport.zero, by simp⟩
  add_mem' := fun a b => ⟨a.1.add b.1, a.2.1.add b.2.1, fun k h g => by simp [a.2.2 k h, b.2.2 k h]⟩
  smul_mem' := fun c _ a => ⟨a.1.smul c, a.2.1.smul_left, fun k h g => by simp [a.2.2 k h]⟩
theorem rInv_HS : IsRightInvariantSpace (HS n v) := fun g _ h => ⟨h.1.rt g, hasCompactSupport_translate h.2.1 g, fun k x y => by simp [mul_assoc, h.2.2 k x]⟩
abbrev ρH (n : ℕ) (v : Pl F) : Representation ℂ (GL (Fin n) (Fv F v)) (HS n v) := rInv_HS.rep
theorem ρH_smooth : Smooth (ρH n v) := fun f => by
  convert f.2.1 using 1
  simp only [FSmooth, Subtype.ext_iff, IsRightInvariantSpace.rep_val]
abbrev νV (β : Blocks n) (v : Pl F) : Measure (unipotentRadicalGL β.wt (Fv F v)) := normalizedHaar _ {u | u.1 ∈ IntegralGLSubgroup v (Fin n)}
def unipotentRadicalIntegral (β : Blocks n) (v : Pl F) : HS n v →ₗ[ℂ] ℂ where
  toFun f := ∫ u : unipotentRadicalGL β.wt (Fv F v), f.1 u.1 ∂νV β v
  map_add' f f' := by
    have i : ∀ f : HS n v, Integrable (fun u : unipotentRadicalGL β.wt (Fv F v) => f.1 u.1) (νV β v) := fun f =>
      (f.2.1.isLocallyConstant.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (f.2.2.1.comp_isClosedEmbedding (isClosed_unipotentRadicalGL _).isClosedEmbedding_subtypeVal)
    exact integral_add (i f) (i f')
  map_smul' c f := integral_const_mul _ _
theorem lV_invariant_radGL {u} (hu : u ∈ unipotentRadicalGL β.wt (Fv F v)) (f : HS n v) : unipotentRadicalIntegral β v (ρH n v u f) = unipotentRadicalIntegral β v f := by
  have : (νV β v).IsMulRightInvariant := right_of_conj integralGLSubgroup_compact integralGLSubgroup_open (isClosed_unipotentRadicalGL _) (fun u hu =>
    let ⟨μ, h⟩ := exists_conj_K (u := u) fun a b l => mem_unipotentRadicalGL.1 hu a b (by simpa [Blocks.wt] using β.mono l); ⟨_, h⟩) _
  exact integral_mul_right_eq_self (fun x : unipotentRadicalGL β.wt (Fv F v) => f.1 x.1) ⟨u, hu⟩
theorem V_conj (y : LL β v) {u} (hu : u ∈ unipotentRadicalGL β.wt (Fv F v)) : y.1 * u * y.1⁻¹ ∈ unipotentRadicalGL β.wt (Fv F v) := by
  obtain ⟨l, hl, -⟩ := exists_inQ_eq_levi (mem_LL_iff.1 y.2)
  have := (hl.mul (Blocks.hasLeviComponent_one_iff.2 hu)).mul hl.inv
  exact Blocks.hasLeviComponent_one_iff.1 (by convert this using 1; funext i; simp)
def IsSphericalVectorGL (f : HS n v) : Prop := ∀ k ∈ IntegralGLSubgroup v (Fin n), ρH n v k f = f
def FX (β : Blocks n) {f : HS n v} (h : IsSphericalVectorGL f) : LeviSphericalFunctions β v := ⟨fun y => unipotentRadicalIntegral β v (ρH n v y.1 f), fun k hk => funext fun y => by
  simp [h k.1 hk]⟩
theorem exists_sum_tt_FX_eq_FX {f : HS n v} (h : IsSphericalVectorGL f) (T : Finset (Fin n)) : ∃ f', ∃ h' : IsSphericalVectorGL f',
    ∑ S ∈ powersetCard T.card univ, (((δnh v (ind S))⁻¹ : ℝ) : ℂ) • tt (leviTorusElement β v (ind S)) (FX β h) = FX β h' := by
  let D : AD (ρH n v) (IntegralGLSubgroup v (Fin n)) fun _ => 1 := ⟨ρH_smooth, integralGLSubgroup_compact, chr_one _⟩
  let D' : AD ((ρH n v).comp (LL β v).subtype) (LeviIntegralPoints β v) fun _ => 1 :=
    ⟨fun x => (ρH_smooth x).preimage continuous_subtype_val, KL_cpt, chr_one _⟩
  have fx : IsSphericalVectorGL (av D (ρH n v (tμ n v (ind T)) f)) := fun k hk => by simpa using smul_action_average D hk _
  refine ⟨((HeckeFormulaConstant v T)⁻¹ : ℂ) • av D (ρH n v (tμ n v (ind T)) f), fun k hk => by rw [map_smul, fx k hk],
    Subtype.ext (funext fun y => ?_)⟩
  let l : HS n v →ₗ[ℂ] ℂ := unipotentRadicalIntegral β v ∘ₗ ρH n v y.1 ∘ₗ av D'
  have l1 : ∀ x, l x = ∫ k : LeviIntegralPoints β v, unipotentRadicalIntegral β v (ρH n v (y.1 * k.1.1) x) ∂normalizedHaar _ Set.univ := fun x => by
    simpa [l] using linear_av_eq_integral D' x (unipotentRadicalIntegral β v ∘ₗ ρH n v y.1)
  have := integral_eq_CT_mul_sum_powersetCard T (fun g => l (ρH n v g f)) (fun k hk g => by simp [h k hk]) fun u hu S => by
    obtain ⟨m, hm⟩ := β.exists_hasLeviComponent (p := u) fun a b c => by
      have := lt_of_not_ge fun z => c.not_ge (β.mono z)
      rw [hu.1 a b this.le, one_apply_ne this.ne']
    have a := average_smul_action D' (j := ⟨_, m, rfl⟩) (levi_K (LA.levi_mem_integralGL_of_mem hm hu.2)) (ρH n v (tμ n v (ind S)) f)
    have : l (ρH n v (β.levi m * tμ n v (ind S)) f) = l (ρH n v (tμ n v (ind S)) f) := by
      simpa [l] using congrArg (unipotentRadicalIntegral β v ∘ₗ ρH n v y.1) a
    rw [← this, l1, l1]
    congr 1; funext k
    rw [← lV_invariant_radGL (V_conj (y * k.1) (Blocks.hasLeviComponent_iff_mul_inv_mem.1 hm)) (ρH n v _ (ρH n v (β.levi m * _) f))]
    simp only [← Module.End.mul_apply, ← map_mul, Subgroup.coe_mul]
    congr 3; group
  have e := linear_av_eq_integral D (ρH n v (tμ n v (ind T)) f) l
  simp only [one_mul, ← Module.End.mul_apply (ρH n v _), ← map_mul, this] at e
  have e' : l (av D (ρH n v (tμ n v (ind T)) f)) = unipotentRadicalIntegral β v (ρH n v y.1 (av D (ρH n v (tμ n v (ind T)) f))) :=
    congrArg (unipotentRadicalIntegral β v ∘ₗ ρH n v y.1) (average_eq_self_of_fixed₂ D' fun k hk => by simpa using fx k.1 hk)
  have c0 : (HeckeFormulaConstant v T : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_CT T).ne'
  simp only [FX, map_smul, smul_eq_mul, ← e', e, inv_mul_cancel_left₀ c0, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul, Pi.smul_apply]
  simp [tt, eK, mul_assoc, l1, leviTorusElement]
def SphericalImageSubmodule (β : Blocks n) (v : Pl F) : Submodule ℂ (LeviSphericalFunctions β v) where
  carrier := {x | ∃ f, ∃ h : IsSphericalVectorGL f, x = FX β h}
  zero_mem' := ⟨0, fun _ _ => map_zero _, Subtype.ext (funext fun y => by simp [FX])⟩
  add_mem' := by
    rintro _ _ ⟨f1, h1, rfl⟩ ⟨f2, h2, rfl⟩
    exact ⟨f1 + f2, fun k x => by rw [map_add, h1 k x, h2 k x], Subtype.ext (funext fun y => by simp [FX])⟩
  smul_mem' := by
    rintro c _ ⟨f, h, rfl⟩
    exact ⟨c • f, fun k x => by rw [map_smul, h k x], Subtype.ext (funext fun y => by simp [FX])⟩
theorem t0 : tt (leviTorusElement β v 0) = 1 := LinearMap.ext fun f => Subtype.ext (by
  rw [show leviTorusElement β v 0 = 1 from Subtype.ext tμ_zero, tt_cen (by simp)]; simp)
theorem tc {μ : Fin n → ℤ} (ν) (h : ∀ a b, β.blk a = β.blk b → μ a = μ b) :
    tt (leviTorusElement β v μ) * tt (leviTorusElement β v ν) = tt (leviTorusElement β v (μ + ν)) := by
  rw [leviTorusElement_add]; exact tt_mul fun k hk => ⟨1, one_mem _, k, hk, by rw [← mul_tL_comm h]; group⟩
def μi (β : Blocks n) (i : Fin β.r) : Fin n → ℤ := fun a => if β.blk a = i then -1 else 0
theorem cm (i : Fin β.r) (j : ℕ) (a b) (e : β.blk a = β.blk b) : (j • μi β i) a = (j • μi β i) b := by simp [μi, e]
theorem tp (i : Fin β.r) (j : ℕ) : tt (leviTorusElement β v (μi β i)) ^ j = tt (leviTorusElement β v (j • μi β i)) := by
  induction j with
  | zero => simp [t0]
  | succ j ih => rw [pow_succ, ih, tc _ (cm i j), succ_nsmul]
theorem z_int (i : Fin β.r) : ∃ (N : ℕ) (b : ℕ → Module.End ℂ (LeviSphericalFunctions β v)), (∀ j, ∀ y ∈ SphericalImageSubmodule β v, b j y ∈ SphericalImageSubmodule β v) ∧
    tt (leviTorusElement β v (N • μi β i)) + ∑ j ∈ range N, tt (leviTorusElement β v (j • μi β i)) * b j = 0 := by
  classical
  let B := univ.filter fun a => β.blk a ≠ i
  have := int_end (T := Set.range tt) (by rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩; exact tt_comm g h) (SphericalImageSubmodule β v)
    (fun S => (((δnh v (ind S))⁻¹ : ℝ) : ℂ)) (fun S => tt (leviTorusElement β v (ind S))) (fun _ => ⟨_, rfl⟩)
    (by simp [show ind (∅ : Finset (Fin n)) = 0 from funext fun _ => by simp [ind], δnh_zero, t0]) B
    (fun S p S' q => by
      have e : ind (S ∪ S') = ind S' + ind S := funext fun a => by
        have := @p a; have := @q a
        simp only [ind, mem_union, Pi.add_apply, mem_compl] at *; split_ifs <;> simp_all
      rw [e, δnh_add, ← tt_blk i (μ := ind S') (ν := ind S)
        (fun a x => if_neg fun y => mem_compl.1 (q y) (by simp [B, x])) (fun a x => if_neg fun y => by
          simpa [B, x] using p y), smul_mul_smul_comm, tt_comm]
      push_cast; rw [mul_inv, mul_comm])
    (fun r y h => by
      obtain ⟨f, h, rfl⟩ := h
      rcases le_or_gt r n with l | l
      · obtain ⟨T, rfl⟩ := exT r l
        exact exists_sum_tt_FX_eq_FX h T
      · rw [powersetCard_eq_empty.2 (by simpa)]; exact zero_mem _)
    (by exact_mod_cast (inv_pos.2 (δnh_pos _)).ne') (c := tt (leviTorusElement β v fun _ => -1)) ⟨_, rfl⟩ (by
      rintro _ ⟨f, h, rfl⟩
      exact ⟨ρH n v (tμ n v fun _ => -1) f, fun k x => by
        rw [← Module.End.mul_apply, ← map_mul, tμ_const_comm, map_mul, Module.End.mul_apply, h k x],
        Subtype.ext (by rw [tt_cen (mul_tL_comm (by simp))]; funext y; simp [FX, leviTorusElement])⟩)
  simpa only [tc (β := β) (v := v) (μ := fun _ => -1) _ (by simp), tp, show (fun _ => -1) + ind B = μi β i from
    funext fun a => by simp only [μi, ind, B, Pi.add_apply, mem_filter]; split_ifs <;> simp_all] using this
open Classical in
def f0 (n : ℕ) (v : Pl F) : HS n v := ⟨(IntegralGLSubgroup v (Fin n) : Set _).indicator (fun _ => 1), smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => funext fun g => by
    simp [Set.indicator, Subgroup.mul_mem_cancel_right _ hk]⟩,
  HasCompactSupport.intro integralGLSubgroup_compact fun g hg => Set.indicator_of_notMem hg _, fun k hk g => by
    simp [Set.indicator, Subgroup.mul_mem_cancel_left _ hk]⟩
open Classical in
theorem lV_f0_eq_ite : ∀ x ∈ LL β v, unipotentRadicalIntegral β v (ρH n v x (f0 n v)) = if x ∈ IntegralGLSubgroup v (Fin n) then 1 else 0 := fun x hx => by
  change ∫ u : unipotentRadicalGL β.wt (Fv F v), (IntegralGLSubgroup v (Fin n) : Set _).indicator (fun _ => (1 : ℂ)) (u.1 * x) ∂_ = _
  split_ifs with k
  · rw [show (fun u : unipotentRadicalGL β.wt (Fv F v) => _) = {u : unipotentRadicalGL β.wt (Fv F v) | u.1 ∈ IntegralGLSubgroup v (Fin n)}.indicator
      fun _ => (1 : ℂ) from funext fun u => by simp [Set.indicator, Subgroup.mul_mem_cancel_right _ k],
      integral_indicator_const _ (isOpen_unipotentRadicalGL_integral _).measurableSet]
    simp [Measure.real, haarRadGL_K]
  · refine integral_eq_zero_of_ae (.of_forall fun u => Set.indicator_of_notMem (fun z => k ?_) _)
    obtain ⟨m, hm, rfl⟩ := exists_inQ_eq_levi (mem_LL_iff.1 hx)
    exact levi_K fun j => by simpa using LA.levi_mem_integralGL_of_mem ((Blocks.hasLeviComponent_one_iff.2 u.2).mul hm) z j
theorem e6Satake (F : Type) [Field F] [NumberField F] (n : ℕ) : E6Satake F n := by
  classical
  intro β v i
  let μ := μi β i
  have ez : ∀ j : ℕ, (zBlk β v i ^ j)⁻¹ = tμ n v (j • μ) := fun j => by
    rw [tμ_nsmul, ← inv_pow, zBlk, ← diagonalGL_inv₃, tμ]; congr 2; funext a; simp only [μ, μi, Pi.inv_apply]; split_ifs <;> simp
  obtain ⟨N, b, p1, p2⟩ := z_int (v := v) i
  have h0 : IsSphericalVectorGL (f0 n v) := fun k hk => Subtype.ext (funext fun g => by
    simp [f0, Set.indicator, Subgroup.mul_mem_cancel_right _ hk])
  choose f hf e using fun j => p1 j _ ⟨_, h0, rfl⟩
  let D : GL (Fin n) (Fv F v) → ℂ := fun g => LA.mono v (LA.ee β g) fun i => -2 * β.rho i
  have D0 : ∀ g, D g ≠ 0 := fun g => prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (LA.qp_residueCard_ne_zero _ _)
  have Dm : ∀ x ∈ LL β v, ∀ g, D (x * g) = D x * D g := fun x hx g => by
    obtain ⟨l, hl, -⟩ := exists_inQ_eq_levi (mem_LL_iff.1 hx)
    simp only [D, LA.ee_mul_eq_add_of_inQ hl, LA.mono_add]
  refine ⟨N, fun j => (D (tμ n v (N • μ)) / D (tμ n v ((j : ℕ) • μ))) • (f j).1,
    fun j => ⟨(f j).2.2.1.smul_left, fun k hk g => ⟨by simp [(f j).2.2.2 k hk], by
      simpa using Or.inl (congrFun (congrArg Subtype.val (hf j k hk)) g)⟩⟩, fun y hy l hl => ?_⟩
  have hy := mem_LL_iff.2 hy
  have key := congrArg (fun a : Module.End ℂ (LeviSphericalFunctions β v) => (a (FX β h0)).1 ⟨y, hy⟩) p2
  have ev : ∀ (j : ℕ) {g} (h : IsSphericalVectorGL g), (tt (leviTorusElement β v (j • μi β i)) (FX β h)).1 ⟨y, hy⟩ =
      unipotentRadicalIntegral β v (ρH n v (tμ n v (j • μ) * y) g) := fun j g h => by
    rw [tt_cen (mul_tL_comm (cm i j)), rightTranslate_apply₂, mul_tL_comm (cm i j)]; rfl
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, ev, Submodule.coe_sum, Module.End.mul_apply, e,
    LinearMap.sum_apply, Finset.sum_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply, Pi.zero_apply] at key
  have tL' : ∀ μ, tμ n v μ ∈ LL β v := fun μ => dg_mem_LL _
  rw [lV_f0_eq_ite _ (mul_mem (tL' _) hy), ← Fin.sum_univ_eq_sum_range
    (fun j => unipotentRadicalIntegral β v (ρH n v (tμ n v (j • μ) * y) (f j)))] at key
  simp only [ez] at hl ⊢
  rw [sum_congr rfl (g := fun j : Fin N => D (tμ n v (N • μ) * y) *
    unipotentRadicalIntegral β v (ρH n v (tμ n v ((j : ℕ) • μ) * y) (f j))) fun j _ => by
      have := LA.monomial_blockExponent_eq_prod (hl j) (one_mem _) fun i => -2 * β.rho i
      rw [mul_one] at this
      rw [ctQ, ← this, show LA.mono v _ _ = D (tμ n v ((j : ℕ) • μ) * y) from rfl, Dm _ (tL' _), Dm _ (tL' _)]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
      have := D0 (tμ n v ((j : ℕ) • μ))
      change _ * (_ * unipotentRadicalIntegral β v (ρH n v _ (f j))) = _
      field_simp, ← mul_sum, eq_neg_of_add_eq_zero_right key]
  split_ifs with k
  · rw [show D _ = 1 from by simp only [D, LA.ee_eq_zero_of_mem_integralGL k, LA.mono_zero]]; simp
  · simp
end LocalHarmonicAnalysis.Sph
