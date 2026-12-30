import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.GenericFibre
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Tame

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} (S : Square X)

structure IsHorizontal (w : ValuationSubring S.Ω) : Prop where
  ne_top : w ≠ ⊤
  left_mem : ∀ a, S.left a ∈ w

structure IsDiagonal (w : ValuationSubring S.Ω) : Prop extends S.IsHorizontal w where
  sub_mem : ∀ a ∈ (⊥ : X.Cover), S.right a - S.left a ∈ w.nonunits

def diagonalInertia : Set S.Galois := {g | ∃ w, S.IsDiagonal w ∧ Inertial w g}

def fibreKernel : Subgroup S.Galois :=
  (Subgroup.closure {g | ∃ w, S.IsHorizontal w ∧ ¬ S.IsDiagonal w ∧ Inertial w g}).topologicalClosure

theorem isClosed_fibreKernel : IsClosed (S.fibreKernel : Set S.Galois) :=
  Subgroup.isClosed_topologicalClosure _

variable {S} {w w' : ValuationSubring S.Ω} {g x : S.Galois}

private theorem carries (g : S.Galois) (w : ValuationSubring S.Ω) : Carries g w (g • w) :=
  fun _ => ValuationSubring.smul_mem_pointwise_smul_iff

private theorem nonunits_comap {K : Type} [Field K] (f : K →+* S.Ω) (a : K) :
    a ∈ (w.comap f).nonunits ↔ f a ∈ w.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

theorem isHorizontal_iff_isPlace :
    S.IsHorizontal w ↔ IsPlace X.Ω (w.comap (algebraMap S.genericFibre S.Ω)) := by
  let := S.leftAlgebra
  have : IsScalarTower X.Ω S.genericFibre S.Ω := .of_algebraMap_eq fun _ => rfl
  rw [isPlace_comap_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem IsHorizontal.exists_value (h : S.IsHorizontal w) {f : S.Ω} (hf : f ∈ w) :
    ∃ a, f - S.left a ∈ w.nonunits := by
  let := S.leftAlgebra
  have : IsScalarTower X.Ω S.genericFibre S.Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨φ, hφ⟩ := exists_red S.isCurve_genericFibre
    ((Algebra.ofId X.Ω S.Ω).comp IsAlgClosed.lift) (w := w) ⟨h.1, h.2⟩
  exact ⟨_, (hφ ⟨f, hf⟩ _).1 rfl⟩

theorem IsHorizontal.left_injective (h : S.IsHorizontal w) {a b : X.Ω}
    (hab : S.left a - S.left b ∈ w.nonunits) : a = b := by
  rw [← map_sub, ← nonunits_comap, ValuationSubring.mem_nonunits_iff_or] at hab
  exact sub_eq_zero.1 (hab.resolve_right (not_not.2 (h.left_mem _)))

theorem IsHorizontal.smul (h : S.IsHorizontal w) (g : S.Galois) : S.IsHorizontal (g • w) where
  ne_top e := h.ne_top (top_unique fun f _ => (carries g w f).1 (e ▸ ValuationSubring.mem_top _))
  left_mem := (S.fst g).surjective.forall.2 fun a => by
    rw [S.left_fst, carries g w]
    exact h.left_mem a

theorem IsHorizontal.inertial_iff (h : S.IsHorizontal w) :
    Inertial w g ↔ g • w = w ∧ S.fst g = 1 := by
  refine ⟨fun hg => ⟨(carries g w).eq hg.1, AlgEquiv.ext fun a => h.left_injective ?_⟩,
    fun ⟨hw, h₁⟩ => ?_⟩
  · exact S.left_fst g a ▸ hg.2 _ (h.left_mem a)
  have hc : Carries g w w := by simpa only [hw] using carries g w
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨a, ha⟩ := h.exists_value hf
  simpa [← S.left_fst, h₁] using _root_.sub_mem ((hc.nonunits _).2 ha) ha

private theorem IsHorizontal.conj (h : S.IsHorizontal w) (hx : Inertial w x) (g : S.Galois) :
    Inertial (g • w) (g * x * g⁻¹) := by
  obtain ⟨hw, h₁⟩ := h.inertial_iff.1 hx
  exact (h.smul g).inertial_iff.2 ⟨by simp [mul_smul, hw], by simp [h₁]⟩

private theorem IsHorizontal.exists_tame (h : S.IsHorizontal w) (hx : Inertial w x) {y : S.Ω}
    (hy : y ≠ 0) : ∃ a, IsAlgebraic X.k a ∧ w.valuation (x y - S.left a * y) < w.valuation y := by
  obtain ⟨hw, h₁⟩ := h.inertial_iff.1 hx
  have hpos : 0 < w.valuation y := w.valuation.pos_iff.2 hy
  obtain ⟨a, ha⟩ := h.exists_value (f := x y / y)
    (w.mem_of_valuation_le_one _ (by simp [valuation_apply hw, hy]))
  rw [w.mem_nonunits_iff, div_sub' hy, map_div₀, div_lt_one₀ hpos, mul_comm] at ha
  have hpow (n : ℕ) : w.valuation ((x ^ n) y - S.left (a ^ n) * y) < w.valuation y := by
    induction n with
    | zero => simpa using hpos
    | succ n ih =>
      have e : (x ^ (n + 1)) y - S.left (a ^ (n + 1)) * y =
          x ((x ^ n) y - S.left (a ^ n) * y) + S.left (a ^ n) * (x y - S.left a * y) := by
        rw [map_sub, map_mul, ← S.left_fst, h₁, pow_succ', pow_succ, map_mul, AlgEquiv.mul_apply,
          AlgEquiv.one_apply]
        ring
      rw [e]
      refine w.valuation.map_add_lt ((valuation_apply hw _).trans_lt ih) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' (w.valuation_le_one ⟨_, h.left_mem _⟩)).trans_lt ha
  have := Subgroup.quotient_finite_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := S.F) y)
  obtain ⟨n, hn, -, hxn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (MulAction.stabilizer S.Galois y).index_ne_zero_of_finite x
  refine ⟨a, isAlgebraic_of_pow_eq_one hn.ne' (h.left_injective ?_).symm, ha⟩
  have := hpow n
  rwa [show (x ^ n) y = y from hxn, ← one_sub_mul, map_mul, mul_lt_iff_lt_one_left hpos,
    ← S.left.map_one, ← w.mem_nonunits_iff] at this

theorem IsHorizontal.commute (h : S.IsHorizontal w) (hx : Inertial w x) (hg : g • w = w)
    (hδ : S.fst g ∈ X.geometric.fixingSubgroup) : Commute g x := by
  have hw := (h.inertial_iff.1 hx).1
  refine (inv_mul_eq_one.1 (eq_one_of_wild (w := w) (σ := (x * g)⁻¹ * (g * x))
    (fun q => by simpa using h.left_mem q) fun y hy => ?_)).symm
  have hpos : 0 < w.valuation y := w.valuation.pos_iff.2 hy
  obtain ⟨a, ha, hay⟩ := h.exists_tame hx hy
  obtain ⟨u, hu, hgy⟩ : ∃ u, w.valuation u = 1 ∧ g y = u * y :=
    ⟨g y / y, by simp [valuation_apply hg, hy], by simp [hy]⟩
  have e : x (g (((x * g)⁻¹ * (g * x)) y - y)) =
      g (x y - S.left a * y) - x u * (x y - S.left a * y) - S.left a * (x u - u) * y := by
    simp [← S.left_fst, mem_fixingSubgroup_geometric.1 hδ a ha, hgy]
    ring
  rw [w.mem_nonunits_iff, div_sub_one hy, map_div₀, div_lt_one₀ hpos, ← valuation_apply hg,
    ← valuation_apply hw, e]
  refine w.valuation.map_sub_lt (w.valuation.map_sub_lt ((valuation_apply hg _).trans_lt hay) ?_) ?_
  · rwa [map_mul, valuation_apply hw, hu, one_mul]
  · rw [map_mul, mul_lt_iff_lt_one_left hpos, map_mul]
    exact (mul_le_of_le_one_left' (w.valuation_le_one ⟨_, h.left_mem _⟩)).trans_lt
      (w.mem_nonunits_iff.1 (hx.2 u (w.mem_of_valuation_le_one _ hu.le)))

theorem IsDiagonal.swap (h : S.IsDiagonal w) : S.swap.IsDiagonal w where
  ne_top := h.ne_top
  left_mem a := by
    refine mem_of_isIntegral (w := w.comap S.right) (fun b : X.F => ?_) (Algebra.IsIntegral.isIntegral a)
    simpa using add_mem (w.nonunits_subset (h.sub_mem _ (IntermediateField.algebraMap_mem _ b)))
      (h.left_mem (algebraMap X.F X.Ω b))
  sub_mem a ha := sub_mem_comm_iff.1 (h.sub_mem a ha)

theorem IsDiagonal.smul (h : S.IsDiagonal w) (g : S.Galois) : S.IsDiagonal (g • w) where
  toIsHorizontal := h.toIsHorizontal.smul g
  sub_mem a ha := by
    have := ((carries g w).nonunits _).2 (h.sub_mem a ha)
    obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 ha
    rwa [map_sub, ← S.left_fst, ← S.right_snd, AlgEquiv.commutes, AlgEquiv.commutes] at this

variable (S) in
theorem exists_isDiagonal_iff : ∃ ξ : Place X.Ω S.genericFibre,
    ∀ w, S.IsDiagonal w ↔ w.comap (algebraMap S.genericFibre S.Ω) = ξ.1 := by
  let z : Red X.F X.Ω := ⟨⊤, (algebraMap X.F X.Ω).comp (ValuationSubring.subtype _), fun a => by
    simp [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_top]⟩
  obtain ⟨ξ, hξ, hu⟩ := (constExt.disjoint _ _ _ _ _ (ConstantExtensionPlaces.trdeg_of_isCurve X.isCurve) X.isCurve.const
    S.isConstExt_genericFibre).2.2 z (.inr rfl)
    fun a => ⟨trivial, (IsScalarTower.algebraMap_apply _ _ _ a).symm⟩
  refine ⟨ξ, fun w => ⟨fun h => ?_, fun h => ⟨isHorizontal_iff_isPlace.2 (h ▸ ξ.2), ?_⟩⟩⟩
  · refine congrArg Subtype.val (hu ⟨_, isHorizontal_iff_isPlace.1 h.1⟩
      ⟨top_unique fun a _ => h.swap.left_mem _, ?_⟩)
    rintro a _ ⟨_, rfl⟩
    exact (nonunits_comap _ _).2 (h.sub_mem _ (IntermediateField.algebraMap_mem _ a))
  · rintro _ ⟨a, rfl⟩
    have := hξ.2 a _ ⟨trivial, rfl⟩
    rwa [← h, nonunits_comap] at this

variable (S) in
theorem exists_isDiagonal : ∃ w, S.IsDiagonal w :=
  let ⟨ξ, h⟩ := S.exists_isDiagonal_iff
  (exists_comap_eq ξ.1).imp fun w => (h w).2

theorem IsDiagonal.comap_eq (h : S.IsDiagonal w) (h' : S.IsDiagonal w') :
    w.comap (algebraMap S.genericFibre S.Ω) = w'.comap (algebraMap S.genericFibre S.Ω) :=
  let ⟨_, hξ⟩ := S.exists_isDiagonal_iff
  ((hξ w).1 h).trans ((hξ w').1 h').symm

theorem IsDiagonal.exists_smul_eq (h : S.IsDiagonal w) (h' : S.IsDiagonal w') :
    ∃ g, S.fst g = 1 ∧ g • w = w' := by
  obtain ⟨g, hg⟩ := exists_carries (h.comap_eq h')
  exact ⟨g.restrictScalars S.F, mem_fixingSubgroup_genericFibre.1 g.commutes, (carries _ w).eq hg⟩

variable (S) in
instance normal_fibreKernel : S.fibreKernel.Normal := by
  refine @Subgroup.is_normal_topologicalClosure _ _ _ _ _ ⟨fun x hx g => ?_⟩
  refine (Subgroup.mem_comap (f := (MulAut.conj g).toMonoidHom)).1 ((Subgroup.closure_le _).2 ?_ hx)
  rintro x ⟨w, hw, hd, hx⟩
  exact Subgroup.subset_closure
    ⟨g • w, hw.smul g, fun h => hd (inv_smul_smul g w ▸ h.smul g⁻¹), hw.conj hx g⟩

private theorem fibreKernel_le_of_inertial {H : Subgroup S.Galois} (hH : IsClosed (H : Set S.Galois))
    (h : ∀ w g, S.IsHorizontal w → Inertial w g → g ∈ H) : S.fibreKernel ≤ H :=
  Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 fun g ⟨w, hw, _, hg⟩ => h w g hw hg) hH

theorem fst_of_mem_fibreKernel (h : g ∈ S.fibreKernel) : S.fst g = 1 :=
  fibreKernel_le_of_inertial (H := S.fst.ker) (isClosed_eq S.continuous_fst continuous_const)
    (fun _ _ hw hg => (hw.inertial_iff.1 hg).2) h

theorem snd_of_mem_fibreKernel (h : g ∈ S.fibreKernel) :
    S.snd g ∈ X.universalCover.fixingSubgroup := by
  refine fibreKernel_le_of_inertial (H := X.universalCover.fixingSubgroup.comap S.snd)
    ((InfiniteGalois.fixingSubgroup_isClosed _).preimage S.continuous_snd) (fun w g hw hg => ?_) h
  by_cases ht : w.comap S.right = ⊤
  · have hw' : S.swap.IsHorizontal w := ⟨hw.ne_top, fun a => ht.ge (ValuationSubring.mem_top a)⟩
    exact Subgroup.ker_le_comap _ _ (hw'.inertial_iff.1 hg).2
  refine le_universalCover_iff.1 le_rfl (w.comap S.right) _ ⟨ht, fun a => ?_⟩ ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [ValuationSubring.mem_comap, ← S.agree _ (isAlgebraic_algebraMap a)]
    exact hw.left_mem _
  · rw [ValuationSubring.mem_comap, S.right_snd]
    exact hg.1 _
  · rw [nonunits_comap, map_sub, S.right_snd]
    exact hg.2 _ ha

variable (S) in
theorem swap_diagonalInertia : S.swap.diagonalInertia = S.diagonalInertia :=
  Set.ext fun _ => ⟨fun ⟨w, hw, h⟩ => ⟨w, hw.swap, h⟩, fun ⟨w, hw, h⟩ => ⟨w, hw.swap, h⟩⟩

theorem fst_of_mem_diagonalInertia (h : x ∈ S.diagonalInertia) : S.fst x = 1 :=
  let ⟨_, hw, hx⟩ := h
  (hw.inertial_iff.1 hx).2

theorem snd_of_mem_diagonalInertia (h : x ∈ S.diagonalInertia) : S.snd x = 1 :=
  fst_of_mem_diagonalInertia (S := S.swap) (S.swap_diagonalInertia.ge h)

theorem conj_mem_diagonalInertia (h : x ∈ S.diagonalInertia) (g : S.Galois) :
    g * x * g⁻¹ ∈ S.diagonalInertia :=
  let ⟨w, hw, hx⟩ := h
  ⟨g • w, hw.smul g, hw.1.conj hx g⟩

theorem pow_mem_diagonalInertia (h : x ∈ S.diagonalInertia) (n : ℕ) : x ^ n ∈ S.diagonalInertia :=
  let ⟨w, hw, hx⟩ := h
  ⟨w, hw, hw.inertial_iff.2 ((MulAction.stabilizer S.Galois w ⊓ S.fst.ker).pow_mem (hw.inertial_iff.1 hx) n)⟩

theorem exists_commute (h : x ∈ S.diagonalInertia) {δ : X.Galois} (hδ : δ ∈ X.geometric.fixingSubgroup) :
    ∃ g, S.fst g = δ ∧ Commute g x := by
  obtain ⟨w, hw, hx⟩ := h
  obtain ⟨g, hg, -⟩ := S.exists_fst_snd δ δ fun _ _ => rfl
  obtain ⟨g', hg', e⟩ := (hw.smul g).exists_smul_eq hw
  have h₁ : S.fst (g' * g) = δ := by rw [map_mul, hg, hg', one_mul]
  exact ⟨_, h₁, hw.commute hx ((mul_smul _ _ _).trans e) (h₁ ▸ hδ)⟩

end MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
