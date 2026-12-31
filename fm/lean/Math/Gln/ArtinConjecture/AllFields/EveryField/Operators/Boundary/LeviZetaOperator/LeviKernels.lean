import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LeviZetaOperator.TotalSystem
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.DistributionFamilies
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Bd.Lev
open Ch ArtinAllFields.Cx Lc Filter Function Topology
open Box (firstComponents secondComponents)
open Kron (IsTest IsDist)
attribute [-simp] Matrix.coe_units_inv
variable {p N n n' : ℕ} [Fact p.Prime] {K R W V ι ι' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module R V] [Fintype ι] [Fintype ι']
  {X : Side p K} {S' : Set (Pl K)} {χ : Kˣ →* R} {cL : LeviKernel n n' K R} {la : (Af K)ˣ → (Af K)ˣ → R}

theorem nat_diag (z : (Af K)ˣ) : X.nat (Cx.diag fun _ : Fin N => z) = Matrix.GeneralLinearGroup.scalar _ (mix X.P (z⁻¹, z)) := by
  have e : inverseTranspose₇ (Cx.diag fun _ : Fin N => z) = Cx.diag fun _ => z⁻¹ := Units.ext (Matrix.diagonal_transpose _)
  change mix X.P (inverseTranspose₇ _, Cx.diag _) = _
  rw [e]
  refine Units.ext (Matrix.ext fun i j => ?_)
  by_cases h : i = j <;> simp [val_mix, Cx.diag, h]

theorem cls_cen (z : (Af K)ˣ) : X.cls (X.nat (Cx.diag fun _ : Fin N => z)) = z ^ N := by
  rw [Side.cls, MonoidHom.comp_apply, X.nat_nat]
  exact Units.ext (by simp [Cx.diag])

theorem cen_comm (z : (Af K)ˣ) (g : GA K N) : Commute (X.nat (Cx.diag fun _ => z)) g := by
  rw [nat_diag]; exact Matrix.GeneralLinearGroup.scalar_commute ..

theorem dilate_eq (z) (y : Mat K N N) : KernelFaceDefs.dilate X z y = (X.nat (Cx.diag fun _ : Fin N => z)).val * y := by
  rw [nat_diag]; exact Matrix.smul_eq_diagonal_mul ..

theorem continuous_z (P : Set (Pl K)) : Continuous fun z : (Af K)ˣ => mix P (z⁻¹, z) := (continuous_mix P).comp' (continuous_inv.prodMk continuous_id)

theorem continuous_cen : Continuous (cen X : _ → LA n n' K) := by
  have k (N) : Continuous fun z => X.nat (Cx.diag fun _ : Fin N => z) := by
    simp only [nat_diag]
    exact (Continuous.units_map (Matrix.scalar (α := Af K) (Fin N)).toMonoidHom (continuous_pi fun _ => continuous_id).matrix_diagonal).comp' (continuous_z _)
  exact ((k n).prodMap (k n') :)

variable (X) in
def dil (z : (Af K)ˣ × (Af K)ˣ) : LeviMatrix₃ n n' K ≃ₜ LeviMatrix₃ n n' K := (Homeomorph.smul (mix X.P (z.1⁻¹, z.1))).prodCongr (.smul (mix X.P (z.2⁻¹, z.2)))

theorem dil_apply (z) (y : LeviMatrix₃ n n' K) : dil X z y = (KernelFaceDefs.dilate X z.1 y.1, KernelFaceDefs.dilate X z.2 y.2) := rfl

variable (n n' R X) in
def jac (z : (Af K)ˣ × (Af K)ˣ) : Rˣ := eps p X.P R (z.1 ^ (n * n) * z.2 ^ (n' * n'))⁻¹

theorem jac_smooth (nil : IsNilpotent (p : R)) : IsLocallyConstant (jac n n' R X) :=
  ((eps_smooth X.P nil).comp_continuous ((continuous_fst.pow (n * n)).mul (continuous_snd.pow (n' * n'))).inv :)

variable (X cL) in
def dilKer (z : (Af K)ˣ × (Af K)ˣ) : LeviKernel n n' K R := fun s U => jac n n' R X z * cL s (dil X z ⁻¹' U)

theorem isFull : KernelFaces.IsFull (zetaSite N X S' χ) := ⟨fun _ => trivial, fun l _ k F sh => k F fun v m => sh v (l m),
  Set.forall_mem_range.2 fun γ => ⟨(Tr.mvHomeo X γ).bijective, (Units.isUnit _).mul ((Group.isUnit _).map χ)⟩⟩

theorem prod_ker {c₁ c₂} (h₁ : (zetaSite n X S' χ).IsCocycle (dimX K n) c₁) (h₂ : (zetaSite n' X S' χ).IsCocycle (dimX K n') c₂) : IsLKer X S' χ (prodKer c₁ c₂) :=
  isLeviKernel_iff_isCocycle.2 <| KernelFaces.cocycle_both isFull isFull h₁ h₂

theorem dil_ker (h : IsLKer X S' χ cL) (z) : IsLKer X S' χ (dilKer X cL z) := by
  rw [isLeviKernel_iff_isCocycle] at h ⊢
  have dom {N} (z) {y : Mat K N N} (m : KernelFaceDefs.dilate X z y ∈ invOn N S') : y ∈ invOn N S' := fun v k e => m v k (by rw [KernelFaceDefs.dilate, Matrix.det_smul, map_mul, e, mul_zero])
  have su {N s y} (z) (m : y ∈ (zetaSite N X S' χ).supp s) : KernelFaceDefs.dilate X z y ∈ (zetaSite N X S' χ).supp s := fun F sh v k x l => by
    rw [KernelFaceDefs.dilate, Matrix.map_smul' _ _ _ (map_mul _), Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (m F sh v k x l)
  have t {U} (t : IsTest (site n n' X S' χ).dom U) : IsTest (site n n' X S' χ).dom (dil X z ⁻¹' U) :=
    ⟨(dil X z).isCompact_preimage.2 t.1, (dil X z).isOpen_preimage.2 t.2, fun _ m => ⟨dom z.1 (t.3 m).1, dom z.2 (t.3 m).2⟩⟩
  refine ⟨⟨by ext; simp [dilKer, h.nil], fun s a U V i j k => ?_, fun s U a i k => mul_eq_zero_of_right _ (h.supp s _ a (t i) ?_), fun g m s U a i => ?_⟩,
    fun s l => by ext; simp [dilKer, h.deg s l], fun s U a i => (ArtinSoluble.Z.K.map_cob (AddMonoidHom.mulLeft (jac n n' R X z).val) _ _).symm.trans (mul_eq_zero_of_right _ (h.closed s _ a (t i)))⟩
  · simp only [dilKer, Set.preimage_union, h.dist s a _ _ (t i) (t j) (k.preimage _), mul_add]
  · exact Set.disjoint_left.2 fun y m l => Set.disjoint_left.1 k m ⟨su z.1 l.1, su z.2 l.2⟩
  rw [dilKer, dilKer, ← h.sym g m s _ a (t i), mul_left_comm]
  suffices c : Function.Commute (dil X z) g.2.1 by
    simp only [← Homeomorph.image_symm, (Semiconj.inverse_left c (dil X z).symm_apply_apply (dil X z).apply_symm_apply).set_image U]
  obtain ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩ := m
  exact fun y => by simp only [dil_apply, Prod.map, KernelFaceDefs.dilate, Side.mvMat, Matrix.mul_smul, Matrix.smul_mul]

theorem mean_ker {Z : Type} {c : Z → LeviKernel n n' K R} (h : ∀ z, IsLKer X S' χ (c z)) {M : Submodule R (Z → R)} {L : (Z → R) → R} (l : LinOn M L)
    (m : ∀ s {U}, IsTest (site n n' X S' χ).dom U → (c · s U) ∈ M) : IsLKer X S' χ fun s U => L (c · s U) := by
  simp only [isLeviKernel_iff_isCocycle] at h ⊢
  have zero {f : Z → R} (h : ∀ z, f z = 0) : L f = 0 := funext h ▸ l.zero
  refine ⟨⟨funext fun U => zero fun z => congrFun (h z).nil U, fun s a U V i j k => ?_, fun s U a i k => zero fun z => (h z).supp s U a i k, fun g k s U a i => ?_⟩,
    fun s l => funext fun U => zero fun z => congrFun ((h z).deg s l) U, fun s U a i => ?_⟩
  · exact (congrArg L (funext fun z => (h z).dist s a U V i j k)).trans (l.add _ (m s i) _ (m s j))
  · refine (l.smul _ _ (m _ ?_)).symm.trans (congrArg L (funext fun z => (h z).sym g k s U a i))
    obtain ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩ := k
    exact ⟨(mvH X (Box.swap (γ, δ))).isCompact_image.2 i.1, (mvH X (Box.swap (γ, δ))).isOpen_image.2 i.2,
      Set.image_subset_iff.2 fun y m => move_mem_invOn_prod (X := X) (Box.swap (γ, δ)) y (i.3 m)⟩
  · exact (ArtinSoluble.Z.K.map_cob l.lm (fun s => ⟨_, m s i⟩) s).symm.trans (zero fun z => (ArtinSoluble.Z.K.map_cob (LinearMap.proj z ∘ₗ M.subtype) _ s).trans ((h z).closed s U a i))

theorem dil_smooth {O U : Set (LeviMatrix₃ n n' K)} (t : IsTest O U) : IsLocallyConstant (dil X · ⁻¹' U) := by
  have c : Continuous fun x : _ × LeviMatrix₃ n n' K => dil X x.1 x.2 :=
    ((continuous_z X.P).fst'.fst'.smul continuous_snd.fst).prodMk ((continuous_z X.P).snd'.fst'.smul continuous_snd.snd)
  have c' : Continuous fun x : _ × LeviMatrix₃ n n' K => (dil X x.1).symm x.2 :=
    ((continuous_z X.P).inv.fst'.fst'.smul continuous_snd.fst).prodMk ((continuous_z X.P).inv.snd'.fst'.smul continuous_snd.snd)
  generalize dil (n := n) (n' := n') X = e at c c'
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  filter_upwards [((e z).isCompact_preimage.2 t.1).eventually_forall_of_forall_eventually (x₀ := z) (P := (e · · ∈ U)) fun y m => (t.2.preimage c).mem_nhds m,
    t.1.eventually_forall_of_forall_eventually (x₀ := z) (P := fun x y => (e x).symm y ∈ e z ⁻¹' U)
      fun y m => ((t.2.preimage (e z).continuous).preimage c').mem_nhds (by simpa using m)] with x a b
  exact Set.ext fun y => ⟨fun m => by simpa using b _ m, a y⟩

theorem cen_ker (nil : IsNilpotent (p : R)) {κ} (k : KernelFaceDefs.IsCen p κ) (h : IsLKer X S' χ cL) : IsLKer X S' χ (cenKer X κ cL) := by
  obtain ⟨Z, _, _, _, ι, m, c, -, d, rfl⟩ := k
  have s {f : Z → R} (l : IsLocallyConstant f) : IsSch .univ f := ⟨l, .of_compactSpace _, by simp⟩
  exact mean_ker (fun z => dil_ker h (ι z)) (M := ⟨⟨⟨{f | IsLocallyConstant f}, fun a b => IsLocallyConstant.add a b⟩, .zero⟩, fun r _ l => IsLocallyConstant.comp l (r • ·)⟩) (L := integ m)
    ⟨fun _ a _ b => integ_add d (s a) (s b), fun r _ a => integ_smul d (s a) r⟩
    fun s _ t => (((jac_smooth (n := n) (n' := n') (X := X) nil).comp₂ (dil_smooth (X := X) t) (·.val * cL s ·)).comp_continuous c :)

theorem exists_points {Z Q : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {m : Set Z → R} (d : IsDist .univ m) {θ : Z → Q} (l : IsLocallyConstant θ) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Z) (w : ι → R), ∀ F : Z → R, F.FactorsThrough θ → integ m F = ∑ i, w i * F (t i) := by
  let := l.range_finite.fintype
  refine ⟨_, this, Set.rangeSplitting θ, fun q => m {z | θ z = q}, fun F h => ?_⟩
  simp only [← smul_eq_mul, ← integ_ite d.empty]
  rw [← integ_sum d fun q _ => .ite ⟨(l.isClosed_fiber _).isCompact, l.isOpen_fiber _, by simp⟩ _]
  refine congrArg _ (funext fun z => .symm ((Fintype.sum_eq_single (Set.rangeFactorization θ z) fun q n => ?_).trans ?_))
  · exact if_neg fun e => n (Subtype.ext e.symm)
  · exact (if_pos rfl).trans (h (Set.apply_rangeSplitting ..))

theorem integ_unit {Y : Type} (μ : Set Y → R) (u : Rˣ) (f : Y → W) : integ (fun U => u * μ U) f = integ μ (u • f ·) := by
  refine finsum_eq_of_bijective _ (MulAction.bijective u) fun w => ?_
  simp [Set.preimage, mul_comm, mul_smul, ← Units.smul_def, smul_comm u]

theorem IsTw.of (s : IsLocallyConstant (uncurry la)) (a : ∀ x y u, la (x * princ u) y = χ u * la x y ∧ la x (y * princ u) = χ u * la x y)
    (b : ∀ x y u, IsSUnit S' u → la (x * part S'ᶜ u) y = la x y ∧ la x (y * part S'ᶜ u) = la x y) : IsTw S' χ la :=
  ⟨s, fun y => ⟨(s.comp_continuous (.prodMk_left y) :), fun x u => (a x y u).1, fun x u m => (b x y u m).1⟩,
    fun x => ⟨(s.comp_continuous (.prodMk_right x) :), fun y u => (a x y u).2, fun y u m => (b x y u m).2⟩⟩

theorem IsTw.shift (t : IsTw S' χ la) (r a b) : IsTw S' χ fun x y => r * la (x / a) (y / b) :=
  .of ((t.smooth.comp (r * ·)).comp_continuous (continuous_div_right' (a, b)) :)
    (by simp [mul_div_right_comm, (t.left _).princ, (t.right _).princ, mul_left_comm]) (by simp +contextual [mul_div_right_comm, (t.left _).unram, (t.right _).unram])

theorem IsTw.sum {la : ι → (Af K)ˣ → (Af K)ˣ → R} (t : ∀ i, IsTw S' χ (la i)) (w : ι → R) : IsTw S' χ fun x y => ∑ i, w i * la i x y :=
  .of ((IsLocallyConstant.iff_eventually_eq _).2 fun z => (eventually_all.2 fun i => (t i).smooth.eventually_eq z).mono (by simp +contextual [uncurry]))
    (by simp [((t _).left _).princ, ((t _).right _).princ, Finset.mul_sum, mul_left_comm]) (by simp +contextual [((t _).left _).unram, ((t _).right _).unram])

end ArtinAllFields.EF.Op.Bd.Lev
