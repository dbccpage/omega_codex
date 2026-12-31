import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.PolynomialConditionTwists
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.Main
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.ProjectiveGenerators
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.IdealConditionConstant

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits Real Set Filter Topology RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Descent ZeroObject
open FormsAsCovers.Hall.Angles.Ordinary (Levels Construction centralSectionMatrices action ordinary_ranks good_rotate h₀ h₀_shift isLength_h₀)
open FormsAsCovers.Hall.Angles.Regular (Divisible pow)
open FormsAsCovers.Tests (Ample)
open FormsAsCovers.Shear (tw Slopes)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} (R : Type) [Ring R] [BigLength R] {T : Set G}

def Ordinary.IsIn (T : Set G) (V : Ordinary 𝒜) : Prop := ∀ x ∈ V, (∀ i, (x.left.X i).g ∈ T) ∧ ∀ i, (x.right.X i).g ∈ T

def Among (T : Set G) (X : Mat_ (Deg 𝒜)) : Prop := ∃ (Y : Mat_ (Deg 𝒜)) (_ : X ≅ Y), ∀ i, (Y.X i).g ∈ T

theorem Among.pow [HasBinaryBiproducts (Mat_ (Deg 𝒜))] {X : Mat_ (Deg 𝒜)} (h : Among T X) : ∀ n, Among T (pow X n)
  | 0 => ⟨⟨Empty, Empty.elim⟩, (isZero_zero _).iso ((IsZero.iff_id_eq_zero _).2 (funext nofun)), nofun⟩
  | n + 1 => by
    obtain ⟨Y, e, a⟩ := h.pow n
    obtain ⟨Z, f, b⟩ := h
    let W : Mat_ (Deg 𝒜) := ⟨Y.ι ⊕ Z.ι, Sum.elim Y.X Z.X⟩
    have sum (F : Y.ι ⊕ Z.ι → Mat_ (Deg 𝒜)) : (⨁ fun i => F (.inl i)) ⊞ (⨁ fun i => F (.inr i)) ≅ ⨁ F :=
      ⟨biprod.desc (biproduct.desc fun i => biproduct.ι F (.inl i)) (biproduct.desc fun i => biproduct.ι F (.inr i)),
        biproduct.desc fun | .inl i => biproduct.ι (fun i => F (.inl i)) i ≫ biprod.inl | .inr i => biproduct.ι (fun i => F (.inr i)) i ≫ biprod.inr,
        biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ (by simp)) (biproduct.hom_ext' _ _ (by simp)), biproduct.hom_ext' _ _ (by simp)⟩
    exact ⟨W, biprod.mapIso (e ≪≫ Y.isoBiproductEmbedding) (f ≪≫ Z.isoBiproductEmbedding) ≪≫ sum (fun i => (Mat_.embedding _).obj (W.X i)) ≪≫
      W.isoBiproductEmbedding.symm, Sum.rec a b⟩

theorem exists_isIn (d : Divisible 𝔸) (V : Construction (centralSectionMatrices d)) :
    ∃ W : Ordinary 𝒜, W.IsIn (d.deg '' Ici 0) ∧ ∀ X Y : 𝔸.Mod R, (X ≅ Y) → Nonempty ((action d R).apply V X ≅ W.apply Y) := by
  have := hasBinaryBiproducts_of_finite_biproducts (Mat_ (Deg 𝒜))
  have among {a} (p : 0 ≤ a) : Among (d.deg '' Ici 0) ((centralSectionMatrices d).O a) := ⟨_, .refl _, fun _ => ⟨1 * a, by simpa, rfl⟩⟩
  obtain ⟨V, h⟩ := V
  induction V with
  | nil => exact ⟨[], nofun, fun _ _ e => ⟨e⟩⟩
  | cons x V ih =>
    obtain ⟨⟨η, p, n, a, b, left, right⟩, k⟩ := List.forall_mem_cons.1 h
    obtain ⟨W, m, ih⟩ := ih k
    obtain ⟨_, i, u⟩ : Among (d.deg '' Ici 0) x.left := left ▸ ((among le_rfl).pow n).pow a
    obtain ⟨_, j, v⟩ : Among (d.deg '' Ici 0) x.right := right ▸ ((among p.le).pow n).pow b
    refine ⟨.mk (i.inv ≫ x.hom ≫ j.hom) :: W, List.forall_mem_cons.2 ⟨⟨u, v⟩, m⟩, fun X Y e => ih _ _ ?_⟩
    exact (coneCongr (f := ((onMod 𝔸 R).map x.hom).app X) (f' := ((onMod 𝔸 R).map (i.inv ≫ x.hom ≫ j.hom)).app Y)
      (Functor.mapIso _ e ≪≫ ((onMod 𝔸 R).mapIso i).app Y) (Functor.mapIso _ e ≪≫ ((onMod 𝔸 R).mapIso j).app Y)
      (by simpa [-NatTrans.naturality, -NatTrans.naturality_assoc] using (((onMod 𝔸 R).map x.hom).naturality_assoc e.hom (((onMod 𝔸 R).map j.hom).app Y)).symm)).symm

variable [Module ℝ G] [Algebra ℚ R] (d : Divisible 𝔸) (A : Ample 𝔸)

structure Heart where
  τ : Stability (𝔸.Mod R)
  complete : Shear.IsComplete τ
  size : ∃ C > 0, ∀ X, τ.mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * τ.mass X
  E : Explicit τ
  degrees (i) : (E.V i).IsIn (d.deg '' Ici 0)
  uniform (i X) : |E.w i * (((E.V i).apply X).obj.hl 0 E.j).toReal - τ.rk 0 X| ≤ 1 / (i + 1) * τ.mass X
  total (i X) (J : Finset ℤ) : ∑ j ∈ J, |E.w i * (((E.V i).apply X).obj.hl 0 j).toReal - τ.rk 0 (X⟦j - E.j⟧)| ≤ 1 / (i + 1) * τ.mass X
  points (X : 𝔸.Mod R) (c : ℝ) : (∀ q, X.obj.chi (d.deg q) = c) → Shear.rank τ X = c
  unit : ℚ
  pos : 0 < unit
  unit_eq : unit = smallUnit r (Hall.Angles.Ordinary.idealBound r)
  nef : d.deg unit ∈ A.nef
  β : ℝ
  steps : ℝ → ℕ
  fits : (Labels.perfect R A nef).Fits τ β steps
  slopes (F : 𝔸.Mod R) : (∀ᶠ a in atTop, ∀ j ≠ 0, F.obj.hl (d.deg a) j = 0) →
    ∀ᶠ a in atTop, Slopes τ (fun X => Shear.rank τ ((tw 𝔸 R (d.deg unit)).obj X)) (1 / 2) 2 ((tw 𝔸 R (d.deg a)).obj F)

theorem nonempty_heart [NeZero r] (l : Levels 𝔸) : Nonempty (Heart R l.divisible A) := by
  obtain ⟨C, τ, good, size, settles, computes⟩ := Hall.Angles.Ordinary.uniform_ranks l
  let σ : Stability (𝔸.Mod R) := (τ ⟨R⟩).rotate (2 * (r + 1) * π)
  have mass (X) : σ.mass X = (τ ⟨R⟩).mass X := congrFun (Stability.mass_rotate _) X
  have g := good_rotate (good ⟨R⟩) (2 * (r + 1) * π)
  have pC : 0 < max C 1 := by positivity
  replace size (X : 𝔸.Mod R) : σ.mass X ≤ max C 1 * ‖X‖ ∧ ‖X‖ ≤ max C 1 * σ.mass X := mass X ▸
    ⟨(size ⟨R⟩ X).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (FinPart.isNorm.nonneg X)),
      (size ⟨R⟩ X).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Stability.mass_nonneg ..))⟩
  obtain ⟨a, eq, nef, β, steps, fits, slopes⟩ := exists_fits A (σ := σ) g (fun v d => by
    rw [smul_apply, points_ideal r v d, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]; simp) pC size
  choose V N p h using fun i : ℕ => computes 0 (by simpa using pi_pos) (1 / (i + 1)) (by positivity)
  choose W degrees iso using fun i => exists_isIn R l.divisible (V i)
  let j : ℤ := -(2 * (r + 1))
  have uniform (i X) : |(N i)⁻¹ * (((W i).apply X).obj.hl 0 j).toReal - σ.rk 0 X| ≤ 1 / (i + 1) * σ.mass X := by
    have k := h i ⟨R⟩ X {j}
    have e : h₀ ((action l.divisible R).apply (V i) (X⟦j⟧)) = h₀ (((W i).apply X)⟦j⟧) := congrArg ENNReal.toReal (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso
      (((action l.divisible R).shift (V i) X j).some ≪≫ (shiftFunctor _ j).mapIso (iso i X X (.refl _)).some)) 0 0)
    rw [Finset.sum_singleton, ← Hall.Angles.Ordinary.rk_rotate, show -(0 + j * π) = 2 * (r + 1) * π by simp [j]] at k
    rw [← h₀_shift, ← e, inv_mul_eq_div, mass]; exact k
  have total (i X) (J : Finset ℤ) : ∑ n ∈ J, |(N i)⁻¹ * (((W i).apply X).obj.hl 0 n).toReal - σ.rk 0 (X⟦n - j⟧)| ≤ 1 / (i + 1) * σ.mass X := by
    rw [mass]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ => ?_) (h i ⟨R⟩ X J)
    have e : h₀ ((action l.divisible R).apply (V i) (X⟦n⟧)) = h₀ (((W i).apply X)⟦n⟧) := congrArg ENNReal.toReal (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso
      (((action l.divisible R).shift (V i) X n).some ≪≫ (shiftFunctor _ n).mapIso (iso i X X (.refl _)).some)) 0 0)
    rw [← h₀_shift, ← e, inv_mul_eq_div, show 0 + n * π = -(2 * (r + 1) * π) + (n - j : ℤ) * π by simp only [j]; push_cast; ring, ← Stability.rk_shift,
      ← Hall.Angles.Ordinary.rk_rotate (τ ⟨R⟩), neg_neg]
    all_goals rfl
  have points (X : 𝔸.Mod R) (c : ℝ) (h : ∀ q, X.obj.chi (l.divisible.deg q) = c) : Shear.rank σ X = c := open Hall.Angles.Regular in by
    have e : (l.divisible.setting R one_pos).χ X = jet r (.C c) := congrArg (jet r) <| eq_of_eval_intCast_eq fun n => by
      simpa using ((l.divisible.exists_poly X).choose_spec.2 n).symm.trans (h n)
    have z : σ.Z X = c := (g.Z X).trans <| by
      rw [e, smul_apply, points_ideal r _ (by simpa using der_jet (r := r) (p := .C c) (by simp) 1), smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      simp [jet_apply]
    simp [Shear.rank, Stability.proj, z]
  refine ⟨σ, g.complete, ⟨_, pC, size⟩, ⟨j, W, fun i => ⟨(N i)⁻¹, (inv_pos.2 (p i)).le⟩, fun X => ?_⟩, degrees, uniform, total, points, a, eq ▸ smallUnit_pos .., eq, nef, β, steps, fits,
    fun F h => (settles ⟨R⟩ F h).mono fun b k => one_mul b ▸ slopes _ ⟨k.1.mono, k.2.mono⟩⟩
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (uniform · X)
    (by simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (σ.mass X)))

variable {R d A} in
theorem Heart.exists_roofPair [NeZero r] (H : Heart R d A) {s : Scale r} {σ : Stability (𝔸.Mod R)} (st : Standard s σ) {η : ℝ} (pos : 0 < η) :
    ∃ θ > 0, ∀ (F) (ξ : End F) S, Roof σ ξ S θ → Nonempty (Roof H.τ ξ S η) := by
  obtain ⟨C, p, size⟩ := H.size
  have := s.one_le_C
  have k {X} (l : σ.mass X ≤ η / (C * s.C)) : H.τ.mass X ≤ η := by grw [(size X).1, st.norm_le, l]; exact le_of_eq (by field_simp)
  exact ⟨η / (C * s.C), by positivity, fun _ _ _ o => ⟨{ o with u_le := k o.u_le, v_le s := k (o.v_le s) }⟩⟩

example [Algebra ℚ B] {C : Type*} [Category C] [Abelian C] [SemiLength C] (Γ W : Sheaf.Free 𝒜 ⥤ C) [Γ.Additive] [W.Additive] [Sheaf.Alike Γ W 1]
    (H : Heart ((small_family_free 𝒜).generators Γ).some.R d A) {J : Type} [Fintype J] (g : J → ℝ) (mem) {first last} (zero : g first = 0) (one : g last = 1) {t t' L} :=
  H.E.setting (g · • d.deg H.unit) (H.fits.twists g mem zero one) (fun _ => rfl) (Sheaf.Values.eval _ Γ W) H.complete (t := t) (t' := t') (L := L)

end FormsAsCovers.GenericFibreTheory.Rational
