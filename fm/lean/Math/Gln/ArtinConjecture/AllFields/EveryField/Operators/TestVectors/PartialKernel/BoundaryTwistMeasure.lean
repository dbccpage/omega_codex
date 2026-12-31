import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.FamilySums
import Gln.ArtinConjecture.AllFields.EveryField.Operators.SemilocalMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Topology Function Filter
namespace ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
open Ch ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {A A' : Type} [CommRing A] [Algebra Λ A] [CommRing A'] [Algebra Λ A']
  {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L] (𝔟 : Op.Bd Λ A L) (E : Model 𝔈 L) (s : Bool) (χ : Lˣ →* Aˣ) {U : Set (GL (Fin N) L)}

variable (Λ) in
structure IsSetMeasure {G ι : Type} [TopologicalSpace G] (m : Set G → ι → A) : Prop where
  dist : ∀ α, Kron.IsDist .univ (m · α)
  tendsToZeroCofinite : ∀ {U}, Kron.IsTest .univ U → TendsToZeroInFinite Λ cofinite (m U)

def ms (U : Set (GL (Fin N) L)) := 𝔟.mu E s χ (U.indicator fun _ => (1 : A))

open ArtinSoluble.L in
theorem nul_cofinite_map_of_null {ι : Type} {c} {x : ι → 𝔟.E.𝔸 𝔟.Λ₀} (h : Bdry.Null c x) : TendsToZeroInFinite Λ cofinite fun i => 𝔟.φ (x i) := by
  obtain ⟨e, he⟩ := 𝔟.nil
  refine ⟨_, Submodule.fg_span_singleton (𝔟.φ (Bdry.inv _ _ ^ (c * e + 0))), fun n => (h.null n).mono fun i ⟨b, hb⟩ => ?_⟩
  dsimp only
  rw [show x i = algebraMap _ _ (𝔟.E.T 𝔟.Λ₀ ^ n) * (Bdry.inv _ _ ^ n * x i) by rw [← mul_assoc, map_pow, Bdry.pow_mul_inv_pow, one_mul], map_mul,
    (RingHom.sub_mem_ker_iff _).1 (he (Ideal.pow_le_pow_right e.le_succ (hb.sub_term_mem e))), map_mul, 𝔟.φ_eq, 𝔟.φ_eq, ← Algebra.smul_def, ← Algebra.smul_def, map_pow 𝔟.φ₀]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow 𝔟.small _) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem near_det (g : GL (Fin N) L) : ∀ᶠ x in 𝓝 g, ‖(g⁻¹ * x).det.val‖ = 1 := by
  have : IsUltrametricDist L := ArtinSoluble.L.Vec.CoefficientExtension₂.ultra L
  have o := (IsUltrametricDist.isOpen_sphere (0 : L) one_ne_zero).preimage (Units.continuous_val.comp (continuous_const_mul g⁻¹)).matrix_det
  exact (o.eventually_mem (by rw [Set.mem_preimage, Function.comp_apply, inv_mul_cancel]; simp)).mono fun _ => mem_sphere_zero_iff_norm.1

open ArtinSoluble ArtinSoluble.L in
theorem exists_univ [Nontrivial A] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {D : Edge p G} {S : Vec.Site L D} (h : S.IsUniv) :
    ∃ (Φ : D.𝔸 (Z2 p) →+* A) (ψ : Iwasawa (Z2 p) G →+* Λ), (∀ x, Φ (algebraMap _ _ x) = algebraMap Λ A (ψ x)) ∧
      (∀ z : Z2 p, ψ (algebraMap _ _ z) = algebraMap (Witt p) Λ (algebraMap _ _ z)) ∧ (∀ u : Lˣ, ‖u.val‖ = 1 → algebraMap Λ A (ψ (Iwasawa.of _ (S.π u))) = 𝔟.char u) ∧
      (∀ (U : Set (GL (Fin N) L)) α, (∀ g ∈ U, ‖g.det.val‖ = 1) → Φ (meas E s S _ α U) = 𝔟.φ (meas E s 𝔟.S 𝔟.Λ₀ α U)) ∧
      (∀ g, ψ (Iwasawa.of _ g) - 1 ∈ maximalIdeal Λ) ∧ ∃ J : Ideal A, IsHausdorff J A ∧ ∀ a ∈ D.I (Z2 p), Φ (algebraMap _ _ a) ∈ J := by
  obtain ⟨f, hf, e⟩ := h.exists_hom 𝔟.S
  obtain ⟨n, hn⟩ := 𝔟.nil
  have : IsLocalHom (algebraMap (Z2 p) 𝔟.Λ₀) := open scoped ArtinSoluble.L.Vec.CoefficientExtension₂ in inferInstance
  refine ⟨𝔟.φ.comp (Edge.map hf (algebraMap _ _)), 𝔟.φ₀.comp ((Iwasawa.push _ f).toRingHom.comp (Iwasawa.mapCoeff G (algebraMap _ _))), fun x => by simp [𝔟.φ_eq],
    fun z => by rw [← 𝔟.φ₀_witt, WittRing.alg_alg]; simp, fun u h => by simp [Op.Bd.char, 𝔟.φ_eq, e u h],
    fun U α k => congrArg 𝔟.φ (meas_map E s S _ 𝔟.S hf _ e (fun _ => rfl) (fun g m => e _ (k g m)) α), fun g => ?_, (𝔟.E.𝕀 𝔟.Λ₀).map 𝔟.φ, ⟨fun x h => ?_⟩, fun a m => ?_⟩
  · have m : f g ∈ 𝔟.E.D := hf.mem g (h.D_eq.ge trivial)
    have a : Iwasawa.of _ (f g) - 1 ∈ Ideal.span {𝔟.E.T 𝔟.Λ₀} ⊔ 𝔟.E.I 𝔟.Λ₀ := ArtinSoluble.L.Edge.of_sub_one_mem_sup (E := 𝔟.E) (Λ := 𝔟.Λ₀) m
    suffices le : Ideal.span {𝔟.E.T 𝔟.Λ₀} ⊔ 𝔟.E.I 𝔟.Λ₀ ≤ (maximalIdeal Λ).comap 𝔟.φ₀ by simpa using le a
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 𝔟.small) fun x m (u : IsUnit _) => ((u.map (algebraMap Λ A)).pow n).ne_zero ?_
    rw [← 𝔟.φ_eq, ← map_pow]; exact hn (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ m) n)
  · simpa [← Ideal.map_pow, (Ideal.map_eq_bot_iff_le_ker _).2 hn] using h n
  · rw [RingHom.comp_apply, Edge.map_algebraMap]; exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (hf.I_le _ m))

variable {𝔟 χ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u)
include hχ

theorem isSetMeasure_ms : IsSetMeasure Λ (ms (N := N) 𝔟 E s χ) := by
  have sch {U : Set (GL (Fin N) L)} (t : Kron.IsTest .univ U) : IsSch .univ fun g : GL (Fin N) L => (𝔟.char g.det / χ g.det).val • U.indicator (fun _ => (1 : A)) g :=
    (IsSch.ite t 1).smul ((IsLocallyConstant.iff_eventually_eq _).2 fun g => (near_det g).mono fun x h => by
      rw [← mul_inv_cancel_left g x, map_mul _ g, map_mul χ, map_mul 𝔟.char, hχ _ h, mul_div_mul_right_eq_div])
  have M := isMeas E s N 𝔟.S 𝔟.Λ₀
  have d (α : Pole p (E.Idx N)) : Kron.IsDist .univ (𝔟.φ ∘ meas E s 𝔟.S 𝔟.Λ₀ α) := (M.dist α).map 𝔟.φ.toAddMonoidHom
  refine ⟨fun α U V a b j => ?_, fun t => .of_eq ?_ fun α => (sch t).integ_eq (d α).empty⟩
  · simp only [ms, Op.Bd.mu, Set.indicator_union_of_disjoint j, smul_add]; exact integ_add (d α) (sch a) (sch b)
  · exact .sum (fun w => (nul_cofinite_map_of_null 𝔟 (M.null _).choose_spec).map (.mulRight Λ w)) _

theorem fs_smul_ms_eq_det_inv_mul_ms_preimage (t : Kron.IsTest .univ U) (g h : GL (Fin N) L) (β) :
    (fs Λ fun α => algebraMap (Witt p) Λ (algebraMap _ _ (𝔈.mat (E.mulMat g.1 h.1) α β)) • ms 𝔟 E s χ U α) = (χ (g * h).det)⁻¹.val * ms 𝔟 E s χ ((g * · * h) ⁻¹' U) β := by
  have := fs_eq (𝔟.mu_act E s hχ ⟨(IsSch.ite t (1 : A)).1, (IsSch.ite t 1).2⟩ g h β)
  have e (x : Witt p) : toW (x : ℂ_[p]) = x := leftInverse_invFun Subtype.val_injective x
  simp only [← WittRing.coe_alg, e] at this; exact this

theorem setMeasure_eq_of_norm_det_eq_one (h : ∀ g ∈ U, ‖g.det.val‖ = 1) (α) : ms 𝔟 E s χ U α = 𝔟.φ (meas E s 𝔟.S 𝔟.Λ₀ α U) := by
  refine (congrArg _ (funext fun g => ?_)).trans ((integ_ite (μ := 𝔟.φ ∘ meas E s 𝔟.S 𝔟.Λ₀ α) (by simp [((isMeas E s N 𝔟.S 𝔟.Λ₀).dist α).empty]) U (1 : A)).trans (mul_one _))
  by_cases m : g ∈ U; simp [m, hχ _ (h g m)]; simp [m]

theorem map_setMeasure {𝔠 : Op.Bd Λ A' L} {χ' : Lˣ →* A'ˣ} (hχ' : ∀ u : Lˣ, ‖u.val‖ = 1 → χ' u = 𝔠.char u) (f : A →ₐ[Λ] A') (e : ∀ x, f (χ x) = χ' x)
    (t : Kron.IsTest .univ U) (α) : f (ms 𝔟 E s χ U α) = ms 𝔠 E s χ' U α := by
  obtain _ | _ := subsingleton_or_nontrivial A'; exact Subsingleton.elim _ _
  have := f.toRingHom.domain_nontrivial
  obtain ⟨G, _, _, _, D, S, h⟩ := ArtinSoluble.L.Vec.exists_isUniv L
  obtain ⟨Φ, ψ, a, b, c, d, one, J, _, hJ⟩ := exists_univ (N := N) 𝔠 E s h
  obtain ⟨Φ', ψ', a', b', c', d', -⟩ := exists_univ (N := N) 𝔟 E s h
  obtain rfl : Φ = f.toRingHom.comp Φ' := ArtinSoluble.L.Bdry.hom_ext J hJ fun x => by
    let q := (algebraMap Λ A').rangeRestrict
    have su : Surjective q := RingHom.rangeRestrict_surjective _
    have := IsLocalRing.of_surjective' q su; have := IsLocalHom.of_surjective q su
    have : q.comp ψ = q.comp ψ' := ArtinSoluble.Iwasawa.ringHom_ext' (p := p) (maximalIdeal _) (by simpa using map_nonunit q _ (ArtinSoluble.PComplete.mem_maximalIdeal p Λ))
      (fun g => by simpa using map_nonunit q _ (one g)) (fun z => by simp [b, b']) fun g => by
        obtain ⟨u, n, rfl⟩ := h.exists_unit g
        exact Subtype.ext ((c u n).trans (by rw [← hχ' u n, ← e, hχ u n, ← c' u n]; exact f.commutes _))
    simpa [a, a', q] using congrArg Subtype.val (RingHom.congr_fun this x)
  refine (((isSetMeasure_ms E s hχ).dist α).map f.toAddMonoidHom).eq_of_local ((isSetMeasure_ms E s hχ').dist α) t fun g _ => (Kron.eventually_isTest (near_det g)).mono fun W hW => ?_
  have t := hW.image (.mulLeft g⁻¹) (Set.mapsTo_univ _ _)
  have un : ∀ x ∈ Homeomorph.mulLeft g⁻¹ '' W, ‖x.det.val‖ = 1 := Set.forall_mem_image.2 hW.3
  have k := (fs_map (((isSetMeasure_ms E s hχ).tendsToZeroCofinite t).smul _) f.toLinearMap).trans (congrArg f (fs_smul_ms_eq_det_inv_mul_ms_preimage E s hχ t g⁻¹ 1 α))
  have eq (α) : f (ms 𝔟 E s χ (Homeomorph.mulLeft g⁻¹ '' W) α) = ms 𝔠 E s χ' (Homeomorph.mulLeft g⁻¹ '' W) α := by
    rw [setMeasure_eq_of_norm_det_eq_one E s hχ un, setMeasure_eq_of_norm_det_eq_one E s hχ' un, ← d _ _ un, ← d' _ _ un]; rfl
  simp only [map_smul, AlgHom.toLinearMap_apply, eq] at k
  rw [fs_smul_ms_eq_det_inv_mul_ms_preimage E s hχ' t, map_mul f, ← map_inv χ, e, map_inv χ', Units.mul_right_inj, show (g⁻¹ * · * 1) ⁻¹' (Homeomorph.mulLeft g⁻¹ '' W) = W by ext; simp] at k
  exact k.symm

end ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
