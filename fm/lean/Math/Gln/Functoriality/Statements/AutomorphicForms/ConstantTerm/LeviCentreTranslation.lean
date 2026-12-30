import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreOrbits
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.EquivariantMaps
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.CapelliOperators
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.CapelliOperator
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V.C2
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin capelli SmoothAt cj)
open SymplecticTransfer (rt)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc dlt)
open LeviCentreFiniteness (leviEmbedding_mul₄ leviEmbedding_one₂ hasAdelicLeviComponent_leviEmbedding leviModulus_ne_zero₃ fin_add fin_smul)
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ}
section ats
theorem at3 {P Q R S : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop}
    (h : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n), P 𝕜 j → Q 𝕜 j → R 𝕜 j → S 𝕜 j)
    (a : AtI P) (b : AtI Q) (c : AtI R) : AtI S :=
  ⟨fun w => h _ _ (a.1 w) (b.1 w) (c.1 w),
    fun w => ⟨h _ _ (a.2 w).1 (b.2 w).1 (c.2 w).1, h _ _ (a.2 w).2 (b.2 w).2 (c.2 w).2⟩⟩
theorem atInfinitePlaces_smooth : AtI (K := K) (n := n) fun _ _ j => ∀ φ : Fa K n, Fin' φ → SmoothAt j φ :=
  ⟨fun w φ h => Cen.smoothAt_jR h.sm w, fun w => ⟨fun φ h => Cen.smoothAt_jC h.sm w, fun φ h => RamanujanSelberg.CapelliAlongHomomorphism.smoothAt_comp_conjGL (Cen.smoothAt_jC h.sm w)⟩⟩
end ats
theorem isCuspidalFunction_smul (c : ℂ) {φ : Fa K n} (h : IsCuspidalFunction φ) : IsCuspidalFunction (c • φ) := fun g U hU ν E hq b => by
  show ∫ u in E, c * AutomorphicRepresentationsGL.res1 (rt g φ) (u.1 * b) ∂ν = 0
  rw [integral_const_mul, h g U hU ν E hq b, mul_zero]
theorem sub_neg (φ ψ : Fa K n) : φ + ψ = φ - (-1 : ℂ) • ψ := by
  funext g
  simp
theorem isCuspidalFunction_add {φ ψ : Fa K n} (ca : Continuous φ) (cb : Continuous ψ) (a : IsCuspidalFunction φ) (b : IsCuspidalFunction ψ) : IsCuspidalFunction (φ + ψ) := by
  rw [sub_neg]
  exact End.csp_sub_of_continuous ca (cb.const_smul _) a (isCuspidalFunction_smul _ b)
theorem mod_smul (c : ℂ) {φ : Fa K n} (a : Mod φ) : Mod (c • φ) := fun g => by
  obtain ⟨C, N, h⟩ := a g
  refine ⟨‖c‖ * C, N, fun x => ?_⟩
  show ‖c * φ _‖ ≤ _
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg c)
theorem mod_add {φ ψ : Fa K n} (a : Mod φ) (b : Mod ψ) : Mod (φ + ψ) := by
  rw [sub_neg]
  exact End.mod_sub a (mod_smul _ b)
theorem centreFinite_smul (c : ℂ) {φ : Fa K n} (a : ZfS φ) : ZfS (c • φ) := by
  obtain ⟨U, fd, p, F, C⟩ := a
  exact ⟨U, fd, U.smul_mem c p, F, C⟩
theorem centreFinite_add {φ ψ : Fa K n} (a : ZfS φ) (b : ZfS ψ) : ZfS (φ + ψ) := by
  obtain ⟨U, fd, p, F, C⟩ := a
  obtain ⟨U', fd', p', F', C'⟩ := b
  have mf : ∀ x ∈ U ⊔ U', Fin' x := fun x h => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    exact fin_add (F a ha) (F' b hb)
  refine ⟨U ⊔ U', inferInstance, Submodule.add_mem_sup p p', mf, at3 (fun 𝕜 _ j c c' s u x h => ?_) C C' atInfinitePlaces_smooth⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  rw [CapelliOperators.capelli_add_of_smoothAt (s a (F a ha)) (s b (F' b hb))]
  exact Submodule.add_mem_sup (c u a ha) (c' u b hb)
def ce (z : Fin r → IdeleGroup₃ K) : GK K (∑ i, m i) := adelicBlockDiagonal₂ fun i => (scA (z i) : GK K (m i))
theorem lZ_apply₂ (z : Fin r → IdeleGroup₃ K) (f : Fa K (∑ i, m i)) (g) : leviCentreLeftTranslation z f g = f (ce z * g) := rfl
theorem centreEmbedding_one : ce (m := m) (1 : Fin r → IdeleGroup₃ K) = 1 := by
  have e : (fun i => (scA ((1 : Fin r → IdeleGroup₃ K) i) : GK K (m i))) = 1 := funext fun i => adelicScalar_one
  rw [ce, e, leviEmbedding_one₂]
theorem centreEmbedding_mul (z z' : Fin r → IdeleGroup₃ K) : ce (m := m) (z * z') = ce z * ce z' := by
  have e : (fun i => (scA ((z * z') i) : GK K (m i))) = (fun i => scA (z i)) * fun i => scA (z' i) :=
    funext fun i => adelicScalar_mul _ _
  rw [ce, e, leviEmbedding_mul₄]; rfl
theorem centreEmbedding_comm_leviEmbedding (z : Fin r → IdeleGroup₃ K) (y : AdelicLevi K m) : ce z * adelicBlockDiagonal₂ y = adelicBlockDiagonal₂ y * ce z := by
  rw [ce, ← leviEmbedding_mul₄, ← leviEmbedding_mul₄]
  exact congrArg _ (funext fun i => adelicScalar_comm _ _)
theorem lZ_one_eq_self (f : Fa K (∑ i, m i)) : leviCentreLeftTranslation 1 f = f := funext fun g => by rw [lZ_apply₂, centreEmbedding_one, one_mul]
theorem lZ_lZ_eq_lZ_mul (z z' : Fin r → IdeleGroup₃ K) (f : Fa K (∑ i, m i)) : leviCentreLeftTranslation z' (leviCentreLeftTranslation z f) = leviCentreLeftTranslation (z * z') f := funext fun g => by
  rw [lZ_apply₂, lZ_apply₂, lZ_apply₂, centreEmbedding_mul, mul_assoc]
theorem capelli_leftCentreTranslate {𝕜 : Type} [RCLike 𝕜] (j : GLFin (∑ i, m i) 𝕜 →* GK K (∑ i, m i)) (u : ℂ) (z : Fin r → IdeleGroup₃ K) (φ : Fa K (∑ i, m i)) :
    capelli j u (leviCentreLeftTranslation z φ) = leviCentreLeftTranslation z (capelli j u φ) :=
  funext fun g => IsobaricSumTheory.CapC1.cap_sub j j (fun x => ce z * x) (fun _ _ => (mul_assoc _ _ _).symm) u φ g
theorem leftCentreTranslate_lieDeriv {𝕜 : Type} [RCLike 𝕜] (j : GLFin (∑ i, m i) 𝕜 →* GK K (∑ i, m i)) (X) (z : Fin r → IdeleGroup₃ K) (φ : Fa K (∑ i, m i)) :
    leviCentreLeftTranslation z (lieDerivativeAlong j X φ) = lieDerivativeAlong j X (leviCentreLeftTranslation z φ) := funext fun g => by
  simp only [lZ_apply₂, lieDerivativeAlong, mul_assoc]
theorem lZ_rt_eq_rt_lZ (x) (z : Fin r → IdeleGroup₃ K) (φ : Fa K (∑ i, m i)) : leviCentreLeftTranslation z (rt x φ) = rt x (leviCentreLeftTranslation z φ) := funext fun g => by
  simp only [lZ_apply₂, rt, mul_assoc]
theorem zfS_lZ_of_zfS (z : Fin r → IdeleGroup₃ K) {φ : Fa K (∑ i, m i)} (a : ZfS φ) : ZfS (leviCentreLeftTranslation z φ) := by
  obtain ⟨U, fd, p, F, C⟩ := a
  refine ⟨U.map (leviCentreLeftTranslation z), inferInstance, Submodule.mem_map_of_mem p, ?_, at3 (fun 𝕜 _ j c _ _ u x h => ?_) C C C⟩
  · rintro _ ⟨ψ, h, rfl⟩
    exact ((InducedModule.finC K _).2.2.1 ψ (F ψ h)).2.2.1 (ce z)
  · obtain ⟨ψ, h, rfl⟩ := h
    rw [capelli_leftCentreTranslate]
    exact Submodule.mem_map_of_mem (c u ψ h)
theorem continuous_inVariable_slice {f : Fa K (∑ i, m i)} (hf : Continuous f) (g) (i : Fin r) (y : AdelicLevi K m) :
    Continuous (vr (slc (rt g f)) i y) := by
  have cl : Continuous (adelicBlockDiagonal₂ : AdelicLevi K m → _) := (InducedModule.grp K r m).2.2.2.2.1
  have cd : Continuous (dlt : AdelicLevi K m → ℂ) := (InducedModule.grp K r m).2.2.2.2.2.1
  have cu : Continuous fun h : GK K (m i) => Function.update y i h := continuous_const.update i continuous_id
  exact ((cd.comp cu).inv₀ fun _ => leviModulus_ne_zero₃ _).mul (hf.comp ((cl.comp cu).mul continuous_const))
variable {f f' : Fa K (∑ i, m i)}
theorem am_cont (a : IsLeviCuspidalForm f) : Continuous f := End.pre_cont a.fn
theorem am_smul (c : ℂ) (a : IsLeviCuspidalForm f) : IsLeviCuspidalForm (c • f) where
  fn := fin_smul c a.fn
  md := mod_smul c a.md
  zf := centreFinite_smul c a.zf
  ni u h g := by simp only [Pi.smul_apply]; rw [a.ni u h]
  mi γ g := by simp only [Pi.smul_apply]; rw [a.mi]
  cs g i y := by
    have e : vr (slc (rt g (c • f))) i y = c • vr (slc (rt g f)) i y := funext fun h => mul_left_comm _ _ _
    rw [e]
    exact isCuspidalFunction_smul c (a.cs g i y)
theorem am_add (a : IsLeviCuspidalForm f) (b : IsLeviCuspidalForm f') : IsLeviCuspidalForm (f + f') where
  fn := fin_add a.fn b.fn
  md := mod_add a.md b.md
  zf := centreFinite_add a.zf b.zf
  ni u h g := by simp only [Pi.add_apply]; rw [a.ni u h, b.ni u h]
  mi γ g := by simp only [Pi.add_apply]; rw [a.mi, b.mi]
  cs g i y := by
    have e : vr (slc (rt g (f + f'))) i y = vr (slc (rt g f)) i y + vr (slc (rt g f')) i y := funext fun h => mul_add _ _ _
    rw [e]
    exact isCuspidalFunction_add (continuous_inVariable_slice (am_cont a) g i y) (continuous_inVariable_slice (am_cont b) g i y) (a.cs g i y) (b.cs g i y)
theorem isLeviCuspidalForm_leftCentreTranslate (z : Fin r → IdeleGroup₃ K) (a : IsLeviCuspidalForm f) : IsLeviCuspidalForm (leviCentreLeftTranslation z f) where
  fn := ((InducedModule.finC K _).2.2.1 f a.fn).2.2.1 (ce z)
  md g := by
    obtain ⟨C, N, h⟩ := a.md (ce z * g)
    refine ⟨C, N, fun x => ?_⟩
    rw [lZ_apply₂, ← mul_assoc]
    exact h x
  zf := zfS_lZ_of_zfS z a.zf
  ni u h g := by
    have G := InducedModule.grp K r m
    have l := hasAdelicLeviComponent_leviEmbedding (K := K) (m := m) fun i => (scA (z i) : GK K (m i))
    have p := G.2.2.2.2.2.2.1 _ _ _ _ (G.2.2.2.2.2.2.1 _ _ _ _ l h) (G.2.2.2.2.2.2.2.1 _ _ l).1
    rw [mul_one, mul_inv_cancel] at p
    have := a.ni _ p (ce z * g)
    rw [lZ_apply₂, lZ_apply₂, ← this]
    exact congrArg f (by simp only [ce, mul_assoc, inv_mul_cancel_left])
  mi γ g := by
    rw [lZ_apply₂, lZ_apply₂, ← mul_assoc, centreEmbedding_comm_leviEmbedding, mul_assoc, a.mi]
  cs g i y := by
    have e : vr (slc (rt g (leviCentreLeftTranslation z f))) i y = vr (slc (rt (ce z * g) f)) i y := funext fun h => by
      show (dlt _)⁻¹ * f (ce z * (adelicBlockDiagonal₂ _ * g)) = (dlt _)⁻¹ * f (adelicBlockDiagonal₂ _ * (ce z * g))
      rw [← mul_assoc, centreEmbedding_comm_leviEmbedding, mul_assoc]
    rw [e]
    exact a.cs _ i y
end AutomorphicRepComparison.V.C2
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin)
open SymplecticTransfer (rt)
open _root_.AutomorphicRepComparison.V.C2
section aux
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem C2.operators_comm_leftCentreTranslate : ScalarSubquotient.Comm (ScalarSubquotient.Ops K (∑ i, m i)) (Set.range (leviCentreLeftTranslation (K := K) (m := m))) := by
  constructor
  · rintro _ ⟨z, rfl⟩
    exact (ScalarSubquotient.ops_iff fun A => ∀ φ, leviCentreLeftTranslation z (A φ) = A (leviCentreLeftTranslation z φ)).2 ⟨⟨fun w X φ => leftCentreTranslate_lieDeriv _ X z φ,
      fun w => ⟨fun X φ => leftCentreTranslate_lieDeriv _ X z φ, fun X φ => leftCentreTranslate_lieDeriv _ X z φ⟩⟩, fun k _ φ => lZ_rt_eq_rt_lZ _ z φ, fun h φ => lZ_rt_eq_rt_lZ _ z φ⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨y, rfl⟩ φ
    rw [lZ_lZ_eq_lZ_mul, lZ_lZ_eq_lZ_mul, mul_comm]
theorem C2.pres_span (S : Set (Fa K (∑ i, m i))) (h : ∀ φ ∈ S, ∀ z, leviCentreLeftTranslation z φ ∈ Submodule.span ℂ S) :
    ScalarSubquotient.Pres (Set.range (leviCentreLeftTranslation (K := K) (m := m))) (Submodule.span ℂ S) := by
  rintro _ ⟨z, rfl⟩ φ p
  have l : Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap (leviCentreLeftTranslation z) := Submodule.span_le.2 fun φ q => h φ q z
  exact l p
end aux
theorem cen2 : Cen2' := by
  intro hA hS hC K _ _ r m hm W V I hV
  let S : Set (Fa K (∑ i, m i)) := {φ | ∃ z, ∃ f ∈ V, φ = leviCentreLeftTranslation z f}
  have amB : ∀ φ ∈ Submodule.span ℂ S, IsLeviCuspidalForm φ := fun φ p => by
    induction p using Submodule.span_induction with
    | mem x h =>
      obtain ⟨z, f, q, rfl⟩ := h
      exact isLeviCuspidalForm_leftCentreTranslate z (hV f q)
    | zero => exact hV 0 V.zero_mem
    | add x y _ _ a b => exact am_add a b
    | smul c x _ a => exact am_smul c a
  have pS := C2.pres_span S fun φ h z => by
    obtain ⟨y, f, q, rfl⟩ := h
    exact Submodule.subset_span ⟨y * z, f, q, lZ_lZ_eq_lZ_mul y z f⟩
  obtain ⟨W', V', R, l, s⟩ := (hA _ (ScalarSubquotient.Ops K _) W V (ScalarSubquotient.irr_iff.1 I)).2.2.2.2.1 (Set.range leviCentreLeftTranslation) (Submodule.span ℂ S)
    C2.operators_comm_leftCentreTranslate (ScalarSubquotient.line_ops fun φ p => (amB φ p).fn.sm) pS (fun φ p => by
      have a := amB φ p
      refine ⟨Submodule.span ℂ (Set.range fun z => leviCentreLeftTranslation z φ), hC K r m hm φ a.ni a.mi a.zf,
        Submodule.subset_span ⟨1, lZ_one_eq_self φ⟩, C2.pres_span _ ?_⟩
      rintro _ ⟨y, rfl⟩ z
      exact Submodule.subset_span ⟨y * z, (lZ_lZ_eq_lZ_mul y z φ).symm⟩)
    fun f p => Submodule.subset_span ⟨1, f, p, (lZ_one_eq_self f).symm⟩
  exact ⟨W', V', R, fun f p => amB f (l p), fun z => s _ ⟨z, rfl⟩⟩
end AutomorphicRepComparison.V
end
end
