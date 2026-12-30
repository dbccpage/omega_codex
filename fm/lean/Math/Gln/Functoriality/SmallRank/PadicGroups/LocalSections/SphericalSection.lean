import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.FlatSections
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
namespace LA
section P
variable {A : Type} [CommRing A]
theorem P_mul (a a' : GL (Fin n) A) (b b' : Sym n A) :
    ∃ c, mS a * nS b * (mS a' * nS b') = mS (a * a') * nS c :=
  ⟨symCongruence (a'⁻¹).val b + b', by rw [siegelLevi_mul, siegelUnipotent_add₂, mul_assoc, ← mul_assoc (nS b), siegelUnipotent_mul_siegelLevi]; group⟩
theorem P_inv (a : GL (Fin n) A) (b : Sym n A) : ∃ c, (mS a * nS b)⁻¹ = mS a⁻¹ * nS c :=
  ⟨_, by rw [_root_.mul_inv_rev, ← siegelUnipotent_neg₂, ← siegelLevi_inv, siegelUnipotent_mul_siegelLevi]⟩
theorem P_rel {a a' : GL (Fin n) A} {b b' : Sym n A} {k k' : Sp n A}
    (e : mS a * nS b * k = mS a' * nS b' * k') : ∃ c, k' = mS (a'⁻¹ * a) * nS c * k := by
  obtain ⟨c, hc⟩ := P_inv a' b'
  obtain ⟨c', hc'⟩ := P_mul a'⁻¹ a c b
  exact ⟨c', by rw [← hc', ← hc, mul_assoc, e]; group⟩
end P
theorem levi_c {m : ℕ} {a : GL (Fin n) (Fv F v)} {b} (h : mS a * nS b ∈ Kvc n v m) :
    a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
  rw [mem_Kvc, siegelLevi_mul_siegelUnipotent_val] at h
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simpa [Matrix.one_apply] using h (.inl i) (.inl j)
  · simpa [Matrix.one_apply, eq_comm] using h (.inr j) (.inr i)
theorem levi_relativeCochain {m : ℕ} {a a' : GL (Fin n) (Fv F v)} {b b' k k'} (hk : k ∈ Kvc n v m)
    (hk' : k' ∈ Kvc n v m) (e : mS a * nS b * k = mS a' * nS b' * k') : a'⁻¹ * a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
  obtain ⟨c, hc⟩ := P_rel e
  refine levi_c (b := c) ?_
  have : mS (a'⁻¹ * a) * nS c = k' * k⁻¹ := by rw [hc]; group
  rw [this]; exact mul_mem hk' (inv_mem hk)
theorem levi_rel {a a' : GL (Fin n) (Fv F v)} {b b' k k'} (hk : k ∈ Kv n v)
    (hk' : k' ∈ Kv n v) (e : mS a * nS b * k = mS a' * nS b' * k') : a'⁻¹ * a ∈ IntegralGLSubgroup v (Fin n) := by
  rw [← Kvc_zero] at hk hk'
  rw [← principalCongruenceSubgroupGL_zero]; exact levi_relativeCochain hk hk' e
theorem tw_c {m : ℕ} (du : Bool) {a : GL (Fin n) (Fv F v)} (h : a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) :
    tw du a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
  cases du
  · exact h
  · refine ⟨fun i j => ?_, fun i j => ?_⟩
    · simpa [tw, starGL_val, Matrix.one_apply, eq_comm] using h.2 j.rev i.rev
    · have : (tw true a)⁻¹ = starGL a⁻¹ := (starGL_inv a).symm
      rw [this]
      simpa [starGL_val, Matrix.one_apply, eq_comm] using h.1 j.rev i.rev
theorem tw_K (du : Bool) {a : GL (Fin n) (Fv F v)} (h : a ∈ IntegralGLSubgroup v (Fin n)) : tw du a ∈ IntegralGLSubgroup v (Fin n) := by
  rw [← principalCongruenceSubgroupGL_zero] at h ⊢; exact tw_c du h
variable (n v) in
def SymplecticIwasawaDecomposition : Prop := ∀ g : Sp n (Fv F v), ∃ a b, ∃ k ∈ Kv n v, g = mS a * nS b * k
variable (iw : SymplecticIwasawaDecomposition n v) (M : Mp n v ψ) {𝔣 : Fam n v}
def aI (g : Sp n (Fv F v)) : GL (Fin n) (Fv F v) := (iw g).choose
def IwasawaBlockExponent (β : Blocks n) (du : Bool) (x : Sp n (Fv F v)) (g : GL (Fin n) (Fv F v)) : Fin β.r → ℤ :=
  ee β (g * tw du (aI iw x))
theorem EE_mS_mul_nS_mul_eq_ee (β : Blocks n) (du) (a b) {k} (hk : k ∈ Kv n v) (g) :
    IwasawaBlockExponent iw β du (mS a * nS b * k) g = ee β (g * tw du a) := by
  obtain ⟨b', k', hk', e⟩ := (iw (mS a * nS b * k)).choose_spec
  have := levi_rel hk hk' e
  have e2 : a = aI iw (mS a * nS b * k) * ((aI iw (mS a * nS b * k))⁻¹ * a) := by simp
  rw [IwasawaBlockExponent]
  conv_rhs => rw [e2, tw_mul, ← mul_assoc]
  exact (ee_mul_of_mem_integralGL _ (tw_K du this)).symm
theorem iwasawaBlockExponent_of_mem_maximalCompact (β : Blocks n) (du) {k} (hk : k ∈ Kv n v) (g) : IwasawaBlockExponent iw β du k g = ee β g := by
  simpa using EE_mS_mul_nS_mul_eq_ee iw β du 1 0 hk g
theorem EE_mS_mul_nS_mul (β : Blocks n) (du) (a b x g) :
    IwasawaBlockExponent iw β du (mS a * nS b * x) g = IwasawaBlockExponent iw β du x (g * tw du a) := by
  obtain ⟨a', b', k, hk, rfl⟩ := iw x
  obtain ⟨c, hc⟩ := P_mul a a' b b'
  rw [← mul_assoc, hc, EE_mS_mul_nS_mul_eq_ee iw β du _ _ hk, EE_mS_mul_nS_mul_eq_ee iw β du _ _ hk, tw_mul, mul_assoc]
theorem EE_mul_of_mem_Kv (β : Blocks n) (du) (x) {k} (hk : k ∈ Kv n v) :
    IwasawaBlockExponent iw β du (x * k) = IwasawaBlockExponent iw β du x := by
  obtain ⟨a', b', k', hk', rfl⟩ := iw x
  ext1 g
  rw [mul_assoc, EE_mS_mul_nS_mul_eq_ee iw β du _ _ hk', EE_mS_mul_nS_mul_eq_ee iw β du _ _ (mul_mem hk' hk)]
include iw in
theorem metaplectic_iwasawa_decomposition (x : M.G) : ∃ a b x', M.pr x' ∈ Kv n v ∧ x = M.mt a * M.nt b * x' := by
  obtain ⟨a, b, k, hk, e⟩ := iw (M.pr x)
  refine ⟨a, b, (M.mt a * M.nt b)⁻¹ * x, ?_, by group⟩
  rw [map_mul, map_inv, map_mul, M.proj_auxMap_eq, M.proj_unipotentLift, e, inv_mul_cancel_left]; exact hk
theorem eventually_mem_maximalCompact : ∀ᶠ k : M.K' in 𝓝 1, k.1 ∈ Kv n v := ev_K M (isOpen_Kv.mem_nhds (one_mem _))
theorem vSec_smul_of_equivariant_smooth {du} {z z' : 𝔣.Z} {f} (hf : IsInducedSection M 𝔣 du z f)
    (φ : Sp n (Fv F v) → GL (Fin n) (Fv F v) → ℂ)
    (h1 : ∀ x, ∀ ξ ∈ 𝔣.InducedFamilySpace z, (fun g => φ x g • ξ g) ∈ 𝔣.InducedFamilySpace z')
    (h2 : ∀ a b x g, φ (mS a * nS b * x) g = φ x (g * tw du a)) (h3 : FSmooth φ) :
    IsInducedSection M 𝔣 du z' fun x g => φ (M.pr x) g • f x g := by
  refine ⟨fun x => h1 _ _ (hf.1 x), fun x => ?_, fun a b x => ?_,
    open_of_nhds M (fun x g => φ (M.pr x) g • f x g) ?_⟩
  · ext1 g; simp [hf.2.1, M.metaplectic_pr_zz_eq_one]
  · ext1 g
    beta_reduce
    rw [pr_mt_mul_nt_mul, h2, hf.2.2.1]
    simp only [Pi.smul_apply, rightTranslate_apply₂]
    exact smul_comm _ _ _
  · filter_upwards [ev_f M hf.2.2.2, ev_K M (IsOpen.mem_nhds h3 (rightTranslate_one₃ _))] with k a b x
    rw [a x, map_mul, M.projSection, ← rightTranslate_apply₂ k.1 φ, b]
theorem fSmooth_EE (β : Blocks n) (du) : FSmooth (IwasawaBlockExponent iw β du) :=
  smooth_iff_exists_open_subgroup.2 ⟨_, isOpen_Kv, fun k hk => funext fun g => EE_mul_of_mem_Kv iw β du g hk⟩
def flatExtension (du : Bool) (z₀ : 𝔣.Z) (f : M.G → 𝔣.Fn) : 𝔣.Z → M.G → 𝔣.Fn :=
  fun z x g => mono v (IwasawaBlockExponent iw 𝔣.β du (M.pr x) g) (z - z₀) • f x g
theorem flatSec_fext {du} {z₀ : 𝔣.Z} {f} (hf : IsInducedSection M 𝔣 du z₀ f) : FlatSec M 𝔣 du (flatExtension iw M du z₀ f) := by
  refine ⟨fun z => vSec_smul_of_equivariant_smooth M hf (fun x g => mono v (IwasawaBlockExponent iw 𝔣.β du x g) (z - z₀))
    (fun x ξ h => tw_mem_Pi h _) (fun a b x g => by rw [EE_mS_mul_nS_mul])
    ((fSmooth_EE iw _ du).comp fun e g => mono v (e g) (z - z₀)), fun x hx => ?_⟩
  have := flat_ext (hf.1 x) (one_mem _)
  simp only [mul_one, ← iwasawaBlockExponent_of_mem_maximalCompact iw _ du hx] at this
  exact this
theorem fext_apply_basePoint (du) (z₀ : 𝔣.Z) (f) : flatExtension iw M du z₀ f z₀ = f := by
  ext1 x; ext1 g; simp [flatExtension]
theorem flatSec_eq {du} {f : 𝔣.Z → M.G → 𝔣.Fn} (h : FlatSec M 𝔣 du f) (z₀) :
    f = flatExtension iw M du z₀ (f z₀) := by
  ext1 z; ext1 x; ext1 g
  obtain ⟨a, b, x', hx, rfl⟩ := metaplectic_iwasawa_decomposition iw M x
  rw [flatExtension, pr_mt_mul_nt_mul, EE_mS_mul_nS_mul_eq_ee iw _ du a b hx, (h.1 z).2.2.1, (h.1 z₀).2.2.1]
  simp only [Pi.smul_apply, rightTranslate_apply₂]
  rw [flat_eq (h.2 x' hx) z₀ z, smul_comm]
theorem vSec_rt_of_vSec {du} {z : 𝔣.Z} {f} (hf : IsInducedSection M 𝔣 du z f) (y) : IsInducedSection M 𝔣 du z (rt y f) :=
  ⟨fun x => hf.1 _, fun x => by simp only [rightTranslate_apply₂, mul_assoc, hf.2.1],
    fun a b x => by simp only [rightTranslate_apply₂]; rw [mul_assoc _ x, hf.2.2.1], isOpen_stabilizer_rightTranslate M hf.2.2.2 y⟩
include iw in
theorem flatSec_open {du} {f : 𝔣.Z → M.G → 𝔣.Fn} (h : FlatSec M 𝔣 du f) :
    IsOpen {k : M.K' | ∀ z x, f z (x * M.s k) = f z x} := by
  have := open_of_nhds M (fun x z => f z x) (by
    filter_upwards [ev_f M (h.1 0).2.2.2, eventually_mem_maximalCompact M] with k a b x
    ext1 z
    rw [flatSec_eq iw M h 0]
    ext1 g
    simp only [flatExtension, map_mul, M.projSection, EE_mul_of_mem_Kv iw _ du _ b, a x])
  convert this using 3 with k
  exact ⟨fun h x => funext fun z => h z x, fun h z x => congrFun (h x) z⟩
include iw in
theorem flatSec_tr {du} {f : 𝔣.Z → M.G → 𝔣.Fn} (h : FlatSec M 𝔣 du f) (y) :
    ∃ (m : ℕ) (ρ : Fin m → 𝔣.Z → ℂ) (f' : Fin m → 𝔣.Z → M.G → 𝔣.Fn),
      (∀ l, LocalFactorsTheory.Laurent (qv v) (ρ l) ∧ FlatSec M 𝔣 du (f' l)) ∧ ∀ z, rt y (f z) = ∑ l, ρ l z • f' l z := by
  classical
  obtain ⟨S, -, hS⟩ := cover_cosets isOpen_Kv (isCompact_integralSp.image (continuous_mul_const (M.pr y)))
  have hf := S.finite_toSet.biUnion fun t _ =>
    finite_image_ee_of_isCompact (β := 𝔣.β) (integralGLSubgroup_compact.image (continuous_mul_const (tw du (aI iw t))))
  let T := hf.toFinset
  let d : Sp n (Fv F v) → GL (Fin n) (Fv F v) → Fin 𝔣.β.r → ℤ :=
    fun x g => IwasawaBlockExponent iw 𝔣.β du (x * M.pr y) g - IwasawaBlockExponent iw 𝔣.β du x g
  have dQ : ∀ x l p g, 𝔣.β.HasLeviComponent l p → d x (p * g) = d x g := fun x l p g hp => by
    simp only [d, IwasawaBlockExponent, mul_assoc, ee_mul_eq_add_of_inQ hp]; abel
  have dP : ∀ a b x g, d (mS a * nS b * x) g = d x (g * tw du a) := fun a b x g => by
    simp only [d]; rw [mul_assoc _ x, EE_mS_mul_nS_mul, EE_mS_mul_nS_mul]
  have dT : ∀ x g, d x g ∈ T := fun x g => by
    obtain ⟨a, b, κ, hκ, rfl⟩ := iw x
    rw [dP]
    obtain ⟨l, p, k, hk, hp, e⟩ := exists_parabolic_mul_integral 𝔣.β (g * tw du a)
    rw [e, dQ _ l p k hp]
    obtain ⟨t, ht, h⟩ := hS _ ⟨κ, hκ, rfl⟩
    have : κ * M.pr y = t * (t⁻¹ * (κ * M.pr y)) := by simp
    simp only [d, iwasawaBlockExponent_of_mem_maximalCompact iw _ du hκ, ee_eq_zero_of_mem_integralGL hk, sub_zero, T, Set.Finite.mem_toFinset]
    rw [this, EE_mul_of_mem_Kv iw _ du _ h]
    exact Set.mem_biUnion ht ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  have ds : FSmooth d := by
    refine smooth_of_eventually_rightTranslate_eq ?_
    filter_upwards [IsOpen.mem_nhds ((fSmooth_EE iw 𝔣.β du).rt (M.pr y)) (rightTranslate_one₃ _),
      IsOpen.mem_nhds (fSmooth_EE iw 𝔣.β du) (rightTranslate_one₃ _)] with j a b
    ext1 g
    exact congrArg₂ (· - ·) (congrFun a g) (congrFun b g)
  have ds' : ∀ x, FSmooth (d x) := fun x => by
    refine smooth_of_eventually_rightTranslate_eq ?_
    filter_upwards [IsOpen.mem_nhds (fSmooth_ee.rt (tw du (aI iw (x * M.pr y)))) (rightTranslate_one₃ _),
      IsOpen.mem_nhds (fSmooth_ee.rt (tw du (aI iw x))) (rightTranslate_one₃ _)] with j a b
    ext1 g
    exact congrArg₂ (· - ·) (congrFun a g) (congrFun b g)
  refine ⟨T.card, fun l => mono v (T.equivFin.symm l).1, fun l => flatExtension iw M du 0 fun x g =>
    (if d (M.pr x) g = (T.equivFin.symm l).1 then (1 : ℂ) else 0) • rt y (f 0) x g, fun l => ⟨mono_laurent _,
      flatSec_fext iw M (vSec_smul_of_equivariant_smooth M (vSec_rt_of_vSec M (h.1 0) y)
        (fun x g => if d x g = (T.equivFin.symm l).1 then (1 : ℂ) else 0) (fun x ξ hξ =>
        smul_mem_Pi (w := 0) hξ ((ds' x).comp fun e => if e = (T.equivFin.symm l).1 then (1 : ℂ) else 0)
        (fun l p g hp => by simp [dQ x l p g hp]) (by simp)) (fun a b x g => by rw [dP])
        (ds.comp fun e g => if e g = (T.equivFin.symm l).1 then (1 : ℂ) else 0))⟩, fun z => ?_⟩
  ext1 x; ext1 g
  simp only [Finset.sum_apply, Pi.smul_apply, flatExtension, sub_zero]
  rw [← split_sum T (dT _ g), rightTranslate_apply₂, rightTranslate_apply₂, congrFun (congrFun (congrFun (flatSec_eq iw M h 0) z) _) g]
  simp [d, flatExtension]
theorem signedDualTwist_mul₂ (du : Bool) (a a' : GL (Fin n) (Fv F v)) : signedDualTwist du (a * a') = signedDualTwist du a * tw du a' := by
  cases du <;> simp [signedDualTwist, tw, starGL_mul, mul_assoc]
theorem functional_rt_twd_uniT_mul {Λ : 𝔣.Lam} (h : 𝔣.Jac ψ Λ) (du) {z ξ} (hξ : ξ ∈ 𝔣.InducedFamilySpace z) {u} (hu : UniT u) (a) :
    Λ z (rt (signedDualTwist du (u * a)) ξ) = (ψ (supA u.val) : ℂ) * Λ z (rt (signedDualTwist du a) ξ) := by
  cases du
  · exact (rightTranslate_mul₂ u a ξ) ▸ (h.1 z).1 u hu _ (𝔣.isRightInvariantSpace_inducedFamilySpace z a _ hξ)
  · have e : signedDualTwist true (u * a) = (dSign n _ * starGL u * (dSign n _)⁻¹) * signedDualTwist true a := by
      simp [signedDualTwist, starGL_mul, mul_assoc]
    have hu' : UniT (dSign n _ * starGL u * (dSign n _)⁻¹) := hu.star.conj_diagonalGL _
    rw [e, rightTranslate_mul₂, (h.1 z).1 _ hu' _ (𝔣.isRightInvariantSpace_inducedFamilySpace z _ _ hξ), superdiagonalSum_signDiagonal_conj, superdiagonalSum_starGL hu, neg_neg]
theorem isSec_wh_of_vSec (Λ : 𝔣.Lam) {du z f} (hf : IsInducedSection M 𝔣 du z f) : IsSec M ⊤ 0 (wh M 𝔣 Λ du z f) := by
  refine ⟨fun _ => trivial, fun x => ?_, fun a b x => ?_, open_of_nhds M _ ?_⟩
  · ext g; simp [wh, hf.2.1, rightTranslate_neg]
  · ext g; simp [wh, hf.2.2.1, rightTranslate_smul, rightTranslate_rightTranslate, signedDualTwist_mul₂]
  · filter_upwards [ev_f M hf.2.2.2] with k a x
    ext g; simp [wh, a x]
include iw in
theorem stFlat (𝔣 : Fam n v) : StFlat M 𝔣 := by
  refine ⟨fun z₀ ξ h => ⟨_, flat_ext h (one_mem _), by ext1 g; simp⟩,
    fun ξ h => ⟨flat_line h, flat_open h, flat_tr h⟩, fun du z f => mem_sectionSpace,
    fun du z₀ f h => ⟨vSec_rt_of_vSec M h, _, flatSec_fext iw M h, fext_apply_basePoint iw M _ _ _⟩,
    fun du f f' z₀ h h' e => by rw [flatSec_eq iw M h z₀, flatSec_eq iw M h' z₀, e],
    fun du f h => ⟨flatSec_open iw M h, flatSec_tr iw M h⟩,
    fun Λ hΛ => ⟨fun du z f h => ⟨isSec_wh_of_vSec M Λ h, fun x u a hu => functional_rt_twd_uniT_mul hΛ du (h.1 x) hu a⟩,
      fun du f h x a => ?_⟩⟩
  obtain ⟨a', b, x', hx, rfl⟩ := metaplectic_iwasawa_decomposition iw M x
  have := (LocalFactorsTheory.Laurent.const (M.γψ a'.val.det * (‖a'.val.det‖ : ℂ) ^ (((n : ℂ) + 1) / 2))).mul
    (hΛ.2.1 _ (h.2 x' hx) (a * tw du a'))
  simpa [(h.1 _).2.2.1, rightTranslate_smul, rightTranslate_rightTranslate] using this
end LA
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
namespace LA
def θ (Φ : SchwartzBruhatSpace n v) (x : M.G) : ℂ := starRingEnd ℂ ((M.ω x Φ).1 0)
theorem theta_central_mul (Φ x) : θ M Φ (M.zz * x) = -θ M Φ x := by simp [θ, M.weilRep_central_eq_neg]
theorem θ_P (Φ a b x) : θ M Φ (M.mt a * M.nt b * x) =
    M.γψ a.val.det * ((‖a.val.det‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * θ M Φ x := by
  rw [θ, ω_mul, weilRepresentation_levi_unipotent_apply, ← half_cast, Complex.inv_eq_conj (M.γψ_norm _ (det_ne a))]
  simp [θ, -one_div]
theorem θ_s (Φ x) {k} (h : M.ω (M.s k) Φ = Φ) : θ M Φ (x * M.s k) = θ M Φ x := by
  rw [θ, ω_mul, h, θ]
theorem θ_one : θ M (oS n v) 1 = 1 := by simp [θ, oS_apply_zero]
section cell
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] (du : Bool) (s : ℂ) (ξ : GL (Fin n) (Fv F v) → Y)
  (S : Set (Sp n (Fv F v))) (J : Subgroup (GL (Fin n) (Fv F v)))
theorem cpow_det_mul (a a' : GL (Fin n) (Fv F v)) : ((‖(a * a').val.det‖ : ℝ) : ℂ) ^ s =
    ((‖a.val.det‖ : ℝ) : ℂ) ^ s * ((‖a'.val.det‖ : ℝ) : ℂ) ^ s := by
  rw [Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
theorem exists_cell (hJ : ∀ a ∈ J, ‖a.val.det‖ = 1 ∧ rt (tw du a) ξ = ξ)
    (wd : ∀ κ ∈ S, ∀ κ' ∈ S, ∀ a b, κ' = mS a * nS b * κ → a ∈ J) :
    ∃ C : Sp n (Fv F v) → GL (Fin n) (Fv F v) → Y,
      (∀ a b, ∀ κ ∈ S, C (mS a * nS b * κ) = ((‖a.val.det‖ : ℝ) : ℂ) ^ s • rt (tw du a) ξ) ∧
      ∀ g, (¬ ∃ a b, ∃ κ ∈ S, g = mS a * nS b * κ) → C g = 0 := by
  classical
  refine ⟨fun g => if h : ∃ a b, ∃ κ ∈ S, g = mS a * nS b * κ then
    ((‖h.choose.val.det‖ : ℝ) : ℂ) ^ s • rt (tw du h.choose) ξ else 0, fun a b κ hκ => ?_,
    fun g hg => dif_neg hg⟩
  have h : ∃ a' b', ∃ κ' ∈ S, mS a * nS b * κ = mS a' * nS b' * κ' := ⟨a, b, κ, hκ, rfl⟩
  beta_reduce
  rw [dif_pos h]
  obtain ⟨b', κ', hκ', e⟩ := h.choose_spec
  generalize h.choose = a' at e
  obtain ⟨c, hc⟩ := P_rel e
  obtain ⟨h1, h2⟩ := hJ _ (wd κ hκ κ' hκ' _ c hc)
  have e2 : a = a' * (a'⁻¹ * a) := by simp
  conv_rhs => rw [e2, cpow_det_mul, h1, tw_mul, rightTranslate_mul₂, h2]
  simp
theorem exists_sec (hJ : ∀ a ∈ J, ‖a.val.det‖ = 1 ∧ rt (tw du a) ξ = ξ)
    (wd : ∀ κ ∈ S, ∀ κ' ∈ S, ∀ a b, κ' = mS a * nS b * κ → a ∈ J) (N : Subgroup (Sp n (Fv F v)))
    (sm : ∀ κ ∈ S, ∀ j ∈ N, ∃ a ∈ J, ∃ b, ∃ κ' ∈ S, κ * j = mS a * nS b * κ') (Φ : SchwartzBruhatSpace n v) :
    ∃ f : M.G → GL (Fin n) (Fv F v) → Y, (∀ x, f (M.zz * x) = -f x) ∧
      (∀ a b x, f (M.mt a * M.nt b * x) =
        (M.γψ a.val.det * (‖a.val.det‖ : ℂ) ^ (s + (n + 1) / 2)) • rt (tw du a) (f x)) ∧
      (∀ k : M.K', k.1 ∈ N → M.ω (M.s k) Φ = Φ → ∀ x, f (x * M.s k) = f x) ∧
      (∀ x, M.pr x ∈ S → f x = θ M Φ x • ξ) ∧
      (∀ x, f x ≠ 0 → ∃ a b, ∃ κ ∈ S, M.pr x = mS a * nS b * κ) ∧
      ∀ P : Submodule ℂ (GL (Fin n) (Fv F v) → Y), IsRightInvariantSpace P → ξ ∈ P → ∀ x, f x ∈ P := by
  obtain ⟨C, h1, h0⟩ := exists_cell du (s + n / 2) ξ S J hJ wd
  have hP : ∀ a b g, C (mS a * nS b * g) = ((‖a.val.det‖ : ℝ) : ℂ) ^ (s + n / 2) • rt (tw du a) (C g) := by
    intro a b g
    by_cases h : ∃ a b, ∃ κ ∈ S, g = mS a * nS b * κ
    · obtain ⟨a', b', κ, hκ, rfl⟩ := h
      obtain ⟨c, hc⟩ := P_mul a a' b b'
      rw [← mul_assoc, hc, h1 _ _ _ hκ, h1 _ _ _ hκ, rightTranslate_smul, smul_smul, cpow_det_mul, tw_mul, rightTranslate_mul₂]
    · rw [h0 g h, h0, rightTranslate_zero, smul_zero]
      rintro ⟨a', b', κ, hκ, e⟩
      obtain ⟨c, hc⟩ := P_rel e.symm
      exact h ⟨_, _, κ, hκ, hc⟩
  have hS : ∀ κ ∈ S, C κ = ξ := fun κ hκ => by simpa using h1 1 0 κ hκ
  have hN : ∀ j ∈ N, ∀ g, (∃ a b, ∃ κ ∈ S, g = mS a * nS b * κ) →
      (∃ a b, ∃ κ ∈ S, g * j = mS a * nS b * κ) ∧ C (g * j) = C g := by
    rintro j hj _ ⟨a, b, κ, hκ, rfl⟩
    obtain ⟨a', ha', b', κ', hκ', e⟩ := sm κ hκ j hj
    obtain ⟨c, hc⟩ := P_mul a a' b b'
    refine ⟨⟨_, c, κ', hκ', by rw [← hc, mul_assoc, e, ← mul_assoc]⟩, ?_⟩
    rw [mul_assoc, hP, hP a b κ, e, h1 _ _ _ hκ', (hJ _ ha').1, (hJ _ ha').2, hS κ hκ]
    simp
  refine ⟨fun x => θ M Φ x • C (M.pr x), fun x => by simp [theta_central_mul, M.metaplectic_pr_zz_eq_one], fun a b x => ?_,
    fun k hk hΦ x => ?_, fun x hx => by simp only [hS _ hx], fun x hx => ?_, fun P hP' hξ x => ?_⟩
  · have e : s + (n + 1) / 2 = 1 / 2 + (s + n / 2) := by ring
    simp only [pr_mt_mul_nt_mul, hP, θ_P, rightTranslate_smul, smul_smul]
    rw [e, Complex.cpow_add (1 / 2) _ (ofReal_norm_det_ne_zero a)]
    congr 1; ring
  · simp only [θ_s M Φ x hΦ, map_mul, M.projSection]
    congr 1
    by_cases h : ∃ a b, ∃ κ ∈ S, M.pr x = mS a * nS b * κ
    · exact (hN _ hk _ h).2
    · rw [h0 _ h, h0]
      intro h'
      exact h (by simpa using (hN _ (inv_mem hk) _ h').1)
  · by_contra h
    exact hx (by simp [h0 _ h])
  · refine P.smul_mem _ ?_
    by_cases h : ∃ a b, ∃ κ ∈ S, M.pr x = mS a * nS b * κ
    · obtain ⟨a, b, κ, hκ, e⟩ := h
      rw [e, h1 _ _ _ hκ]; exact P.smul_mem _ (hP' _ _ hξ)
    · rw [h0 _ h]; exact P.zero_mem
theorem exists_section_supported_on_congruence_cell (m : ℕ) (hξ : ∀ a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt a ξ = ξ) :
    ∃ f : M.G → GL (Fin n) (Fv F v) → Y, (∀ x, f (M.zz * x) = -f x) ∧
      (∀ a b x, f (M.mt a * M.nt b * x) =
        (M.γψ a.val.det * (‖a.val.det‖ : ℂ) ^ (s + (n + 1) / 2)) • rt (tw du a) (f x)) ∧
      (∀ k : M.K', k.1 ∈ Kvc n v m → M.ω (M.s k) (oS n v) = oS n v → ∀ x, f (x * M.s k) = f x) ∧
      IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x} ∧ f 1 = ξ ∧
      (∀ x, f x ≠ 0 → ∃ a b, ∃ κ ∈ Kvc n v m, M.pr x = mS a * nS b * κ) ∧
      ∀ P : Submodule ℂ (GL (Fin n) (Fv F v) → Y), IsRightInvariantSpace P → ξ ∈ P → ∀ x, f x ∈ P := by
  obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := exists_sec M du s ξ (Kvc n v m) (PrincipalCongruenceSubgroupGL v _ m)
    (fun a ha => ⟨norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ m ha), hξ _ (tw_c du ha)⟩)
    (fun κ hκ κ' hκ' a b e => by
      simpa using levi_relativeCochain (a := a) (a' := 1) (b := b) (b' := 0) hκ hκ' (by simpa using e.symm))
    (Kvc n v m) (fun κ hκ j hj => ⟨1, one_mem _, 0, κ * j, mul_mem hκ hj, by simp⟩) (oS n v)
  refine ⟨f, h1, h2, h3, open_of_nhds M _ ?_, ?_, h5, h6⟩
  · filter_upwards [ev_K M ((Kvc_open m).mem_nhds (one_mem _)), ev_ω M (oS n v)] with k a b
    exact h3 k a b
  · rw [h4 1 (by simp), θ_one, one_smul]
theorem exists_secSph (h : OddUnram v ψ) (hξ : ∀ a ∈ IntegralGLSubgroup v (Fin n), rt a ξ = ξ) :
    ∃ f : M.G → GL (Fin n) (Fv F v) → Y, (∀ x, f (M.zz * x) = -f x) ∧
      (∀ a b x, f (M.mt a * M.nt b * x) =
        (M.γψ a.val.det * (‖a.val.det‖ : ℂ) ^ (s + (n + 1) / 2)) • rt (tw du a) (f x)) ∧
      (∀ x k, f (x * M.s k) = f x) ∧ IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x} ∧ f 1 = ξ ∧
      ∀ P : Submodule ℂ (GL (Fin n) (Fv F v) → Y), IsRightInvariantSpace P → ξ ∈ P → ∀ x, f x ∈ P := by
  obtain ⟨f, h1, h2, h3, h4, h5, -, h6⟩ := exists_section_supported_on_congruence_cell M du s ξ 0 (by rwa [principalCongruenceSubgroupGL_zero])
  obtain ⟨e, -, -, hs⟩ := M.good h
  exact ⟨f, h1, h2, fun x k => h3 k (by rw [Kvc_zero, ← e]; exact k.2) (hs k _ oS_val_eq_oneO) x, h4, h5, h6⟩
end cell
theorem metaplectic_iwasawa_decomposition_splitting (iw : SymplecticIwasawaDecomposition n v) (h : OddUnram v ψ) (x : M.G) :
    ∃ a b k, x = M.mt a * M.nt b * (1 * M.s k) ∨ x = M.zz * (M.mt a * M.nt b * (1 * M.s k)) := by
  obtain ⟨a, b, k, hk, e⟩ := iw (M.pr x)
  refine ⟨a, b, ⟨k, (M.good h).1 ▸ hk⟩, M.eq_or_eq_central_mul_of_proj_eq ?_⟩
  rw [pr_mt_mul_nt_mul, one_mul, M.projSection, e]
theorem stSph1 (iw : SymplecticIwasawaDecomposition n v) (h : OddUnram v ψ) (s : ℂ) (W : GL (Fin n) (Fv F v) → ℂ)
    (hW : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) :
    ∃! f, IsSec M ⊤ s f ∧ f 1 = W ∧ ∀ x k, f (x * M.s k) = f x := by
  obtain ⟨f, h1, h2, h3, h4, h5, -⟩ := exists_secSph M false s W h hW
  refine ⟨f, ⟨⟨fun _ => trivial, h1, h2, h4⟩, h5, h3⟩, fun f' ⟨⟨_, a1, a2, _⟩, a5, a3⟩ => ?_⟩
  ext1 x
  obtain ⟨a, b, k, rfl | rfl⟩ := metaplectic_iwasawa_decomposition_splitting M iw h x
  · rw [a2, h2, a3, h3, a5, h5]; rfl
  · rw [a1, h1, a2, h2, a3, h3, a5, h5]; rfl
end LA
end SymplecticTransfer
end
end
