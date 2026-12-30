import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.MapToFibre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.PullbackReduction

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} (U : Up X)
abbrev nK : Subgroup U.E := (X.M.π.comp U.A.N.π).toMonoidHom.ker
theorem nn_d (e : nK U) : ∃ y e', e.1 = U.A.N.j y * e' ∧ U.A.N.π e' = U.A.N.π e ∧ U.A.f e' = U.A.N.π e' ∧ ∀ t, KernelConj U.A.N e' ((FilledGroupOfAddedCusp U.A X.hy).c t) = (FilledGroupOfAddedCusp U.A X.hy).c t := by
  obtain ⟨e', ⟨a, b⟩, c⟩ := exists_mem_subgroupD_proj_eq U.A (U.A.N.π e)
  obtain ⟨q, hq⟩ := (U.A.N.ex (e * e'⁻¹)).1 (by rw [map_mul, map_inv, c, mul_inv_cancel])
  refine ⟨q, e', (eq_mul_inv_iff_mul_eq.1 hq).symm, c, a, fun t => (b t).trans ?_⟩
  rw [c, MonoidHom.id_apply, show X.M.π (U.A.N.π e) = 1 from e.2, map_one, Units.val_one, one_mul]; rfl
theorem nn_ex : ∃ γ η : nK U →* X.F, (∀ e, X.M.j (γ e) = U.A.N.π e) ∧ (∀ e, X.M.j (η e) = U.A.f e) ∧
    ∀ e : nK U, (FilledGroupOfAddedCusp U.A X.hy).MovesKernelCusps (KernelConj U.A.N e).toMonoidHom 1 fun w => η e * w * (γ e)⁻¹ := by
  obtain ⟨γ, h1, -⟩ := exists_continuousMonoidHom_ker_to_fibre X U.A.N.π
  obtain ⟨η, h2, -⟩ := exists_continuousMonoidHom_ker_to_fibre X U.A.f
  refine ⟨γ.toMonoidHom, η.toMonoidHom.comp (Subgroup.inclusion fun e h => (U.A.base e).trans h), h1, fun e => h2 _, fun e => ⟨continuous_kernelConj_apply _ continuous_const continuous_id, fun q => ?_⟩⟩
  obtain ⟨y, e', a, b, c, d⟩ := nn_d U e
  refine ⟨y * KernelConj U.A.N e' q, X.M.inj ?_, ?_⟩
  · change X.M.j (U.A.φ _) = X.M.j (η _ * U.A.φ q * (γ e)⁻¹)
    simp only [map_mul, map_inv, h1, h2, phi_kernelConj_eq_kernelConj_phi U.A, j_kernelConj]
    change _ = U.A.f e * _ * _
    rw [← b, a, map_mul, U.A.fj, c]; group
  · change KernelConj U.A.N e _ = _
    rw [a, map_mul (KernelConj U.A.N), kernelConj_j_eq_conj, MulAut.mul_apply, map_mul (KernelConj U.A.N e'), map_mul (KernelConj U.A.N e'), map_inv, d, MulAut.conj_apply]; group
theorem index_map_comp_subtype_ne_zero {G F : Type} [Group G] [Group F] (γ : G →* F) (A : Subgroup G) (h : (A.map γ).index ≠ 0) (H : Subgroup A) (h' : H.index ≠ 0) : (H.map (γ.comp A.subtype)).index ≠ 0 := by
  rw [Subgroup.index_map, MonoidHom.range_comp, Subgroup.range_subtype]
  exact mul_ne_zero (fun c => h' (Nat.eq_zero_of_zero_dvd (c ▸ Subgroup.index_dvd_of_le le_sup_left))) h
theorem nn_core (iz : IZ) (vp : SurfaceGroupAffineActions) {G : Type} [Group G] (γ η : G →* X.F) {j k : ℕ} (R : Setoid (Fin j → X.F)) (W) (T : AddSubgroup (LocallyConstant (Fin j → X.F) (ZMod (p ^ k))))
    {m : TestFunctionFunctional p (Fin j → X.F)} (hm : IsPadicMeasure₂ m) (kp : ∀ e s t, R s t → R ((fun w => η e * w * (γ e)⁻¹) ∘ s) ((fun w => η e * w * (γ e)⁻¹) ∘ t))
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] (τ : Z × (Fin j → X.F) → Fin j → X.F) (t1 : Continuous τ) (t2 : ∀ s t, R s t ↔ ∃ z, τ (z, s) = t) (sw : IsClopenSaturated R W)
    (inf : ∀ t ∈ W, ∀ H : Subgroup G, (∀ e ∈ H, R ((fun w => η e * w * (γ e)⁻¹) ∘ t) t) → H.index = 0) (ind : ∀ φ ∈ T, ∀ C (h : IsClopenSaturated R C), φ.indicator h.1 ∈ T)
    (inv : ∀ φ ∈ T, ∀ ψ e, IsScaledPullback 1 ((fun w => η e * w * (γ e)⁻¹) ∘ ·) φ ψ → m k φ = m k ψ) : ∀ φ ∈ T, (∀ t ∉ W, φ t = 0) → m k φ = 0 := by
  let _ : MulAction G X.F := 
    { smul e w := η e * w * (γ e)⁻¹
      mul_smul a b w := show η _ * _ * _ = η a * (η b * w * (γ b)⁻¹) * (γ a)⁻¹ by simp [mul_assoc]
      one_smul w := show η 1 * w * (γ 1)⁻¹ = w by simp }
  refine iz p G _ R W k T (m k) ⟨vp p g n X.F X.M.S G j fun e => ⟨η e * (γ e)⁻¹, MulAut.conj (γ e), continuous_mulAut_conj₂ _, fun w => show η e * w * (γ e)⁻¹ = _ by simp [mul_assoc]⟩,
    fun e => continuous_comp_left_tuple (fun w => η e * w * (γ e)⁻¹) (by fun_prop), kp, fun s t r => ?_, sw, inf⟩ (fun φ _ ψ _ => hm.1 k φ ψ) ind fun φ a ψ _ e b => inv φ a ψ e fun t => (b t).trans (by rw [map_one, one_mul]; rfl)
  obtain ⟨D, a, b, d⟩ := SE_holds Z _ R τ {s} {t} t1 t2 isClosed_singleton isClosed_singleton (by rintro _ rfl _ rfl; exact r)
  exact ⟨D, a, b rfl, Set.disjoint_singleton_left.1 d⟩
theorem nn_mass {P F : Type} [Group P] [TopologicalSpace P] [Group F] [TopologicalSpace F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A) (l : ℕ) (x : P) (hl : x ∈ Λ.H (l + 2)) : M0 (Λ.pr (l + 2) x) := by
  obtain ⟨b, hb⟩ := Mz_exists_total_mass (Λ.ms _ _ hl)
  have : b * ((l + 2).factorial : ℤ_[p]) = 0 := padicInt_eq_zero_of_toZModPow _ fun k => by
    rw [map_mul, map_natCast, ← hb]
    exact Λ.lie l _ hl k (fun _ => 1) _ (IsLocallyConstant.const _) fun t => by simp
  exact ⟨Λ.ms _ _ hl, fun k r => by rw [hb, (mul_eq_zero.1 this).resolve_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), map_zero, zero_mul]⟩
theorem geometricPart_condition_conj {x : U.P} (h : U.CentralizerMovesPointFiniteIndex x) (f : U.P) : U.CentralizerMovesPointFiniteIndex (f * x * f⁻¹) := h.imp fun _ h => ⟨h.1, fun y a => (h.2 y a).elim fun e b =>
  ⟨U.A.N.j f * e * (U.A.N.j f)⁻¹, by simp [Mx_proj_comp_j, b.1], by rw [map_mul, map_mul, map_inv]; exact b.2.conj _⟩⟩
theorem kernelConj_eq_of_commute {e : U.E} {x : U.P} (h : Commute e (U.A.N.j x)) : KernelConj U.A.N e x = x := U.A.N.inj (by rw [j_kernelConj, h.eq, mul_inv_cancel_right])
theorem n2_of (iz : IZ) (vp : SurfaceGroupAffineActions) (cc : SurfaceGroupCuspidalElements) : N2 := by
  intro p _ g n X U Λ x ⟨H, h1, h2⟩ hx
  obtain ⟨γ, η, g1, g2, g3⟩ := nn_ex U
  let G := (Subgroup.centralizer {U.A.N.j x}).subgroupOf (nK U)
  have hG : (G.map γ).index ≠ 0 := fun c => h1 (Nat.eq_zero_of_zero_dvd (c ▸ Subgroup.index_dvd_of_le fun y a => (h2 y a).elim fun e b =>
    ⟨⟨e, (congrArg X.M.π b.1).trans (Mx_proj_comp_j _ y)⟩, Subgroup.mem_centralizer_singleton_iff.2 b.2, X.M.inj ((g1 _).trans b.1)⟩))
  obtain ⟨w, hw⟩ : ∃ w, ∀ u (L : Subgroup G), L.index ≠ 0 → (∀ e ∈ L, η e * u * (γ e)⁻¹ = u) → u = w := by
    by_contra! c
    obtain ⟨u, L, a, b, -⟩ := c 1
    obtain ⟨u', L', a', b', d⟩ := c u
    refine d (inv_mul_eq_one.1 ((cc p g n X.F X.M.S X.hy).2.2.2 _ _ (index_map_comp_subtype_ne_zero γ G hG _ (Subgroup.index_inf_ne_zero a a')) ?_))
    rintro _ ⟨e, ⟨i, i'⟩, rfl⟩
    refine mul_inv_eq_iff_eq_mul.1 (show γ e * _ * (γ e)⁻¹ = _ from ?_)
    conv_rhs => rw [← b e i, ← b' e i']
    group
  have key : ∀ j, x ∈ Λ.H j → ∀ k φ, Λ.pr j x k φ = Λ.pr j x k (.const _ (φ fun _ => w)) := fun j h k φ => by
    rw [← sub_eq_zero, ← Mz_map_sub (Λ.ms _ _ h)]
    exact nn_core iz vp (γ.comp G.subtype) (η.comp G.subtype) ⊥ {t | φ t ≠ φ fun _ => w} ⊤ (Λ.ms _ _ h) (by rintro e s _ rfl; rfl) (Z := Unit) Prod.snd continuous_snd (by simp)
      ⟨(φ.2.isClopen_fiber _).compl, by rintro s _ rfl; exact id⟩ (fun t a L b => by_contra fun c => a (congrArg φ (funext fun i => hw _ L c fun e d => congrFun (b e d) i)))
      (fun _ _ _ _ => trivial) (fun φ _ ψ e b => by
        have := (Λ.en _ _ _ (g3 e.1) _ _ h).2 k φ ψ (by rwa [one_pow])
        erw [kernelConj_eq_of_commute U (Subgroup.mem_centralizer_singleton_iff.1 e.2)] at this; exact this) _ trivial fun t a => sub_eq_zero.2 (not_not.1 a)
  have x1 : x ∈ Λ.H 1 := Λ.one.ge hx
  obtain ⟨a, ha⟩ := Mz_exists_total_mass (Λ.ms _ _ x1)
  by_cases a0 : a = 0
  · refine .inl (Λ.sep x fun j => Λ.anti _ (Λ.anti _ ?_))
    induction j with
    | zero => exact (Λ.ker _ _ x1).2 fun k φ => by rw [key _ x1, ha, a0, map_zero, zero_mul]
    | succ j ih => exact (Λ.ker _ _ ih).2 fun k φ => by rw [key _ ih, (nn_mass Λ j x ih).2]
  obtain ⟨q, hq⟩ := U.A.onto w⁻¹
  have c1 := k2_c1 Λ a
  have c2 := (Λ.no 1).conj_mem _ x1 q
  refine .inr ⟨q, ofAdd a, a0, (Λ.ker _ _ (mul_mem c2 (inv_mem c1))).2 fun k φ => ?_⟩
  obtain ⟨ψ, h⟩ := exists_Tv_of_continuous 1 (U.A.φ q • · : (Fin 1 → X.F) → _) (by fun_prop) φ
  rw [Λ.mul _ _ _ _ c2 _ (inv_mem c1), filtration_pr_inv₂ Λ _ _ _ _ c1, Λ.pt, filtration_pr_conj₂ Λ _ k φ ψ _ _ x1 h, key _ x1, ha, h, hq]
  simp [show w⁻¹ • (fun _ => w) = (1 : Fin 1 → X.F) from funext fun _ => inv_mul_cancel w]
def nG (x : U.P) (c : Multiplicative ℤ_[p] →ₜ* U.P) : Subgroup (nK U) where
  carrier := {e | (∀ t, KernelConj U.A.N e (c t) = c t) ∧ ∃ κ, U.A.φ κ = 1 ∧ KernelConj U.A.N e x = κ * x * κ⁻¹}
  one_mem' := ⟨by simp, 1, by simp⟩
  mul_mem' := by
    rintro a b ⟨h, κ, u, v⟩ ⟨h', κ', u', v'⟩
    refine ⟨fun t => by rw [Subgroup.coe_mul, map_mul, MulAut.mul_apply, h', h], KernelConj U.A.N a κ' * κ, by rw [map_mul, phi_kernelConj_eq_kernelConj_phi, u, u']; simp, ?_⟩
    rw [Subgroup.coe_mul, map_mul, MulAut.mul_apply, v', map_mul, map_mul, map_inv, v]; group
  inv_mem' := by
    rintro a ⟨h, κ, u, v⟩
    simp only [Set.mem_ofPred_eq, Subgroup.coe_inv, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq]
    refine ⟨fun t => (h t).symm, KernelConj U.A.N a⁻¹ κ⁻¹, by rw [phi_kernelConj_eq_kernelConj_phi, map_inv U.A.φ, u]; simp, ?_⟩
    rw [map_mul, map_mul, v]; simp [mul_assoc]
theorem nn_inv (Λ : KernelMeasureFiltration (FilledGroupOfAddedCusp U.A X.hy)) {x c} (e : nG U x c) (s) {j} (h : x * (c s)⁻¹ ∈ Λ.H j) {τ} (en : (FilledGroupOfAddedCusp U.A X.hy).MovesKernelCusps (KernelConj U.A.N e.1).toMonoidHom 1 τ) {k} (φ ψ) (hT : IsScaledPullback 1 (τ ∘ ·) φ ψ)
    (z : ∀ κ, U.A.φ κ = 1 → κ * c s * κ⁻¹ * (c s)⁻¹ ∈ Λ.H j → Λ.pr j (κ * c s * κ⁻¹ * (c s)⁻¹) k φ = 0) : Λ.pr j (x * (c s)⁻¹) k φ = Λ.pr j (x * (c s)⁻¹) k ψ := by
  obtain ⟨a, κ, u, v⟩ := e.2
  obtain ⟨s1, s2⟩ := Λ.en _ _ _ en _ _ h
  have e4 : (KernelConj U.A.N e.1).toMonoidHom (x * (c s)⁻¹) = κ * (x * (c s)⁻¹) * κ⁻¹ * (κ * c s * κ⁻¹ * (c s)⁻¹) := by
    change KernelConj U.A.N e.1 _ = _
    rw [map_mul, map_inv, a, v]; group
  have t3 := (Λ.no _).conj_mem _ h κ
  rw [e4] at s1 s2
  have k1 := (Subgroup.mul_mem_cancel_left _ t3).1 s1
  rw [← s2 k φ ψ (by rwa [one_pow]), Λ.mul _ _ _ _ t3 _ k1, z κ u k1, add_zero, filtration_pr_conj₂ Λ _ k φ φ _ _ h fun t => by erw [u]; simp]
theorem nn_lim (Λ : KernelMeasureFiltration (FilledGroupOfAddedCusp U.A X.hy)) (d : U.P) (i : ℕ) (st : ∀ j x, U.CentralizerMovesPointFiniteIndex x → x * d⁻¹ ∈ Λ.H (j + i) → ∃ f ∈ (FilledGroupOfAddedCusp U.A X.hy).N, f * x * f⁻¹ * d⁻¹ ∈ Λ.H (j + 1 + i)) (x) (h : U.CentralizerMovesPointFiniteIndex x)
    (h0 : x * d⁻¹ ∈ Λ.H i) : ∃ q, U.A.φ q = 1 ∧ x = q * d * q⁻¹ := by
  refine k2_lim Λ x d fun j => Exists.imp (fun f (a : f ∈ (FilledGroupOfAddedCusp U.A X.hy).N ∧ f * x * f⁻¹ * d⁻¹ ∈ Λ.H (j + i)) => ⟨a.1, filtration_antitone₂ Λ (Nat.le_add_right j i) a.2⟩) ?_
  induction j with
  | zero => exact ⟨1, one_mem _, by simpa using h0⟩
  | succ j ih =>
    obtain ⟨f, a, b⟩ := ih
    obtain ⟨f', a', b'⟩ := st j _ (geometricPart_condition_conj U h f) b
    exact ⟨f' * f, mul_mem a' a, by simpa [mul_assoc] using b'⟩
end ProPGrothendieck.MarkedExtensions₂
