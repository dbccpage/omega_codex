import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.RationalCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.WeilPairing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.SimplePoles
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc TwoAux
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {F : Model 𝔈 K} {𝒱 : Weight N} {x : Pt K} {χ : Kˣ →ₜ* ℂ_[p]ˣ} {s : Bool} {Φ Φ' : GL (Fin N) K → 𝒱.End K ℂ_[p]}
  {f : GG K N → ℂ_[p]}

theorem pos_flat : Pos F (flat 𝒱) x ↔ Pos F 𝒱 x := ⟨fun h s => ⟨(h s).1, (h s).2⟩, fun h s => ⟨(h s).1, (h s).2⟩⟩

namespace TwoAux
variable (𝒱) in
abbrev V : GL (Fin N) K →* 𝒱.End K ℂ_[p] := 𝒱.loc (1 : Kˣ →ₜ* ℂ_[p]ˣ)

theorem tM_smul_of_isCc (hχ : F.PosOn s 𝒱 χ) {A : GL (Fin N) K → ℂ_[p]} (h : IsCc A) (c : ℂ_[p]) (u v) :
    F.tM s 𝒱 χ (c • A) u v = c • F.tM s 𝒱 χ A u v := DFunLike.ext _ _ fun a => congrFun₃ (hχ.t_smul h c) a u v

theorem exists_shift (hχ : F.PosOn s 𝒱 χ) (z : GL (Fin N) K) :
    ∃ L : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] M p (F.Idx N), ∀ Φ, IsCc Φ → L (coef 𝒱 Φ) = tf F 𝒱 s χ fun k => Φ (z * k) := by
  let S := cc (GL (Fin N) K) (𝒱.End K ℂ_[p]) ℂ_[p]
  have ok (Φ : S) (u v) : IsCc fun k => Φ.1 (z * k) v u := by simpa only [mul_one] using cc_map (LocalModelProperties.isCc_translate Φ.2 z 1) (· v u) rfl
  let c : S →ₗ[ℂ_[p]] GL (Fin N) K → ℂ_[p] := ⟨⟨fun Φ => coef 𝒱 Φ.1, fun a b => by ext; simp [coef, add_mul]⟩, fun a b => by ext; simp [coef]⟩
  let t (u v) : S →ₗ[ℂ_[p]] M p (F.Idx N) := ⟨⟨fun Φ => F.tM s 𝒱 χ (fun k => Φ.1 (z * k) v u) u v,
    fun A B => DFunLike.ext _ _ fun a => congrFun₃ (hχ.t_add (ok A u v) (ok B u v)) a u v⟩, fun c A => tM_smul_of_isCc hχ (ok A u v) c u v⟩
  obtain ⟨r, hr⟩ := c.exists_leftInverse_of_injective (LinearMap.ker_eq_bot_of_injective fun a b e => Subtype.ext (coef_injective 𝒱 a.2.1 b.2.1 e))
  refine ⟨(∑ u, ∑ v, t u v) ∘ₗ r, fun Φ h => ?_⟩
  rw [LinearMap.comp_apply, show r (coef 𝒱 Φ) = ⟨Φ, h⟩ from LinearMap.congr_fun hr ⟨Φ, h⟩]
  simp only [LinearMap.sum_apply]; rfl

theorem tf_sum_smul_eq_sum_tM (hχ : F.PosOn s 𝒱 χ) {I : Type} {T : Finset I} {A : I → GL (Fin N) K → ℂ_[p]} (h : ∀ r ∈ T, IsCc (A r))
    (C : I → 𝒱.End K ℂ_[p]) : tf F 𝒱 s χ (fun k => ∑ r ∈ T, A r k • C r) = ∑ r ∈ T, ∑ v, ∑ u, C r v u • F.tM s 𝒱 χ (A r) u v := by
  rw [tf, Finset.sum_comm, Finset.sum_comm (s := T)]
  refine Finset.sum_congr rfl fun v _ => (Finset.sum_congr rfl fun u _ => ?_).trans Finset.sum_comm
  rw [← Finset.sum_congr rfl fun r hr => tM_smul_of_isCc hχ (h r hr) (C r v u) u v, ← hχ.tM_finset_sum T fun r hr => (cc _ _ ℂ_[p]).smul_mem (C r v u) (h r hr)]
  congr 1; ext k; simp [Matrix.sum_apply, mul_comm]

def move (Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]) (g h k : GL (Fin N) K) : 𝒱.End K ℂ_[p] := V 𝒱 g⁻¹ * Φ (g * k * h) * V 𝒱 h⁻¹

theorem cc_move (hΦ : IsCc Φ) (g h) : IsCc (move Φ g h) :=
  cc_map (LocalModelProperties.isCc_translate hΦ g h) (V 𝒱 g⁻¹ * · * V 𝒱 h⁻¹) (by simp)

theorem coef_move (g h k) : coef 𝒱 (move Φ g h) k = coef 𝒱 Φ (g * k * h) := by
  simp only [coef, move, mul_inv_rev, map_mul, mul_assoc]
  rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
end TwoAux

theorem exists_linearMap_boundaryVector (hχ : F.PosOn s 𝒱 χ) :
    ∃ L : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] M p (F.Idx N), ∀ Φ, IsCc Φ → L (coef 𝒱 Φ) = tf F 𝒱 s χ Φ := by
  simpa only [one_mul] using exists_shift hχ 1

theorem boundaryVector_eq_smul_pull (hχ : F.PosOn s 𝒱 χ) (hΦ : IsCc Φ) (hΦ' : IsCc Φ') (g h : GL (Fin N) K)
    (e : ∀ k, coef 𝒱 Φ' k = coef 𝒱 Φ (g * k * h)) :
    tf F 𝒱 s χ Φ' = (χ (g * h).det : ℂ_[p]) • F.pull g h (tf F 𝒱 s χ Φ) := by
  obtain rfl := coef_injective 𝒱 hΦ'.1 (cc_move hΦ g h).1 (funext fun k => (e k).trans (coef_move g h k).symm)
  obtain ⟨T, A, hA, -, rfl⟩ := exists_sum ℂ_[p] hΦ
  unfold move
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [tf_sum_smul_eq_sum_tM hχ fun r hr => LocalModelProperties.isCc_translate (hA r hr) g h, tf_sum_smul_eq_sum_tM hχ hA, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun C hC => DFunLike.ext _ _ fun a => ?_
  let ev : M p (F.Idx N) →ₗ[ℂ_[p]] ℂ_[p] := ⟨⟨(· a), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have l (g) : 𝒱.loc χ g = (χ g.det : ℂ_[p]) • V 𝒱 g := by simp [Weight.loc, Weight.twist]
  have : (V 𝒱 g⁻¹ * C * V 𝒱 h⁻¹ * F.t s 𝒱 χ (fun k => A C (g * k * h)) a).trace =
      (χ (g * h).det : ℂ_[p]) • (C * F.act g h (F.t s 𝒱 χ (A C)) a).trace := by
    rw [← hχ.act_t (hA C hC), l, l]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, mul_assoc, map_mul, Units.val_mul, mul_smul]
    rw [Matrix.trace_mul_comm, ← mul_assoc (V 𝒱 h⁻¹)]
    simp only [mul_assoc, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one, one_mul, mul_one]
  simp only [show ∀ m : M p (F.Idx N), m a = ev m from fun _ => rfl, map_sum, map_smul]
  refine Eq.trans rfl (this.trans ?_)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Model.act_t_apply]; rfl

theorem nt_coef_mul_eq_smul_dil_tmul (hx : Pos F 𝒱 x) : ∀ Φ Φ', IsCc Φ → IsCc Φ' → nt F 𝒱 x (fun k => coef 𝒱 Φ k.1 * coef 𝒱 Φ' k.2) =
    fac F 𝒱 x • dil N F x.n ((tf F 𝒱 true x.χ Φ).tmul (tf F 𝒱 false x.χ fun k => Φ' (cen N F x.η₂⁻¹ * k))) := by
  obtain ⟨A, hA⟩ := exists_linearMap_boundaryVector (hx true)
  obtain ⟨B, hB⟩ := exists_shift (hx false) (cen N F x.η₂⁻¹)
  obtain ⟨L, hL⟩ := exists_bilin ((LinearMap.mk₂ ℂ_[p] (fun a b : M p (F.Idx N) => a.tmul b) (fun _ _ _ => by ext; simp [M.tmul_apply, add_mul])
    (fun _ _ _ => by ext; simp [M.tmul_apply, mul_assoc]) (fun _ _ _ => by ext; simp [M.tmul_apply, mul_add])
    (fun _ _ _ => by ext; simp [M.tmul_apply, mul_left_comm])).compl₁₂ A B)
  refine Classical.epsilon_spec (p := fun L : (GG K N → ℂ_[p]) →ₗ[ℂ_[p]] M p (Two N F) => ∀ Φ Φ', IsCc Φ → IsCc Φ' →
    L (fun k => coef 𝒱 Φ k.1 * coef 𝒱 Φ' k.2) = _) ⟨fac F 𝒱 x • (dil N F x.n).toLinearMap ∘ₗ L, fun Φ Φ' a b => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.comp_apply, hL, ← hA _ a, ← hB _ b]; rfl

theorem TwoAux.isUnit_dil {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) : IsUnit (Matrix.diagonal fun _ : ι => (p : Q2 p) ^ n) :=
  (pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : Q2 p) ≠ 0)).isUnit.map (Matrix.scalar ι)

theorem nt_apply_eq_dilate_mul_dilate (hx : Pos F 𝒱 x) (hΦ : IsCc Φ) (hΦ' : IsCc Φ') (a) :
    nt F 𝒱 x (fun k => coef 𝒱 Φ k.1 * coef 𝒱 Φ' k.2) a =
      fac F 𝒱 x * (dilate (x.n / 2 : ℕ) (tf F 𝒱 true x.χ Φ) (subPole .inl a) *
        dilate (x.n / 2 : ℕ) (tf F 𝒱 false x.χ fun k => Φ' (cen N F x.η₂⁻¹ * k)) (subPole .inr a)) := by
  have e := 𝔈.pull_fromBlocks (ι := F.Idx N) (κ := F.Idx N) (isUnit_dil (x.n / 2)) (isUnit_dil (x.n / 2))
  rw [Matrix.fromBlocks_diagonal, Sum.elim_lam_const_lam_const] at e
  rw [nt_coef_mul_eq_smul_dil_tmul hx _ _ hΦ hΦ', dil, e]
  simp only [← 𝔈.op_zpow, zpow_natCast, 𝔈.op_eq_pull (isUnit_dil _)]
  exact congrArg (fac F 𝒱 x * ·) (M.tmul_apply _ _ a)

theorem mul_coef_mem {Ψ : GG K N → ℂ_[p]} (hΨ : IsCc Ψ) (C C' : 𝒱.End K ℂ_[p]) :
    (fun k => Ψ k * (coef 𝒱 (fun _ => C) k.1 * coef 𝒱 (fun _ => C') k.2)) ∈ coef₂ K 𝒱 := by
  refine prod_ind Ψ hΨ (fun A B a b => Submodule.subset_span ⟨_, _, cc_map a (· • C) (zero_smul _ _), cc_map b (· • C') (zero_smul _ _), ?_⟩)
    fun _ _ a b => ?_
  · simp only [coef, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ext; ring
  · simp only [Pi.add_apply, add_mul]; exact add_mem a b

theorem exists_of_mem_coef₂ (hf : f ∈ coef₂ K 𝒱) {I : Type} [Fintype I] {C : I → 𝒱.End K ℂ_[p]}
    (hC : Submodule.span ℂ_[p] (Set.range C) = ⊤) : ∃ Ψ : I → I → GG K N → ℂ_[p], (∀ i j, IsCc (Ψ i j)) ∧
      ∀ k, f k = ∑ i, ∑ j, Ψ i j k * (coef 𝒱 (fun _ => C i) k.1 * coef 𝒱 (fun _ => C j) k.2) := by
  obtain ⟨r, hr⟩ := (Fintype.linearCombination ℂ_[p] C).exists_rightInverse_of_surjective (by rwa [Fintype.range_linearCombination])
  have e (Φ : GL (Fin N) K → _) (k) : coef 𝒱 Φ k = ∑ i, r (Φ k) i * coef 𝒱 (fun _ => C i) k := by
    conv_lhs => rw [coef, ← show ∑ i, r (Φ k) i • C i = Φ k from LinearMap.congr_fun hr (Φ k)]
    simp [coef, Finset.sum_mul]
  let S := cc (GG K N) ℂ_[p] ℂ_[p]
  refine Submodule.span_induction ?_ ⟨0, fun _ _ => S.zero_mem, by simp⟩ ?_ ?_ hf
  · rintro _ ⟨Φ, Φ', a, b, rfl⟩
    refine ⟨_, fun i j => cc_prod (cc_map a (r · i) (by simp)) (cc_map b (r · j) (by simp)), fun k => ?_⟩
    simp only [e Φ, e Φ', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rintro _ _ - - ⟨A, a, ea⟩ ⟨B, b, eb⟩
    exact ⟨_, fun i j => S.add_mem (a i j) (b i j), fun k => by simp [ea, eb, add_mul, Finset.sum_add_distrib]⟩
  · rintro c _ - ⟨A, a, ea⟩
    exact ⟨_, fun i j => S.smul_mem c (a i j), fun k => by simp [ea, Finset.mul_sum, mul_assoc]⟩

theorem mul_mem_coef₂ {Ψ : GG K N → ℂ_[p]} (hΨ : IsLocallyConstant Ψ) (hf : f ∈ coef₂ K 𝒱) : Ψ * f ∈ coef₂ K 𝒱 := by
  have C := Matrix.stdBasis ℂ_[p] (Emb p K → 𝒱.d) (Emb p K → 𝒱.d)
  obtain ⟨A, a, e⟩ := exists_of_mem_coef₂ hf C.span_eq
  convert sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => mul_coef_mem (cc_mul (a i j) hΨ) (C i) (C j) using 1
  ext k; simp only [Pi.mul_apply, e, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem comp_mem_coef₂ (hf : f ∈ coef₂ K 𝒱) (g h : GG K N) : (fun k => f (g * k * h)) ∈ coef₂ K 𝒱 := by
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ a b => add_mem a b) (fun c _ _ a => Submodule.smul_mem _ c a) hf
  rintro _ ⟨Φ, Φ', a, b, rfl⟩
  exact Submodule.subset_span ⟨_, _, cc_move a g.1 h.1, cc_move b g.2 h.2, by simp only [coef_move]; rfl⟩
theorem prodFn_mem {U : Set (GG K N)} (ho : IsOpen U) (hc : IsCompact U) (C) : prodFn 𝒱 U C ∈ coef₂ K 𝒱 := by
  have : IsCc (U.indicator (1 : GG K N → ℂ_[p])) := ⟨(LocallyConstant.charFn _ ⟨hc.isClosed, ho⟩).2, .intro hc fun _ h => Set.indicator_of_notMem h _⟩
  convert sum_mem (t := .univ) fun u _ => sum_mem (t := .univ) fun v _ =>
    mul_coef_mem (𝒱 := 𝒱) this (.single u v 1) (.single v u 1 * C) using 1
  ext k
  by_cases h : k ∈ U
  · simp only [prodFn, Set.indicator_of_mem h, Finset.sum_apply, Pi.one_apply, one_mul, coef, mul_assoc, Matrix.trace_single_mul,
      one_smul, mul_inv_rev, map_mul]
    rw [← mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp [prodFn, h]

theorem nt_translate_eq_smul_pull (hx : Pos F 𝒱 x) (hf : f ∈ coef₂ K 𝒱) (g h : GG K N) :
    nt F 𝒱 x (fun k => f (g * k * h)) = (x.χ (g.1 * h.1 * (g.2 * h.2)).det : ℂ_[p]) •
      𝔈.pull (.fromBlocks (F.mulMat g.1.1 h.1.1) 0 0 (F.mulMat g.2.1 h.2.1)) (nt F 𝒱 x f) := by
  refine LinearMap.eqOn_span (f := nt F 𝒱 x ∘ₗ .funLeft _ _ (g * · * h))
    (g := (x.χ (g.1 * h.1 * (g.2 * h.2)).det : ℂ_[p]) • (𝔈.pull _).toLinearMap ∘ₗ nt F 𝒱 x) ?_ hf
  rintro _ ⟨Φ, Φ', a, b, rfl⟩
  have e := nt_coef_mul_eq_smul_dil_tmul hx _ _ (cc_move a g.1 h.1) (cc_move b g.2 h.2)
  simp only [coef_move] at e
  refine Eq.trans e ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, nt_coef_mul_eq_smul_dil_tmul hx _ _ a b]
  have hz : g.2 * cen N F x.η₂⁻¹ = cen N F x.η₂⁻¹ * g.2 := Units.ext (Algebra.commutes (ofUnramifiedQuadraticIntegers F _) _).symm
  generalize cen N F x.η₂⁻¹ = z at hz
  have b' : IsCc fun k => Φ' (z * k) := by simpa only [mul_one] using LocalModelProperties.isCc_translate b z 1
  have u := (Matrix.isUnit_fromBlocks_zero₂₁ (B := 0)).2 ⟨F.isUnit_mulMat g.1 h.1, F.isUnit_mulMat g.2 h.2⟩
  have cm := (𝔈.pull_mul (isUnit_dil (x.n / 2)) u).symm.trans
    ((congrArg 𝔈.pull (Matrix.scalar_commute _ (Commute.all _) _).eq).trans (𝔈.pull_mul u (isUnit_dil (x.n / 2))))
  rw [show (fun k => move Φ' g.2 h.2 (z * k)) = move (fun k => Φ' (z * k)) g.2 h.2 by ext1; simp only [move, ← mul_assoc, hz],
    boundaryVector_eq_smul_pull (hx _) a (cc_move a _ _) _ _ (coef_move _ _), boundaryVector_eq_smul_pull (hx _) b' (cc_move b' _ _) _ _ (coef_move _ _), map_smul, smul_comm,
    ContinuousLinearMap.coe_coe, dil, ← ContinuousLinearMap.mul_apply, cm, ContinuousLinearMap.mul_apply,
    𝔈.pull_fromBlocks (F.isUnit_mulMat _ _) (F.isUnit_mulMat _ _)]
  refine congrArg _ ((congrArg _ ?_).trans (map_smul _ _ _))
  ext; simp [M.tmul_apply, Model.pull]; ring

variable (F) in
theorem isZeros_den : (𝔈.disc (Two N F)).IsZeros (den N F) (pt₂ F) := by
  have z (s) : F.Ok (N := N) s 0 1 := ⟨F.isZeros s, .const _, .zero, one_mem _⟩
  have h := (FProd.isRationalFractionData_prod (z true) (z false)).zeros
  let φ (x : Two N F → 𝔈.X) := (x ∘ Sum.inl, x ∘ Sum.inr)
  have T (x) : (𝔈.disc (Two N F)).T x = ((𝔈.disc _).prod (𝔈.disc _)).T (φ x) := by ext1 (i | i) <;> rfl
  have r (x) : (𝔈.disc (Two N F)).rad x = ((𝔈.disc _).prod (𝔈.disc _)).rad (φ x) := by simp only [Disc.rad, T]
  refine ⟨fun i => ?_, fun i => ?_, fun a b e => h.inj (congrArg φ e), by simp only [T]; exact h.cont,
    by simp only [r]; exact h.proper, fun ρ hρ U a b => ?_⟩
  · cases i <;> simp only [den, Sum.elim_inl, Sum.elim_inr, F.coord_eq_sum, ← Finset.sum_fn] <;>
      exact FExp.sum_hol _ _ fun _ => 𝔈.coord_mem _ _ _
  · have := h.zero i
    cases i <;> exact this
  · simp only [r, T] at a ⊢
    exact h.near ρ hρ (U.map φ) a fun i => by have := b i; cases i <;> exact this

theorem TwoAux.pol_prod {A B : GL (Fin N) K → ℂ_[p]} (a : IsCc A) (b : IsCc B) (f f' k) :
    pol₂ F (fun z => ext0 A z.1 * ext0 B z.2) f f' k = (F.pol true A f k).tmul (F.pol false B f' k) := by
  have oa := Model.ok_ext0_num (F := F) (s := true) a f k
  have ob := Model.ok_ext0_num (F := F) (s := false) b f' k
  have := FProd.dfrac_rename (D := 𝔈.disc (Two N F)) (e := .refl _) (φ := fun x => (x ∘ Sum.inl, x ∘ Sum.inr)) (v' := pt₂ F)
    (by rintro x (i | i) <;> rfl) (.refl _) (by rfl) (FProd.isRationalFractionData_prod oa ob) (isZeros_den F) (by rintro (i | i) <;> rfl)
    (MvPolynomial.rename .inl (F.weightDetPolynomial true f k) * MvPolynomial.rename .inr (F.weightDetPolynomial false f' k))
  rw [FProd.prod_dfrac oa ob, Equiv.coe_refl, MvPolynomial.rename_id_apply] at this
  exact this.trans (by ext; simp; rfl)

theorem TwoAux.cc_res {Ψ : Mat K N × Mat K N → ℂ_[p]} (hΨ : IsCc Ψ) (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) :
    IsCc fun k : GG K N => Ψ (k.1.1, k.2.1) := by
  have e : IsEmbedding (Units.val : GL (Fin N) K → _) := Units.isEmbedding_val_mk' (f := Inv.inv)
    (fun A h => (continuousAt_matrix_inv A (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (A.isUnit_iff_isUnit_det.1 h).ne_zero)).continuousWithinAt) (by simp)
  exact ⟨hΨ.1.comp_continuous (e.prodMap e).continuous, .of_support_subset_isCompact
    ((e.prodMap e).isCompact_preimage' (K := support Ψ) (IsCompact.of_isClosed_subset hΨ.2 (hΨ.1.isOpen_fiber 0).isClosed_compl (subset_tsupport Ψ))
      fun k h => ⟨((hu k h).1.unit, (hu k h).2.unit), rfl⟩) fun _ h => h⟩

theorem isRationalFractionData_num_mul_num {Ψ : Mat K N × Mat K N → ℂ_[p]} (hΨ : IsCc Ψ) (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) (f f' k) :
    (𝔈.disc (Two N F)).IsRationalFractionData (den N F) (pt₂ F) Ψ fun x => F.num true f k (x ∘ .inl) * F.num false f' k (x ∘ .inr) := by
  have c := cc_res hΨ hu
  have cut {π : GG K N → GL (Fin N) K} (h : Continuous π) (o : IsOpenMap π) :
      ∃ A : GL (Fin N) K → ℂ_[p], IsCc A ∧ ∀ k, Ψ (k.1.1, k.2.1) ≠ 0 → A (π k) = 1 :=
    have hc := (IsCompact.of_isClosed_subset c.2 (c.1.isOpen_fiber 0).isClosed_compl (subset_tsupport _)).image h
    ⟨_, ⟨(LocallyConstant.charFn _ ⟨hc.isClosed, o _ (c.1.isClosed_fiber 0).isOpen_compl⟩).2, .intro hc fun _ h => Set.indicator_of_notMem h _⟩,
      fun k h => Set.indicator_of_mem (Set.mem_image_of_mem π (by exact h)) _⟩
  obtain ⟨A, a, ea⟩ := cut continuous_fst isOpenMap_fst
  obtain ⟨B, b, eb⟩ := cut continuous_snd isOpenMap_snd
  obtain ⟨w, hw⟩ := (FProd.ratOk_comp_rename (D := 𝔈.disc (Two N F)) (e := .refl _) (φ := fun x => (x ∘ Sum.inl, x ∘ Sum.inr)) (v' := pt₂ F)
    (by rintro x (i | i) <;> rfl) (.refl _) (by rfl)
    (FProd.isRationalFractionData_prod (Model.ok_ext0_num (F := F) (s := true) a f k) (Model.ok_ext0_num (F := F) (s := false) b f' k)) (isZeros_den F)).rat
  refine ⟨isZeros_den F, hΨ.1, hΨ.2, w, hw.mem, fun x hx => hw.ne x (Set.image_mono (fun (y, z) h => ?_) hx), hw.num⟩
  obtain ⟨⟨y, rfl⟩, z, rfl⟩ : IsUnit y ∧ IsUnit z := hu _ h
  simp [LocalModelProperties.extendByZeroFromUnits_val, ea (y, z) h, eb (y, z) h]

theorem TwoAux.exists_pol₂ (hx : Pos F 𝒱 x) {A : GG K N → ℂ_[p]} (hA : IsCc A) (u v u' v') :
    ∃ Ψ : Mat K N × Mat K N → ℂ_[p], IsCc Ψ ∧ (∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) ∧ (∀ a b : GL (Fin N) K, Ψ (a.1, b.1) = A (a, b)) ∧
    nt F 𝒱 x (fun k => A (k.1, cen N F x.η₂ * k.2) * sm x.χ (k.1 * (cen N F x.η₂ * k.2)).det * (V 𝒱 k.1⁻¹ u v * V 𝒱 k.2⁻¹ u' v')) =
    fac F 𝒱 x • dil N F x.n (pol₂ F Ψ (entry 𝒱 u v) (entry 𝒱 u' v') fun σ => integerWeights x.χ σ + 𝒱.shift) := by
  refine prod_ind A hA (fun A B a b => ?_) ?_
  · refine ⟨_, cc_prod (LocalModelProperties.isCc_extendByZeroFromUnits a) (LocalModelProperties.isCc_extendByZeroFromUnits b), fun k h => (mul_ne_zero_iff.1 h).imp
      (not_imp_comm.1 (LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _)) (not_imp_comm.1 (LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _)), by simp [LocalModelProperties.extendByZeroFromUnits_val], ?_⟩
    have c {A : GL (Fin N) K → ℂ_[p]} (a : IsCc A) : IsCc fun k => A k * sm x.χ k.det :=
      cc_mul a (((hx true).1.smooth.comp Units.val).comp_continuous Matrix.GeneralLinearGroup.continuous_det)
    have t {A : GL (Fin N) K → ℂ_[p]} (a : IsCc A) (s u v) : tf F 𝒱 s x.χ (fun k => (A k * sm x.χ k.det) • .single v u 1) =
        F.pol s A (entry 𝒱 u v) fun σ => integerWeights x.χ σ + 𝒱.shift := by
      have := tf_sum_smul_eq_sum_tM (hx s) (T := {()}) (fun _ _ => c a) fun _ => .single v u 1
      simp only [Finset.sum_singleton] at this
      rw [this]; simp [Matrix.single, ite_and, Model.tM]; rfl
    have e := nt_coef_mul_eq_smul_dil_tmul hx _ _ (cc_map (c a) (· • .single v u 1) (zero_smul _ _))
      (cc_map (LocalModelProperties.isCc_translate (c b) (cen N F x.η₂) 1) (· • .single v' u' 1) (zero_smul _ _))
    simp only [map_inv, mul_inv_cancel_left, mul_one, t a, t b] at e
    rw [pol_prod a b, ← e]
    refine congrArg _ (funext fun k => ?_)
    simp only [coef, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_single_mul, smul_eq_mul, map_mul, Units.val_mul]; ring
  rintro A B ⟨P, a, ua, ra, ea⟩ ⟨Q, b, ub, rb, eb⟩
  refine ⟨P + Q, (cc _ _ ℂ_[p]).add_mem a b, fun k h => (ne_or_eq (P k) 0).elim (ua k) fun z => ub k (by simpa [z] using h), by simp [ra, rb], ?_⟩
  unfold pol₂ at ea eb ⊢
  rw [(isRationalFractionData_num_mul_num a ua _ _ _).add_left (isRationalFractionData_num_mul_num b ub _ _ _), LinearMap.add_apply, map_add, smul_add, ← ea, ← eb, ← map_add]
  exact congrArg _ (funext fun k => by simp only [Pi.add_apply, add_mul])

theorem nt_eq_smul_dil_fraction (hx : Pos F 𝒱 x) {Ψ : Mat K N × Mat K N → ℂ_[p]} (hΨ : IsCc Ψ) (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2)
    (u v u' v') :
    nt F 𝒱 x (fun k => Ψ (k.1.1, (cen N F x.η₂ * k.2).1) * sm x.χ (k.1 * (cen N F x.η₂ * k.2)).det *
      (𝒱.loc (1 : Kˣ →ₜ* ℂ_[p]ˣ) k.1⁻¹ u v * 𝒱.loc (1 : Kˣ →ₜ* ℂ_[p]ˣ) k.2⁻¹ u' v')) =
    fac F 𝒱 x • dil N F x.n (pol₂ F Ψ (entry 𝒱 u v) (entry 𝒱 u' v') fun σ => integerWeights x.χ σ + 𝒱.shift) := by
  obtain ⟨P, -, uP, r, e⟩ := exists_pol₂ hx (cc_res hΨ hu) u v u' v'
  obtain rfl : P = Ψ := funext fun (a, b) => by
    by_cases h : IsUnit a ∧ IsUnit b
    · exact r h.1.unit h.2.unit
    · rw [not_imp_comm.1 (uP (a, b)) h, not_imp_comm.1 (hu (a, b)) h]
  exact e

theorem TwoAux.padicLog_weil_mem_denominatorIdeal (Γ : Matrix (F.Idx N) (F.Idx N) (Q2 p)) : (fun x => P.padicLogarithm (weil 𝔈 Γ x)) ∈ denominatorIdeal₂ (𝔈.disc (Two N F)) (den N F) := by
  have key (s) (e : F.Idx N → Two N F) (he : ∀ i x, den N F (e i) x = F.coord s (F.emb (s, i.1)) (x ∘ e) i.2.1 i.2.2) (j) {c}
      (hc : c ∈ (𝔈.disc (Two N F)).hol) : (fun x => 𝔈.coord s s (x (e j)) * c x) ∈ denominatorIdeal₂ (𝔈.disc (Two N F)) (den N F) := by
    convert (denominatorIdeal₂ (𝔈.disc (Two N F)) (den N F)).sum_smul_mem (t := .univ) ((F.jac s N)⁻¹ j) fun i _ => Submodule.subset_span ⟨e i, c, hc, rfl⟩ using 1
    ext x
    have (i : F.Idx N) : den N F (e i) x = (F.jac s N).mulVec (fun j => 𝔈.coord s s (x (e j))) i :=
      ((he i x).trans (congrFun₂ (F.coord_eq_jac s) i (x ∘ e))).trans (Finset.sum_apply _ _ _)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul, this]
    change _ = (F.jac s N)⁻¹.mulVec ((F.jac s N).mulVec _) j * _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (F.det_jac_ne_zero s).isUnit, Matrix.one_mulVec]
  rw [show (fun x => P.padicLogarithm (weil 𝔈 Γ x)) = ∑ s, ∑ i, ∑ j, e2 s (Γ i j) •
    fun x : Two N F → 𝔈.X => 𝔈.coord true s (x (.inl i)) * 𝔈.coord false s (x (.inr j)) by
      ext; simp only [padicLog_weil_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  refine sum_mem fun s _ => sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ (e2 s (Γ i j)) ?_
  cases s
  · simpa only [mul_comm] using key false .inr (fun _ _ => rfl) j (𝔈.coord_mem true false (.inl i))
  · have := key true .inl (fun _ _ => rfl) i (𝔈.coord_mem false true (.inr j))
    exact this

theorem norm_normalisedTensor_weil_mul_le (hx : IsAlg x.χ) (hw : ∀ σ, 𝒱.low + integerWeights x.χ σ = 1) (hf : f ∈ coef₂ K (flat 𝒱))
    (Γ : Matrix (F.Idx N) (F.Idx N) (Q2 p)) :
    ‖nt F (flat 𝒱) x fun k => psi 𝔈.toRoots (∑ i, ∑ j, Γ i j * (F.vec k.1.1 i * F.vec k.2.1 j)) * f k‖ ≤
      ‖nt F (flat 𝒱) x f‖ := by
  have pos : Pos F (flat 𝒱) x := fun s => ⟨hx, fun i => (hw _).ge⟩
  obtain ⟨η, η0, hη⟩ : ∃ η : Q2 p, η ≠ 0 ∧ ∀ (k : GL (Fin N) K) j, F.vec (cen N F x.η₂ * k).1 j = η * F.vec k.1 j := by
    refine ⟨⟨_, x.η₂.1.2.1⟩, fun h => x.η₂.ne_zero (Subtype.ext (congrArg Subtype.val h :)), fun k j => ?_⟩
    rw [show (cen N F x.η₂ * k).1 = ofUnramifiedQuadraticIntegers F x.η₂ • k.1 from (Algebra.smul_def (ofUnramifiedQuadraticIntegers F x.η₂) k.1).symm]
    exact congrFun (F.repr_inclusion_mul ⟨_, x.η₂.1.2.1⟩ _) j.1
  obtain ⟨Γ, rfl⟩ : ∃ G, η • G = Γ := ⟨_, smul_inv_smul₀ η0 Γ⟩
  let o : Emb p K → (flat 𝒱).d := fun _ => ()
  obtain ⟨A, a, ea⟩ := exists_of_mem_coef₂ hf (C := fun _ : Unit => .single o o 1) <| eq_top_iff.2 fun C _ => by
    rw [Set.range_const]
    exact Submodule.mem_span_singleton.2 ⟨C o o, Matrix.ext fun i j => by rw [show i = o from rfl, show j = o from rfl]; simp⟩
  obtain ⟨Ψ, c, hu, r, -⟩ := exists_pol₂ pos (cc_mul (LocalModelProperties.isCc_translate (a () ()) (1, (cen N F x.η₂)⁻¹) 1)
    ((hx.smooth.comp fun z => z.1⁻¹).comp_continuous (Matrix.GeneralLinearGroup.continuous_det.comp continuous_mul))) o o o o
  obtain rfl : f = fun k => Ψ (k.1.1, (cen N F x.η₂ * k.2).1) * sm x.χ (k.1 * (cen N F x.η₂ * k.2)).det *
      (V (flat 𝒱) k.1⁻¹ o o * V (flat 𝒱) k.2⁻¹ o o) := funext fun k => by
    rw [r, ea]; simp [coef, Matrix.trace_single_mul, -map_mul]
  have ok := isRationalFractionData_num_mul_num (F := F) c hu (entry _ o o) (entry _ o o) fun σ => integerWeights x.χ σ + (flat 𝒱).shift
  have hW : weil 𝔈 Γ ∈ (𝔈.disc (Two N F)).hol := Disc.mem_hol (weil_mem 𝔈 Γ)
  obtain ⟨lc, e⟩ := simple ok hW (norm_weil_sub_one 𝔈 Γ) (padicLog_weil_mem_denominatorIdeal Γ)
  have d (s) : F.weightDetPolynomial s (entry (flat 𝒱) o o) (fun σ => integerWeights x.χ σ + (flat 𝒱).shift) = 1 := Finset.prod_eq_one fun i _ => by
    have := hw (F.emb (s, i))
    rw [show (_ - (N : ℤ)).toNat = 0 by simp only [Weight.shift, flat]; omega, entry, show (flat 𝒱).poly _ _ = 1 from rfl]; simp
  have k := nt_eq_smul_dil_fraction pos (Ψ := weil 𝔈 Γ ∘ pt₂ F * Ψ) ⟨lc.mul c.1, c.2.mul_left⟩ (fun k h => hu k (right_ne_zero_of_mul h)) o o o o
  refine (congrArg norm (Eq.trans (congrArg _ (funext fun k => ?_)) k)).trans_le ?_
  · simp only [Pi.mul_apply, comp, pt₂, Model.pt, weil_pt, hη, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ η]
  rw [nt_eq_smul_dil_fraction pos c hu]
  simp only [norm_smul, dil, 𝔈.norm_pull (isUnit_dil _), pol₂, d, map_one, mul_one]
  rw [← e, ← ok.mul_dfrac _ hW]
  refine mul_le_mul_of_nonneg_left ((Disc.norm_mul_le hW (fun z => ?_) _).trans (one_mul _).le) (norm_nonneg _)
  simpa [(norm_weil_sub_one 𝔈 Γ z).le] using IsUltrametricDist.norm_add_le_max (weil 𝔈 Γ z - 1) 1

end ArtinSoluble.L.Vec
