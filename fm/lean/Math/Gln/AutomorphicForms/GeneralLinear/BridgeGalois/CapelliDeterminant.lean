import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.SmoothFunctions
import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.InfinitesimalCharacters

open Matrix Filter Topology RamanujanSelberg
open scoped Classical ContDiff

noncomputable section
namespace GeneralLinearForms.InfinitesimalCharacterComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.RamanujanBridge.AdelicTransport

theorem has_iff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : V → ℂ) (L : V →L[ℝ] ℂ) : HasFDerivAt F L 0 ↔
    ∃ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t : ℝ, |t| < δ → ∀ v, ‖v‖ < ρ → ∃ u : ℂ, ‖u‖ < ε ∧ F (t • v) = F 0 + t * (L v + u) := by
  simp only [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff, zero_add, Metric.eventually_nhds_iff, dist_zero_right]
  constructor
  · refine fun h => ⟨1, one_pos, fun ε e => ?_⟩
    obtain ⟨δ, d, h⟩ := h (half_pos e)
    refine ⟨δ, d, fun t ht v hv => ?_⟩
    rcases eq_or_ne t 0 with rfl | t0
    · exact ⟨0, by simpa, by simp⟩
    have a : ‖t • v‖ ≤ |t| := by rw [norm_smul]; exact mul_le_of_le_one_right (abs_nonneg t) hv.le
    have t1 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 t0
    have t2 := abs_pos.2 t0
    refine ⟨(F (t • v) - F 0 - L (t • v)) / t, ?_, by rw [map_smul, Complex.real_smul]; field_simp; ring⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_iff₀ t2]
    have := h (a.trans_lt ht)
    nlinarith
  · rintro ⟨ρ, r, h⟩ c hc
    obtain ⟨δ, d, h⟩ := h (c * (ρ / 2)) (by positivity)
    refine ⟨δ * (ρ / 2), by positivity, fun v hv => ?_⟩
    rcases eq_or_ne v 0 with rfl | v0
    · simp
    have p := norm_pos_iff.2 v0
    have q : 0 < ‖v‖ / (ρ / 2) := by positivity
    obtain ⟨u, a, b⟩ := h (‖v‖ / (ρ / 2)) (by rw [abs_of_pos q, div_lt_iff₀ (half_pos r)]; exact hv) ((‖v‖ / (ρ / 2))⁻¹ • v)
      (by rw [norm_smul, norm_inv, Real.norm_of_nonneg q.le]; field_simp; norm_num)
    rw [mul_add, ← Complex.real_smul, ← map_smul, smul_inv_smul₀ q.ne'] at b
    rw [b, add_sub_cancel_left, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.le]
    refine (mul_le_mul_of_nonneg_left a.le q.le).trans_eq ?_
    field_simp

variable {T C : Type} [CommRing T] [CommRing C] [TopologicalSpace C] {Ψ : C ≃+* ℂ} {n : ℕ}

theorem isReal_iff (k : Iso Ψ) {x : C} : IsReal x ↔ ∃ r : ℝ, x = Ψ.symm r := by
  have e (y : C) : Nonneg y ↔ ∃ r : ℝ, 0 ≤ r ∧ Ψ y = r :=
    Iff.trans ⟨nonneg_map Ψ k.1, fun h => Ψ.symm_apply_apply y ▸ nonneg_map Ψ.symm k.2 h⟩ (nonneg_iff _)
  rw [IsReal, e, e]
  constructor
  · rintro (⟨r, -, h⟩ | ⟨r, -, h⟩)
    · exact ⟨r, Ψ.eq_symm_apply.2 h⟩
    · exact ⟨-r, Ψ.eq_symm_apply.2 (by rw [Complex.ofReal_neg, ← h]; exact (neg_neg _).symm.trans (congrArg _ (map_neg Ψ x).symm))⟩
  · rintro ⟨r, rfl⟩
    exact (le_total 0 r).imp (fun h => ⟨r, h, Ψ.apply_symm_apply _⟩) fun h => ⟨-r, neg_nonneg.2 h, (map_neg Ψ _).trans (by simp)⟩

theorem nhds_iff (k : Iso Ψ) {U : Set C} : U ∈ 𝓝 (0 : C) ↔ ∃ ε > (0 : ℝ), ∀ z : ℂ, ‖z‖ < ε → Ψ.symm z ∈ U := by
  constructor
  · intro h
    rw [← map_zero Ψ.symm] at h
    exact (Metric.eventually_nhds_iff.1 (k.2.continuousAt.eventually h)).imp fun ε p => ⟨p.1, fun z q => p.2 (by rwa [dist_zero_right])⟩
  · rintro ⟨ε, e, h⟩
    refine mem_of_superset ((isOpen_lt k.1.norm continuous_const).mem_nhds (show ‖Ψ 0‖ < ε by simpa)) fun x hx => ?_
    exact Ψ.symm_apply_apply x ▸ h _ hx

theorem ball_mem (k : Iso Ψ) {ε : ℝ} (e : 0 < ε) : {x | ‖Ψ x‖ < ε} ∈ 𝓝 (0 : C) := (nhds_iff k).2 ⟨ε, e, fun z h => by simpa⟩

theorem doubleSum_eq₂ (f : Fin n → Fin n → C) : doubleSum₂ f = ∑ a, ∑ b, f a b := by simp only [doubleSum₂, sum_ofFn]

theorem der_iff (k : Iso Ψ) {i : C} (hi : Ψ i = Complex.I) {κ : C → T} {ψ : Mat n T → C} {g : Mat n T} {d d' : Mat n C} (F : Mx n ℝ × Mx n ℝ → ℂ)
    (hF : ∀ y z : Mx n ℝ, F (y, z) = Ψ (ψ (mul g fun a b => RamanujanBridge.diagonalMatrix (fun _ => 1) a b + κ (Ψ.symm (y a b + z a b * Complex.I))))) (h0 : F 0 = Ψ (ψ g))
    (L : Mx n ℝ × Mx n ℝ →L[ℝ] ℂ) (hL : ∀ y z : Mx n ℝ, L (y, z) = ∑ a, ∑ b, (y a b * Ψ (d a b) + z a b * Ψ (d' a b))) :
    HasDer i κ ψ g d d' ↔ HasFDerivAt F L 0 := by
  have e (t : ℝ) (y z : Mx n ℝ) (u : C) : (ψ (mul g fun a b => RamanujanBridge.diagonalMatrix (fun _ => 1) a b + κ (Ψ.symm t * Ψ.symm (y a b) + Ψ.symm t * Ψ.symm (z a b) * i)) =
      ψ g + Ψ.symm t * (doubleSum₂ (fun a b => Ψ.symm (y a b) * d a b + Ψ.symm (z a b) * d' a b) + u)) ↔ F (t • (y, z)) = F 0 + t * (L (y, z) + Ψ u) := by
    rw [← Ψ.injective.eq_iff, Prod.smul_mk, hF, h0, hL, Ψ.eq_symm_apply.2 hi]
    simp only [doubleSum_eq₂, map_add, map_mul, map_sum, RingEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [has_iff]
  constructor
  · rintro ⟨W, hW, h⟩
    obtain ⟨ρ, r, hW⟩ := (nhds_iff k).1 hW
    refine ⟨ρ, r, fun ε p => ?_⟩
    obtain ⟨V, hV, h⟩ := h _ (ball_mem k p)
    obtain ⟨δ, q, hV⟩ := (nhds_iff k).1 hV
    refine ⟨δ, q, fun t ht ⟨y, z⟩ hv => ?_⟩
    have s (x : Mx n ℝ) (hx : ‖x‖ < ρ) (a b : Fin n) : Ψ.symm (x a b) ∈ W :=
      hW _ ((Complex.norm_real _).trans_lt (((norm_le_pi_norm _ b).trans (norm_le_pi_norm x a)).trans_lt hx))
    obtain ⟨u, a, b⟩ := h (Ψ.symm t) (hV _ ((Complex.norm_real _).trans_lt ht)) ((isReal_iff k).2 ⟨t, rfl⟩) (fun a b => Ψ.symm (y a b)) (fun a b => Ψ.symm (z a b))
      fun a b => ⟨s y ((norm_fst_le (y, z)).trans_lt hv) a b, s z ((norm_snd_le (y, z)).trans_lt hv) a b, (isReal_iff k).2 ⟨_, rfl⟩, (isReal_iff k).2 ⟨_, rfl⟩⟩
    exact ⟨Ψ u, a, (e t y z u).1 b⟩
  · rintro ⟨ρ, r, h⟩
    refine ⟨_, ball_mem k r, fun U hU => ?_⟩
    obtain ⟨ε, p, hU⟩ := (nhds_iff k).1 hU
    obtain ⟨δ, q, h⟩ := h ε p
    refine ⟨_, ball_mem k q, fun t ht rt y z s => ?_⟩
    obtain ⟨t, rfl⟩ := (isReal_iff k).1 rt
    choose y' hy using fun a b => (isReal_iff k).1 (s a b).2.2.1
    choose z' hz using fun a b => (isReal_iff k).1 (s a b).2.2.2
    obtain rfl : y = fun a b => Ψ.symm (y' a b) := funext₂ hy
    obtain rfl : z = fun a b => Ψ.symm (z' a b) := funext₂ hz
    obtain ⟨u, a, b⟩ := h t (by simpa using ht) (y', z') (max_lt
      ((pi_norm_lt_iff r).2 fun a => (pi_norm_lt_iff r).2 fun b => by simpa using (s a b).1)
      ((pi_norm_lt_iff r).2 fun a => (pi_norm_lt_iff r).2 fun b => by simpa using (s a b).2.1))
    exact ⟨Ψ.symm u, hU u a, (e t y' z' _).2 (by rwa [Ψ.apply_symm_apply])⟩

variable {𝕜 R : Type} [RCLike 𝕜] [CommRing R] (Φ : T ≃+* R) (Ψ)
def down (ψ : Mat n T → C) (g : GL (Fin n) R) : ℂ := Ψ (ψ (M Φ.symm g.val))
def mL : Mx n ℝ × Mx n ℝ →L[ℝ] Mx n 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun v a b => v.1 a b + v.2 a b * RCLike.I
    map_add' := fun x y => by funext a b; simp; ring
    map_smul' := fun c x => by funext a b; simp [RCLike.real_smul_eq_coe_mul]; ring }
def rL : Mx n 𝕜 →L[ℝ] Mx n ℝ × Mx n ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun x => (fun a b => RCLike.re (x a b), fun a b => RCLike.im (x a b))
    map_add' := fun x y => by ext a b <;> simp
    map_smul' := fun c x => by ext a b <;> simp [RCLike.smul_re, RCLike.smul_im] }
def dL (d d' : Mx n ℂ) : Mx n ℝ × Mx n ℝ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => ∑ a, ∑ b, (v.1 a b * d a b + v.2 a b * d' a b)
    map_add' := fun x y => by simp only [← Finset.sum_add_distrib]; congr; funext a; congr; funext b; simp; ring
    map_smul' := fun c x => by simp only [Finset.smul_sum]; congr; funext a; congr; funext b; simp; ring }
variable {Φ Ψ} {ι : 𝕜 →ₙ+* R} {i : C} {κ : C → T}

theorem der_down (k : Iso Ψ) (hi : Ψ i = Complex.I) (hκ : ∀ a b : ℝ, Φ (κ (Ψ.symm (a + b * Complex.I))) = ι (a + b * RCLike.I))
    (ψ : Mat n T → C) (g : GL (Fin n) R) (d d' : Mat n C) : HasDer i κ ψ (M Φ.symm g.val) d d' ↔
      ∃ L : Mx n 𝕜 →L[ℝ] ℂ, HasFDerivAt (ex (emb ι) (down Ψ Φ ψ) g) L (vl 1) ∧
        ∀ a b, Ψ (d a b) = L (single a b 1 : Matrix _ _ 𝕜) ∧ Ψ (d' a b) = L (single a b RCLike.I : Matrix _ _ 𝕜) := by
  let G : Mx n 𝕜 → ℂ := fun x => Ψ (ψ (M Φ.symm (g.val * (1 + (Matrix.of x - 1).map ι) : Matrix _ _ R)))
  have e : ex (emb ι) (down Ψ Φ ψ) g =ᶠ[𝓝 (vl 1)] G := mem_of_superset (isOpen_Un.mem_nhds (vl_mem_Un 1)) fun x hx => dif_pos hx
  have hF (y z : Mx n ℝ) : G (vl 1 + mL (y, z)) = Ψ (ψ (mul (M Φ.symm g.val) fun a b => RamanujanBridge.diagonalMatrix (fun _ => 1) a b + κ (Ψ.symm (y a b + z a b * Complex.I)))) := by
    refine congrArg (fun x => Ψ (ψ x)) ?_
    rw [M_one Φ.symm]
    refine (congrArg _ (mul_eq _ _).symm).trans ((M_mul Φ.symm _ _).symm.trans ?_)
    refine congrArg _ (funext₂ fun a b => (map_add Φ.symm _ _).trans (congrArg₂ _ rfl (Φ.symm_apply_eq.2 ?_)))
    exact (congrArg ι (add_sub_cancel_left _ _)).trans (hκ _ _).symm
  have h0 : G (vl 1 + mL 0) = Ψ (ψ (M Φ.symm g.val)) := by
    rw [map_zero, add_zero, ← e.eq_of_nhds, extension_apply_val, map_one, mul_one, down]
  have c {L : Mx n 𝕜 →L[ℝ] ℂ} (h : HasFDerivAt G L (vl 1)) : HasFDerivAt (fun v => G (vl 1 + mL v)) (L.comp mL) 0 :=
    HasFDerivAt.comp 0 (g := G) (by rwa [map_zero, add_zero]) ((mL (𝕜 := 𝕜)).hasFDerivAt.const_add _)
  simp only [e.hasFDerivAt_iff]
  constructor
  · intro h
    have p := (der_iff k hi (fun v => G (vl 1 + mL v)) hF h0 (dL (fun a b => Ψ (d a b)) fun a b => Ψ (d' a b)) fun _ _ => rfl).1 h
    have q : HasFDerivAt (fun x : Mx n 𝕜 => G (vl 1 + mL (rL (x - vl 1)))) _ (vl 1) :=
      HasFDerivAt.comp (vl 1) (g := fun v => G (vl 1 + mL v)) (f := fun x => rL (x - vl 1)) (by rw [sub_self, map_zero]; exact p)
        ((rL (𝕜 := 𝕜)).hasFDerivAt.comp (vl 1) ((hasFDerivAt_id _).sub_const (vl 1)))
    have s (x : Mx n 𝕜) : mL (rL x) = x := funext₂ fun a b => RCLike.re_add_im _
    simp only [s, add_sub_cancel] at q
    obtain ⟨L, q⟩ : ∃ L : Mx n 𝕜 →L[ℝ] ℂ, HasFDerivAt G L (vl 1) := ⟨_, q⟩
    have u (v : Mx n ℝ × Mx n ℝ) : _ = L (mL v) := DFunLike.congr_fun (p.unique (c q)) v
    refine ⟨L, q, fun a b => ⟨?_, ?_⟩⟩
    · refine Eq.trans ?_ ((u (Matrix.of.symm (single a b 1), 0)).trans (congrArg L (funext₂ fun a' b' => ?_)))
      · simp [dL, single, ite_and, apply_ite Complex.ofReal]
      · simp [mL, single, apply_ite RCLike.ofReal]
    · refine Eq.trans ?_ ((u (0, Matrix.of.symm (single a b 1))).trans (congrArg L (funext₂ fun a' b' => ?_)))
      · simp [dL, single, ite_and, apply_ite Complex.ofReal]
      · simp [mL, single, apply_ite RCLike.ofReal]
  · rintro ⟨L, h, p⟩
    refine (der_iff k hi (fun v => G (vl 1 + mL v)) hF h0 _ fun y z => ?_).2 (c h)
    simp only [p]
    exact dec L y z

end GeneralLinearForms.InfinitesimalCharacterComparison
