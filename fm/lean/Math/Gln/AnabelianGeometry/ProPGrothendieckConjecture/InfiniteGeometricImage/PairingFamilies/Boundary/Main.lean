import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Boundary.DualClassPairing

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C MvPowerSeries Module Submodule Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U F : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ χ' : U →* SurfacePowerSeriesRing p h} {y : U}
variable (u : IsUniversalSurfaceCharacter x χ)
include u
theorem g1_n (kp : PrimitivesFromValuesAndPairing) (Φ : ContinuousCharacterPoint p U) : pq Φ.1 (ContinuousTwistedCocycles (inverseCharacterHom Φ.1)) = TwistedCoboundaries Φ.1 := by
  have := (ub_of_uv (proP_surfaceGroup Y) u).1
  obtain ⟨_, -, nd⟩ := u_as' kp Y U h x χ U u (fv_holds₂ (ub_of_uv (proP_surfaceGroup Y) u)) ⟨⟨fun r => uc p U r⁻¹, by simp⟩, fun a b => by simp only [mul_inv_rev, map_mul, mul_comm]⟩ (uc p U) ⟨(·⁻¹), 1, continuous_inv, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩
    ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩
  exact ((nd Φ (inverseCharacterHom Φ.1) Φ.1 (MonoidHom.ext fun _ => rfl) (MonoidHom.ext fun _ => rfl)).2 (inverseChar_mul_self _)).1
omit u
set_option maxHeartbeats 400000 in
theorem g1_of (kp : PrimitivesFromValuesAndPairing) (ks : SaturatedFamilies₂) (k0 : K0) (e4 : E4) (df : ExistsDualClass) (on : PrimitiveForms) : G1' := by
  intro p _ Y G a1 a2 a3 a4 U₀ lo xz U le o F v S po l cl kl s cs ls
  obtain ⟨I, pa, df⟩ := df p Y G a1 a2 a3 a4
  obtain ⟨h, x, χ, u⟩ := u_as' universalStatement_holds Y U o
  have ub := ub_of_uv (proP_surfaceGroup Y) u
  have := ub.1
  have : IsDomain (SurfacePowerSeriesRing p h) := NoZeroDivisors.to_isDomain _
  by_cases l1 : l = 1
  · exact fun ψ w => by rwa [show s = 1 from MonoidHom.ext fun z => ls (DFunLike.congr_fun l1 z), mul_one]
  obtain ⟨μ, a, cμ, a0, ha, on⟩ := on p Y U l o cl l1
  obtain ⟨κ, cκ, rfl⟩ := on s cs ls
  obtain ⟨d, cd, d1, d2, d3, d4⟩ := g2_d u cμ
  replace d4 : ∀ f : U, f.1 ∈ F → d (χ f) = 0 := fun f m => by rw [d4, (mul_eq_zero.1 ((ha f).symm.trans (kl m))).resolve_left a0, map_zero, zero_mul]
  obtain ⟨y, m, n⟩ : ∃ y : U, y.1 ∈ F ∧ χ y ≠ 1 := let ⟨y, l, a, b⟩ := (lo.2.2 U le o F v).1; ⟨y 0, (a 0).1, fun z => b (Matrix.det_eq_zero_of_column_eq_zero 0 fun i => by
    obtain ⟨d, -, -, -, d3, d4⟩ := g2_d u (a i).2
    simpa [z, show d 1 = 0 from d3 1] using congrArg constantCoeff (d4 (y 0)).symm)⟩
  have n' := sub_ne_zero.2 n
  choose! D D1 D2 D3 D4 using fun y => df F U h y v o
  obtain ⟨e, χ', ce, he, ie, k, c', z, Φ, g, z2, w0, -, w2⟩ := exists_smul_mem_boundariesOnSubmodule_sup u kp ks m n (k0 p Y F U o).1 (holdsOffThinSubset_mono ((e4 p Y G a1 a2 a3 a4 U₀ lo xz U le o).2 F v) fun _ _ _ => And.left)
  have k' : ∀ s, χ' s * χ s = 1 := DFunLike.congr_fun k
  have cz : ∀ t : U, t.1 ∈ F → χ t = 1 → (D t · χ) ∈ ContinuousTwistedCocycles χ ∧ ∀ c ∈ ContinuousTwistedCocycles χ', c t = 0 → ∃ b : U → SurfacePowerSeriesRing p h, Continuous b ∧ ∀ r j, b (r * j) = b r + b j + c r * χ r * D t j χ := fun t b q => by
    have i : ∀ r, χ (r * t) = χ r := by simp [q]
    refine ⟨mem_Zc_iff_continuous_cocycle.2 ⟨D3 t b (fun _ => χ) (u.2.2.1.comp continuous_snd) fun _ => i, fun r j => ((D4 t b χ u.2.2.1 i r).1 j).trans (congrArg _ (.trans (congrArg _ (funext (map_mul χ r))) ((D t j).map_smul (χ r) χ)))⟩, fun c w f => ?_⟩
    obtain ⟨c1, c2⟩ := mem_Zc_iff_continuous_cocycle.1 w
    have i' : ∀ r, (c * χ) (r * t) = (c * χ) r := by simp [i, c2, f]
    refine ⟨_, D3 t b (fun _ => c * χ) ((c1.mul u.2.2.1).comp continuous_snd) fun _ => i', fun r j => ?_⟩
    rw [(D4 t b _ (c1.mul u.2.2.1) i' r).1, show (c * ⇑χ) ∘ (r * ·) = c * ⇑χ + (c r * χ r) • ⇑χ from funext fun j => by
      simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, c2, map_mul]; linear_combination c j * χ j * k' r, map_add, map_smul, add_assoc]
    rfl
  obtain ⟨T, hT⟩ : ∃ T, T = insert (⇑χ - 1) {c | ∃ t : U, t.1 ∈ F ∧ χ t = 1 ∧ c = (D t · χ)} := ⟨_, rfl⟩
  have wM : span _ T ≤ boundariesOrthogonal (F.subgroupOf U) y χ χ' := span_le.2 (by
    rw [hT]
    rintro _ (rfl | ⟨t, b, q, rfl⟩)
    · exact ⟨character_sub_one_mem_Zc u.2.2.1, fun c w => ⟨c * χ, (mem_Zc_iff_continuous_cocycle.1 w.1).1.mul u.2.2.1, fun r j => by
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, (mem_Zc_iff_continuous_cocycle.1 w.1).2, map_mul]; linear_combination c j * χ j * k' r⟩⟩
    exact ⟨(cz t b q).1, fun c w => (cz t b q).2 c w.1 ((mul_eq_zero.1 (show (χ y - 1) * c t = 0 by
      linear_combination -χ y * g2_t.1 w.2 t b + c t * k' y - χ y * c y * k' t + χ y * c y * χ' t * q)).resolve_left n')⟩)
  have wZ := wM.trans inf_le_left
  have b0 : ⇑χ - 1 ∈ span (SurfacePowerSeriesRing p h) T := subset_span (hT.ge (Set.mem_insert _ _))
  obtain ⟨ev, hv⟩ : ∃ ev, ev = (vl Φ).comp e := ⟨_, rfl⟩
  have cv : Continuous ev := by rw [hv]; exact (continuous_boundedFunctionRing_value Φ).comp ce
  have iv : Function.Injective ev := by rw [hv]; exact (Gp_univ_iff_value_injective.1 g).comp ie
  have v3 : ∀ r, Φ.1 r = ev (χ r) := fun r => by rw [hv, RingHom.comp_apply, show e (χ r) = uc p U r from DFunLike.congr_fun he r]; rfl
  have v4 : ∀ r, inverseCharacterHom Φ.1 r = ev (χ' r) := DFunLike.congr_fun (eq_inverseChar_of_mul_eq_one (χ := ev.toMonoidHom.comp χ') (MonoidHom.ext fun r => show ev (χ' r) * Φ.1 r = 1 by rw [v3, ← map_mul, k', map_one])).symm
  rw [← hv] at z2 w2
  have nd := g1_n u kp Φ
  obtain ⟨a', q0, q1⟩ := w2 _ wZ (w0.trans_le (g1_m u cv iv v3 v4 k nd z2 wZ b0 m n fun t i q => ⟨_, subset_span (hT.ge (.inr ⟨t, i, q, rfl⟩)), (cz t i q).2,
    fun w _ => g1_t u pa k' q n (D1 t i) (fun g r => (D2 t i g r).1) (fun r a b g => (D4 t i r a b g).1) w⟩))
  let K := LinearMap.ker (LinearMap.funLeft (SurfacePowerSeriesRing p h) (SurfacePowerSeriesRing p h) (Subtype.val : F.subgroupOf U → U))
  have dm : ∀ (r : SurfacePowerSeriesRing p h) (c : U → SurfacePowerSeriesRing p h), d ∘ (r • c) = d r • c + r • d ∘ c := fun r c => funext fun _ => d2 _ _
  have dR : ∀ c ∈ span _ T ⊔ K, d ∘ c ∈ span _ T ⊔ K := fun c w' => by
    obtain ⟨c, w, t, i, rfl⟩ := mem_sup.1 w'
    clear w'
    refine Set.mem_of_eq_of_mem (funext fun _ => d.map_add _ _) (add_mem (a := d ∘ c) (b := d ∘ t) ?_ (mem_sup_right (funext fun f => (congrArg d (congrFun i f)).trans d.map_zero)))
    induction w using span_induction with
    | mem c w =>
      refine mem_sup_right (funext fun f => ?_)
      obtain rfl | ⟨t, i, q, rfl⟩ := hT.le w
      · exact (d.map_sub _ _).trans (sub_eq_zero.2 ((d4 f f.2).trans (d3 1).symm))
      exact ((D2 t i f χ).2 d cd fun a b => by rw [d2, d3, zero_mul, zero_add]).trans ((D4 t i _ (cd.comp u.2.2.1) (by simp [q]) f).2 f.2 d4)
    | zero => exact Set.mem_of_eq_of_mem (funext fun _ => d.map_zero) (zero_mem _)
    | add _ _ _ _ a b => exact Set.mem_of_eq_of_mem (funext fun _ => d.map_add _ _) (add_mem a b)
    | smul r c w a => exact Set.mem_of_eq_of_mem (dm r c) (add_mem (mem_sup_left (smul_mem _ _ w)) (smul_mem _ _ a))
  refine (divisor_mul_comp_mem_of_subset_zeros ub ce he cμ (η := 1) (A := {a | ∀ c, (∃ r : SurfacePowerSeriesRing p h, r ≠ 0 ∧ r • c ∈ span _ T ⊔ K) → a • c ∈ span _ T ⊔ K}) (fun j w c ⟨r, r0, q⟩ => ?_) ?_ po.1 fun j w => z S po j fun c i => ?_).resolve_left
    (fun w => let ⟨ψ, i⟩ := po.1.2.1; let ⟨_, _, b⟩ := po.1.1; by simpa using w ⟨ψ, (b.le i).1⟩ i) κ cκ
  · rw [one_mul, d1, ← sub_eq_iff_eq_add.2 (dm j c)]
    refine sub_mem (dR _ (w c ⟨r, r0, q⟩)) (w _ ⟨r * r, mul_ne_zero r0 r0, ?_⟩)
    rw [mul_smul, ← sub_eq_iff_eq_add'.2 (dm r c), smul_sub, smul_comm r (d r)]
    exact sub_mem (smul_mem _ _ (dR _ q)) (smul_mem _ _ q)
  · choose α hα _ using exists_foxVector Y.odd (proP_surfaceGroup Y) u
    exact (g1_sat x α (fun c w f => hα f _ (.id _) continuous_id c (wZ w)) _).imp fun _ w => ⟨w.2, (map_ne_zero_iff _ ie).2 w.1⟩
  obtain ⟨r, r1, t, t1, q⟩ := mem_sup.1 (q1 c i)
  obtain ⟨r', r2, t', t2, q'⟩ := mem_sup.1 (w c ⟨_, mul_ne_zero n' q0, by
    rw [mul_smul, ← q, smul_add, ← sub_add_cancel (_ • r) (r y • (⇑χ - 1))]
    exact add_mem (add_mem (mem_sup_right (funext fun f => sub_eq_zero.2 ((g2_t.1 r1.2 f f.2).trans (mul_comm _ _)))) (mem_sup_left (smul_mem _ _ b0))) (mem_sup_left (smul_mem _ _ t1))⟩)
  rw [← q', add_comm]
  exact add_mem_sup ⟨eq_sub_of_add_eq' q' ▸ sub_mem (smul_mem _ _ i) (wZ r2), g2_t.2 fun f b => by rw [show t' f = 0 from congrFun t2 ⟨f, b⟩, show t' y = 0 from congrFun t2 ⟨y, m⟩, mul_zero, mul_zero]⟩ (wM r2)
end ProPGrothendieck.SO.U
