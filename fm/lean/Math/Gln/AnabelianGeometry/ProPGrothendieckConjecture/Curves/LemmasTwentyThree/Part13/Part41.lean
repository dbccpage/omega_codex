import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part45

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield Kv CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.T.B (IsClassKillingSubgroup InertialCentralizer InertialCentralizerPResidual IsUnbranchedOverDisc ForAllTowersWithSubfield)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
open ProPGrothendieck.CurveTowers.U (valuation_lt_one_iff_eq_zero_or_inv_notMem₈ isPlace_comap_ringEquiv place_constant_unique mem_place_of_valuation_sub_lt_one valuation_comap_lt_one_iff₇)
open ProPGrothendieck.CurveTowers.U.M (tower_mem_fixedField_iff₂)
variable {p : ℕ} [hp : Fact p.Prime]
theorem valuation_lt_one_iff_eq_const_add_parameter_mul {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s : F} (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (dk : IsDiscParameter₂ v D L W s) (s0 : s ≠ 0) {a : F} (m : a ∈ W.A) :
    W.valuation a < 1 ↔ ∃ (b : Qb p) (a' : F), ‖b‖ < 1 ∧ a' ∈ W.A ∧ a = algebraMap _ _ b + s * a' := by
  obtain ⟨pt, un, -, aW, -, hs, φ, -, -, h1, h2⟩ := dk
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨V, z, k⟩ := h1 0 (by simp)
    obtain ⟨b, -, b1, b2⟩ := (h2 V 0 z k).2 ⟨a, m⟩
    obtain ⟨c, c1, c2⟩ := z.2 a m
    refine ⟨b, _, place_constant_unique z.1 c1 b1 ▸ c2 h, b2, ?_⟩
    rw [map_zero, sub_zero, mul_div_cancel₀ _ s0, add_sub_cancel]
  · rintro ⟨b, a', b1, m', rfl⟩
    refine Valuation.map_add_lt _ (valuation_lt_one_of_point_of_abv_lt_one pt (by rwa [vc])) ?_
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le un.2.1 ((W.W.valuation_le_one_iff _).2 (aW _ m'))
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q}
theorem commuting_map_preserves_circle_and_disc (zk : B.InertialCentralizerLemma) {N : Subfield T.KK} (md : IsModelSubfield T N) {W W' : ResidueDisc₂ T.KK} {s X : T.KK} {ϖ : Qb p} {v w : AbsoluteValue T.KK ℝ} {D D' : Derivation (Qb p) T.KK T.KK} (sN : s ∈ N) (s0 : s ≠ 0) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
    (dk : IsDiscParameter₂ v D (fx _ T.af ⊤) W s) (inv : ∀ σ ∈ InertialCentralizer T N ∅, σ '' W.A = W.A) (ck : LiesOverCircle T W s ‖ϖ‖ w) (hX : ϖ • X = s) (uq : ∀ w', LiesOverCircle T W s ‖ϖ‖ w' → ∀ a ∈ fx (Qb p) T.af ⊤, w' a = w a)
    (dk' : IsDiscParameter₂ w D' (fx _ T.af ⊤) W' (X - 1)) (sz : ∀ V, L.PlaceLiesInLocalDisc p W' V ↔ L.PlaceLiesInLocalDisc p W V ∧ ∃ c : Qb p, ‖c - 1‖ < 1 ∧ V.valuation (X - algebraMap _ _ c) < 1) :
    ∀ σ ∈ InertialCentralizer T N ∅, σ (ϖ • X) = ϖ • X ∧ (∀ a ∈ fx (Qb p) T.af ⊤, w (σ a) = w a) ∧ (σ X = X → σ '' W'.A = W'.A) := by
  have key : ∀ σ ∈ InertialCentralizer T N ∅, σ (ϖ • X) = ϖ • X ∧ (∀ a ∈ fx (Qb p) T.af ⊤, w (σ a) = w a) ∧ (σ X = X → ∀ b ∈ W'.A, σ b ∈ W'.A) := fun σ h => by
    obtain ⟨g, hg⟩ := (zk p Y T N md ∅).1 σ h
    have sc := fun c => (hg c).1
    have iso : ∀ c, ‖g c‖ = ‖c‖ := AbsoluteGenusZero.norm_algHom_eq_norm_algHom (g : Qb p →ₐ[ℚ_[p]] Qb p) (AlgHom.id _ _)
    have cm : ∀ d b, T.af d (σ b) = σ (T.af d b) := fun d => DFunLike.congr_fun (h.1 _ ⟨d, rfl⟩)
    have ss : σ s = s := (_root_.mem_fixingSubgroup_iff _).1 h.2 s (.inl (.inl sN))
    have fL : ∀ b, σ b ∈ fx (Qb p) T.af ⊤ ↔ b ∈ fx (Qb p) T.af ⊤ := fun b => by simp only [tower_mem_fixedField_iff₂, cm, σ.injective.eq_iff]
    have pl : ∀ {V}, IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) (V.comap σ.toRingHom) := isPlace_comap_ringEquiv σ fun c => ⟨_, sc c⟩
    have iA : ∀ {a}, a ∈ W.A → σ a ∈ W.A := fun {a} m => (inv σ h).le ⟨a, m, rfl⟩
    have s2 : ∀ a ∈ fx (Qb p) T.af ⊤, w (σ a) = w a := uq _ (Ck_comp_ringAut ck σ sc ss (inv σ h))
    refine ⟨by rw [hX, ss], s2, fun sX b m => ?_⟩
    obtain ⟨b1, b2, b3⟩ := (dk'.2.2.1 b).1 m
    refine (dk'.2.2.1 _).2 ⟨(fL b).2 b1, (s2 b b1).trans_le b2, fun V' o => ?_⟩
    obtain ⟨q, c, c1, c2⟩ := (sz V').1 o
    refine b3 (V'.comap σ.toRingHom) ((sz _).2 ⟨⟨pl q.1, fun a m => ?_⟩, g.symm c, by rwa [← iso, map_sub, map_one, g.apply_symm_apply], by rwa [valuation_comap_lt_one_iff₇, map_sub, sX, sc, g.apply_symm_apply]⟩)
    obtain ⟨c', h1, h2⟩ := q.2 _ (iA m)
    refine ⟨g.symm c', by rwa [valuation_comap_lt_one_iff₇, map_sub, sc, g.apply_symm_apply], fun k => ?_⟩
    obtain ⟨e, a', e1, m', rfl⟩ := (valuation_lt_one_iff_eq_const_add_parameter_mul vc dk s0 m).1 k
    rw [← iso, g.apply_symm_apply]
    exact h2 ((valuation_lt_one_iff_eq_const_add_parameter_mul vc dk s0 (iA m)).2 ⟨g e, σ a', by rwa [iso], iA m', by rw [map_add, map_mul, sc, ss]⟩)
  refine fun σ h => ⟨(key σ h).1, (key σ h).2.1, fun sX => Set.Subset.antisymm ?_ fun b m => ?_⟩
  · rintro _ ⟨b, m, rfl⟩
    exact (key σ h).2.2 sX b m
  · exact ⟨_, (key σ⁻¹ (inv_mem h)).2.2 (σ.symm_apply_eq.2 sX.symm) b m, σ.apply_symm_apply b⟩
theorem exists_eq_conj_cusp_of_stabilizes_place {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {V} (c : AreCuspPlaces T S V) {V' : ValuationSubring T.KK} {d : Y.Q} (pl : IsPlaceTrivialOnConstants (Qb p) V') (d1 : d ≠ 1) (st : Kv (T.af d) V') : ∃ i q z, d = q * S.c i z * q⁻¹ := by
  obtain ⟨i, q, hq⟩ := c.2 V' d pl d1 st
  obtain ⟨z, hz⟩ := ((c.1 i).2 (q⁻¹ * d * q)).1 fun a => by
    have e : T.af q (T.af (q⁻¹ * d * q) a) = T.af d (T.af q a) := by
      simp only [← RingAut.mul_apply, ← map_mul]; congr 2; group
    rw [← hq, e, st, hq]
  exact ⟨i, q, z, by rw [hz]; group⟩
theorem Kl_sup₂ {O A B : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} (h : ClassKillsSubgroup A e) (k : ClassKillsSubgroup B e) : ClassKillsSubgroup (A ⊔ B) e := by
  have : A ⊔ B ≤ e.ker.map O.subtype := sup_le (fun d m => ⟨⟨d, h.1 m⟩, h.2.2 _ m, rfl⟩) fun d m => ⟨⟨d, k.1 m⟩, k.2.2 _ m, rfl⟩
  exact ⟨sup_le h.1 k.1, h.2.1, fun d m => let ⟨_, a, b⟩ := this m; Subtype.ext b ▸ a⟩
theorem val_eq_one_of_Ck_of_smul_eq {W : ResidueDisc₂ T.KK} {s X : T.KK} {ϖ : Qb p} {w : AbsoluteValue T.KK ℝ} (ϖ0 : ϖ ≠ 0) (ck : LiesOverCircle T W s ‖ϖ‖ w) (hX : ϖ • X = s) : w X = 1 := by
  have := (ck.2.1 0).2
  rw [map_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg _), ← hX, Algebra.smul_def, map_mul, (ck.2.1 ϖ).1] at this
  exact (mul_eq_left₀ (norm_ne_zero_iff.2 ϖ0)).1 this
def markedSurfaceLayer {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) (a Nn : ℕ) (τ : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]) (h : ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a) τ) : Lw Y := ⟨⊤, CuspidalMarkPowerSubgroup S a, τ, Nn, a, h, isClosed_Kn₃ S a, (cuspidalMarkPowerSubgroup_normal S a).subgroupOf _⟩
variable {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {a Nn : ℕ} {τ : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]} (h : ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a) τ) {w : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {W : ResidueDisc₂ T.KK} {s X : T.KK} {ϖ : Qb p}
theorem exists_cuspidalCircleCondition {κ : Qb p} {u₀ : ℤ_[p]} {V₁ : OpenSubgroup Y.Q} {I : Subgroup Y.Q} (ϖ0 : ϖ ≠ 0) (ck : LiesOverCircle T W s ‖ϖ‖ w) (hX : ϖ • X = s) (DX : D X ≠ 0) (ϖ1 : ‖ϖ‖ < 1) (ϖ2 : (p : ℝ)⁻¹ ≤ ‖ϖ‖ ^ p ^ 2) (κ1 : ‖κ‖ = 1)
    (rt : ∀ k, ∃ y, Km T ζ τ k y ∧ ∀ ρ w, 0 < ρ → ρ < 1 → LiesOverCircle T W s ρ w → w (y ^ p ^ k - 1 - κ • s) < ρ) (hI : (I : Set Y.Q) = DistinguishedElements T w) (IV : I ≤ V₁.toSubgroup) (d : (⊤ : Subgroup Y.Q)) (dI : d.1 ∈ I) (hd : τ d = ofAdd 1)
    (k1 : ∃ e w', (markedSurfaceLayer S a Nn τ h).IsNormCompatibleCuspidalFamily V₁ d e w' ∧ ∀ q, (p : ℤ_[p]) ∣ e 0 (cu S 0 q) - u₀)
    (r2 : ∀ e : V₁.toSubgroup →* Multiplicative ℤ_[p], Continuous e → (∀ q (d : V₁.toSubgroup), d = cu S 0 q → (p : ℤ_[p]) ∣ (e d).toAdd - u₀) → IsLeadApproximation T w D ζ e (D s / s) (w (D s / s))) :
    ∃ ϱ, CuspidalCircleCondition T (markedSurfaceLayer S a Nn τ h) w ((D X)⁻¹ • D) ζ ϱ X := by
  choose f hf using fun c : Qb p => IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  have n0 : ‖κ * ϖ‖ = ‖ϖ‖ := by rw [norm_mul, κ1, one_mul]
  have wX := val_eq_one_of_Ck_of_smul_eq ϖ0 ck hX
  have X0 : X ≠ 0 := fun o => by simp [o] at wX
  obtain ⟨E, w', nc, hE⟩ := k1
  obtain ⟨e', ce', he'⟩ := exists_continuousHom_toAdd_eq (nc 0).1
  refine ⟨fun k => f^[k] (κ * ϖ), by simp [DX], wX, by simpa [n0] using ϖ1, by simpa [n0] using ϖ2, fun k => ⟨by beta_reduce; rw [Function.iterate_succ_apply', hf], (rt k).imp fun y o => ⟨o.1, ?_⟩⟩,
    V₁, le_top, d, E, w', e', fun x m => IV (hI.ge m.1), hI.le dI, hd, nc, he', ?_⟩
  · have := o.2 _ w (norm_pos_iff.2 ϖ0) ϖ1 ck
    rwa [← hX, smul_smul, ← n0] at this
  · have := w_sc (s := (D X)⁻¹) (r2 e' ce' fun q d' o => by rw [he', o]; exact hE q) (inv_ne_zero DX)
    have a0 : algebraMap (Qb p) T.KK ϖ ≠ 0 := (map_ne_zero _).2 ϖ0
    have e1 : (D X)⁻¹ * (D s / s) = X⁻¹ := by
      rw [← hX, D.map_smul, Algebra.smul_def, Algebra.smul_def]; field_simp
    rwa [← map_mul, e1, map_inv₀, wX, inv_one] at this
theorem Mq_markedSurfaceLayer (zk : B.InertialCentralizerLemma) {N : Subfield T.KK} (md : IsModelSubfield T N) {v : AbsoluteValue T.KK ℝ} {D₀ : Derivation (Qb p) T.KK T.KK} {W' : ResidueDisc₂ T.KK} (sN : s ∈ N) (s0 : s ≠ 0) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
    (dk : IsDiscParameter₂ v D₀ (fx _ T.af ⊤) W s) (inv : ∀ σ ∈ InertialCentralizer T N ∅, σ '' W.A = W.A) (ck : LiesOverCircle T W s ‖ϖ‖ w) (hX : ϖ • X = s) (uq : ∀ w', LiesOverCircle T W s ‖ϖ‖ w' → ∀ a ∈ fx (Qb p) T.af ⊤, w' a = w a)
    (dk' : IsDiscParameter₂ w D (fx _ T.af ⊤) W' (X - 1)) (sz : ∀ V, L.PlaceLiesInLocalDisc p W' V ↔ L.PlaceLiesInLocalDisc p W V ∧ ∃ c : Qb p, ‖c - 1‖ < 1 ∧ V.valuation (X - algebraMap _ _ c) < 1)
    (r3 : ∀ V' (a : Qb p) d, IsPlaceTrivialOnConstants (Qb p) V' → ‖a‖ = ‖ϖ‖ → V'.valuation (s - algebraMap _ _ a) < 1 → Kv (T.af d) V' → d = 1)
    {n g : ℕ} {x : ℤ} (ng : n.Coprime g) (g0 : g ≠ 0) (cx : IsCoprime x n) (ex : ‖ϖ‖ ^ (n * g) = (p : ℝ) ^ x) : CuspidalDiscCondition T (markedSurfaceLayer S a Nn τ h) N w D X n := by
  refine ⟨W', ϖ, g, x, dk', fun V' z d _ st => ?_, ng, g0, cx, ex, commuting_map_preserves_circle_and_disc zk md sN s0 vc dk inv ck hX uq dk' sz⟩
  obtain ⟨q, c, c1, c2⟩ := (sz V').1 z
  rw [r3 V' (ϖ * c) d q.1 (by rw [norm_mul, AbsoluteGenusZero.norm_eq_one_of_norm_sub_one_lt_one₆ c1, mul_one]) ?_ st]
  · exact one_mem _
  · rw [← hX, Algebra.smul_def, map_mul, ← mul_sub, map_mul]
    exact (mul_le_of_le_one_left' ((V'.valuation_le_one_iff _).2 (q.1.2 _ (isAlgebraic_algebraMap _)))).trans_lt c2
theorem Ml_of_leading_term_lt_one {n j g C i : ℕ} {h : ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a) τ} {P : FreeLayerCuspidal S (markedSurfaceLayer S a (n * p ^ j) τ h)} (na : IsNonarchimedean w) (p2 : p ≠ 2) (wp : w p < 1) (wX : w X = 1) {K : Subgroup Y.Q} {e : P.O.toSubgroup →* Multiplicative ℤ_[p]} {c : Qb p} {μ : T.KK}
    (ke : ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a ⊔ K) e) (c1 : ‖c‖ = 1) (lde : IsLeadApproximation T w D ζ e (c • μ) ‖c‖) (lead : w (μ ^ p ^ (a + C + i) * X ^ (g * p ^ i) - (X ^ (p ^ C * (n * p ^ j) * p ^ i) - 1)) < 1) : CuspidalLeadCondition T P w D ζ X n := by
  refine ⟨e, c, μ, g * p ^ i, C + j + i, a + C + i, ⟨le_sup_left.trans ke.1, ke.2.1, fun d m => ke.2.2 d (Subgroup.mem_sup_left m)⟩, c1.le, by rw [c1, one_pow]; exact inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hp.out.one_le), lde, ?_, ?_⟩
  · rw [show p ^ C * (n * p ^ j) * p ^ i = n * p ^ (C + j + i) by ring] at lead
    have := ProPGrothendieck.CurveTowers.T.K.absoluteValue_sub_lt_of_lt₂ na lead (abv_pow_sub_one_pow_prime_pow_sub_lt_one na p2 wp wX.le n (C + j + i))
    rwa [sub_sub_sub_cancel_right] at this
  · show n * p ^ (C + j + i) * p ^ a = n * p ^ j * p ^ (a + C + i)
    ring
end ProPGrothendieck.CurveTowers.W
