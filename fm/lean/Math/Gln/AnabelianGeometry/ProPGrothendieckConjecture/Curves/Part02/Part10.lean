import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.SplitPrime.MapsToPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem c4_grp (Y : ClosedProPSurfaceGroup p) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (i : Y.Q →* G) (c : Continuous i) (j : Function.Injective i)
    (n : i.range.Normal) : ∃ U ∈ 𝓝 (1 : G), ∀ γ ∈ U, ∀ H : Subgroup G, IsClosed (H : Set G) → γ ∈ H → ∀ V ∈ 𝓝 (1 : G), ∃ k, ∃ δ ∈ H, δ ∈ Subgroup.centralizer (i.range : Set G) ∧ δ⁻¹ * γ ^ p ^ k ∈ V := by
  have em := (c.isClosedEmbedding j).isEmbedding
  have f : (RestrictedRamification.ContinuousCharactersModN p Y.Q).Finite := by
    have l : ∀ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, IsLocallyConstant φ := fun φ h => (IsLocallyConstant.iff_exists_open _).2 fun x =>
      ⟨_, IsOpen.preimage (continuous_const_mul x⁻¹) h, by simp, fun y m => (φ.eq_iff.2 m :)⟩
    exact Set.Finite.of_finite_image (f := fun φ => (φ ∘ Y.a, φ ∘ Y.b)) (Set.toFinite _) fun φ a ψ b e =>
      FinitelyGeneratedFields.et_uniq Y.sf (.of_card (n := 1) (by simp)) φ ψ (l _ a) (l _ b) (congrArg Prod.fst e) (congrArg Prod.snd e)
  obtain ⟨O, o, e⟩ := em.isOpen_iff.1 (show IsOpen (⋂ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, (φ.ker : Set Y.Q)) from f.isOpen_biInter fun φ h => h)
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o (map_one i ▸ e.ge (Set.mem_iInter₂.2 fun φ _ => one_mem _))
  choose a ha using fun (γ : G) q => n.conj_mem _ ⟨q, rfl⟩ γ
  have ac : ∀ γ, Continuous (a γ) := fun γ => em.continuous_iff.2 (by
    rw [show i ∘ a γ = _ from funext (ha γ)]; exact (continuous_const.mul c).mul continuous_const)
  refine ⟨U, U.isOpen.mem_nhds (one_mem U), fun γ m H h1 h2 V v => ?_⟩
  let z : Y.Q ≃ₜ* Y.Q := ⟨⟨⟨a γ, a γ⁻¹, fun q => j (by simp [ha, mul_assoc]), fun q => j (by simp [ha, mul_assoc])⟩, fun q r => j (by simp [ha, mul_assoc])⟩, ac γ, ac γ⁻¹⟩
  have zi : ∀ k q, i (z^[k] q) = γ ^ k * i q * (γ ^ k)⁻¹ := fun k q => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', show i (z _) = _ from ha γ _, ih, pow_succ']; group
  have zc : ∀ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, ∀ q, φ (z q) = φ q := fun φ h q => φ.eq_iff.2 (Set.mem_iInter₂.1 (e.le (show i _ ∈ O from u (by
    have := mul_mem (U.isNormal'.conj_mem' γ m (i q)) (inv_mem m)
    rw [map_mul, map_inv, show i (z q) = _ from ha γ q]
    simp only [mul_assoc] at this ⊢
    exact this))) φ h)
  obtain ⟨δ, d⟩ := exists_clusterPt_of_compactSpace (map (fun k : ℕ => γ ^ p ^ k) atTop)
  obtain ⟨k, b⟩ := (MapClusterPt.frequently d (p := fun g => δ⁻¹ * g ∈ V) ((continuous_const_mul δ⁻¹).continuousAt.preimage_mem_nhds (by simpa using v))).exists
  refine ⟨k, δ, h1.mem_of_mapClusterPt d (.of_forall fun _ => pow_mem h2 _), ?_, b⟩
  rintro _ ⟨q, rfl⟩
  by_contra t
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (i q)⁻¹ * (δ * i q * δ⁻¹))) fun s =>
    t (by rw [← mul_inv_eq_iff_eq_mul.1 (inv_mul_eq_one.1 (Eq.symm s)).symm])
  obtain ⟨l, s⟩ := Y.pro (W.toOpenSubgroup.comap i c)
  have r := FreeQuotientUniqueCurveFinGen.A.map_iterate_prime_pow_eq_of_pGroup z zc l (Y.Q ⧸ W.toSubgroup.comap i) s (QuotientGroup.mk' (W.toSubgroup.comap i)) (by rw [QuotientGroup.ker_mk']; exact W.isOpen.preimage c)
  refine w ((W.toOpenSubgroup.isClosed.preimage (f := fun g => (i q)⁻¹ * (g * i q * g⁻¹)) (by fun_prop)).mem_of_mapClusterPt d ((eventually_ge_atTop l).mono fun k b => ?_)) rfl
  obtain ⟨b, s⟩ := pow_dvd_pow p b
  have : ∀ b q, QuotientGroup.mk' (W.toSubgroup.comap i) (z^[p ^ l * b] q) = QuotientGroup.mk' _ q := fun b q => by
    induction b with
    | zero => rfl
    | succ b ih => rw [mul_add_one, add_comm, Function.iterate_add_apply, r, ih]
  have := QuotientGroup.eq.1 (this b q).symm
  rwa [Subgroup.mem_comap, map_mul, map_inv, zi, ← s] at this
section
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x : F}
theorem c4_res (H : dsC v D L x) : ∃ S : Set F, S.Finite ∧ ∀ σ : F →+* F, (∀ a ∈ S, σ a = a) → (∀ c : Qb p, ‖c‖ ≤ 1 → v (σ (algebraMap _ _ c) - algebraMap _ _ c) < 1) →
    ∀ a ∈ L, v a ≤ 1 → v (σ a - a) < 1 := by
  obtain ⟨n, f, q, f1, q1, h⟩ := H.exists_finite_model_of_chart
  refine ⟨_, (Set.finite_range f).insert x, fun σ s c a m l => ?_⟩
  have ad : ∀ {a b}, v a < 1 → v b < 1 → v (a + b) < 1 := fun h k => (H.hv _ _).trans_lt (max_lt h k)
  have ml : ∀ {a b}, v a < 1 → v b ≤ 1 → v (a * b) < 1 := fun h k => by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) h k
  let M : Subring F :=
    { carrier := {a | v a ≤ 1 ∧ v (σ a - a) < 1}
      mul_mem' := fun {a b} h k => ⟨(abvValuationSubring v H.hv).mul_mem _ _ h.1 k.1, by
        convert ad (ad (ml h.2 k.2.le) (ml h.2 k.1)) (ml k.2 h.1) using 2
        rw [map_mul]; ring⟩
      one_mem' := by simp
      add_mem' := fun {a b} h k => ⟨(abvValuationSubring v H.hv).add_mem _ _ h.1 k.1, by
        convert ad h.2 k.2 using 2
        rw [map_add]; ring⟩
      zero_mem' := by simp
      neg_mem' := fun {a} h => ⟨by simpa using h.1, by rw [map_neg, ← neg_sub', v.map_neg]; exact h.2⟩ }
  have P : ∀ {a}, a ∈ integralPolynomialRing p x → a ∈ M := mem_of_mem_integralPolynomialRing (p := p) M (fun d e => And.intro ((H.hc d).trans_le e) (c d e)) (And.intro H.sm.1.2.1 (by simp [s x]))
  have dv : ∀ {q a}, isNormOneDenominator p v x q → v a ≤ 1 → q * a ∈ M → a ∈ M := fun {q a} d l m => ⟨l, by
    have k := (P (mem_integralPolynomialRing_of_isNormOneDenominator d)).2
    have e : v (σ q) = 1 := by
      rw [← H.vD d] at k ⊢
      simpa using H.hv.add_eq_right_of_lt v.map_neg k
    have := ad m.2 (ml k (show v (-a) ≤ 1 by simpa using l))
    rwa [map_mul, show σ q * σ a - q * a + (σ q - q) * -a = σ q * (σ a - a) by ring, map_mul, e, one_mul] at this⟩
  obtain ⟨q', d, b⟩ := H.den m l
  obtain ⟨r, r1, e⟩ := h _ b
  exact (dv d l (dv q1 (H.abs_le_one_of_isIntegral_polynomialRing b.2) (e ▸ sum_mem fun j _ => mul_mem (P (r1 j)) ⟨H.abs_le_one_of_isIntegral_polynomialRing (f1 j).2, by simp [s (f j)]⟩))).2
theorem c4_int (σ : F →+* F) {s : Set F} (h : ∀ a ∈ s, σ a ∈ s) {a : F} (m : IsIntegral (Subring.closure s) a) : IsIntegral (Subring.closure s) (σ a) :=
  d3_val.2 fun W e => d3_val.1 m (W.comap σ) fun b k => e (h b k)
theorem c4_lr {W} (w : IsSpecialFibrePoint₂ p v W) (σ : F →+* F) (g : padicAbsGaloisGroup p) (h1 : ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) (h2 : σ x = x) (h3 : ∀ a ∈ L, σ a ∈ L) (h4 : ∀ a, v a ≤ 1 → v (σ a - a) < 1) :
    ∀ a ∈ ModelLocalRing L x W, σ a ∈ ModelLocalRing L x W := fun a ⟨y, m, e, b, b1, b2, b3⟩ => by
  have k : ∀ a ∈ ModelChart L y, σ a ∈ ModelChart L y := fun a o => ⟨h3 a o.1, c4_int σ (by
    rintro _ (rfl | ⟨c, l, rfl⟩)
    · exact .inl (by rcases e with rfl | rfl <;> simp [h2])
    · exact .inr ⟨g c, (isom_bar g c).trans_le l, (h1 c).symm⟩) o.2⟩
  exact ⟨y, m, e, σ b, k b b1, (W.valuation.map_eq_of_sub_lt (b2.symm ▸ valuation_lt_one_of_abv_lt_one w (h4 b (abv_eq_one_of_valuation_eq_one w b2).le))).trans b2, map_mul σ a b ▸ k _ b3⟩
end
end ProPGrothendieck.CurveTowers.C
