import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
open Filter Topology IsLocalRing
namespace ArtinSoluble.L.Multivectors.Low
open Chars
variable {p : ℕ} [Fact p.Prime] {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]
  [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A}

theorem exists_section (l : G →ₜ* Multiplicative ℤ_[p]) : ∃ s : C(G, G), (∀ g, l (s g) = l g) ∧ ∀ g h, l g = l h → s g = s h := by
  have k : Continuous fun g => ((l g).toAdd : ℤ_[p]).1 := continuous_subtype_val.comp l.continuous
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty k.norm.continuousOn
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_zpow (p := p) a
  let f (g : G) : ℤ_[p] := ⟨(l g).toAdd.1 / (l a).toAdd.1, by rw [norm_div]; exact div_le_one_of_le₀ (ha trivial) (norm_nonneg _)⟩
  have e (x : ℤ_[p]) : (l (s (.ofAdd x))).toAdd = x * (l a).toAdd := PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq (l.comp s).continuous (by fun_prop)) fun n => by rw [← nsmul_eq_mul, ← nsmul_one, ofAdd_nsmul, map_pow, hs, map_pow, toAdd_pow]
  refine ⟨⟨fun g => s (.ofAdd (f g)), s.continuous.comp ((k.div_const _).subtype_mk _)⟩, fun g => (e _).trans (Subtype.ext ?_), fun g h q => by simp [f, q]⟩
  exact div_mul_cancel_of_imp fun z => norm_le_zero_iff.1 (le_trans (ha (Set.mem_univ g)) (norm_le_zero_iff.2 z))

theorem exists_measure (E : Edge p G) (hι : IsPoint ι) {x : E.𝔸 Λ} (hx : x.IsOver) {l : G →ₜ* Multiplicative ℤ_[p]} (hl : ∀ d ∈ E.D, l d = 1) (y : G) :
    ∀ᶠ χ in E.near C, ∃ μ : C(G, C) →L[C] A, ∀ ξ : Chars (Multiplicative ℤ_[p]) C,
      μ (toFn (χ * ξ.comp l)) = ((χ * ξ.comp l) y : C) • E.val ι x (χ * ξ.comp l) := by
  obtain ⟨c, m, b, hb⟩ := hx
  obtain ⟨M, r, h0, h1, H⟩ := hι.exists_forall
  obtain ⟨M', hM⟩ := hι.bdd
  obtain ⟨s, s1, s2⟩ := exists_section l
  filter_upwards [E.eventually_le_pow C h1 (c + 1), E.eventually_nearSet C (c + 1), E.eventually_mul_ball (E.eventually_conv hι c) one_pos] with χ le near conv
  have t0 := norm_pos_iff.2 (E.t_ne_zero near)
  obtain ⟨L, hL⟩ : ∃ L : C(G, C) →L[C] C(G, C), ∀ f g, L f g = χ g * χ⁻¹ (s g) * f (y * s g) :=
    ⟨ContinuousLinearMap.mul C _ (toFn χ * (toFn χ⁻¹).comp s) ∘L ContinuousMap.compCLM C C (.comp (.mulLeft y) s), fun _ _ => rfl⟩
  have M0 : 0 ≤ M := by simpa using H r le_rfl 0 0
  have bd (k) : ‖integCLM (p := p) hM (b k) ∘L L‖ ≤ ‖L‖ * (M * (‖E.t χ‖ ^ (c + 1)) ^ k) := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f =>
    (norm_integ_of_mem (p := p) (h0.trans le) (H _ le) E.D (s := {d | d ∈ E.D ∧ E.ℓ d = 1}) (fun _ h => h.1) (χ := χ) (fun d h => near.2 d h.1 h.2) (L f).continuous
      (fun g => ((L f).norm_coe_le_norm g).trans (L.le_opNorm f))
      (fun d h g => by simp only [hL, s2 (d * g) g (by simp [hl d h]), map_mul, Units.val_mul, mul_assoc]) k _ (hb.mem k)).trans_eq (by ring)
  obtain ⟨μ, hμ⟩ : Summable fun k => (E.t χ ^ (c * k + m))⁻¹ • integCLM (p := p) hM (b k) ∘L L :=
    .of_norm_bounded ((summable_geometric_of_lt_one t0.le (E.norm_t_lt χ)).mul_left (‖L‖ * M / ‖E.t χ‖ ^ m)) fun k => by
      rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity)]
      exact (bd k).trans_eq (by field_simp; ring)
  refine ⟨μ, fun ξ => (hμ.mapL (.apply C A (toFn (χ * ξ.comp l)))).unique ?_⟩
  have e : L (toFn (χ * ξ.comp l)) = ((χ * ξ.comp l) y : C) • toFn (χ * ξ.comp l) := by
    ext g; simp [hL, s1]; field_simp
  refine ((Bdry.Conv.hasSum (conv (ξ.comp l) fun d h => by simp [hl d h]) hb).const_smul _).congr_fun fun k => ?_
  rw [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, e, map_smul, smul_comm,
    show E.t (χ * ξ.comp l) = E.t χ by simp [Edge.t, hl _ E.γ_mem]]
  rfl

theorem val_poly_mul (E : Edge p G) (hι : IsPoint ι) {x : E.𝔸 Λ} (hx : x.IsOver) (P : Polynomial Λ) (g : G) : ∀ᶠ χ in E.near C,
    E.val ι (algebraMap _ _ (P.aeval (Iwasawa.of Λ g)) * x) χ = (P.map ι).eval (algebraMap C A (χ g)) * E.val ι x χ := by
  filter_upwards [E.val_mul hι (Bdry.isOver_algebraMap (P.aeval (Iwasawa.of Λ g))) hx, E.val_algebraMap hι] with χ a b
  rw [a, b, ← hι.evHom_apply (p := p), Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
  congr 2
  exacts [RingHom.ext fun a => ev_algebraMap (p := p) ι a χ, ev_of (p := p) ι g χ]

end ArtinSoluble.L.Multivectors.Low
