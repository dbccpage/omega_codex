import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.AuxiliaryLemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.ThirdLemmas.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open ProPGrothendieck.CurveTowers.F (IsSmoothWithCoordinate kummerBound_le g2_dp)
open ProPGrothendieck.CurveTowers.T.L (section12_lemma19 LocalGaloisTower)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary)
open AbsoluteGrothendieck.L0 (Qb)

theorem continuous_and_map_mul_eq_add_of_mem_homClasses {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {E : P → ℤ_[p]}
    (h : E ∈ GoodReductionTowerFrames.HomClassModule p) : Continuous E ∧ ∀ a b, E (a * b) = E a + E b := by
  refine Submodule.span_induction (p := fun E _ => Continuous E ∧ ∀ a b, E (a * b) = E a + E b)
    (fun E h => h) ⟨continuous_const, fun _ _ => (add_zero _).symm⟩ ?_ ?_ h
  · rintro E G - - ⟨a, b⟩ ⟨c, d⟩
    exact ⟨a.add c, fun x y => by simp only [Pi.add_apply, b, d]; ring⟩
  · rintro r E - ⟨a, b⟩
    exact ⟨continuous_const.mul a, fun x y => by simp only [Pi.smul_apply, b, smul_eq_mul]; ring⟩

theorem sz_inj {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {h : ℕ}
    {a b : Fin h → P} (sf : IsProPSurfaceGroup p a b) {E : P → ℤ_[p]} (cE : Continuous E)
    (aE : ∀ x y, E (x * y) = E x + E y) (ha : ∀ i, E (a i) = 0) (hb : ∀ i, E (b i) = 0) :
    E = 0 := by
  funext d
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  let t : P →* Multiplicative (ZMod (p ^ n)) :=
    MonoidHom.mk' (fun x => ofAdd (PadicInt.toZModPow n (E x))) fun x y => by
      rw [aE, map_add, ofAdd_add]
  have lt : IsLocallyConstant t := ((GoodReductionTowerFrames.isLocallyConstant_padicInt_toZModPow₂ n).comp_continuous cE).comp ofAdd
  have pg : IsPGroup p (Multiplicative (ZMod (p ^ n))) :=
    IsPGroup.of_card (n := n) (by simp [Nat.card_eq_fintype_card, ZMod.card])
  have h1 := (sf.2.2 (Multiplicative (ZMod (p ^ n))) pg (fun _ => 1) (fun _ => 1)
    (by simp [rel])).unique (y₁ := t) (y₂ := 1)
    ⟨lt, funext fun i => by simp [t, ha], funext fun i => by simp [t, hb]⟩
    ⟨IsLocallyConstant.const 1, rfl, rfl⟩
  have h2 := congrArg (fun f : P →* Multiplicative (ZMod (p ^ n)) => (f d).toAdd) h1
  simpa [t] using h2

theorem sz_of (sm : H.InertiaFieldSmooth) : DerivationSlowGrowth := by
  intro p hp X w y O Λ g hΛ rk ε hε
  obtain ⟨ζ, z⟩ := ProPGrothendieck.SenTheoryCharts.exists_compatible_primitiveRoots_prime_pow p
  obtain ⟨Y, ι, c, i, -, lw⟩ := H.exists_local_inertia_pullbackTower O sm z g
  obtain ⟨a, b, sf⟩ := X.sq.2 O p hp.out
  let φ : Λ →ₗ[ℤ_[p]] (Fin (O.toSubgroup.index * (X.g - 1) + 1) → ℤ_[p]) ×
      (Fin (O.toSubgroup.index * (X.g - 1) + 1) → ℤ_[p]) :=
    { toFun := fun E => (E.1 ∘ a, E.1 ∘ b), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have φi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun E h => Subtype.ext
    (sz_inj sf (continuous_and_map_mul_eq_add_of_mem_homClasses (hΛ E.2)).1 (continuous_and_map_mul_eq_add_of_mem_homClasses (hΛ E.2)).2 (fun i => congrFun (congrArg Prod.fst h) i)
      (fun i => congrFun (congrArg Prod.snd h) i))
  have : Module.Finite ℤ_[p] Λ := Module.Finite.of_injective φ φi
  let bs := Module.finBasis ℤ_[p] Λ
  have hb : ∀ k, Continuous (bs k).1 ∧ ∀ x y, (bs k).1 (x * y) = (bs k).1 x + (bs k).1 y :=
    fun k => continuous_and_map_mul_eq_add_of_mem_homClasses (hΛ (bs k).2)
  let ê : Fin (Module.finrank ℤ_[p] Λ) → O.toSubgroup →* Multiplicative ℤ_[p] := fun k =>
    MonoidHom.mk' (fun d => ofAdd ((bs k).1 d)) fun x y => by rw [(hb k).2, ofAdd_add]
  have cê : ∀ k, Continuous (ê k) := fun k => continuous_ofAdd.comp (hb k).1
  have cι : Continuous ι := continuous_induced_rng.2 c
  obtain ⟨s₀, hs₀⟩ := lw.2.1
  have vp := H.val_prime_eq_inv₂ lw.1
  have P0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have key := valuation_pow_mul_derivation_le_on_filtration (T := H.pullbackTower₂ X (O.toSubgroup.subtype.comp ι) c i) z lw.1 lw.2.2.1
    (fun V oV => H.exists_smooth_fixedField_of_isOpen lw oV) rk (fun k => (ê k).comp ι) (fun k => (cê k).comp cι)
    (X := w (X.D s₀)) (w.nonneg _) (fun k j => by
      obtain ⟨y, hy⟩ := H.exists_kummer_root_of_isPrimitiveRoot (O := O) z (cê k) (j + 1)
      refine ⟨y, hy.1, fun d => hy.2 (ι d), ?_⟩
      have hF : y ^ p ^ (j + 1) ∈ fx (Qb p) (H.pullbackTower₂ X (O.toSubgroup.subtype.comp ι) c i).af ⊤ :=
        (section12_lemma19 _ _ _).2 fun d _ => by
          have h1 := hy.2 (ι d)
          show X.T.af (ι d).1 (y ^ p ^ (j + 1)) = _
          rw [map_pow, h1, smul_pow, ← pow_mul, mul_comm, pow_mul, (z (j + 1)).1.pow_eq_one,
            one_pow, one_smul]
      have h2 := kummerBound_le hs₀ hF (pow_ne_zero _ hy.1) 1
      rw [one_mul, one_mul, g2_dp X.D hy.1, map_mul] at h2
      have h3 : w ((p ^ (j + 1) : ℕ) : X.T.KK) = ((p : ℝ)⁻¹) ^ (j + 1) := by
        push_cast; rw [map_pow, vp]
      rw [h3] at h2
      rw [mul_div_assoc, map_mul, vp]
      have h4 : (p : ℝ)⁻¹ * w (X.D y / y)
          = p ^ j * (((p : ℝ)⁻¹) ^ (j + 1) * w (X.D y / y)) := by
        rw [pow_succ, inv_pow]; field_simp
      rw [h4, mul_comm (w (X.D s₀))]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)) hε
  filter_upwards [key] with j hj U dj a' ha
  refine hj a' ((section12_lemma19 _ _ _).2 fun d hd => (tower_mem_fixedField_iff X.T _ _).1 ha _
    ((dj _).2 ⟨(ι d).2, fun E hE => ?_⟩))
  have h1 := congrArg (fun F : Λ => F.1 (ι d)) (bs.sum_repr ⟨E, hE⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul] at h1
  show _ ∣ E (ι d)
  rw [← h1]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_left ?_ _
  have h2 := mem_divisibilityFiltration_iff.1 hd k
  rwa [if_neg (Nat.not_lt_zero _)] at h2
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
