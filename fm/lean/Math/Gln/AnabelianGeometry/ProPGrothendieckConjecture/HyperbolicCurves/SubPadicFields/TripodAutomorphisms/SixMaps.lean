import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TameInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CharacterComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.RootsOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.RationalFunctionGenerator.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.MarkedLine AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {V : ValuationSubring Ω} {t x : Ω}
theorem valuation_eq_one_iff_mem_and_inv_mem₁₀ {F : Type} [Field F] {V : ValuationSubring F} {y : F} (z : y ≠ 0) : V.valuation y = 1 ↔ y ∈ V ∧ y⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa)), le_antisymm_iff]
theorem valuation_mul_one_sub_eq_one_iff : V.valuation (t * (1 - t)) = 1 ↔ V.valuation t = 1 ∧ V.valuation (1 - t) = 1 := by
  rw [map_mul]
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, mul_one]⟩
  rcases lt_trichotomy (V.valuation t) 1 with l | l | l
  · rw [V.valuation.map_one_sub_of_lt l, mul_one] at h
    exact absurd h l.ne
  · exact ⟨l, by rwa [l, one_mul] at h⟩
  · rw [V.valuation.map_sub_eq_of_lt_right (by rwa [map_one])] at h
    exact absurd h (one_lt_mul'' l l).ne'
theorem valuation_affine_lt_one_iff (v : IsPlaceTrivialOnConstants K V) {e : K} (l : V.valuation (t - algebraMap K Ω e) < 1) (a b : K) :
    V.valuation (a • t + algebraMap K Ω b) ≤ 1 ∧ (V.valuation (a • t + algebraMap K Ω b) < 1 ↔ a * e + b = 0) := by
  have c := fun a => (V.valuation_le_one_iff _).2 (v.2 _ (isAlgebraic_algebraMap (R := K) a))
  have m : V.valuation (algebraMap K Ω a * (t - algebraMap K Ω e)) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left' (c a)).trans_lt l
  rw [show a • t + algebraMap K Ω b = algebraMap K Ω a * (t - algebraMap K Ω e) + algebraMap K Ω (a * e + b) by simp [Algebra.smul_def]; ring]
  refine ⟨V.valuation.map_add_le m.le (c _), fun o => ?_, fun o => by simpa [o] using m⟩
  exact (map_eq_zero _).1 (isAlgebraic_eq_zero_of_valuation_lt_one v (isAlgebraic_algebraMap _) (by simpa using V.valuation.map_sub_lt o m))
theorem transcendental_inv_and_one_sub (h : Transcendental K t) : t ≠ 0 ∧ Transcendental K t⁻¹ ∧ Transcendental K (1 - t) :=
  ⟨fun o => h (o ▸ isAlgebraic_zero), mt IsAlgebraic.inv_iff.1 h, fun o => h (by simpa using isAlgebraic_one.sub o)⟩
theorem adjoin_inv_and_one_sub_eq (e : K⟮t⟯ = L) : K⟮t⁻¹⟯ = L ∧ K⟮1 - t⟯ = L := by
  subst e
  have a : ∀ t : Ω, K⟮t⁻¹⟯ ≤ K⟮t⟯ := fun t => adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K t))
  have b : ∀ t : Ω, K⟮1 - t⟯ ≤ K⟮t⟯ := fun t => adjoin_simple_le_iff.2 (sub_mem (one_mem _) (mem_adjoin_simple_self K t))
  exact ⟨(a t).antisymm (by simpa using a t⁻¹), (b t).antisymm (by simpa using b (1 - t))⟩
theorem exists_conj_algEquiv_of_mapsTo (θ : Ω ≃ₐ[K] Ω) (m : ∀ y ∈ L, θ y ∈ L) (s : Ω ≃ₐ[L] Ω) : ∃ r : Ω ≃ₐ[L] Ω, (∀ y, θ (r y) = s (θ y)) ∧ (s ∈ Ge L → r ∈ Ge L) :=
  ⟨.ofRingEquiv (f := (θ.toRingEquiv.trans s.toRingEquiv).trans θ.symm.toRingEquiv) fun y => θ.symm_apply_eq.2 (s.commutes ⟨_, m _ y.2⟩), fun _ => θ.apply_symm_apply _,
    fun g => (mem_Ge_iff_fixes_algebraic _ _).2 fun _ a => θ.symm_apply_eq.2 ((mem_Ge_iff_fixes_algebraic _ _).1 g _ (a.algHom θ.toAlgHom))⟩
variable (p : ℕ) [Fact p.Prime] [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] (h : Transcendental K t) (e : K⟮t⟯ = L)
include h e
theorem exists_inertia_moving_root_of_coordinate : (∀ a : K, ∃ V, IsPlaceTrivialOnConstants K V ∧ V.valuation (t - algebraMap K Ω a) < 1) ∧ ∀ r, r ^ p = t → (∀ V, IsPlaceTrivialOnConstants K V → V.valuation t < 1 → ∃ s : Ge L, FinitelyGeneratedFields.In V s.1 ∧ s.1 r ≠ r) ∧
    ∀ C, (∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → V.valuation t = 1) → ∀ s ∈ NuS L C Set.univ, s.1 r = r := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨ζ, z⟩ := (rootsOfUnity_holds p Ω).1
  have m : t ∈ L := e ▸ mem_adjoin_simple_self K t
  obtain ⟨a, -, b⟩ := kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ rootsOfUnity_holds p K Ω L ⟨t, m⟩ ζ e (fun o => h (isAlgebraic_iff.1 o :)) z
  refine ⟨fun c => (b _ (isAlgebraic_algebraMap c)).1, fun r f => ⟨fun V v l => ?_, fun C c s o => ?_⟩⟩
  · obtain ⟨s, i, k⟩ := ((b 0 isAlgebraic_zero).2 V v (by simpa using l)).2.1 1
    refine ⟨s, i, fun o => (z 1).1.ne_one (by simpa using (Fact.out : p.Prime).one_lt) ?_⟩
    rw [k 1 r (by simpa using f), ((rootsOfUnity_holds p Ω).2 _ z).1] at o
    exact (mul_eq_right₀ fun n => (transcendental_inv_and_one_sub h).1 (by rw [← f, n, zero_pow (NeZero.ne p)])).1 o
  · obtain ⟨l, l1, l2, l3⟩ := a t (transcendental_inv_and_one_sub h).1 fun s => s.1.commutes ⟨t, m⟩
    have : l s = 1 := maxProPUnramifiedKernel_le_ker_of_inertia_trivial l l1 (fun V v o => l3 V v (c V v o)) (Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 o U ⟨u.1, u.2.1, fun _ _ _ => trivial, u.2.2.2⟩)
    simpa using (l2 s 0).2 (by simp [this]) 1 r (by simpa using f)
include p in
theorem mem_anharmonic_orbit_of_valuation_eq_one (g : K⟮x⟯ = L) (u : ∀ V, IsPlaceTrivialOnConstants K V → V.valuation (t * (1 - t)) = 1 → V.valuation (x * (1 - x)) = 1) :
    x ∈ ({t, 1 - t, t⁻¹, 1 - t⁻¹, (1 - t)⁻¹, (1 - t⁻¹)⁻¹} : Set Ω) := by
  obtain ⟨a, b, c, d, n, q⟩ := AbsoluteGenusZero.metabelianQuotients_holds₄ K Ω t x h (e.trans g.symm)
  have A : ∀ y : K, y ≠ 0 → y ≠ 1 → a * y + b ≠ 0 ∧ c * y + d ≠ 0 ∧ (c - a) * y + (d - b) ≠ 0 := fun y y0 y1 => by
    obtain ⟨V, v, l⟩ := (exists_inertia_moving_root_of_coordinate p h e).1 y
    have k := valuation_affine_lt_one_iff v l
    obtain ⟨u1, u2⟩ := valuation_mul_one_sub_eq_one_iff.1 (u V v (valuation_mul_one_sub_eq_one_iff.2 ⟨by simpa using (k 1 0).1.eq_of_not_lt (mt (k 1 0).2.1 (by simpa)),
      by simpa [neg_add_eq_sub] using (k (-1) 1).1.eq_of_not_lt (mt (k (-1) 1).2.1 (by grind))⟩))
    have e1 : a * y + b = 0 ↔ c * y + d = 0 := by rw [← (k ..).2, ← (k ..).2, ← q, map_mul, u1, one_mul]
    have e2 : (c - a) * y + (d - b) = 0 ↔ c * y + d = 0 := by
      rw [← (k ..).2, ← (k ..).2, show (c - a) • t + algebraMap K Ω (d - b) = (1 - x) * (c • t + algebraMap K Ω d) by rw [sub_mul, q, sub_smul, map_sub]; ring, map_mul, u2, one_mul]
    grind
  have B : ∀ α β : K, (∀ y : K, y ≠ 0 → y ≠ 1 → α * y + β ≠ 0) → algebraMap K Ω α = 0 ∨ algebraMap K Ω β = 0 ∨ algebraMap K Ω (α + β) = 0 := fun α β o => by
    simp only [map_eq_zero]
    by_contra! w
    exact o (-β / α) (by grind) (by grind) (by grind)
  have b1 := B _ _ fun y i j => (A y i j).1
  have b2 := B _ _ fun y i j => (A y i j).2.1
  have b3 := B _ _ fun y i j => (A y i j).2.2
  replace n := (algebraMap K Ω).injective.ne n
  simp only [map_add, map_sub, map_mul, Algebra.smul_def] at b1 b2 b3 n q
  generalize algebraMap K Ω a = a, algebraMap K Ω b = b, algebraMap K Ω c = c, algebraMap K Ω d = d at *
  have t0 := (transcendental_inv_and_one_sub h).1
  have t1 := (transcendental_inv_and_one_sub (transcendental_inv_and_one_sub h).2.2).1
  have : x = t ∨ x = 1 - t ∨ x * t = 1 ∨ x * t = t - 1 ∨ x * (1 - t) = 1 ∨ x * (t - 1) = t := by
    rcases b1 with b1 | b1 | b1 <;> rcases b2 with b2 | b2 | b2 <;> rcases b3 with b3 | b3 | b3 <;> grind
  have i := mul_inv_cancel₀ t0
  exact this.imp_right (.imp_right (.imp eq_inv_of_mul_eq_one_left (.imp (fun o => by linear_combination t⁻¹ * o + (1 - x) * i) (.imp eq_inv_of_mul_eq_one_left
    fun o => eq_inv_of_mul_eq_one_left (by linear_combination t⁻¹ * o + (1 - x) * i)))))
end ProPGrothendieck.HyperbolicCurves
