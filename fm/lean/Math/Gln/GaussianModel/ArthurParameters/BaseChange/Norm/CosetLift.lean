import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.ContractingCoset

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Norms
open NumberField Chevalley Module
open GaussianFoundations.Ideles (Place)
open DoubleCoset (doubleCoset)
open scoped Pointwise
variable {ι n E F : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] {v : Place E} {w : Place F} (c : Convenient v w) (θ : Gal(F/E)) (M : ℕ) (μ : ι → ℤ) (z : ι → (w.adicCompletion F)ˣ)

structure Data : Prop where
  ne : θ ≠ 1
  good : Good (θ : F →+* F) (finrank E F) M
  contracts : Contracts C μ
  sep (a b) : G.wt a ⬝ᵥ μ = G.wt b ⬝ᵥ μ → G.wt a = G.wt b
  order : HasOrder μ z

local notation "J" => Chevalley.mapPoints G (localMap _ (Convenient.below_eq c))
local notation "Θ" => Chevalley.mapPoints G (localMap _ (Convenient.below_aut θ c))
local notation "D" => doubleCoset (toral G (Convenient.norm c ∘ z)) (radical G v) (radical G v)
local notation "D'" => doubleCoset (toral G z) (radical G w) (radical G w)

theorem aut_up (g) : Θ (J g) = J g := by
  rw [← G.component_place v g, ← component_map, ← component_map]; exact congrArg _ (twist_extend G θ _)

namespace Data
variable {G θ M μ z} (h : Data G θ M μ z)
include h

theorem map_norm (x) : localMap _ c.below_eq (c.norm x) = twistedNorm (localMap _ (c.below_aut θ)) x.1 (finrank E F) := by
  rw [c.map_norm, prod_aut c.prime h.ne, twistedNorm_eq_prod, ← Arithmetic.ev_adeleAt x.1]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← ev_adeleMap, ← (Function.Semiconj.iterate_right (ev_adeleMap (c.below_aut θ)) k).eq, iterate_adeleMap]
  congr 3; ext; simp

theorem twistedNorm_toral (y) : twistedNorm Θ (toral G y) (finrank E F) = J (toral G (c.norm ∘ y)) := by
  let σ := (Units.map (localMap _ (c.below_aut θ)).toMonoidHom).compLeft ι
  rw [← map_twistedNorm (toral G) (θ := σ) (fun _ => (map_toral ..).symm), map_toral]
  exact congrArg _ (funext fun i => Units.ext ((map_twistedNorm ((Units.coeHom _).comp (Pi.evalMonoidHom (fun _ => (w.adicCompletion F)ˣ) i)) (θ := σ)
    (fun _ => rfl) y _).trans (h.map_norm c (y i)).symm))

theorem order_norm : HasOrder (w.asIdeal.inertiaDeg (𝓞 E) • μ) (c.norm ∘ z) := fun i => by
  rw [Function.comp, c.val_norm, h.order, ← WithZero.exp_nsmul, smul_neg]; rfl

theorem contracts_norm : Contracts C (w.asIdeal.inertiaDeg (𝓞 E) • μ) := fun i => by
  rw [dotProduct_smul]; exact nsmul_pos (h.contracts i) (Ideal.inertiaDeg_pos ..).ne'

omit h in
theorem norm_mem {t} (m : toral G t ∈ radical G w) : toral G (c.norm ∘ t) ∈ radical G v :=
  toral_mem.2 fun i => mem_ones.2 (Valued.toNormedField.norm_lt_one_iff.2 (c.norm_sub_one (Valued.toNormedField.norm_lt_one_iff.1 (toral_mem.1 m i).2)))

theorem separates {s t} (p : toral G s ∈ radical G w) (q : toral G t ∈ radical G w) : Separates G (c.norm ∘ (z * s)) (c.norm ∘ (z * t)) := by
  rw [map_comp_mul, map_comp_mul]
  exact ((h.order_norm c).mul (norm_mem c p)).separates ((h.order_norm c).mul (norm_mem c q)) fun a b e => h.sep a b <| by
    rwa [dotProduct_smul, dotProduct_smul, nsmul_right_inj (Ideal.inertiaDeg_pos ..).ne'] at e

theorem mem_twisted {x} : x ∈ D' ↔ ∃ g ∈ radical G w, ∃ t, toral G t ∈ radical G w ∧ g * x * (Θ g)⁻¹ = toral G (z * t) :=
  h.order.mem_coset h.contracts (h.order.separates h.order h.sep) (norm_localMap_self _) (θ' := localMap _ (c.below_aut θ) ^ (finrank E F - 1))
    fun x => congr($(mul_pow_sub_one c.prime.ne_zero (localMap _ (c.below_aut θ))) x).trans ((h.good.isTame _).order x)

theorem mem_coset {x} : x ∈ D ↔ ∃ g ∈ radical G v, ∃ t, toral G t ∈ radical G w ∧ g * x * g⁻¹ = toral G (c.norm ∘ (z * t)) := by
  refine ((h.order_norm c).mem_coset h.contracts_norm (by simpa only [mul_one] using h.separates c (s := 1) (t := 1) (by simp) (by simp))
    (θ := .id _) (θ' := .id _) (fun _ => rfl) fun _ => rfl).trans (exists_congr fun g => and_congr_right' ?_)
  simp only [map_comp_mul]
  refine ⟨fun ⟨t, m, e⟩ => ?_, fun ⟨t, m, e⟩ => ⟨_, norm_mem c m, e⟩⟩
  obtain ⟨p, lt, co⟩ := (h.good.isTame (c.below_aut θ)).exists_char
  choose r mr er using fun i => exists_root_ones ((localMap_lt_one c.below_eq).1 (by rwa [map_natCast])) c.prime.pos co (toral_mem.1 m i)
  obtain ⟨s, hs⟩ : ∃ s, J (toral G r) = toral G s := ⟨_, map_toral ..⟩
  refine ⟨s, hs ▸ (map_mem_radical _).2 (toral_mem.2 mr), e.trans ?_⟩
  rw [map_mul, map_mul, mul_right_inj, ← (mapPoints_injective (localMap _ c.below_eq).injective).eq_iff, ← h.twistedNorm_toral, ← hs, twistedNorm_fixed Θ (aut_up G c θ _),
    ← map_pow, ← map_pow, show r ^ finrank E F = t from funext er]

theorem twistedNorm_conj (g x) : twistedNorm Θ (g * x * (Θ g)⁻¹) (finrank E F) = g * twistedNorm Θ x (finrank E F) * g⁻¹ := by
  rw [Change.twistedNorm_conj, iterate_mapPoints_eq G (h.good.isTame _).order]

theorem isSplit {x} (m : x ∈ D) {g y} (s : SemiconjBy g (J x) y) : IsSplit G (localMap _ (c.below_aut θ)) y := by
  obtain ⟨k, -, t, mt, e⟩ := (h.mem_coset c).1 m
  refine ⟨_, (h.separates c mt mt).map (localMap _ c.below_eq), fun i => ?_, _,
    map_toral G (localMap _ c.below_eq) _ ▸ s.mul_left ((e ▸ SemiconjBy.conj_mk k x).inv_symm_left.map J)⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, Function.comp, h.map_norm]
  exact ((z * t) i).isUnit.mul_left_cancel ((twistedNorm_semiconj _ ((h.good.isTame _).order _)).trans (mul_comm ..))

theorem exists_norm {x} (m : x ∈ D') : ∃ g, ∃ y ∈ D, g * twistedNorm Θ x (finrank E F) * g⁻¹ = J y := by
  obtain ⟨g, -, t, mt, e⟩ := (h.mem_twisted c).1 m
  exact ⟨g, toral G (c.norm ∘ (z * t)), (h.mem_coset c).2 ⟨1, one_mem _, t, mt, by simp⟩, by rw [← h.twistedNorm_conj c, e, h.twistedNorm_toral c]⟩

set_option maxHeartbeats 500000 in
theorem exists_lift {x} (m : x ∈ D) : ∃ δ, twistedNorm Θ δ (finrank E F) = J x ∧ ∀ g', g' * δ * (Θ g')⁻¹ ∈ D' ↔ ∃ g, g' * (J g)⁻¹ ∈ radical G w ∧ g * x * g⁻¹ ∈ D := by
  obtain ⟨k, -, t, mt, e⟩ := (h.mem_coset c).1 m
  suffices ∀ g', g' * toral G (z * t) * (Θ g')⁻¹ ∈ D' ↔ ∃ g, g' * (J g)⁻¹ ∈ radical G w ∧ g * toral G (c.norm ∘ (z * t)) * g⁻¹ ∈ D from
    ⟨J k⁻¹ * toral G (z * t) * (Θ (J k⁻¹))⁻¹, by rw [h.twistedNorm_conj c, h.twistedNorm_toral c, ← e]; simp [mul_assoc], fun g' => by
      have := this (g' * J k⁻¹)
      rw [← e] at this
      rw [(mul_right_surjective k).exists]
      simpa only [map_mul, map_inv, mul_inv_rev, mul_assoc] using this⟩
  have key {g s} (ms : toral G s ∈ radical G w) (e : g * J (toral G (c.norm ∘ (z * t))) * g⁻¹ = J (toral G (c.norm ∘ (z * s)))) : ∃ y, toral G y = g :=
    ((h.separates c mt ms).map (localMap _ c.below_eq)).exists_toral (by rwa [mul_inv_eq_iff_eq_mul, map_toral, map_toral] at e)
  refine fun g' => (h.mem_twisted c).trans ⟨fun ⟨a, ma, s, ms, e⟩ => ?_, fun ⟨g, mg, m⟩ => ?_⟩
  · replace e : a * g' * toral G (z * t) * (Θ (a * g'))⁻¹ = toral G (z * s) := by simpa only [map_mul, mul_inv_rev, mul_assoc] using e
    obtain ⟨y, hy⟩ := key (g := a * g') ms (by rw [← h.twistedNorm_toral c, ← h.twistedNorm_conj c, e, h.twistedNorm_toral c])
    rw [← hy, (commute_toral ..).eq, mul_assoc, map_mul, map_mul, mul_assoc, mul_right_inj, map_toral, ← div_eq_mul_inv, ← map_div] at e
    rw [← e, mul_mem_cancel_left mt, toral_mem] at ms
    have (i : ι) : ∃ x : (v.adicCompletion E)ˣ, Units.map (localMap _ c.below_eq : _ →* _) x / y i ∈ ones w := by
      obtain ⟨x, fix, near⟩ := (h.good.isTame (c.below_aut θ)).exists_near (y := y i) (div_mem_comm_iff.1 (ms i))
      obtain ⟨x, rfl⟩ := c.exists_below (x := x) fun σ => by
        obtain ⟨k, rfl⟩ := (generates c.prime h.ne).2.2 σ
        induction k with
        | zero => exact (congrArg _ fix.symm).trans ((c.aut_aut ..).trans fix)
        | succ k ih => exact (c.aut_aut (θ ^ k) θ x).symm.trans (by rw [fix, ih])
      exact ⟨.mk0 x (by rintro rfl; simp at near), mem_ones.2 (by rwa [Units.val_div_eq_div_val])⟩
    choose x hx using this
    refine ⟨toral G x, (mul_mem_cancel_left ma).1 ?_, (h.mem_coset c).2 ⟨1, one_mem _, t, mt, by rw [(commute_toral ..).mul_inv_cancel]; simp⟩⟩
    rw [← mul_assoc, ← hy, map_toral, ← div_eq_mul_inv, ← map_div]
    exact toral_mem.2 fun i => div_mem_comm_iff.1 (hx i)
  · obtain ⟨a, ma, s, ms, e⟩ := (h.mem_coset c).1 m
    obtain ⟨y, hy⟩ := key (g := J (a * g)) ms (by rw [← e]; simp only [map_mul, map_inv, mul_inv_rev, mul_assoc])
    refine ⟨_, mul_mem ((map_mem_radical c.below_eq).2 ma) (inv_mem mg), t, mt, .trans ?_ (commute_toral G y _).mul_inv_cancel⟩
    simp only [hy, map_mul, map_inv, aut_up G c, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem relIndex : (ConjAct.toConjAct (toral G (c.norm ∘ z)) • radical G v).relIndex (radical G v) = (ConjAct.toConjAct (toral G z) • radical G w).relIndex (radical G w) := by
  have := c.liesOver
  rw [← Nat.cast_inj (R := ℂ), (h.order_norm c).relIndex h.contracts_norm, h.order.relIndex h.contracts, ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal]
  simp [← Finset.mul_sum, zpow_mul]

end Data
end ArthurParameters.Change.Norms
