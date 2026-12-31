import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Derivations
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.IntegralDerivations
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.FinitelyManyRamifiedPlaces
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DifferentAndSwanConductor
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations FinitelyManyRamifiedPlaces
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H' : Subgroup (GK K)} {s : ClosureValuationSubring K} {χ : GK K → PadicAlgClosureIntegers₅ l}
section D
variable {ka' K' : Type} [Field ka'] [Field K'] [Algebra ka' K'] (hD : DD) (hB : IsFunctionFieldCharPrimeToEll l p ka' K') (φ : K' →+* Cl K) (h : ∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y ↔ ∃ x, y = φ x)
  {v : B.HPlace ka' K'} (hv : s.comap φ = v.1)
include hD hB h
theorem line {t : K'} (ht : B.IsUnif v t) : ∃ δ : Derivation ka' K' K', δ t = 1 ∧ (∀ x ∈ v.1, δ x ∈ v.1) ∧
    ∀ d : Cl K →+ Cl K, (∀ x y, ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ x → ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ y → d (x * y) = x * d y + y * d x) → ∀ x, d (φ x) = φ (δ x) * d (φ t) := by
  obtain ⟨δ, a, b, c⟩ := hD l p ka' K' hB v t ht
  have hφ : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ (φ x) := fun x => fixedBy_of_le bot_le ((h _).2 ⟨x, rfl⟩)
  let _ := φ.toAlgebra
  exact ⟨δ, a, b, fun d hd => c (Cl K) (d.comp φ.toAddMonoidHom) fun x y => (congrArg d (map_mul φ x y)).trans (hd _ _ (hφ x) (hφ y))⟩
include hv
theorem dd {t x : K'} {n : ℤ} (ht : B.IsUnif v t) (e : ∀ δ : Derivation ka' K' K', δ t = 1 → (∀ x ∈ v.1, δ x ∈ v.1) →
    v.1.valuation (δ x) = v.1.valuation t ^ n) : IsOrderOfDifferential H (φ x) s n := by
  intro u d hu hd d1
  obtain ⟨u, rfl⟩ := (h u).1 hu.1
  have hu' := (uf_map_iff_isUnif φ h v hv u).1 hu
  obtain ⟨δ, a, b, c⟩ := line hD hB φ h ht
  obtain ⟨δ', -, b', c'⟩ := line hD hB φ h hu'
  have m : ∀ y ∈ v.1, s.valuation (φ y) ≤ 1 := fun y hy => (s.valuation_le_one_iff _).2 (by rw [← hv] at hy; exact hy)
  have e1 : s.valuation (d (φ t)) = 1 := by
    refine le_antisymm (by rw [c' d hd, d1, mul_one]; exact m _ (b' _ ((v.1.valuation_le_one_iff _).1 ht.1.le))) ?_
    rw [← map_one s.valuation, ← d1, c d hd u, map_mul]
    exact mul_le_of_le_one_left' (m _ (b _ ((v.1.valuation_le_one_iff _).1 hu'.1.le)))
  have := e δ a b
  rw [FunctionFieldLFunctionRoots.valuation_eq_of_isUnif₁₆ v ht hu', ← hv] at this
  rw [c d hd, map_mul, e1, mul_one, (comap_valuation_eq_zpow_iff _ _ _ _ _).1 this]
theorem exists_derivation_ne_zero_of_order {x : K'} {n n' : ℤ} (a : IsOrderOfDifferential H (φ x) s n) (b : ¬ IsOrderOfDifferential H (φ x) s n') : ∃ δ : Derivation ka' K' K', δ x ≠ 0 := by
  by_contra e
  push Not at e
  refine b fun u d hu hd d1 => ?_
  have := a u d hu hd d1
  obtain ⟨u, rfl⟩ := (h u).1 hu.1
  have hu' := (uf_map_iff_isUnif φ h v hv u).1 hu
  obtain ⟨δ, -, -, c⟩ := line hD hB φ h hu'
  rw [c d hd, e, map_zero, zero_mul, map_zero] at this
  exact absurd this.symm (zpow_ne_zero _ (by simpa using BoundedPoleProjection.ne0 hu'))
end D
theorem ft (y : Cl K) : ProductFormulaTraceTheory.IsSeparableFixedBy ⊤ y ↔ ∃ x, y = algebraMap K (Cl K) x :=
  ⟨fun h => (mem_range_algebraMap_of_fixedBy_top h).imp fun _ e => e.symm, by rintro ⟨x, rfl⟩; exact ⟨isSeparable_algebraMap x, fun g _ => g.commutes x⟩⟩
theorem isOrderOfDifferential_act_of_mem {g : GK K} (hg : g ∈ H) {y : Cl K} (hy : ProductFormulaTraceTheory.IsSeparableFixedBy H y) {n : ℤ} (h : IsOrderOfDifferential H y s n) : IsOrderOfDifferential H y (act g s) n := by
  intro t d ht hd d1
  have b : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ x → ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ (g x) := fun x hx => fixedBy_apply_of_normalizes (by simp) hx
  have := h t (((g⁻¹ : GK K) : Cl K →+ Cl K).comp (d.comp (g : Cl K →+ Cl K))) (uf_of_uf_act hg ht)
    (fun x y hx hy => by simp [hd _ _ (b x hx) (b y hy)]) (by simp [ht.1.2 g hg, d1])
  rw [act_valuation_eq_zpow_iff, ht.1.2 _ (H.inv_mem hg)]
  simpa [hy.2 g hg] using this
def kk (H : Subgroup (GK K)) (s : ClosureValuationSubring K) : ℤ := epsilon fun k => ∀ t, IsUniformizerFixedBy ⊤ s t → IsOrderOfDifferential H t s k
def swanConductorAt (p : ℕ) (H : Subgroup (GK K)) (χ : GK K → PadicAlgClosureIntegers₅ l) (s : ClosureValuationSubring K) : ℕ := sInf {n | HasConductorAtMost p H χ s (n + 1)}
def aa (l p : ℕ) [Fact l.Prime] (Rr : ValuationSubringSet K) : CharacterExponentFunction l K := fun H χ s => if s ≠ ⊤ ∧ below s ∈ Rr then swanConductorAt p H χ s + 1 + kk H s else 0
theorem kk_act_of_mem {g : GK K} (hg : g ∈ H) : kk H (act g s) = kk H s := by
  have : ∀ g ∈ H, ∀ s k, (∀ t, IsUniformizerFixedBy ⊤ s t → IsOrderOfDifferential H t s k) → ∀ t, IsUniformizerFixedBy ⊤ (act g s) t → IsOrderOfDifferential H t (act g s) k := fun g hg s k h t ht =>
    isOrderOfDifferential_act_of_mem hg (fixedBy_of_le le_top ht.1) (h t (uf_of_uf_act trivial ht))
  unfold kk; congr 1; funext k
  exact propext ⟨fun h => act_inv g s ▸ this _ (H.inv_mem hg) _ k h, this g hg s k⟩
theorem swanConductor_act {g : GK K} (hg : g ∈ H) : swanConductorAt p H χ (act g s) = swanConductorAt p H χ s := by
  have : ∀ s', (∃ g' ∈ H, act g' (act g s) = s') ↔ ∃ g' ∈ H, act g' s = s' := fun s' =>
    ⟨(eqv H).trans ⟨g, hg, rfl⟩, (eqv H).trans ((eqv H).symm ⟨g, hg, rfl⟩)⟩
  simp only [swanConductorAt, HasConductorAtMost, this, below_act]
theorem conductorBound_mono {n n' : ℕ} (h : HasConductorAtMost p H χ s n) (hn : n ≤ n') : HasConductorAtMost p H χ s n' := by
  obtain ⟨a, Z, N, b, c, d, e⟩ := h
  refine ⟨a.trans hn, Z, N, b, c, d, fun y c' hy h0 h => e y c' hy h0 fun s' t u v => ⟨(h s' t u v).1, fun z => ((h s' t u v).2 z).trans ?_⟩⟩
  exact pow_le_pow_right_of_le_one' v.2.1.le (by split_ifs <;> omega)
theorem wildInertiaOver_mono {Z Z' : ValuationSubringSet K} (h : Z ⊆ Z') : WildInertiaOver p Z ⊆ WildInertiaOver p Z' := fun _ ⟨⟨s, a, b, c⟩, d⟩ => ⟨⟨s, a, h b, c⟩, d⟩
variable (hD : DD) (hF : DifferentInCovers) (hB : IsFunctionFieldCharPrimeToEll l p ka K)
include hD hF hB
theorem kk_spec₂ (h : IsOpenGaloisSubgroup₂ H) (hs : s ≠ ⊤) : 0 ≤ kk H s ∧ (∀ y n n', ProductFormulaTraceTheory.IsSeparableFixedBy ⊤ y → IsOrderOfDifferential ⊤ y s n → (IsOrderOfDifferential H y s n' ↔ n' = ee H s * n + kk H s)) ∧
    (WildInertiaOver p {below s} ⊆ H → kk H s + 1 = ee H s) ∧ (∃ t, IsUniformizerFixedBy ⊤ s t ∧ ∀ n, IsOrderOfDifferential H t s n ↔ n = kk H s) ∧
    ∀ t t', IsUniformizerFixedBy ⊤ s t → IsUniformizerFixedBy H s t' → s.valuation t = s.valuation t' ^ ee H s := by
  have := hB.2.2.1
  obtain ⟨⟨t, ht⟩, a⟩ := hF l p ka K hB ⊤ s isOpen_univ hs
  obtain ⟨k, a, b, c⟩ := a H le_top _ h ee_eq_ee_mul_ee_top
  obtain ⟨v, hv⟩ := exists_place_eq_below (ka := ka) hs
  have z : ∀ t, IsUniformizerFixedBy ⊤ s t → ∀ n, IsOrderOfDifferential H t s n ↔ n = k := fun t ht n => by
    obtain ⟨u, rfl⟩ := (ft t).1 ht.1
    simpa using a _ 0 n ht.1 (dd hD hB _ ft hv.symm ((uf_map_iff_isUnif _ ft v hv.symm u).1 ht) fun δ e _ => by simp [e])
  have e : kk H s = k := (z t ht _).1 (epsilon_spec (p := fun k => ∀ t, IsUniformizerFixedBy ⊤ s t → IsOrderOfDifferential H t s k) ⟨k, fun t ht => (z t ht k).2 rfl⟩ t ht)
  rw [e]
  exact ⟨by omega, a, fun w => by exact_mod_cast b fun g hg => w hg.2, ⟨t, ht, z t ht⟩, c⟩
theorem ta (hN : TameCoverNormBound) (E : LocalFrobeniusFacts p K) (Rr : ValuationSubringSet K) : IsTamelyMultiplicativeExponent p Rr (aa l p Rr) := by
  refine fun H χ h hχ => ⟨fun g hg s => ?_, fun s hs => by_contra fun e => hs (if_neg e), fun H' hl χ' h' hχ' hw s => ?_⟩
  · have : act g s ≠ ⊤ ↔ s ≠ ⊤ := ⟨fun e => act_inv g s ▸ act_ne g⁻¹ e, act_ne g⟩
    simp only [aa, this, below_act, kk_act_of_mem hg, swanConductor_act hg]
  unfold aa
  split_ifs with hs
  swap
  · simp
  obtain ⟨e, he⟩ : ∃ e, ee H' s = e * ee H s := ⟨_, ramificationIdx_eq_relIndex_mul hl⟩
  have e0 : e ≠ 0 := fun z => (E H' h' s hs.1).2.2.1 (by simp [he, z])
  have hw' : ∀ g ∈ H, g ∈ WildInertiaOver p {below s} → g ∈ H' ∧ χ' g = χ g := fun g hg w => hw g hg (wildInertiaOver_mono (by simpa using hs.2) w)
  have nt := fun n => hN l p ka K hB H H' χ χ' s e n hl h' hs.1 hχ hχ' hw' he
  obtain ⟨k, a, b, -⟩ := (hF l p ka K hB H s h hs.1).2 H' hl e h' he
  have k1 : (k : ℤ) + 1 = e := by exact_mod_cast b fun g hg => (hw' g hg.1 hg.2).1
  have k2 : kk H' s = e * kk H s + k := by
    obtain ⟨t, ht, z⟩ := (kk_spec₂ hD hF hB (H := ⊤) isOpen_univ hs.1).2.2.2.1
    have z0 : kk ⊤ s + 1 = ee ⊤ s := (kk_spec₂ hD hF hB (H := ⊤) isOpen_univ hs.1).2.2.1 fun _ _ => trivial
    have z1 : IsOrderOfDifferential ⊤ t s 0 := (z 0).2 (by simpa [ee, eq_comm] using z0)
    have := (a t _ _ (fixedBy_of_le le_top ht.1) (((kk_spec₂ hD hF hB h hs.1).2.1 t 0 _ ht.1 z1).2 rfl)).1 (((kk_spec₂ hD hF hB h' hs.1).2.1 t 0 _ ht.1 z1).2 rfl)
    simpa using this
  have k3 : swanConductorAt p H' χ' s = e * swanConductorAt p H χ s := by
    by_cases x : {n | HasConductorAtMost p H χ s (n + 1)}.Nonempty
    · have m := (nt _).1 (Nat.sInf_mem x)
      refine le_antisymm (Nat.sInf_le m) (not_lt.1 fun y => ?_)
      have m' : HasConductorAtMost p H' χ' s (swanConductorAt p H' χ' s + 1) := Nat.sInf_mem (s := {n | HasConductorAtMost p H' χ' s (n + 1)}) ⟨_, m⟩
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := swanConductorAt p H χ s) fun z => by simp [z] at y
      have : swanConductorAt p H χ s ≤ n := Nat.sInf_le ((nt n).2 (conductorBound_mono m' (by rw [hn] at y; exact y)))
      omega
    · have x' : ¬ {n | HasConductorAtMost p H' χ' s (n + 1)}.Nonempty := fun ⟨n, hn⟩ => x ⟨n, (nt n).2 (conductorBound_mono hn (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero e0)))⟩
      rw [Set.not_nonempty_iff_eq_empty] at x x'
      simp [swanConductorAt, x, x']
  rw [k2, k3, he]
  push_cast
  linear_combination (ee H s : ℤ) * k1
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DifferentAndSwanConductor
