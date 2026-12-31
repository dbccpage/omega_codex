import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryExistence
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscSeries
noncomputable section
namespace ArtinSoluble.C.Spread
open P Filter MvPolynomial

variable {Λ R R' α : Type} {N r : α → Type} [CommRing Λ] [CommRing R] [CommRing R'] [∀ a, Fintype (r a)]
  {Φ : MvPolynomial (Σ a, N a) Λ}

abbrev rows {r N : Type} (m : r → N → R) : Submodule R (N → R) := .span R (Set.range m)

variable (Φ) in
def Van (φ : Λ →+* R) (W : ∀ a, Submodule R (N a → R)) : Prop :=
  ∀ x : ∀ a, N a → R, (∀ a, x a ∈ W a) → Φ.eval₂ φ (fun j => x j.1 j.2) = 0

variable (Φ) in
def generic (φ : Λ →+* R) (m : ∀ a, r a → N a → R) : MvPolynomial (Σ a, r a) R :=
  Φ.eval₂ (MvPolynomial.C.comp φ) fun j => ∑ i, X ⟨j.1, i⟩ * .C (m j.1 i j.2)

theorem map_generic (f : R →+* R') (φ : Λ →+* R) (m : ∀ a, r a → N a → R) :
    (generic Φ φ m).map f = generic Φ (f.comp φ) fun a i j => f (m a i j) := by
  induction Φ using MvPolynomial.induction_on <;> simp_all [generic]

theorem van_iff [IsDomain R] [Infinite R] (φ : Λ →+* R) (m : ∀ a, r a → N a → R) :
    Van Φ φ (fun a => rows (m a)) ↔ generic Φ φ m = 0 := by
  have e (t) : (generic Φ φ m).eval t = Φ.eval₂ φ fun j => (∑ i, t ⟨j.1, i⟩ • m j.1 i) j.2 := by
    induction Φ using MvPolynomial.induction_on <;> simp_all [generic]
  simp only [Van, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun h => MvPolynomial.funext fun t => ?_, fun h x hx => ?_⟩
  · rw [e, map_zero]; exact h (fun a => ∑ i, t ⟨a, i⟩ • m a i) fun a => ⟨_, rfl⟩
  · choose t ht using hx
    simpa only [h, ht, map_zero] using (e fun j => t j.1 j.2).symm

theorem van_map_iff [IsDomain R'] [Infinite R'] (f : R →+* R') (φ : Λ →+* R) (m : ∀ a, r a → N a → R) :
    Van Φ (f.comp φ) (fun a => rows fun i j => f (m a i j)) ↔ ∀ d ∈ (generic Φ φ m).support, f ((generic Φ φ m).coeff d) = 0 := by
  rw [van_iff, ← map_generic, MvPolynomial.eq_zero_iff]
  refine forall_congr' fun d => ?_
  by_cases h : (generic Φ φ m).coeff d = 0 <;> simp [MvPolynomial.coeff_map, h]

theorem van_mul_iff [IsDomain R] {φ : Λ →+* R} {W : ∀ a, Submodule R (N a → R)} (d : Λ) :
    Van (.C d * Φ) φ W ↔ (φ d ≠ 0 → Van Φ φ W) := by
  by_cases h : φ d = 0 <;> simp [Van, h]

variable {p : ℕ} [Fact p.Prime] {𝕂 σ : Type} [NormedField 𝕂] [NormedAlgebra (PadicAlgCl p) 𝕂] [Fintype σ]

variable (𝕂 σ) in
def bdd [IsUltrametricDist 𝕂] : Subring (MvPowerSeries σ 𝕂) where
  carrier := {a | Bdd a}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, fun m => by classical rw [MvPowerSeries.coeff_one]; split_ifs <;> simp⟩
  neg_mem' := fun ⟨M, h⟩ => ⟨M, by simpa using h⟩
  add_mem' := fun ⟨M, h⟩ ⟨M', h'⟩ => ⟨M + M', fun m => norm_add_le_of_le (h m) (h' m)⟩
  mul_mem' := fun ⟨M, h⟩ ⟨M', h'⟩ => ⟨M * M', fun m => by
    classical
    rw [MvPowerSeries.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨(0, m), by simp⟩ fun _ _ => norm_mul_le_of_le (h _) (h' _)⟩

def evB [IsUltrametricDist 𝕂] [CompleteSpace 𝕂] (χ : Chars p σ) : bdd 𝕂 σ →+* 𝕂 :=
  ⟨⟨⟨fun a => ev a.1 χ, Disc.ev_one χ⟩, fun a b => ev_mul a.2 b.2 χ⟩, Disc.ev_zero χ, fun a b => ev_add a.2 b.2 χ⟩

variable (B : Boundary p 𝕂)

def takes : Subalgebra 𝕂 (B.F × (ℕ → 𝕂)) where
  carrier := {x | B.Takes atTop x.1 x.2}
  algebraMap_mem' c := ⟨B.dagger.algebraMap_mem c, .of_forall fun n => B.ι_algebraMap n c⟩
  add_mem' a b := ⟨add_mem a.1 b.1, by filter_upwards [a.2, b.2, B.ι_add a.1 b.1] with n x y z; simp [x, y, z]⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by filter_upwards [a.2, b.2, B.ι_mul a.1 b.1] with n x y z; simp [x, y, z]⟩

variable (ℓ : σ → ℚ_[p])

theorem exists_twHom (y : Chars p σ → Λ →+* 𝕂) (h : ∀ x, ∃ a, B.IsTw ℓ (y · x) a) :
    ∃ tw : Λ →+* MvPowerSeries σ B.F, ∀ x, B.IsTw ℓ (y · x) (tw x) := by
  choose a ha using h
  let b (x) : bdd B.F σ := ⟨a x, (ha x).1⟩
  have m (x χ) : (evB χ (b x), fun n => y (B.θ ℓ n * χ) x) ∈ takes B := (ha x).2 χ
  have u (x) (c : bdd B.F σ) (h : ∀ χ, (evB χ c, fun n => y (B.θ ℓ n * χ) x) ∈ takes B) : a x = c :=
    sub_eq_zero.1 (P1_1b (p := p) (b x - c).2 1 fun ξ _ => B.eq_zero_of_takes le_rfl (by
      have := sub_mem (m x (1 * ξ)) (h (1 * ξ))
      rwa [Prod.mk_sub_mk, sub_self, ← map_sub] at this))
  exact ⟨.mk' ⟨⟨a, u 1 1 fun χ => by simp only [map_one]; exact one_mem _⟩,
    fun x z => u _ (b x * b z) fun χ => by simp only [map_mul]; exact mul_mem (m x χ) (m z χ)⟩
    fun x z => u _ (b x + b z) fun χ => by simp only [map_add]; exact add_mem (m x χ) (m z χ), ha⟩

def HasBoundaryValue {r N : Type} (𝓕 : Filter ℕ) (W : Chars p σ → Submodule 𝕂 (N → 𝕂)) (𝔟 : r → N → MvPowerSeries σ B.F)
    (χ : Chars p σ) : Prop :=
  (∀ i j, Bdd (𝔟 i j)) ∧ ∃ m : r → N → takes B, (rows fun i j => ev (𝔟 i j) χ) = rows (fun i j => (m i j).1.1) ∧
    ∀ᶠ n in 𝓕, W (B.θ ℓ n * χ) = rows fun i j => (m i j).1.2 n

variable {B ℓ} [Finite α] {𝓕 : Filter ℕ} [𝓕.NeBot] (h𝓕 : 𝓕 ≤ atTop) {y : Chars p σ → Λ →+* 𝕂}
  {tw : Λ →+* MvPowerSeries σ B.F} (ht : ∀ x, B.IsTw ℓ (y · x) (tw x)) {W : ∀ a, Chars p σ → Submodule 𝕂 (N a → 𝕂)}
  {𝔟 : ∀ a, r a → N a → MvPowerSeries σ B.F} {χ : Chars p σ}
include h𝓕 ht

variable (Φ W) in
theorem exists_coeffs (hb : ∀ a i j, Bdd (𝔟 a i j)) : ∃ s : Set (bdd B.F σ),
    (Van Φ tw (fun a => rows (𝔟 a)) ↔ ∀ c ∈ s, c.1 = 0) ∧ ∀ χ, (∀ a, HasBoundaryValue B ℓ 𝓕 (W a) (𝔟 a) χ) →
      ((∀ᶠ n in 𝓕, Van Φ (y (B.θ ℓ n * χ)) (W · (B.θ ℓ n * χ))) ↔ ∀ c ∈ s, ev c.1 χ = 0) := by
  have := Infinite.of_injective _ (algebraMap (PadicAlgCl p) 𝕂).injective
  have := Infinite.of_injective _ (algebraMap 𝕂 B.F).injective
  have := Infinite.of_injective _ (algebraMap B.F (MvPowerSeries σ B.F)).injective
  have : IsDomain (MvPowerSeries σ B.F) := NoZeroDivisors.to_isDomain _
  let t := tw.codRestrict (bdd B.F σ) fun x => (ht x).1
  let b (a i j) : bdd B.F σ := ⟨𝔟 a i j, hb a i j⟩
  refine ⟨((generic Φ t b).coeff ·) '' (generic Φ t b).support, ?_, fun χ h => ?_⟩ <;> rw [Set.forall_mem_image]
  · exact van_map_iff (bdd B.F σ).subtype t b
  choose m h1 h2 using fun a => (h a).2
  let u : Λ →+* takes B := (((evB χ).comp t).prod (RingHom.pi fun n => y (B.θ ℓ n * χ))).codRestrict (takes B) fun x => (ht x).2 χ
  refine Iff.trans ?_ (van_map_iff (evB χ) t b)
  rw [show (fun a => rows fun i j => evB χ (b a i j)) = _ from _root_.funext h1]
  refine Iff.trans ?_ (van_map_iff ((RingHom.fst _ _).comp (takes B).val.toRingHom) u m).symm
  have z (x : takes B) : (∀ᶠ n in 𝓕, x.1.2 n = 0) ↔ x.1.1 = 0 :=
    ⟨fun e => B.eq_zero_of_takes h𝓕 ⟨x.2.1, EventuallyEq.trans (h𝓕 x.2.2) e⟩,
      fun e => h𝓕 (x.2.2.mono fun n k => k.symm.trans (by simpa [e] using B.ι_algebraMap n 0))⟩
  refine Iff.trans ?_ (forall₂_congr fun d _ => z _)
  rw [← eventually_all_finset]
  refine eventually_congr ((eventually_all.2 h2).mono fun n e => ?_)
  simp only [e]
  exact van_map_iff ((Pi.evalRingHom _ n).comp ((RingHom.snd _ _).comp (takes B).val.toRingHom)) u m

theorem C3_1a (hb : ∀ ξ, IsOfFinOrder ξ → ∀ a, HasBoundaryValue B ℓ 𝓕 (W a) (𝔟 a) (χ * ξ))
    (h : ∀ ξ, IsOfFinOrder ξ → Van Φ (y (χ * ξ)) (W · (χ * ξ))) : Van Φ tw fun a => rows (𝔟 a) := by
  obtain ⟨s, h1, h2⟩ := exists_coeffs Φ h𝓕 ht W fun a => (hb 1 .one a).1
  refine h1.2 fun c hc => P1_1b c.2 χ fun ξ hξ => (h2 _ (hb ξ hξ)).1 (.of_forall fun n => ?_) c hc
  rw [mul_left_comm]
  exact h _ ((B.isOfFinOrder_θ ℓ n).mul hξ)

theorem C3_1b (hb : ∀ a, HasBoundaryValue B ℓ 𝓕 (W a) (𝔟 a) χ) (h : Van Φ tw fun a => rows (𝔟 a)) :
    ∀ᶠ n in 𝓕, Van Φ (y (B.θ ℓ n * χ)) (W · (B.θ ℓ n * χ)) := by
  obtain ⟨s, h1, h2⟩ := exists_coeffs Φ h𝓕 ht W fun a => (hb a).1
  exact (h2 χ hb).2 fun c hc => by rw [h1.1 h c hc, Disc.ev_zero]

end ArtinSoluble.C.Spread
