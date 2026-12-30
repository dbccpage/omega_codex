import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Identities

namespace ArtinSoluble.R.Rigid

open Polynomial

variable {G : Type} [Group G] {n : Type} [Fintype n] [DecidableEq n] {A B : Type} [CommRing A] [CommRing B]

structure Cyc {Z : Type} [CommGroup Z] (ε : G →* Z) (c : G → G) : Prop where
  fix : ∀ g, ε (c g) = ε g
  sq : ∀ g, ∃ x, ε g = ε x * ε x

variable {Z : Type} [CommGroup Z] {ε : G →* Z} {c : G → G}

def gram (t : G → A) (e : n × n → G) : Matrix (n × n) (n × n) A := .of fun i k => t (e i * e k)

def formula (c : G → G) (t : G → A) (e : n × n → G) (x y : G) : A :=
  ∑ i, ∑ k, (gram t e).adjugate i k * ∑ j, ∑ l, (gram t e).adjugate j l * t (e j * (x * e i) * e l * c (y * e k)⁻¹)

theorem formula_eq (ρ : Det G n A) (h : ∀ g, ρ.trace (c g) = ρ.trace g⁻¹) (e : n × n → G) (x y : G) :
    formula c ρ.trace e x y = (ρ.gram e).det ^ 2 * ρ.trace (x * y) := by
  rw [formula, show gram ρ.trace e = ρ.gram e from rfl, sq, mul_assoc, ρ.det_mul_trace_mul]
  simp only [← ρ.det_mul_trace_mul_trace, h, inv_inv]
  simp only [Finset.mul_sum]
  congr! 2
  ring

theorem gram_map (f : A →+* B) {t : G → A} {t' : G → B} (h : ∀ g, ε g = 1 → t' g = f (t g))
    {e : n × n → G} (he : ∀ i, ε (e i) = 1) : gram t' e = f.mapMatrix (gram t e) :=
  Matrix.ext fun i k => h _ (by simp [he])

theorem formula_map (hc : Cyc ε c) (f : A →+* B) {t : G → A} {t' : G → B} (h : ∀ g, ε g = 1 → t' g = f (t g))
    {e : n × n → G} (he : ∀ i, ε (e i) = 1) {x y : G} (hxy : ε x = ε y) :
    formula c t' e x y = f (formula c t e x y) := by
  simp only [formula, gram_map f h he, ← f.map_adjugate, map_sum, map_mul]
  congr! 6
  exact h _ (by simp [he, hc.fix, hxy])

theorem Cyc.split (hc : Cyc ε c) (g : G) : ∃ x y, ε x = ε y ∧ g = x * y := by
  obtain ⟨x, h⟩ := hc.sq g
  exact ⟨x, x⁻¹ * g, by simp [h], by simp⟩

theorem unique [IsDomain A] [CharZero A] (hc : Cyc ε c) {ρ ρ' : Det G n A} (h : ∀ g, ρ.trace (c g) = ρ.trace g⁻¹)
    (h' : ∀ g, ρ'.trace (c g) = ρ'.trace g⁻¹) {𝔭 : Ideal A} (hi : ρ.IrreducibleAt ε.ker 𝔭)
    (h0 : ∀ g, ε g = 1 → ρ'.trace g = ρ.trace g) : ρ' = ρ := by
  obtain ⟨e, he, hΔ⟩ := hi
  refine Det.ext_trace fun g => ?_
  obtain ⟨x, y, hxy, rfl⟩ := hc.split g
  have := formula_map hc (.id A) (t := ρ.trace) h0 he hxy
  rw [formula_eq _ h, formula_eq _ h', show ρ'.gram e = ρ.gram e from gram_map (.id A) h0 he] at this
  exact mul_left_cancel₀ (pow_ne_zero 2 fun h => hΔ (by rw [h]; exact zero_mem _)) this

variable [Algebra A B]

variable (A B) in
def fractions : Subring B where
  carrier := {b | ∃ s a : A, IsLeftRegular (algebraMap A B s) ∧ algebraMap A B s * b = algebraMap A B a}
  one_mem' := ⟨1, 1, by rw [map_one]; exact isRegular_one.left, by simp⟩
  zero_mem' := ⟨1, 0, by rw [map_one]; exact isRegular_one.left, by simp⟩
  mul_mem' := by
    rintro x y ⟨s, a, hs, h⟩ ⟨s', a', hs', h'⟩
    exact ⟨s * s', a * a', by rw [map_mul]; exact hs.mul hs', by simp only [map_mul, ← h, ← h']; ring⟩
  add_mem' := by
    rintro x y ⟨s, a, hs, h⟩ ⟨s', a', hs', h'⟩
    exact ⟨s * s', a * s' + s * a', by rw [map_mul]; exact hs.mul hs', by simp only [map_add, map_mul, ← h, ← h']; ring⟩
  neg_mem' := by
    rintro x ⟨s, a, hs, h⟩
    exact ⟨s, -a, hs, by simp [h]⟩

theorem mem_of_integral [IsDomain A] [IsIntegrallyClosed A] (hi : Function.Injective (algebraMap A B)) {b : B}
    (hb : b ∈ fractions A B) (h : IsIntegral A b) : ∃ a, algebraMap A B a = b := by
  obtain ⟨s, a, hs, e⟩ := hb
  obtain ⟨f, hf, h⟩ := h
  have := hi.nontrivial
  let j := algebraMap A (FractionRing A)
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have s0 : j s ≠ 0 := (map_ne_zero_iff _ hj).2 ((map_ne_zero_iff _ hi).1 hs.ne_zero)
  have h1 := scaleRoots_eval₂_mul (p := f) (algebraMap A B) b s
  rw [h, mul_zero, e, eval₂_at_apply, map_eq_zero_iff _ hi] at h1
  have h2 := scaleRoots_eval₂_mul (p := f) j (j a / j s) s
  rw [mul_div_cancel₀ _ s0, eval₂_at_apply, h1, map_zero] at h2
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (⟨f, hf, (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ s0)⟩ : IsIntegral A (j a / j s))
  have : s * q = a := hj (by rw [map_mul, show j q = _ from hq, mul_div_cancel₀ _ s0])
  exact ⟨q, hs (by simp only [e, ← this, map_mul])⟩

theorem descend [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] (hc : Cyc ε c)
    (hi : Function.Injective (algebraMap A B)) (hB : ∀ k : ℕ, IsLeftRegular (k + 1 : B))
    (r : G →* Matrix n n B) (hr : ∀ g, (r (c g)).trace = (r g⁻¹).trace)
    (h0 : ∀ g, ε g = 1 → ∃ a, (r g).trace = algebraMap A B a)
    (e : n × n → G) (he : ∀ i, ε (e i) = 1) (hΔ : IsLeftRegular ((Det.of r).gram e).det) :
    ∃ ρ : Det G n A, ρ.map (algebraMap A B) = .of r := by
  simp only [← Det.trace_of] at h0 hr
  choose! t ht using h0
  have hg : (Det.of r).gram e = _ := gram_map (algebraMap A B) ht he
  let Δ := (gram t e).det
  have hd : ((Det.of r).gram e).det = algebraMap A B Δ := by rw [hg, RingHom.map_det]
  rw [hd] at hΔ
  have h1 (g : G) : ∃ a, algebraMap A B Δ ^ 2 * (r g).trace = algebraMap A B a := by
    obtain ⟨x, y, hxy, rfl⟩ := hc.split g
    exact ⟨_, by rw [← formula_map hc _ ht he hxy, formula_eq _ hr, hd, Det.trace_of]⟩
  choose T hT using h1
  have h2 (g : G) : Δ ^ 3 • r g ∈ Submodule.span A (Set.range fun i => r (e i)) := by
    have := Gram.det_smul (fun i => r (e i)) (r g)
    rw [← Det.gram_of, hd, hg, ← RingHom.map_adjugate] at this
    rw [← algebraMap_smul B, map_pow, pow_succ, mul_smul, this]
    simp only [Finset.smul_sum, smul_smul]
    refine sum_mem fun i _ => sum_mem fun k _ => ?_
    rw [mul_left_comm, ← map_mul r, hT, RingHom.mapMatrix_apply, Matrix.map_apply, ← map_mul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have h3 : (Algebra.adjoin A (Set.range r)).toSubmodule.FG := by
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
    refine Submodule.fg_of_fg_map_injective (LinearMap.lsmul A _ (Δ ^ 3)) (fun x y h => ?_)
      ((Submodule.fg_span (Set.finite_range fun i => r (e i))).of_le ((Submodule.map_span_le _ _ _).2 ?_))
    · ext a b
      have : Δ ^ 3 • x a b = Δ ^ 3 • y a b := congr_fun₂ h a b
      exact hΔ.pow 3 (by simpa [Algebra.smul_def] using this)
    · rintro _ ⟨g, rfl⟩
      exact h2 g
  have h4 (g : G) : (r g).charpolyRev ∈ lifts (algebraMap A B) := by
    refine (lifts_iff_coeff_lifts _).2 fun k => mem_of_integral hi (Newton.coeff_mem _ ?_ (fun m => ?_) k)
      (Newton.isIntegral_coeff (.of_mem_of_fg _ h3 _ (Algebra.subset_adjoin ⟨g, rfl⟩)) k)
    · rintro b k ⟨s, a, hs, h⟩
      refine ⟨s * (k + 1), a, ?_⟩
      rw [map_mul, map_add, map_natCast, map_one, ← h]
      exact ⟨hs.mul (hB k), by ring⟩
    · exact ⟨Δ ^ 2, T (g ^ m), by rw [map_pow]; exact hΔ.pow 2, by simp [← hT]⟩
  choose P hP using h4
  exact ⟨⟨P, A, B, _, _, _, .id A, r, P, hi, hP, by simp⟩, Det.ext (funext hP)⟩

end ArtinSoluble.R.Rigid
