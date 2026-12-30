import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeEigenvectors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.EigenformStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.HeckeData
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
section
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
section
variable {Δ Y : Type} [Group Δ] [MulAction Δ Y]

def cnt (S : Finset Y) (y : Y) : ℕ := Set.ncard {γ : Δ | γ • y ∈ S}

structure Dom (Δ : Type) [Group Δ] [MulAction Δ Y] (S : Finset Y) : Prop where
  fin : ∀ y, {γ : Δ | γ • y ∈ S}.Finite
  ne : ∀ y, ∃ γ : Δ, γ • y ∈ S

variable {S : Finset Y}

theorem cnt_smul (γ : Δ) (y : Y) : cnt (Δ := Δ) S (γ • y) = cnt (Δ := Δ) S y := by
  unfold cnt
  refine Set.ncard_congr (fun x _ => x * γ) (fun x h => by simpa [mul_smul] using h)
    (fun _ _ _ _ h => mul_right_cancel h) fun b h => ⟨b * γ⁻¹, by simpa [mul_smul] using h, by simp⟩

theorem cnt_pos (D : Dom Δ S) (y : Y) : 0 < cnt (Δ := Δ) S y :=
  (Set.ncard_pos (D.fin y)).2 (D.ne y)

theorem sum_w (D : Dom Δ S) (y : Y) :
    ∑ᶠ γ : Δ, (if γ • y ∈ S then ((cnt (Δ := Δ) S y : ℂ))⁻¹ else 0) = 1 := by
  have h0 : (cnt (Δ := Δ) S y : ℂ) ≠ 0 := by exact_mod_cast (cnt_pos D y).ne'
  rw [finsum_eq_sum_of_support_subset (s := (D.fin y).toFinset) _ (fun γ h => by
    by_contra h'
    exact h (by simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at h'; simp [h']))]
  rw [Finset.sum_congr rfl (g := fun _ => ((cnt (Δ := Δ) S y : ℂ))⁻¹) (fun γ h => by
    have : γ • y ∈ S := by simpa using h
    simp [this]), Finset.sum_const, nsmul_eq_mul]
  have : (D.fin y).toFinset.card = cnt (Δ := Δ) S y := by
    rw [cnt, Set.ncard_eq_toFinset_card _ (D.fin y)]
  rw [this]; exact mul_inv_cancel₀ h0

theorem fib_fin (D : Dom Δ S) (v y : Y) : {γ : Δ | γ • v = y}.Finite := by
  obtain ⟨γ₀, h₀⟩ := D.ne y
  refine ((D.fin v).image (fun γ => γ₀⁻¹ * γ)).subset fun γ h => ?_
  refine ⟨γ₀ * γ, ?_, by simp⟩
  change (γ₀ * γ) • v ∈ S
  rw [mul_smul, show γ • v = y from h]; exact h₀

theorem transport (D : Dom Δ S) (L : Y → ℂ) (hL : (Function.support L).Finite) :
    ∑ᶠ v, L v = ∑ v' ∈ S, ((cnt (Δ := Δ) S v' : ℂ))⁻¹ * ∑ᶠ γ : Δ, L (γ • v') := by
  let G : Y × Δ → ℂ := fun q => if q.2 • q.1 ∈ S then ((cnt (Δ := Δ) S q.1 : ℂ))⁻¹ * L q.1 else 0
  have hG : (Function.support G).Finite := by
    refine (hL.biUnion fun v _ => (D.fin v).image fun γ => (v, γ)).subset fun q h => ?_
    have hS : q.2 • q.1 ∈ S := by
      by_contra h'
      exact h (by simp [G, h'])
    have hq : L q.1 ≠ 0 := fun h' => h (by simp [G, h'])
    simp only [Set.mem_iUnion]
    exact ⟨q.1, hq, q.2, hS, rfl⟩
  let e : Y × Δ ≃ Y × Δ :=
    { toFun := fun q => (q.2 • q.1, q.2⁻¹)
      invFun := fun q => (q.2 • q.1, q.2⁻¹)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : ∑ᶠ q, G q = ∑ᶠ v, L v := by
    rw [finsum_curry G hG]
    refine finsum_congr fun v => ?_
    have : ∀ γ : Δ, G (v, γ) = (if γ • v ∈ S then ((cnt (Δ := Δ) S v : ℂ))⁻¹ else 0) * L v := fun γ => by
      simp only [G]; split_ifs <;> simp
    simp_rw [this]
    rw [← finsum_mul, sum_w D, one_mul]
  have hs : ∀ v' : Y, (Function.support fun γ : Δ => L (γ • v')).Finite := fun v' =>
    (hL.biUnion fun y _ => fib_fin D v' y).subset fun γ h => by
      simp only [Set.mem_iUnion]
      exact ⟨_, h, rfl⟩
  have h2 : ∑ᶠ q, G (e q) = ∑ v' ∈ S, ((cnt (Δ := Δ) S v' : ℂ))⁻¹ * ∑ᶠ γ : Δ, L (γ • v') := by
    rw [finsum_curry (fun q => G (e q)) (hG.preimage e.injective.injOn)]
    have : ∀ (v' : Y) (γ : Δ), G (e (v', γ)) = if v' ∈ S then ((cnt (Δ := Δ) S v' : ℂ))⁻¹ * L (γ • v') else 0 :=
      fun v' γ => by
        simp only [G, e, Equiv.coe_fn_mk, inv_smul_smul, cnt_smul]
    simp_rw [this]
    rw [finsum_eq_sum_of_support_subset (s := S) _ (fun v' h => by
      by_contra h'
      exact h (by simp [show v' ∉ S from h']))]
    refine Finset.sum_congr rfl fun v' hv => ?_
    simp only [if_pos hv]
    rw [mul_finsum]
  rw [← h1, ← h2]
  exact (finsum_comp_equiv e).symm

theorem mass (D : Dom Δ S) (L : Y → Y → ℂ) (hi : ∀ (γ : Δ) u v, L (γ • u) (γ • v) = L u v)
    (h1 : ∀ u, (Function.support (L u)).Finite) (h2 : ∀ v, (Function.support fun u => L u v).Finite) :
    ∑ u ∈ S, ((cnt (Δ := Δ) S u : ℂ))⁻¹ * ∑ᶠ v, L u v =
      ∑ v ∈ S, ((cnt (Δ := Δ) S v : ℂ))⁻¹ * ∑ᶠ u, L u v := by
  have e : ∀ u v, ∑ᶠ γ : Δ, L u (γ • v) = ∑ᶠ γ : Δ, L (γ • u) v := fun u v => by
    refine (finsum_congr fun γ => ?_).trans (finsum_comp_equiv (Equiv.inv Δ) (f := fun γ => L (γ • u) v))
    have := hi γ⁻¹ u (γ • v)
    simp only [inv_smul_smul] at this
    simpa using this.symm
  simp_rw [fun u => transport D (L u) (h1 u), fun v => transport D (fun u => L u v) (h2 v), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [e, ← mul_assoc, ← mul_assoc, mul_comm ((cnt (Δ := Δ) S u : ℂ))⁻¹]
end

section
variable {Γ : Type} [Group Γ] {Δ K : Subgroup Γ}

def cosetImage (K : Subgroup Γ) (X : Finset Γ) : Finset (Γ ⧸ K) := X.image (QuotientGroup.mk : Γ → Γ ⧸ K)

theorem dom_of {X : Finset Γ} (hX : ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b)
    (hs : ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite) : Dom Δ (cosetImage K X) where
  fin y := by
    induction y using QuotientGroup.induction_on with
    | H g =>
      have : {γ : Δ | γ • (g : Γ ⧸ K) ∈ cosetImage K X} ⊆ ⋃ a ∈ X, {γ : Δ | (((γ : Γ) * g : Γ) : Γ ⧸ K) = a} := by
        intro γ h
        obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
        simp only [Set.mem_iUnion]
        exact ⟨a, ha, e.symm⟩
      refine Set.Finite.subset (X.finite_toSet.biUnion fun a _ => ?_) this
      by_cases hne : ∃ γ₀ : Δ, (((γ₀ : Γ) * g : Γ) : Γ ⧸ K) = a
      · obtain ⟨γ₀, h₀⟩ := hne
        refine Set.Finite.of_finite_image (f := fun γ : Δ => g⁻¹ * (γ₀ : Γ)⁻¹ * γ * g)
          ((hs g).subset ?_) ?_
        · rintro _ ⟨γ, hγ, rfl⟩
          have e : (((γ₀ : Γ) * g : Γ) : Γ ⧸ K) = (((γ : Γ) * g : Γ) : Γ ⧸ K) := h₀.trans (Eq.symm hγ)
          have := QuotientGroup.eq.1 e
          refine ⟨by simpa [mul_assoc] using this, ?_⟩
          have : g * (g⁻¹ * (γ₀ : Γ)⁻¹ * γ * g) * g⁻¹ = (γ₀ : Γ)⁻¹ * γ := by group
          rw [this]; exact mul_mem (inv_mem γ₀.2) γ.2
        · intro γ _ γ' _ h
          exact Subtype.ext (by simpa using h)
      · convert Set.finite_empty
        exact Set.eq_empty_of_forall_notMem fun γ h => hne ⟨γ, h⟩
  ne y := by
    induction y using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨γ, hγ, a, ha, b, hb, rfl⟩ := hX g
      refine ⟨⟨γ⁻¹, inv_mem hγ⟩, Finset.mem_image.2 ⟨a, ha, ?_⟩⟩
      refine QuotientGroup.eq.2 ?_
      change a⁻¹ * (γ⁻¹ * (γ * a * b)) ∈ K
      simpa [mul_assoc] using hb

def form (S : Finset (Γ ⧸ K)) (Δ : Subgroup Γ) (x₁ x₂ : Γ → ℂ) : ℂ :=
  ∑ s ∈ S, ((cnt (Δ := Δ) S s : ℂ))⁻¹ * (x₁ s.out * conj (x₂ s.out))
end
end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
section
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
variable {Γ : Type} [Group Γ] {Δ K : Subgroup Γ}

theorem out_smul (γ : Γ) (u : Γ ⧸ K) : ∃ h ∈ K, (γ • u).out = γ * u.out * h := by
  rw [smul_out]
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K (γ * u.out)
  exact ⟨h, h.2, e⟩

theorem out_mk (g : Γ) : ∃ h ∈ K, ((g : Γ ⧸ K)).out = g * h := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K g
  exact ⟨h, h.2, e⟩

def ker (φ : Γ → ℤ) (x₁ x₂ : Γ → ℂ) (u v : Γ ⧸ K) : ℂ :=
  (φ (u.out⁻¹ * v.out) : ℂ) * x₁ v.out * conj (x₂ u.out)

theorem ker_inv {φ : Γ → ℤ} (hφ : HFn K φ) {x₁ x₂ : Γ → ℂ} (h₁ : x₁ ∈ DoubleCosetFunctions K Δ) (h₂ : x₂ ∈ DoubleCosetFunctions K Δ)
    (γ : Δ) (u v : Γ ⧸ K) : ker φ x₁ x₂ (γ • u) (γ • v) = ker φ x₁ x₂ u v := by
  obtain ⟨h, hh, e⟩ := out_smul (K := K) (γ : Γ) u
  obtain ⟨h', hh', e'⟩ := out_smul (K := K) (γ : Γ) v
  have a1 := mem_doubleCosetFunctions₂.1 h₁
  have a2 := mem_doubleCosetFunctions₂.1 h₂
  change ker φ x₁ x₂ ((γ : Γ) • u) ((γ : Γ) • v) = _
  unfold ker
  rw [e, e', mul_assoc _ _ h, mul_assoc _ _ h', a1.2 _ γ.2, a2.2 _ γ.2, a1.1 _ hh', a2.1 _ hh]
  have : ((γ : Γ) * (u.out * h))⁻¹ * ((γ : Γ) * (v.out * h')) = h⁻¹ * ((u.out⁻¹ * v.out) * h') := by group
  rw [this, (hφ.1 _ (inv_mem hh) _).1, (hφ.1 _ hh' _).2]

theorem form_adj {X : Finset Γ} (D : Dom Δ (cosetImage K X)) {φ φ' : Γ → ℤ} (hφ : HFn K φ) (hφ' : HFn K φ')
    (hv : ∀ g, φ' g = φ g⁻¹) {x₁ x₂ : Γ → ℂ} (h₁ : x₁ ∈ DoubleCosetFunctions K Δ) (h₂ : x₂ ∈ DoubleCosetFunctions K Δ) :
    form (cosetImage K X) Δ (hk K (rt Γ) φ x₁) x₂ = form (cosetImage K X) Δ x₁ (hk K (rt Γ) φ' x₂) := by
  have f1 : ∀ u : Γ ⧸ K, (Function.support (ker φ x₁ x₂ u)).Finite := fun u =>
    ((sup hφ).image (u.out • ·)).finite_toSet.subset fun v h => by
      refine mem_img hφ u.out v fun h' => h ?_
      simp [ker, h']
  have f2 : ∀ v : Γ ⧸ K, (Function.support fun u => ker φ x₁ x₂ u v).Finite := fun v =>
    ((sup hφ').image (v.out • ·)).finite_toSet.subset fun u h => by
      refine mem_img hφ' v.out u fun h' => h ?_
      rw [hv] at h'
      simp only [mul_inv_rev, inv_inv] at h'
      simp [ker, h']
  have m := mass D (ker φ x₁ x₂) (ker_inv hφ h₁ h₂) f1 f2
  unfold form
  refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (m.trans (Finset.sum_congr rfl fun v _ => ?_))
  · rw [hecke_rightTranslation_eq_finsum hφ h₁.1, finsum_mul]
    rfl
  · have hf : (Function.support fun y : Γ ⧸ K => (φ' (v.out⁻¹ * y.out) : ℂ) * x₂ y.out).Finite :=
      ((sup hφ').image (v.out • ·)).finite_toSet.subset fun u h => by
        refine mem_img hφ' v.out u fun h' => h ?_
        simp [h']
    have c := AddMonoidHom.map_finsum (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom hf
    have c' : conj (∑ᶠ y : Γ ⧸ K, (φ' (v.out⁻¹ * y.out) : ℂ) * x₂ y.out) =
      ∑ᶠ y : Γ ⧸ K, conj ((φ' (v.out⁻¹ * y.out) : ℂ) * x₂ y.out) := c
    rw [hecke_rightTranslation_eq_finsum hφ' h₂.1, c']
    congr 1
    rw [mul_finsum]
    apply finsum_congr
    intro u
    simp only [ker, hv, mul_inv_rev, inv_inv, map_mul, map_intCast]
    ring

theorem form_ne {X : Finset Γ} (D : Dom Δ (cosetImage K X)) (hX : ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b)
    {x : Γ → ℂ} (hx : x ∈ DoubleCosetFunctions K Δ) (h0 : x ≠ 0) : form (cosetImage K X) Δ x x ≠ 0 := by
  have a1 := mem_doubleCosetFunctions₂.1 hx
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨γ, hγ, a, ha, b, hb, rfl⟩ := hX g
  rw [a1.1 b hb, a1.2 γ hγ] at hg
  have hr : form (cosetImage K X) Δ x x = ((∑ s ∈ cosetImage K X, ((cnt (Δ := Δ) (cosetImage K X) s : ℝ))⁻¹ *
      Complex.normSq (x s.out) : ℝ) : ℂ) := by
    unfold form
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.mul_conj]
  rw [hr, Complex.ofReal_ne_zero]
  refine (Finset.sum_pos' (fun s _ => ?_) ⟨(a : Γ ⧸ K), Finset.mem_image_of_mem _ ha, ?_⟩).ne'
  · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Complex.normSq_nonneg _)
  · obtain ⟨h, hh, e⟩ := out_mk (K := K) a
    have c0 : (0 : ℝ) < cnt (Δ := Δ) (cosetImage K X) (a : Γ ⧸ K) := by exact_mod_cast cnt_pos D _
    rw [e, a1.1 h hh]
    exact mul_pos (inv_pos.2 c0) (Complex.normSq_pos.2 hg)

theorem eig_adj {X : Finset Γ} (hX : ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b)
    (hs : ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite) {φ φ' : Γ → ℤ} (hφ : HFn K φ) (hφ' : HFn K φ')
    (hv : ∀ g, φ' g = φ g⁻¹) {x : Γ → ℂ} (hx : x ∈ DoubleCosetFunctions K Δ) (h0 : x ≠ 0) {t s : ℂ}
    (ht : hk K (rt Γ) φ x = t • x) (hs' : hk K (rt Γ) φ' x = s • x) : t = conj s := by
  have D := dom_of hX hs
  have e := form_adj D hφ hφ' hv hx hx
  rw [ht, hs'] at e
  have e1 : form (cosetImage K X) Δ (t • x) x = t * form (cosetImage K X) Δ x x := by
    unfold form
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e2 : form (cosetImage K X) Δ x (s • x) = conj s * form (cosetImage K X) Δ x x := by
    unfold form
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
  rw [e1, e2] at e
  exact mul_right_cancel₀ (form_ne D hX hx h0) e
end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors

theorem hpoly_congr {N q : ℕ} {t s : ℕ → ℂ} (h : ∀ j ≤ N, t j = s j) : hpoly N q t = hpoly N q s := by
  unfold hpoly
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (by simpa [Nat.lt_succ_iff] using hj)]

theorem eval_hpoly (N q : ℕ) (t : ℕ → ℂ) (x : ℂ) : (hpoly N q t).eval x =
    ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (q : ℂ) ^ (j * (j - 1) / 2) * t j * x ^ (N - j) := by
  simp [hpoly, eval_finsetSum, eval_monomial]

theorem two_mul_triangular_add_self (n : ℕ) : 2 * (n * (n - 1) / 2) + n = n * n := by
  rw [Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  obtain _ | k := n
  · simp
  · simp only [Nat.add_sub_cancel]; ring

theorem tri (j m : ℕ) : j * (j - 1) / 2 + (j + m - 1) * m = m * (m - 1) / 2 + (j + m) * (j + m - 1) / 2 := by
  have e1 := two_mul_triangular_add_self j
  have e2 := two_mul_triangular_add_self m
  have e3 := two_mul_triangular_add_self (j + m)
  have e4 : (j + m - 1) * m + m = (j + m) * m := by
    obtain _ | k := m
    · simp
    · have : j + (k + 1) - 1 = j + k := by omega
      rw [this]; ring
  have e5 : (j + m) * (j + m) = j * j + 2 * (j * m) + m * m := by ring
  have e6 : (j + m) * m = j * m + m * m := by ring
  omega

theorem hpoly_dual {N q : ℕ} (hq : 0 < q) {t : ℕ → ℂ} {α : Fin N → ℂ}
    (h : hpoly N q t = ∏ i, (X - C (α i))) (hN : t N ≠ 0) {s : ℕ → ℂ}
    (hs : ∀ j ≤ N, s j = t (N - j) / t N) :
    hpoly N q s = ∏ i, (X - C ((q : ℂ) ^ (N - 1) / α i)) := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hv : ∀ y, ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (q : ℂ) ^ (j * (j - 1) / 2) * t j * y ^ (N - j) =
      ∏ i, (y - α i) := fun y => by
    rw [← eval_hpoly, h, eval_prod]; simp
  have hp : (-1) ^ N * (q : ℂ) ^ (N * (N - 1) / 2) * t N = ∏ i, (-α i) := by
    have := hv 0
    rw [Finset.sum_eq_single N] at this
    · simpa using this
    · intro j hj hn
      have : N - j ≠ 0 := by have := Finset.mem_range.1 hj; omega
      simp [this]
    · simp
  have hP : ∏ i, (-α i) ≠ 0 := by rw [← hp]; simp [q0, hN]
  have hα : ∀ i, α i ≠ 0 := fun i e => hP (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e]))
  refine eq_of_infinite_eval_eq _ _ (((Set.finite_singleton (0 : ℂ)).infinite_compl).mono fun x hx => ?_)
  have x0 : x ≠ 0 := hx
  simp only [Set.mem_ofPred_eq]
  rw [eval_hpoly, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  have e1 : ∏ i, (x - (q : ℂ) ^ (N - 1) / α i) =
      x ^ N * (∏ i, ((q : ℂ) ^ (N - 1) / x - α i)) / ∏ i, (-α i) := by
    have e0 : x ^ N = ∏ _i : Fin N, x := by simp
    rw [eq_div_iff hP, ← Finset.prod_mul_distrib, e0, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := hα i
    field_simp
    ring
  rw [e1, ← hv, Finset.mul_sum, Finset.sum_div, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := by have := Finset.mem_range.1 hj; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj'
  have i1 : j + m + 1 - 1 - j = m := by omega
  have i2 : j + m - m = j := by omega
  have i3 : j + m - j = m := by omega
  simp only [i1, i2, i3]
  rw [hs m (by omega), i2, ← hp, pow_add (-1 : ℂ), div_pow, ← pow_mul, pow_add x]
  have hxm : x ^ m ≠ 0 := pow_ne_zero _ x0
  have k1 : (q : ℂ) ^ (j * (j - 1) / 2) * (q : ℂ) ^ ((j + m - 1) * m) =
      (q : ℂ) ^ (m * (m - 1) / 2) * (q : ℂ) ^ ((j + m) * (j + m - 1) / 2) := by
    rw [← pow_add, ← pow_add, tri]
  have sg : ((-1 : ℂ)) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have e_p : t j / t (j + m) * t (j + m) = t j := div_mul_cancel₀ _ hN
  have e_r : x ^ m * ((q : ℂ) ^ ((j + m - 1) * m) / x ^ m) = (q : ℂ) ^ ((j + m - 1) * m) :=
    mul_div_cancel₀ _ hxm
  have hD : (-1 : ℂ) ^ j * (-1) ^ m * (q : ℂ) ^ ((j + m) * (j + m - 1) / 2) * t (j + m) ≠ 0 := by
    simp [q0, hN]
  rw [eq_div_iff hD]
  generalize t j / t (j + m) = p at *
  generalize (q : ℂ) ^ ((j + m - 1) * m) / x ^ m = r at *
  generalize (q : ℂ) ^ ((j + m - 1) * m) = Cc at *
  generalize (q : ℂ) ^ (j * (j - 1) / 2) = A at *
  generalize (q : ℂ) ^ (m * (m - 1) / 2) = B at *
  generalize (q : ℂ) ^ ((j + m) * (j + m - 1) / 2) = D at *
  generalize t (j + m) = T at *
  generalize t j = tj at *
  generalize (-1 : ℂ) ^ j = u at *
  generalize (-1 : ℂ) ^ m = v at *
  linear_combination (x ^ j * u * B * D * p * T) * sg + (x ^ j * u * B * D) * e_p - (x ^ j * u * tj) * k1 -
    (x ^ j * u * tj * A) * e_r

theorem exists_roots {N q : ℕ} {t : ℕ → ℂ} (h0 : t 0 = 1) : ∃ α : Fin N → ℂ, hpoly N q t = ∏ i, (X - C (α i)) := by
  have e : hpoly N q t = X ^ N + ∑ j ∈ Finset.range N, monomial (N - (j + 1))
      ((-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1) * (j + 1 - 1) / 2) * t (j + 1)) := by
    unfold hpoly
    rw [Finset.sum_range_succ', add_comm]
    simp [h0, monomial_one_right_eq_X_pow]
  have hd : (∑ j ∈ Finset.range N, monomial (N - (j + 1))
      ((-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1) * (j + 1 - 1) / 2) * t (j + 1))).degree < N := by
    refine degree_lt_iff_coeff_zero _ _ |>.2 fun m hm => ?_
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeff_monomial, if_neg]
    have := Finset.mem_range.1 hj
    omega
  have hm : (hpoly N q t).Monic := by rw [e]; exact monic_X_pow_add hd
  have hnd : (hpoly N q t).natDegree = N := by
    rw [e]; refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hs : (hpoly N q t).Splits := IsAlgClosed.splits _
  have c := hs.natDegree_eq_card_roots
  have e2 := hs.eq_prod_roots_of_monic hm
  obtain ⟨l, hl⟩ := Quot.exists_rep (hpoly N q t).roots
  have hl' : (l : Multiset ℂ) = (hpoly N q t).roots := hl
  have hlen : l.length = N := by
    rw [← hnd, c, ← hl']; simp
  subst hlen
  refine ⟨fun i => l.get i, ?_⟩
  rw [e2, ← hl', Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  rfl

theorem dualPolynomial_prod_X_sub_C {N : ℕ} (q : ℕ) (α : Fin N → ℂ) : dualHeckePolynomial N q (∏ i, (X - C (α i))) =
    ∏ i, (X - C ((q : ℂ) ^ (N - 1) / α i)) := by
  unfold dualHeckePolynomial
  have : ∏ i, (X - C (α i)) = ((Finset.univ.val.map α).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C, Multiset.map_map]
  rfl
end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k}

structure IsLocalSection (ψ : Spl B N w) (j : GLw w N →* FiniteAdelicUnitaryGroup₄ B C) : Prop where
  cont : Continuous j
  gv : ∀ g, j g ∈ LocalUnitarySubgroup₂ B C w
  ii : ∀ g, splitPlaceProjection C ψ (j g) = g
  comm : ∀ g δ, splitPlaceProjection C ψ δ = 1 → Commute (j g) δ

theorem continuous_localComponent₆ (ψ : Spl B N w) : Continuous (splitPlaceProjection (B := B) C ψ) := by
  have : IsModuleTopology (Ew k w) (LocalAlgebraAt B w) := ⟨rfl⟩
  have : IsModuleTopology (Ew k w) (Matrix (Fin N) (Fin N) (Ew k w)) :=
    inferInstanceAs (IsModuleTopology (Ew k w) (Fin N → Fin N → Ew k w))
  exact (Units.continuous_map (IsModuleTopology.continuous_of_linearMap ψ.toLinearMap)).comp (continuous_unitaryComponent C w)

theorem proj_eq_one_of_localComponent_eq_one {ψ : Spl B N w} {δ : FiniteAdelicUnitaryGroup₄ B C} (h : splitPlaceProjection C ψ δ = 1) : pr B w δ.1.1 = 1 := by
  have := congrArg Units.val h
  change ψ (pr B w δ.1.1) = 1 at this
  exact ψ.injective (by rw [this, map_one])

theorem ext_of_localComponent_eq {ψ : Spl B N w} {g g' : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) (hg' : g' ∈ LocalUnitarySubgroup₂ B C w)
    (h : splitPlaceProjection C ψ g = splitPlaceProjection C ψ g') : g = g' :=
  localSubgroup_ext hg hg' (ψ.injective (congrArg Units.val h))

theorem exists_isLocalSection (hw : conjPlace k w ≠ w) (ψ : Spl B N w) : ∃ j : GLw w N →* FiniteAdelicUnitaryGroup₄ B C, IsLocalSection ψ j := by
  obtain ⟨ι, hc, hr, hpr, hval⟩ := exists_iota (B := B) C hw
  have : IsModuleTopology (Ew k w) (LocalAlgebraAt B w) := ⟨rfl⟩
  have : IsModuleTopology (Ew k w) (Matrix (Fin N) (Fin N) (Ew k w)) :=
    inferInstanceAs (IsModuleTopology (Ew k w) (Fin N → Fin N → Ew k w))
  let m : GLw w N →* (LocalAlgebraAt B w)ˣ := Units.map ψ.symm.toRingEquiv.toRingHom.toMonoidHom
  refine ⟨ι.comp m, hc.comp (Units.continuous_map (IsModuleTopology.continuous_of_linearMap ψ.symm.toLinearMap)),
    fun g => hr ▸ ⟨_, rfl⟩, fun g => ?_, fun g δ hδ => ?_⟩
  · ext : 1
    change ψ (pr B w (ι (m g)).1.1) = g.val
    have := congrArg Units.val (hpr (m g))
    rw [coe_unitaryComponent] at this
    rw [this]; simp [m]
  · have h1 := proj_eq_one_of_localComponent_eq_one hδ
    have h2 : pr B (conjPlace k w) δ.1.1 = 1 := by
      have := (G_loc C (w := w) rfl δ).1
      rwa [h1, localDagger_one, one_mul] at this
    refine G_ext C fun u => ?_
    change pr B u ((ι (m g)).1.1 * δ.1.1) = pr B u (δ.1.1 * (ι (m g)).1.1)
    rw [map_mul, map_mul]
    by_cases hu : u = w
    · subst hu; rw [h1, mul_one, one_mul]
    by_cases hu' : u = conjPlace k w
    · subst hu'; rw [h2, mul_one, one_mul]
    · rw [hval, localComponent_splitPlaceAdelicElement_of_ne C hu hu', one_mul, mul_one]

variable {ψ : Spl B N w} {j : GLw w N →* FiniteAdelicUnitaryGroup₄ B C}

theorem IsLocalSection.localSection_localComponent (J : IsLocalSection ψ j) {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) : j (splitPlaceProjection C ψ g) = g :=
  ext_of_localComponent_eq (J.gv _) hg (J.ii _)

theorem IsLocalSection.localSection_mem_of_mem_integral (J : IsLocalSection ψ j) {g : GLw w N} (hg : g ∈ KOs w N) : j g ∈ Kw C ψ :=
  ⟨J.gv g, by rw [J.ii]; exact (mem_kos _).1 hg⟩

theorem localComponent_mem_integral {u : FiniteAdelicUnitaryGroup₄ B C} (h : u ∈ Kw C ψ) : splitPlaceProjection C ψ u ∈ KOs w N := (mem_kos _).2 h.2

def Reps (ψ : Spl B N w) (A : Set (GLw w N)) (J : Finset (FiniteAdelicUnitaryGroup₄ B C)) : Prop :=
  (∀ a ∈ J, a ∈ LocalUnitarySubgroup₂ B C w ∧ splitPlaceProjection C ψ a ∈ A) ∧ ∀ g ∈ LocalUnitarySubgroup₂ B C w, splitPlaceProjection C ψ g ∈ A → ∃! a, a ∈ J ∧ a⁻¹ * g ∈ Kw C ψ

theorem inv_mul_mem_of_localComponent_mem_integral {a g : FiniteAdelicUnitaryGroup₄ B C} (ha : a ∈ LocalUnitarySubgroup₂ B C w) (hg : g ∈ LocalUnitarySubgroup₂ B C w) (h : (splitPlaceProjection C ψ a)⁻¹ * splitPlaceProjection C ψ g ∈ KOs w N) :
    a⁻¹ * g ∈ Kw C ψ :=
  ⟨mul_mem (inv_mem ha) hg, by rw [map_mul, map_inv]; exact (mem_kos _).1 h⟩

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : FiniteAdelicUnitaryGroup₄ B C →* Module.End ℂ V}

theorem sum_J (Jj : IsLocalSection ψ j) {D : GLw w N → ℤ} (hD : HFn (KOs w N) D) {A : Set (GLw w N)}
    (hA : ∀ g, D g = if g ∈ A then 1 else 0) {J : Finset (FiniteAdelicUnitaryGroup₄ B C)} (hJ : Reps ψ A J) {f : V}
    (hf : f ∈ subgroupFixedVectors (KOs w N) (ρ.comp j)) : ∑ a ∈ J, ρ a f = hk (KOs w N) (ρ.comp j) D f := by
  have hA' : ∀ δ ∉ sup hD, D δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hD).2 h')
  have hmem : ∀ g, g ∈ A → (g : GLw w N ⧸ KOs w N) ∈ sup hD := fun g hg => (mem_sup hD).2 (by
    have := phi_out hD 1 g
    rw [one_mul, one_mul] at this
    rw [this, hA, if_pos hg]; exact one_ne_zero)
  have hout : ∀ δ ∈ sup hD, δ.out ∈ A := fun δ h => by
    by_contra h'
    exact (mem_sup hD).1 h (by rw [hA, if_neg h'])
  rw [hk_apply_eq_sum_of_support_subset D _ hA']
  refine Finset.sum_bij (fun a _ => (splitPlaceProjection C ψ a : GLw w N ⧸ KOs w N)) (fun a ha => hmem _ (hJ.1 a ha).2)
    (fun a ha a' ha' e => ?_) (fun δ hδ => ?_) (fun a ha => ?_)
  · have h1 := QuotientGroup.eq.1 e
    obtain ⟨b, -, hb⟩ := hJ.2 a' (hJ.1 a' ha').1 (hJ.1 a' ha').2
    rw [hb a ⟨ha, inv_mul_mem_of_localComponent_mem_integral (hJ.1 a ha).1 (hJ.1 a' ha').1 h1⟩, hb a' ⟨ha', by
      rw [inv_mul_cancel]; exact ⟨one_mem _, by rw [map_one]; exact one_mem_integralGLSet w⟩⟩]
  · obtain ⟨a, ⟨ha, h1⟩, -⟩ := hJ.2 (j δ.out) (Jj.gv _) (by rw [Jj.ii]; exact hout δ hδ)
    refine ⟨a, ha, ?_⟩
    have := localComponent_mem_integral h1
    rw [map_mul, map_inv, Jj.ii] at this
    rw [← QuotientGroup.out_eq' δ]
    exact QuotientGroup.eq.2 this
  · obtain ⟨c, hc, e⟩ := out_mk (K := KOs w N) (splitPlaceProjection C ψ a)
    have h1 : D (splitPlaceProjection C ψ a : GLw w N ⧸ KOs w N).out = 1 := by
      rw [e, (hD.1 c hc _).2, hA, if_pos (hJ.1 a ha).2]
    rw [h1, one_smul, e]
    change _ = ρ (j (splitPlaceProjection C ψ a * c)) f
    rw [map_mul, Jj.localSection_localComponent (hJ.1 a ha).1, map_mul, Module.End.mul_apply]
    congr 1
    exact (mem_subgroupFixedVectors₂.1 hf c hc).symm

theorem exists_J (Jj : IsLocalSection ψ j) {D : GLw w N → ℤ} (hD : HFn (KOs w N) D) {A : Set (GLw w N)}
    (hA : ∀ g, D g = if g ∈ A then 1 else 0) : ∃ J, Reps (B := B) (C := C) ψ A J := by
  have hmem : ∀ g, g ∈ A → (g : GLw w N ⧸ KOs w N) ∈ sup hD := fun g hg => (mem_sup hD).2 (by
    have := phi_out hD 1 g
    rw [one_mul, one_mul] at this
    rw [this, hA, if_pos hg]; exact one_ne_zero)
  have hout : ∀ δ ∈ sup hD, δ.out ∈ A := fun δ h => by
    by_contra h'
    exact (mem_sup hD).1 h (by rw [hA, if_neg h'])
  refine ⟨(sup hD).image fun δ => j δ.out, fun a ha => ?_, fun g hg hgA => ?_⟩
  · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨Jj.gv _, by rw [Jj.ii]; exact hout δ hδ⟩
  · have hq : ∀ δ : GLw w N ⧸ KOs w N, (j δ.out)⁻¹ * g ∈ Kw C ψ ↔ δ = (splitPlaceProjection C ψ g : GLw w N ⧸ KOs w N) := fun δ => by
      constructor
      · intro h
        have := localComponent_mem_integral h
        rw [map_mul, map_inv, Jj.ii] at this
        rw [← QuotientGroup.out_eq' δ]
        exact QuotientGroup.eq.2 this
      · rintro rfl
        refine inv_mul_mem_of_localComponent_mem_integral (Jj.gv _) hg ?_
        rw [Jj.ii]
        exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    refine ⟨j (splitPlaceProjection C ψ g : GLw w N ⧸ KOs w N).out, ⟨Finset.mem_image_of_mem _ (hmem _ hgA), (hq _).2 rfl⟩, ?_⟩
    rintro a ⟨ha, h⟩
    obtain ⟨δ, -, rfl⟩ := Finset.mem_image.1 ha
    rw [(hq δ).1 h]
end

def ev0 (Γ : Type) : (Γ → Fin 1 → ℂ) ≃ₗ[ℂ] (Γ → ℂ) where
  toFun f g := f g 0
  invFun f g _ := f g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun g => funext fun i => by rw [Subsingleton.elim i 0]
  right_inv _ := rfl

theorem evalZero_act_trivial {Γ : Type} [Group Γ] (g : Γ) (f : Γ → Fin 1 → ℂ) :
    ev0 Γ (act (tr1 Γ) g f) = rt Γ g (ev0 Γ f) := by
  funext x
  simp [ev0, act, tr1, rightTranslation_apply₈]

end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {S : Finset (Pl k)}

theorem stab_fin (D : Datum B N C S) (hn : 0 < N) (N' : ReducedNormProperties N k B) {Q : Set (FiniteAdelicUnitaryGroup₄ B C)} (hQ : IsCompact Q)
    (x : FiniteAdelicUnitaryGroup₄ B C) : {b | b ∈ Q ∧ x * b * x⁻¹ ∈ RationalPoints B C}.Finite := by
  let e := Module.finBasisOfFinrankEq k B D.dim
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e ((hQ.image (f := fun y => x * y * x⁻¹) (by fun_prop)).image
    (emb_G C).continuous)
  have hc : ∀ (φ : k →+* ℂ) i, ∃ c : ℝ, ∀ b : B, star b * b = 1 → ‖φ (e.repr b i)‖ ≤ c := fun φ i => by
    obtain ⟨ψ, h1, h2⟩ := D.definite φ
    let := φ.toAlgebra
    obtain ⟨Ψ, h⟩ := N'.cx φ ψ h1
    let l := (e.baseChange ℂ).coord i ∘ₗ Ψ.symm.toLinearMap
    refine ⟨∑ j, ∑ k, ‖l (Matrix.single j k 1)‖, fun b hb => ?_⟩
    have hu : ψ b ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← h2, ← map_mul, hb, map_one]
    have e1 : φ (e.repr b i) = l (ψ b) := by
      have := h 1 b
      rw [one_smul] at this
      simp [l, ← this, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    rw [e1, Matrix.matrix_eq_sum_single (ψ b)]
    simp only [map_sum]
    refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun k _ => ?_
    rw [← mul_one (ψ b j k), ← smul_eq_mul, ← Matrix.smul_single, map_smul, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary hu j k)
  choose c hc using hc
  refine Set.Finite.of_finite_image (f := fun y => ((x * y * x⁻¹).1.1 : Ad k ⊗[k] B))
    (((fin_bd e M hM c).image fun b => 1 ⊗ₜ b).subset ?_) fun a _ b _ h => by
      simpa using (emb_G C).injective h
  rintro _ ⟨z, ⟨hz, b, hb⟩, rfl⟩
  have e' : (1 : Ad k) ⊗ₜ[k] (b : B) = (x * z * x⁻¹).1.1 := congrArg Units.val hb
  refine ⟨b, ⟨hM' _ ⟨_, ⟨z, hz, rfl⟩, e'.symm⟩, fun φ i => hc φ i _ ?_⟩, e'⟩
  have := (x * z * x⁻¹).2
  rw [mem_U, ← e', dagger_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at this
  obtain ⟨w, -⟩ := D.ne
  have _ : Nontrivial (Ad k) := (ev w).toRingHom.domain_nontrivial
  refine e.ext_elem fun i => (algebraMap k (Ad k)).injective ?_
  simpa [Algebra.smul_def, Algebra.TensorProduct.one_def] using
    congrArg (fun z => (e.baseChange (Ad k)).repr z i) this

theorem finite_doubleCosets_and_stabilizers (D : Datum B N C S) (hn : 0 < N) {K : Subgroup (FiniteAdelicUnitaryGroup₄ B C)} (ho : IsOpen (K : Set (FiniteAdelicUnitaryGroup₄ B C)))
    (hc : IsCompact (K : Set (FiniteAdelicUnitaryGroup₄ B C))) :
    (∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, ∃ γ ∈ RationalPoints B C, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b) ∧
    ∀ x : FiniteAdelicUnitaryGroup₄ B C, {b | b ∈ K ∧ x * b * x⁻¹ ∈ RationalPoints B C}.Finite := by
  let e := Module.finBasisOfFinrankEq k B D.dim
  have : Nonempty (Fin (N ^ 2)) := ⟨⟨0, by positivity⟩⟩
  exact ⟨cls_fin e C _ ho, stab_fin D hn (reducedNormStatement_holds N k B hn D.central D.dim) hc⟩

theorem mem_adelicLattice_iff₂ {ι : Type} [Fintype ι] (e : Module.Basis ι k B) {x : Ad k ⊗[k] B} :
    x ∈ Om e ↔ ∀ u, pr B u x ∈ localBasisLattice e u := by
  constructor
  · intro h u i
    have := h i u
    rwa [← repr_localComponent] at this
  · intro h i u
    rw [← repr_localComponent]
    exact h u i

theorem ae_in (D : Datum B N C S) (hn : 0 < N) (V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (hV : IsOpen (V : Set (FiniteAdelicUnitaryGroup₄ B C))) :
    ∃ T : Finset (Pl k), ∀ w ∉ T, ∃ ψ : Spl B N w, ∀ g ∈ LocalUnitarySubgroup₂ B C w, splitPlaceProjection C ψ g ∈ IntegralGLSet w N → g ∈ V := by
  let e := Module.finBasisOfFinrankEq k B D.dim
  obtain ⟨M, hM, h1⟩ := exists_nsmul_mem_adelicBasisLattice e (1 : Ad k ⊗[k] B)
  let c : Ad k ⊗[k] B := algebraMap k _ (M : k)⁻¹
  let Qs : Set (Ad k ⊗[k] B) := (fun x => c * x) '' (Om e : Set (Ad k ⊗[k] B))
  have hQs : IsCompact Qs := (isCompact_adelicBasisLattice e).image (continuous_const_mul c)
  have hQ := (emb_G C).isCompact_preimage hQs
  obtain ⟨T, hT⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact (U := (V : Set (FiniteAdelicUnitaryGroup₄ B C)))
    (V := fun T : Finset (Pl k) => ((fun g : FiniteAdelicUnitaryGroup₄ B C => (g.1.1 : Ad k ⊗[k] B)) ⁻¹' Qs) ∩
      ⋂ w ∈ T, {g | pr B w g.1.1 = 1})
    (fun T T' => ⟨T ∪ T', fun g hg => ⟨hg.1, by
        have := hg.2; simp only [Set.mem_iInter, Finset.mem_union] at this ⊢
        exact fun w hw => this w (Or.inl hw)⟩, fun g hg => ⟨hg.1, by
        have := hg.2; simp only [Set.mem_iInter, Finset.mem_union] at this ⊢
        exact fun w hw => this w (Or.inr hw)⟩⟩)
    (fun T => hQ.inter_right (isClosed_biInter fun w _ =>
      isClosed_eq ((continuous_auxiliary w).comp (emb_G C).continuous) continuous_const))
    (fun g hg => by
      have : g = 1 := G_ext C fun u => by
        have := (Set.mem_iInter.1 hg {u}).2
        simpa using this
      exact hV.mem_nhds (this ▸ one_mem V))
  obtain ⟨T₀, hT₀, hg⟩ := good_ae (B := B) hn e
  refine ⟨S ∪ hT₀.toFinset ∪ hT₀.toFinset.image (conjPlace k) ∪ T ∪ T.image (conjPlace k), fun w hw => ?_⟩
  simp only [Finset.mem_union, not_or, Finset.mem_image, Set.Finite.mem_toFinset, not_exists, not_and] at hw
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := hw
  have w3' : conjPlace k w ∉ T₀ := fun h => w3 _ h (cPl_cPl w)
  have w5' : conjPlace k w ∉ T := fun h => w5 _ h (cPl_cPl w)
  obtain ⟨ψ, hψ⟩ := (hg w w2).2 (D.split w w1).some
  refine ⟨ψ, fun g hgv hi => hT ⟨?_, Set.mem_iInter₂.2 fun u hu => ?_⟩⟩
  · have hMc : c * (M • (g.1.1 : Ad k ⊗[k] B)) = g.1.1 := by
      rw [nsmul_eq_mul, ← mul_assoc, ← (Nat.cast_commute M c).eq, N_mul_inv hM, one_mul]
    refine ⟨_, ?_, hMc⟩
    refine (mem_adelicLattice_iff₂ e).2 fun u => ?_
    rw [map_nsmul]
    by_cases a1 : u = w
    · subst a1
      refine nsmul_mem ?_ _
      have : pr B u g.1.1 ∈ ordOf B ψ := hi.1
      rw [hψ] at this; exact this
    by_cases a2 : u = conjPlace k w
    · subst a2
      refine nsmul_mem ?_ _
      have h3 : pr B w (g⁻¹).1.1 ∈ ordOf B ψ := hi.2
      rw [hψ] at h3
      have h4 := localDagger_mem_latW C e rfl (hg _ w3').1 h3
      rwa [← pr_dagger_eq_localDagger, dagger_eq_inv_of_unitary, inv_inv] at h4
    · rw [(mem_localUnitarySubgroup_iff₂ C).1 hgv u a1 a2]
      have := (mem_adelicLattice_iff₂ e).1 h1 u
      rwa [map_nsmul, map_one] at this
  · exact (mem_localUnitarySubgroup_iff₂ C).1 hgv u (fun h => w4 (h ▸ hu)) (fun h => w5' (h ▸ hu))
end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
section gen
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} {Γ : Type} [Group Γ]
  {p : Γ →* GLw w N} {a : GLw w N →* Γ} {K Δ : Subgroup Γ}

theorem exists_eig (S : LocalHeckeLift.Sp p a K (KOs w N)) (X : Finset Γ)
    (hX : ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b) {P : Submodule ℂ (Γ → ℂ)}
    (hst : ∀ g, ∀ f ∈ P, rt Γ g f ∈ P) (hP : ∀ f ∈ P, ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x)
    (hne : P ⊓ subgroupFixedVectors K (rt Γ) ≠ ⊥) : ∃ y ∈ P ⊓ subgroupFixedVectors K (rt Γ), y ≠ 0 ∧ ∃ t : ℕ → ℂ,
      ∀ i ≤ N, hk (KOs w N) ((rt Γ).comp a) (HeckeIndicator₂ w N i) y = t i • y := by
  have hle : P ⊓ subgroupFixedVectors K (rt Γ) ≤ DoubleCosetFunctions K Δ := fun f hf => ⟨hf.2, hP f hf.1⟩
  have := automorphicForm_fd (K := K) (Δ := Δ) X hX
  have : FiniteDimensional ℂ (P ⊓ subgroupFixedVectors K (rt Γ) : Submodule ℂ (Γ → ℂ)) := Submodule.finiteDimensional_of_le hle
  obtain ⟨y, hy, y0, t, ht⟩ := joint_eig (N + 1) (P ⊓ subgroupFixedVectors K (rt Γ)) hne
    (fun i => hk K (rt Γ) (up p a K (HeckeIndicator₂ w N i)))
    (fun i x hx => ⟨HS.hk_mem hst (S.heckeFunction_lift (heckeFunction_heckeIndicator i)) hx.1, heckeOperator_mem_fixedVectors₃ (S.heckeFunction_lift (heckeFunction_heckeIndicator i)) hx.2⟩)
    (fun i j x hx => S.heckeOperator_lift_comm (heckeFunction_heckeIndicator i) (S.heckeFunction_lift (heckeFunction_heckeIndicator j)) (fun D hD => conv_comm (heckeFunction_heckeIndicator i) hD) hx.2)
  refine ⟨y, hy, y0, t, fun i hi => ?_⟩
  rw [← S.heckeOperator_lift_eq (heckeFunction_heckeIndicator i) hy.2]
  exact ht i (by omega)
end gen

section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k}
  {ψ : Spl B N w} {j : GLw w N →* FiniteAdelicUnitaryGroup₄ B C}

theorem heckeIndicator_eq_ite (i : ℕ) (g : GLw w N) : HeckeIndicator₂ w N i g = if g ∈ HeckeDoubleCoset₂ w N i then 1 else 0 := by
  simp [HeckeIndicator₂, Set.indicator]

theorem kos_open : IsOpen (KOs w N : Set (GLw w N)) := by rw [kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open
theorem kos_cpt : IsCompact (KOs w N : Set (GLw w N)) := by rw [kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact

variable (j) in
def evA (Γ : Type) : (Γ → Fin 1 → ℂ) →+ (Γ → ℂ) := (ev0 Γ).toLinearMap.toAddMonoidHom
def evB (Γ : Type) : (Γ → ℂ) →+ (Γ → Fin 1 → ℂ) := (ev0 Γ).symm.toLinearMap.toAddMonoidHom

theorem evalZero_symm_rightTranslation {Γ : Type} [Group Γ] (g : Γ) (x : Γ → ℂ) :
    (ev0 Γ).symm (rt Γ g x) = act (tr1 Γ) g ((ev0 Γ).symm x) := by
  apply (ev0 Γ).injective
  rw [evalZero_act_trivial]; simp

theorem hpoly_of (Jj : IsLocalSection ψ j) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)} {x : FiniteAdelicUnitaryGroup₄ B C → ℂ}
    (hx : (ev0 _).symm x ∈ π) (x0 : x ≠ 0) (hf : x ∈ subgroupFixedVectors (KOs w N) ((rt _).comp j)) {t : ℕ → ℂ}
    (ht : ∀ i ≤ N, hk (KOs w N) ((rt _).comp j) (HeckeIndicator₂ w N i) x = t i • x) :
    HasHeckePolynomialAt C (tr1 _) π ψ (hpoly N (qw w) t) := by
  have hf' : (ev0 _).symm x ∈ subgroupFixedVectors (KOs w N) ((act (tr1 (FiniteAdelicUnitaryGroup₄ B C))).comp j) := mem_subgroupFixedVectors₂.2 fun c hc => by
    change act (tr1 (FiniteAdelicUnitaryGroup₄ B C)) (j c) _ = _
    rw [← evalZero_symm_rightTranslation]
    exact congrArg _ (mem_subgroupFixedVectors₂.1 hf c hc)
  refine ⟨_, hx, fun h => x0 (by simpa using h), fun u hu => ?_, t, fun i hi => ?_, rfl⟩
  · rw [← Jj.localSection_localComponent hu.1]
    exact mem_subgroupFixedVectors₂.1 hf' _ (localComponent_mem_integral hu)
  · obtain ⟨J, hJ⟩ := exists_J (B := B) (C := C) Jj (heckeFunction_heckeIndicator i) (heckeIndicator_eq_ite i)
    refine ⟨J, hJ.1, hJ.2, ?_⟩
    rw [sum_J Jj (heckeFunction_heckeIndicator i) (heckeIndicator_eq_ite i) hJ hf']
    have := hecke_map_of_additive_intertwiner (ρ := (rt _).comp j) (ρ' := (act (tr1 (FiniteAdelicUnitaryGroup₄ B C))).comp j) (evB (FiniteAdelicUnitaryGroup₄ B C)) (fun g v => evalZero_symm_rightTranslation _ v)
      (heckeFunction_heckeIndicator (w := w) (N := N) i) x
    refine this.symm.trans ?_
    rw [ht i hi]
    exact (ev0 _).symm.map_smul _ _

theorem of_hpoly (Jj : IsLocalSection ψ j) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)} {H : ℂ[X]}
    (h : HasHeckePolynomialAt C (tr1 _) π ψ H) : ∃ x : FiniteAdelicUnitaryGroup₄ B C → ℂ, (ev0 _).symm x ∈ π ∧ x ≠ 0 ∧
      x ∈ subgroupFixedVectors (KOs w N) ((rt _).comp j) ∧ ∃ t : ℕ → ℂ,
      (∀ i ≤ N, hk (KOs w N) ((rt _).comp j) (HeckeIndicator₂ w N i) x = t i • x) ∧ H = hpoly N (qw w) t := by
  obtain ⟨f, hf, f0, hK, t, hE, rfl⟩ := h
  have hf' : f ∈ subgroupFixedVectors (KOs w N) ((act (tr1 (FiniteAdelicUnitaryGroup₄ B C))).comp j) := mem_subgroupFixedVectors₂.2 fun c hc =>
    hK _ (Jj.localSection_mem_of_mem_integral hc)
  refine ⟨ev0 _ f, by simpa using hf, fun h => f0 ((ev0 _).injective (by simpa using h)), mem_subgroupFixedVectors₂.2 fun c hc => ?_,
    t, fun i hi => ?_, rfl⟩
  · change rt _ (j c) _ = _
    rw [← evalZero_act_trivial, hK _ (Jj.localSection_mem_of_mem_integral hc)]
  · obtain ⟨J, h1, h2, hs⟩ := hE i hi
    rw [sum_J Jj (heckeFunction_heckeIndicator i) (heckeIndicator_eq_ite i) ⟨h1, h2⟩ hf'] at hs
    have := hecke_map_of_additive_intertwiner (ρ := (act (tr1 (FiniteAdelicUnitaryGroup₄ B C))).comp j) (ρ' := (rt _).comp j) (evA (FiniteAdelicUnitaryGroup₄ B C)) (fun g v => evalZero_act_trivial _ v)
      (heckeFunction_heckeIndicator (w := w) (N := N) i) f
    refine this.symm.trans ?_
    change ev0 _ (hk (KOs w N) ((act (tr1 (FiniteAdelicUnitaryGroup₄ B C))).comp j) (HeckeIndicator₂ w N i) f) = _
    rw [hs, map_smul]
end
end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
section top
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] {Δ : Subgroup Γ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {τ : Γ →* Matrix ι ι ℂ}

theorem form_left_invariant {f : Γ → ι → ℂ} (h : f ∈ SmoothAlgebraicForms Δ τ) : ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x := by
  induction h using Submodule.span_induction with
  | mem f h => exact h.1
  | zero => intros; rfl
  | add f g _ _ h1 h2 => intro γ hγ x; simp [h1 γ hγ x, h2 γ hγ x]
  | smul c f _ h => intro γ hγ x; simp [h γ hγ x]

theorem exists_open_compact_subgroup_fixing_form {f : Γ → ι → ℂ} (h : f ∈ SmoothAlgebraicForms Δ τ) : ∀ V₀ : Subgroup Γ, IsOpen (V₀ : Set Γ) → IsCompact (V₀ : Set Γ) →
    ∃ V ≤ V₀, IsOpen (V : Set Γ) ∧ IsCompact (V : Set Γ) ∧ ∀ u ∈ V, act τ u f = f := by
  induction h using Submodule.span_induction with
  | mem f h =>
    intro V₀ h1 h2
    obtain ⟨-, V, a, b, c⟩ := h
    exact ⟨V ⊓ V₀, inf_le_right, a.inter h1, b.inter h2, fun u hu => c u hu.1⟩
  | zero => exact fun V₀ h1 h2 => ⟨V₀, le_rfl, h1, h2, fun u _ => map_zero _⟩
  | add f g _ _ h1 h2 =>
    intro V₀ a b
    obtain ⟨V, l, c, d, e⟩ := h1 V₀ a b
    obtain ⟨V', l', c', d', e'⟩ := h2 V c d
    exact ⟨V', l'.trans l, c', d', fun u hu => by rw [map_add, e u (l' hu), e' u hu]⟩
  | smul c f _ h =>
    intro V₀ a b
    obtain ⟨V, l, d, e, g⟩ := h V₀ a b
    exact ⟨V, l, d, e, fun u hu => by rw [map_smul, g u hu]⟩

theorem ex_V {π : Submodule ℂ (Γ → ι → ℂ)} (h1 : π ≤ SmoothAlgebraicForms Δ τ) (h2 : π ≠ ⊥) :
    ∃ V : Subgroup Γ, IsOpen (V : Set Γ) ∧ IsCompact (V : Set Γ) := by
  by_contra h
  refine h2 (le_bot_iff.1 (h1.trans (le_of_eq ?_)))
  unfold SmoothAlgebraicForms
  convert Submodule.span_empty
  refine Set.eq_empty_of_forall_notMem fun f hf => ?_
  obtain ⟨-, V, a, b, -⟩ := hf
  exact h ⟨V, a, b⟩
end top

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] {Δ : Subgroup Γ}

def sc (π : Submodule ℂ (Γ → Fin 1 → ℂ)) : Submodule ℂ (Γ → ℂ) := π.map (ev0 Γ).toLinearMap

theorem mem_sc {π : Submodule ℂ (Γ → Fin 1 → ℂ)} {x : Γ → ℂ} : x ∈ sc π ↔ (ev0 Γ).symm x ∈ π := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa using hf
  · intro h
    exact ⟨_, h, by simp⟩

theorem sc_st {π : Submodule ℂ (Γ → Fin 1 → ℂ)} (hc : Const Δ (tr1 Γ) π) (g : Γ) (x : Γ → ℂ) (hx : x ∈ sc π) :
    rt Γ g x ∈ sc π := by
  rw [mem_sc, evalZero_symm_rightTranslation]
  exact hc.2.2.1 g _ (mem_sc.1 hx)

theorem sc_left {π : Submodule ℂ (Γ → Fin 1 → ℂ)} (hc : Const Δ (tr1 Γ) π) {x : Γ → ℂ} (hx : x ∈ sc π)
    (γ : Γ) (hγ : γ ∈ Δ) (y : Γ) : x (γ * y) = x y := by
  have := form_left_invariant (hc.1 (mem_sc.1 hx)) γ hγ y
  exact congrFun this 0

theorem sc_ne {π : Submodule ℂ (Γ → Fin 1 → ℂ)} (hc : Const Δ (tr1 Γ) π) : ∃ x ∈ sc π, x ≠ 0 := by
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff π).1 hc.2.1
  exact ⟨ev0 Γ f, ⟨f, hf, rfl⟩, fun h => h0 ((ev0 Γ).injective (by simpa using h))⟩

theorem sc_irr {π : Submodule ℂ (Γ → Fin 1 → ℂ)} (hc : Const Δ (tr1 Γ) π) {P' : Submodule ℂ (Γ → ℂ)}
    (hle : P' ≤ sc π) (hs : ∀ g, ∀ f ∈ P', rt Γ g f ∈ P') : P' = ⊥ ∨ P' = sc π := by
  have h1 : P'.comap (ev0 Γ).toLinearMap ≤ π := fun f hf => by
    have := mem_sc.1 (hle hf)
    simpa using this
  rcases hc.2.2.2 _ h1 (fun g f hf => by
    change ev0 Γ (act (tr1 Γ) g f) ∈ P'
    rw [evalZero_act_trivial]; exact hs g _ hf) with h | h
  · left
    refine le_bot_iff.1 fun x hx => ?_
    have : (ev0 Γ).symm x ∈ P'.comap (ev0 Γ).toLinearMap := by simpa using hx
    rw [h] at this
    simpa using this
  · right
    refine le_antisymm hle fun x hx => ?_
    have := mem_sc.1 hx
    rw [← h] at this
    simpa using this
end
end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] {Δ : Subgroup Γ}
  {π : Submodule ℂ (Γ → Fin 1 → ℂ)}

theorem sc_fix (hc : Const Δ (tr1 Γ) π) {x : Γ → ℂ} (hx : x ∈ sc π) (V₀ : Subgroup Γ) (h1 : IsOpen (V₀ : Set Γ))
    (h2 : IsCompact (V₀ : Set Γ)) : ∃ V ≤ V₀, IsOpen (V : Set Γ) ∧ IsCompact (V : Set Γ) ∧ x ∈ subgroupFixedVectors V (rt Γ) := by
  obtain ⟨V, l, a, b, e⟩ := exists_open_compact_subgroup_fixing_form (hc.1 (mem_sc.1 hx)) V₀ h1 h2
  refine ⟨V, l, a, b, mem_subgroupFixedVectors₂.2 fun u hu => (ev0 Γ).symm.injective ?_⟩
  rw [evalZero_symm_rightTranslation, e u hu]

theorem irreducible_of_constituent (hc : Const Δ (tr1 Γ) π) : D.IsIrreducibleSmoothSubrep Γ (sc π) := by
  obtain ⟨V₀, h1, h2⟩ := ex_V hc.1 hc.2.1
  refine ⟨fun f hf => ?_, ?_, sc_st hc, fun P' h h' => sc_irr hc h h'⟩
  · obtain ⟨V, -, a, -, e⟩ := sc_fix hc hf V₀ h1 h2
    exact ⟨V, a, e⟩
  · obtain ⟨x, hx, h0⟩ := sc_ne hc
    exact (Submodule.ne_bot_iff _).2 ⟨x, hx, h0⟩
end

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {E₀ : Fld}

theorem split_ne (h : SplitE E₀ w) : conjPlace k w ≠ w := by
  obtain ⟨x, h1, -, h2⟩ := h
  exact fun e => h2 (by rw [e]; exact h1)

theorem t0_eq {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V} {y : V}
    (hy : y ∈ subgroupFixedVectors (KOs w N) ρ) (y0 : y ≠ 0) {t : ℂ} (h : hk (KOs w N) ρ (HeckeIndicator₂ w N 0) y = t • y) : t = 1 := by
  rw [hk_Tj_zero_eq_self w hy] at h
  have : (t - 1) • y = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right y0)
end HeckeEigenvectors

theorem eEig (hS : StSoft) : SphericalEigenvectorExists := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S P hH hP w ψ a K hs hI ho hc hG hne
  have hw := HeckeEigenvectors.split_ne hs
  obtain ⟨-, -, c3, -, c5⟩ := hS k E₀ B N C S hH
  obtain ⟨a₀, hI₀, -, -, cm⟩ := c3 w ψ hw
  have hac : a = a₀ := MonoidHom.ext fun g => LocalHeckeLift.isLocalAtPlace_ext ψ (hI g).1 (hI₀ g).1 ((hI g).2.trans (hI₀ g).2.symm)
  subst hac
  have Sp := LocalHeckeLift.splitting_of_goodAt₂ hG hI cm
  obtain ⟨⟨X, hX⟩, -⟩ := c5 K ho hc
  obtain ⟨y, hy, y0, t, ht⟩ := HeckeEigenvectors.exists_eig (Δ := Del B C) Sp X hX hP.2.2.1 (fun f hf γ hγ x => by
    obtain ⟨K', -, h⟩ := hP.1 f hf
    exact h.2 γ hγ x) hne
  have hfix : y ∈ subgroupFixedVectors (KOs w N) ((rt _).comp a) := Hk.mem_subgroupFixedVectors₂.2 fun c hc' => Hk.mem_subgroupFixedVectors₂.1 hy.2 _ (Sp.aK c hc')
  have t0 := HeckeEigenvectors.t0_eq hfix y0 (ht 0 (Nat.zero_le _))
  obtain ⟨α, hα⟩ := HeckeEigenvectors.exists_roots (N := N) (q := qw w) t0
  exact ⟨y, α, hy.1, y0, hfix, t, ht, hα⟩

theorem eSph : SphericalAlmostAllSplitPlaces := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S π hH hc _ _
  have hn : 0 < N := by have := hH.one; omega
  obtain ⟨x, hx, x0⟩ := HeckeEigenvectors.sc_ne hc
  obtain ⟨V₀, h1, h2⟩ := HeckeEigenvectors.ex_V hc.1 hc.2.1
  obtain ⟨V, -, vo, vc, hxV⟩ := HeckeEigenvectors.sc_fix hc hx V₀ h1 h2
  obtain ⟨T, hT⟩ := HeckeEigenvectors.ae_in hH.dat hn V vo
  refine ⟨T, fun w hw hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hT w hw
  obtain ⟨j, Jj⟩ := HeckeEigenvectors.exists_isLocalSection (B := B) (C := C) (N := N) (HeckeEigenvectors.split_ne hs) ψ
  let K := HeckeEigenvectors.lev (splitPlaceProjection C ψ) j Jj.ii Jj.comm (KOs w N) V
  have Sp : LocalHeckeLift.Sp (splitPlaceProjection C ψ) j K (KOs w N) := HeckeEigenvectors.level_isLevelSplitting
  have ko : IsOpen (K : Set (FiniteAdelicUnitaryGroup₄ B C)) := HeckeEigenvectors.lev_open (HeckeEigenvectors.continuous_localComponent₆ ψ) Jj.cont HeckeEigenvectors.kos_open vo
  have kc : IsCompact (K : Set (FiniteAdelicUnitaryGroup₄ B C)) := HeckeEigenvectors.lev_cpt (HeckeEigenvectors.continuous_localComponent₆ ψ) Jj.cont HeckeEigenvectors.kos_cpt vc
  have hxK : x ∈ subgroupFixedVectors K (rt _) := HeckeEigenvectors.fix_lev (fun g hg => Hk.mem_subgroupFixedVectors₂.1 hxV _ (hψ _ (Jj.gv g) (by
    rw [Jj.ii]; exact (LocalHeckeLift.mem_kos _).1 hg))) hxV
  obtain ⟨⟨X, hX⟩, -⟩ := HeckeEigenvectors.finite_doubleCosets_and_stabilizers hH.dat hn ko kc
  obtain ⟨y, hy, y0, t, ht⟩ := HeckeEigenvectors.exists_eig (Δ := RationalPoints B C) Sp X hX (HeckeEigenvectors.sc_st hc)
    (fun f hf γ hγ z => HeckeEigenvectors.sc_left hc hf γ hγ z) ((Submodule.ne_bot_iff _).2 ⟨x, ⟨hx, hxK⟩, x0⟩)
  exact ⟨ψ, _, HeckeEigenvectors.hpoly_of Jj (HeckeEigenvectors.mem_sc.1 hy.1) y0
    (Hk.mem_subgroupFixedVectors₂.2 fun c hc' => Hk.mem_subgroupFixedVectors₂.1 hy.2 _ (Sp.aK c hc')) ht⟩
end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
section abs
variable {Γ H : Type} [Group Γ] [Group H] {p : Γ →* H} {a : H →* Γ} {K : Subgroup Γ} {K₀ : Subgroup H}

theorem up_inv (S : LocalHeckeLift.Sp p a K K₀) (D : H → ℤ) (δ : Γ) :
    up p a K (fun g => D g⁻¹) δ = up p a K D δ⁻¹ := by
  obtain ⟨l, hl, e⟩ := S.split δ
  have e' : δ⁻¹ = a (p δ)⁻¹ * l⁻¹ := by
    have c := (S.comm (p δ) l hl).inv_inv.eq
    calc δ⁻¹ = (a (p δ) * l)⁻¹ := by rw [← e]
      _ = l⁻¹ * (a (p δ))⁻¹ := _root_.mul_inv_rev _ _
      _ = _ := by rw [map_inv, c]
  have hl' : p l⁻¹ = 1 := by rw [map_inv, hl, inv_one]
  rw [e', S.lift_apply_mul_ker D hl' _]
  conv_lhs => rw [e]
  rw [S.lift_apply_mul_ker _ hl]
  simp
end abs

section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {S : Finset (Pl k)}
  {ψ : Spl B N w} {j : GLw w N →* FiniteAdelicUnitaryGroup₄ B C}

theorem eig_uniq {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)} (hc : Const (RationalPoints B C) (tr1 _) π) (Jj : IsLocalSection ψ j)
    {V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)} (vo : IsOpen (V : Set (FiniteAdelicUnitaryGroup₄ B C))) (vc : IsCompact (V : Set (FiniteAdelicUnitaryGroup₄ B C))) {x x' : FiniteAdelicUnitaryGroup₄ B C → ℂ}
    (hx : x ∈ sc π) (hx' : x' ∈ sc π) (x0 : x ≠ 0) (x0' : x' ≠ 0) (hV : x ∈ subgroupFixedVectors V (rt _)) (hV' : x' ∈ subgroupFixedVectors V (rt _))
    (hf : x ∈ subgroupFixedVectors (KOs w N) ((rt _).comp j)) (hf' : x' ∈ subgroupFixedVectors (KOs w N) ((rt _).comp j)) {t t' : ℕ → ℂ}
    (ht : ∀ i ≤ N, hk (KOs w N) ((rt _).comp j) (HeckeIndicator₂ w N i) x = t i • x)
    (ht' : ∀ i ≤ N, hk (KOs w N) ((rt _).comp j) (HeckeIndicator₂ w N i) x' = t' i • x') : ∀ i ≤ N, t i = t' i := by
  let K := lev (splitPlaceProjection C ψ) j Jj.ii Jj.comm (KOs w N) V
  have Sp : LocalHeckeLift.Sp (splitPlaceProjection C ψ) j K (KOs w N) := level_isLevelSplitting
  have ko : IsOpen (K : Set (FiniteAdelicUnitaryGroup₄ B C)) := lev_open (continuous_localComponent₆ ψ) Jj.cont kos_open vo
  have kc : IsCompact (K : Set (FiniteAdelicUnitaryGroup₄ B C)) := lev_cpt (continuous_localComponent₆ ψ) Jj.cont kos_cpt vc
  have xK : x ∈ subgroupFixedVectors K (rt _) := fix_lev (fun g hg => mem_subgroupFixedVectors₂.1 hf g hg) hV
  have xK' : x' ∈ subgroupFixedVectors K (rt _) := fix_lev (fun g hg => mem_subgroupFixedVectors₂.1 hf' g hg) hV'
  let W : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ℂ) :=
    { carrier := {z | z ∈ sc π ⊓ subgroupFixedVectors K (rt _) ∧ ∀ i ≤ N, hk K (rt _) (up (splitPlaceProjection C ψ) j K (HeckeIndicator₂ w N i)) z = t i • z}
      add_mem' := by
        rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨add_mem h1 h3, fun i hi => by rw [map_add, h2 i hi, h4 i hi, smul_add]⟩
      zero_mem' := ⟨zero_mem _, fun i _ => by simp⟩
      smul_mem' := by
        rintro c a ⟨h1, h2⟩
        exact ⟨Submodule.smul_mem _ c h1, fun i hi => by rw [map_smul, h2 i hi, smul_comm]⟩ }
  have hst := sc_st hc
  have e := (D.stSimple (FiniteAdelicUnitaryGroup₄ B C) K (sc π) (sc π) ko kc (irreducible_of_constituent hc) (irreducible_of_constituent hc)).1 W (fun z hz => hz.1)
    (fun φ hφ z hz => ⟨⟨HS.hk_mem hst hφ hz.1.1, heckeOperator_mem_fixedVectors₃ hφ hz.1.2⟩, fun i hi => by
      rw [Sp.heckeOperator_lift_comm (heckeFunction_heckeIndicator i) hφ (fun D hD => conv_comm (heckeFunction_heckeIndicator i) hD) hz.1.2, hz.2 i hi, map_smul]⟩)
  have hxW : x ∈ W := ⟨⟨hx, xK⟩, fun i hi => by rw [Sp.heckeOperator_lift_eq (heckeFunction_heckeIndicator i) xK]; exact ht i hi⟩
  rcases e with e | e
  · exact absurd (by simpa [e] using hxW) x0
  · have hx'W : x' ∈ W := by rw [e]; exact ⟨hx', xK'⟩
    intro i hi
    have h1 := hx'W.2 i hi
    rw [Sp.heckeOperator_lift_eq (heckeFunction_heckeIndicator i) xK', ht' i hi] at h1
    have : (t' i - t i) • x' = 0 := by rw [sub_smul, h1, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right x0')).symm

theorem adj_rel (Dt : Datum B N C S) (hn : 0 < N) (Jj : IsLocalSection ψ j) {V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)}
    (vo : IsOpen (V : Set (FiniteAdelicUnitaryGroup₄ B C))) (vc : IsCompact (V : Set (FiniteAdelicUnitaryGroup₄ B C))) {x : FiniteAdelicUnitaryGroup₄ B C → ℂ}
    (hG : ∀ γ ∈ RationalPoints B C, ∀ z, x (γ * z) = x z) (x0 : x ≠ 0) (hV : x ∈ subgroupFixedVectors V (rt _))
    (hf : x ∈ subgroupFixedVectors (KOs w N) ((rt _).comp j)) {c : ℕ → ℂ}
    (hc : ∀ i ≤ N, hk (KOs w N) ((rt _).comp j) (HeckeIndicator₂ w N i) x = c i • x) {i : ℕ} (hi : i ≤ N) :
    c N ≠ 0 ∧ c i = conj (c (N - i) / c N) := by
  let K := lev (splitPlaceProjection C ψ) j Jj.ii Jj.comm (KOs w N) V
  have Sp : LocalHeckeLift.Sp (splitPlaceProjection C ψ) j K (KOs w N) := level_isLevelSplitting
  have ko : IsOpen (K : Set (FiniteAdelicUnitaryGroup₄ B C)) := lev_open (continuous_localComponent₆ ψ) Jj.cont kos_open vo
  have kc : IsCompact (K : Set (FiniteAdelicUnitaryGroup₄ B C)) := lev_cpt (continuous_localComponent₆ ψ) Jj.cont kos_cpt vc
  have xK : x ∈ subgroupFixedVectors K (rt _) := fix_lev (fun g hg => mem_subgroupFixedVectors₂.1 hf g hg) hV
  obtain ⟨⟨X, hX⟩, hs⟩ := finite_doubleCosets_and_stabilizers Dt hn ko kc
  obtain ⟨u0, h2⟩ := hk_Tv_eigenvalue_div w hi hf (hc _ (Nat.sub_le N i)) (hc N le_rfl) x0
  refine ⟨u0, eig_adj hX hs (Sp.heckeFunction_lift (heckeFunction_heckeIndicator i)) (Sp.heckeFunction_lift (isHeckeFunction_adjointHeckeIndicator w hi)) (up_inv Sp _)
    ⟨xK, hG⟩ x0 ?_ ?_⟩
  · rw [Sp.heckeOperator_lift_eq (heckeFunction_heckeIndicator i) xK]; exact hc i hi
  · rw [Sp.heckeOperator_lift_eq (isHeckeFunction_adjointHeckeIndicator w hi) xK]; exact h2
end
end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
section loc
variable {E : Type} [Field E] [NumberField E] {u u' : Pl E} {N : ℕ}

theorem map_mul' (e : Ew E u ≃+* Ew E u') (A A' : Matrix (Fin N) (Fin N) (Ew E u)) :
    (A * A').map e = A.map e * A'.map e := Matrix.map_mul (f := e)

def tm (e : Ew E u ≃+* Ew E u') (x : GLw u N) : GLw u' N :=
  ⟨(x.val.map e)ᵀ, ((x⁻¹).val.map e)ᵀ,
    by rw [← transpose_mul, ← map_mul', Units.inv_mul]; simp,
    by rw [← transpose_mul, ← map_mul', Units.mul_inv]; simp⟩

theorem transposeMap_val (e : Ew E u ≃+* Ew E u') (x : GLw u N) : (tm e x).val = (x.val.map e)ᵀ := rfl

theorem transposeMap_symm_transposeMap (e : Ew E u ≃+* Ew E u') (x : GLw u N) : tm e.symm (tm e x) = x :=
  Units.ext (by ext i j; simp [transposeMap_val])

theorem tm_mem_KO (e : Ew E u ≃+* Ew E u') (he : ∀ a, Valued.v (e a) = Valued.v a) {x : GLw u N} (h : x ∈ IntegralGLSet u N) :
    tm e x ∈ IntegralGLSet u' N :=
  ⟨fun i j => by simpa [transposeMap_val, he] using h.1 j i, fun i j => by
    change Valued.v (((x⁻¹).val.map e)ᵀ i j) ≤ 1
    simpa [he] using h.2 j i⟩

theorem tm_mem_Tset (e : Ew E u ≃+* Ew E u') (he : ∀ a, Valued.v (e a) = Valued.v a) {x : GLw u N} {j : ℕ}
    (h : x ∈ HeckeDoubleCoset₂ u N j) : tm e x ∈ HeckeDoubleCoset₂ u' N j := by
  obtain ⟨a, ha, b, hb, ϖ, hϖ, h⟩ := h
  refine ⟨tm e b, tm_mem_KO e he hb, tm e a, tm_mem_KO e he ha, e ϖ, by rw [he, hϖ], ?_⟩
  rw [transposeMap_val, h, map_mul', map_mul', transpose_mul, transpose_mul, transposeMap_val, transposeMap_val, ← mul_assoc]
  congr 2
  rw [diagonal_map (map_zero e), diagonal_transpose]
  refine congrArg diagonal (funext fun i => ?_)
  split_ifs <;> simp
end loc
end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k}
  {ψ : Spl B N w} {j : GLw w N →* FiniteAdelicUnitaryGroup₄ B C}

theorem residueCard_conjugatePlace (w : Pl k) : qw (conjPlace k w) = qw w :=
  Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj k).toRingEquiv
    (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj k).surjective _).symm).toEquiv

theorem residueCard_pos₄ (w : Pl k) : 0 < qw w := by
  have : qw w = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  rw [this]
  exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)

theorem hecke_evalZero_symm {D : GLw w N → ℤ} (hD : HFn (KOs w N) D) (x : FiniteAdelicUnitaryGroup₄ B C → ℂ) :
    hk (KOs w N) ((act (tr1 (FiniteAdelicUnitaryGroup₄ B C))).comp j) D ((ev0 _).symm x) =
      (ev0 _).symm (hk (KOs w N) ((rt _).comp j) D x) :=
  (hecke_map_of_additive_intertwiner (ρ := (rt _).comp j) (ρ' := (act (tr1 (FiniteAdelicUnitaryGroup₄ B C))).comp j) (evB (FiniteAdelicUnitaryGroup₄ B C))
    (fun g v => evalZero_symm_rightTranslation _ v) hD x).symm
end HeckeEigenvectors

theorem eDual : ConjugatePlaceContragredient := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S π hH hc _ _ w ψ H hs hP
  have hw := HeckeEigenvectors.split_ne hs
  obtain ⟨j, Jj⟩ := HeckeEigenvectors.exists_isLocalSection (B := B) (C := C) (N := N) hw ψ
  obtain ⟨x, hx, x0, hf, t, ht, rfl⟩ := HeckeEigenvectors.of_hpoly Jj hP
  obtain ⟨e, he, hex⟩ := tSplAt (n := N) (E := k) (B := B) C w
  obtain ⟨ψ', hψ'⟩ := hex ψ
  have hv : ∀ a, Valued.v (e a) = Valued.v a := he.1
  have hv' : ∀ a, Valued.v (e.symm a) = Valued.v a := fun a => by rw [← hv, e.apply_symm_apply]
  have iwc : ∀ g, splitPlaceProjection C ψ' g = HeckeEigenvectors.tm e (splitPlaceProjection C ψ g⁻¹) := fun g => Units.ext (by
    rw [HeckeEigenvectors.transposeMap_val, coe_splitMatrixComponent, coe_splitMatrixComponent, ← hψ']
    congr 2
    rw [dagger_eq_inv_of_unitary, inv_inv])
  have iwc' : ∀ g, splitPlaceProjection C ψ g⁻¹ = HeckeEigenvectors.tm e.symm (splitPlaceProjection C ψ' g) := fun g => by rw [iwc, HeckeEigenvectors.transposeMap_symm_transposeMap]
  have kw : ∀ u, u ∈ Kw C ψ' ↔ u ∈ Kw C ψ := fun u => by
    have h1 : u ∈ LocalUnitarySubgroup₂ B C (conjPlace k w) ↔ u ∈ LocalUnitarySubgroup₂ B C w := by rw [Gv_conjugate_place]
    refine ⟨fun h => ⟨h1.1 h.1, ?_⟩, fun h => ⟨h1.2 h.1, ?_⟩⟩
    · have := HeckeEigenvectors.tm_mem_KO e.symm hv' h.2
      rw [← iwc', ← LocalHeckeLift.mem_kos, map_inv] at this
      exact (LocalHeckeLift.mem_kos _).1 (by simpa using inv_mem this)
    · rw [iwc, map_inv]
      exact HeckeEigenvectors.tm_mem_KO e hv ((LocalHeckeLift.mem_kos _).1 (inv_mem ((LocalHeckeLift.mem_kos _).2 h.2)))
  have ts : ∀ g i, splitPlaceProjection C ψ' g ∈ HeckeDoubleCoset₂ (conjPlace k w) N i ↔ (splitPlaceProjection C ψ g)⁻¹ ∈ HeckeDoubleCoset₂ w N i := fun g i => by
    constructor
    · intro h
      have := HeckeEigenvectors.tm_mem_Tset e.symm hv' h
      rwa [← iwc', map_inv] at this
    · intro h
      rw [iwc, map_inv]
      exact HeckeEigenvectors.tm_mem_Tset e hv h
  have hf' : (HeckeEigenvectors.ev0 _).symm x ∈ subgroupFixedVectors (KOs w N) ((act (tr1 (FiniteAdelicUnitaryGroup₄ B C))).comp j) := Hk.mem_subgroupFixedVectors₂.2 fun c hc' => by
    change act (tr1 (FiniteAdelicUnitaryGroup₄ B C)) (j c) _ = _
    rw [← HeckeEigenvectors.evalZero_symm_rightTranslation]
    exact congrArg _ (Hk.mem_subgroupFixedVectors₂.1 hf c hc')
  have eT : ∀ i ≤ N, IsHeckeEigenvectorAt C (tr1 _) ψ' i ((HeckeEigenvectors.ev0 _).symm x) (t (N - i) / t N) := fun i hi => by
    have hA : ∀ g, HeckeEigenvectors.AdjointHeckeIndicator w N i g = if g ∈ {g : GLw w N | g⁻¹ ∈ HeckeDoubleCoset₂ w N i} then 1 else 0 :=
      fun g => HeckeEigenvectors.heckeIndicator_eq_ite i g⁻¹
    obtain ⟨J, hJ⟩ := HeckeEigenvectors.exists_J (B := B) (C := C) Jj (HeckeEigenvectors.isHeckeFunction_adjointHeckeIndicator w hi) hA
    refine ⟨J, fun a ha => ?_, fun g hg hT => ?_, ?_⟩
    · exact ⟨by rw [Gv_conjugate_place]; exact (hJ.1 a ha).1, (ts a i).2 (by simpa using (hJ.1 a ha).2)⟩
    · have := hJ.2 g (by rwa [Gv_conjugate_place] at hg) ((by simpa [map_inv] using (ts g i).1 hT))
      simpa only [kw] using this
    · rw [HeckeEigenvectors.sum_J Jj (HeckeEigenvectors.isHeckeFunction_adjointHeckeIndicator w hi) hA hJ hf', HeckeEigenvectors.hecke_evalZero_symm (HeckeEigenvectors.isHeckeFunction_adjointHeckeIndicator w hi),
        (HeckeEigenvectors.hk_Tv_eigenvalue_div w hi hf (ht _ (Nat.sub_le N i)) (ht N le_rfl) x0).2]
      exact (HeckeEigenvectors.ev0 _).symm.map_smul _ _
  have tN := (HeckeEigenvectors.hk_Tv_eigenvalue_div w (Nat.zero_le N) hf (ht _ (Nat.sub_le N 0)) (ht N le_rfl) x0).1
  have t0 := HeckeEigenvectors.t0_eq hf x0 (ht 0 (Nat.zero_le _))
  obtain ⟨α, hα⟩ := HeckeEigenvectors.exists_roots (N := N) (q := qw w) t0
  refine ⟨ψ', _, hx, fun h => x0 (by simpa using h), fun u hu => ?_, fun i => t (N - i) / t N, eT, ?_⟩
  · have hu' := (kw u).1 hu
    rw [← Jj.localSection_localComponent hu'.1]
    exact Hk.mem_subgroupFixedVectors₂.1 hf' _ (HeckeEigenvectors.localComponent_mem_integral hu')
  · rw [hα, HeckeEigenvectors.dualPolynomial_prod_X_sub_C, HeckeEigenvectors.residueCard_conjugatePlace, HeckeEigenvectors.hpoly_dual (HeckeEigenvectors.residueCard_pos₄ w) hα tN fun _ _ => rfl]
end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField TensorProduct Matrix Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k}

def barU : (UnitarySimilitudeGroupType B C → ℂ) →+ (FiniteAdelicUnitaryGroup₄ B C → ℂ) where
  toFun y u := conj (y (unitaryToSimilitude₃ u))
  map_zero' := by funext u; simp
  map_add' y y' := by funext u; simp

theorem conjRestriction_apply (y : UnitarySimilitudeGroupType B C → ℂ) (u : FiniteAdelicUnitaryGroup₄ B C) : barU y u = conj (y (unitaryToSimilitude₃ u)) := rfl

theorem conjRestriction_smul (c : ℂ) (y : UnitarySimilitudeGroupType B C → ℂ) : barU (c • y) = conj c • barU y := by
  funext u; simp [conjRestriction_apply]
end HeckeEigenvectors

theorem eHk : EHk := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S π hH hc _ _
  have hn : 0 < N := by have := hH.one; omega
  obtain ⟨V₀, h1, h2⟩ := HeckeEigenvectors.ex_V hc.1 hc.2.1
  refine ⟨fun w ψ H H' hs h h' => ?_, fun P w ψ a y α _ hext hs hI hy y0 hE => ?_⟩
  · obtain ⟨j, Jj⟩ := HeckeEigenvectors.exists_isLocalSection (B := B) (C := C) (N := N) (HeckeEigenvectors.split_ne hs) ψ
    obtain ⟨x, hx, x0, hf, t, ht, rfl⟩ := HeckeEigenvectors.of_hpoly Jj h
    obtain ⟨x', hx', x0', hf', t', ht', rfl⟩ := HeckeEigenvectors.of_hpoly Jj h'
    obtain ⟨V₁, -, a1, b1, e1⟩ := HeckeEigenvectors.sc_fix hc (HeckeEigenvectors.mem_sc.2 hx) V₀ h1 h2
    obtain ⟨V₂, l, a2, b2, e2⟩ := HeckeEigenvectors.sc_fix hc (HeckeEigenvectors.mem_sc.2 hx') V₁ a1 b1
    exact HeckeEigenvectors.hpoly_congr (HeckeEigenvectors.eig_uniq hc Jj a2 b2 (HeckeEigenvectors.mem_sc.2 hx) (HeckeEigenvectors.mem_sc.2 hx') x0 x0'
      (Hk.mem_subgroupFixedVectors₂.2 fun u hu => Hk.mem_subgroupFixedVectors₂.1 e1 u (l hu)) e2 hf hf' ht ht')
  · obtain ⟨j, Jj⟩ := HeckeEigenvectors.exists_isLocalSection (B := B) (C := C) (N := N) (HeckeEigenvectors.split_ne hs) ψ
    have aj : ∀ g, a g = unitaryToSimilitude₃ (j g) := fun g => LocalHeckeLift.isLocalAtPlace_ext ψ (hI g).1 ⟨j g, Jj.gv g, rfl⟩
      ((hI g).2.trans (Jj.ii g).symm)
    obtain ⟨hfix, t, ht, hp⟩ := hE
    have hA : ∀ g v, HeckeEigenvectors.barU (B := B) (C := C) (((rt _).comp a) g v) = ((rt _).comp j) g (HeckeEigenvectors.barU v) := fun g v => by
      funext u
      simp only [MonoidHom.comp_apply, HeckeEigenvectors.rightTranslation_apply₈, HeckeEigenvectors.conjRestriction_apply, aj, map_mul]
    have hmem : (HeckeEigenvectors.ev0 _).symm (HeckeEigenvectors.barU y) ∈ π := hext.1 y hy
    have b0 : HeckeEigenvectors.barU y ≠ 0 := fun h => y0 (hext.2 y hy fun u => by
      have := congrFun h u
      simpa [HeckeEigenvectors.conjRestriction_apply] using this)
    have hfix' : HeckeEigenvectors.barU y ∈ subgroupFixedVectors (KOs w N) ((rt _).comp j) := Hk.mem_subgroupFixedVectors₂.2 fun c hc' => by
      rw [← hA, Hk.mem_subgroupFixedVectors₂.1 hfix c hc']
    have hcj : ∀ i ≤ N, hk (KOs w N) ((rt _).comp j) (HeckeIndicator₂ w N i) (HeckeEigenvectors.barU y) = conj (t i) • HeckeEigenvectors.barU y := fun i hi => by
      rw [← HeckeEigenvectors.hecke_map_of_additive_intertwiner HeckeEigenvectors.barU hA (LocalHeckeLift.heckeFunction_heckeIndicator i), ht i hi, HeckeEigenvectors.conjRestriction_smul]
    obtain ⟨V, -, vo, vc, hV⟩ := HeckeEigenvectors.sc_fix hc (HeckeEigenvectors.mem_sc.2 hmem) V₀ h1 h2
    have hG := fun γ hγ z => HeckeEigenvectors.sc_left hc (HeckeEigenvectors.mem_sc.2 hmem) γ hγ z
    have adj := fun i (hi : i ≤ N) => HeckeEigenvectors.adj_rel hH.dat hn Jj vo vc hG b0 hV hfix' hcj hi
    have tN : t N ≠ 0 := fun h => (adj 0 (Nat.zero_le _)).1 (by simp [h])
    have hq := HeckeEigenvectors.hpoly_of Jj hmem b0 hfix' hcj
    rwa [HeckeEigenvectors.hpoly_congr (s := fun i => t (N - i) / t N) (fun i hi => by
      have := (adj i hi).2
      simpa [map_div₀] using this), HeckeEigenvectors.hpoly_dual (HeckeEigenvectors.residueCard_pos₄ w) hp tN fun _ _ => rfl] at hq
end UnitarySimilitudeShimura
end
end
