import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.HeckeData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {k : Type} [Field k] {m : ℕ}

def prk : (Fin (m + 1) → k) →ₗ[k] (Fin m → k) := LinearMap.funLeft k k Fin.succ
theorem tailProjection_apply (x : Fin (m + 1) → k) (i : Fin m) : prk x i = x i.succ := rfl
def e0 : Fin (m + 1) → k := Fin.cons 1 0
theorem tailProjection_cons (c : k) (s : Fin m → k) : prk (Fin.cons c s : Fin (m + 1) → k) = s := by
  funext i; simp [tailProjection_apply]
theorem cons_tailProjection (x : Fin (m + 1) → k) : (Fin.cons (x 0) (prk x) : Fin (m + 1) → k) = x := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [tailProjection_apply]
theorem cons_add (a b : k) (u v : Fin m → k) :
    (Fin.cons (a + b) (u + v) : Fin (m + 1) → k) = Fin.cons a u + Fin.cons b v := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem cons_smul (c a : k) (u : Fin m → k) :
    (Fin.cons (c * a) (c • u) : Fin (m + 1) → k) = c • Fin.cons a u := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem dropFirst_basis_zero : prk (e0 : Fin (m + 1) → k) = 0 := tailProjection_cons _ _
theorem e0_zero : (e0 : Fin (m + 1) → k) 0 = 1 := rfl
theorem eq_smul_of_tailProjection_eq_zero {x : Fin (m + 1) → k} (h : prk x = 0) : x = x 0 • e0 := by
  rw [← cons_tailProjection x, h]; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e0]

def cE (S' : Submodule k (Fin m → k)) : S'.comap prk ≃ₗ[k] k × S' where
  toFun x := (x.1 0, ⟨prk x.1, x.2⟩)
  invFun p := ⟨Fin.cons p.1 p.2, by simp [tailProjection_cons]⟩
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  left_inv x := Subtype.ext (cons_tailProjection x.1)
  right_inv p := by ext <;> simp [tailProjection_cons]

theorem finrank_comap (S' : Submodule k (Fin m → k)) :
    Module.finrank k (S'.comap prk) = Module.finrank k S' + 1 := by
  rw [(cE S').finrank_eq, Module.finrank_prod, Module.finrank_self, add_comm]

theorem eq_comap {T : Submodule k (Fin (m + 1) → k)} (h : e0 ∈ T) : T = (T.map prk).comap prk := by
  refine le_antisymm (Submodule.le_comap_map _ _) fun x hx => ?_
  obtain ⟨y, hy, e⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
  have h1 : x - y = (x - y) 0 • e0 := eq_smul_of_tailProjection_eq_zero (by rw [map_sub, e, sub_self])
  have : x = y + (x - y) 0 • e0 := by rw [← h1]; abel
  rw [this]; exact T.add_mem hy (T.smul_mem _ h)

theorem finrank_map_of_not {T : Submodule k (Fin (m + 1) → k)} (h : e0 ∉ T) :
    Module.finrank k (T.map prk) = Module.finrank k T := by
  have hi : Function.Injective (prk.comp T.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have e : (x : Fin (m + 1) → k) = (x : Fin (m + 1) → k) 0 • e0 := eq_smul_of_tailProjection_eq_zero hx
    by_contra hne
    have h0 : (x : Fin (m + 1) → k) 0 ≠ 0 := fun h0 => hne (Subtype.ext (by
      show (x : Fin (m + 1) → k) = 0
      rw [e, h0, zero_smul]))
    refine h ?_
    have : e0 = ((x : Fin (m + 1) → k) 0)⁻¹ • (x : Fin (m + 1) → k) := by
      calc e0 = ((x : Fin (m + 1) → k) 0)⁻¹ • ((x : Fin (m + 1) → k) 0 • e0) := by
            rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        _ = _ := by rw [← e]
    rw [this]; exact T.smul_mem _ x.2
  rw [← LinearMap.finrank_range_of_inj hi, LinearMap.range_comp, Submodule.range_subtype]
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {k : Type} [Field k] {m : ℕ}

def Tφ (S' : Submodule k (Fin m → k)) (φ : S' →ₗ[k] k) : Submodule k (Fin (m + 1) → k) where
  carrier := {x | ∃ s : S', prk x = s ∧ x 0 = φ s}
  add_mem' := by
    rintro x y ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩
    exact ⟨s + t, by simp [hs, ht], by simp [hs', ht']⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c x ⟨s, hs, hs'⟩
    exact ⟨c • s, by simp [hs], by simp [hs']⟩

theorem cons_mem (S' : Submodule k (Fin m → k)) (φ : S' →ₗ[k] k) (s : S') :
    (Fin.cons (φ s) (s : Fin m → k) : Fin (m + 1) → k) ∈ Tφ S' φ := ⟨s, tailProjection_cons _ _, rfl⟩

theorem map_Tφ (S' : Submodule k (Fin m → k)) (φ : S' →ₗ[k] k) : (Tφ S' φ).map prk = S' := by
  ext s
  constructor
  · rintro ⟨x, ⟨t, ht, -⟩, rfl⟩
    rw [ht]; exact t.2
  · intro hs
    exact ⟨_, cons_mem S' φ ⟨s, hs⟩, tailProjection_cons _ _⟩

theorem e0_not_Tφ (S' : Submodule k (Fin m → k)) (φ : S' →ₗ[k] k) : e0 ∉ Tφ S' φ := by
  rintro ⟨s, hs, hs'⟩
  have : s = 0 := Subtype.ext (by rw [← hs, dropFirst_basis_zero]; rfl)
  rw [this, map_zero, e0_zero] at hs'
  exact one_ne_zero hs'

theorem Tφ_inj (S' : Submodule k (Fin m → k)) : Function.Injective (Tφ S') := fun φ ψ e => by
  ext s
  have h := cons_mem S' φ s
  rw [e] at h
  obtain ⟨t, ht, ht'⟩ := h
  have : t = s := Subtype.ext (by rw [← ht, tailProjection_cons])
  rw [this] at ht'
  simpa using ht'

theorem Tφ_surj {T : Submodule k (Fin (m + 1) → k)} (h0 : e0 ∉ T) :
    ∃ φ, Tφ (T.map prk) φ = T := by
  have uniq : ∀ x ∈ T, ∀ y ∈ T, prk x = prk y → x = y := fun x hx y hy e => by
    have h1 : x - y = (x - y) 0 • e0 := eq_smul_of_tailProjection_eq_zero (by rw [map_sub, e, sub_self])
    by_contra hne
    have h2 : (x - y) 0 ≠ 0 := fun h2 => hne (sub_eq_zero.1 (by rw [h1, h2, zero_smul]))
    refine h0 ?_
    have : e0 = ((x - y) 0)⁻¹ • (x - y) := by
      calc e0 = ((x - y) 0)⁻¹ • ((x - y) 0 • e0) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        _ = _ := by rw [← h1]
    rw [this]; exact T.smul_mem _ (T.sub_mem hx hy)
  have ex : ∀ s : T.map prk, ∃ x ∈ T, prk x = s := fun s => Submodule.mem_map.1 s.2
  choose X hX hX' using ex
  let φ : T.map prk →ₗ[k] k :=
    { toFun := fun s => X s 0
      map_add' := fun s t => by
        have := uniq _ (hX (s + t)) _ (T.add_mem (hX s) (hX t)) (by simp [hX'])
        rw [this]; rfl
      map_smul' := fun c s => by
        have := uniq _ (hX (c • s)) _ (T.smul_mem c (hX s)) (by simp [hX'])
        rw [this]; rfl }
  refine ⟨φ, le_antisymm ?_ fun x hx => ⟨⟨prk x, Submodule.mem_map_of_mem hx⟩, rfl, ?_⟩⟩
  · rintro x ⟨s, hs, hs'⟩
    have : x = X s := by
      rw [← cons_tailProjection x, ← cons_tailProjection (X s), hs, hX', hs']; rfl
    rw [this]; exact hX s
  · have := uniq _ hx _ (hX ⟨prk x, Submodule.mem_map_of_mem hx⟩) (by rw [hX'])
    show x 0 = X _ 0
    rw [← this]
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

instance finSub (m : ℕ) : Finite (Submodule k (Fin m → k)) :=
  Finite.of_injective (fun S : Submodule k (Fin m → k) => (S : Set (Fin m → k))) SetLike.coe_injective

variable (k) in
def subs (m d : ℕ) : Finset (Submodule k (Fin m → k)) :=
  (Set.toFinite {S : Submodule k (Fin m → k) | Module.finrank k S = d}).toFinset
variable (k) in
def subspacesOfDimPred (m d : ℕ) : Finset (Submodule k (Fin m → k)) :=
  (Set.toFinite {S : Submodule k (Fin m → k) | Module.finrank k S + 1 = d}).toFinset
theorem mem_subspacesOfDim_iff {d : ℕ} {S : Submodule k (Fin m → k)} : S ∈ subs k m d ↔ Module.finrank k S = d := by
  simp [subs]
theorem mem_subspacesOfDimPred {d : ℕ} {S : Submodule k (Fin m → k)} : S ∈ subspacesOfDimPred k m d ↔ Module.finrank k S + 1 = d := by
  simp [subspacesOfDimPred]

theorem tailProjection_surjective : Function.Surjective (prk : (Fin (m + 1) → k) →ₗ[k] (Fin m → k)) := fun s =>
  ⟨Fin.cons 0 s, tailProjection_cons _ _⟩

theorem card_fib {d : ℕ} {S : Submodule k (Fin m → k)} (hS : S ∈ subs k m d) :
    (((subs k (m + 1) d).filter fun T => e0 ∉ T).filter fun T => T.map prk = S).card = Fintype.card k ^ d := by
  have e : ((((subs k (m + 1) d).filter fun T => e0 ∉ T).filter fun T => T.map prk = S) : Set _) =
      Set.range (Tφ S) := by
    ext T
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_range, mem_subspacesOfDim_iff]
    constructor
    · rintro ⟨⟨-, h0⟩, rfl⟩
      exact Tφ_surj h0
    · rintro ⟨φ, rfl⟩
      refine ⟨⟨?_, e0_not_Tφ S φ⟩, map_Tφ S φ⟩
      rw [← finrank_map_of_not (e0_not_Tφ S φ), map_Tφ]; exact mem_subspacesOfDim_iff.1 hS
  have : Finite (S →ₗ[k] k) := Module.finite_of_finite k
  let _ : Fintype (S →ₗ[k] k) := Fintype.ofFinite _
  rw [← Set.ncard_coe_finset, e, ← Nat.card_coe_set_eq, Nat.card_range_of_injective (Tφ_inj S),
    Nat.card_eq_fintype_card (α := S →ₗ[k] k), Module.card_eq_pow_finrank (K := k) (V := S →ₗ[k] k),
    Module.finrank_linearMap, Module.finrank_self,
    mul_one, mem_subspacesOfDim_iff.1 hS]

theorem sum_map_tailProjection {M : Type} [AddCommMonoid M] (f : Submodule k (Fin m → k) → M) (d : ℕ) :
    ∑ T ∈ subs k (m + 1) d, f (T.map prk) =
      ∑ S ∈ subspacesOfDimPred k m d, f S + (Fintype.card k ^ d) • ∑ S ∈ subs k m d, f S := by
  rw [← Finset.sum_filter_add_sum_filter_not (subs k (m + 1) d) (fun T => e0 ∈ T)]
  congr 1
  · refine Finset.sum_nbij' (fun T => T.map prk) (fun S => S.comap prk) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, mem_subspacesOfDim_iff, mem_subspacesOfDimPred] at hT ⊢
      have := finrank_comap (T.map prk)
      rw [← eq_comap hT.2] at this; omega
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, mem_subspacesOfDim_iff, mem_subspacesOfDimPred] at hS ⊢
      refine ⟨by rw [finrank_comap, hS], ?_⟩
      rw [Submodule.mem_comap, dropFirst_basis_zero]; exact S.zero_mem
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter] at hT
      exact (eq_comap hT.2).symm
    · intro S _
      exact Submodule.map_comap_eq_of_surjective tailProjection_surjective S
    · intro T _; rfl
  · rw [Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun T => T.map prk) (t := subs k m d)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.1 hT).2]), Finset.sum_const,
        card_fib hS]
    · intro T hT
      simp only [Finset.mem_filter, mem_subspacesOfDim_iff] at hT ⊢
      rw [finrank_map_of_not hT.2, hT.1]
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open Matrix IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace LocalHeckeLift
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

theorem nv' (x : Ew E w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff

theorem mem_integralGLSet_iff (g : GLw w N) : g ∈ IntegralGLSet w N ↔ SymplecticTransfer.IsIntegralMatrix₃ w g.val ∧ SymplecticTransfer.IsIntegralMatrix₃ w (g⁻¹).val := by
  exact ⟨fun h => ⟨fun i j => (nv' _).2 (h.1 i j), fun i j => (nv' _).2 (h.2 i j)⟩,
    fun h => ⟨fun i j => (nv' _).1 (h.1 i j), fun i j => (nv' _).1 (h.2 i j)⟩⟩

theorem kos_eq : KOs w N = SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
  unfold KOs SymplecticTransfer.IntegralGLSubgroup
  congr 1
  ext g; exact mem_integralGLSet_iff g

theorem mem_kos (g : GLw w N) : g ∈ KOs w N ↔ g ∈ IntegralGLSet w N := by
  rw [kos_eq, mem_integralGLSet_iff]; exact SymplecticTransfer.mem_integralGLSubgroup

def tr (g : GLw w N) : GLw w N :=
  ⟨g.valᵀ, (g⁻¹).valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩

theorem tr_val (g : GLw w N) : (tr g).val = g.valᵀ := rfl

theorem tr_mul (x y : GLw w N) : tr (x * y) = tr y * tr x :=
  Units.ext (by simp [tr_val, transpose_mul])

theorem tr_tr (x : GLw w N) : tr (tr x) = x := Units.ext (by simp [tr_val])

theorem tr_inv_val (x : GLw w N) : ((tr x)⁻¹).val = (x⁻¹).valᵀ := rfl

theorem tr_mem {k : GLw w N} (hk : k ∈ KOs w N) : tr k ∈ KOs w N := by
  rw [mem_kos, mem_integralGLSet_iff] at *
  exact ⟨fun i j => hk.1 j i, fun i j => hk.2 j i⟩

theorem transpose_diagonalUnit (t : Fin N → (Ew E w)ˣ) : tr (SymplecticTransfer.dg t) = SymplecticTransfer.dg t :=
  Units.ext (by simp [tr_val, SymplecticTransfer.dg])

theorem transpose_mem_doubleCoset₂ (g : GLw w N) : ∃ k ∈ KOs w N, ∃ k' ∈ KOs w N, tr g = k * g * k' := by
  obtain ⟨k, hk, t, k', hk', e⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL g
  rw [← kos_eq] at hk hk'
  refine ⟨tr k' * k⁻¹, mul_mem (tr_mem hk') (inv_mem hk), k'⁻¹ * tr k, mul_mem (inv_mem hk') (tr_mem hk), ?_⟩
  rw [e, tr_mul, tr_mul, transpose_diagonalUnit]
  group

theorem conv_comm {φ ψ : GLw w N → ℤ} (hφ : HFn (KOs w N) φ) (hψ : HFn (KOs w N) ψ) :
    conv (KOs w N) φ ψ = conv (KOs w N) ψ φ :=
  gelfand tr tr_mul tr_tr (fun _ => tr_mem) transpose_mem_doubleCoset₂ hφ hψ

def dj (j : ℕ) (x : (Ew E w)ˣ) : GLw w N := SymplecticTransfer.dg fun i => if i.val < j then x else 1

theorem partialDiagonal_val (j : ℕ) (x : (Ew E w)ˣ) :
    (dj j x : GLw w N).val = diagonal fun i => if i.val < j then x.val else 1 := by
  simp only [dj, SymplecticTransfer.dg]
  show diagonal _ = _
  congr 1; funext i; split_ifs <;> rfl

theorem dj_map_mul (j : ℕ) (x y : (Ew E w)ˣ) : (dj j (x * y) : GLw w N) = dj j x * dj j y := by
  refine Units.ext ?_
  rw [Units.val_mul, partialDiagonal_val, partialDiagonal_val, partialDiagonal_val, diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

theorem inv_dj (j : ℕ) (x : (Ew E w)ˣ) : ((dj j x : GLw w N)⁻¹) = dj j x⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← dj_map_mul, mul_inv_cancel]
  exact Units.ext (by rw [partialDiagonal_val]; simp)

theorem IntM_dj_of_valuation_eq_one (j : ℕ) {x : (Ew E w)ˣ} (hx : Valued.v x.val = 1) : IsIntegralLocalMatrix₂ (dj j x : GLw w N).val := by
  intro a b
  rw [partialDiagonal_val]
  by_cases e : a = b
  · subst e
    rw [diagonal_apply_eq]
    split_ifs <;> simp [hx]
  · simp [diagonal_apply_ne _ e]

theorem partialDiagonal_mem_integral (j : ℕ) {x : (Ew E w)ˣ} (hx : Valued.v x.val = 1) : dj j x ∈ KOs w N := by
  rw [mem_kos]
  refine ⟨IntM_dj_of_valuation_eq_one j hx, ?_⟩
  rw [inv_dj]
  exact IntM_dj_of_valuation_eq_one j (by simp [hx])

theorem exists_eq_mul_mul_of_mem_Tset {j : ℕ} {g g₀ : GLw w N} (h : g ∈ HeckeDoubleCoset₂ w N j) (h₀ : g₀ ∈ HeckeDoubleCoset₂ w N j) :
    ∃ u ∈ KOs w N, ∃ v ∈ KOs w N, g = u * g₀ * v := by
  obtain ⟨a, ha, b, hb, x, hx, e⟩ := h
  obtain ⟨a₀, ha₀, b₀, hb₀, x₀, hx₀, e₀⟩ := h₀
  have n1 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hx; exact WithZero.exp_ne_zero hx.symm
  have n0 : x₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hx₀; exact WithZero.exp_ne_zero hx₀.symm
  have g1 : g = a * dj j (Units.mk0 x n1) * b := Units.ext (by simp only [Units.val_mul, partialDiagonal_val, e]; rfl)
  have g0 : g₀ = a₀ * dj j (Units.mk0 x₀ n0) * b₀ := Units.ext (by simp only [Units.val_mul, partialDiagonal_val, e₀]; rfl)
  have hy : Valued.v (Units.mk0 x n1 * (Units.mk0 x₀ n0)⁻¹).val = 1 := by
    simp [hx, hx₀]
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  have e2 : (dj j (Units.mk0 x n1) : GLw w N) = dj j (Units.mk0 x n1 * (Units.mk0 x₀ n0)⁻¹) * dj j (Units.mk0 x₀ n0) := by
    rw [← dj_map_mul, inv_mul_cancel_right]
  refine ⟨a * dj j (Units.mk0 x n1 * (Units.mk0 x₀ n0)⁻¹) * a₀⁻¹, mul_mem (mul_mem ((mem_kos _).2 ha) (partialDiagonal_mem_integral j hy))
    (inv_mem ((mem_kos _).2 ha₀)), b₀⁻¹ * b, mul_mem (inv_mem ((mem_kos _).2 hb₀)) ((mem_kos _).2 hb), ?_⟩
  rw [g1, g0, e2]
  group

theorem mul_mem_Tset_left {j : ℕ} {g u : GLw w N} (hu : u ∈ KOs w N) (h : g ∈ HeckeDoubleCoset₂ w N j) : u * g ∈ HeckeDoubleCoset₂ w N j := by
  obtain ⟨a, ha, b, hb, x, hx, e⟩ := h
  refine ⟨u * a, (mem_kos _).1 (mul_mem hu ((mem_kos _).2 ha)), b, hb, x, hx, ?_⟩
  simp [e, Matrix.mul_assoc]

theorem mul_mem_Tset_right {j : ℕ} {g u : GLw w N} (hu : u ∈ KOs w N) (h : g ∈ HeckeDoubleCoset₂ w N j) : g * u ∈ HeckeDoubleCoset₂ w N j := by
  obtain ⟨a, ha, b, hb, x, hx, e⟩ := h
  refine ⟨a, ha, b * u, (mem_kos _).1 (mul_mem ((mem_kos _).2 hb) hu), x, hx, ?_⟩
  simp [e, Matrix.mul_assoc]

theorem heckeFunction_heckeIndicator (j : ℕ) : HFn (KOs w N) (HeckeIndicator₂ w N j) := by
  have ho : IsOpen (KOs w N : Set (GLw w N)) := by rw [kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open
  have hc : IsCompact (KOs w N : Set (GLw w N)) := by rw [kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · have : a * g ∈ HeckeDoubleCoset₂ w N j ↔ g ∈ HeckeDoubleCoset₂ w N j := ⟨fun h => by simpa using mul_mem_Tset_left (inv_mem ha) h, mul_mem_Tset_left ha⟩
    simp only [HeckeIndicator₂, Set.indicator, this, Pi.one_apply]
  · have : g * a ∈ HeckeDoubleCoset₂ w N j ↔ g ∈ HeckeDoubleCoset₂ w N j := ⟨fun h => by simpa using mul_mem_Tset_right (inv_mem ha) h, mul_mem_Tset_right ha⟩
    simp only [HeckeIndicator₂, Set.indicator, this, Pi.one_apply]
  · by_cases hne : (HeckeDoubleCoset₂ w N j).Nonempty
    · obtain ⟨g₀, h₀⟩ := hne
      obtain ⟨J, h1, h2⟩ := exists_isReps (KOs w N) ho hc g₀
      refine (J.finite_toSet.image (fun x : GLw w N => (x : GLw w N ⧸ KOs w N))).subset fun δ hδ => ?_
      have hδ' : δ.out ∈ HeckeDoubleCoset₂ w N j := by
        by_contra x; exact hδ (Set.indicator_of_notMem x _)
      obtain ⟨u, hu, v, hv, e⟩ := exists_eq_mul_mul_of_mem_Tset hδ' h₀
      obtain ⟨j', ⟨hj, hm⟩, -⟩ := h2 u hu v hv
      refine ⟨j', Finset.mem_coe.2 hj, ?_⟩
      show (j' : GLw w N ⧸ KOs w N) = δ
      rw [← QuotientGroup.out_eq' δ, QuotientGroup.eq, e]
      exact hm
    · refine Set.Finite.subset Set.finite_empty fun δ hδ => ?_
      have hδ' : δ.out ∈ HeckeDoubleCoset₂ w N j := by
        by_contra x; exact hδ (Set.indicator_of_notMem x _)
      exact (hne ⟨_, hδ'⟩).elim

end LocalHeckeLift
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

theorem mem_integralGL_iff {g : GLw w N} : g ∈ KOs w N ↔ IsIntegralLocalMatrix₂ g.val ∧ IsIntegralLocalMatrix₂ (g⁻¹).val := by
  rw [LocalHeckeLift.mem_kos]; rfl

variable (w) in
theorem ex_unif : ∃ ϖ : Ew E w, Valued.v ϖ = WithZero.exp (-1 : ℤ) :=
  HeightOneSpectrum.valuedAdicCompletion_surjective E w _

theorem unif_ne {ϖ : Ew E w} (h : Valued.v ϖ = WithZero.exp (-1 : ℤ)) : ϖ ≠ 0 := fun e => by
  rw [e, map_zero] at h; exact WithZero.zero_ne_coe h

variable (w) in
def pw : (Ew E w)ˣ := Units.mk0 (ex_unif w).choose (unif_ne (ex_unif w).choose_spec)
theorem valuation_uniformizer₃ : Valued.v (pw w).val = WithZero.exp (-1 : ℤ) := (ex_unif w).choose_spec

variable (w N) in
def dj (j : ℕ) : GLw w N := LocalHeckeLift.dj j (pw w)

theorem diagUniformizer_val (j : ℕ) : (dj w N j).val = diagonal fun i : Fin N => if i.val < j then (pw w).val else 1 :=
  LocalHeckeLift.partialDiagonal_val j _

theorem diagUniformizer_mem_heckeDoubleCoset (j : ℕ) : dj w N j ∈ HeckeDoubleCoset₂ w N j :=
  ⟨1, mem_integralGL_iff.1 (one_mem _), 1, mem_integralGL_iff.1 (one_mem _), _, valuation_uniformizer₃, by rw [diagUniformizer_val]; simp⟩

theorem mem_Tset_iff_doubleCoset_dj {j : ℕ} {g : GLw w N} :
    g ∈ HeckeDoubleCoset₂ w N j ↔ ∃ a ∈ KOs w N, ∃ b ∈ KOs w N, g = a * dj w N j * b := by
  refine ⟨fun h => LocalHeckeLift.exists_eq_mul_mul_of_mem_Tset h (diagUniformizer_mem_heckeDoubleCoset j), ?_⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  exact LocalHeckeLift.mul_mem_Tset_right hb (LocalHeckeLift.mul_mem_Tset_left ha (diagUniformizer_mem_heckeDoubleCoset j))

theorem v_det_K {a : GLw w N} (ha : a ∈ KOs w N) : Valued.v a.val.det = 1 := by
  rw [LocalHeckeLift.kos_eq, SymplecticTransfer.mem_integralGL_iff_norm_det] at ha
  refine le_antisymm ((Valued.toNormedField.norm_le_one_iff).1 ha.2.le) (not_lt.1 fun h => ?_)
  have := (Valued.toNormedField.norm_lt_one_iff).2 h
  rw [ha.2] at this; exact lt_irrefl _ this

theorem valuation_det_diagUniformizer {j : ℕ} (hj : j ≤ N) : Valued.v (dj w N j).val.det = WithZero.exp (-(j : ℤ)) := by
  rw [diagUniformizer_val, det_diagonal, map_prod]
  simp only [apply_ite (Valued.v : Ew E w → _), valuation_uniformizer₃, map_one]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Fin.card_filter_val_lt,
    min_eq_right hj, ← WithZero.exp_nsmul]
  simp

theorem v_det_T {j : ℕ} (hj : j ≤ N) {g : GLw w N} (hg : g ∈ HeckeDoubleCoset₂ w N j) :
    Valued.v g.val.det = WithZero.exp (-(j : ℤ)) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_Tset_iff_doubleCoset_dj.1 hg
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, map_mul, map_mul, v_det_K ha, v_det_K hb,
    valuation_det_diagUniformizer hj, one_mul, mul_one]
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

variable (w) in
abbrev LocalIntegerRing : Type := w.adicCompletionIntegers E
variable (w) in
abbrev kw : Type := IsLocalRing.ResidueField (LocalIntegerRing w)

theorem mem_adicCompletionIntegers_iff_valuation_le_one {x : Ew E w} : x ∈ w.adicCompletionIntegers E ↔ Valued.v x ≤ 1 :=
  HeightOneSpectrum.mem_adicCompletionIntegers _ E w

def IsIntegralLocalVector₂ (x : Fin n → Ew E w) : Prop := ∀ i, Valued.v (x i) ≤ 1
def integralLiftVector (x : Fin n → Ew E w) : Fin n → LocalIntegerRing w := fun i =>
  if h : Valued.v (x i) ≤ 1 then ⟨x i, mem_adicCompletionIntegers_iff_valuation_le_one.2 h⟩ else 0
def integralLiftMatrix (M : Matrix (Fin n) (Fin n) (Ew E w)) : Matrix (Fin n) (Fin n) (LocalIntegerRing w) := Matrix.of fun i j =>
  if h : Valued.v (M i j) ≤ 1 then ⟨M i j, mem_adicCompletionIntegers_iff_valuation_le_one.2 h⟩ else 0
def residueVector₂ (x : Fin n → Ew E w) : Fin n → kw w := fun i => IsLocalRing.residue _ (integralLiftVector x i)
def bar (M : Matrix (Fin n) (Fin n) (Ew E w)) : Matrix (Fin n) (Fin n) (kw w) :=
  (integralLiftMatrix M).map (IsLocalRing.residue _)
def Lam (S : Submodule (kw w) (Fin n → kw w)) : Set (Fin n → Ew E w) := {x | IsIntegralLocalVector₂ x ∧ residueVector₂ x ∈ S}

variable (w) in
abbrev co : LocalIntegerRing w →+* Ew E w := (w.adicCompletionIntegers E).subtype

theorem int_co (y : LocalIntegerRing w) : Valued.v (co w y) ≤ 1 := mem_adicCompletionIntegers_iff_valuation_le_one.1 y.2
theorem integralLift_coe (y : LocalIntegerRing w) :
    (if h : Valued.v (co w y) ≤ 1 then (⟨co w y, mem_adicCompletionIntegers_iff_valuation_le_one.2 h⟩ : LocalIntegerRing w) else 0) = y := by
  rw [dif_pos (int_co y)]; rfl
theorem coe_integralLift {x : Ew E w} (hx : Valued.v x ≤ 1) :
    co w (if h : Valued.v x ≤ 1 then (⟨x, mem_adicCompletionIntegers_iff_valuation_le_one.2 h⟩ : LocalIntegerRing w) else 0) = x := by
  rw [dif_pos hx]; rfl
theorem toOv_co_comp (y : Fin n → LocalIntegerRing w) : integralLiftVector (co w ∘ y) = y := by
  funext i; simp only [integralLiftVector, Function.comp_apply, dif_pos (int_co (y i))]; rfl
theorem co_comp_toOv {x : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) : co w ∘ integralLiftVector x = x := by
  funext i; simp only [integralLiftVector, Function.comp_apply, dif_pos (hx i)]; rfl
theorem integralLiftMatrix_co (A : Matrix (Fin n) (Fin n) (LocalIntegerRing w)) : integralLiftMatrix (A.map (co w)) = A := by
  refine Matrix.ext fun i j => ?_
  simp only [integralLiftMatrix, Matrix.of_apply, map_apply]
  exact integralLift_coe (A i j)
theorem co_integralLiftMatrix {M : Matrix (Fin n) (Fin n) (Ew E w)} (hM : IsIntegralLocalMatrix₂ M) : (integralLiftMatrix M).map (co w) = M := by
  refine Matrix.ext fun i j => ?_
  simp only [integralLiftMatrix, Matrix.of_apply, map_apply]
  exact coe_integralLift (hM i j)

theorem mulVec_co (A : Matrix (Fin n) (Fin n) (LocalIntegerRing w)) (y : Fin n → LocalIntegerRing w) :
    A.map (co w) *ᵥ (co w ∘ y) = co w ∘ (A *ᵥ y) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum]

theorem isIntegralLocalVector_mulVec_and_integralLift {M : Matrix (Fin n) (Fin n) (Ew E w)} (hM : IsIntegralLocalMatrix₂ M) {x : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) :
    IsIntegralLocalVector₂ (M *ᵥ x) ∧ integralLiftVector (M *ᵥ x) = integralLiftMatrix M *ᵥ integralLiftVector x := by
  rw [← co_integralLiftMatrix hM, ← co_comp_toOv hx, mulVec_co, toOv_co_comp, integralLiftMatrix_co, toOv_co_comp]
  exact ⟨fun i => int_co _, rfl⟩

theorem residueVector_mulVec {M : Matrix (Fin n) (Fin n) (Ew E w)} (hM : IsIntegralLocalMatrix₂ M) {x : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) :
    residueVector₂ (M *ᵥ x) = bar M *ᵥ residueVector₂ x := by
  funext i
  simp only [residueVector₂, bar, (isIntegralLocalVector_mulVec_and_integralLift hM hx).2]
  exact RingHom.map_mulVec _ _ _ _

theorem bar_mul {M M' : Matrix (Fin n) (Fin n) (Ew E w)} (hM : IsIntegralLocalMatrix₂ M) (hM' : IsIntegralLocalMatrix₂ M') :
    bar (M * M') = bar M * bar M' := by
  rw [bar, bar, bar, ← co_integralLiftMatrix hM, ← co_integralLiftMatrix hM', ← Matrix.map_mul, integralLiftMatrix_co, integralLiftMatrix_co, integralLiftMatrix_co, Matrix.map_mul]

theorem bar_one : bar (1 : Matrix (Fin n) (Fin n) (Ew E w)) = 1 := by
  rw [bar, show (1 : Matrix (Fin n) (Fin n) (Ew E w)) = (1 : Matrix (Fin n) (Fin n) (LocalIntegerRing w)).map (co w) by simp,
    integralLiftMatrix_co]; simp

theorem isIntegralLocalMatrix_mul_square {M M' : Matrix (Fin n) (Fin n) (Ew E w)} (hM : IsIntegralLocalMatrix₂ M) (hM' : IsIntegralLocalMatrix₂ M') : IsIntegralLocalMatrix₂ (M * M') := by
  rw [← co_integralLiftMatrix hM, ← co_integralLiftMatrix hM', ← Matrix.map_mul]; exact fun i j => int_co _

theorem bar_inv {a : GLw w n} (ha : a ∈ KOs w n) : bar a.val * bar (a⁻¹).val = 1 := by
  have h := mem_integralGL_iff.1 ha
  rw [← bar_mul h.1 h.2, ← Units.val_mul, mul_inv_cancel, Units.val_one, bar_one]
theorem bar_inv' {a : GLw w n} (ha : a ∈ KOs w n) : bar (a⁻¹).val * bar a.val = 1 := by
  have h := mem_integralGL_iff.1 ha
  rw [← bar_mul h.2 h.1, ← Units.val_mul, inv_mul_cancel, Units.val_one, bar_one]

theorem exists_integral_residueVector_eq (s : Fin n → kw w) : ∃ x, IsIntegralLocalVector₂ x ∧ residueVector₂ x = s := by
  choose y hy using fun i => IsLocalRing.residue_surjective (s i)
  refine ⟨co w ∘ y, fun i => int_co _, ?_⟩
  show (fun i => IsLocalRing.residue _ (integralLiftVector (co w ∘ y) i)) = s
  rw [toOv_co_comp]; exact funext hy

theorem Lam_inj {S S' : Submodule (kw w) (Fin n → kw w)} (h : Lam S = Lam S') : S = S' := by
  ext s
  obtain ⟨x, hx, rfl⟩ := exists_integral_residueVector_eq s
  have : x ∈ Lam S ↔ x ∈ Lam S' := by rw [h]
  simpa [Lam, hx] using this

theorem K_image {a : GLw w n} (ha : a ∈ KOs w n) (S : Submodule (kw w) (Fin n → kw w)) :
    (a.val *ᵥ ·) '' Lam S = Lam (S.map (bar a.val).mulVecLin) := by
  have h := mem_integralGL_iff.1 ha
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
    exact ⟨(isIntegralLocalVector_mulVec_and_integralLift h.1 hy).1, by rw [residueVector_mulVec h.1 hy]; exact ⟨_, hs, rfl⟩⟩
  · rintro ⟨hx, s, hs, e⟩
    have hy := isIntegralLocalVector_mulVec_and_integralLift h.2 hx
    refine ⟨(a⁻¹).val *ᵥ x, ⟨hy.1, ?_⟩, ?_⟩
    · rw [residueVector_mulVec h.2 hx, ← e, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, bar_inv' ha, Matrix.one_mulVec]
      exact hs
    · simp [Matrix.mulVec_mulVec]

theorem lat_eq (g : GLw w n) : lat w n g = (g.val *ᵥ ·) '' {y | IsIntegralLocalVector₂ y} := by
  ext x; simp only [lat, IsIntegralLocalVector₂, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩

theorem Lam_top : Lam (⊤ : Submodule (kw w) (Fin n → kw w)) = {y | IsIntegralLocalVector₂ y} := by
  ext x; simp [Lam]

theorem lat_mul (g h : GLw w n) : lat w n (g * h) = (g.val *ᵥ ·) '' lat w n h := by
  rw [lat_eq, lat_eq, Set.image_image]; simp [Matrix.mulVec_mulVec]

theorem lat_K {a : GLw w n} (ha : a ∈ KOs w n) : lat w n a = {y | IsIntegralLocalVector₂ y} := by
  rw [lat_eq, ← Lam_top, K_image ha, Submodule.map_top, LinearMap.range_eq_top.2]
  intro s
  refine ⟨bar (a⁻¹).val *ᵥ s, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, bar_inv ha, Matrix.one_mulVec]

theorem lat_mul_K (g : GLw w n) {a : GLw w n} (ha : a ∈ KOs w n) : lat w n (g * a) = lat w n g := by
  rw [lat_mul, lat_K ha, lat_eq]

theorem lat_col {g h : GLw w n} (e : lat w n g = lat w n h) : IsIntegralLocalMatrix₂ (h⁻¹ * g).val := by
  intro i j
  have h1 : g.val *ᵥ Pi.single j 1 ∈ lat w n g := ⟨Pi.single j 1, fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_apply, hk], rfl⟩
  rw [e] at h1
  obtain ⟨y, hy, hy'⟩ := h1
  have h2 : (h⁻¹ * g).val *ᵥ Pi.single j 1 = y := by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hy', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have h3 := congrFun h2 i
  rw [Matrix.mulVec_single_one] at h3
  have h4 : (h⁻¹ * g).val i j = y i := by rw [← h3]; rfl
  rw [h4]; exact hy i

theorem lat_inj {g h : GLw w n} (e : lat w n g = lat w n h) : h⁻¹ * g ∈ KOs w n := by
  refine mem_integralGL_iff.2 ⟨lat_col e, ?_⟩
  rw [_root_.mul_inv_rev, inv_inv]; exact lat_col e.symm
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem le_exp_neg_one {a : WithZero (Multiplicative ℤ)} (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

theorem isUnit_iff_v (y : LocalIntegerRing w) : IsUnit y ↔ Valued.v (co w y) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := int_co u.val
    have h2 := int_co u.inv
    have h3 : Valued.v (co w u.val) * Valued.v (co w u.inv) = 1 := by
      rw [← map_mul, ← map_mul, u.val_inv, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : WithZero (Multiplicative ℤ)) = _ := h3.symm
      _ ≤ Valued.v (co w u.val) * 1 := mul_le_mul_right h2 _
      _ = _ := mul_one _
  · intro h
    have h0 : co w y ≠ 0 := fun e => by rw [e, map_zero] at h; exact zero_ne_one h
    have hz : Valued.v (co w y)⁻¹ ≤ 1 := by rw [map_inv₀, h, inv_one]
    exact IsUnit.of_mul_eq_one ⟨(co w y)⁻¹, mem_adicCompletionIntegers_iff_valuation_le_one.2 hz⟩ (Subtype.ext (mul_inv_cancel₀ h0))

theorem res_zero_iff (y : LocalIntegerRing w) : IsLocalRing.residue _ y = 0 ↔ Valued.v (co w y) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_v]
  exact ⟨fun h => lt_of_le_of_ne (int_co y) h, fun h => h.ne⟩

theorem residueVector_apply_eq_zero_iff {x : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) (i : Fin n) : residueVector₂ x i = 0 ↔ Valued.v (x i) < 1 := by
  have := res_zero_iff (integralLiftVector x i)
  rwa [show co w (integralLiftVector x i) = x i from congrFun (co_comp_toOv hx) i] at this

def VanishingFirstCoords (j : ℕ) : Submodule (kw w) (Fin n → kw w) where
  carrier := {s | ∀ i : Fin n, i.val < j → s i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c s hs i hi := by simp [hs i hi]

theorem lattice_diagUniformizer (j : ℕ) : lat w n (dj w n j) = Lam (VanishingFirstCoords j) := by
  ext x
  simp only [lat, diagUniformizer_val, Set.mem_ofPred_eq, Lam]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hx : IsIntegralLocalVector₂ (diagonal (fun i : Fin n => if i.val < j then (pw w).val else 1) *ᵥ y) := fun i => by
      rw [mulVec_diagonal]; split_ifs
      · rw [map_mul, valuation_uniformizer₃]; exact mul_le_one' (le_of_lt (by decide)) (hy i)
      · rw [one_mul]; exact hy i
    refine ⟨hx, fun i hi => (residueVector_apply_eq_zero_iff hx i).2 ?_⟩
    rw [mulVec_diagonal, if_pos hi, map_mul, valuation_uniformizer₃]
    calc _ ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul_right (hy i) _
      _ < 1 := by rw [mul_one]; decide
  · rintro ⟨hx, hs⟩
    refine ⟨fun i => if i.val < j then x i * (pw w).val⁻¹ else x i, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · have := le_exp_neg_one ((residueVector_apply_eq_zero_iff hx i).1 (hs i hi))
        rw [map_mul, map_inv₀, valuation_uniformizer₃]
        calc _ ≤ WithZero.exp (-1 : ℤ) * (WithZero.exp (-1 : ℤ))⁻¹ := mul_le_mul_left this _
          _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero
      · exact hx i
    · funext i
      rw [mulVec_diagonal]
      split_ifs
      · rw [mul_comm, mul_assoc, inv_mul_cancel₀ (pw w).ne_zero, mul_one]
      · rw [one_mul]

theorem finrank_vanishingFirstCoords {j : ℕ} (hj : j ≤ n) : Module.finrank (kw w) (VanishingFirstCoords (w := w) (n := n) j) = n - j := by
  let f : (Fin n → kw w) →ₗ[kw w] ({i : Fin n // i.val < j} → kw w) :=
    LinearMap.funLeft (kw w) (kw w) Subtype.val
  have hk : LinearMap.ker f = VanishingFirstCoords j := by
    ext s
    simp only [LinearMap.mem_ker, f, VanishingFirstCoords, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq]
    constructor
    · intro h i hi; exact congrFun h ⟨i, hi⟩
    · intro h; funext i; exact h i.1 i.2
  have hs : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective)
  have := LinearMap.finrank_range_add_finrank_ker f
  rw [hs, hk, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hj] at this
  omega
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem gl_of (Ao : Matrix (Fin n) (Fin n) (LocalIntegerRing w)) (h2 : IsUnit Ao.det) :
    ∃ a : GLw w n, a.val = (co w).mapMatrix Ao ∧ (a⁻¹).val = (co w).mapMatrix Ao⁻¹ :=
  ⟨⟨(co w).mapMatrix Ao, (co w).mapMatrix Ao⁻¹,
    by rw [← map_mul, Matrix.mul_nonsing_inv _ h2, map_one],
    by rw [← map_mul, Matrix.nonsing_inv_mul _ h2, map_one]⟩, rfl, rfl⟩

theorem lift_K (A : Matrix (Fin n) (Fin n) (kw w)) (hA : IsUnit A.det) : ∃ a ∈ KOs w n, bar a.val = A := by
  obtain ⟨l, hl⟩ : ∃ l : kw w → LocalIntegerRing w, ∀ x, IsLocalRing.residue _ (l x) = x :=
    ⟨_, Function.surjInv_eq IsLocalRing.residue_surjective⟩
  have h1 : (IsLocalRing.residue (LocalIntegerRing w)).mapMatrix (A.map l) = A := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact hl _
  have h2 : IsUnit (A.map l).det := by
    have : IsLocalRing.residue _ (A.map l).det = A.det := by rw [RingHom.map_det, h1]
    rw [← this] at hA; exact (isUnit_map_iff _ _).1 hA
  obtain ⟨a, ha1, ha2⟩ := gl_of _ h2
  have i1 : IsIntegralLocalMatrix₂ a.val := fun i j => by
    rw [ha1, RingHom.mapMatrix_apply, Matrix.map_apply]; exact int_co _
  have i2 : IsIntegralLocalMatrix₂ (a⁻¹).val := fun i j => by
    rw [ha2, RingHom.mapMatrix_apply, Matrix.map_apply]; exact int_co _
  refine ⟨a, mem_integralGL_iff.2 ⟨i1, i2⟩, ?_⟩
  rw [ha1, bar, RingHom.mapMatrix_apply, integralLiftMatrix_co]; exact h1

theorem exists_equiv (S S' : Submodule (kw w) (Fin n → kw w))
    (h : Module.finrank (kw w) S = Module.finrank (kw w) S') :
    ∃ e : (Fin n → kw w) ≃ₗ[kw w] (Fin n → kw w), S.map e.toLinearMap = S' := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl S'
  have hfC : Module.finrank (kw w) C = Module.finrank (kw w) C' := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    have := Submodule.finrank_add_eq_of_isCompl hC'
    omega
  let e₁ := LinearEquiv.ofFinrankEq S S' h
  let e₂ := LinearEquiv.ofFinrankEq C C' hfC
  let e := (Submodule.prodEquivOfIsCompl S C hC).symm ≪≫ₗ (e₁.prodCongr e₂) ≪≫ₗ
    Submodule.prodEquivOfIsCompl S' C' hC'
  have key : ∀ y : S, e (y : Fin n → kw w) = (e₁ y : Fin n → kw w) := fun y => by
    simp [e, Submodule.prodEquivOfIsCompl_symm_apply_left]
  refine ⟨e, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, key ⟨y, hy⟩]; exact (e₁ ⟨y, hy⟩).2
  · intro hx
    refine ⟨e₁.symm ⟨x, hx⟩, (e₁.symm ⟨x, hx⟩).2, ?_⟩
    rw [LinearEquiv.coe_toLinearMap, key, LinearEquiv.apply_symm_apply]

theorem bar_inj {a : GLw w n} (ha : a ∈ KOs w n) : Function.Injective (bar a.val).mulVecLin := fun s t e => by
  have := congrArg (bar (a⁻¹).val *ᵥ ·) e
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, bar_inv' ha, Matrix.one_mulVec] at this
  exact this

theorem exists_subspace_lat_eq_of_mem_Tset {j : ℕ} (hj : j ≤ n) {δ : GLw w n} (h : δ ∈ HeckeDoubleCoset₂ w n j) :
    ∃ S : Submodule (kw w) (Fin n → kw w), Module.finrank (kw w) S = n - j ∧ lat w n δ = Lam S := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_Tset_iff_doubleCoset_dj.1 h
  refine ⟨(VanishingFirstCoords j).map (bar a.val).mulVecLin, ?_, ?_⟩
  · rw [← (Submodule.equivMapOfInjective _ (bar_inj ha) (VanishingFirstCoords j)).finrank_eq, finrank_vanishingFirstCoords hj]
  · rw [lat_mul_K _ hb, lat_mul, lattice_diagUniformizer, K_image ha]

theorem exists_mem_Tset_lat_eq_Lam {j : ℕ} (hj : j ≤ n) (S : Submodule (kw w) (Fin n → kw w))
    (hS : Module.finrank (kw w) S = n - j) : ∃ δ ∈ HeckeDoubleCoset₂ w n j, lat w n δ = Lam S := by
  obtain ⟨e, he⟩ := exists_equiv (VanishingFirstCoords j) S (by rw [finrank_vanishingFirstCoords hj, hS])
  have hu : IsUnit (LinearMap.toMatrix' e.toLinearMap).det := by
    rw [LinearMap.det_toMatrix']; exact LinearEquiv.isUnit_det' e
  obtain ⟨a, ha, hab⟩ := lift_K _ hu
  refine ⟨a * dj w n j, mem_Tset_iff_doubleCoset_dj.2 ⟨a, ha, 1, one_mem _, by rw [mul_one]⟩, ?_⟩
  rw [lat_mul, lattice_diagUniformizer, K_image ha, hab, ← he]
  congr 2
  exact Matrix.toLin'_toMatrix' _
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E}

instance finK : Finite (kw w) :=
  Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
instance fintype_residueField : Fintype (kw w) := Fintype.ofFinite _

theorem card_residueField_eq : Fintype.card (kw w) = qw w := by
  rw [← Nat.card_eq_fintype_card, AutomorphyLiftingStatement.card_res, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

variable (w) in
abbrev Cls (n : ℕ) : Type := WithZero (Multiplicative ℤ) × Set (Fin n → Ew E w)
variable (w) in
abbrev LatticeClassModule (n : ℕ) : Type := Cls w n →₀ ℚ

variable (w) in
def hh (n : ℕ) (A : Set (Fin n → Ew E w)) : GLw w n := if h : ∃ g, lat w n g = A then h.choose else 1
theorem lattice_representative_lattice {n : ℕ} (g : GLw w n) : lat w n (hh w n (lat w n g)) = lat w n g := by
  rw [hh, dif_pos ⟨g, rfl⟩]; exact (⟨g, rfl⟩ : ∃ g', lat w n g' = lat w n g).choose_spec

variable (w) in
def U (n b : ℕ) : LatticeClassModule w n →ₗ[ℚ] LatticeClassModule w n := Finsupp.linearCombination ℚ fun p =>
  if b ≤ n then ∑ S ∈ subs (kw w) n (n - b),
    Finsupp.single (p.1 * WithZero.exp (-(b : ℤ)), ((hh w n p.2).val *ᵥ ·) '' Lam S) (1 : ℚ) else 0
variable (w) in
def UniformizerShift (n : ℕ) : LatticeClassModule w n →ₗ[ℚ] LatticeClassModule w n := Finsupp.lmapDomain ℚ ℚ fun p => (p.1 * WithZero.exp (-1), p.2)
variable (w) in
def LatticeClassProjection (n : ℕ) : LatticeClassModule w (n + 1) →ₗ[ℚ] LatticeClassModule w n := Finsupp.lmapDomain ℚ ℚ fun p => (p.1, Fin.tail '' p.2)

theorem Pm_comp_Fm (n : ℕ) : LatticeClassProjection w n ∘ₗ UniformizerShift w (n + 1) = UniformizerShift w n ∘ₗ LatticeClassProjection w n := by
  simp only [LatticeClassProjection, UniformizerShift, ← Finsupp.lmapDomain_comp]; rfl

theorem image_reindex {n : ℕ} {κ : GLw w n} (hκ : κ ∈ KOs w n) (d : ℕ) {M : Type} [AddCommMonoid M]
    (f : Set (Fin n → Ew E w) → M) :
    ∑ S ∈ subs (kw w) n d, f ((κ.val *ᵥ ·) '' Lam S) = ∑ S ∈ subs (kw w) n d, f (Lam S) := by
  have hκ' := inv_mem hκ
  refine Finset.sum_nbij' (fun S => S.map (bar κ.val).mulVecLin) (fun S => S.map (bar (κ⁻¹).val).mulVecLin)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, mem_subspacesOfDim_iff] at hS ⊢
    rw [← (Submodule.equivMapOfInjective _ (bar_inj hκ) S).finrank_eq, hS]
  · intro S hS
    simp only [Finset.mem_coe, mem_subspacesOfDim_iff] at hS ⊢
    rw [← (Submodule.equivMapOfInjective _ (bar_inj hκ') S).finrank_eq, hS]
  · intro S _
    rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, bar_inv' hκ, Matrix.mulVecLin_one, Submodule.map_id]
  · intro S _
    rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, bar_inv hκ, Matrix.mulVecLin_one, Submodule.map_id]
  · intro S _
    rw [K_image hκ]

theorem U_single {n b : ℕ} (hb : b ≤ n) (g : GLw w n) (c : WithZero (Multiplicative ℤ)) :
    U w n b (Finsupp.single (c, lat w n g) 1) = ∑ S ∈ subs (kw w) n (n - b),
      Finsupp.single (c * WithZero.exp (-(b : ℤ)), (g.val *ᵥ ·) '' Lam S) (1 : ℚ) := by
  rw [U, Finsupp.linearCombination_single, one_smul, if_pos hb]
  have hκ := lat_inj (lattice_representative_lattice g)
  set κ := g⁻¹ * hh w n (lat w n g)
  have e : hh w n (lat w n g) = g * κ := by simp [κ]
  simp only [e, Units.val_mul]
  have : ∀ S : Submodule (kw w) (Fin n → kw w), ((g.val * κ.val) *ᵥ ·) '' Lam S =
      (g.val *ᵥ ·) '' ((κ.val *ᵥ ·) '' Lam S) := fun S => by
    rw [Set.image_image]; simp [Matrix.mulVec_mulVec]
  simp only [this]
  exact image_reindex hκ (n - b) (fun A => Finsupp.single (c * WithZero.exp (-(b : ℤ)), (g.val *ᵥ ·) '' A) 1)
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

variable (w N) in
def io : (GLw w N ⧸ KOs w N →₀ ℤ) →ₗ[ℤ] LatticeClassModule w N := Finsupp.linearCombination ℤ fun x =>
  Finsupp.single (Valued.v x.out.val.det, lat w N x.out) (1 : ℚ)

theorem cosetToLattice_single (g : GLw w N) : io w N (Finsupp.single (g : GLw w N ⧸ KOs w N) 1) =
    Finsupp.single (Valued.v g.val.det, lat w N g) (1 : ℚ) := by
  rw [io, Finsupp.linearCombination_single, one_smul]
  obtain ⟨κ, hκ, e⟩ := out_mk (K := KOs w N) g
  rw [e, lat_mul_K _ hκ, Units.val_mul, Matrix.det_mul, map_mul, v_det_K hκ, mul_one]

theorem mem_T_iff {j : ℕ} (δ : GLw w N ⧸ KOs w N) : HeckeIndicator₂ w N j δ.out ≠ 0 ↔ δ.out ∈ HeckeDoubleCoset₂ w N j := by
  simp [HeckeIndicator₂, Set.indicator_apply]

theorem finsum_Tset_eq_sum_subspaces {j : ℕ} (hj : j ≤ N) {M : Type} [AddCommMonoid M] (F : Set (Fin N → Ew E w) → M) :
    ∑ᶠ δ : GLw w N ⧸ KOs w N, (if δ.out ∈ HeckeDoubleCoset₂ w N j then F (lat w N δ.out) else 0) =
      ∑ S ∈ subs (kw w) N (N - j), F (Lam S) := by
  have hfin : {δ : GLw w N ⧸ KOs w N | δ.out ∈ HeckeDoubleCoset₂ w N j}.Finite := by
    have := (LocalHeckeLift.heckeFunction_heckeIndicator (w := w) (N := N) j).2
    simpa only [mem_T_iff] using this
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (fun δ h => by
    simp only [Function.mem_support, Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at h ⊢
    by_contra h'; exact h (if_neg h'))]
  rw [show (∑ δ ∈ hfin.toFinset, if δ.out ∈ HeckeDoubleCoset₂ w N j then F (lat w N δ.out) else 0) =
      ∑ δ ∈ hfin.toFinset, F (lat w N δ.out) from
    Finset.sum_congr rfl fun δ hδ => if_pos (hfin.mem_toFinset.1 hδ)]
  refine Finset.sum_bij (fun δ hδ => (exists_subspace_lat_eq_of_mem_Tset hj (hfin.mem_toFinset.1 hδ)).choose) ?_ ?_ ?_ ?_
  · intro δ hδ
    exact mem_subspacesOfDim_iff.2 (exists_subspace_lat_eq_of_mem_Tset hj (hfin.mem_toFinset.1 hδ)).choose_spec.1
  · intro δ hδ δ' hδ' e
    have h1 := (exists_subspace_lat_eq_of_mem_Tset hj (hfin.mem_toFinset.1 hδ)).choose_spec.2
    have h2 := (exists_subspace_lat_eq_of_mem_Tset hj (hfin.mem_toFinset.1 hδ')).choose_spec.2
    rw [e, ← h2] at h1
    rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' δ', QuotientGroup.eq]
    exact lat_inj h1.symm
  · intro S hS
    obtain ⟨δ₀, hδ₀, hl⟩ := exists_mem_Tset_lat_eq_Lam hj S (mem_subspacesOfDim_iff.1 hS)
    obtain ⟨κ, hκ, e⟩ := out_mk (K := KOs w N) δ₀
    have hm : ((δ₀ : GLw w N ⧸ KOs w N)).out ∈ HeckeDoubleCoset₂ w N j := by rw [e]; exact LocalHeckeLift.mul_mem_Tset_right hκ hδ₀
    refine ⟨δ₀, hfin.mem_toFinset.2 hm, Lam_inj ?_⟩
    rw [← (exists_subspace_lat_eq_of_mem_Tset hj hm).choose_spec.2, e, lat_mul_K _ hκ, hl]
  · intro δ hδ
    exact congrArg F (exists_subspace_lat_eq_of_mem_Tset hj (hfin.mem_toFinset.1 hδ)).choose_spec.2

theorem cosetToLattice_cosetHeckeOperator {j : ℕ} (hj : j ≤ N) (X : GLw w N ⧸ KOs w N →₀ ℤ) :
    io w N (CosetHeckeOperator (KOs w N) (HeckeIndicator₂ w N j) X) = U w N j (io w N X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single x c =>
    rw [show Finsupp.single x c = c • Finsupp.single x (1 : ℤ) by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    have hs : (Function.support fun δ : GLw w N ⧸ KOs w N =>
        HeckeIndicator₂ w N j δ.out • Finsupp.single ((x.out * δ.out : GLw w N) : GLw w N ⧸ KOs w N) (1 : ℤ)).Finite :=
      (LocalHeckeLift.heckeFunction_heckeIndicator j).2.subset fun δ h => by
        simp only [Function.mem_support, Set.mem_ofPred_eq] at h ⊢
        exact fun h' => h (by rw [h', zero_smul])
    rw [CosetHeckeOperator, Finsupp.linearCombination_single, one_smul, map_finsum _ hs]
    have e : ∀ δ : GLw w N ⧸ KOs w N, io w N (HeckeIndicator₂ w N j δ.out •
        Finsupp.single ((x.out * δ.out : GLw w N) : GLw w N ⧸ KOs w N) (1 : ℤ)) =
        if δ.out ∈ HeckeDoubleCoset₂ w N j then Finsupp.single (Valued.v x.out.val.det * WithZero.exp (-(j : ℤ)),
          (x.out.val *ᵥ ·) '' lat w N δ.out) (1 : ℚ) else 0 := fun δ => by
      rw [map_zsmul, cosetToLattice_single]
      by_cases h : δ.out ∈ HeckeDoubleCoset₂ w N j
      · rw [if_pos h, HeckeIndicator₂, Set.indicator_of_mem h, Pi.one_apply, one_smul, Units.val_mul, Matrix.det_mul,
          map_mul, v_det_T hj h, lat_mul]
      · rw [if_neg h, HeckeIndicator₂, Set.indicator_of_notMem h, zero_smul]
    simp_rw [e]
    rw [finsum_Tset_eq_sum_subspaces hj (fun A => Finsupp.single (Valued.v x.out.val.det * WithZero.exp (-(j : ℤ)),
      (x.out.val *ᵥ ·) '' A) (1 : ℚ)), io, Finsupp.linearCombination_single, one_smul, U_single hj]
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem exists_integral_mul_first_column_succ_eq_zero (g : GLw w (n + 1)) : ∃ κ ∈ KOs w (n + 1), ∀ i : Fin n, (g * κ).val i.succ 0 = 0 := by
  obtain ⟨κ, hκ, h⟩ := SymplecticTransfer.exists_upper g (n + 1)
  refine ⟨κ, by rw [LocalHeckeLift.kos_eq]; exact hκ, fun i => h _ _ (Fin.succ_pos i) (by omega)⟩

def blk (g : GLw w (n + 1)) (h : ∀ i : Fin n, g.val i.succ 0 = 0) : GLw w n :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (g.val.submatrix Fin.succ Fin.succ) (by
    have e := Matrix.det_succ_column_zero g.val
    rw [Fin.sum_univ_succ] at e
    simp only [h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero] at e
    intro h0; rw [h0, mul_zero] at e
    exact g.isUnit.map Matrix.detMonoidHom |>.ne_zero e)

theorem blk_val (g : GLw w (n + 1)) (h : ∀ i : Fin n, g.val i.succ 0 = 0) :
    (blk g h).val = g.val.submatrix Fin.succ Fin.succ := rfl

theorem tail_mulVec (g : GLw w (n + 1)) (h : ∀ i : Fin n, g.val i.succ 0 = 0) (x : Fin (n + 1) → Ew E w) :
    Fin.tail (g.val *ᵥ x) = (blk g h).val *ᵥ Fin.tail x := by
  funext i
  simp only [Fin.tail, mulVec, dotProduct, blk_val, submatrix_apply]
  rw [Fin.sum_univ_succ, h i, zero_mul, zero_add]

theorem residueVector_tail (x : Fin (n + 1) → Ew E w) : residueVector₂ (Fin.tail x) = prk (residueVector₂ x) := rfl

theorem tail_Lam (S : Submodule (kw w) (Fin (n + 1) → kw w)) : Fin.tail '' Lam S = Lam (S.map prk) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨fun i => hx i.succ, by rw [residueVector_tail]; exact ⟨_, hs, rfl⟩⟩
  · rintro ⟨hy, s, hs, e⟩
    obtain ⟨z, hz, rfl⟩ := exists_integral_residueVector_eq s
    refine ⟨Fin.cons (z 0) y, ⟨fun i => ?_, ?_⟩, Fin.tail_cons _ _⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hz 0
      · simpa using hy j
    · have : residueVector₂ (Fin.cons (z 0) y : Fin (n + 1) → Ew E w) = Fin.cons (residueVector₂ z 0) (residueVector₂ y) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      rw [this, ← e, cons_tailProjection (k := kw w) (residueVector₂ z)]
      exact hs

theorem tail_image (g : GLw w (n + 1)) (h : ∀ i : Fin n, g.val i.succ 0 = 0) (A : Set (Fin (n + 1) → Ew E w)) :
    Fin.tail '' ((g.val *ᵥ ·) '' A) = ((blk g h).val *ᵥ ·) '' (Fin.tail '' A) := by
  rw [Set.image_image, Set.image_image]; simp only [tail_mulVec g h]

theorem tail_lat (g : GLw w (n + 1)) (h : ∀ i : Fin n, g.val i.succ 0 = 0) :
    Fin.tail '' lat w (n + 1) g = lat w n (blk g h) := by
  rw [lat_eq, lat_eq, ← Lam_top, ← Lam_top, tail_image g h, tail_Lam, Submodule.map_top,
    LinearMap.range_eq_top.2 tailProjection_surjective]
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem latticeClassProjection_single (c : WithZero (Multiplicative ℤ)) (A : Set (Fin (n + 1) → Ew E w)) :
    LatticeClassProjection w n (Finsupp.single (c, A) 1) = Finsupp.single (c, Fin.tail '' A) 1 := by
  simp [LatticeClassProjection, Finsupp.mapDomain_single]
theorem Fm_apply_single (c : WithZero (Multiplicative ℤ)) (A : Set (Fin n → Ew E w)) :
    UniformizerShift w n (Finsupp.single (c, A) 1) = Finsupp.single (c * WithZero.exp (-1), A) 1 := by
  simp [UniformizerShift, Finsupp.mapDomain_single]

theorem U_big {b : ℕ} (hb : n < b) (p : LatticeClassModule w n) : U w n b p = 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single x c => simp [U, Finsupp.linearCombination_single, if_neg (not_le.2 hb)]

theorem subspaces_eq_empty_of_dim_gt {d : ℕ} (hd : n < d) : subs (kw w) n d = ∅ := by
  ext S
  simp only [mem_subspacesOfDim_iff, Finset.notMem_empty, iff_false]
  intro h
  have := Submodule.finrank_le S
  rw [Module.finrank_fin_fun] at this; omega

theorem subspacesOfDimPred_eq {d : ℕ} (hd : 1 ≤ d) : subspacesOfDimPred (kw w) n d = subs (kw w) n (d - 1) := by
  ext S; simp only [mem_subspacesOfDim_iff, mem_subspacesOfDimPred]; omega

theorem line (g : GLw w (n + 1)) (c : WithZero (Multiplicative ℤ)) {b : ℕ} (hb : b ≤ n) :
    LatticeClassProjection w n (U w (n + 1) (b + 1) (Finsupp.single (c, lat w (n + 1) g) 1)) =
      U w n (b + 1) (Finsupp.single (c, Fin.tail '' lat w (n + 1) g) 1) +
        ((qw w : ℚ) ^ (n - b)) • UniformizerShift w n (U w n b (Finsupp.single (c, Fin.tail '' lat w (n + 1) g) 1)) := by
  obtain ⟨κ, hκ, hcol⟩ := exists_integral_mul_first_column_succ_eq_zero g
  rw [← lat_mul_K g hκ, tail_lat _ hcol, U_single (by omega) _ c, map_sum, U_single hb, map_sum]
  set gb := blk (g * κ) hcol
  simp only [latticeClassProjection_single, Fm_apply_single, tail_image _ hcol, tail_Lam]
  rw [show n + 1 - (b + 1) = n - b by omega,
    sum_map_tailProjection (fun S => Finsupp.single (c * WithZero.exp (-((b + 1 : ℕ) : ℤ)), (gb.val *ᵥ ·) '' Lam S) (1 : ℚ)),
    card_residueField_eq, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow]
  congr 1
  · rcases Nat.lt_or_ge b n with h | h
    · rw [subspacesOfDimPred_eq (by omega), U_single (by omega), show n - b - 1 = n - (b + 1) by omega]
    · rw [U_big (by omega), show n - b = 0 by omega]
      refine Finset.sum_eq_zero fun S hS => absurd (mem_subspacesOfDimPred.1 hS) (by omega)
  · congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_assoc, ← WithZero.exp_add]
    congr 3; push_cast; ring

theorem latticeClassProjection_hecke_zero_single (g : GLw w (n + 1)) (c : WithZero (Multiplicative ℤ)) :
    LatticeClassProjection w n (U w (n + 1) 0 (Finsupp.single (c, lat w (n + 1) g) 1)) =
      U w n 0 (Finsupp.single (c, Fin.tail '' lat w (n + 1) g) 1) := by
  obtain ⟨κ, hκ, hcol⟩ := exists_integral_mul_first_column_succ_eq_zero g
  rw [← lat_mul_K g hκ, tail_lat _ hcol, U_single (by omega) _ c, map_sum, U_single (by omega)]
  set gb := blk (g * κ) hcol
  simp only [latticeClassProjection_single, tail_image _ hcol, tail_Lam]
  rw [sum_map_tailProjection (fun S => Finsupp.single (c * WithZero.exp (-((0 : ℕ) : ℤ)), (gb.val *ᵥ ·) '' Lam S) (1 : ℚ)),
    subspaces_eq_empty_of_dim_gt (by omega), Finset.sum_empty, smul_zero, add_zero, subspacesOfDimPred_eq (by omega),
    show n + 1 - 0 - 1 = n - 0 by omega]
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem line' (g : GLw w (n + 1)) (c : WithZero (Multiplicative ℤ)) (b : ℕ) :
    LatticeClassProjection w n (U w (n + 1) (b + 1) (Finsupp.single (c, lat w (n + 1) g) 1)) =
      U w n (b + 1) (Finsupp.single (c, Fin.tail '' lat w (n + 1) g) 1) +
        ((qw w : ℚ) ^ (n - b)) • UniformizerShift w n (U w n b (Finsupp.single (c, Fin.tail '' lat w (n + 1) g) 1)) := by
  rcases le_or_gt b n with h | h
  · exact line g c h
  · rw [U_big (by omega), U_big (by omega), U_big h, map_zero, map_zero, smul_zero, add_zero]

theorem tail_lat_ex (g : GLw w (n + 1)) : ∃ h : GLw w n, Fin.tail '' lat w (n + 1) g = lat w n h := by
  obtain ⟨κ, hκ, hcol⟩ := exists_integral_mul_first_column_succ_eq_zero g
  exact ⟨_, by rw [← lat_mul_K g hκ, tail_lat _ hcol]⟩

variable (w n) in
def ReducedHeckeOperator : ℕ → (LatticeClassModule w n →ₗ[ℚ] LatticeClassModule w n)
  | 0 => U w n 0
  | 1 => U w n 1 + ((qw w : ℚ) ^ n + (qw w : ℚ) ^ (n + 1)) • (UniformizerShift w n ∘ₗ U w n 0)
  | b + 2 => U w n (b + 2) + ((qw w : ℚ) ^ (n - b - 1) + (qw w : ℚ) ^ (n - b)) • (UniformizerShift w n ∘ₗ U w n (b + 1)) +
      ((qw w : ℚ) ^ (n - b) * (qw w : ℚ) ^ (n - b)) • (UniformizerShift w n ∘ₗ UniformizerShift w n ∘ₗ U w n b)

theorem two_step (g : GLw w (n + 2)) (c : WithZero (Multiplicative ℤ)) (j : ℕ) :
    LatticeClassProjection w n (LatticeClassProjection w (n + 1) (U w (n + 2) j (Finsupp.single (c, lat w (n + 2) g) 1))) =
      ReducedHeckeOperator w n j (LatticeClassProjection w n (LatticeClassProjection w (n + 1) (Finsupp.single (c, lat w (n + 2) g) 1))) := by
  obtain ⟨h, hh'⟩ := tail_lat_ex g
  rw [latticeClassProjection_single, latticeClassProjection_single, hh']
  have hF : ∀ x, LatticeClassProjection w n (UniformizerShift w (n + 1) x) = UniformizerShift w n (LatticeClassProjection w n x) := fun x =>
    congrArg (fun f => f x) (Pm_comp_Fm n)
  match j with
  | 0 => rw [latticeClassProjection_hecke_zero_single, hh', latticeClassProjection_hecke_zero_single]; rfl
  | 1 =>
    rw [line' g c 0, hh', map_add, map_smul, hF, latticeClassProjection_hecke_zero_single, line' h c 0]
    simp only [ReducedHeckeOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, Nat.sub_zero]
    module
  | b + 2 =>
    rw [line' g c (b + 1), hh', map_add, map_smul, hF, line' h c (b + 1), line' h c b, map_add, map_smul]
    simp only [ReducedHeckeOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      show n + 1 - (b + 1) = n - b by omega, show n - (b + 1) = n - b - 1 by omega]
    module

variable (w n) in
def P2 : (GLw w (n + 2) ⧸ KOs w (n + 2) →₀ ℤ) →ₗ[ℤ] LatticeClassModule w n :=
  ((LatticeClassProjection w n).comp (LatticeClassProjection w (n + 1))).restrictScalars ℤ ∘ₗ io w (n + 2)

theorem P2_H {j : ℕ} (hj : j ≤ n + 2) (X : GLw w (n + 2) ⧸ KOs w (n + 2) →₀ ℤ) :
    P2 w n (CosetHeckeOperator (KOs w (n + 2)) (HeckeIndicator₂ w (n + 2) j) X) = ReducedHeckeOperator w n j (P2 w n X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single x c =>
    rw [show Finsupp.single x c = c • Finsupp.single x (1 : ℤ) by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    simp only [P2, LinearMap.comp_apply, LinearMap.restrictScalars_apply, cosetToLattice_cosetHeckeOperator hj]
    simp only [io, Finsupp.linearCombination_single, one_smul]
    exact two_step _ _ j
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

variable (w n) in
def Phi (u : WithZero (Multiplicative ℤ)) : LatticeClassModule w n →ₗ[ℚ] LatticeClassModule w n :=
  Finsupp.lmapDomain ℚ ℚ fun p => (p.1 * u, p.2)

theorem Phi_single (u c : WithZero (Multiplicative ℤ)) (A : Set (Fin n → Ew E w)) :
    Phi w n u (Finsupp.single (c, A) 1) = Finsupp.single (c * u, A) 1 := by
  simp [Phi, Finsupp.mapDomain_single]

theorem U_Phi (b : ℕ) (u : WithZero (Multiplicative ℤ)) : U w n b ∘ₗ Phi w n u = Phi w n u ∘ₗ U w n b := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [show p = (p.1, p.2) from rfl, Phi_single]
  simp only [U, Finsupp.linearCombination_single, one_smul]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Phi_single, mul_right_comm]
  · simp

theorem uniformizerShift_eq : UniformizerShift w n = Phi w n (WithZero.exp (-1)) := rfl

variable (w n) in
def UniformizerShiftInv : LatticeClassModule w n →ₗ[ℚ] LatticeClassModule w n := Phi w n (WithZero.exp 1)

theorem Phi_mul (u v : WithZero (Multiplicative ℤ)) : Phi w n u ∘ₗ Phi w n v = Phi w n (v * u) := by
  simp only [Phi, ← Finsupp.lmapDomain_comp]
  congr 1; funext p; simp [mul_assoc]

theorem Fm_comp_Fi : UniformizerShift w n ∘ₗ UniformizerShiftInv w n = LinearMap.id := by
  rw [uniformizerShift_eq, UniformizerShiftInv, Phi_mul, ← WithZero.exp_add]
  simp only [add_neg_cancel, WithZero.exp_zero, Phi, mul_one]
  exact Finsupp.lmapDomain_id ℚ ℚ
theorem Fi_comp_Fm : UniformizerShiftInv w n ∘ₗ UniformizerShift w n = LinearMap.id := by
  rw [uniformizerShift_eq, UniformizerShiftInv, Phi_mul, ← WithZero.exp_add]
  simp only [neg_add_cancel, WithZero.exp_zero, Phi, mul_one]
  exact Finsupp.lmapDomain_id ℚ ℚ

theorem U_single_of_not_lattice (b : ℕ) (c : WithZero (Multiplicative ℤ)) {A : Set (Fin n → Ew E w)} (h : ¬ ∃ g, lat w n g = A) :
    U w n b (Finsupp.single (c, A) 1) = U w n b (Finsupp.single (c, lat w n 1) 1) := by
  rcases le_or_gt b n with hb | hb
  · rw [U_single hb]
    simp only [U, Finsupp.linearCombination_single, one_smul, if_pos hb, hh, dif_neg h]
  · rw [U_big hb, U_big hb]

theorem det_v_ne (g : GLw w n) : Valued.v g.val.det ≠ 0 := by
  have h : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  simpa using h

theorem Hk_Tj_comm (a b : ℕ) : CosetHeckeOperator (KOs w n) (HeckeIndicator₂ w n a) ∘ₗ CosetHeckeOperator (KOs w n) (HeckeIndicator₂ w n b) =
    CosetHeckeOperator (KOs w n) (HeckeIndicator₂ w n b) ∘ₗ CosetHeckeOperator (KOs w n) (HeckeIndicator₂ w n a) :=
  Hk_comm_of_conv_comm (LocalHeckeLift.heckeFunction_heckeIndicator a) (LocalHeckeLift.heckeFunction_heckeIndicator b) (LocalHeckeLift.conv_comm (LocalHeckeLift.heckeFunction_heckeIndicator b) (LocalHeckeLift.heckeFunction_heckeIndicator a))

theorem U_Phi' (j : ℕ) (u : WithZero (Multiplicative ℤ)) (x : LatticeClassModule w n) :
    U w n j (Phi w n u x) = Phi w n u (U w n j x) := congrArg (fun f => f x) (U_Phi j u)

theorem single_eq_shift_cosetToLattice (g : GLw w n) (c : WithZero (Multiplicative ℤ)) :
    Finsupp.single (c, lat w n g) (1 : ℚ) =
      Phi w n (c * (Valued.v g.val.det)⁻¹) (io w n (Finsupp.single (g : GLw w n ⧸ KOs w n) 1)) := by
  rw [cosetToLattice_single, Phi_single, mul_comm c, ← mul_assoc, mul_inv_cancel₀ (det_v_ne g), one_mul]

theorem U_comm_lat {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (g : GLw w n) (c : WithZero (Multiplicative ℤ)) :
    U w n a (U w n b (Finsupp.single (c, lat w n g) 1)) =
      U w n b (U w n a (Finsupp.single (c, lat w n g) 1)) := by
  rw [single_eq_shift_cosetToLattice g c, U_Phi', U_Phi', U_Phi', U_Phi', ← cosetToLattice_cosetHeckeOperator hb, ← cosetToLattice_cosetHeckeOperator ha, ← cosetToLattice_cosetHeckeOperator ha, ← cosetToLattice_cosetHeckeOperator hb]
  congr 2
  exact congrArg (fun f => f (Finsupp.single (g : GLw w n ⧸ KOs w n) 1)) (Hk_Tj_comm a b)

theorem U_comm (a b : ℕ) : U w n a ∘ₗ U w n b = U w n b ∘ₗ U w n a := by
  rcases le_or_gt a n with ha | ha
  swap
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, U_big ha, map_zero]
  rcases le_or_gt b n with hb | hb
  swap
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, U_big hb, map_zero]
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  obtain ⟨c, A⟩ := p
  by_cases h : ∃ g, lat w n g = A
  · obtain ⟨g, rfl⟩ := h; exact U_comm_lat ha hb g c
  · rw [U_single_of_not_lattice b c h, U_single_of_not_lattice a c h]; exact U_comm_lat ha hb 1 c
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}
attribute [local instance] CommutingSubset.algI

variable (w n) in
def cD : CommutingSubset ℚ (Module.End ℚ (LatticeClassModule w n)) where
  s := Set.range (U w n) ∪ Set.range (Phi w n)
  comm := by
    rintro a (⟨i, rfl⟩ | ⟨u, rfl⟩) b (⟨j, rfl⟩ | ⟨v, rfl⟩)
    · exact U_comm i j
    · exact U_Phi i v
    · exact (U_Phi j u).symm
    · show Phi w n u ∘ₗ Phi w n v = Phi w n v ∘ₗ Phi w n u
      rw [Phi_mul, Phi_mul, mul_comm]

variable (w n) in
def uD (b : ℕ) : (cD w n).A := (cD w n).mkA (U w n b) (Algebra.subset_adjoin (Or.inl ⟨b, rfl⟩))
variable (w n) in
def fD : (cD w n).A := (cD w n).mkA (UniformizerShift w n) (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))
variable (w n) in
def inverseShiftElement : (cD w n).A := (cD w n).mkA (UniformizerShiftInv w n) (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))

theorem inverseShiftElement_mul_eq_one : inverseShiftElement w n * fD w n = 1 := (cD w n).val_inj (by
  rw [map_mul, map_one]; exact Fi_comp_Fm)

theorem uD_eq_zero_of_lt {b : ℕ} (hb : n < b) : uD w n b = 0 := (cD w n).val_inj (by
  rw [map_zero]; exact LinearMap.ext fun x => U_big hb x)

variable (w n) in
def ReducedHeckeElement : ℕ → (cD w n).A
  | 0 => uD w n 0
  | 1 => uD w n 1 + ((qw w : ℚ) ^ n + (qw w : ℚ) ^ (n + 1)) • (fD w n * uD w n 0)
  | b + 2 => uD w n (b + 2) + ((qw w : ℚ) ^ (n - b - 1) + (qw w : ℚ) ^ (n - b)) • (fD w n * uD w n (b + 1)) +
      ((qw w : ℚ) ^ (n - b) * (qw w : ℚ) ^ (n - b)) • (fD w n * fD w n * uD w n b)

theorem val_reducedHeckeElement (j : ℕ) : (cD w n).val (ReducedHeckeElement w n j) = ReducedHeckeOperator w n j := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | b + 2 => rfl

theorem smul_cast (r : ℚ) (x : (cD w n).A) : r • x = algebraMap ℚ _ r * x := Algebra.smul_def r x

theorem descended_hecke_one_eq : ReducedHeckeElement w n 1 = uD w n 1 + (((qw w : ℕ) : (cD w n).A) ^ n + ((qw w : ℕ) : (cD w n).A) ^ (n + 1)) *
    (fD w n * uD w n 0) := by
  simp only [ReducedHeckeElement, smul_cast, map_add, map_pow, map_natCast]

theorem descended_hecke_add_two_eq (b : ℕ) : ReducedHeckeElement w n (b + 2) = uD w n (b + 2) +
    (((qw w : ℕ) : (cD w n).A) ^ (n - b - 1) + ((qw w : ℕ) : (cD w n).A) ^ (n - b)) * (fD w n * uD w n (b + 1)) +
    (((qw w : ℕ) : (cD w n).A) ^ (n - b) * ((qw w : ℕ) : (cD w n).A) ^ (n - b)) * (fD w n * fD w n * uD w n b) := by
  simp only [ReducedHeckeElement, smul_cast, map_add, map_mul, map_pow, map_natCast]

theorem hpoly_congr {R : Type} [CommRing R] {N q : ℕ} {t t' : ℕ → R} (h : ∀ j ≤ N, t j = t' j) :
    hpoly N q t = hpoly N q t' :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by have := Finset.mem_range.1 hj; omega)]

variable (w n) in
def tK (j : ℕ) : (cD w n).A := if j ≤ n + 2 then ReducedHeckeElement w n j else 0
variable (w n) in
def tR (j : ℕ) : (cD w n).A := if j ≤ n + 2 then ReducedHeckeElement w n (n + 2 - j) else 0

theorem aeval_projectedHeckeElement_eq_zero : MvPolynomial.aeval (tK w n) (Pres (n + 2) (qw w)) = 0 := by
  have e : hpoly (n + 2) (qw w) (tK w n) = hpoly (n + 2) (qw w) (ReducedHeckeElement w n) :=
    hpoly_congr fun j hj => if_pos hj
  have hu : ∀ b, n < b → uD w n b = 0 := fun b hb => uD_eq_zero_of_lt hb
  refine Pres_zero (by omega) _ _ (((qw w : ℕ) : (cD w n).A) ^ n * fD w n) ?_ ?_
  · rw [e]
    exact vanish1 n _ _ _ _ _ hu rfl descended_hecke_one_eq descended_hecke_add_two_eq (by ring)
  · rw [e, ← mul_assoc, ← pow_succ']
    exact vanish1 n _ _ _ _ _ hu rfl descended_hecke_one_eq descended_hecke_add_two_eq (by ring)

theorem aeval_tR : MvPolynomial.aeval (tR w n) (Pres (n + 2) (qw w)) = 0 := by
  have e : hpoly (n + 2) (qw w) (tR w n) = hpoly (n + 2) (qw w) fun j => ReducedHeckeElement w n (n + 2 - j) :=
    hpoly_congr fun j hj => if_pos hj
  have hu : ∀ b, n < b → uD w n b = 0 := fun b hb => uD_eq_zero_of_lt hb
  refine Pres_zero (by omega) _ _ (inverseShiftElement w n) ?_ ?_
  · rw [e]
    exact vanish2 n _ _ _ _ _ 1 hu rfl descended_hecke_one_eq descended_hecke_add_two_eq inverseShiftElement_mul_eq_one (by ring)
  · rw [e]
    exact vanish2 n _ _ _ _ _ ((qw w : ℕ) : (cD w n).A) hu rfl descended_hecke_one_eq descended_hecke_add_two_eq
      (by rw [mul_assoc, inverseShiftElement_mul_eq_one, mul_one]) (by ring)
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC

section gen
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
theorem exists_equiv' (S S' : Submodule K V) (h : Module.finrank K S = Module.finrank K S') :
    ∃ e : V ≃ₗ[K] V, S.map e.toLinearMap = S' := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl S'
  have hfC : Module.finrank K C = Module.finrank K C' := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    have := Submodule.finrank_add_eq_of_isCompl hC'
    omega
  let e₁ := LinearEquiv.ofFinrankEq S S' h
  let e₂ := LinearEquiv.ofFinrankEq C C' hfC
  let e := (Submodule.prodEquivOfIsCompl S C hC).symm ≪≫ₗ (e₁.prodCongr e₂) ≪≫ₗ
    Submodule.prodEquivOfIsCompl S' C' hC'
  have key : ∀ y : S, e (y : V) = (e₁ y : V) := fun y => by simp [e]
  refine ⟨e, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, key ⟨y, hy⟩]; exact (e₁ ⟨y, hy⟩).2
  · intro hx
    refine ⟨e₁.symm ⟨x, hx⟩, (e₁.symm ⟨x, hx⟩).2, ?_⟩
    rw [LinearEquiv.coe_toLinearMap, key, LinearEquiv.apply_symm_apply]
end gen

def FirstCoordsSubspace (K : Type) [Field K] (m d : ℕ) : Submodule K (Fin m → K) :=
  LinearMap.ker (LinearMap.funLeft K K (Subtype.val : {i : Fin m // ¬ i.val < d} → Fin m))

theorem mem_Wd {K : Type} [Field K] {m d : ℕ} {x : Fin m → K} :
    x ∈ FirstCoordsSubspace K m d ↔ ∀ i : Fin m, ¬ i.val < d → x i = 0 := by
  simp only [FirstCoordsSubspace, LinearMap.mem_ker]
  constructor
  · intro h i hi; exact congrFun h ⟨i, hi⟩
  · intro h; funext i; exact h i.1 i.2

theorem finrank_Wd {K : Type} [Field K] {m d : ℕ} (hd : d ≤ m) : Module.finrank K (FirstCoordsSubspace K m d) = d := by
  let f := LinearMap.funLeft K K (Subtype.val : {i : Fin m // ¬ i.val < d} → Fin m)
  have hs : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective)
  have := LinearMap.finrank_range_add_finrank_ker f
  have hc : Fintype.card {i : Fin m // ¬ i.val < d} = m - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype, Fin.card_filter_val_lt,
      min_eq_right hd]
  rw [hs, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, hc] at this
  show Module.finrank K (LinearMap.ker f) = d
  omega

variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem exists_gamma (W : Submodule (Ew E w) (Fin (n + 2) → Ew E w)) (hW : 2 ≤ Module.finrank (Ew E w) W) :
    ∃ γ : GLw w (n + 2), ∀ x : Fin (n + 2) → Ew E w, Fin.tail (Fin.tail x) = 0 → γ.val *ᵥ x ∈ W := by
  have hd : Module.finrank (Ew E w) W ≤ n + 2 := by
    have := Submodule.finrank_le W
    rwa [Module.finrank_fin_fun] at this
  obtain ⟨e, he⟩ := exists_equiv' (FirstCoordsSubspace (Ew E w) (n + 2) (Module.finrank (Ew E w) W)) W (finrank_Wd hd)
  have hu : IsUnit (LinearMap.toMatrix' e.toLinearMap).det := by
    rw [LinearMap.det_toMatrix']; exact LinearEquiv.isUnit_det' e
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hu.ne_zero, fun x hx => ?_⟩
  show LinearMap.toMatrix' e.toLinearMap *ᵥ x ∈ W
  rw [LinearMap.toMatrix'_mulVec, ← he]
  refine ⟨x, mem_Wd.2 fun i hi => ?_, rfl⟩
  have hi2 : 2 ≤ i.val := by omega
  obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.succ.succ := ⟨⟨i.val - 2, by omega⟩, by ext; simp; omega⟩
  exact congrFun hx j
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

def ClassModFirstTwo (x : GLw w (n + 2) ⧸ KOs w (n + 2)) : Cls w n :=
  (Valued.v x.out.val.det, Fin.tail '' (Fin.tail '' lat w (n + 2) x.out))

theorem P2_single (x : GLw w (n + 2) ⧸ KOs w (n + 2)) :
    P2 w n (Finsupp.single x 1) = Finsupp.single (ClassModFirstTwo x) 1 := by
  simp only [P2, LinearMap.comp_apply, LinearMap.restrictScalars_apply, io,
    Finsupp.linearCombination_single, one_smul, latticeClassProjection_single, ClassModFirstTwo]

theorem ell_P2 (B : Cls w n → Prop) (Z : GLw w (n + 2) ⧸ KOs w (n + 2) →₀ ℤ) :
    Finsupp.linearCombination ℚ (fun p : Cls w n => if B p then (1 : ℚ) else 0) (P2 w n Z) =
      ((∑ x ∈ Z.support, if B (ClassModFirstTwo x) then Z x else 0 : ℤ) : ℚ) := by
  have gen : ∀ Z : GLw w (n + 2) ⧸ KOs w (n + 2) →₀ ℤ,
      Finsupp.linearCombination ℚ (fun p : Cls w n => if B p then (1 : ℚ) else 0) (P2 w n Z) =
        Z.sum fun x c => (c : ℚ) * (if B (ClassModFirstTwo x) then 1 else 0) := fun Z => by
    induction Z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]
    | single x c =>
      rw [Finsupp.sum_single_index (by simp),
        show Finsupp.single x c = c • Finsupp.single x (1 : ℤ) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, map_zsmul, P2_single, Finsupp.linearCombination_single, one_smul,
        ← Int.cast_smul_eq_zsmul ℚ c, smul_eq_mul]
  rw [gen, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem mkQ_image {W : Submodule (Ew E w) (Fin (n + 2) → Ew E w)} {γ : GLw w (n + 2)}
    (hγ : ∀ x : Fin (n + 2) → Ew E w, Fin.tail (Fin.tail x) = 0 → γ.val *ᵥ x ∈ W)
    {A B : Set (Fin (n + 2) → Ew E w)} (h : Fin.tail '' (Fin.tail '' A) = Fin.tail '' (Fin.tail '' B)) :
    W.mkQ '' ((γ.val *ᵥ ·) '' A) ⊆ W.mkQ '' ((γ.val *ᵥ ·) '' B) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have : Fin.tail (Fin.tail x) ∈ Fin.tail '' (Fin.tail '' B) := by
    rw [← h]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := this
  refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  have h0 : Fin.tail (Fin.tail (y - x)) = 0 := by
    funext i
    have := congrFun e i
    simp only [Fin.tail, Pi.sub_apply, Pi.zero_apply] at this ⊢
    rw [this, sub_self]
  have := hγ _ h0
  rw [Matrix.mulVec_sub] at this
  simpa only [Submodule.mkQ_apply] using (Submodule.Quotient.eq W).2 this

theorem kill_of (X : GLw w (n + 2) ⧸ KOs w (n + 2) →₀ ℤ) (hX : ∀ γ, P2 w n (lam γ X) = 0) :
    VanishesOnLatticeClassesMod w (n + 2) (fn (KOs w (n + 2)) X) := by
  intro W hW g₀
  obtain ⟨γ, hγ⟩ := exists_gamma W hW
  let B : Cls w n → Prop := fun p => ∃ A' : Set (Fin (n + 2) → Ew E w), Fin.tail '' (Fin.tail '' A') = p.2 ∧
    W.mkQ '' ((γ.val *ᵥ ·) '' A') = W.mkQ '' lat w (n + 2) g₀ ∧
      Valued.v γ.val.det * p.1 = Valued.v g₀.val.det
  have hC : ∀ x : GLw w (n + 2) ⧸ KOs w (n + 2),
      (W.mkQ '' lat w (n + 2) (γ • x).out = W.mkQ '' lat w (n + 2) g₀ ∧
        Valued.v (γ • x).out.val.det = Valued.v g₀.val.det) ↔ B (ClassModFirstTwo x) := fun x => by
    obtain ⟨κ, hκ, e⟩ := out_smul (K := KOs w (n + 2)) γ x
    rw [e, lat_mul_K _ hκ, lat_mul, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul,
      map_mul, v_det_K hκ, mul_one]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨lat w (n + 2) x.out, rfl, h1, h2⟩
    · rintro ⟨A', h1, h2, h3⟩
      refine ⟨?_, h3⟩
      rw [← h2]
      exact (mkQ_image hγ h1.symm).antisymm (mkQ_image hγ h1)
  rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm (GLw w (n + 2) ⧸ KOs w (n + 2)))]
  simp only [MulAction.toPerm_apply, fn, QuotientGroup.out_eq', hC]
  set Y := lam γ⁻¹ X with hY
  have e2 : ∀ x, X (γ • x) = Y x := fun x => by rw [hY, lam_apply, inv_inv]
  simp only [e2]
  rw [finsum_eq_sum_of_support_subset (s := Y.support) _ (fun x h => by
    simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff] at h ⊢
    intro h0; apply h; rw [h0]; simp)]
  have := ell_P2 B Y
  rw [hX, map_zero] at this
  exact_mod_cast this.symm
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N n : ℕ}

variable (w N) in
def cU : CommutingSubset ℤ (Module.End ℤ (GLw w N ⧸ KOs w N →₀ ℤ)) where
  s := {A | ∃ φ, HFn (KOs w N) φ ∧ A = CosetHeckeOperator (KOs w N) φ}
  comm := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
    exact Hk_comm_of_conv_comm hφ hψ (LocalHeckeLift.conv_comm hψ hφ)

def hU {φ : GLw w N → ℤ} (hφ : HFn (KOs w N) φ) : (cU w N).A :=
  (cU w N).mkA (CosetHeckeOperator (KOs w N) φ) (Algebra.subset_adjoin ⟨φ, hφ, rfl⟩)

variable (w N) in
def tU (j : ℕ) : (cU w N).A := if j ≤ N then hU (LocalHeckeLift.heckeFunction_heckeIndicator j) else 0
variable (w N) in
def reversedHeckeElement (j : ℕ) : (cU w N).A := if j ≤ N then hU (LocalHeckeLift.heckeFunction_heckeIndicator (N - j)) else 0
variable (w N) in
def e1 : GLw w N ⧸ KOs w N →₀ ℤ := Finsupp.single ((1 : GLw w N) : GLw w N ⧸ KOs w N) 1

theorem val_lam (a : (cU w N).A) (γ : GLw w N) (x : GLw w N ⧸ KOs w N →₀ ℤ) :
    (cU w N).val a (lam γ x) = lam γ ((cU w N).val a x) := by
  have h : a.1 ∈ Subalgebra.centralizer ℤ {(lam γ : Module.End ℤ (GLw w N ⧸ KOs w N →₀ ℤ))} := by
    refine (Algebra.adjoin_le ?_) a.2
    rintro _ ⟨φ, hφ, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact (Hk_comp_lam hφ γ).symm
  rw [Subalgebra.mem_centralizer_iff] at h
  exact (congrArg (fun f => f x) (h _ rfl)).symm

theorem lam_e1 {b : GLw w N} (hb : b ∈ KOs w N) : lam b (e1 w N) = e1 w N := by
  have : b • ((1 : GLw w N) : GLw w N ⧸ KOs w N) = ((1 : GLw w N) : GLw w N ⧸ KOs w N) := by
    show ((b * 1 : GLw w N) : GLw w N ⧸ KOs w N) = _
    rw [mul_one]
    exact QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem hb)
  simp [e1, lam, Finsupp.mapDomain_single, this]

theorem heckeFunction_of_algebra_elem (a : (cU w N).A) : HFn (KOs w N) (fn (KOs w N) ((cU w N).val a (e1 w N))) := by
  set X := (cU w N).val a (e1 w N) with hX
  have hl : ∀ b ∈ KOs w N, lam b X = X := fun b hb => by rw [hX, ← val_lam, lam_e1 hb]
  refine ⟨fun b hb g => ⟨?_, ?_⟩, ?_⟩
  · have := lam_apply b⁻¹ X (g : GLw w N ⧸ KOs w N)
    rw [hl _ (inv_mem hb), inv_inv] at this
    exact this.symm
  · simp only [fn]; rw [QuotientGroup.mk_mul_of_mem _ hb]
  · refine X.support.finite_toSet.subset fun δ h => ?_
    simp only [fn, QuotientGroup.out_eq', Set.mem_ofPred_eq] at h
    simpa using h

theorem kill_a (a : (cU w (n + 2)).A) (h : ∀ x, P2 w n ((cU w (n + 2)).val a x) = 0) :
    VanishesOnLatticeClassesMod w (n + 2) (fn (KOs w (n + 2)) ((cU w (n + 2)).val a (e1 w (n + 2)))) :=
  kill_of _ fun γ => by rw [← val_lam]; exact h _

theorem doubleProjection_heckeElement (j : ℕ) (x : GLw w (n + 2) ⧸ KOs w (n + 2) →₀ ℤ) :
    (P2 w n).toAddMonoidHom ((cU w (n + 2)).val (tU w (n + 2) j) x) =
      (cD w n).val (tK w n j) ((P2 w n).toAddMonoidHom x) := by
  by_cases h : j ≤ n + 2
  · simp only [tU, tK, if_pos h, val_reducedHeckeElement]; exact P2_H h x
  · simp only [tU, tK, if_neg h, map_zero, LinearMap.zero_apply]

theorem doubleProjection_reversedHeckeElement (j : ℕ) (x : GLw w (n + 2) ⧸ KOs w (n + 2) →₀ ℤ) :
    (P2 w n).toAddMonoidHom ((cU w (n + 2)).val (reversedHeckeElement w (n + 2) j) x) =
      (cD w n).val (tR w n j) ((P2 w n).toAddMonoidHom x) := by
  by_cases h : j ≤ n + 2
  · simp only [reversedHeckeElement, tR, if_pos h, val_reducedHeckeElement]; exact P2_H (by omega) x
  · simp only [reversedHeckeElement, tR, if_neg h, map_zero, LinearMap.zero_apply]

theorem P2_res (x : GLw w (n + 2) ⧸ KOs w (n + 2) →₀ ℤ) :
    P2 w n ((cU w (n + 2)).val (MvPolynomial.aeval (tU w (n + 2)) (Pres (n + 2) (qw w))) x) = 0 := by
  have := inter (cU w (n + 2)) (cD w n) (P2 w n).toAddMonoidHom _ _ doubleProjection_heckeElement (Pres (n + 2) (qw w)) x
  rw [aeval_projectedHeckeElement_eq_zero, map_zero] at this
  exact this

theorem doubleProjection_aeval_reversedHeckeElement_eq_zero (x : GLw w (n + 2) ⧸ KOs w (n + 2) →₀ ℤ) :
    P2 w n ((cU w (n + 2)).val (MvPolynomial.aeval (reversedHeckeElement w (n + 2)) (Pres (n + 2) (qw w))) x) = 0 := by
  have := inter (cU w (n + 2)) (cD w n) (P2 w n).toAddMonoidHom _ _ doubleProjection_reversedHeckeElement (Pres (n + 2) (qw w)) x
  rw [aeval_tR, map_zero] at this
  exact this
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC

section gen
variable {Γ : Type} [Group Γ] {K : Subgroup Γ}

theorem toFun_cosetHeckeOperator_eq_conv {φ : Γ → ℤ} (hφ : HFn K φ) (y : Γ ⧸ K →₀ ℤ) : fn K (CosetHeckeOperator K φ y) = conv K (fn K y) φ := by
  funext g
  rw [fn, Hk_apply_eq_sum hφ, sum_eq_finsum, conv]
  refine finsum_congr fun δ => ?_
  obtain ⟨k, hk, e⟩ := out_mk (K := K) g
  rw [e, ← mul_assoc, (hφ.1 k hk _).2, fn, QuotientGroup.out_eq']

theorem heckeFunction_conv {φ ψ : Γ → ℤ} (hφ : HFn K φ) (hψ : HFn K ψ) : HFn K (conv K φ ψ) := by
  refine ⟨fun a ha g => ⟨conv_left hφ hψ ha g, conv_right hψ ha g⟩, ?_⟩
  refine (Set.Finite.image2 (fun (δ ε : Γ ⧸ K) => δ.out • ε) hφ.2 hψ.2).subset fun δ' h => ?_
  simp only [Set.mem_ofPred_eq] at h
  obtain ⟨δ, hδ⟩ : ∃ δ : Γ ⧸ K, φ δ.out * ψ (δ.out⁻¹ * δ'.out) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h (by rw [conv]; simp [hc])
  obtain ⟨k, hk, e⟩ := out_mk (K := K) (δ.out⁻¹ * δ'.out)
  refine ⟨δ, left_ne_zero_of_mul hδ, ((δ.out⁻¹ * δ'.out : Γ) : Γ ⧸ K), ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    rw [e, (hψ.1 k hk _).2]
    exact right_ne_zero_of_mul hδ
  · show ((δ.out * (δ.out⁻¹ * δ'.out) : Γ) : Γ ⧸ K) = δ'
    rw [mul_inv_cancel_left, QuotientGroup.out_eq']

theorem Hk_conv_eq_comp {φ ψ : Γ → ℤ} (hφ : HFn K φ) (hψ : HFn K ψ) :
    CosetHeckeOperator K (conv K ψ φ) = CosetHeckeOperator K φ ∘ₗ CosetHeckeOperator K ψ := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  ext z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [cosetHeckeOperator_cosetHeckeOperator_single hφ hψ, Hk_single_one_apply (heckeFunction_conv hψ hφ)]
end gen

variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

variable (w N) in
def zs : GLw w N := dj w N N

theorem scalarUniformizer_val₂ : (zs w N).val = (pw w).val • (1 : Matrix (Fin N) (Fin N) (Ew E w)) := by
  rw [zs, diagUniformizer_val]
  ext a b
  simp [Matrix.diagonal_apply, Matrix.one_apply, a.2]

theorem zs_mul_comm (g : GLw w N) : zs w N * g = g * zs w N :=
  Units.ext (by simp [scalarUniformizer_val₂])

theorem zs_mul_dj_inv_mem_Tset {j : ℕ} (hj : j ≤ N) : zs w N * (dj w N j)⁻¹ ∈ HeckeDoubleCoset₂ w N (N - j) := by
  have hP : SymplecticTransfer.permGL (Ew E w) (Fin.revPerm (n := N)) ∈ KOs w N := by
    rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.permGL_mem _
  set P := SymplecticTransfer.permGL (Ew E w) (Fin.revPerm (n := N))
  have key : P⁻¹ * (zs w N * (dj w N j)⁻¹) * P = dj w N (N - j) := by
    have hv : (zs w N * (dj w N j)⁻¹).val =
        diagonal fun i : Fin N => if i.val < j then 1 else (pw w).val := by
      rw [Units.val_mul, scalarUniformizer_val₂, dj, LocalHeckeLift.inv_dj, LocalHeckeLift.partialDiagonal_val]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        split_ifs <;> simp
      · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hab,
          Matrix.diagonal_apply_ne _ hab, smul_zero]
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [mul_assoc, SymplecticTransfer.permGL_inv_mul, SymplecticTransfer.mul_permGL, hv, diagUniformizer_val]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Fin.revPerm_apply, Fin.val_rev]
      have := a.2
      by_cases h : a.val < N - j
      · rw [if_neg (by omega), if_pos h]
      · rw [if_pos (by omega), if_neg h]
    · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (fun e => hab (Fin.revPerm.injective e))]
  have : zs w N * (dj w N j)⁻¹ = P * dj w N (N - j) * P⁻¹ := by
    rw [← key]; group
  rw [this]
  exact LocalHeckeLift.mul_mem_Tset_right (inv_mem hP) (LocalHeckeLift.mul_mem_Tset_left hP (diagUniformizer_mem_heckeDoubleCoset _))

theorem inv_T {j : ℕ} (hj : j ≤ N) (g : GLw w N) : g⁻¹ ∈ HeckeDoubleCoset₂ w N j ↔ zs w N * g ∈ HeckeDoubleCoset₂ w N (N - j) := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, e⟩ := mem_Tset_iff_doubleCoset_dj.1 h
    have hg : g = b⁻¹ * (dj w N j)⁻¹ * a⁻¹ := by
      rw [← inv_inv g, e]; group
    have : zs w N * g = b⁻¹ * (zs w N * (dj w N j)⁻¹) * a⁻¹ := by
      calc zs w N * g = (zs w N * b⁻¹) * (dj w N j)⁻¹ * a⁻¹ := by rw [hg]; group
        _ = (b⁻¹ * zs w N) * (dj w N j)⁻¹ * a⁻¹ := by rw [zs_mul_comm b⁻¹]
        _ = _ := by group
    rw [this]
    exact LocalHeckeLift.mul_mem_Tset_right (inv_mem ha) (LocalHeckeLift.mul_mem_Tset_left (inv_mem hb) (zs_mul_dj_inv_mem_Tset hj))
  · intro h
    obtain ⟨a, ha, b, hb, e⟩ := mem_Tset_iff_doubleCoset_dj.1 h
    have : g⁻¹ = b⁻¹ * (zs w N * (dj w N (N - j))⁻¹) * a⁻¹ := by
      have e2 : g = (zs w N)⁻¹ * (a * dj w N (N - j) * b) := by rw [← e]; group
      calc g⁻¹ = b⁻¹ * (dj w N (N - j))⁻¹ * (a⁻¹ * zs w N) := by rw [e2]; group
        _ = b⁻¹ * (dj w N (N - j))⁻¹ * (zs w N * a⁻¹) := by rw [zs_mul_comm a⁻¹]
        _ = b⁻¹ * ((dj w N (N - j))⁻¹ * zs w N) * a⁻¹ := by group
        _ = _ := by rw [zs_mul_comm (dj w N (N - j))⁻¹]
    rw [this]
    have := zs_mul_dj_inv_mem_Tset (w := w) (N := N) (j := N - j) (by omega)
    rw [show N - (N - j) = j by omega] at this
    exact LocalHeckeLift.mul_mem_Tset_right (inv_mem ha) (LocalHeckeLift.mul_mem_Tset_left (inv_mem hb) this)
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N n : ℕ}

variable (w N) in
def InvUniformizerIndicator (g : GLw w N) : ℤ := if zs w N * g ∈ KOs w N then 1 else 0

theorem heckeFunction_Zf : HFn (KOs w N) (InvUniformizerIndicator w N) := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · have : zs w N * (a * g) ∈ KOs w N ↔ zs w N * g ∈ KOs w N := by
      rw [← mul_assoc, zs_mul_comm a, mul_assoc]; exact Subgroup.mul_mem_cancel_left _ ha
    simp only [InvUniformizerIndicator, this]
  · have : zs w N * (g * a) ∈ KOs w N ↔ zs w N * g ∈ KOs w N := by
      rw [← mul_assoc]; exact Subgroup.mul_mem_cancel_right _ ha
    simp only [InvUniformizerIndicator, this]
  · refine (Set.finite_singleton (((zs w N)⁻¹ : GLw w N) : GLw w N ⧸ KOs w N)).subset fun δ h => ?_
    simp only [Set.mem_ofPred_eq, InvUniformizerIndicator, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    rw [Set.mem_singleton_iff, ← QuotientGroup.out_eq' δ, QuotientGroup.eq]
    have := inv_mem h
    rwa [_root_.mul_inv_rev] at this

theorem conv_invUniformizerIndicator_apply {T : GLw w N → ℤ} (hT : HFn (KOs w N) T) (g : GLw w N) :
    conv (KOs w N) T (InvUniformizerIndicator w N) g = T (zs w N * g) := by
  rw [conv, finsum_eq_single _ ((zs w N * g : GLw w N) : GLw w N ⧸ KOs w N)]
  · obtain ⟨k, hk, e⟩ := out_mk (K := KOs w N) (zs w N * g)
    rw [e, (hT.1 k hk _).2]
    have h1 : zs w N * ((zs w N * g * k)⁻¹ * g) = k⁻¹ := by
      calc zs w N * ((zs w N * g * k)⁻¹ * g)
          = zs w N * (k⁻¹ * g⁻¹) * (zs w N)⁻¹ * g := by group
        _ = (k⁻¹ * g⁻¹) * zs w N * (zs w N)⁻¹ * g := by rw [zs_mul_comm (k⁻¹ * g⁻¹)]
        _ = k⁻¹ := by group
    rw [InvUniformizerIndicator, h1, if_pos (inv_mem hk), mul_one]
  · intro δ hδ
    have : ¬ zs w N * (δ.out⁻¹ * g) ∈ KOs w N := fun h => hδ (by
      rw [← QuotientGroup.out_eq' δ, QuotientGroup.eq]
      rw [← mul_assoc, zs_mul_comm, mul_assoc] at h
      exact h)
    rw [InvUniformizerIndicator, if_neg this, mul_zero]

variable (w N) in
def InverseHeckeIndicator (j : ℕ) (g : GLw w N) : ℤ := HeckeIndicator₂ w N j g⁻¹

theorem inverseHeckeIndicator_eq_conv {j : ℕ} (hj : j ≤ N) : InverseHeckeIndicator w N j = conv (KOs w N) (HeckeIndicator₂ w N (N - j)) (InvUniformizerIndicator w N) := by
  funext g
  rw [conv_invUniformizerIndicator_apply (LocalHeckeLift.heckeFunction_heckeIndicator _), InverseHeckeIndicator]
  simp only [HeckeIndicator₂, Set.indicator_apply, inv_T hj, Pi.one_apply]

theorem heckeFunction_Ti {j : ℕ} (hj : j ≤ N) : HFn (KOs w N) (InverseHeckeIndicator w N j) := by
  rw [inverseHeckeIndicator_eq_conv hj]; exact heckeFunction_conv (LocalHeckeLift.heckeFunction_heckeIndicator _) heckeFunction_Zf

theorem Hk_Ti_eq_comp {j : ℕ} (hj : j ≤ N) :
    CosetHeckeOperator (KOs w N) (InverseHeckeIndicator w N j) = CosetHeckeOperator (KOs w N) (InvUniformizerIndicator w N) ∘ₗ CosetHeckeOperator (KOs w N) (HeckeIndicator₂ w N (N - j)) := by
  rw [inverseHeckeIndicator_eq_conv hj, Hk_conv_eq_comp heckeFunction_Zf (LocalHeckeLift.heckeFunction_heckeIndicator _)]

variable (w N) in
def tI (j : ℕ) : (cU w N).A := if h : j ≤ N then hU (heckeFunction_Ti h) else 0
variable (w N) in
def hZ : (cU w N).A := hU heckeFunction_Zf

theorem inverseHeckeElement_eq_mul_reversedHeckeElement (j : ℕ) : tI w N j = hZ w N * reversedHeckeElement w N j := (cU w N).val_inj (by
  by_cases h : j ≤ N
  · simp only [tI, reversedHeckeElement, dif_pos h, if_pos h, map_mul]
    exact Hk_Ti_eq_comp h
  · simp only [tI, reversedHeckeElement, dif_neg h, if_neg h, map_zero, mul_zero])

theorem aeval_inverseHeckeElement : MvPolynomial.aeval (tI w N) (Pres N (qw w)) =
    hZ w N ^ (2 * N) * MvPolynomial.aeval (reversedHeckeElement w N) (Pres N (qw w)) := by
  rw [show tI w N = fun j => hZ w N * reversedHeckeElement w N j from funext inverseHeckeElement_eq_mul_reversedHeckeElement, pres_homog]

theorem e1_inv (g : GLw w N) : fn (KOs w N) (e1 w N) g⁻¹ = fn (KOs w N) (e1 w N) g := by
  simp only [fn, e1, Finsupp.single_apply]
  have : (((1 : GLw w N) : GLw w N ⧸ KOs w N) = (g⁻¹ : GLw w N)) ↔
      (((1 : GLw w N) : GLw w N ⧸ KOs w N) = g) := by
    rw [QuotientGroup.eq, QuotientGroup.eq]; simp
  simp only [this]

theorem fn_inv (Q : MvPolynomial ℕ ℤ) (g : GLw w N) :
    fn (KOs w N) ((cU w N).val (MvPolynomial.aeval (tU w N) Q) (e1 w N)) g⁻¹ =
      fn (KOs w N) ((cU w N).val (MvPolynomial.aeval (tI w N) Q) (e1 w N)) g := by
  induction Q using MvPolynomial.induction_on generalizing g with
  | C a =>
    rw [val_aeval_C, val_aeval_C]
    simp only [fn, Finsupp.smul_apply]
    exact congrArg _ (e1_inv g)
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, fn, Finsupp.add_apply] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    by_cases h : j ≤ N
    · have e1' : (cU w N).val (MvPolynomial.aeval (tU w N) (p * MvPolynomial.X j)) (e1 w N) =
          CosetHeckeOperator (KOs w N) (HeckeIndicator₂ w N j) ((cU w N).val (MvPolynomial.aeval (tU w N) p) (e1 w N)) := by
        rw [map_mul, MvPolynomial.aeval_X, mul_comm, map_mul, Module.End.mul_apply]
        simp only [tU, if_pos h]; rfl
      have e2 : (cU w N).val (MvPolynomial.aeval (tI w N) (p * MvPolynomial.X j)) (e1 w N) =
          CosetHeckeOperator (KOs w N) (InverseHeckeIndicator w N j) ((cU w N).val (MvPolynomial.aeval (tI w N) p) (e1 w N)) := by
        rw [map_mul, MvPolynomial.aeval_X, mul_comm, map_mul, Module.End.mul_apply]
        simp only [tI, dif_pos h]; rfl
      rw [e1', e2, toFun_cosetHeckeOperator_eq_conv (LocalHeckeLift.heckeFunction_heckeIndicator j), toFun_cosetHeckeOperator_eq_conv (heckeFunction_Ti h), conv_inv (heckeFunction_of_algebra_elem _) (LocalHeckeLift.heckeFunction_heckeIndicator j),
        show (fun x => fn (KOs w N) ((cU w N).val (MvPolynomial.aeval (tU w N) p) (e1 w N)) x⁻¹) =
          fn (KOs w N) ((cU w N).val (MvPolynomial.aeval (tI w N) p) (e1 w N)) from funext hp]
      exact congrFun (LocalHeckeLift.conv_comm (heckeFunction_Ti h) (heckeFunction_of_algebra_elem _)) g
    · have e1' : MvPolynomial.aeval (tU w N) (p * MvPolynomial.X j) = 0 := by
        rw [map_mul, MvPolynomial.aeval_X]; simp [tU, if_neg h]
      have e2 : MvPolynomial.aeval (tI w N) (p * MvPolynomial.X j) = 0 := by
        rw [map_mul, MvPolynomial.aeval_X]; simp [tI, dif_neg h]
      rw [e1', e2]
      simp [fn]

theorem kill_inv : VanishesOnLatticeClassesMod w (n + 2) fun g =>
    fn (KOs w (n + 2)) ((cU w (n + 2)).val (MvPolynomial.aeval (tU w (n + 2)) (Pres (n + 2) (qw w)))
      (e1 w (n + 2))) g⁻¹ := by
  rw [show (fun g => fn (KOs w (n + 2)) ((cU w (n + 2)).val (MvPolynomial.aeval (tU w (n + 2))
      (Pres (n + 2) (qw w))) (e1 w (n + 2))) g⁻¹) = fn (KOs w (n + 2)) ((cU w (n + 2)).val
      (MvPolynomial.aeval (tI w (n + 2)) (Pres (n + 2) (qw w))) (e1 w (n + 2))) from funext (fn_inv _)]
  refine kill_a _ fun x => ?_
  rw [aeval_inverseHeckeElement, mul_comm, map_mul, Module.End.mul_apply]
  exact doubleProjection_aeval_reversedHeckeElement_eq_zero _
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

variable (w N) in
def ResultantHeckeFunction : GLw w N → ℤ :=
  fn (KOs w N) ((cU w N).val (MvPolynomial.aeval (tU w N) (Pres N (qw w))) (e1 w N))

theorem no_W (hN : N < 2) (W : Submodule (Ew E w) (Fin N → Ew E w)) :
    ¬ 2 ≤ Module.finrank (Ew E w) W := by
  have := Submodule.finrank_le W
  rw [Module.finrank_fin_fun] at this
  omega

theorem KillW_Dres : VanishesOnLatticeClassesMod w N (ResultantHeckeFunction w N) := by
  rcases Nat.lt_or_ge N 2 with h | h
  · exact fun W hW => absurd hW (no_W h W)
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    exact kill_a _ P2_res

theorem KillW_Dres_inv : VanishesOnLatticeClassesMod w N fun g => ResultantHeckeFunction w N g⁻¹ := by
  rcases Nat.lt_or_ge N 2 with h | h
  · exact fun W hW => absurd hW (no_W h W)
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    exact kill_inv

theorem hk_Dres_eigenvalue {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V) (y : V)
    (α : Fin N → ℂ) (h : EigV w N ρ y α) :
    hk (KOs w N) ρ (ResultantHeckeFunction w N) y = (1 * ∏ i, ∏ j, ((qw w : ℂ) * α i - α j)) • y := by
  obtain ⟨hy, t, ht, hp⟩ := h
  have hy' : ∀ k ∈ KOs w N, ρ k y = y := fun k hk =>
    (Representation.mem_invariants _ _).1 hy ⟨k, hk⟩
  let t' : ℕ → ℂ := fun j => if j ≤ N then t j else 0
  have hp' : hpoly N (qw w) t' = ∏ i, (X - C (α i)) := by
    rw [← hp]; exact hpoly_congr fun j hj => if_pos hj
  have hE : ∀ j x, (CosetLinearCombination (K := KOs w N) ρ y).toAddMonoidHom ((cU w N).val (tU w N j) x) =
      t' j • (CosetLinearCombination (K := KOs w N) ρ y).toAddMonoidHom x := fun j x => by
    by_cases hj : j ≤ N
    · simp only [tU, t', if_pos hj]
      exact eval_cosetHeckeOperator_of_eigenvector ρ hy' (LocalHeckeLift.heckeFunction_heckeIndicator j) (ht j hj) x
    · simp only [tU, t', if_neg hj, map_zero, LinearMap.zero_apply, zero_smul]
  have h1 := eig_aeval (cU w N) (CosetLinearCombination (K := KOs w N) ρ y).toAddMonoidHom (tU w N) t' hE (Pres N (qw w)) (e1 w N)
  have h2 : CosetLinearCombination (K := KOs w N) ρ y (e1 w N) = y := by
    obtain ⟨k, hk, e⟩ := out_mk (K := KOs w N) (1 : GLw w N)
    rw [CosetLinearCombination, e1, Finsupp.linearCombination_single, one_smul, e, one_mul]
    exact hy' k hk
  rw [ResultantHeckeFunction, hk_fn_eq_Ev, one_mul, ← Pres_eig (qw w) t' α hp']
  have h3 : (CosetLinearCombination (K := KOs w N) ρ y).toAddMonoidHom (e1 w N) = y := h2
  rw [h3] at h1
  exact h1

theorem isD (E : Type) [Field E] [NumberField E] (w : Pl E) (N : ℕ) : IsResultantHeckeFunction w N (ResultantHeckeFunction w N) where
  hf := heckeFunction_of_algebra_elem _
  kill := KillW_Dres
  kill' := KillW_Dres_inv
  eig := ⟨1, one_ne_zero, fun _ _ _ ρ y α h => hk_Dres_eigenvalue ρ y α h⟩
end CC

theorem stC : StC := fun E _ _ w N => ⟨_, CC.isD E w N⟩
end UnitarySimilitudeShimura
end
end
