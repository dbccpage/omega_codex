import Gln.AnabelianGeometry.CoveringTowers.Crowell.Rigidity
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Heights

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ C : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C]

namespace CyclicCover

variable {j : T →ₜ* T₀} {σ : T →ₜ* T} (c : CyclicCover p r j σ)

private theorem map_choose {a : Fin p → Iwasawa p T} {b : Iwasawa p T₀}
    (h : ∑ i, Iwasawa.map p j (a i) * c.root ^ (i : ℕ) = b) :
    Iwasawa.map p j ((c.exists_sum_root b).choose 0) = Iwasawa.map p j (a 0) := by
  rw [← sub_eq_zero, ← map_sub]
  refine c.map_eq_zero_of_sum_root (a := (c.exists_sum_root b).choose - a) ?_ 0
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, h,
    (c.exists_sum_root b).choose_spec, sub_self]

def constantTerm : Iwasawa p T₀ →+ Iwasawa p T₀ :=
  .mk' (fun b => Iwasawa.map p j ((c.exists_sum_root b).choose 0)) fun b b' => by
    rw [← map_add]
    refine c.map_choose (a := (c.exists_sum_root b).choose + (c.exists_sum_root b').choose) ?_
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
      (c.exists_sum_root _).choose_spec]

theorem constantTerm_sum (a : Fin p → Iwasawa p T) :
    c.constantTerm (∑ i, Iwasawa.map p j (a i) * c.root ^ (i : ℕ)) = Iwasawa.map p j (a 0) :=
  c.map_choose rfl

theorem constantTerm_sum_range (a : ℕ → Iwasawa p T) :
    c.constantTerm (∑ i ∈ .range p, Iwasawa.map p j (a i) * c.root ^ i) = Iwasawa.map p j (a 0) := by
  rw [Finset.sum_range, constantTerm_sum, Fin.val_zero]

theorem exists_map_eq_constantTerm (b : Iwasawa p T₀) : ∃ a, Iwasawa.map p j a = c.constantTerm b :=
  ⟨_, rfl⟩

theorem constantTerm_map_mul (a : Iwasawa p T) (b : Iwasawa p T₀) :
    c.constantTerm (Iwasawa.map p j a * b) = Iwasawa.map p j a * c.constantTerm b := by
  obtain ⟨b, rfl⟩ := c.exists_sum_root b
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul, constantTerm_sum]

theorem constantTerm_root_pow {n : ℕ} (h : n < p) :
    c.constantTerm (c.root ^ n) = if n = 0 then 1 else 0 := by
  simpa [apply_ite (Iwasawa.map p j), h, eq_comm (a := 0)] using
    c.constantTerm_sum_range fun i => if i = n then 1 else 0

theorem exists_constantTerm_root_pow_mul (k : Fin p) :
    ∃ y, ∀ i : Fin p, c.constantTerm (c.root ^ (i : ℕ) * y) = if i = k then 1 else 0 := by
  obtain ⟨u, hu⟩ := (Iwasawa.isUnit_of _ : IsUnit c.radicand).exists_left_inv
  refine ⟨Iwasawa.map p j u * c.root ^ (p - k), fun i => ?_⟩
  rw [mul_left_comm, ← pow_add]
  rcases lt_or_ge i k with h | h
  · rw [constantTerm_map_mul, c.constantTerm_root_pow (by omega), ite_eq_right (by omega),
      ite_eq_right h.ne, mul_zero]
  · rw [show i + (p - k) = p + (i - k : ℕ) by omega, pow_add, ← c.map_radicand, ← mul_assoc,
      ← map_mul, hu, _root_.map_one, one_mul, c.constantTerm_root_pow (by omega)]
    exact if_congr (by omega) rfl rfl

end CyclicCover

namespace Cyclic

namespace Data

variable (D : Data p r T T₀ C)

def linearTrace : MonoidAlgebra (Iwasawa p T) C →ₗ[Iwasawa p T] Iwasawa p T :=
  (MonoidAlgebra.basis C (Iwasawa p T)).constr (Iwasawa p T) D.τ

def linearRep : MonoidAlgebra (Iwasawa p T) C →+* Module.End (Iwasawa p T₀) D.base.module :=
  MonoidAlgebra.liftNCRingHom ((algebraMap (Iwasawa p T₀) _).comp (Iwasawa.map p D.j).toRingHom) D.rep
    fun _ _ => Algebra.commutes _ _

@[simp]
theorem linearTrace_single (n : C) (a : Iwasawa p T) : D.linearTrace (.single n a) = a * D.τ n := by
  rw [show MonoidAlgebra.single n a = a • MonoidAlgebra.basis C (Iwasawa p T) n by simp, map_smul,
    linearTrace, Module.Basis.constr_basis, smul_eq_mul]

@[simp]
theorem linearRep_single (n : C) (a : Iwasawa p T) :
    D.linearRep (.single n a) = Iwasawa.map p D.j a • D.rep n :=
  MonoidAlgebra.liftNCRingHom_single ..

theorem linearRep_smul (a : Iwasawa p T) (z : MonoidAlgebra (Iwasawa p T) C) :
    D.linearRep (a • z) = Iwasawa.map p D.j a • D.linearRep z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add z z' h h' => simp [h, h']
  | single n b => simp [mul_smul]

theorem base_rank : D.base.rank = r + 2 := by
  simp [D.base.rank_eq_card D.cover.isBasis_down, add_comm]

theorem exists_τ_eq_sum (n : C) : ∃ a, Iwasawa.map p D.j a = D.cover.constantTerm (D.base.trace (D.rep n)) ∧
    D.τ n = ∑ i ∈ .range p, (Iwasawa.map p D.σ ^ i) a := by
  obtain ⟨a, h, h'⟩ := D.congruence n
  exact ⟨a 0, by rw [D.base.hasTrace_iff.1 h, D.cover.constantTerm_sum_range], h'⟩

theorem map_deck_τ (n : C) : Iwasawa.map p D.σ (D.τ n) = D.τ n := by
  obtain ⟨a, -, h⟩ := D.exists_τ_eq_sum n
  rw [h, D.cover.map_deck_sum]

theorem map_linearTrace_eq (z : MonoidAlgebra (Iwasawa p T) C) :
    Iwasawa.map p D.j (D.linearTrace z) = p * D.cover.constantTerm (D.base.trace (D.linearRep z)) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add z z' h h' => simp [h, h', mul_add]
  | single n b =>
    obtain ⟨a, h, h'⟩ := D.exists_τ_eq_sum n
    simp only [linearTrace_single, linearRep_single, map_smul, smul_eq_mul, map_mul, h', map_sum,
      D.cover.constantTerm_map_mul, D.cover.map_map_deck_pow, h, Finset.sum_const, Finset.card_range]
    ring

theorem map_linearTrace {z : MonoidAlgebra (Iwasawa p T) C} {a : ℕ → Iwasawa p T}
    (h : D.base.trace (D.linearRep z) =
      ∑ i ∈ .range p, Iwasawa.map p D.j (a i) * Iwasawa.of p (D.cover.down (.inl 0)) ^ i) :
    Iwasawa.map p D.j (D.linearTrace z) = p * Iwasawa.map p D.j (a 0) := by
  rw [map_linearTrace_eq, h, D.cover.constantTerm_sum_range]

def invariantSubring : Subring (MonoidAlgebra (Iwasawa p T) C) :=
  (MonoidAlgebra.mapRingHom C (Iwasawa.map p D.σ).toRingHom).eqLocus (.id _)

theorem exists_mem_invariantSubring {q : Ideal (Iwasawa p T)} (hq : IsGoodPrime D.j q)
    (f : Module.End (Iwasawa p T₀) D.base.module) :
    ∃ s ∉ q, Iwasawa.map p D.σ s = s ∧ ∃ z ∈ D.invariantSubring, ∃ f',
      D.linearRep z = Iwasawa.map p D.j s • f + (p : Iwasawa p T₀) • f' := by
  obtain ⟨q, hq, hp, hh, rfl⟩ := hq
  obtain ⟨b, hb, f', hf⟩ := D.good q hq hp hh 2 f
  obtain ⟨z, hz, g, hg⟩ : ∃ z ∈ D.invariantSubring, ∃ g,
      D.linearRep z = b ^ p ^ 2 • f + p • f' + (p : Iwasawa p T₀) • g := by
    generalize b ^ p ^ 2 • f + p • f' = x at hf
    induction hf using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, _, ⟨n, rfl⟩, rfl⟩ := hx
      obtain ⟨s, hs, d, hd⟩ := D.cover.exists_invariant_dvd_pow_sub a
      refine ⟨.single n s, by simp [invariantSubring, hs], -d • D.rep n, ?_⟩
      rw [linearRep_single, eq_add_of_sub_eq hd]
      module
    | zero => exact ⟨0, zero_mem _, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨z, hz, g, hg⟩ := hx
      obtain ⟨z', hz', g', hg'⟩ := hy
      exact ⟨z + z', add_mem hz hz', g + g', by rw [map_add, hg, hg']; module⟩
    | neg x _ hx =>
      obtain ⟨z, hz, g, hg⟩ := hx
      exact ⟨-z, neg_mem hz, -g, by rw [map_neg, hg]; module⟩
  obtain ⟨s, hs, d, hd⟩ := D.cover.exists_invariant_dvd_pow_sub b
  refine ⟨s, fun h => hb (hq.mem_of_pow_mem (p ^ 2) ?_), hs, z, hz, d • f + f' + g, ?_⟩
  · rw [eq_add_of_sub_eq hd]
    exact add_mem (q.mul_mem_right _ hp) h
  · rw [hg, eq_add_of_sub_eq hd]
    module

theorem exists_linearRep_eq {q : Ideal (Iwasawa p T)} (hq : IsGoodPrime D.j q) :
    ∃ s ∉ q, ∀ f, ∃ z, D.linearRep z = Iwasawa.map p D.j s • f := by
  have := D.cover.isFree_down
  let := (Iwasawa.map p D.j).toRingHom.toAlgebra
  let E := Module.End (Iwasawa p T₀) D.base.module
  let : Module (Iwasawa p T) E := .compHom E (Iwasawa.map p D.j).toRingHom
  have : IsScalarTower (Iwasawa p T) (Iwasawa p T₀) E := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite (Iwasawa p T) (Iwasawa p T₀) := D.cover.finite
  have : Module.Finite (Iwasawa p T) E := .trans (Iwasawa p T₀) E
  let L : MonoidAlgebra (Iwasawa p T) C →ₗ[Iwasawa p T] E :=
    ⟨⟨D.linearRep, map_add _⟩, D.linearRep_smul⟩
  refine Crowell.exists_notMem_of_forall (N := LinearMap.range L) (hq := hq.isPrime) hq.natCast_mem
    fun f => ?_
  obtain ⟨s, hs, -, z, -, f', h⟩ := D.exists_mem_invariantSubring hq f
  rw [← map_natCast (Iwasawa.map p D.j)] at h
  exact ⟨s, hs, f', z, h⟩

theorem exists_linearRep_eq_of_ne_zero :
    ∃ s, Iwasawa.map p D.j s ≠ 0 ∧ ∀ f, ∃ z, D.linearRep z = Iwasawa.map p D.j s • f := by
  obtain ⟨q, hq⟩ := D.cover.exists_isGoodPrime
  obtain ⟨s, hs, h⟩ := D.exists_linearRep_eq hq
  exact ⟨s, fun h => hs (hq.ker_le h), h⟩

end Data

end Cyclic

end MainClauses.AnabelianReciprocity.Tower
