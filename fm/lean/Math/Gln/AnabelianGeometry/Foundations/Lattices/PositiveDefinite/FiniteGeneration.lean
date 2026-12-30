import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.PositiveDefinite.SaturationBound

namespace PadicSections.G.SaturationFiniteness

open PadicSections.G.PureSubgroupDivisibility PadicSections.G.SaturationDenominatorBound

variable {H : Type} [AddCommGroup H]

def sat (M : Submodule ℤ H) : Submodule ℤ H where
  carrier := {x | ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ M}
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨k, hk, hy⟩
    refine ⟨n * k, mul_ne_zero hn hk, ?_⟩
    have e : (n * k) • (x + y) = k • (n • x) + n • (k • y) := by
      rw [smul_add, ← mul_smul, ← mul_smul, mul_comm k n]
    rw [e]
    exact M.add_mem (M.smul_mem k hx) (M.smul_mem n hy)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro c x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_comm]; exact M.smul_mem c hx⟩

theorem mem_sat (M : Submodule ℤ H) (x : H) : x ∈ sat M ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ M := Iff.rfl

theorem sat_pure (M : Submodule ℤ H) {l : ℤ} (hl : l ≠ 0) (w : H) (h : l • w ∈ sat M) :
    w ∈ sat M := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n * l, mul_ne_zero hn hl, by rw [mul_smul]; exact h⟩

theorem le_sat (M : Submodule ℤ H) : M ≤ sat M := fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩

theorem sat_fg {q : QuadraticMap ℤ H ℤ} (hq : q.PosDef) {m : ℕ} (v : Fin m → H)
    (hv : LinearIndependent ℤ v) : (sat (Submodule.span ℤ (Set.range v))).FG := by
  obtain ⟨d, hd, hs⟩ := sat_bound hq v hv
  set M := Submodule.span ℤ (Set.range v)
  haveI : IsNoetherian ℤ M :=
    isNoetherian_of_fg_of_noetherian M (Submodule.fg_span (Set.finite_range v))
  have hmem : ∀ x : sat M, d • (x : H) ∈ M := fun x => by
    obtain ⟨n, hn, h⟩ := (mem_sat M x).mp x.2
    exact hs x n hn h
  let f : sat M →ₗ[ℤ] M :=
    { toFun := fun x => ⟨d • (x : H), hmem x⟩
      map_add' := fun x y => by ext; simp [smul_add]
      map_smul' := fun c x => by ext; simp [smul_comm d c] }
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : d • (x : H) = d • (y : H) := congrArg Subtype.val hxy
    have h1 : d • ((x : H) - y) = 0 := by rw [smul_sub, h0, sub_self]
    exact Subtype.ext (sub_eq_zero.mp (tf hq hd h1))
  haveI : IsNoetherian ℤ (sat M) := isNoetherian_of_injective f hinj
  exact Module.Finite.iff_fg.mp inferInstance

theorem card_le {l N k : ℕ} [Fact l.Prime] (r : H →+ (Fin N → ℤ_[l]))
    (hr : ∀ u, (∀ i, (l : ℤ_[l]) ∣ r u i) → ∃ u', u = l • u')
    (u : Fin k → H) (hu : LinearIndependent ℤ u)
    (hp : ∀ w : H, (l : ℤ) • w ∈ Submodule.span ℤ (Set.range u) →
      w ∈ Submodule.span ℤ (Set.range u)) : k ≤ N := by
  let ρ : Fin k → Fin N → ZMod l := fun j i => PadicInt.toZMod (r (u j) i)
  have hli : LinearIndependent (ZMod l) ρ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    let a : Fin k → ℤ := fun j => ((g j).val : ℤ)
    have ha : ∀ i, (l : ℤ_[l]) ∣ r (∑ j, a j • u j) i := by
      intro i
      rw [dvd_iff_toZMod, r_sum, map_sum]
      have hgi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hgi
      rw [map_mul, map_intCast]
      simp only [a, ρ, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h1 := pure_dvd r hr u hu hp a ha j
    have h2 : ((a j : ℤ) : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
    simpa [a] using h2
  have := hli.fintype_card_le_finrank
  simpa using this

theorem indep_le {q : QuadraticMap ℤ H ℤ} (hq : q.PosDef) {l N : ℕ} [Fact l.Prime]
    (r : H →+ (Fin N → ℤ_[l])) (hr : ∀ u, (∀ i, (l : ℤ_[l]) ∣ r u i) → ∃ u', u = l • u')
    {m : ℕ} (v : Fin m → H) (hv : LinearIndependent ℤ v) : m ≤ N := by
  set S := sat (Submodule.span ℤ (Set.range v))
  haveI : Module.Finite ℤ S := Module.Finite.iff_fg.mpr (sat_fg hq v hv)
  haveI : Module.IsTorsionFree ℤ S := Module.IsTorsionFree.of_smul_eq_zero (fun n x h => by
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      exact Subtype.ext (tf hq hn (by simpa using congrArg Subtype.val h)))
  obtain ⟨k, bS⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := S)
  let u : Fin k → H := fun i => (bS i : H)
  have hu : LinearIndependent ℤ u :=
    bS.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have hspan : Submodule.span ℤ (Set.range u) = S := by
    have e : Set.range u = S.subtype '' Set.range bS := by
      rw [← Set.range_comp]; rfl
    rw [e, Submodule.span_image, bS.span_eq, Submodule.map_subtype_top]
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hk : k ≤ N := card_le r hr u hu (by rw [hspan]; exact fun w hw => sat_pure _ hl0 w hw)
  let v' : Fin m → S := fun i => ⟨v i, le_sat _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hv' : LinearIndependent ℤ v' := LinearIndependent.of_comp S.subtype (by exact hv)
  have h1 := hv'.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis bS] at h1
  simp only [Fintype.card_fin] at h1
  omega

theorem finite {q : QuadraticMap ℤ H ℤ} (hq : q.PosDef) {l N : ℕ} [Fact l.Prime]
    (r : H →+ (Fin N → ℤ_[l])) (hr : ∀ u, (∀ i, (l : ℤ_[l]) ∣ r u i) → ∃ u', u = l • u') :
    Module.Finite ℤ H := by
  classical
  let P : ℕ → Prop := fun m => ∃ v : Fin m → H, LinearIndependent ℤ v
  have hm : P (Nat.findGreatest P N) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le N) ⟨Fin.elim0, linearIndependent_empty_type⟩
  obtain ⟨v, hv⟩ := hm
  have hmax : ¬ P (Nat.findGreatest P N + 1) := by
    intro h
    obtain ⟨w, hw⟩ := h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (indep_le hq r hr w hw) ⟨w, hw⟩
  have htop : sat (Submodule.span ℤ (Set.range v)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_contra hx
    apply hmax
    refine ⟨Fin.cons x v, hv.finCons' x v ?_⟩
    intro a y hy hxy
    by_contra ha
    apply hx
    exact ⟨a, ha, by rw [eq_neg_of_add_eq_zero_left hxy]; exact Submodule.neg_mem _ hy⟩
  rw [Module.finite_def, ← htop]
  exact sat_fg hq v hv

end PadicSections.G.SaturationFiniteness
