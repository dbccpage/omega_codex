import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.KoecherPrinciple.Curve
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
namespace KoecherPrinciple₂
open Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {J : Type} [Fintype J] {x : Pt p (Hol (LegDisc Λ J))} (S : Pt p (Hol (LegDisc Λ J)) → ℝ → Prop)

def grows : Submonoid ((J → Kˣ) × ℝ) where
  carrier := {g | ∀ x ∈ Apart Λ J, x.comap (monomialPullback Λ g.1 1) ∈ Apart Λ J ∧ ∀ r, S (x.comap (monomialPullback Λ g.1 1)) r → S x (g.2 * r)}
  one_mem' x m := by simpa [actP_one]
  mul_mem' {a b} h k x m := by
    obtain ⟨m, h⟩ := h x m; specialize k _ m; rw [Pt.comap_comap, actP_comp, mul_one] at k
    exact ⟨k.1, fun r s => by rw [Prod.snd_mul, mul_assoc]; exact h _ (k.2 r s)⟩

structure Mod : Prop where
  pos : ∀ {x r}, S x r → 0 < r
  mono : ∀ {x r r'}, S x r → r ≤ r' → S x r'
  bdd : ∀ {C}, IsCompact C → C ⊆ Apart Λ J → ∃ r, ∀ x ∈ C, S x r
  growth : ∀ u, ∃ C, (u, C) ∈ grows S
  max : ∀ {V C}, IsCompact C ∧ IsDeepSpace V 1 ∧ OpenIn V C → C ⊆ Apart Λ J → ∀ a r, 0 < r → (∀ x ∈ C, 0 < x a) →
    (∀ x ∈ C \ V, S x (r / x a)) → ∀ x ∈ C, S x (r / x a)

theorem Sep.apart {ε} (h : Sep ε (sz x)) (ε0 : 0 < ε) (m : x ∈ spec _) (pos : ∀ j, 0 < sz x (bs j)) : x ∈ Apart Λ J :=
  mem_apart.2 ⟨m, pos, fun i j ne u => (mul_pos ε0 (pos i)).trans_le (h i j ne u)⟩

namespace Mod
variable {S} (h : Mod S)
include h

theorem of_sep {ε : ℝ} (ε0 : 0 < ε) : ∃ A B : ℝ, ∀ (n : ℕ), ∀ x ∈ spec _, Sep ε (sz x) →
    (∀ j, (ab p Λ.U.π ^ n)⁻¹ * sz x (bs j) ∈ Set.Icc (ab p Λ.U.π) 2) → S x (B ^ n * A) := by
  have q0 := q_pos Λ.U
  obtain ⟨A, hA⟩ := h.bdd (isCompact_sz 2 (A := {s | Sep ε s ∧ ∀ j, s (bs j) ∈ Set.Icc (ab p Λ.U.π) 2}) (by
      refine .and ?_ ?_ <;> simp only [Sep, Set.setOf_forall]
      exacts [isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop),
        isClosed_iInter fun _ => isClosed_Icc.preimage (continuous_apply _)]) fun s h j => (h.2 j).2)
    fun x m => m.2.1.apart ε0 m.1 fun j => q0.trans_le (m.2.2 j).1
  obtain ⟨B, hB⟩ := h.growth fun _ => (.mk0 _ Λ.U.ne)⁻¹
  refine ⟨A, B, fun n x m s i => (pow_mem hB n x (s.apart ε0 m fun j => pos_of_mul_pos_right (q0.trans_le (i j).1) (by positivity))).2 A
    (hA _ ⟨mapsTo_comap_actP _ _ m, ?_⟩)⟩
  have e (l) : sz (x.comap (monomialPullback Λ ((fun _ => (.mk0 _ Λ.U.ne)⁻¹) ^ n) 1)) l = (ab p Λ.U.π ^ n)⁻¹ * sz x l := by
    rw [sz_act, ← map_pow, ← map_inv₀, ← (isN m).smul]; exact congrArg _ (funext fun j => by simp)
  simp only [Set.mem_setOf_eq, Sep, Prod.pow_fst, e]
  exact ⟨fun i j ne u => by grw [mul_left_comm, s i j ne u], i⟩

theorem reduced : ∃ M, ∀ y ∈ Apart Λ J, (∀ j, sz y (bs j) ∈ Set.Ioc (ab p Λ.U.π) 1) → S y M := by
  have q0 := q_pos Λ.U; have q1 := q_lt Λ.U
  obtain ⟨M, _, hM⟩ := h.of_sep (ε := 2⁻¹) (by simp); specialize hM 0; simp only [pow_zero, inv_one, one_mul] at hM
  cases isEmpty_or_nonempty J; · exact ⟨M, fun y m _ => hM y m.1.1 (isEmptyElim ·) isEmptyElim⟩
  have : LinearOrder J := LinearOrder.lift' _ (Fintype.equivFin J).injective; have := Fintype.toOrderBot J
  obtain ⟨ρ, hρ, eρ⟩ := exists_invValuation_eq q0
  refine ⟨Max.max M 1 / ρ, fun y hy hσ => ?_⟩
  have σ0 (j) := q0.trans (hσ j).1
  obtain ⟨ε, ε0, H⟩ := exists_curve hy hσ
  obtain ⟨A, B, hA⟩ := h.of_sep ε0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, B ^ n * A ≤ .exp (ab p Λ.U.π ^ n)⁻¹ := by
    have Q := (one_lt_inv₀ q0).2 q1
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |B| Q
    refine (((Real.tendsto_exp_div_pow_atTop k).comp (tendsto_pow_atTop_atTop_of_one_lt Q)).eventually_ge_atTop |A|).exists.imp fun n l => ?_
    rw [Function.comp_apply, le_div_iff₀' (by positivity), pow_right_comm] at l
    rw [← inv_pow]; refine (le_abs_self _).trans (le_trans ?_ l); rw [abs_mul, abs_pow]; gcongr
  obtain ⟨V, C, dp, mem, H⟩ := H (ab p Λ.U.π ^ n) ⟨by positivity, pow_le_one₀ q0.le q1.le⟩
  have sub : C ⊆ Apart Λ J := fun x m => by obtain ⟨h, s, m, m0, e, -⟩ := H x m; exact s.apart ε0 h fun j => (mul_pos m0 (σ0 j)).trans_eq (e j).symm
  have pos (x) (m : x ∈ C) : 0 < x (xi Λ (bs ⊥)) := by rw [xi_basisVector]; exact (x.nonneg _).lt_of_ne' ((sub m).1.2 _)
  refine h.mono (h.max dp sub _ (Max.max M 1) (by positivity) pos (fun x hx => ?_) y mem) (div_le_div_of_nonneg_left (by positivity) hρ.1 ((lt_sz hy.1.1 hρ).1 (eρ.trans_lt (hσ ⊥).1)).le)
  obtain ⟨sp, s, m, m0, e, bd⟩ := H x hx.1
  obtain rfl | ⟨rfl, s⟩ := bd hx.2
  · refine h.mono (hA n x sp s fun j => ?_) (hn.trans ?_)
    · rw [e, inv_mul_cancel_left₀ m0.ne']; exact ⟨(hσ j).1.le, (hσ j).2.trans one_le_two⟩
    rw [exp_sz (pos x hx.1).ne', Real.exp_neg, div_inv_eq_mul, e]
    exact (Real.exp_le_exp.2 (inv_anti₀ (mul_pos m0 (σ0 _)) (mul_le_of_le_one_right m0.le (hσ _).2))).trans (le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_right _ _))
  · exact h.mono (hM x sp s fun j => by rw [e]; constructor <;> linarith [(hσ j).1, (hσ j).2])
      ((le_max_left M 1).trans (le_div_self (by positivity) (pos x hx.1) (xi_mem sp _).2.le))

theorem bound : ∃ c > 0, ∃ n, ∀ x ∈ Apart Λ J, S x (decay Λ J c n x)⁻¹ := by
  classical
  have q0 := q_pos Λ.U; have Q := (one_lt_inv₀ q0).2 (q_lt Λ.U)
  obtain ⟨M, hM⟩ := h.reduced
  let π := Units.mk0 _ Λ.U.ne
  have ev (u) : ∀ᶠ n : ℕ in atTop, (u, (ab p Λ.U.π)⁻¹ ^ n) ∈ grows S := by
    obtain ⟨C, g⟩ := h.growth u
    exact ((tendsto_pow_atTop_atTop_of_one_lt Q).eventually_ge_atTop C).mono fun n l x m =>
      (g x m).imp_right fun g r s => h.mono (g r s) (mul_le_mul_of_nonneg_right l (h.pos s).le)
  obtain ⟨n, hn⟩ := (eventually_all.2 fun j => (ev (Pi.mulSingle j π)).and (ev (Pi.mulSingle j π⁻¹))).exists
  refine ⟨(∏ _ : J, ab p Λ.U.π ^ n) / Max.max M 1, by positivity, n, fun x hx => ?_⟩
  obtain ⟨sp, pos, -⟩ := mem_apart.1 hx
  have this (j) : ∃ (u : Kˣ) (k : ℕ), (Pi.mulSingle j u, ((ab p Λ.U.π)⁻¹ ^ n) ^ k) ∈ grows S ∧ ab p u.1 * sz x (bs j) ∈ Set.Ioc (ab p Λ.U.π) 1 ∧
      ab p Λ.U.π * min (sz x (bs j))⁻¹ (sz x (bs j)) ≤ ab p Λ.U.π ^ k := by
    have s0 := pos j
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ab p Λ.U.π ^ k * sz x (bs j) ∈ Set.Ioc (ab p Λ.U.π) 1 := by
      obtain ⟨k, a, b⟩ := exists_mem_Ioc_zpow s0 Q
      rw [inv_zpow, ← one_div] at a b; rw [div_lt_iff₀' (by positivity)] at a; rw [le_div_iff₀' (by positivity)] at b
      exact ⟨k + 1, by rw [zpow_add_one₀ q0.ne']; nlinarith, b⟩
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg <;> simp only [zpow_neg, zpow_natCast] at hk
    · exact ⟨π ^ k, k, by rw [Pi.mulSingle_pow]; exact pow_mem (hn j).1 k, by simpa [π] using hk, by grw [min_le_left, mul_inv_le_iff₀ s0]; exact hk.1.le⟩
    · exact ⟨π⁻¹ ^ k, k, by rw [Pi.mulSingle_pow]; exact pow_mem (hn j).2 k, by simpa [π] using hk,
        (mul_le_of_le_one_left (by positivity) (q_lt Λ.U).le).trans (min_le_of_right_le ((inv_mul_le_one₀ (by positivity)).1 hk.2))⟩
  choose u k g red le using this
  replace g := (grows S).prod_mem (t := .univ) fun j _ => g j
  rw [← prod_mk_prod, Finset.univ_prod_mulSingle] at g
  refine h.mono ((g x hx).2 _ (h.mono (hM _ (g x hx).1 fun j => ?_) (le_max_left M 1))) ?_
  · have : (fun i => (u i).1 * bs j i) = (u j).1 • bs (K := K) j := funext fun i => by by_cases e : i = j <;> simp [bs, e]
    rw [sz_act, this, (isN sp).smul]; exact red j
  have e (j) : |Real.log (x (Hol.coord _ j 1))| = (sz x (bs j))⁻¹ := by rw [← abs_of_pos (pos j), sz, sg, xi_basisVector]; simp
  rw [decay, div_mul_eq_mul_div, inv_div, div_eq_inv_mul, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  dsimp only; gcongr with j
  have := pos j
  rw [e, inv_inv, ← mul_pow, pow_right_comm, inv_pow, inv_pow]; gcongr; exact le j

end Mod
end KoecherPrinciple₂
end ArtinSoluble.L.BerkovichSpaces
