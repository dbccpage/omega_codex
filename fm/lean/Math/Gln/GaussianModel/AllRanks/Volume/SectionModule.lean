import Gln.GaussianModel.AllRanks.Volume.SystemIntersection
import Gln.GaussianModel.AllRanks.Volume.ExponentSpace
import Gln.GaussianModel.AllRanks.Toric.Simplex

noncomputable section

namespace Grand.Volume

open GaussianFoundations.Laurent QuaternionForms Variety Filter Topology Toric
open GaussianFoundations (RankLattice rk)
open scoped Pointwise

theorem exists_rankLattice {β : Type} [SemilatticeSup β] [OrderBot β] {r : β → ℝ} (mono : Monotone r) (zero : r ⊥ = 0)
    (sub : ∀ a b c, r (a ⊔ b ⊔ c) + r c ≤ r (a ⊔ c) + r (b ⊔ c)) (meet : ∀ a b, ∃ c, r (c ⊔ a) ≤ r a ∧ r (c ⊔ b) ≤ r b ∧ r a + r b ≤ r (a ⊔ b) + r c) :
    ∃ (α : Type) (_ : Lattice α) (_ : OrderBot α) (_ : RankLattice α) (π : SupBotHom β α), Function.Surjective π ∧ ∀ a, rk (π a) = r a := by
  have sub {a b u v} (h : u ≤ a ⊔ b) (k : v ≤ a) (l : v ≤ b) : r u + r v ≤ r a + r b := by
    grw [mono h]; simpa [k, l, k.trans le_sup_left] using sub a b v
  let f a := {x | r (x ⊔ a) ≤ r a}
  let π : β → Set.range f := Set.rangeFactorization f
  have onto : Function.Surjective π := Set.rangeFactorization_surjective
  have le {a b} : π a ≤ π b ↔ r (a ⊔ b) ≤ r b := ⟨fun h => h (show r _ ≤ _ by simp), fun h x (k : r _ ≤ _) => show r _ ≤ _ by
    linarith [sub (a := x ⊔ a) (b := a ⊔ b) (u := x ⊔ b) (by order) le_sup_right le_sup_left]⟩
  have strict {a b} (h : π a ≤ π b) : r a ≤ r b := (mono le_sup_left).trans (le.1 h)
  choose σ s using id onto
  choose m left right big using meet
  have e a : r (σ (π a)) = r a := (strict (s _).le).antisymm (strict (s _).ge)
  have lub a b : IsLUB {π a, π b} (π (a ⊔ b)) := ⟨by simp [le], onto.forall.2 fun c h => le.2 <| by
    linarith [le.1 (h (.inl rfl)), le.1 (h (.inr rfl)), sub (a := a ⊔ c) (b := b ⊔ c) (u := a ⊔ b ⊔ c) (by order) le_sup_right le_sup_right]⟩
  have glb a b : IsGLB {π a, π b} (π (m a b)) := ⟨by simp [le, left, right], onto.forall.2 fun c h => le.2 <| by
    have u := le.1 (@(lub c (m a b)).2 (π a) (by simpa using ⟨h (.inl rfl), le.2 (left a b)⟩))
    have v := le.1 (@(lub c (m a b)).2 (π b) (by simpa using ⟨h (.inr rfl), le.2 (right a b)⟩))
    linarith [big a b, sub (a := c ⊔ m a b ⊔ a) (b := c ⊔ m a b ⊔ b) (u := a ⊔ b) (by order) le_sup_left le_sup_left]⟩
  let L : Lattice (Set.range f) := .ofIsLUBofIsGLB (fun x y => π (σ x ⊔ σ y)) (fun x y => π (m (σ x) (σ y)))
    (fun x y => by simpa only [s] using lub (σ x) (σ y)) fun x y => by simpa only [s] using glb (σ x) (σ y)
  let B : OrderBot (Set.range f) := { bot := π ⊥, bot_le := onto.forall.2 (by simp [le]) }
  have sup a b : π a ⊔ π b = π (a ⊔ b) := isLUB_pair.unique (lub a b)
  refine ⟨_, L, B, ⟨fun x => r (σ x), (e ⊥).trans zero, onto.forall₂.2 fun a b => ?_, onto.forall₂.2 fun a b h => ?_⟩, ⟨⟨π, fun a b => (sup a b).symm⟩, rfl⟩, onto, e⟩
  · rw [sup, isGLB_pair.unique (glb a b), e, e, e, e]
    linarith [big a b, left a b, right a b, sub (a := m a b ⊔ a) (b := m a b ⊔ b) (u := a ⊔ b) (by order) le_sup_left le_sup_left]
  · simp only [e]; exact lt_of_not_ge fun k => h.not_ge (le.2 (sup_comm a b ▸ (le.1 h.le).trans k))

variable {K F I E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {d : ℕ} {P : Val E → ℝ}

def vol (Y : Numbers E d) (P : Val E → ℝ) : ℝ := Y.num (Chow.of P ^ d) / d.factorial

structure Monos.Filled (𝓜 : Monos E 𝓒) (d : ℕ) : Prop where
  fill {P : Val E → ℝ} : IsPolytope P → ∃ W, 𝓜.Fills W (points P) ∧ 𝓒.Bounded W ∧
    ∃ W', 𝓜.Fills W' (points (2 • P)) ∧ ∀ Λ > 0, 𝓒.tail W' (2 ^ d * Λ) = 𝓒.tail W Λ
  near {R : Val E → ℝ} : IsPolytope R → ∃ᶠ Z in 𝓒.small, ∃ n : ℕ, ∀ Q, 2 ^ n • Q ≤ R → 𝓜.Above Z (points Q)

variable [Serves K F] [GaussianFoundations.Unbounded (𝒰 : Filter I)] [Module ℚ E] {𝓜 : Monos E 𝓒}

theorem Counter.tail_le_norm {M : I → Finset F} {q : I → F} {ρ Λ : ℝ} (p : 0 < Λ) (t : Tendsto (‖q ·‖) 𝒰 (𝓝 ρ)) (h : ∀ n, ∀ s ∈ M n, q n ∣ s) : 𝓒.tail M Λ ≤ ρ := by
  simpa [𝓒.tail_bot p] using 𝓒.tail_le_add p t (M := M) (N := ⊥) (.of_forall fun n => le_sup_of_le_right (finsetSpan_le.2 (h n)))

theorem Monos.Filled.exists_numbers (h : 𝓜.Filled d) : ∃ Y : Numbers E d, ∀ P W, IsPolytope P → 𝓜.Fills W (points P) → 𝓒.HasMult W (vol Y P) := by
  choose! W fill bounded W' fill' double using fun P => @h.fill P
  replace fill {P} := fill P
  replace fill' {P} := fill' P
  choose! v mult using fun P p => Counter.exists_hasMult (@bounded P p) fun g => (((fill p).copy g).sub (fill p) le_rfl).le
  let tame M := ∃ P, IsPolytope P ∧ 𝓒.Sub M (W P)
  have sup ⦃M N⦄ : tame M → tame N → tame (M ⊔ N) := fun ⟨P, p, a⟩ ⟨Q, q, b⟩ => ⟨_, p.sup q,
    (a.trans ((fill p).sub (fill (p.sup q)) (points_mono le_sup_left))).sup (b.trans ((fill q).sub (fill (p.sup q)) (points_mono le_sup_right)))⟩
  let := Subtype.semilatticeSup sup
  let := Subtype.orderBot (p := tame) ⟨0, .zero, .of_le bot_le⟩
  have mono {M} {N : Subtype tame} (l : 𝓒.StableHullLe M N) : 𝓒.dim M ≤ 𝓒.dim N := by
    obtain ⟨P, p, s⟩ := N.2
    have := (mult P p).nonneg
    grw [(mult P p).dim_eq s.le (lt_add_one _), (mult P p).dim_eq (l.trans s.le) (lt_add_one _), l.tail_le (by positivity)]
  have meet (a b : Subtype tame) : ∃ c : Subtype tame, 𝓒.Sub c a ∧ 𝓒.Sub c b ∧ 𝓒.dim a + 𝓒.dim b ≤ 𝓒.dim (a ⊔ b).1 + 𝓒.dim c :=
    have ⟨P, p, s⟩ := sup a.2 b.2
    have ⟨Y, y⟩ := (mult P p).exists_meet (bounded P p) (.trans (.of_le le_sup_left) s.le) (.trans (.of_le le_sup_right) s.le)
    ⟨⟨Y, P, p, y.1.trans (.trans (.of_le le_sup_left) s)⟩, y⟩
  obtain ⟨α, _, _, _, π, onto, rank⟩ := exists_rankLattice (r := fun a : Subtype tame => 𝓒.dim a) (fun _ _ l => mono (.of_le l))
    (Counter.dim_eq fun _ p => mul_eq_zero_of_right _ (𝓒.tail_bot p)) (fun a b c => by
      obtain ⟨P, p, s⟩ := sup (sup a.2 b.2) c.2
      have z := (mult P p).nonneg.trans_lt (lt_add_one _)
      have e x (l : x ≤ a ⊔ b ⊔ c) := (mult P p).dim_eq (M := x) (.trans (.of_le l) s.le) (lt_add_one _)
      rw [e _ le_rfl, e c (by order), e (a ⊔ c) (by order), e (b ⊔ c) (by order), ← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (𝓒.tail_submodular z (sup_sup_distrib_right ..).le (le_inf le_sup_right le_sup_right)) z.le)
    fun a b => (meet a b).imp fun c h => ⟨mono (h.1.sup (.refl _)).le, mono (h.2.1.sup (.refl _)).le, h.2.2⟩
  have le {a b} : π a ≤ π b ↔ 𝓒.dim (a.1 ⊔ b.1) ≤ 𝓒.dim b := by
    rw [← GaussianFoundations.excess_eq_zero₂, ← (GaussianFoundations.exc_nonneg ..).ge_iff_eq', GaussianFoundations.exc, ← SupHomClass.map_sup, rank, rank, sub_nonpos]; rfl
  have incl {a b : Subtype tame} (l : 𝓒.Sub a b) : π a ≤ π b := le.2 (mono (l.sup (.refl _)).le)
  choose! w same using fun P (p : IsPolytope P) => (⟨⟨W P, P, p, .refl _⟩, rfl⟩ : ∃ w : Subtype tame, w.1 = W P)
  have fw {P} (p : IsPolytope P) : 𝓜.Fills (w P) (points P) := (same P p).symm ▸ fill p
  have vw {P} (p : IsPolytope P) : rk (π (w P)) = v P := by rw [rank, same P p, (mult P p).dim]
  have act φ : ∃ e : α ≃o α, (∀ X, rk (e X) = rk X) ∧ ∀ P, IsPolytope P → e (π (w P)) = π (w (P + lin φ)) := by
    have move {φ a P} (u : 𝓜.Mono φ a) (p : IsPolytope P) : 𝓜.Fills (single a * W P) (points (P + lin φ)) := by
      rw [add_comm, points_add (by simp) p, points_lin]; exact (fill p).mono_mul u
    obtain ⟨a, u⟩ := 𝓜.exists_mono φ
    obtain ⟨b, i, e, e'⟩ := 𝓜.inv u
    let f {φ a b} (u : 𝓜.Mono φ a) (e : b * a = 1) (x : Subtype tame) : Subtype tame := ⟨single a * x, let ⟨P, p, s⟩ := x.2
      ⟨_, p.add (isPolytope_lin φ), (s.unit_mul e).trans ((move u p).sub (fill (by fun_prop)) le_rfl)⟩⟩
    have keep M : 𝓒.dim (single a * M) = 𝓒.dim M := Counter.dim_congr fun Λ p =>
      (𝓒.tail_single_mul p a M).antisymm (by grw [← 𝓒.tail_single_mul p b (_ * M), ← mul_assoc, ← map_mul, e']; simp)
    have iff x y : π (f u e' x) ≤ π (f u e' y) ↔ π x ≤ π y := by simp only [le, f, ← mul_sup', keep]
    choose σ s using id onto
    have eq x : π (f u e' (σ (π x))) = π (f u e' x) := by simp only [le_antisymm_iff, iff, s, le_rfl, and_self]
    refine ⟨.ofSurjective (.ofMapLEIff (fun X => π (f u e' (σ X))) (by simp [iff, s])) (onto.forall.2 fun x => ⟨π (f i e x), (eq _).trans ?_⟩),
      onto.forall.2 fun x => (congrArg rk (eq x)).trans (by rw [rank, rank]; exact keep _), fun P p => (eq _).trans ?_⟩
    · congr; ext1; change single a * (single b * x.1) = _; rw [← mul_assoc, ← map_mul, e]; simp
    · have a : 𝓜.Fills (single a * (w P).1) _ := (same P p).symm ▸ move u p
      exact (incl (a.sub (fw (by fun_prop)) le_rfl)).antisymm (incl ((fw (by fun_prop)).sub a le_rfl))
  choose act rk_act act_eq using act
  refine (Monomials.exists_numbers (d := d) ⟨fun P => π (w P), act, rk_act, fun φ => act_eq φ _, fun {ι s P Q} p q c => ?_, fun {P} p => ?_,
    fun {P R ε} p r e => ?_, fun {ι _ X B P A} ne b p a l sum => ?_⟩).imp fun Y y P V p f => ?_
  · refine (incl (b := s.sup (w ∘ Q)) ?_).trans (map_finset_sup π ..).le
    rw [Finset.sup_coe]
    exact (fw p).sub (.finsetSup fun i _ => fw (q i)) fun ψ m => by simpa using c ψ m
  · rw [vw p, vw (p.nsmul 2), ← ((mult _ (p.nsmul 2)).congr ((fill' p).sub (fill (p.nsmul 2)) le_rfl).le ((fill (p.nsmul 2)).sub (fill' p) le_rfl).le).dim]
    refine Counter.HasMult.dim fun Λ z => ?_
    obtain ⟨Λ, rfl⟩ := mul_left_surjective₀ (a := (2 : ℝ) ^ d) (by positivity) Λ
    replace z : 0 < Λ := by simpa using z
    rw [double P p Λ z, mul_assoc, mult P p Λ z, mul_min_of_nonneg _ _ (by positivity)]
  · have z : 0 < v P + ε + 1 := by linarith [(mult P p).nonneg]
    obtain ⟨Z, ⟨n, a⟩, s⟩ := ((h.near r).and_eventually ((𝓒.tendsto_small.1 tendsto_id).2 (W P) _ z _ (div_pos e z))).exists
    obtain ⟨g, c⟩ := Volume.exists_separatedFamilies_smul Z (W P)
    refine ⟨n, fun Q q l => ?_⟩
    have := mul_le_mul_of_nonneg_left ((((fill (p.add q)).1.sub (points_add p q ▸ (fill p).2.mul ((a Q l).copy g) c.symm)).le.tail_le z).trans (s g c.symm)) z.le
    rw [mul_add, mult _ (p.add q) _ z, mult P p _ z, mul_div_cancel₀ _ z.ne'] at this
    rw [vw p, vw (p.add q)]; grind
  · obtain ⟨y, big, sub⟩ : ∃ y, X ≤ π y ∧ ∀ i ∈ Finset.univ, 𝓒.Sub y (w (P i)) := by
      induction (Finset.univ : Finset ι) using Finset.cons_induction with
      | empty => exact (onto X).imp fun _ e => ⟨e.ge, by simp⟩
      | cons i s _ ih =>
        obtain ⟨y, big, sub⟩ := ih
        obtain ⟨c, u, v, r⟩ := meet y (w (P i))
        simp only [← rank, SupHomClass.map_sup, ← GaussianFoundations.rk_sup_add_inf (π y), add_le_add_iff_left] at r
        exact ⟨c, (le_inf big (l i)).trans (GaussianFoundations.eq_of_le_of_rk_le (le_inf (incl u) (incl v)) r).ge, (Finset.forall_mem_cons ..).2 ⟨v, fun j m => u.trans (sub j m)⟩⟩
    choose q mem dvd using fun n => exists_sample (K := K) (y.1 n).finite_toSet
    obtain ⟨ρ, z, t⟩ := exists_tendsto_norm 𝒰 q
    replace z : 0 < ρ := z.lt_of_ne' fun e => ne (le_bot_iff.1 (big.trans (GaussianFoundations.rk_eq_zero.1 ((rank y).trans <| Counter.dim_eq fun _ p =>
      mul_eq_zero_of_right _ ((e ▸ Counter.tail_le_norm p t dvd).antisymm (𝓒.tail_nonneg p _)))).le))
    obtain ⟨N, e, f⟩ : ∃ N, π N = (Finset.univ.sup fun i => π (w (A i))) ∧ N.1 = Finset.univ.sup fun i => (w (A i)).1 := ⟨_, map_finset_sup π .., Finset.sup_coe ..⟩
    obtain ⟨g, c⟩ := Volume.exists_separatedFamilies_smul (single q) N.1
    have s : 𝓒.Sub (g • single q * N.1) (W B) := by
      rw [f, Finset.apply_sup_eq_sup_comp (g • single q * ·) (mul_sup' _) (by ext1; simp)]
      refine .finsetSup fun i m => (((((fw (p i)).1.of_sub (.trans (.of_span (.of_forall fun n => finsetSpan_le.2 (by simpa using mem n))) (sub i m))).copy g).mul (fw (a i)).1
        (c.symm.mono (f ▸ Finset.le_sup (f := fun i => (w (A i)).1) m)).symm).mono ?_).sub (fill b).2
      rw [← points_add (p i) (a i)]; exact points_mono (sum i)
    rw [← e, rank, vw b]
    rw [copy_single] at c s
    replace t : Tendsto (‖(g • q) ·‖) 𝒰 (𝓝 ρ) := by simpa
    refine le_of_forall_gt_imp_ge_of_dense fun Λ u => le_of_mul_le_mul_left ?_ z
    obtain ⟨R, r, n⟩ := N.2
    obtain ⟨T, big⟩ := exists_gt (max (v R) (v B))
    rw [max_lt_iff] at big
    have p := (mult B b).nonneg.trans_lt u
    have p' := (mult B b).nonneg.trans_lt big.2
    grw [(mult R r).dim_eq n.le big.1, mul_left_comm, 𝓒.le_tail_mul p' t c, ← (mult B b).dim_eq s.le big.2, (mult B b).dim_eq s.le u,
      Counter.tail_le_norm p t (by simp [Finset.mem_mul]), mul_comm]
  · rw [vol, y P p]
    exact vw p ▸ (mult P p).congr (f.sub (fill p) le_rfl).le ((fill p).sub f le_rfl).le

end Grand.Volume
