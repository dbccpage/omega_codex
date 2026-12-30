import Gln.GaussianModel.AllRanks.Volume.SectionModule
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Module

noncomputable section
namespace FormsAsCovers.Powers.Vol
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Volume Grand.Variety Filter Topology
open Grand.Toric hiding Monomials
open GaussianFoundations (RankLattice rk)
open scoped Pointwise

variable {K F I E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {d : ℝ}

structure Filled (𝓜 : Monos E 𝓒) (d : ℝ) : Prop where
  fill {P : Val E → ℝ} : IsPolytope P → ∃ W, 𝓜.Fills W (points P) ∧ 𝓒.Bounded W ∧
    ∃ W', 𝓜.Fills W' (points (2 • P)) ∧ ∀ Λ > 0, 𝓒.tail W' (2 ^ d * Λ) = 𝓒.tail W Λ
  near {R : Val E → ℝ} : IsPolytope R → ∃ᶠ Z in 𝓒.small, ∃ n : ℕ, ∀ Q, 2 ^ n • Q ≤ R → 𝓜.Above Z (points Q)

variable [Serves K F] [GaussianFoundations.Unbounded (𝒰 : Filter I)] [Module ℚ E] {𝓜 : Monos E 𝓒}

theorem Filled.nat {e : ℕ} (h : Filled 𝓜 e) : 𝓜.Filled e := ⟨by simpa only [Real.rpow_natCast] using @h.fill, h.near⟩

theorem Filled.exists_nat (h : Filled 𝓜 d) (d0 : 0 ≤ d) {P₀ W₀} (p₀ : IsPolytope P₀) (f₀ : 𝓜.Fills W₀ (points P₀)) (big : 0 < 𝓒.tail W₀ 1) : ∃ e : ℕ, d = e := by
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
  refine Monomials.exists_nat (d := d) ⟨fun P => π (w P), act, rk_act, fun φ => act_eq φ _, fun {ι s P Q} p q c => ?_, fun {P} p => ?_,
    fun {P R ε} p r e => ?_, fun {ι _ X B P A} ne b p a l sum => ?_⟩ d0 p₀ ?_
  · refine (incl (b := s.sup (w ∘ Q)) ?_).trans (map_finset_sup π ..).le
    rw [Finset.sup_coe]
    exact (fw p).sub (.finsetSup fun i _ => fw (q i)) fun ψ m => by simpa using c ψ m
  · rw [vw p, vw (p.nsmul 2), ← ((mult _ (p.nsmul 2)).congr ((fill' p).sub (fill (p.nsmul 2)) le_rfl).le ((fill (p.nsmul 2)).sub (fill' p) le_rfl).le).dim]
    refine Counter.HasMult.dim fun Λ z => ?_
    obtain ⟨Λ, rfl⟩ := mul_left_surjective₀ (a := (2 : ℝ) ^ d) (by positivity) Λ
    replace z : 0 < Λ := pos_of_mul_pos_right z (by positivity)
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
  · have := (mult P₀ p₀).congr (f₀.sub (fill p₀) le_rfl).le ((fill p₀).sub f₀ le_rfl).le 1 one_pos
    exact (vw p₀).symm ▸ by linarith [min_le_left (v P₀) 1]

end FormsAsCovers.Powers.Vol
