import Gln.GaussianModel.AllRanks.Families.TopDegree.GenericCurve
import Gln.GaussianModel.AllRanks.Families.FilteredAlgebra
import Gln.GaussianModel.AllRanks.HodgeSign.UncountableScalars

noncomputable section

namespace Grand

open Finset Toric Filter Blocks
open Chow (of ch)

namespace ParametrisedFamilies

variable {k E R M : Type} [Field k] [AddCommGroup E] {𝒜 : ToricAlg E} [Algebra k 𝒜.A] [Ring R] [AddCommGroup M] [Module R M] [Module 𝒜.A M]
  [SMulCommClass 𝒜.A R M] [Module ℚ M] {Γ : (Val E → ℝ) → Submodule R M} {H : Val E → ℝ} {𝔤 : QuaternionForms.Gauge R} {d : ℕ} {Y : Numbers E d}
  {ι : Type} [Fintype ι] {L : ι → Val E → ℝ}

theorem exists_blocks (p : ∀ i, IsPolytope (L i)) : ∃ (V : Blocks) (u : V.ι ⊕ V.β → E) (e : ι ↪ V.β), ∀ i, system u (e i) = L i := by
  classical
  choose s n e using p
  refine ⟨⟨Σ i, s i, ι, fun i => {x | x.1 = i}, fun i => ⟨⟨i, _, (n i).choose_spec⟩, by simp⟩, by simp +contextual⟩,
    Sum.elim (·.2.1) fun i => (n i).choose, .refl _, fun i => funext fun G => ?_⟩
  simp only [system, bar, simplex, AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, subst_single, e]
  refine le_antisymm (sup'_le _ _ ?_) (sup'_le _ _ fun φ m => le_sup'_of_le _ (b := .inl ⟨i, φ, m⟩) (by simp [terms]) le_rfl)
  rintro (⟨j, φ⟩ | j) t <;> obtain rfl : j = i := by simpa [terms] using t
  exacts [le_sup' G φ.2, le_sup' G (n j).choose_spec]

variable [Module ℚ E] [Uncountable k] (h : Solves k 𝒜 𝔤 Γ Y)
include h

theorem Solves.curve (card : Fintype.card ι + 1 = d) (p : ∀ i, IsPolytope (L i)) (hH : IsPolytope H) (pos : 0 < Y.num (of H * ∏ i, of (L i)))
    {ζ} (m : ζ ∈ Submodule.span ℝ (.range of)) (z : Y.num (ζ * ∏ i, of (L i)) = 0) : ζ * ∏ i, of (L i) ∈ 𝒜.null := by
  classical
  have sum : IsPolytope (∑ i, L i) := .sum fun i _ => p i
  obtain ⟨Δ, q, big⟩ : ∃ Δ, IsPolytope (Δ - ∑ i, L i) ∧ max 0 (-Y.num (∏ i, (1 - ch (-L i)))) < Y.num (of Δ * ∏ i, of (L i)) := by
    obtain ⟨n, l⟩ := exists_lt_nsmul pos (max 0 (-Y.num (∏ i, (1 - ch (-L i)))) - Y.num (of (∑ i, L i) * ∏ i, of (L i)))
    refine ⟨n • H + ∑ i, L i, by rw [add_sub_cancel_right]; exact hH.nsmul n, ?_⟩
    rwa [Chow.of_add (hH.nsmul n).toric sum.toric, Chow.of_nsmul hH.toric, add_mul, smul_mul_assoc, map_add, map_nsmul, ← sub_lt_iff_lt_add]
  have r : IsPolytope Δ := by simpa using q.add sum
  rw [max_lt_iff] at big
  refine ToricAlg.mul_prod_mem_null p (Y.num ∘ₗ .mulRight ℝ (∏ i, of (L i))) r big.1 r.toric (fun S s => ?_) m z
  obtain ⟨V, u, e, sys⟩ := exists_blocks (L := Sum.elim L fun x : S × Option Bool => x.2.elim (x.1.1 + Δ) fun _ => x.1.1) <| by
    rintro (i | ⟨P, _ | _⟩); exacts [p i, (s _ P.2).add r, s _ P.2]
  let J := univ.map (Function.Embedding.inl.trans e)
  have rest (P : S) : IsPolytope (∑ P ∈ S, P - P.1) := by
    rw [← sum_erase_eq_sub (f := (·)) P.2]; exact .sum fun P m => s P (mem_of_mem_erase m)
  have key (P Q : S) (le : Y.num (of P.1 * ∏ i, of (L i)) ≤ Y.num (of Q.1 * ∏ i, of (L i))) :=
    h.eventually_divides (J := J) (H := Δ + ∑ P ∈ S, P) (P := P.1) (Q := Q.1 + Δ) (by simpa [J]) (by simp [J]) (by simp [J]) (by simp [J])
      (sys (.inr (P, some true))) (sys (.inr (P, some false))) (sys (.inr (Q, none))) (by simpa [J, sys, add_sub_assoc] using (s _ Q.2).add q)
      (add_sub_assoc Δ .. ▸ r.add (rest P)) (by convert rest Q using 1; abel) (by
        simp only [J, Finset.prod_map, Function.Embedding.trans_apply, sys, Function.Embedding.inl_apply, Sum.elim_inl]
        rw [Chow.of_add (s _ Q.2).toric r.toric, add_mul, map_add]; linarith [big.2])
  obtain ⟨l, all⟩ := (eventually_all.2 fun P => eventually_all.2 fun Q => eventually_imp_distrib_left.2 (key P Q)).exists
  refine ⟨fun i => member 𝒜 u l (e (.inl i)), fun i => (show _ = L i from sys (.inl i)) ▸ h.member_mem, fun P a Q b le => ?_⟩
  convert all ⟨P, a⟩ ⟨Q, b⟩ le
  ext; simp [J, sys]

theorem Solves.top (hH : IsPolytope H) (pos : 0 < Y.num (of H ^ d)) {z} (m : z ∈ Sign.degree E d) (zero : Y.num z = 0) : z ∈ 𝒜.null := by
  let W := 𝒜.null.restrictScalars ℝ ⊓ Y.num.ker ⊔ ℝ ∙ of H ^ d
  have key (T : Finset (Fin d)) : ∀ D : Fin d → Val E → ℝ, (∀ i, IsPolytope (D i) ∧ H ≤ D i) → (∀ i ∉ T, D i = H) → ∏ i, of (D i) ∈ W := by
    induction T using Finset.induction with
    | empty => exact fun D _ e => Submodule.mem_sup_right (by simp [e])
    | insert j T _ ih =>
      intro D p e
      have split (P) : ∏ i, of (Function.update D j P i) = of P * ∏ i : {i // i ≠ j}, of (D i) := by
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, Function.update_self, prod_congr rfl fun i _ => by rw [Function.update_of_ne i.2]]
      have q (i) : IsPolytope (Function.update D j H i) ∧ H ≤ Function.update D j H i := by by_cases c : i = j <;> simp [c, p, hH]
      have w := ih _ q fun i n => by by_cases c : i = j <;> simp [c, e, n]
      have l := Y.prod_mono (s := univ) (fun _ _ => hH) (fun i _ => (q i).1) fun i _ => (q i).2
      rw [split] at w l
      replace l := pos.trans_le (Fin.prod_const d (of H) ▸ l)
      rw [← Function.update_eq_self j D, split]
      set C := ∏ i : {i // i ≠ j}, of (D i)
      let c := Y.num (of (D j) * C) / Y.num (of H * C)
      have z : Y.num ((of (D j) - c • of H) * C) = 0 := by rw [sub_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ l.ne', sub_self]
      rw [← W.sub_mem_iff_left (W.smul_mem c w), ← smul_mul_assoc, ← sub_mul]
      exact Submodule.mem_sup_left ⟨h.curve (by have := j.2; simp; omega) (fun i => (p _).1) hH l
        (sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) z, z⟩
  have : z ∈ W := by
    let B := Submodule.span ℝ (of '' {P | IsPolytope P ∧ H ≤ P})
    have poly {P} (p : IsPolytope P) : of P ∈ B := p.nonempty.elim fun φ le => by
      have : of (H + fun G => P G - G φ) - of H ∈ B := sub_mem (Submodule.subset_span ⟨_, ⟨by fun_prop, fun G => by simpa using le G⟩, rfl⟩)
        (Submodule.subset_span ⟨H, ⟨hH, le_rfl⟩, rfl⟩)
      rwa [Chow.of_add hH.toric (p.sub_unit φ).toric, Chow.of_sub_unit p.toric, add_sub_cancel_left] at this
    have all (D) : of D ∈ B := by
      by_cases t : IsToric D
      · obtain ⟨P, Q, p, q, rfl⟩ := t; exact Chow.of_sub p.toric q.toric ▸ sub_mem (poly p) (poly q)
      · simp [Chow.of_eq_zero_of_not_isToric t]
    suffices Sign.degree E d ≤ B ^ d ∧ B ^ d ≤ W from this.2 (this.1 m)
    refine ⟨Submodule.span_le.2 ?_, (Submodule.span_pow _ d).le.trans (Submodule.span_le.2 fun x m => ?_)⟩
    · rintro _ ⟨D, rfl⟩; exact Submodule.pow_subset_pow B (Set.mem_pow.2 ⟨fun i => ⟨_, all (D i)⟩, List.prod_ofFn⟩)
    · obtain ⟨f, rfl⟩ := Set.mem_pow.1 m
      choose D p e using fun i => (f i).2
      simpa [e, List.prod_ofFn] using key univ D p
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 this
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain rfl : c = 0 := by simpa [LinearMap.mem_ker.1 hx.2, pos.ne'] using zero
  simpa using hx.1

end ParametrisedFamilies

namespace Variety

open GaussianFoundations.Laurent QuaternionForms

variable {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d)

theorem top_mem_null {z} (m : z ∈ Sign.degree E d) (zero : X.numbers.num z = 0) : z ∈ X.alg.null := by
  let _ : Module ℚ X.Amb := .compHom _ (algebraMap ℚ X.Lim)
  have rat (q : ℚ) (ξ : X.Amb) : algebraMap ℚ X.Lim q • ξ = q • ξ := rfl
  refine ParametrisedFamilies.Solves.top (k := Scalars) (𝒜 := X.alg) (𝔤 := Rk) (Γ := X.Γ) ⟨⟨X.scalar_mem, fun a x l => X.Γ_mono l (a _ _ x), X.exact_Γ⟩,
    ⟨X.scalar_mem, fun a b l => X.𝒜_mono l (X.mul_mem a b), X.exact_alg⟩, X.counts_Γ,
    ⟨fun n => (n : ℝ)⁻¹ • X.H, fun n => by simpa using X.polytope.ratCast_smul (q := (n : ℚ)⁻¹) (by positivity), fun ι _ g D Q z a m => ?_⟩,
    fun g p _ ξ m e n => ?_⟩ X.polytope ((div_pos_iff_of_pos_right (by positivity)).1 (X.vol_eq X.polytope ▸ X.vol_pos)) m zero
  · refine (X.exists_solution (g := fun _ : Unit => g) (a := fun _ => a) (D := (Q - D ·)) (.of_forall fun n ξ h => ?_)).imp fun _ => .imp_right (· ())
    have s : Saturated (ParametrisedFamilies.reach (𝒜 := X.alg) X.Γ g D (Q + (n : ℝ)⁻¹ • X.H)) := by
      simpa only [sup_bot_eq] using! X.saturated_bot.sup_of_field (Submodule.fg_iSup _ fun i => (X.fg_Γ _).map _)
    obtain ⟨v, e⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := univ) _ _).1 (by simpa only [mem_univ, iSup_pos] using! s (z n) (m _ _ h))
    choose η hη f using fun i => (v i).2
    exact ⟨η, fun j => sub_add_eq_add_sub Q .. ▸ hη j, fun _ => (sum_congr rfl fun i _ => f i).trans e⟩
  · simpa only [Algebra.smul_def] using! X.exists_isUnit (g := fun i j => algebraMap ℚ _ (g i j)) (p := fun j => algebraMap ℚ _ (p j))
      (fun _ _ => Algebra.commutes _) (fun _ => Algebra.commutes _) m e n

end Variety

end Grand
