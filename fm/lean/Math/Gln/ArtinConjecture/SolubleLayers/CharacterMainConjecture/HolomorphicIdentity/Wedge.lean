import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local.LinearAlgebra
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Defs
noncomputable section
namespace ArtinSoluble.C.Mix.Loc
open Matrix Function
section
variable {R G ι X T : Type} [Field R] [CharZero R] [Group G] [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq X] {b : ι → X} {D : X → Subgroup G}
  {null : ι → Set (G →₀ R)} {Δ : (ι → G) → R} {c d : ι → G →₀ R}

theorem Good.app_congr (g : Good b D null Δ) (s : Supp b D c) (s' : Supp b D d) (n : ∀ i, c i - d i ∈ null i) : Gal.app Δ c = Gal.app Δ d := by
  obtain ⟨f, e, -⟩ := Gal.exists_multilinear Δ
  rw [e, ← sub_add_cancel c d, f.map_add_univ, Fintype.sum_eq_single ∅ fun J ne => ?_, Finset.piecewise_empty]
  obtain ⟨i, m⟩ := Finset.nonempty_of_ne_empty ne
  exact e ▸ g.app_null (fun j => by unfold Finset.piecewise; split_ifs; exacts [sub_mem (s j) (s' j), s' j]) i (by simpa [m] using n i)

theorem Good.wedge (g : Good b D null Δ) (zero : ∀ i, 0 ∈ null i) (s : Supp b D c) (v : X) (e : T → G →₀ R) (he : ∀ t, e t ∈ Finsupp.supported R R (D v : Set G)) :
    ∃ F : ({i // b i = v} → T) → R, ∀ d (A : {i // b i = v} → T → R), Supp b D d → (∀ i, b i ≠ v → d i = c i) → (∀ i : {i // b i = v}, d i - ∑ t, A i t • e t ∈ null i) →
      Gal.app Δ d = ∑ t, (of fun i j => A i (t j)).det * F t := by
  obtain ⟨f, hf, -⟩ := Gal.exists_multilinear Δ
  obtain ⟨m, hm⟩ : ∃ m : MultilinearMap R (fun _ : {i // b i = v} => G →₀ R) R, ∀ x, m x = Gal.app Δ fun i => if h : b i = v then x ⟨i, h⟩ else c i :=
    ⟨f.domDomRestrict (b · = v) (c ·), fun _ => hf ▸ rfl⟩
  refine ⟨fun t => m (e ∘ t) / Fintype.card (Equiv.Perm {i // b i = v}), fun d A s' off n => ?_⟩
  have su (A : {i // b i = v} → T → R) : Supp b D fun i => if h : b i = v then ∑ t, A ⟨i, h⟩ t • e t else c i := fun i => by
    dsimp only; split_ifs with h
    exacts [sum_mem fun t _ => Submodule.smul_mem _ _ (h ▸ he t), s i]
  have perm (σ : Equiv.Perm {i // b i = v}) : (σ.sign : ℤ) * m (fun i => ∑ t, A (σ i) t • e t) = Gal.app Δ d := by
    induction σ using Equiv.Perm.swap_induction_on' with
    | one => rw [g.app_congr s' (su A) fun i => by split_ifs with h; exacts [n ⟨i, h⟩, sub_eq_zero.2 (off i h) ▸ zero i], hm]; simp
    | mul_swap σ i j ne ih =>
      rw [← ih, hm, hm, eq_neg_of_add_eq_zero_right (g.app_swap (su fun i => A (σ i)) (Subtype.val_injective.ne ne) (i.2.trans j.2.symm))]
      simp only [map_mul, Equiv.Perm.sign_swap ne, mul_neg, mul_one, Units.val_neg, Int.cast_neg, neg_mul]
      congr 3; funext l
      by_cases h : b l = v
      · obtain ⟨l, rfl⟩ : ∃ k : {i // b i = v}, k = l := ⟨⟨l, h⟩, rfl⟩
        rw [Function.comp_apply, Subtype.val_injective.swap_apply, dif_pos h, dif_pos (Equiv.swap i j l).2]; rfl
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (x := l) (fun e => h (e ▸ i.2)) fun e => h (e ▸ j.2), dif_neg h, dif_neg h]
  simp only [m.map_sum, m.map_smul_univ, Finset.mul_sum, smul_eq_mul] at perm
  simp only [mul_div, ← Finset.sum_div]
  simp only [det_apply', Finset.sum_mul, mul_assoc, of_apply, comp_def]
  rw [Finset.sum_comm]; simp [perm]
end

variable {R κ I J m : Type} [CommRing R] [Field κ] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype m] [DecidableEq m]

theorem exists_complete {V : I → I ⊕ Option J → κ} (h : LinearIndependent κ V) {r} (z : ∀ i, V i ⬝ᵥ r = 0) :
    ∃ w, (of (Sum.elim V w)).det ≠ 0 ∧ (r ≠ 0 → w none ⬝ᵥ r ≠ 0) := by
  obtain ⟨N, c⟩ := (Submodule.span κ (.range V)).exists_isCompl
  have d := Submodule.finrank_add_eq_of_isCompl c
  rw [finrank_span_eq_card h, Module.finrank_pi, Fintype.card_sum, add_right_inj] at d
  have b := (Module.finBasisOfFinrankEq κ N d).reindex (Fintype.equivFin _).symm
  have ne (b : Module.Basis (Option J) κ N) : (of (Sum.elim V (N.subtype ∘ b))).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (h.sum_type (b.linearIndependent.map' _ N.ker_subtype)
      (c.disjoint.mono_right (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).2)))))).ne_zero
  by_cases! k : ∀ j, (b j).1 ⬝ᵥ r = 0
  · exact ⟨_, ne b, fun n _ => n (eq_zero_of_mulVec_eq_zero (ne b) (funext (Sum.rec z k)))⟩
  obtain ⟨j, k⟩ := k
  exact ⟨_, ne (b.reindex (.swap none j)), fun _ => by simpa⟩

theorem adj_dot (P : Matrix m m R) (i j) : P.adjugateᵀ j ⬝ᵥ P i = if i = j then P.det else 0 :=
  (dotProduct_comm ..).trans (congr($P.mul_adjugate i j).trans (by simp [one_apply]))

theorem det_adj {P N : Matrix (I ⊕ Option J) (I ⊕ Option J) R} (a : ∀ i, N (.inl i) = P (.inl i)) (b : N (.inr none) = P (.inr none)) :
    P.det ^ (Fintype.card I + 1) * (of fun i j : J => P.adjugateᵀ (.inr i) ⬝ᵥ N (.inr j)).det = P.adjugate.det * N.det := by
  obtain ⟨e, he⟩ : ∃ e : Option I ⊕ J ≃ I ⊕ Option J, ⇑e = Sum.elim (Option.elim' (.inr none) .inl) (.inr ∘ some) :=
    ⟨.ofBijective (Sum.elim (Option.elim' (.inr none) .inl) (.inr ∘ some)) (by simp [Bijective, Injective, Surjective, Option.forall, Option.exists]), rfl⟩
  have : (P.adjugateᵀ * Nᵀ).submatrix e e = fromBlocks (diagonal fun _ => P.det) (of fun i j => P.adjugateᵀ (e (.inl i)) ⬝ᵥ N (e (.inr j))) 0
      (of fun i j : J => P.adjugateᵀ (.inr i) ⬝ᵥ N (.inr j)) := by
    ext i j
    change P.adjugateᵀ (e i) ⬝ᵥ N (e j) = _
    rcases i with (_ | i) | i <;> rcases j with (_ | j) | j <;> simp [he, a, b, adj_dot, diagonal_apply, eq_comm (a := (_ : I))]
  simpa using (congrArg det this).symm

theorem det_rescale {b r : Option I ⊕ Option J → R} {c : I → _} {h : J → _} {x y : R}
    (H : ∀ k, x * (of (Sum.elim (Option.elim' b c) (Option.elim' (Pi.single k 1) h))).det = y * r k) (s t : I → R) (w) :
    x * (of (Sum.elim (Option.elim' b fun i => s i • c i + t i • b) (Option.elim' w h))).det = (∏ i, s i) * (y * w ⬝ᵥ r) := by
  obtain ⟨f, hf⟩ : ∃ f : _ →ₗ[R] R, ∀ w, (of (Sum.elim (Option.elim' b c) (Option.elim' w h))).det = f w :=
    ⟨detRowAlternating.toMultilinearMap.toLinearMap (Sum.elim (Option.elim' b c) (Option.elim' 0 h)) (.inr none),
      fun w => congrArg det (funext (by rintro (i | _ | i) <;> simp <;> rfl))⟩
  simp only [hf] at H
  have : y * w ⬝ᵥ r = x * f w := by
    conv_rhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, Finset.mul_sum, mul_left_comm _ (w _), H]
  rw [this, mul_left_comm, ← hf, show ∏ i, s i = ∏ i, Sum.elim (Option.elim' 1 s) (1 : Option J → R) i by simp, ← det_mul_column]
  exact congrArg _ (det_eq_of_forall_row_eq_smul_add_const (Sum.elim (Option.elim' 0 t) 0) (.inl none) rfl (by rintro ((_ | i) | i) j <;> simp))

open scoped SpreadingBranches in
theorem exists_transcendental (p : ℕ) [hp : Fact p.Prime] : ∃ t : 𝕌 p, Transcendental (PadicHodge.Qp p) t := by
  by_contra! h
  have : Algebra.IsAlgebraic (PadicHodge.Qp p) (𝕌 p) := ⟨fun t => not_not.1 (h t)⟩
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℂ_[p]
  choose a e using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq c m.succ_pos
  replace e (m) : ‖a m‖ ^ (m + 1) = ‖c‖ := by rw [← norm_pow, e]
  have lt (m : ℕ) : 1 < ‖a m‖ := (one_lt_pow_iff_of_nonneg (norm_nonneg _) m.succ_ne_zero).1 (e m ▸ hc)
  obtain ⟨t, lim⟩ := Ultra.exists_hasLim (a := a) (C := ‖c‖) (.of_forall fun m => e m ▸ le_self_pow₀ (lt m).le m.succ_ne_zero)
  obtain ⟨q, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := PadicHodge.Qp p)).2 t
  have ev := (lim.sub (Ultra.HasLim.const (q : ℂ_[p]))).tendsto_norm.eventually_lt_const ((norm_eq_zero.2 (sub_self _)).trans_lt one_pos)
  have eq (m) (h : ‖a m - q‖ < 1) : ‖a m‖ = ‖-(q : ℂ_[p])‖ :=
    IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left (sub_eq_add_neg (a m) q ▸ h.trans (lt m)))
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm n hn => ?_) ev
  have := (e m).trans (e n).symm
  rw [eq m hm, ← eq n hn] at this
  exact Nat.succ_injective ((pow_right_strictMono₀ (lt n)).injective this)

open scoped SpreadingBranches in
variable (m) in
theorem exists_indep (p : ℕ) [Fact p.Prime] : ∃ t : m → 𝕌 p, ∀ a (r : m → _), emb a + ∑ k, emb (r k) * t k = 0 → r = 0 := by
  obtain ⟨t, h⟩ := exists_transcendental p
  obtain ⟨n, inj⟩ := Countable.exists_injective_nat m
  refine ⟨fun k => t ^ (n k + 1), fun a r z => funext fun k => ?_⟩
  have := transcendental_iff.1 h (.C a + ∑ k, .monomial (n k + 1) (r k)) (.trans (by simp; rfl) z)
  simpa [Polynomial.coeff_monomial, inj.eq_iff] using congr(($this).coeff (n k + 1))

end ArtinSoluble.C.Mix.Loc
