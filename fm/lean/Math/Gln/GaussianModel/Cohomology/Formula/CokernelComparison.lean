import Gln.GaussianModel.Cohomology.Formula.GenericMaps

namespace GaussianCohomology.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology
open RamanujanBound (IsHard)
variable {R N J κ : Type} [OpField R] [Ring N] [Norm N] [Neumann N] [Fintype κ] {ρ : R →+* N} {S : Set Site} {z : J → R} {Λ : Set N} {U I V : Submodule N N}

theorem Dominated.sub_le {B : Subring N} {x f x' y' : N} (h : Dominated B x f x' y') (i : x * x = x) (i' : x' * x' = x') (j' : y' * y' = y')
    (k : ∀ {W}, Definable B W → x ∈ keeping W ∧ f ∈ keeping W ∧ x' ∈ keeping W ∧ y' ∈ keeping W) (a : IsFormula B U I) (b : IsFormula B I V) :
    plus B (gain x f U) U V - plus B (gain x f U) U I ≤ plus B (gain x' y' U) U V - plus B (gain x' y' U) U I := by
  rw [le_sub_comm]
  refine a.plus_le fun Q q lo hi => ?_
  rw [le_sub_comm, sub_le_iff_le_add]
  refine IsFormula.plus_le ⟨a.top, b.bot, b.le.trans a.le⟩ fun W w lo' hi' => ?_
  have F : IsFormula B Q (Q ⊓ W) := ⟨q, q.inf w, inf_le_left⟩
  have sub := (h _ _ F).trans (F.plus_le (c := plus B (gain x' y' U) U V - gain x' y' U Q) fun X d l u => by
    have := le_plus (ν := gain x' y' U) bddAbove_gain d ((le_inf (b.le.trans lo) lo').trans l) (u.trans hi)
    rw [gain, rank_add_of_idem u hi (k q).2.2.1 i', rank_add_of_idem u hi (k q).2.2.2 j'] at this
    rw [gain, gain]; linarith)
  have quot := le_plus (ν := gain x f U) bddAbove_gain (q.sup w) (lo.trans le_sup_left) (sup_le hi hi')
  have same {g} (a : g ∈ keeping Q) (b : g ∈ keeping W) : exc (img Q g) (Q ⊓ W) = exc (img (Q ⊔ W) g) W := by
    rw [mem_keeping] at a b
    rw [relDim_inf, img_sup, relDim_sup, relDim_of_le a, relDim_of_le b, inf_eq_left.2 a, sup_eq_right.2 b, add_comm]
  rw [gain] at sub quot ⊢
  linarith [same (k q).1 (k w).1, same (k q).2.1 (k w).2.1, rank_add_of_idem le_sup_right (sup_le hi hi') (k (q.sup w)).1 i,
    add_le_rank le_sup_right (sup_le hi hi') (k (q.sup w)).2.1]

theorem relDim_iSup_le {A : κ → Submodule N N} {c : ℝ} (h : ∀ k, exc (A k) V ≤ c) : exc (⨆ k, A k) V ≤ Fintype.card κ * c := by
  rw [← Finset.sup_univ_eq_iSup, Fintype.card]
  induction (Finset.univ : Finset κ) using Finset.cons_induction with
  | empty => simp
  | cons k s _ l => rw [Finset.sup_cons, Finset.card_cons]; push_cast; linarith [relDim_sup_le (A k) (s.sup A) V, h k]

theorem compare [IsHard (lin R)] [Finite J] (c : S.Countable) (lies : Lies S z) {g g' : κ → R} (hom : ∀ k, IsHom S z (g k)) (hom' : ∀ k, IsHom S z (g' k))
    (h : ∀ U I V, IsFormula (ratWords S z) U I → IsFormula (ratWords S z) I V → exc I (V ⊔ ⨆ k, img U (g k)) ≤ exc I (V ⊔ ⨆ k, img U (g' k)))
    (o : Λ ⊆ off ρ S) (w : IsFormula (words (ρ ∘ z) Λ) U V) : exc U (V ⊔ ⨆ k, img U (ρ (g k))) ≤ exc U (V ⊔ ⨆ k, img U (ρ (g' k))) := by
  refine le_of_forall_pos_le_add fun η pos => ?_
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos (3 + Fintype.card κ + Fintype.card κ ^ 2)
  obtain ⟨T, cT, d, δ, δ0, good⟩ := eventually_homs.1 (((w.top.tendsto_homs o).eventually_le_const pos).and ((w.bot.tendsto_homs o).eventually_le_const pos))
  let G (ψ : N) := exc (img U ψ) U ≤ ε ∧ exc (img V ψ) V ≤ ε
  obtain ⟨a, b, ha, hb, square, onto⟩ : ∃ (a : N) (b : κ → κ → N), G a ∧ (∀ l k, G (b l k)) ∧
      (∀ l, ‖ρ (g' l) * a - ∑ k, b l k * ρ (g k)‖ ≤ ε) ∧ 1 ≤ ‖a‖ + ε := by
    have l : Lies S (z, g, g') := lies_prod.2 ⟨lies, lies_prod.2 ⟨lies_pi.2 fun k => (hom k).lies, lies_pi.2 fun k => (hom' k).lies⟩⟩
    obtain ⟨a, b, ha, hb, square, onto⟩ := exists_automorphism c l (fun j k => (hom k).commute j) (fun j k => (hom' k).commute j) h (lt_min δ0 pos)
    obtain ⟨γ, e, o⟩ := (l.mono d.subset_compl_right).exists_copy cT (Nominal.lies (a, b))
    simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, lies_prod, lies_pi, Pi.smul_apply] at e o
    have k {ψ} (o : Lies Tᶜ (γ • ψ)) (h : ∀ j, ‖z j * ψ - ψ * z j‖ ≤ min δ ε) : G (ρ (γ • ψ)) := good _ o fun j => by
      simpa [-rank_smul, smul_sub, e] using (rank_smul γ _).trans_le ((h j).trans (min_le_left ..))
    have n (x : R) : ‖x‖ = ‖ρ (γ • x)‖ := by rw [Neumann.norm_map, rank_smul]
    refine ⟨_, _, k o.1 ha, fun l i => k (o.2 l i) (hb l i), fun l => ?_, ?_⟩
    · simpa [smul_sub, Finset.smul_sum, e] using (n _).ge.trans ((square l).trans (min_le_right ..))
    · exact onto.trans (add_le_add (n _).le (min_le_right ..))
  set K := V ⊔ ⨆ k, img U (ρ (g k))
  have sum {t : κ → N} (h : ∀ k, G (t k)) : exc (img U (∑ k, t k * ρ (g k))) K ≤ Fintype.card κ * ε :=
    (relDim_mono (img_sum_le ..) le_rfl).trans (relDim_iSup_le fun k =>
      (relDim_mono img_img.ge (le_sup_of_le_right (le_iSup (fun k => img U (ρ (g k))) k))).trans ((relDim_img_le ..).trans (h k).1))
  have rel : exc (img (V ⊔ ⨆ k, img U (ρ (g' k))) a) K ≤ ε + Fintype.card κ * (ε + Fintype.card κ * ε) := by
    simp only [img_sup, img_iSup, img_img]
    exact (relDim_sup_le ..).trans (add_le_add ((relDim_mono le_rfl le_sup_left).trans ha.2) (relDim_iSup_le fun l =>
      (relDim_triangle₃ ..).trans (add_le_add ((relDim_img_img_le_norm_sub ..).trans (square l)) (sum (hb l)))))
  generalize V ⊔ ⨆ k, img U (ρ (g' k)) = K' at rel ⊢
  linarith [relDim_triangle₃ U (img U a) K, relDim_self_img_le U a, ha.1, relDim_triangle₃ (img U a) (img K' a) K, relDim_img_le U K' a]

end GaussianCohomology.Formula
