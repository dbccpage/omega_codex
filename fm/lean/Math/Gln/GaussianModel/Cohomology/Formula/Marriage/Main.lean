import Gln.GaussianModel.Cohomology.Formula.Marriage.Pencil
import Gln.GaussianModel.Cohomology.Formula.Marriage.ImageAutomorphism
import Gln.GaussianModel.Cohomology.Formula.Basic
import Gln.GaussianModel.Cohomology.Field.Defs

namespace GaussianCohomology.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter
open RamanujanBound (IsHard)
variable {R N J κ : Type} [OpField R] [IsHard (lin R)] [Ring N] [Norm N] [Neumann N] [Finite J] [Fintype κ] {ρ : R →+* N} {S : Set Site} {z : J → R} {ε : ℝ}

open FormsAsCovers.Hall (mem_wilds mem_wild) in
theorem Marriage.sum (c : S.Countable) (lies : Lies S z) {Λ : Set N} (co : Coeffs ρ S Λ) {A C : κ → Submodule N N}
    (hA : ∀ k, Definable (words (fun x : lying R S => ρ x) Λ) (A k)) (hC : ∀ k, Definable (words (fun x : lying R S => ρ x) Λ) (C k)) (pos : 0 < ε) :
    ∃ U : κ → Submodule N N, (∀ k, Definable (words (ρ ∘ z) Λ) (U k)) ∧
      ∃ᶠ ψ in homs S z, ∑ k, (exc (A k) (U k) + exc (U k) (C k) - ε) ≤ ∑ k, exc (img (A k) (ρ ψ)) (C k) + ε := by
  obtain ⟨F, f, fresh⟩ := co.fresh
  let B := words (ρ ∘ z) Λ
  obtain ⟨M, _, _, _, j, τ, comm, gen⟩ := Glue.exists_glue ((ρ.comp (algebraMap (Scalar R) R)).codRestrict B fun a => mem_words (fresh _ (.of_fixed (smul_scalar · a))))
    B.subtype B.subtype
  replace comm {b} (m : b ∈ B) : Commute (j b) τ := comm ⟨b, m⟩
  have this (k) : ∃ U, Definable B U ∧ exc (A k) U + exc U (C k) - ε ≤ exc (img (along j (A k)) τ) (along j (C k)) := by
    have : RegularRing (⊤ : Subring N) := ⟨fun x => let ⟨y, e⟩ := Neumann.regular x.1; ⟨⟨y, trivial⟩, Subtype.ext e⟩⟩
    obtain ⟨p, -, -, e⟩ := ((hA k).mono le_top).exists_idem
    obtain ⟨_, -, q, -, pres⟩ := IsFormula.exists_presents ⟨.top, (hC k).mono le_top, le_top⟩
    rw [← e, (pres.along j).relDim_eq_realModuleDim_img (by simp), along_span, img_span, img_span, realDim_span_singleton]
    by_contra! n
    linarith [gen p q (‖j p * τ * j q‖ + ε) fun t => by linarith [n _ ⟨t, rfl⟩, pres.relDim_eq_realModuleDim_img (A := t.space B.subtype) le_top]]
  choose U dU small using this
  refine ⟨U, dU, frequently_homs.2 fun T t d δ δ0 => ?_⟩
  obtain ⟨T', t', sub, dA, dC⟩ := Site.exists_large ((Site.eventually_subset t).and ((eventually_all.2 fun k => (hA k).exists_sites co.off).and
    (eventually_all.2 fun k => (hC k).exists_sites co.off)))
  obtain ⟨u, fixes, avoids⟩ := exists_embedding c (t'.mono Set.sdiff_subset) Set.disjoint_sdiff_right
  let σ : R →+* M := (j.comp ρ).comp (RamanujanBound.copyAlong u)
  have same {x} (l : Lies S x) : σ x = j (ρ x) := congrArg (j.comp ρ) (copyAlong_of_lies fixes l)
  have le := words_le (B := (Marriage.allowed σ τ).comap j) (z := fun x : lying R S => ρ x) (Λ := Λ ∩ FormsAsCovers.Hall.wild ρ (T' \ S))
    (fun x => Subring.mem_comap.2 (same x.2 ▸ arrow_mem_words σ _ x.1)) fun w m =>
      Subring.mem_comap.2 (mem_words ⟨comm (mem_words m.1), fun x => (mem_wild.1 m.2 _ ((RamanujanBound.lies_copyAlong u x).mono avoids)).symm.map j⟩)
  obtain ⟨ψ, near, big⟩ := Marriage.hall_relDim_img (ρ := σ) (τ := τ) (z := z) (mem_wilds.2 ⟨u ⁻¹' F, f.preimage u.injective, mem_wild.2 fun x l => comm <| mem_words <| fresh _ <| by
      obtain ⟨X, s, c, l⟩ := l.exists_countable
      obtain ⟨g, e⟩ := Site.exists_extend c u.injective.injOn
      exact RamanujanBound.copyAlong_eq l e ▸ (l.image g).mono (Set.image_subset_iff.2 fun a m => by simpa [e a m] using s m)⟩)
    (fun i => same (lies.apply i) ▸ comm (arrow_mem_words (ρ ∘ z) Λ i)) (fun k => (dA k).along le) (fun k => (dC k).along le) (lt_min pos δ0)
  refine ⟨RamanujanBound.copyAlong u ψ, (RamanujanBound.lies_copyAlong u ψ).mono (avoids.trans (Set.compl_subset_compl.2 (Set.subset_sdiff.2 ⟨sub, d.symm⟩))), fun i => ?_,
    (Finset.sum_le_sum fun k _ => small k).trans (big.trans (add_le_add (le_of_eq (Fintype.sum_congr _ _ fun k => ?_)) (min_le_left ..)))⟩
  · simpa only [map_sub, map_mul, copyAlong_of_lies fixes (lies.apply i)] using (Neumann.norm_map (RamanujanBound.copyAlong u) _).trans_le ((near i).trans (min_le_right ..))
  rw [← (((hA k).mono le_top).img trivial).relDim_along (j := j) (hC k), along_img]; rfl

theorem marriage (c : S.Countable) (lies : Lies S z) {Λ : κ → Set N} (co : ∀ k, Coeffs ρ S (Λ k)) {A C : κ → Submodule N N}
    (hA : ∀ k, Definable (words (fun x : lying R S => ρ x) (Λ k)) (A k)) (hC : ∀ k, Definable (words (fun x : lying R S => ρ x) (Λ k)) (C k)) (pos : 0 < ε) :
    ∃ U : κ → Submodule N N, (∀ k, Definable (words (ρ ∘ z) (Λ k)) (U k)) ∧
      ∃ᶠ ψ in homs S z, ∀ k, exc (A k) (U k) + exc (U k) (C k) ≤ exc (img (A k) (ρ ψ)) (C k) + ε := by
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (5 * Fintype.card κ + 1)
  have easy {U} (d : Definable (words (ρ ∘ z) (off ρ S)) U) (k) : ∀ᶠ ψ in homs S z, exc (img (A k) (ρ ψ)) (C k) ≤ exc (A k) U + exc U (C k) + η :=
    ((d.tendsto_homs subset_rfl).eventually_le_const η0).mono fun ψ l => by
      linarith [relDim_img_le (A k) U (ρ ψ), relDim_triangle₃ (img (A k) (ρ ψ)) (img U (ρ ψ)) (C k), relDim_triangle₃ (img U (ρ ψ)) U (C k)]
  choose U dU one using fun k => Marriage.sum c lies (co k) (fun _ : Unit => hA k) (fun _ => hC k) η0
  obtain ⟨W, dW, all⟩ := Marriage.sum c lies ⟨subset_rfl, S, c, fun _ => act_mem_off⟩ (fun k => (hA k).mono (words_mono (co k).off))
    (fun k => (hC k).mono (words_mono (co k).off)) η0
  refine ⟨(U · ()), (dU · ()), all.mp <| (eventually_all.2 fun k => easy ((dU k ()).mono (words_mono (co k).off)) k).mono fun ψ l s k => ?_⟩
  have best (k) : exc (A k) (U k ()) + exc (U k ()) (C k) ≤ exc (A k) (W k) + exc (W k) (C k) + 3 * η := by
    obtain ⟨φ, a, b⟩ := ((one k).and_eventually (easy (dW k) k)).exists
    simp only [Fintype.sum_unique] at a; linarith
  have := Finset.single_le_sum (f := fun k => exc (A k) (W k) + exc (W k) (C k) - η - exc (img (A k) (ρ ψ)) (C k) + 5 * η) (fun k _ => by linarith [l k, best k])
    (Finset.mem_univ k)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this
  linarith [best k]

end GaussianCohomology.Formula
