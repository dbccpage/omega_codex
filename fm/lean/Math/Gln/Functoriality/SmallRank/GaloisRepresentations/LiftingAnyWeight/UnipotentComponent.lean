import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.CoefficientExtension
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Finset
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TameRingJordanTypes

namespace AutomorphyLifting.X.ConjugatePointsUniversalRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a s : ℕ} {R : CompleteNoetherianLocalAlgebra E} {σ : Matrix (Fin a) (Fin a) R.R}

theorem r_big (ν : Sh a) {j : ℕ} (hj : ¬ j ≤ a) : ν.r j = 0 := by
  rw [Sh.r, card_eq_zero, filter_eq_empty_iff]
  intro x _; have := ν.lev_lt x; omega
theorem hsub (y : PolarisedDeformation.Pt R) : (σ - 1).map y = σ.map y - 1 := by
  rw [← RingHom.coe_coe y, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
theorem rk_pt (Q : Ideal R.R) [Q.IsPrime] {x : PolarisedDeformation.Pt R} (h : Q ≤ RingHom.ker x)
    (M : Matrix (Fin a) (Fin a) R.R) : (M.map x).rank ≤ (M.map (rq Q)).rank :=
  rank_mono (rq Q : R.R →+* FractionRing (R.R ⧸ Q)) (x : R.R →+* Ql l) (fun r hr => by
    have h3 : r ∈ RingHom.ker (rq Q) := hr
    rw [ker_residueMap_eq_prime] at h3
    exact h h3) _
theorem minor_q {ν : Sh a} (Q : Ideal R.R) [Q.IsPrime]
    (h : ∀ j, ν.r j ≤ (((σ - 1) ^ j).map (rq Q)).rank) :
    ∃ g ∉ Q, ∀ x : PolarisedDeformation.Pt R, x g ≠ 0 → ∀ j, ν.r j ≤ (((σ - 1) ^ j).map x).rank := by
  have : ∀ j, ∃ f g : Fin (ν.r j) → Fin a, (((σ - 1) ^ j).submatrix f g).det ∉ Q := fun j => by
    obtain ⟨f, g, h⟩ := ex_minor (((σ - 1) ^ j).map (rq Q : R.R →+* FractionRing (R.R ⧸ Q))) (h j)
    refine ⟨f, g, fun hm => h ?_⟩
    rw [TameRingJordanTypes.det_map, ← RingHom.mem_ker]
    have hk : RingHom.ker (rq Q : R.R →+* FractionRing (R.R ⧸ Q)) = Q := ker_residueMap_eq_prime Q
    rw [hk]; exact hm
  choose f g hd using this
  refine ⟨∏ j ∈ range (a + 1), (((σ - 1) ^ j).submatrix (f j) (g j)).det, fun h1 => ?_, fun x hx j => ?_⟩
  · obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.1 h1
    exact hd j hj
  · by_cases hj : j ≤ a
    · refine le_rank (((σ - 1) ^ j).map x) (f := f j) (g := g j) ?_
      rw [show ((σ - 1) ^ j).map x = ((σ - 1) ^ j).map (x : R.R →+* Ql l) from rfl, TameRingJordanTypes.det_map]
      intro h0
      apply hx
      rw [map_prod, prod_eq_zero (mem_range.2 (Nat.lt_succ_of_le hj)) h0]
    · rw [r_big ν hj]; exact Nat.zero_le _
theorem exS_of {ν : Sh a} {x : PolarisedDeformation.Pt R} (h1 : ∀ j, (((σ - 1) ^ j).map x).rank ≤ ν.r j)
    (h2 : ∀ j, ν.r j ≤ (((σ - 1) ^ j).map x).rank) : x ∈ ExS R σ ν :=
  conj_jordan_of_rank_pow_eq ν _ fun j => by rw [← map_matrix_pow_algHom]; exact le_antisymm (h1 j) (h2 j)

theorem uni' : TameInertiaUnipotent := by
  intro l a s q _ E z n R Φ σ hS c hc y hy hex
  have fd := hS.fd
  have ha := hS.la
  have hq := hS.hq
  have hz := hS.hz
  have hU := hS.univ
  have hn := hS.hn
  have hyJ : TypeIdealOfEigenvalues n (fun _ => 1) R σ ≤ RingHom.ker y := hy
  have hNy : (σ.map y - 1) ^ a = 0 := by
    have := unipotent_of_typeIdeal_le_ker (y : R.R →+* Ql l) n hn hyJ
    simpa using this
  obtain ⟨ν, hν⟩ := jordan _ hNy
  have hyE : y ∈ ExS R σ ν := by show IsConjugateToJordanModel ν ((σ - 1).map y); rw [hsub]; exact hν
  have hrk : ∀ j, (((σ - 1) ^ j).map y).rank = ν.r j := fun j => by
    rw [map_matrix_pow_algHom]; exact hyE.rank j
  have hV := ranks_pt n y hyJ
  have hE : ∀ j ≤ s, ∃ I : Finset (Fin s), I.card = j ∧ a ≤ (((σ - 1) ^ j).map y).rank + ∑ i ∈ I, n i :=
    fun j hj => by
      obtain ⟨I, h1, h2⟩ := hex j hj
      exact ⟨I, h1, by rw [map_matrix_pow_algHom, hsub]; exact h2⟩
  obtain ⟨τ, hanti, hτ⟩ := sorted_ranks n hn (fun j => (((σ - 1) ^ j).map y).rank) hV hE
  have hνr : ∀ j ≤ s, ν.r j = a - ps (n ∘ τ) j := fun j hj => (hrk j).symm.trans (hτ j hj)
  obtain ⟨D, hDp, d1, d2, d3, d4, d5⟩ := iA l a s q E z n R Φ σ hS c hc y hy hex
  have hDr := rank_J1' n hn τ ν hνr D d1
  have hD : Good σ ν y D := ⟨hDp, d2, d4, fun j => (minIn_iff D _ _).2 (hDr j)⟩
  have hvan := van_eq hU fd ha hq hz uq hyE hD
  obtain ⟨𝔮₀, h𝔮₀, -, -, hty₀, hH₀⟩ := good_q hU fd ha hq hz hyE hD
  obtain ⟨g, g1, g2⟩ := minor_q (σ := σ) (ν := ν) 𝔮₀ fun j => by
    rw [map_matrix_pow_algHom]; exact (hty₀.rank j).ge
  have up : ∀ (𝔭 : Ideal R.R) [𝔭.IsPrime], TypeIdealOfEigenvalues n (fun _ => 1) R σ ≤ 𝔭 → ∀ x : PolarisedDeformation.Pt R,
      𝔭 ≤ RingHom.ker x → ∀ j, (((σ - 1) ^ j).map x).rank ≤ ν.r j := fun 𝔭 _ h x hx j =>
    (rk_pt 𝔭 hx _).trans (rank_J1' n hn τ ν hνr 𝔭 h j)
  refine ⟨D, g, hDp, d1, d3, d4, fun x hx => ⟨fun h0 j hj => ?_, fun he => ?_⟩, fun 𝔮 h𝔮 hle hd => ⟨(d5 𝔮 h𝔮 hle hd).1, ?_⟩⟩
  · obtain ⟨I, h1, h2⟩ := hE j hj
    refine ⟨I, h1, h2.trans (Nat.add_le_add_right ?_ _)⟩
    rw [hrk, ← hsub, ← map_matrix_pow_algHom]
    exact g2 x h0 j
  · have := RingHom.ker_isPrime x
    have hxE : x ∈ ExS R σ ν := exS_of (up _ hx x le_rfl) fun j => by
      by_cases hj : j ≤ s
      · obtain ⟨I, hI, h1⟩ := he j hj
        have h2 : ∑ i ∈ I, n i ≤ ps (n ∘ τ) j := by
          have := sum_le_ps (n ∘ τ) hanti (I.map τ.symm.toEmbedding)
          rw [card_map, hI, sum_map] at this
          simpa using this
        rw [hνr j hj, map_matrix_pow_algHom, hsub]
        omega
      · obtain ⟨hlev, -⟩ := lev_cnt ν (n ∘ τ) (by rw [Function.comp_def, Equiv.sum_comp τ n, hn]) hνr
        have : ν.r j = 0 := by
          rw [Sh.r, card_eq_zero, filter_eq_empty_iff]
          intro x _; have := hlev x; omega
        rw [this]; exact Nat.zero_le _
    refine ⟨hvan ▸ fun r hr => PolarisedDeformation.ca1.mem_van.1 hr x hxE, fun 𝔭 hp hJ hxp r hr => by_contra fun hrp => ?_⟩
    obtain ⟨m, m1, m2⟩ := minor_q (σ := σ) (ν := ν) 𝔭 (rank_ge hxE 𝔭 hxp)
    obtain ⟨w, w1, w2⟩ := dens_a fd R 𝔭 hp (l_notin hxp) (r * m)
      fun h => (hp.mem_or_mem h).elim hrp m1
    rw [map_mul] at w2
    exact left_ne_zero_of_mul w2 (PolarisedDeformation.ca1.mem_van.1 (hvan.ge hr) w
      (exS_of (up 𝔭 hJ w w1) (m2 w (right_ne_zero_of_mul w2))))
  · have hty := typeNu hU fd ha hq hz ν D 𝔮 (le_sup_left.trans hle) (l_notin d2)
      (le_sup_right.trans hle) hd hDr (rank_ge hyE D d2)
    rw [q_eq_H hU fd ν ha hq 𝔮 (le_sup_right.trans hle) hty hd, ← hH₀]
    exact g1
end AutomorphyLifting.X.ConjugatePointsUniversalRing
end
section

open scoped TensorProduct Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.ca1

namespace AutomorphyLifting.X
open ConjugatePointsUniversalRing

theorem patchedSupportRaising_of_coproduct (hI : C.CopIrr) (hF : C.CopFlat) : PatchedSupportRaising := by
  intro l _ E ι _ Rv g R f x h d φ ψ₁ ψx U I₁ Jx D j Ex e fd c _ M hψ hh hJ he hj hU
  obtain ⟨B, fB, xB, cB⟩ := cop_ex fd (fun v : {v // ¬ U v} => Rv v) g
  obtain ⟨i₀, ⟨i1, i2⟩, -⟩ := cB.up R (fun v => f v) x c.mem
  let Rv' : Option {v // U v} → CompleteNoetherianLocalAlgebra E := fun o => o.rec B fun v => Rv v
  let F := fun A : CompleteNoetherianLocalAlgebra E => A.R →ₐ[OE E] R.R
  let T := fun A : CompleteNoetherianLocalAlgebra E => Ideal A.R
  let f' : ∀ o, F (Rv' o) := fun o => o.rec i₀ fun v => f v
  have c' : IsCop Rv' 0 R f' Fin.elim0 := ⟨by simp, fun A fA _ _ => by
    obtain ⟨ψ, ⟨h1, h2⟩, h3⟩ := c.up A
      (fun v => if hv : U v then fA (some ⟨v, hv⟩) else (fA none).comp (fB ⟨v, hv⟩))
      (fun i => fA none (xB i)) fun i => map_max _ (cB.mem i)
    have h4 : ψ.comp i₀ = fA none := by
      refine (cB.up A (fun v => (fA none).comp (fB v)) (fun i => fA none (xB i))
        fun i => map_max _ (cB.mem i)).unique (y₁ := ψ.comp i₀) ⟨fun v => ?_, fun i => ?_⟩
        ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [AlgHom.comp_assoc, i1, h1, dif_neg v.2]
      · rw [AlgHom.comp_apply, i2, h2]
    refine ⟨ψ, ⟨fun o => o.rec h4 (fun v => (h1 v).trans (dif_pos v.2)), by simp⟩,
      fun ψ' h => h3 ψ' ⟨fun v => ?_, fun i => ?_⟩⟩
    · by_cases hv : U v
      · rw [dif_pos hv]; exact h.1 (some ⟨v, hv⟩)
      · rw [dif_neg hv, ← h.1 none]
        exact congrArg ψ'.comp (i1 ⟨v, hv⟩).symm
    · rw [← h.1 none, ← i2]; rfl⟩
  let K : (∀ v, Ideal (Rv v).R) → ∀ o, T (Rv' o) := fun J o => o.rec (loI fB fun v => J v) fun v => J v
  let e' : Option {v // U v} → ℕ := fun o => o.elim (g + ∑ v : {v // ¬ U v}, e v) fun v => e v
  obtain ⟨𝔮, q1, q2, q3⟩ := core (Rv := Rv') (I₁ := K I₁) (Jx := K Jx) (D := K D) (e := e')
    (j := fun o => Option.rec (motive := fun o => (Rv' o).R) (0 : B.R) (fun v => j v) o)
    (Ex := fun o => Option.rec (motive := fun o => Pt (Rv' o) → Prop) (fun _ => True) (fun v => Ex v) o)
    hI hF fd c' none M hψ
    (by
      have := Fintype.sum_subtype_add_sum_subtype U e
      rw [Fintype.sum_option]
      simp only [e', Option.elim]
      omega)
    (loI_le_iff_le_comap.2 fun o => o.rec (loI_le_iff_le_comap.2 fun v s hs => by
      have : f v s ∈ RingHom.ker ψx := loI_le_iff_le_comap.1 hJ v hs
      rw [← i1] at this
      exact this) fun v => loI_le_iff_le_comap.1 hJ v)
    (fun o => o.rec (C.copDim l E _ _ g B fB xB _ (fun v => e v) fd cB fun v => he v).1 fun v => he v)
    (fun o => o.rec (fun h => absurd rfl h) fun v _ => hU v v.2)
  intro hk
  obtain ⟨v, -, hv⟩ := q1.prod_mem_iff.1 (q2 hk)
  by_cases hv' : U v
  · exact q3 (some ⟨v, hv'⟩) (Option.some_ne_none _) hv
  · rw [hj v hv', map_one] at hv
    exact q1.ne_top ((Ideal.eq_top_iff_one _).2 hv)

theorem uni : TameInertiaUnipotent := uni'
end AutomorphyLifting.X

end
