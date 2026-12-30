import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Power
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ProductDisc
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Taylor
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {Ω : Type} [NormedField Ω] [NormedAlgebra (PadicAlgCl p) Ω] {B : P.Boundary p Ω}
  {d : Type} [Fintype d] [DecidableEq d]
open Disc
variable (G : Rec.Cover p K₀ (Fin 1))

def disc1 : Disc p Unit G.X where
  T x _ := G.D.T x 0
  inj _ _ h := G.D.inj (funext (Fin.forall_fin_one.2 (congrFun h ())))
  lt _ _ := G.D.lt _ _
  surj t h := (G.D.surj (fun _ => t ()) fun _ => h ()).imp fun _ e => funext fun _ => congrFun e 0

theorem firstDisc_rad : (disc1 G).rad = G.D.rad := by ext x; simp [rad, disc1, Pi.norm_def]
theorem to1 {R} : (disc1 G).IsMor G.D R id := Fin.forall_fin_one.2 (T_mem (D := disc1 G) ())

abbrev cover1 : Rec.Cover p K₀ Unit where
  X := G.X
  D := disc1 G
  rad_zero := firstDisc_rad G ▸ G.rad_zero
  add_mor _ := G.add_mor.comp (((to1 G).comp isMor_fst).prod ((to1 G).comp isMor_snd)) 0
  smul_mor a _ := (G.smul_mor a).comp (to1 G) 0
  frob := let ⟨a, N, h, e⟩ := G.frob; ⟨a, N, h, fun x _ => e x 0⟩
  contract := firstDisc_rad G ▸ G.contract
  q := G.q
  q_mem τ := (to1 G).comp_mem (G.q_mem τ)
  q_add := G.q_add
  q_smul := G.q_smul

theorem per_eq_firstCover_per (z v τ) : G.per z v τ = (cover1 G).per z v τ :=
  (G.per_comp (cover1 G) (to1 G) (one_mem _) isMor_id (fun _ => (one_mul _).symm) (x := v) one_ne_zero).trans (one_mul _)

variable {G} {τ₀ : Emb p K₀} {v : G.X}

theorem isBase_of_firstCover (h : (cover1 G).IsBase (fun _ => τ₀) v) : G.IsBase (fun _ => τ₀) v := have z := h.zeros
  ⟨injective_of_subsingleton _, ⟨fun _ => mem_hol (G.q_mem _), fun _ => z.zero (), z.inj, Fin.forall_fin_one.2 (z.cont ()), firstDisc_rad G ▸ z.proper,
    fun ρ l U a b => (z.near ρ l U (by rwa [← firstDisc_rad] at a) fun _ => b 0).imp fun _ h => Fin.forall_fin_one.2 (h ())⟩, by simpa using h.ne⟩

theorem prod_ball (x : d → K₀) {r : ℝ} (r0 : 0 ≤ r) (c : d → K₀) :
    ∏ i, {y | ‖y - x i‖ ≤ r}.indicator (1 : K₀ → ℂ_[p]) (c i) = (Metric.closedBall x r).indicator 1 c := by
  simp only [← dist_eq_norm]
  rw [closedBall_pi x r0, ← Finset.coe_univ, Set.indicator_pi_one_apply]; rfl

theorem prod_bracket {K₀ : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K₀] {G : Rec.Cover p K₀ (Fin 1)} {τ₀ v}
    (h : G.IsBase (fun _ => τ₀) v) (z) (x : d → K₀) {r : ℝ} (r0 : 0 < r) (e : d → Emb p K₀ → ℕ) (β : d → Rec.Pole p (Fin 1)) :
    ∏ a, G.bracket z (fun _ => τ₀) v (Set.indicator {y | ‖y - x a‖ ≤ r} 1) (fun σ => if σ = τ₀ then e a σ + 1 else -e a σ) (β a) =
      (∏ a, (e a τ₀).factorial * G.per z v τ₀ ^ (e a τ₀ + 1)) * PowerCoverFraction (cover1 G) τ₀ v (e · τ₀) ((Metric.closedBall x r).indicator 1)
        (fun y => ∏ a, ∏ τ ∈ {τ₀}ᶜ, (G.q τ (y a) / G.q τ v) ^ e a τ) ⟨fun a => (β a).e 0, fun a => (β a).pos 0⟩ := by
  have := LF.ultra p K₀; have := LF.proper p K₀
  have ok a {g} (hg : g ∈ G.D.hol) : G.D.FractionHypotheses (fun _ => G.q τ₀ ^ (e a τ₀ + 1)) (fun c : K₀ => c • v) (Set.indicator {y | ‖y - x a‖ ≤ r} 1) g 1 := by
    simp only [← dist_eq_norm]
    exact ⟨h.zeros.pow fun _ => Nat.succ_ne_zero _, (LocallyConstant.charFn ℂ_[p] (IsUltrametricDist.isClopen_closedBall (x a) r0.ne')).2,
      .intro (isCompact_closedBall (x a) r) fun _ h => Set.indicator_of_notMem h _, hg, one_mem _, fun _ _ => one_ne_zero⟩
  have m a : ∏ τ ∈ {τ₀}ᶜ, G.q τ ^ e a τ ∈ G.D.hol := prod_mem fun _ _ => pow_mem (mem_hol (G.q_mem _)) _
  have H := FamProd.frac_apply (E := fun _ => G.D) (Equiv.sigmaUnique d fun _ => Fin 1).symm
    (fun a => ok a (mul_mem (ReciprocityFractions.cmem (∏ τ ∈ {τ₀}ᶜ, (G.q τ v ^ e a τ)⁻¹)) (m a))) β
  simp only [Pi.one_apply, Finset.prod_const_one] at H
  refine .trans ?_ (congrArg _ (H.symm.trans (congrArg₂ (PowerCoverFraction (cover1 G) τ₀ v (e · τ₀) · · ⟨fun a => (β a).e 0, fun a => (β a).pos 0⟩) ?_ ?_)))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have P {R : Type} [CommMonoid R] (F : Emb p K₀ → ℤ → R) : ∏ τ ∈ {τ₀}ᶜ, F τ (if τ = τ₀ then e a τ + 1 else -e a τ) = ∏ τ ∈ {τ₀}ᶜ, F τ (-e a τ) :=
      Finset.prod_congr rfl fun τ o => by rw [if_neg (by simpa using o)]
    have Q : ∏ τ ∈ {τ₀}ᶜ, G.per z v τ ^ e a τ = ∏ τ ∈ {τ₀}ᶜ, G.q τ v ^ e a τ :=
      Finset.prod_congr rfl fun τ o => by rw [G.per_of_ne (h.ne τ (by simpa using o))]
    rw [← (ok a (m a)).mul_frac (ReciprocityFractions.cmem _), Disc.mul_const, Cover.bracket, Cover.frac, Finset.image_const Finset.univ_nonempty,
      Fintype.prod_eq_mul_prod_compl τ₀, Fintype.prod_eq_mul_prod_compl τ₀, P fun τ k => G.q τ ^ k.toNat, P fun τ k => G.q τ ^ (-k).toNat,
      P fun τ k => (k - 1).toNat.factorial * G.per z v τ ^ k]
    simp only [if_true, ← Nat.cast_add_one, Int.toNat_neg_natCast, zpow_natCast]
    simp [Q, mul_assoc]
  · exact funext (prod_ball x r0.le)
  · ext; simp [div_eq_inv_mul, mul_pow, Finset.prod_mul_distrib]

theorem exists_unr [IsUltrametricDist Ω] [CompleteSpace Ω] (L : P.Cover B f κ) (c : ℂ_[p] →+* Ω) (j : WittVector p κ →+* K₀) (τ : ℕ → Emb p K₀)
    (hτ : ∀ r a, c (τ r (j a)) = B.type L.τ₀ r a) (hf : Module.finrank ℚ_[p] K₀ = f) (r : Emb p K₀ → ℕ) (hd : ∀ n, r (τ n) = n % f) :
    ∃ U : Unr p f K₀, U.e = τ ∧ U.r = r := by
  have two := L.two_le
  have p2 := (Fact.out : p.Prime).two_le
  have : NeZero f := ⟨by omega⟩
  have R (i : Fin f) : r (τ i) = i := (hd i).trans (Nat.mod_eq_of_lt i.2)
  have bij := (Fintype.bijective_iff_injective_and_card fun i : Fin f => τ i).2
    ⟨fun a b e => Fin.ext (by simpa only [R] using congrArg r e), by rw [card_emb, hf, Fintype.card_fin]⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := κˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, L.card] at hg
  have root : IsPrimitiveRoot (j (.teichmuller p g.1)) (p ^ f - 1) := (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2 hg)).map_of_injective
    (f := j.toMonoidHom.comp (WittVector.teichmuller p)) fun a b (e : j (.teichmuller p a) = j (.teichmuller p b)) => by
      have := (P.LubinTateResidues.norm_type_le_iff (L := L) (j := 0) (h := 1) (a := WittVector.teichmuller p a - WittVector.teichmuller p b)).1 (by simp [← hτ, e])
      rwa [pow_one, P.Phase.p_dvd_iff, map_sub, sub_eq_zero] at this
  have E n : τ n (j (.teichmuller p g.1)) = τ 0 (j (.teichmuller p g.1)) ^ p ^ n := c.injective (by simp [hτ, P.Boundary.type, iterateFrobenius_def])
  generalize j (.teichmuller p g.1) = t at root E
  have lt (i : Fin f) : p ^ i.1 < p ^ f - 1 := by
    have a : p ^ i.1 * 2 ≤ p ^ f := (Nat.mul_le_mul_left _ p2).trans (Nat.pow_le_pow_right (by omega) i.2)
    have b := Nat.lt_pow_self (n := f) p2
    omega
  have ind : LinearIndependent ℚ_[p] fun i : Fin f => t ^ i.1 := Fintype.linearIndependent_iff.2 fun a e => by
    simpa [funext_iff] using Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := fun i : Fin f => τ 0 t ^ p ^ i.1) (v := fun i => a i • 1)
      (fun a b e => Fin.ext (Nat.pow_right_injective p2 ((root.map_of_injective (f := τ 0) (τ 0).injective).pow_inj (lt a) (lt b) e)))
      fun i => by simpa [← E] using congrArg (τ i) e
  exact ⟨⟨τ, r, bij.2.forall.2 fun i => by rw [R], hd, t, root, E, basisOfLinearIndependentOfCardEqFinrank ind (by simp [hf]), by simp⟩, rfl, rfl⟩

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
