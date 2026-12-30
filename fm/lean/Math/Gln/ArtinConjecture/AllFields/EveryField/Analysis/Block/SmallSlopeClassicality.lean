import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportsClosed
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.Control
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Block
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory Sh
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) {S : D.K.Lev}

theorem hw_eq_add_single_of_wt {w : ℕ} {𝒱' : Weight D.N} (wt : 𝒱'.wt = D.h + Pi.single 0 (w : ℤ)) : 𝒱'.hw = V.𝒱.hw + Pi.single 0 w := funext fun i => by
  have low (𝒱 : Weight D.N) : 𝒱.low = 𝒱.wt (Fin.last _) := 𝒱.isLeast.unique ⟨⟨_, rfl⟩, Set.forall_mem_range.2 fun i => 𝒱.anti.antitone (Fin.le_last i)⟩
  have a := 𝒱'.highestWeightEq i
  have b := V.𝒱.highestWeightEq i
  have : (Fin.last _ : Fin D.N) ≠ 0 := fun h => by have := D.two_le; have : 2 * D.b = 0 := congrArg Fin.val h; omega
  simp only [low, wt, V.wt, Pi.add_apply, Pi.single_apply, if_neg this] at a b ⊢
  split_ifs at a ⊢ <;> omega

theorem root_small {u} {e : ℕ} {x z : PadicAlgCl p} (h : x * z = p ^ e * V.q u ^ (V.𝒱.hw (Fin.last _) + (Fin.last _ : Fin D.N).rev))
    (l : ‖(V.ϖ u).val‖ < ‖z‖ / (p : ℝ) ^ ((V.idx u).1.1.place.resDeg D.K.G * (2 * D.b * D.κ))) :
    ‖x‖ * ‖(V.ϖ u).val‖ < ‖(p ^ e * V.q u ^ (V.𝒱.hw 0 + (0 : Fin D.N).rev) : PadicAlgCl p)‖ := by
  have hw : V.𝒱.hw 0 + (0 : Fin D.N).rev = V.𝒱.hw (Fin.last _) + (Fin.last _ : Fin D.N).rev + 2 * D.b * D.κ := by
    have a := V.𝒱.highestWeightEq 0
    have b := V.𝒱.highestWeightEq (Fin.last _)
    simp only [V.wt, Const.h, Fin.rev_zero, Fin.rev_last, Fin.val_last, Fin.val_zero] at a b ⊢
    zify; push_cast at a b; linarith
  have ne : x * z ≠ 0 := by simp [h, V.q_eq, NeZero.ne p]
  refine (mul_lt_mul_of_pos_left l (norm_pos_iff.2 (left_ne_zero_of_mul ne))).trans_eq ?_
  have np : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by rw [← WeightCharacter.norm_up, map_natCast, CritCl.np]
  rw [hw, pow_add, ← mul_assoc ((p : PadicAlgCl p) ^ e), ← h, V.q_eq, Nat.cast_pow, ← pow_mul, norm_mul, norm_mul, norm_pow, np, inv_pow, mul_assoc ‖x‖, div_eq_mul_inv]

attribute [local irreducible] Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild in
theorem occ_iff_eig_charpolyRev_frob {δ ρ η} (L : V.Lift S δ ρ η) (π : ∀ (R : Type) [CommRing R], (L.B →+* R) → RepCochainComplex R (ArtinAllFields.Cx.GA 𝔫.K D.N)) :
    L.HeckePolynomialsOccur π ↔ SmallSlope.Eig (L.f.comp (Sh.lim L.B)) L.y.st V.blk (fun i => π (TruncatedStageRing L.B i.1) (algebraMap _ _)) fun v i => (ρ (Gal.frob v)).charpolyRev.coeff i := by
  delta Lift.HeckePolynomialsOccur SmallSlope.Eig; exact .rfl

theorem control (deep : S.IsDeep) {w₁ : ℕ} (dvd : p ^ 2 - 1 ∣ w₁) {𝒱' : Weight D.N} (wt : 𝒱'.wt = D.h + Pi.single 0 (w₁ : ℤ)) :
    ∃ c < (1 : ℝ), ∀ z : EveryFieldAutomorphy.InV D → Fin D.N → PadicAlgCl p, (∀ v i, z v i ≠ 0) →
      (∀ v, c < ‖z v (Fin.last _)‖ / (p : ℝ) ^ (v.1.1.place.resDeg D.K.G * (2 * D.b * D.κ))) → ∀ δ ρ η, V.Φ S w₁ z δ ρ η → V.Ψ S 𝒱' δ ρ η := by
  obtain ⟨c, c1, hc⟩ := (Filter.eventually_all.2 fun u => lt_mem_nhds (((V.unif u).lt _).2 le_rfl)).exists_lt
  refine ⟨c, c1, ?_⟩
  rintro z - sm δ ρ η ⟨L, w', e, n, x, ew, hx, o⟩
  refine ⟨L, ?_⟩
  rw [occ_iff_eig_charpolyRev_frob] at o ⊢
  have ok := L.small.ok deep L.B.p_nonunit
  have ae : FactorsThroughGerm (L.f.comp (Sh.lim L.B)) := (factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing L.B)) (isLim_lim L.B)).comp L.f
  have cst (a) : L.f.comp (Sh.lim L.B) (algebraMap L.B _ a) = L.b.f a := (congrArg L.f (Sh.lim_red L.B fun _ => a)).trans (L.f_eq a)
  obtain ⟨R, _, _, φ, ξ, ae', hξ, ker⟩ := RankInduction₂.InductionComplexes.exists_quot (p := p) L.B ae ok.ring
  refine SmallSlope.control e V.𝒱 (by have := D.two_le; change 2 ≤ 2 * D.b + 1; omega) V.toPlaces V.k ((Fact.out : p.Prime).two_le.lt_of_ne' D.K.odd) V.set_le ok ae (w := w₁)
    (𝒲 := fun u σ => if ArtinSoluble.L.side σ = V.s u then V.𝒱 else 𝒱') ?_ (fun u σ => ?_) L.b (fun _ => algebraMap _ _) φ ae' hξ
    (fun a b h => ker a b ((cst a).trans (h.trans (cst b).symm))) L.j_eq ew (fun u i => x u (i - 1)) (fun u _ => (hx u _).1) (fun u => ?_) o
  · simpa [Nat.cast_sub (Nat.one_le_pow 2 p (NeZero.pos p))] using Int.natCast_dvd_natCast.2 dvd
  · by_cases h : ArtinSoluble.L.side σ = V.s u <;> simp [SmallSlope.ell, cmType, h, Bool.eq_not, V.hw_eq_add_single_of_wt wt]
  · rw [show (0 - 1 : Fin D.N) = Fin.last _ from sub_eq_of_eq_add (Fin.last_add_one _).symm]
    exact V.root_small (hx u _).2 ((hc u).trans (sm _))

end ArtinAllFields.EF.An.Block
