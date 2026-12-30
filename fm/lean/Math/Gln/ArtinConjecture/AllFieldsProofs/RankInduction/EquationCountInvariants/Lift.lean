import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountInvariants.CandidateLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountInvariants.RelationCoboundary

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.CandidateLiftErased
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.ErasingExistenceDerivation ArtinAllFieldsProofs.LocalErasingSmoothness Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}
variable {B T : Type} [CommRing B] [CommRing T] [IsCNL B] [IsCNL T] {𝔠 : Cond F} {Z : WildPrime F → Set ℕ}
variable {O : Type} [CommRing O] [IsScal p O] [Algebra O B] [Algebra O T]
variable {f : B →+* T} {Pc : Loc F n B} {P : Loc F n T} (H : Base O 𝔠 Z f Pc P)
  {ℓ ℓ' : ∀ x : Pos n 𝔠 Z, Dec x.1.1.1 → B}
include H

theorem Base.kill {a x : B} (ha : a ∈ maximalIdeal B) (hx : f x = 0) : a * x = 0 := H.small a ha x hx

omit H in
theorem ker_mem_max {x : B} (hx : f x = 0) : x ∈ maximalIdeal B := fun h => not_isUnit_zero (hx ▸ h.map f)

theorem Base.omul_ker_maximalIdeal_eq_zero (t : Fin n → B) {K N : Mat n B} (hK : ∀ i k, f (K i k) = 0)
    (hN : ∀ i k, N i k ∈ maximalIdeal B) : triangularAlgebraMul t K N = 0 ∧ triangularAlgebraMul t N K = 0 := by
  refine ⟨?_, ?_⟩ <;> ext i k <;> rw [orderMul_apply, Matrix.zero_apply] <;> refine Finset.sum_eq_zero fun m _ => ?_
  · rw [mul_assoc, mul_comm (K i m), H.kill (hN m k) (hK i m), mul_zero]
  · rw [mul_assoc, H.kill (hN i m) (hK m k), mul_zero]

theorem Base.omul_ker_eq_self_of_sub_one_mem (t : Fin n → B) {K M : Mat n B} (hK : ∀ i k, f (K i k) = 0)
    (hM : ∀ i k, (M - 1) i k ∈ maximalIdeal B) : triangularAlgebraMul t K M = K ∧ triangularAlgebraMul t M K = K := by
  constructor
  · conv_lhs => rw [← add_sub_cancel (1 : Mat n B) M]
    rw [orderMul_add, orderMul_one, (H.omul_ker_maximalIdeal_eq_zero t hK hM).1, add_zero]
  · conv_lhs => rw [← add_sub_cancel (1 : Mat n B) M]
    rw [add_orderMul, one_orderMul, (H.omul_ker_maximalIdeal_eq_zero t hK hM).2, add_zero]

theorem Base.f_bad (hℓ : ∀ x g, f (ℓ x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2) (v : WildPrime F) (g h) (i k : Fin (n + 1)) :
    f (bad Pc ℓ v g h i k) = 0 := by
  have e (g) : (mat Pc ℓ v g).map f = (P.c v g).y := by ext a b; exact H.f_mat hℓ v g a b
  have et : f ∘ Pc.t = P.t := funext H.t
  have := congrArg (fun M : Mat n T => M i k) (map_orderMul Pc.t f (mat Pc ℓ v g) (mat Pc ℓ v h))
  simp only [Matrix.map_apply, et, e] at this
  rw [bad, Matrix.sub_apply, map_sub, this, H.f_mat hℓ, (H.loc.comp v).mul, groupMul_y_eq_algebraMul, sub_self]

theorem Base.mat_res (mP : ∀ a, P.co a ∈ maximalIdeal T) (hℓ : ∀ x g, f (ℓ x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2)
    (v : WildPrime F) (g) (i k : Fin (n + 1)) : (mat Pc ℓ v g - 1) i k ∈ maximalIdeal B := fun h => by
  refine mP (.c v g (.y i k)) ?_
  have e : f ((1 : Mat n B) i k) = (1 : Mat n T) i k := by simp [Matrix.one_apply, apply_ite f]
  have := h.map f
  rw [Matrix.sub_apply, map_sub, H.f_mat hℓ, e] at this
  exact this

theorem Base.bad_rel (mP : ∀ a, P.co a ∈ maximalIdeal T) (hℓ : ∀ x g, f (ℓ x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2)
    (v : WildPrime F) (g h l : Dec v.1) :
    bad Pc ℓ v (g * h) l + bad Pc ℓ v g h = bad Pc ℓ v h l + bad Pc ℓ v g (h * l) := by
  have e (a b) : triangularAlgebraMul Pc.t (mat Pc ℓ v a) (mat Pc ℓ v b) = mat Pc ℓ v (a * b) + bad Pc ℓ v a b := by
    rw [bad, add_sub_cancel]
  have := orderMul_assoc Pc.t (mat Pc ℓ v g) (mat Pc ℓ v h) (mat Pc ℓ v l)
  rw [e g h, e h l, add_orderMul, orderMul_add, (H.omul_ker_eq_self_of_sub_one_mem _ (H.f_bad hℓ v g h) (H.mat_res mP hℓ v l)).1,
    (H.omul_ker_eq_self_of_sub_one_mem _ (H.f_bad hℓ v h l) (H.mat_res mP hℓ v g)).2, e, e, mul_assoc] at this
  rw [← sub_eq_zero] at this ⊢
  rw [← this]
  abel

theorem Base.bad_move (mP : ∀ a, P.co a ∈ maximalIdeal T) (hℓ : ∀ x g, f (ℓ x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2)
    (hℓ' : ∀ x g, f (ℓ' x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2) (x : Pos n 𝔠 Z) (g h : Dec x.1.1.1) :
    bad Pc ℓ' x.1.1 g h x.1.2.1 x.1.2.2 = bad Pc ℓ x.1.1 g h x.1.2.1 x.1.2.2 +
      (ℓ' x g - ℓ x g) + (ℓ' x h - ℓ x h) - (ℓ' x (g * h) - ℓ x (g * h)) := by
  let Δ := fun a => mat Pc ℓ' x.1.1 a - mat Pc ℓ x.1.1 a
  have hΔ (a) (i k) : f (Δ a i k) = 0 := by simp [Δ, H.f_mat hℓ, H.f_mat hℓ']
  have e (a) : mat Pc ℓ' x.1.1 a = mat Pc ℓ x.1.1 a + Δ a := by simp [Δ]
  have d (a) : Δ a x.1.2.1 x.1.2.2 = ℓ' x a - ℓ x a := by simp [Δ, ent_free]
  have key : bad Pc ℓ' x.1.1 g h = bad Pc ℓ x.1.1 g h + Δ g + Δ h - Δ (g * h) := by
    have z : triangularAlgebraMul Pc.t (Δ g) (Δ h) = 0 := (H.omul_ker_maximalIdeal_eq_zero _ (hΔ g) fun i k => ker_mem_max (hΔ h i k)).1
    rw [bad, bad, e g, e h, e (g * h), add_orderMul, orderMul_add, orderMul_add, z,
      (H.omul_ker_eq_self_of_sub_one_mem _ (hΔ g) (H.mat_res mP hℓ x.1.1 h)).1, (H.omul_ker_eq_self_of_sub_one_mem _ (hΔ h) (H.mat_res mP hℓ x.1.1 g)).2]
    abel
  rw [key, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, d, d, d]

theorem Base.mat_one {C : Type} [CommRing C] (φ : B →+* C) (hℓ : ∀ x, φ (ℓ x 1) = 0) (v : WildPrime F) (i k : Fin (n + 1)) :
    φ (mat Pc ℓ v 1 i k) = φ ((1 : Mat n B) i k) := by
  have c1 : (Pc.c v 1).y = 1 := by rw [(H.baseCandidateIsLoc.comp v).one]; rfl
  have main (i k : Fin (n + 1)) (hs : ¬ Sec 𝔠 v i k) : φ (mat Pc ℓ v 1 i k) = φ ((1 : Mat n B) i k) := by
    by_cases hA : Across (Z v) i.1 k.1
    · have ne : i ≠ k := fun e => not_across_self _ i.1 (by subst e; exact hA)
      rw [Matrix.one_apply_ne ne, map_zero]
      rcases free_or_nil hA hs with h | h
      · rw [ent_free (x := ⟨(v, i, k), h⟩)]; exact hℓ ⟨(v, i, k), h⟩
      · rw [H.mat_nil h, map_zero]
    · rw [H.mat_keep hA, c1]
  by_cases s : Sec 𝔠 v i k
  · have : (1 : Mat n B) i k = (1 : Mat n B) (lo i) (lo k) := by
      simp only [Matrix.one_apply]
      exact if_congr ⟨fun e => e ▸ rfl, fun e => lo_inj s.2.1 s.2.2 e⟩ rfl rfl
    rw [this, ← main _ _ (not_sec_lo i k)]
    simp only [mat, Matrix.of_apply, if_pos s, if_neg (not_sec_lo i k)]
  · exact main i k s

theorem Base.cont_mat (hc : ∀ x, IsCont B (ℓ x)) (v : WildPrime F) (i k : Fin (n + 1)) :
    IsCont B fun g => mat Pc ℓ v g i k := by
  have c (i k : Fin (n + 1)) : IsCont B fun g => (Pc.c v g).y i k := by
    have e : (fun g => (Pc.c v g).y i k) = fun g => ElementCoordinate.val (Pc.c v g) (.y i k) + (1 : Mat n B) i k := by
      funext g; simp [ElementCoordinate.val]
    rw [e]; exact ((H.baseCandidateIsLoc.comp v).cont _).add (.const _)
  have ce (i k : Fin (n + 1)) : IsCont B fun g => ent Pc ℓ v g i k := by
    unfold ent; split_ifs with h
    · exact hc ⟨(v, i, k), h⟩
    · exact c i k
  simp only [mat, Matrix.of_apply]
  split_ifs with s
  · exact ce _ _
  · exact ce _ _

theorem Base.lc_bad (hℓ : ∀ x g, f (ℓ x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2) (hc : ∀ x, IsCont B (ℓ x))
    (v : WildPrime F) (i k : Fin (n + 1)) : IsLocallyConstant fun x : Dec v.1 × Dec v.1 => bad Pc ℓ v x.1 x.2 i k := by
  obtain ⟨N, hN⟩ := exists_pow_disjoint (RingHom.ker f) fun a ha x hx => H.kill ha hx
  let q := Ideal.Quotient.mk (maximalIdeal B ^ N)
  have l : IsLocallyConstant fun (g : Dec v.1) (a b : Fin (n + 1)) => q (mat Pc ℓ v g a b) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
    refine (eventually_all.2 fun a => eventually_all.2 fun b => isCont_self_iff.1 (H.cont_mat hc v a b) N g).mono ?_
    exact fun g' h => funext fun a => funext fun b => Ideal.Quotient.eq.2 (h a b)
  have L : IsLocallyConstant fun x : Dec v.1 × Dec v.1 => q (bad Pc ℓ v x.1 x.2 i k) := by
    have e : (fun x : Dec v.1 × Dec v.1 => q (bad Pc ℓ v x.1 x.2 i k)) = fun x =>
        (∑ m, q (mat Pc ℓ v x.1 i m) * q (mat Pc ℓ v x.2 m k)) - q (mat Pc ℓ v (x.1 * x.2) i k) := by
      funext x; rw [H.bad_apply, map_sub, map_sum]; simp only [map_mul]
    rw [e]
    exact ((l.comp_continuous continuous_fst).comp₂ (l.comp_continuous continuous_snd)
      fun a b => ∑ m, a i m * b m k).comp₂ (l.comp_continuous (f := fun x : Dec v.1 × Dec v.1 => x.1 * x.2)
        continuous_mul) fun a b => a - b i k
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ((IsLocallyConstant.iff_eventually_eq _).1 L x).mono
    fun x' e => sub_eq_zero.1 (hN _ ?_ (Ideal.Quotient.eq.1 e))
  rw [RingHom.mem_ker, map_sub, H.f_bad hℓ, H.f_bad hℓ, sub_zero]

end ArtinAllFieldsProofs.CandidateLiftErased
