import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part05
import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part06
import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part04

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open JetTheory (NameSampleSpace Ren variableMap₂ pair FZ)
section
variable {ϱ J : ℕ} {S : Type} [CommRing S]
abbrev TT (ϱ J : ℕ) := Fin ϱ ⊕ Fin J × Fin ϱ
def uP (P : Finset (Fin J × Fin ϱ)) : Matrix (TT ϱ J) (TT ϱ J) S := fromBlocks 1 (.of fun k y => if y ∈ P ∧ y.2 = k then 1 else 0) 0 1
def uS : Matrix (TT ϱ J) (TT ϱ J) S := fromBlocks 1 0 (.of fun y k => if y.2 = k then 1 else 0) 1
def uX (x : Fin J × Fin ϱ) (a : Fin ϱ → S) : Matrix (TT ϱ J) (TT ϱ J) S :=
  fromBlocks 1 (.of fun k y => if y = x then a k else 0) 0 (diagonal fun y => if y = x then -1 else 1)
theorem uP_unit (P : Finset (Fin J × Fin ϱ)) : IsUnit (uP (S := S) P) := isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_one, isUnit_one⟩
theorem parts_lemma150 : IsUnit (uS (S := S) (ϱ := ϱ) (J := J)) := isUnit_fromBlocks_zero₁₂.2 ⟨isUnit_one, isUnit_one⟩
theorem parts_lemma151 (x : Fin J × Fin ϱ) (a : Fin ϱ → S) : IsUnit (uX x a) :=
  isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_one, isUnit_diagonal.2 (Pi.isUnit_iff.2 fun y => by split_ifs <;> simp)⟩
theorem uP_X {P : Finset (Fin J × Fin ϱ)} {x} (h : x ∉ P) (c : S) (a : Fin ϱ → S) (i k) :
    c ∣ (uP P * uX x fun k => (if x.2 = k then 1 else 0) + c * a k : Matrix _ _ S) (.inl i) k - uP (insert x P) (.inl i) k ∧
    c ∣ (uP (insert x P) * uX x fun k => (if x.2 = k then 1 else 0) + c * a k : Matrix _ _ S) (.inl i) k - uP P (.inl i) k := by
  rcases k with k | y
  · simp [uP, uX, fromBlocks_multiply]
  · by_cases e : y = x <;> by_cases e' : y.2 = i <;> simp_all [uP, uX, fromBlocks_multiply]
theorem parts_lemma149 (P : Finset (Fin J × Fin ϱ)) {x i} (h : i ≠ x.2) (v : TT ϱ J → S) : (uP (insert x P) *ᵥ v) (.inl i) = (uP P *ᵥ v) (.inl i) := by
  refine congrArg (· ⬝ᵥ v) (funext ?_)
  rintro (k | y)
  · rfl
  · by_cases e : y = x <;> simp [uP, e, h.symm]
theorem uP_S (a : Fin J) (k : Fin ϱ) (v : TT ϱ J → S) : (uP ({a} ×ˢ Finset.univ) *ᵥ v) (.inl k) = (uS *ᵥ v) (.inr (a, k)) := by
  refine congrArg (· ⬝ᵥ v) (funext ?_)
  rintro (k | y) <;> simp [uP, uS, one_apply, Prod.ext_iff, eq_comm]
end
theorem chainStmt : PeriodBoundChainProperty := fun A dg b K _ _ W m hW p _ io r l _ ϱ c H η D H0 hη => by
  letI := D.fin
  have c0 : 0 ≤ c := by have := (sq_nonneg _).trans D.near; nlinarith
  refine parts_lemma63.{0}.2 ϱ c H H0 c0 fun δ δ0 => ?_
  obtain ⟨J, J0, hJ⟩ : ∃ J : ℕ, (1 : ℝ) ≤ J ∧ nrm (D.M none) ^ 2 * (H * (ϱ + J * ϱ)) ≤ (J * (δ / 2)) ^ 2 := by
    obtain ⟨J, k⟩ := exists_nat_ge (max 1 (8 * (nrm (D.M none) ^ 2 * (H * ϱ)) / δ ^ 2))
    rw [max_le_iff, div_le_iff₀ (by positivity)] at k
    have : 0 ≤ nrm (D.M none) ^ 2 * (H * ϱ) := by positivity
    exact ⟨J, k.1, by nlinarith [mul_le_mul_of_nonneg_left k.2 J.cast_nonneg, mul_le_mul_of_nonneg_left k.1 this]⟩
  obtain ⟨e, he⟩ := MumfordTateTateForms.LU.epsStmt l D.R (Fin ϱ) D.Γ D.ind
  choose! ε hε using fun j => he (D.ν j) (D.s j) (D.I j)
  let V : ∀ j, NameSampleSpace → TT ϱ J → ZMod (l ^ D.I j) := fun j ω => Sum.elim (ε j (D.Z j ω)) fun y => D.X j (y.1, y.2) ω
  have uV : ∀ᶠ j in (b.U : Filter ℕ), JetTheory.Unif (V j) := ((D.uni J).and (D.le e)).mono fun j u =>
    unif_comp u.1 (f := fun q => Sum.elim (ε j q.1) q.2) fun a a' => by
      refine Finset.card_bijective _ (Equiv.addRight (fun x => PadicInt.toZModPow (D.ν j) ((l : ℤ_[l]) ^ D.s j *
        ∑ k, ((a' - a) (.inl k)).val * D.Γ k x), fun y => (a' - a) (.inr y))).bijective fun q => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, hε j u.2, map_natCast, ZMod.natCast_zmod_val,
        funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply, ← eq_sub_iff_add_eq, sub_sub_cancel]
  obtain ⟨C, hC⟩ := exists_flg A.toLeveledPartitionPartyModel l (TT ϱ J)
  choose x px hx using fun j => hC (D.I j) (V j)
  let ch : Chain := ⟨x, fun j => (D.I j + 1) ^ 3, px, fun j => by positivity⟩
  have L : Lc W r V D.t D.h H C ch := ⟨hW, D.t_top, D.H_eq, ⟨D.bud.1, D.bud.2.1, fun j => by exact_mod_cast D.bud.2.2 j⟩, fun _ => rfl, uV.mono fun j u => ⟨u.1, hx j u⟩⟩
  let Y := fun P j ω k => (uP P *ᵥ V j ω) (.inl k)
  have sY : ∀ P, ∀ᶠ j in (b.U : Filter ℕ), Sel (V j) (uP P) (Set.range .inl) (Y P j) := fun P => .of_forall fun j =>
    ⟨uP_unit P, fun _ _ => (Set.forall_mem_range.trans funext_iff.symm).symm⟩
  have uY : ∀ P, ∀ᶠ j in (b.U : Filter ℕ), JetTheory.Unif (Y P j) := fun P => uV.mono fun j u => unif_comp u (f := fun v k => (uP P *ᵥ v) (.inl k))
    (unif_hom (fun _ _ => by rw [mulVec_add]; rfl) fun y => ⟨Sum.elim y 0, by simp [uP, fromBlocks_mulVec]⟩)
  let G := ((D.w none).g ch).D.red (ι := D.ι none)
  let Q := fun P => G ((D.w none).pt D.t _ (Y P))
  have sh := (D.w none).sh ch (D.ι none)
  have nQ : ∀ P, nrm ((D.w none).pt D.t (D.ι none) (Y P)) ^ 2 = ϱ * H := fun P => (L.nrm _ (sY P)).trans (by simp [nd, mul_comm])
  have st : ∀ P, dist (G (D.M none)) (Q P) ^ 2 ≤ dist (G (D.M none)) (Q ∅) ^ 2 + P.card * (η * (2 * √H)) := fun P => by
    induction P using Finset.induction_on with
    | empty => simp
    | insert y P n ih =>
      obtain ⟨κ, θ, θ', d, ρ, q, q', f, g, k, v⟩ := D.mv J y.1 y.2
      have := L.step (D.w y.2) q q' f g (sY P) (sY (insert y P)) ((v.and (D.le e)).mono fun j ⟨v, o⟩ a => let ⟨⟨α, v⟩, v'⟩ := v a
        ⟨_, parts_lemma151 _ _, funext₂ fun ω => by
          rintro (i | z)
          · refine (congrFun ((congrArg (ε j) ((congrFun v ω).trans (funext fun x => ?_))).trans
              (hε j o (D.Z j ω) fun k => ((if y.2 = k then 1 else 0) + l * α k) * D.X j (y.1, y.2) ω)) i).trans ?_
            · rw [← map_intCast (PadicInt.toZModPow _), ← map_mul]
              refine congrArg (_ + ·) (congrArg _ ?_)
              simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_add, Finset.mul_sum, Finset.sum_mul]
              exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ => by ring)
            · simp [uX, V, mulVec, dotProduct, one_apply, apply_ite (PadicInt.toZModPow _)]
          · refine (congrArg Int.cast (congrFun (v' (z.1, z.2) z.1.2) ω)).trans ?_
            by_cases c : z = y
            · simp [uX, V, fromBlocks_mulVec, mulVec_diagonal, c]
            · rw [if_neg fun k : ((z.1 : ℕ), z.2) = (y.1.1, y.2) => c (Prod.ext (Fin.ext (Prod.mk.inj k).1) (Prod.mk.inj k).2)]
              simp [uX, V, fromBlocks_mulVec, mulVec_diagonal, c],
          Set.forall_mem_range.2 (uP_X n _ fun k => PadicInt.toZModPow _ (α k))⟩)
      have z : ∀ P', (∀ j ω, ∀ i ≠ y.2, Y P' j ω i = Y P j ω i) → dist ((D.w y.2).pt D.t κ (Y P')) ((D.w y.2).pt D.t κ fun j ω (i : {i // i ≠ y.2}) => Y P j ω i) ≤ √H :=
        fun P' c => Real.le_sqrt_of_sq_le ((L.dist _ (sY P') (s' := .inl '' {i | i ≠ y.2}) (.of_forall fun j => ⟨uP_unit _, fun _ _ => funext_iff.trans
          (Subtype.forall.trans ((forall₂_congr fun i k => by rw [← c j _ i k, ← c j _ i k]).trans Set.forall_mem_image.symm))⟩)).1.trans_le (by simp [nd]))
      rw [D.one ch _ y.2 L.bud.2.2 (uY P), D.one ch _ y.2 L.bud.2.2 (uY (insert y P))] at this
      have : dist (G (D.M none)) (Q (insert y P)) ^ 2 - dist (G (D.M none)) (Q P) ^ 2 ≤ _ := this.trans (mul_le_mul k ((dist_triangle_right _ _ _).trans (add_le_add (z P fun _ _ _ _ => rfl) (z _ fun _ _ _ k => parts_lemma149 P k _)))
        dist_nonneg (dist_nonneg.trans k))
      rw [Finset.card_insert_of_notMem n, Nat.cast_succ]
      linarith
  let U := fun (T : Finset (Fin J)) j ω (i : (Sum.inr '' {y | y.1 ∈ T} : Set (TT ϱ J))) => (uS *ᵥ V j ω) i
  have sU : ∀ T, ∀ᶠ j in (b.U : Filter ℕ), Sel (V j) uS _ (U T j) := fun T => .of_forall fun j => ⟨parts_lemma150, fun _ _ => funext_iff.trans Subtype.forall⟩
  have mn : ∀ T : Finset (Fin J), T.card * (ip (G (D.M none)) (Q ∅) - ϱ * (η * √H)) ≤ ip (G (D.M none)) (G ((D.w none).pt D.t _ (U T))) := fun T => by
    induction T using Finset.induction_on with
    | empty => rw [nrm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((L.nrm _ (sU ∅)).trans (by simp [nd]))), show G 0 = 0 from sh.zero]; simp
    | insert a T n ih =>
      have := L.box (D.w none) (ι := D.ι none) (Y := Y ({a} ×ˢ Finset.univ)) (s := .inr '' {y | y.1 = a}) (.of_forall fun j => ⟨parts_lemma150, fun _ _ => funext_iff.trans (by
        simp only [Y, uP_S]
        exact ⟨by rintro h _ ⟨⟨_, k⟩, rfl, rfl⟩; exact h k, fun h k => h _ ⟨(a, k), rfl, rfl⟩⟩)⟩) (sU T) (Y'' := U (insert a T)) (by simpa only [Finset.mem_insert, Set.setOf_or, Set.image_union] using sU (insert a T))
        (Set.disjoint_image_of_injective Sum.inr_injective (Set.disjoint_left.2 fun _ u v => n (u ▸ v)))
      refine le_trans ?_ ((coneInner_box_superadditive _ _ _).trans_eq (congrArg _ this.symm))
      change _ ≤ ip (G (D.M none)) (Q ({a} ×ˢ Finset.univ)) + ip (G (D.M none)) (G ((D.w none).pt D.t _ (U T)))
      have k := st ({a} ×ˢ Finset.univ)
      rw [dist_sq_eq, dist_sq_eq, show nrm (Q _) = _ from sh.2 _, show nrm (Q ∅) = _ from sh.2 _, nQ, nQ, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_fin] at k
      rw [Finset.card_insert_of_notMem n, Nat.cast_succ]
      linarith
  have up := (mn Finset.univ).trans (((le_abs_self _).trans (abs_coneInner_le _ _)).trans (abs_le_of_sq_le_sq' (le_trans (by
    rw [mul_pow, show nrm (G _) = _ from sh.2 _, show nrm (G _) = _ from sh.2 _, L.nrm _ (sU _)]
    gcongr
    exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> simp).trans_eq (by simp)) hJ) (by positivity)).2)
  rw [Finset.card_fin, mul_le_mul_iff_right₀ (by linarith)] at up
  have lo := D.low ε
  rw [show (fun j => ε j ∘ D.Z j) = Y ∅ from funext₃ fun j ω k => by simp [Y, V, uP, mulVec, dotProduct, one_apply], nQ] at lo
  exact (parts_lemma63.{0}.1 _ (G D.M₀) (G (D.M none)) (Q ∅) 0 ϱ c H η (δ / 2) ϱ.cast_nonneg c0 hη (by simpa using lo.trans (sh.inner_le_inner_map₂ _ _)) (by simp; linarith)
    ((pow_le_pow_left₀ dist_nonneg (by simpa using sh.1.dist_le_mul _ _) 2).trans D.near) ((congrArg (· ^ 2) (sh.2 _)).trans (nQ ∅)).le).trans_eq (by ring)

end TranscendenceDegreeOne.E
