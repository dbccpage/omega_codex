import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules
import Gln.GaussianModel.AllRanks.Heights.Size
import Gln.GaussianModel.AllRanks.CountingFunctions.Defs

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset

variable {Ω Ω' L : Lin} [Tensor Ω] [Tensor Ω'] [World L] {I : Type} [Fintype I] {S : Set Site} {V : L.Div} {ρ δ H : ℝ}

section Pair

variable {X X' Q : L.Sub Unit}

theorem red_inf_of_indep (V) (h : Indep X Q) : red V (X ⊓ Q) = red V X ⊓ red V Q := by simpa using red_inf_pow (V := V) h

theorem red_sup_of_indep (V) (h : Indep X Q) : red V (X ⊔ Q) = red V X ⊔ red V Q := by
  rw [← dist_eq_zero, Spec.dist_sup_eq_loss, ← Spec.dist_inf_eq_loss, red_inf_of_indep V h, dist_self]

theorem rankExcess_red_sup (V) (h : Indep X Q) (h' : Indep X' Q) : exc (red V X) (red V (X' ⊔ Q)) = (1 - rk Q) * exc (red V X) (red V X') := by
  obtain ⟨S, x, q⟩ := h
  obtain ⟨T, x', q'⟩ := h'
  have o : On (S ∪ T)ᶜ Q := by sites
  have a := rk_inf_pow_red ((RedOn V _).sup (On.redOn (On.inl x)) (On.redOn (On.inr x'))) o
  have b := rk_inf_pow_red (V := V) (On.redOn (On.inr x')) o
  simp only [pow_unit] at a b
  rw [red_sup_of_indep V ⟨T, x', q'⟩, exc, exc, ← sup_assoc]
  linarith [rk_sup_add_inf (red V X ⊔ red V X') (red V Q), rk_sup_add_inf (red V X') (red V Q)]

theorem rankExcess_red_sup_sup (V) (h : Indep X Q) (h' : Indep X' Q) : exc (red V (X ⊔ Q)) (red V (X' ⊔ Q)) = (1 - rk Q) * exc (red V X) (red V X') := by
  rw [← rankExcess_red_sup V h h', red_sup_of_indep V h, exc, exc, sup_assoc, sup_of_le_right ((red V).mono (le_sup_right (a := X') (b := Q)))]

theorem rankExcess_red_of_neutral (V) (x : Neutral X) (y : Neutral X') : exc (red V X) (red V X') = exc X X' := by
  simp only [exc, ← red_sup x y, Spec.rk_eq]

end Pair

variable (I S) in
structure Factors where
  g : I → Equiv.Perm Site
  disjoint : Pairwise fun a b => Disjoint (g a '' S) (g b '' S)

namespace Factors

theorem nonempty (I : Type) [Fintype I] (c : S.Countable) : Nonempty (Factors I S) :=
  let ⟨g, h, _⟩ := exists_copies I Set.countable_empty c c (by simp); ⟨g, h.pairwise⟩

variable (F : Factors I S) {Y Y' : I → Ω.Sub Unit}

def join (Y : I → Ω.Sub Unit) : Ω.Sub Unit := univ.sup fun i => perm (F.g i) (Y i)

theorem map_join (σ : SitedFieldEmbedding Ω Ω') (Y : I → Ω.Sub Unit) : σ (F.join Y) = F.join fun i => σ (Y i) := by simp [join, σ.map_perm]

theorem join_mem {G : SubField Ω} (h : ∀ i, G (Y i)) : G (F.join Y) := G.finsetSup fun i _ => G.perm_mem _ (h i)

omit [Fintype I] in
theorem indep {X : Ω.Sub Unit} (x : On S X) (o : ∀ i, On S (Y i)) {a} {s : Finset I} (n : a ∉ s) :
    Indep (perm (F.g a) X) (s.sup fun i => perm (F.g i) (Y i)) :=
  .symm (.finsetSup fun i m => On.indep (On.image (o i) _) (On.image x _) (F.disjoint (ne_of_mem_of_not_mem m n)))

theorem sys_join (o : ∀ i, On S (Y i)) : sys ⊤ (F.join Y) = ∏ i, sys ⊤ (Y i) := by
  unfold join
  induction (univ : Finset I) using Finset.cons_induction with
  | empty => rfl
  | cons a s n h =>
    obtain ⟨T, x, y⟩ := F.indep (o a) o n
    rw [prod_cons, ← h, ← sys_perm (F.g a) ⊤ (Y a), sys_mul (by simp) x (by simp) y]; simp

theorem point_join (y : Point Ω Ω') (o : ∀ i, On S (Y i)) : y (F.join Y) = F.join fun i => y (Y i) := by
  unfold join
  induction (univ : Finset I) using Finset.cons_induction with
  | empty => simp
  | cons a s n h => rw [sup_cons, y.map_sup_of_indep (F.indep (o a) o n), h, y.map_perm, sup_cons]

omit [Fintype I] in
theorem corank_sup_le (o : ∀ i, On S (Y i)) (r : ∀ i, 1 - rk (Y i) ≤ ρ) (s : Finset I) : 1 - rk (s.sup fun i => perm (F.g i) (Y i)) ≤ ρ ^ #s := by
  rw [rk_finsetSup_indep fun a _ b _ n => On.indep (On.image (o a) _) (On.image (o b) _) (F.disjoint n), sub_sub_cancel, ← prod_const]
  gcongr with i
  · exact fun _ _ => sub_nonneg.2 (rk_le_one _)
  · simpa using r i

theorem corank_le (o : ∀ i, On S (Y i)) (r : ∀ i, 1 - rk (Y i) ≤ ρ) : 1 - rk (F.join Y) ≤ ρ ^ Fintype.card I := F.corank_sup_le o r _

theorem dist_spec_le {K : Lin} [Ranked K] (φ : Spec Ω K)
    (mul : ∀ {X X' Q : Ω.Sub Unit}, Indep X Q → Indep X' Q → dist (φ (X ⊔ Q)) (φ (X' ⊔ Q)) = (1 - rk Q) * dist (φ X) (φ X'))
    (o : ∀ i, On S (Y i)) (o' : ∀ i, On S (Y' i)) (r : ∀ i, 1 - rk (Y i) ≤ ρ) (r' : ∀ i, 1 - rk (Y' i) ≤ ρ) (p : 0 < ρ)
    (d : ∀ i g, dist (φ (perm g (Y i))) (φ (perm g (Y' i))) ≤ δ) : dist (φ (F.join Y)) (φ (F.join Y')) ≤ δ * (Fintype.card I * ρ ^ Fintype.card I / ρ) := by
  unfold join Fintype.card
  induction (univ : Finset I) using Finset.cons_induction with
  | empty => simp
  | cons a s n h =>
    rw [sup_cons, sup_cons]
    refine (dist_triangle _ (φ (perm (F.g a) (Y' a) ⊔ s.sup fun i => perm (F.g i) (Y i))) _).trans ?_
    rw [mul (F.indep (o a) o n) (F.indep (o' a) o n), sup_comm, sup_comm (perm _ _), mul (F.indep (o' a) o n).symm (F.indep (o' a) o' n).symm]
    refine (add_le_add (mul_le_mul (F.corank_sup_le o r s) (d a _) dist_nonneg (by positivity))
      (mul_le_mul (by simpa using r' a) h dist_nonneg p.le)).trans_eq ?_
    rw [card_cons]; push_cast; field_simp; ring

def _root_.Grand.Growth.unit (I : Type) [Fintype I] (ρ : ℝ) : ℝ := Fintype.card I * ρ ^ Fintype.card I / ρ

theorem _root_.Grand.Growth.unit_pos (I : Type) [Fintype I] [Nonempty I] (p : 0 < ρ) : 0 < unit I ρ := by unfold unit; positivity

theorem dist_le (o : ∀ i, On S (Y i)) (o' : ∀ i, On S (Y' i)) (r : ∀ i, 1 - rk (Y i) + δ ≤ ρ) (p : 0 < ρ) (d : ∀ i, dist (Y i) (Y' i) ≤ δ) :
    dist (F.join Y) (F.join Y') ≤ δ * unit I ρ :=
  F.dist_spec_le (Emb.id Ω).toSpec (fun h h' => by simpa [mul_comm] using dist_sup_pow h h') o o'
    (fun i => by linarith [r i, dist_nonneg.trans (d i)]) (fun i => by linarith [r i, d i, (abs_le.1 (abs_rk_sub_le (Y i) (Y' i))).2]) p
    fun i g => by simpa using d i

variable {Y Y' : I → L.Sub Unit}

theorem distAt_le (v : PosDiv V) (o : ∀ i, On S (Y i)) (o' : ∀ i, On S (Y' i)) (r : ∀ i, 1 - rk (Y i) + δ ≤ ρ) (p : 0 < ρ)
    (d : ∀ i, distAt V (Y i) (Y' i) ≤ δ) : dist (red V (F.join Y)) (red V (F.join Y')) ≤ δ * unit I ρ := by
  refine F.dist_spec_le (red V) (fun h h' => by simp only [dist_eq_excess_add_excess, rankExcess_red_sup_sup, h, h', mul_add]) o o' (fun i => ?_) (fun i => ?_) p
    fun i g => by simpa [← distAt_eq v] using d i
  · linarith [r i, (distAt_nonneg v _ _).trans (d i)]
  · have := (abs_le.1 (abs_rk_sub_le (red V (Y i)) (red V (Y' i)))).2
    rw [← distAt_eq v, Spec.rk_eq, Spec.rk_eq] at this; linarith [r i, d i]

theorem ht_le (o : ∀ i, On S (Y i)) (r : ∀ i, 1 - rk (Y i) ≤ ρ) (p : 0 < ρ) (b : ∀ i, Bdl (Y i)) (l : ∀ i, ht (Y i) ≤ H) :
    Bdl (F.join Y) ∧ ht (F.join Y) ≤ H * unit I ρ := by
  unfold join unit Fintype.card
  induction (univ : Finset I) using Finset.cons_induction with
  | empty => simp
  | cons a s n h =>
    have c := Invariant.bdl_perm (F.g a) (b a)
    rw [sup_cons, (F.indep (o a) o n).ht_sup c h.1, Invariant.ht_perm _ (b a)]
    refine ⟨Bdl.sup c h.1, (add_le_add (mul_le_mul (F.corank_sup_le o r s) (l a) (Degrees.ht_nonneg (b a)) (by positivity))
      (mul_le_mul (by simpa using r a) h.2 (Degrees.ht_nonneg h.1) p.le)).trans_eq ?_⟩
    rw [card_cons]; push_cast; field_simp; ring

theorem hasSize (o : ∀ i, On S (Y i)) (r : ∀ i, 1 - rk (Y i) + 2 * δ ≤ ρ) (p : 0 < ρ) (z : 0 < H) (h : ∀ i, HasSize (Y i) H δ) :
    HasSize (F.join Y) (2 * H * unit I ρ) (2 * δ * unit I ρ) := by
  choose Z b l d _ s using fun i => (h i).exists_on z (Class.top _) le_top
  have o' (i) := s i S (by simp) (o i)
  have := F.ht_le o' (fun i => by linarith [r i, d i, (abs_le.1 (abs_rk_sub_le (Z i) (Y i))).1]) p b l
  exact ⟨_, this.1, this.2, (dist_comm ..).trans_le (F.dist_le o o' r p fun i => (dist_comm ..).trans_le (d i))⟩

end Factors

end Grand.Growth
