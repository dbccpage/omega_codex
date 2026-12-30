import Gln.GaussianModel.AllRanks.AmbientModel.SubspaceMixtureVote
import Gln.GaussianModel.AllRanks.ShtukaField.FrameComparison

noncomputable section
namespace Grand.Formula
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {k Ω Ω' : Lin} [Tensor k] [Tensor Ω] [Tensor Ω'] {B B' Λ Λ' ι : Type} [Finite ι] (e : Formula k B Λ ι) {u : Label k ℝ} {S R : Set Site}

protected def formulaMixtureVote (u : Label k ℝ) (S : Set Site) (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit) : Ω.Sub ι :=
  limUnder (fresh e.Frames) fun g => subspaceMixtureVote (u.image j.toEmb) S (e.eval j T g)

theorem vote_mixture_relabel (f : B → B') (h : B → Λ → Λ') (j : SitedFieldEmbedding k Ω) (T) : (e.relabel f h).formulaMixtureVote u S j T = e.formulaMixtureVote u S j fun b l => T (f b) (h b l) := rfl

theorem exists_sortedMixture {P : Class k} (m : u.In P) (r : P e.rel) (n : ℕ) : ∃ (σ : Type) (_ : Fintype σ) (f : σ → ℕ × e.Slots) (K : k.Sub (σ ⊕ ι)), P K ∧
    ∀ (Ω : Lin) [Tensor Ω] (j : SitedFieldEmbedding k Ω) (A : ℕ × e.Slots → Ω.Sub Unit),
      (j K).relImage (directSumSub₂ fun s => A (f s)) = sortedMixture (u.image j.toEmb) n fun i => (j e.rel).relImage (directSumSub₂ fun s => A (i, s)) := by
  let Φ := ∀ (Ω : Lin) (_ : Tensor Ω), SitedFieldEmbedding k Ω → (ℕ × e.Slots → Ω.Sub Unit) → Ω.Sub ι
  let Rep (φ : Φ) := ∃ (σ : Type) (_ : Fintype σ) (f : σ → ℕ × e.Slots) (K : k.Sub (σ ⊕ ι)), P K ∧
    ∀ (Ω : Lin) [t : Tensor Ω] (j : SitedFieldEmbedding k Ω) A, (j K).relImage (directSumSub₂ fun s => A (f s)) = φ Ω t j A
  have const {X} (x : P X) : Rep fun _ _ j _ => j X :=
    ⟨Empty, inferInstance, Empty.elim, X.comap .snd, P.comap x, fun _ _ j _ => by ext; simp⟩
  have op (C : k.Sub ((ι ⊕ ι) ⊕ ι)) (c : P C) {φ χ} : Rep φ → Rep χ → Rep fun Ω t j A => (j C).relImage ((φ Ω t j A).prod (χ Ω t j A))
    | ⟨σ, _, f, K, a, b⟩, ⟨σ', _, f', K', a', b'⟩ =>
      ⟨σ ⊕ σ', inferInstance, Sum.elim f f', _, P.relComp c (P.relProd a a'), fun _ _ j _ => by simp [directSum_sum_eq_prod, b, b']⟩
  have inf {φ χ} (a : Rep φ) (b : Rep χ) : Rep (φ ⊓ χ) := by
    convert op _ (P.relSymm (P.relOfMat (f := .pair 1 1))) a b using 1; funext Ω t j A; ext; simp [Φ]
  have sup {φ χ} (a : Rep φ) (b : Rep χ) : Rep (φ ⊔ χ) := by
    convert op _ (P.relOfMat (f := .fst + .snd)) a b using 1; funext Ω t j A; simp [Φ, Lin.Sub.sup_eq_map]
  have bot : Rep ⊥ := by convert const P.bot using 1; funext Ω t j A; simp [Φ]
  have top : Rep ⊤ := by convert const P.top using 1; funext Ω t j A; simp [Φ]
  have sort (a) := sorted_induction (X := fun i _ _ j A => (j e.rel).relImage (directSumSub₂ fun s => A (i, s))) (j := n + 1) Rep top bot sup inf
    (fun i _ => ⟨_, inferInstance, (i, ·), _, r, fun _ _ _ _ => rfl⟩) a
  obtain ⟨σ, _, f, K, a, b⟩ := Finset.sup_induction (s := .univ) (p := Rep) bot (fun _ a _ => sup a) fun (a : Fin (n + 1)) _ =>
    inf (sort (a + 1)) (const (P.pow (Q := equalLabelPartition u n a) (m.partition a)))
  refine ⟨σ, inferInstance, f, K, a, fun Ω t j A => (b Ω j A).trans ?_⟩
  simp only [Φ, Finset.sup_apply, Pi.inf_apply, Lax.map_pow]
  exact Finset.sup_congr rfl fun a _ => congrArg (· ⊓ _) (map_sorted (fun φ : Φ => φ Ω t j A) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) ..)

variable [Complete Ω] [Complete Ω'] {e}

section
variable (c : S.Countable) (r : On S e.rel) (j : SitedFieldEmbedding k Ω) {T : B → Λ → Ω.Sub Unit} {g : e.Frames → Equiv.Perm Site}
include c r

private theorem vote_eventually_mixture_eval_eq_of_placed (h : Placed S e.frame fun s => perm (g (e.frame s)) (e.kernels T s)) (v) :
    ∀ᶠ g' in fresh e.Frames, subspaceMixtureVote v S (e.eval j T g') = subspaceMixtureVote v S (e.eval j T g) := by
  filter_upwards [(tendsto_fresh_mul 1 g⁻¹).eventually (h.conj c)] with g' ⟨π, f, eq⟩
  simp only [one_mul, Pi.inv_apply, perm_mul, perm_inv_perm] at eq
  rw [← vote_mixture_perm f (e.eval j T g)]
  simp [eval, Layout.input, spread, On.fixed (j.on r) f, eq]

theorem vote_mixture_eq_of_placed (h : Placed S e.frame fun s => perm (g (e.frame s)) (e.kernels T s)) : e.formulaMixtureVote u S j T = subspaceMixtureVote (u.image j.toEmb) S (e.eval j T g) :=
  (tendsto_nhds_of_eventually_eq (vote_eventually_mixture_eval_eq_of_placed c r j h _)).limUnder_eq

theorem vote_eventually_mixture_eq_eval (u T) : ∀ᶠ g in fresh e.Frames, e.formulaMixtureVote u S j T = subspaceMixtureVote (u.image j.toEmb) S (e.eval j T g) :=
  (eventually_placed c _ _).mono fun _ => vote_mixture_eq_of_placed c r j

end

variable (b : IsUniformDisjointLabel u S R) (r : On S e.rel)
include b r

theorem vote_exists_gap_mixture_lt {ε : ℝ} (p : 0 < ε) :
    ∃ e' : Formula k B Λ ι, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding k Ω) (T), e'.gap j T (e.formulaMixtureVote u S j T) < ε := by
  classical
  obtain ⟨n, l⟩ := (((tendsto_const_nhds (x := (Nat.card ι : ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1))))).eventually_lt_const p).exists
  obtain ⟨σ, _, f, K, on, eq⟩ := e.exists_sortedMixture (P := On (S ∪ R)) (fun V => On.inr (b.on V)) (On.inl r) n
  let e' : Formula k B Λ ι := ⟨⟨σ, _, Set.rangeFactorization fun s => ((f s).1, e.frame (f s).2), fun a => e.kind a.1.2, fun s => e.label (f s).2⟩, K⟩
  refine ⟨e', fun j T => ?_⟩
  obtain ⟨g, h⟩ := (eventually_placed b.shared e.frame (e.kernels T)).exists
  obtain ⟨U, d, c, o⟩ := On.exists_countable_family h.off
  obtain ⟨π, copies, off⟩ := exists_copies ℕ b.shared c b.countable (Set.subset_compl_iff_disjoint_left.1 d)
  have : Placed (S ∪ R) e'.frame fun s => perm (π (f s).1 * g (e.frame (f s).2)) (e.kernels T (f s).2) := by
    simp only [perm_mul]
    refine ⟨fun s => On.compl (On.image (o _) _) ((copies.shared _).union_left (off _)), fun {s t} n => ?_⟩
    by_cases i : (f s).1 = (f t).1
    · rw [i]; exact (h.indep fun a => n (Subtype.ext (Prod.ext i a))).perm _
    · exact On.indep (On.image (o _) _) (On.image (o _) _) (copies.pairwise i)
  rw [vote_mixture_eq_of_placed b.shared r j h, gap_eq_of_placed (e := e') (g := fun a => π a.1.1 * g a.1.2) this (b.shared.union b.countable) ((b.image j).on_subspaceMixtureVote _) on,
    dist_comm]
  refine lt_of_le_of_lt (b := Nat.card ι / √(n + 1)) ?_ l
  convert (b.image j).dist_sortedMixture_le (X := e.eval j T g) copies off ((On _).relImage (On.inl (j.on r)) (On.inr ((On _).directSumSub_mem o))) n using 2
  refine (eq _ j fun a => perm (π a.1 * g (e.frame a.2)) (e.kernels T a.2)).trans ?_
  simp [eval, Layout.input, spread, On.fixed (j.on r) (copies.fix _), perm_mul]

variable (j : SitedFieldEmbedding k Ω) (T : B → Λ → Ω.Sub Unit)

theorem vote_invariants_mixture : invariants j T (e.formulaMixtureVote u S j T) := fun _ p => (vote_exists_gap_mixture_lt b r p).imp fun _ h => h j T

theorem on_formulaMixtureVote : On (S ∪ R) (e.formulaMixtureVote u S j T) := let ⟨_, h⟩ := (vote_eventually_mixture_eq_eval b.shared r j u T).exists; h ▸ (b.image j).on_subspaceMixtureVote _

theorem rk_formulaMixtureVote : rk (e.formulaMixtureVote u S j T) = e.rank j T := by
  obtain ⟨_, h, k⟩ := ((vote_eventually_mixture_eq_eval b.shared r j u T).and (e.eventually_rank j T)).exists
  rw [h, (b.image j).rk_subspaceMixtureVote, k]

theorem vote_dist_mixture_le_gap {X} (x : On S X) : dist X (e.formulaMixtureVote u S j T) ≤ e.gap j T X := by
  obtain ⟨g, h, k⟩ := ((vote_eventually_mixture_eq_eval b.shared r j u T).and (e.eventually_gap j T X)).exists
  simpa only [h, k, (b.image j).vote_mixture_eq_self_of_on x] using (b.image j).dist_subspaceMixtureVote_le X (e.eval j T g)

theorem dist_formulaMixtureVote_le (T') : dist (e.formulaMixtureVote u S j T) (e.formulaMixtureVote u S j T') ≤ ∑ s, dist (e.kernels T s) (e.kernels T' s) := by
  obtain ⟨g, h, k⟩ := ((vote_eventually_mixture_eq_eval b.shared r j u T).and (vote_eventually_mixture_eq_eval b.shared r j u T')).exists
  grw [h, k, (b.image j).dist_subspaceMixtureVote_le, eval, eval, dist_relImage]; simp [Layout.input, spread]

variable {j T} {j' : SitedFieldEmbedding k Ω'} {T' : B → Λ → Ω'.Sub Unit}

theorem eq_mixture_of_gap_le_for_vote {X} (h : ∀ (e' : Formula k B Λ ι) ε, (∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding k Ω) (T), e'.gap j T (e.formulaMixtureVote u S j T) < ε) → e'.gap j T X ≤ ε) :
    X = e.formulaMixtureVote u S j T := eq_of_forall_dist_le fun ε p => by
  obtain ⟨e', l⟩ := vote_exists_gap_mixture_lt b r (half_pos p)
  linarith [e'.dist_le_gap j T X (e.formulaMixtureVote u S j T), h e' _ l, l j T]

theorem map_formulaMixtureVote (i : SitedFieldEmbedding Ω Ω') : i (e.formulaMixtureVote u S j T) = e.formulaMixtureVote u S (i.comp j) fun b l => i (T b l) :=
  eq_mixture_of_gap_le_for_vote b r fun e' _ l => (e'.gap_emb ..).trans_le (l j T).le

theorem vote_emb_mixture (h : SameCounts j T j' T') : h.emb (e.formulaMixtureVote u S j T) = e.formulaMixtureVote u S j' T' :=
  eq_mixture_of_gap_le_for_vote b r fun e' _ l => (h.gap_emb (vote_invariants_mixture b r j T) e').trans_le (l j T).le

theorem vote_mixture_eq_of_alike {T'} (h : ∀ b, Alike (T b) (T' b)) : e.formulaMixtureVote u S j T = e.formulaMixtureVote u S j T' :=
  eq_mixture_of_gap_le_for_vote b r fun e' _ l => (e'.gap_eq_of_alike j h _).ge.trans (l j T).le

theorem vote_point_mixture {y : Point Ω Ω'} (o : y.Over j j') (h : SameCounts j T j' fun b l => y (T b l)) : y (e.formulaMixtureVote u S j T) = e.formulaMixtureVote u S j' fun b l => y (T b l) :=
  eq_mixture_of_gap_le_for_vote b r fun e' _ l => (h.gap_point o e' _).trans (l j T).le

theorem vote_ulim_mixture {I : Type} [Countable I] (𝒰 : Ultrafilter I) {E : I → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)] [Complete (FieldUltraproduct 𝒰 E)] (j : ∀ i, SitedFieldEmbedding k (E i))
    (T : ∀ i, B → Λ → (E i).Sub Unit) : (ulim 𝒰 fun i => e.formulaMixtureVote u S (j i) (T i)) = e.formulaMixtureVote u S (.ulim 𝒰 j) fun b l => ulim 𝒰 (T · b l) :=
  eq_mixture_of_gap_le_for_vote b r fun e' _ l => le_of_tendsto' (e'.tendsto_gap 𝒰 j T _) fun _ => (l ..).le

end Grand.Formula
