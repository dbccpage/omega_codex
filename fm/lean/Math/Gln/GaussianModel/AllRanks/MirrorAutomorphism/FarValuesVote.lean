import Gln.GaussianModel.AllRanks.AmbientModel.MixtureInvarianceVote
import Gln.GaussianModel.MaassForms.Descent.TameElements.Oscillation
import Gln.GaussianModel.MaassForms.Curve.Slopes
import Gln.GaussianModel.MaassForms.RichFields.LimitsOfTypes

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Lin.Sub Filter Topology

variable {k Ω : Lin} [Tensor k] {B Λ ι κ I : Type} [Finite ι] [Finite κ] {u : Label k ℝ} {S R : Set Site} {ε δ c d : ℝ} {e : Formula k B Λ ι}
  {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]

section
variable [Tensor Ω]

structure IsSubadditiveBoundCost (F : SubField Ω) (H : ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ → Prop) : Prop where
  free {ι : Type} [Finite ι] {X : Ω.Sub ι} : F X → H X 0
  inf {ι : Type} [Finite ι] {X Y : Ω.Sub ι} {c d} : H X c → H Y d → H (X ⊓ Y) (c + d)
  map {ι κ : Type} [Finite ι] [Finite κ] {X : Ω.Sub ι} {c} (f : Mat ι κ) : H X c → H (X.map f) c
  comap {ι κ : Type} [Finite ι] [Finite κ] {X : Ω.Sub ι} {c} (f : Mat κ ι) : H X c → H (X.comap f) c
  perm {ι : Type} [Finite ι] {X : Ω.Sub ι} {c} (g) : H X c → H (perm g X) c

namespace IsSubadditiveBoundCost
variable {F : SubField Ω} {H : ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ → Prop} (h : IsSubadditiveBoundCost F @H)
include h

protected theorem directSumSub_bound {σ : Type} [Fintype σ] {K : σ → Ω.Sub Unit} {c : σ → ℝ} (l : ∀ s, H (K s) (c s)) : H (directSumSub₂ K) (∑ s, c s) := by
  rw [show directSumSub₂ K = Finset.univ.inf fun s => (K s).comap (.pull fun _ => s) by ext; simp]
  induction (Finset.univ : Finset σ) using Finset.cons_induction with
  | empty => exact h.free (Class.top _)
  | cons s _ _ i => rw [Finset.inf_cons, Finset.sum_cons]; exact h.inf (h.comap _ (l s)) i

protected theorem relImage {Z : Ω.Sub (ι ⊕ κ)} {X : Ω.Sub ι} (z : F Z) (x : H X c) : H (Z.relImage X) c :=
  h.map _ (add_zero c ▸ h.inf (h.comap _ x) (h.free z))

protected theorem pow {X : Ω.Sub Unit} (n : ℕ) (x : H X c) : H (X.pow (Fin n)) (n * c) := by
  convert h.directSumSub_bound fun _ : Fin n => x; exacts [by ext; simp, by simp]

theorem eval {j : SitedFieldEmbedding k Ω} {T : B → Λ → Ω.Sub Unit} (z : F (j e.rel)) (l : ∀ b l, H (T b l) c) (g) : H (e.eval j T g) (Fintype.card e.Slots * c) := by
  simpa [Formula.eval, spread] using h.relImage z (h.directSumSub_bound fun s => h.perm (g (e.frame s)) (l (e.kind (e.frame s)) (e.label s)))

end IsSubadditiveBoundCost

variable [Complete Ω]

theorem vote_exists_dist_coordInvariant_le (b : IsUniformDisjointLabel u S R) (r : On S e.rel) (p : 0 < ε) : ∃ δ > 0, ∀ (j : SitedFieldEmbedding k Ω) (T T' : B → Λ → Ω.Sub Unit),
    (∀ b, Akin δ (T b) (T' b)) → dist (e.formulaMixtureVote u S j T) (e.formulaMixtureVote u S j T') ≤ ε := by
  obtain ⟨f, h⟩ := Formula.vote_exists_gap_mixture_lt b r (div_pos p three_pos)
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt (div_pos p three_pos) (6 * f.weight)
  refine ⟨δ, z, fun j T T' a => ?_⟩
  linarith [h j T, h j T', f.dist_le_gap j T (e.formulaMixtureVote u S j T) (e.formulaMixtureVote u S j T'),
    (abs_le.1 (f.abs_gap_sub_le j (T := T) (T' := T') z.le (fun _ => (a _).comp _) (e.formulaMixtureVote u S j T'))).2]

variable [IsRich Ω] {C : Curve Ω G P} {v : C.Var} {j : SitedFieldEmbedding k Ω} {T : B → Λ → Ω.Sub Unit} {X Y : Ω.Sub ι} {β : Profile G}

variable (v) in
theorem isNonincreasing_height_le_for_cost : IsSubadditiveBoundCost v.const fun X c => v.Subbundle₃ X ∧ v.ht X ≤ c where
  free h := (v.const_iff.1 h).imp_right Eq.le
  inf x y := ⟨v.Subbundle₃.inf x.1 y.1, by linarith [v.ht_sup_inf x.1 y.1, v.ht_nonneg (v.Subbundle₃.sup x.1 y.1)]⟩
  map f x := ⟨v.Subbundle₃.map x.1, by linarith [v.ht_exact x.1 f, v.ht_nonneg (v.Subbundle₃.inf x.1 (v.Subbundle₃.comap (f := f) v.Subbundle₃.bot))]⟩
  comap f x := ⟨v.Subbundle₃.comap x.1, (v.ht_comap_le x.1 f).trans x.2⟩
  perm := by simp

variable (v) in
theorem isNonincreasing_halfOscillationLe_for_cost (p : 0 < β.mass) : IsSubadditiveBoundCost v.const fun X c => v.Subbundle₃ X ∧ HalfOscillationLe v X β c where
  free h := ⟨(v.const_iff.1 h).1, fun U m o => by rw [v.Γ_const m h o, Frame.jets, Frame.mark, excess_eq_zero₂.2 le_sup_right, zero_div]⟩
  inf x y := ⟨v.Subbundle₃.inf x.1 y.1, x.2.inf x.1 p y.2 y.1⟩
  map f x := ⟨v.Subbundle₃.map x.1, x.2.map x.1 p f⟩
  comap f x := ⟨v.Subbundle₃.comap x.1, x.2.comap x.1 p f⟩
  perm g x := ⟨(v.subbundle_perm g).2 x.1, x.2.perm x.1 p g⟩

theorem oscLe_of_dist (h : HalfOscillationLe v X β c) (x : v.Subbundle₃ X) (y : v.Subbundle₃ Y) (p : 0 < β.mass) (l : dist Y X < δ) : HalfOscillationLe v Y β (c + δ * β.mass) := by
  have z := v.Subbundle₃.inf y x
  have t {Z : Ω.Sub ι} (z : v.Subbundle₃ Z) : Tendsto (fun w => v.h0 Z w - v.h0 Z (w - β.mass)) atTop (𝓝 (β.mass * rk Z)) := by
    convert (((v.tendsto_ht z).comp (tendsto_atTop_add_const_right _ (-β.mass) tendsto_id)).sub (v.tendsto_ht z)).add_const (β.mass * rk Z) using 2 <;>
      simp [← sub_eq_add_neg]
    ring
  refine .of_frames y p ((((t y).sub (t z)).eventually_lt_const (u := (δ - exc X Y) * β.mass) (by rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂ Y] at l; nlinarith)).mono fun w a => ?_)
  obtain ⟨U, m, rfl, o, o'⟩ := Oscillation.exists_frame v w Y X
  refine ⟨U, m, rfl, o, ?_⟩
  have jy := v.jets_Γ m ⟨y.1, o⟩ (β.about v.pt)
  have jz := v.jets_Γ m ⟨z.1, Class.inf _ o o'⟩ (β.about v.pt)
  have t := U.jets_triangle o' o (β.about v.pt) (v.Γ U X)
  rw [Divisor.mass_about] at jy jz t
  suffices U.jets (β.about v.pt) (v.Γ U Y) Y + U.jets (β.about v.pt) (v.Γ U (Y ⊓ X)) ⊥ ≤
    U.jets (β.about v.pt) (v.Γ U X) Y + U.jets (β.about v.pt) (v.Γ U Y) ⊥ by linarith [h U m o']
  simp only [Frame.jets, ← add_div]
  refine div_le_div_of_nonneg_right ?_ U.unit_pos.le
  have a := excess_mono₃ (le_refl (v.Γ U Y)) (sup_le_sup_left (show U.mark (β.about v.pt) ⊥ ≤ U.mark (β.about v.pt) Y by simp [Frame.mark]) (v.Γ U (Y ⊓ X)))
  have b := excess_mono₃ (v.Γ_mono U (inf_le_right : Y ⊓ X ≤ X)) (le_refl (U.mark (β.about v.pt) Y))
  simp only [exc, ← sup_assoc, sup_eq_left.2 (v.Γ_mono U (inf_le_left : Y ⊓ X ≤ Y))] at a b ⊢
  linarith

theorem thin_oscLe (α : Profile G) (p : 0 < δ) : ∀ᶠ β in thin G, ∀ U ∈ v.frames, HalfOscillationLe v (U.K (α.about v.pt)) β (U.unit * δ * β.mass) := by
  obtain ⟨η, l, z⟩ := ((((α.tendsto_mass_lower).eventually_const_lt (sub_lt_self _ p)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  filter_upwards [α.thin_isBox (P := P) z, thin_mass_pos] with β box q U m
  refine .of_frames (v.subbundle_kernel m α) q (.of_forall fun w => ?_)
  obtain ⟨V, n, e, d⟩ := v.exists_frame w U.countable
  have o E := On.mono (U.on_K E) d.subset_compl_left
  refine ⟨V, n, e, o _, (V.jets_triangle (o ((α.lower η).about v.pt)) (o _) ..).trans ?_⟩
  have le : α.lower η ≤ α := fun g => by simp
  rw [v.Γ_K n m d, Frame.jets, excess_eq_zero₂.2 ((U.D_le_box V (box v.pt)).trans (by simpa [Frame.box, Frame.mark] using le_sup_of_le_left inf_le_right))]
  have k := U.excess_kernel_le ((α.lower η).about v.pt) (α.about v.pt)
  rw [Divisor.mass_sub (Divisor.about_mono le _)] at k
  simp only [Divisor.mass_about, zero_div, zero_add] at k ⊢
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (k.trans (mul_le_mul_of_nonneg_left (by linarith) U.unit_pos.le)) q.le

theorem nearValues_directSum {σ : Type} [Fintype σ] {K : σ → Ω.Sub Unit} (f : ∀ s, v.field (K s)) :
    NearValues (far G P) v.val (directSumSub₂ K) fun y => directSumSub₂ fun s => v.val y (K s) := by
  have (K : σ → Ω.Sub Unit) : directSumSub₂ K = Finset.univ.inf fun s => (K s).comap (.pull fun _ => s) := by ext; simp
  simp only [this]
  exact v.becomeGeneric.finsetInf (fun s => v.becomeGeneric.comap (.self (f s)) _) _

theorem tendsto_val_relImage {σ : Type} [Fintype σ] {K : σ → Ω.Sub Unit} {Z : Ω.Sub (σ ⊕ ι)} (z : v.const Z) (f : ∀ s, v.field (K s)) :
    Tendsto (fun y => dist (v.val y (Z.relImage (directSumSub₂ K))) (Z.relImage (directSumSub₂ fun s => v.val y (K s)))) (far G P) (𝓝 0) := by
  simpa only [(v.fixes _).eq z] using (v.becomeGeneric.relImage (.self (v.const_le z)) (nearValues_directSum f)).tendsto

section
variable {l : Filter I} [l.NeBot] {y : I → P} (t : Tendsto y l (far G P)) {Z : I → Ω.Sub ι}
include t

theorem dist_le_of_values (a : v.field X) (b : v.field Y) (h : ∀ᶠ i in l, dist (v.val (y i) X) (Z i) ≤ c) (k : ∀ᶠ i in l, dist (v.val (y i) Y) (Z i) ≤ d) :
    dist X Y ≤ c + d :=
  le_of_tendsto ((v.tendsto_dist_val a b).comp t) ((h.and k).mono fun _ h => (dist_triangle_right ..).trans (add_le_add h.1 h.2))

theorem exists_function_of_near (h : ∀ ε > 0, ∃ X, (v.Subbundle₃ X ∧ v.ht X ≤ c) ∧ ∀ᶠ i in l, dist (v.val (y i) X) (Z i) ≤ ε) :
    ∃ X, (v.Subbundle₃ X ∧ v.ht X ≤ c) ∧ Tendsto (fun i => dist (v.val (y i) X) (Z i)) l (𝓝 0) := by
  choose A a h using fun n : ℕ => h (2⁻¹ ^ n) (by positivity)
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) (by norm_num)
  obtain ⟨X, x⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := A) 2⁻¹ (1 + 2⁻¹) (by norm_num) fun n =>
    (dist_le_of_values t (a _).1.1 (a _).1.1 (h _) (h _)).trans_eq (by ring))
  have b := (v.isClosed_ht_le c).mem_of_tendsto x (.of_forall a)
  refine ⟨X, b, tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le dist_nonneg, fun ε p => ?_⟩⟩
  obtain ⟨n, d⟩ := (((tendsto_iff_dist_tendsto_zero.1 x).add z).eventually_lt_const (u := ε) (by simpa)).exists
  exact (h n).mono fun i h => (dist_triangle_left ..).trans_lt ((add_le_add ((v.val (y i)).dist_le (a n).1.1 b.1.1) h).trans_lt d)

end

variable (b : IsUniformDisjointLabel u S R) (r : On S e.rel)
include b r

theorem vote_tendsto_val_coordInvariant (s : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), v.const (j X)) (f : ∀ b l, v.field (T b l)) :
    Tendsto (fun y => dist (v.val y (e.formulaMixtureVote u S j T)) (e.formulaMixtureVote u S j fun b l => v.val y (T b l))) (far G P) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le dist_nonneg, fun ε p => ?_⟩
  obtain ⟨e', h⟩ := Formula.vote_exists_gap_mixture_lt b r (div_pos p three_pos)
  have x := invariants_le (F := v.field) (fun X => v.const_le (s X)) f (Formula.vote_invariants_mixture b r j T)
  obtain ⟨A, c, o⟩ := Oscillation.exists_sites e'.rel
  have c := c.union (b.shared.union b.countable)
  obtain ⟨g, a⟩ := (eventually_placed c e'.frame (e'.kernels T)).exists
  have m t := v.field.perm_mem (g (e'.frame t)) (f (e'.kind (e'.frame t)) (e'.label t))
  have q y g b l := (v.val y).map_perm g (f b l)
  have t : Tendsto (fun y => dist (v.val y (e'.eval j T g)) (e'.eval j (fun b l => v.val y (T b l)) g)) (far G P) (𝓝 0) := by
    simpa only [q, Formula.eval, spread] using tendsto_val_relImage (s e'.rel) m
  filter_upwards [t.eventually_lt_const (div_pos p three_pos)] with y t
  have w := On.inr (S := A) (Formula.on_formulaMixtureVote b r j T)
  have k := Formula.gap_eq_of_placed (j := j) a c w (On.inl o)
  have l := Formula.gap_eq_of_placed (e := e') (j := j) (T := fun b l => v.val y (T b l)) (g := g)
    ⟨fun t => by simpa only [q] using (v.val y).on (m t) (a.off t),
      fun n => by simpa only [q] using (v.val y).indep (m _) (m _) (a.indep n)⟩ c ((v.val y).on x w) (On.inl o)
  have d := (v.val y).dist_le (Y := e'.eval j T g) x (Class.relImage _ (v.const_le (s e'.rel)) (Class.directSumSub_mem _ m))
  have := dist_triangle (v.val y (e.formulaMixtureVote u S j T)) (v.val y (e'.eval j T g)) (e'.eval j (fun b l => v.val y (T b l)) g)
  refine (e'.dist_le_gap j (fun b l => v.val y (T b l)) ..).trans_lt ?_
  linarith [h j T, h j fun b l => v.val y (T b l)]

end

variable [World Ω] [IsRich Ω] {C : Curve Ω G P} {v : C.Var} {j : SitedFieldEmbedding k Ω} {T : B → Λ → Ω.Sub Unit} (w : v.IsFunctionFieldOf) (b : IsUniformDisjointLabel u S R) (r : On S e.rel)
  (s : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), v.const (j X))
include w b r s

theorem vote_height_coordInvariant_le (h : ∀ b l, v.Subbundle₃ (T b l) ∧ v.ht (T b l) ≤ c) : v.Subbundle₃ (e.formulaMixtureVote u S j T) ∧ v.ht (e.formulaMixtureVote u S j T) ≤ Fintype.card e.Slots * c := by
  obtain ⟨g, q⟩ := (Formula.vote_eventually_mixture_eq_eval b.shared r j u T).exists
  have x := (isNonincreasing_height_le_for_cost v).eval (s e.rel) h g
  rw [← w.bdl_iff, ← w.ht_eq] at x ⊢
  rw [q]
  exact ((b.image j).vote_bdl_mixture_and_ht_le (fun _ => w.neutral_iff.2 (s _)) x.1).imp_right (·.trans x.2)

theorem vote_exists_halfOscillationLe_coordInvariant (p : 0 < ε) : ∃ D : ℕ, ∀ (T : B → Λ → Ω.Sub Unit) c, (∀ b l, v.Subbundle₃ (T b l) ∧ v.ht (T b l) ≤ c) → ∀ (β : Profile G) d, 0 < β.mass →
    (∀ b l, HalfOscillationLe v (T b l) β d) → HalfOscillationLe v (e.formulaMixtureVote u S j T) β (D * d + ε * β.mass) := by
  obtain ⟨f, h⟩ := Formula.vote_exists_gap_mixture_lt b r p
  refine ⟨Fintype.card f.Slots, fun T c t β d z o => ?_⟩
  obtain ⟨g, q⟩ := (f.eventually_gap j T (e.formulaMixtureVote u S j T)).exists
  have x := (isNonincreasing_halfOscillationLe_for_cost v z).eval (s f.rel) (fun b l => ⟨(t b l).1, o b l⟩) g
  exact oscLe_of_dist x.2 x.1 (vote_height_coordInvariant_le w b r s t).1 z (q.trans_lt (h j T))

end Grand.Mirror
