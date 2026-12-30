import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Depth.RungeKey
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Depth.Exponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PolarParts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Evaluation
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z U C : Set (Pt p R)} {m : ℤ} {f g : Pt p R → ℝ}

structure IsDeepSpace (Z : Set (Pt p R)) (m : ℤ) : Prop where
  space : IsSpace Z
  deep : Deep Z m

namespace DepthOfSections

theorem of_open (h : ∀ D ⊆ Z, IsCompact D → ∃ U, OpenIn U Z ∧ D ⊆ U ∧ Deep U m) : Deep Z m := fun r hr j hj a c => by
  obtain ⟨D, sub, hD, n⟩ := c.supp
  obtain ⟨_, ⟨O, o, rfl⟩, le, h⟩ := h D sub hD
  exact (isSoft_small hr.le).exact_extend ⟨O, o, rfl⟩ (h r hr j hj a
    ⟨⟨c.deg, fun x h => c.reg x h.1, D, le, hD, fun x h => n x ⟨h.1.1, h.2⟩⟩, fun x h => c.closed x h.1⟩) fun x h => n x ⟨h.1, fun k => h.2 (le k)⟩

theorem closedIn_diff (h : OpenIn U Z) : ClosedIn (Z \ U) Z := by
  obtain ⟨O, o, rfl⟩ := h; exact ⟨Oᶜ, o.isClosed_compl, Set.diff_self_inter⟩

theorem vanishes_diff {A : Type} [AddCommGroup A] {𝒞 : Cx (Pt p R) A} (s : 𝒞.IsSoft) (hZ : IsSpace Z) (o : OpenIn U Z)
    (h : 𝒞.Vanishes Z m) (k : 𝒞.Vanishes U (m + 1)) : 𝒞.Vanishes (Z \ U) m := fun a c => by
  have sub : U ⊆ Z := o.choose_spec.2.trans_subset Set.inter_subset_left
  obtain ⟨b, ⟨b1, b2, D, D1, D2, D3⟩, e⟩ := s.exists_lift hZ (closedIn_diff o) c.toChain
  have n : 𝒞.NullOn (Z \ U) (𝒞.d b) := fun x h => by simpa using sub_mem (c.closed x h) (s.d_null _ _ (e x h))
  obtain ⟨-, u, hu, e1⟩ := k _ ⟨s.chain_open o ⟨s.d_deg _ _ b1, fun x h => s.d_reg _ _ (b2 x h), D, D1, D2, fun x h => s.d_null _ _ (D3 x h)⟩ n,
    fun _ _ => s.d_d _ ▸ zero_mem _⟩
  rw [add_sub_cancel_right] at hu
  obtain ⟨v, ⟨v1, v2, E, E1, E2, E3⟩, e2, e3⟩ := s.exists_extend o hu
  have cl : 𝒞.Closed Z m (b - v) := by
    refine ⟨⟨sub_mem b1 v1, fun x h => sub_mem (b2 x h) ?_, D ∪ E, Set.union_subset D1 (E1.trans sub), D2.union E2,
      fun x h => sub_mem (D3 x ⟨h.1, h.2 ∘ .inl⟩) ?_⟩, fun x h => ?_⟩ <;> by_cases i : x ∈ U
    exacts [v2 x i, s.le _ (e3 x ⟨h, i⟩), E3 x ⟨i, h.2 ∘ .inr⟩, e3 x ⟨h.1, i⟩, by simpa using add_mem (e1 x i) (s.d_null _ _ (e2 x i)),
      by simpa using sub_mem (n x ⟨h, i⟩) (s.d_null _ _ (e3 x ⟨h, i⟩))]
  obtain ⟨-, w, hw, e4⟩ := (h _ cl).restrict (closedIn_diff o)
  exact ⟨c.deg, w, hw, fun x h => by convert add_mem (add_mem (e x h) (e3 x h)) (e4 x h) using 1; abel⟩

theorem openIn_lt (hf : ContinuousOn f Z) (hg : ContinuousOn g Z) : OpenIn {x ∈ Z | f x < g x} Z :=
  (continuousOn_iff'.1 (hf.prodMk hg) _ isOpen_lt_prod).imp fun _ => .imp_right fun e => (Set.inter_comm _ _).trans (e.trans (Set.inter_comm _ _))

end DepthOfSections

namespace IsDeepSpace
open DepthOfSections

theorem congr (h : IsDeepSpace Z m) (e : ∀ x, x ∈ Z ↔ x ∈ U) : IsDeepSpace U m := Set.ext e ▸ h

theorem diff (h : IsDeepSpace Z (m - 1)) (o : OpenIn U Z) (k : IsDeepSpace U m) : IsDeepSpace (Z \ U) (m - 1) :=
  ⟨h.1.closedIn (closedIn_diff o), fun r hr j hj => vanishes_diff (isSoft_small hr.le) h.1 o (h.2 r hr j hj) (k.2 r hr _ (by omega))⟩

section
variable (h : IsDeepSpace Z m) (hC : IsCompact C) (sub : Z ⊆ C)
include h hC sub

theorem lt' (hf : Root C f) (hg : Root C g) {δ : ℝ} (hδ : 0 < δ) (le : ∀ x ∈ Z, g x ≤ f x → δ ≤ f x) : IsDeepSpace {x ∈ Z | f x < g x} m := by
  have o := openIn_lt (hf.continuousOn.mono sub) (hg.continuousOn.mono sub)
  refine ⟨h.1.openIn o, key h.2 h.1 o fun D s hD η hη => ?_⟩
  obtain ⟨a, b, d, ε, hε, H⟩ := hf.separate hC hg hD (fun x m => sub (s m).1) (fun x m => (s m).2) hδ hη
  exact ⟨a, b, d, ε, hε, fun x m => (H x (sub m)).imp_right (.imp_right <| .imp_right (.imp_right fun H n => have := not_lt.1 fun l => n ⟨m, l⟩; H ⟨this, le x m this⟩))⟩

theorem lt (hf : Root C f) (hg : Root C g) : IsDeepSpace {x ∈ Z | f x < g x} m := by
  have c := hg.continuousOn.mono sub
  refine ⟨h.1.openIn (openIn_lt (hf.continuousOn.mono sub) c), of_open fun D s hD => ?_⟩
  obtain ⟨ε, hε, le⟩ := hD.exists_forall_le' (c.mono fun x m => (s m).1) fun x m => (hf.1 x (sub (s m).1)).trans_lt (s m).2
  obtain ⟨δ, hδ, l⟩ := exists_between hε
  exact ⟨_, openIn_lt (continuousOn_const (c := δ)) (c.mono (Set.sep_subset _ _)), fun x m => ⟨s m, l.trans_le (le x m)⟩,
    (((h.lt' hC sub (.const hC hδ.le) hg hδ fun _ _ _ => le_rfl).lt' hC (fun _ m => sub m.1) hf hg hδ fun _ m => m.2.le.trans).congr fun _ => and_right_comm).2⟩

theorem eq (hf : Root C f) (hg : Root C g) : IsDeepSpace {x ∈ Z | f x = g x} (m - 1) := by
  have a := hf.continuousOn.mono sub; have b := hg.continuousOn.mono sub
  refine ((diff ⟨h.1, fun r hr j hj => h.2 r hr j (by omega)⟩ (openIn_lt a b) (h.lt hC sub hf hg)).diff
    (openIn_lt (b.mono Set.diff_subset) (a.mono Set.diff_subset)) ((h.lt hC sub hg hf).congr fun x => ?_)).congr fun x => ?_
  all_goals simp only [Set.mem_diff, Set.mem_setOf_eq]; grind

theorem eqs {ι : Type} (s : Finset ι) {f g : ι → Pt p R → ℝ} (hf : ∀ i, Root C (f i)) (hg : ∀ i, Root C (g i)) :
    IsDeepSpace {x ∈ Z | ∀ i ∈ s, f i x = g i x} (m - s.card) := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s _ ih =>
    rw [Finset.card_cons, Nat.cast_succ, ← sub_sub]
    exact (ih.eq hC (fun _ m => sub m.1) (hf i) (hg i)).congr fun x => by simp only [Set.mem_setOf_eq, Finset.forall_mem_cons]; tauto
end

theorem all (h : IsDeepSpace Z m) {ι : Type} [Fintype ι] {P : ι → Pt p R → Prop} (H : ∀ i, ∀ U ⊆ Z, IsDeepSpace U m → IsDeepSpace {x ∈ U | P i x} m) : IsDeepSpace {x ∈ Z | ∀ i, P i x} m := by
  suffices ∀ s : Finset ι, IsDeepSpace {x ∈ Z | ∀ i ∈ s, P i x} m by simpa using this .univ
  intro s; induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s _ ih => exact (H i _ (Set.sep_subset _ _) ih).congr fun x => by simp only [Set.mem_setOf_eq, Finset.forall_mem_cons]; tauto

theorem lt_const (h : IsDeepSpace Z m) {a : R} (ha : ∀ n : ℕ, ∃ b, b ^ p ^ n = a) (le : ∀ x ∈ Z, x a ≤ 1) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) : IsDeepSpace {x ∈ Z | x a < ρ} m := by
  have o : OpenIn {x ∈ Z | x a < ρ} Z := openIn_lt (Pt.continuous_val a).continuousOn continuousOn_const
  refine ⟨h.1.openIn o, key h.2 h.1 o fun D s hD η hη => ?_⟩
  obtain ⟨ε, hε, l⟩ := hD.exists_forall_le' (f := fun x => ρ - x a) (continuous_const.sub (Pt.continuous_val a)).continuousOn fun x m => sub_pos.2 (s m).2
  obtain ⟨c, c1, c2⟩ : ∃ c : ℂ_[p], ‖c‖ ∈ Set.Ioo (max (ρ - ε) 0) ρ := by
    obtain ⟨t, ht⟩ := exists_between (max_lt (sub_lt_self ρ hε) hρ.1)
    obtain ⟨g, m, e⟩ := (Root.const (isCompact_singleton (x := Pt.of (.id ℂ_[p] ℂ_[p]))) (max_lt_iff.1 ht.1).2.le).mem 1 one_pos
    specialize e default; rw [Real.rpow_one] at e; subst e
    obtain ⟨_, h, c, rfl⟩ := mem_closure_iff.1 m _ (isOpen_Ioo.preimage (continuous_eval_const default)) ht
    exact ⟨c.1 / c.2, by rw [norm_div]; exact h⟩
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hη)).comp
    (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)).eventually_lt_const hρ.1).exists
  have n0 := pow_pos hp.1.pos n
  obtain ⟨a, rfl⟩ := ha n; obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c n0
  refine ⟨a, algebraMap _ _ c, 1, 2⁻¹, by simp, fun x m => ⟨by norm_num, ?_⟩⟩
  simp only [Pt.const, map_one, div_one, map_pow, norm_pow, Set.mem_setOf_eq, m, true_and, not_lt, max_lt_iff] at le l c1 c2 ⊢
  exact ⟨((pow_le_one_iff_of_nonneg (x.nonneg a) n0.ne').1 (le x m)).trans_lt hη, ((pow_lt_one_iff_of_nonneg (norm_nonneg c) n0.ne').1 (c2.trans hρ.2)).trans hη,
    fun m => lt_of_pow_lt_pow_left₀ (p ^ n) (norm_nonneg c) (by linarith [l x m]),
    fun m => ⟨lt_of_pow_lt_pow_left₀ _ (x.nonneg a) (c2.trans_le m), lt_of_pow_lt_pow_left₀ _ (x.nonneg a) (hn.trans_le m)⟩⟩

end IsDeepSpace

namespace DepthOfSections
variable {ι X : Type} [Fintype ι] {D : Disc p ι X} {Z : Set (Pt p (Hol D))} {ρ : ℝ}

variable (D) in
theorem roots_coord (i) (n : ℕ) : ∃ b, b ^ p ^ n = Hol.coord D i 1 := ⟨Hol.coord D i (ppow p (-n)), Hol.ext fun x => by
  rw [map_pow, PerfectoidCovers.ev_coord, PerfectoidCovers.ev_coord, ← AddChar.map_nsmul_eq_pow]; congr 1; ext; simp [ppow]
  exact mul_inv_cancel₀ (a := (p : ℚ) ^ n) (by simp [hp.1.ne_zero])⟩

theorem coord_lt {x} (h : x ∈ spec D) (i) : x (Hol.coord D i 1) < 1 :=
  let ⟨_, hρ, h⟩ := Set.mem_iUnion₂.1 h; (((mem_ball_iff D hρ).1 h).2 i).trans_lt hρ.2

def box (Z : Set (Pt p (Hol D))) (ρ : ℝ) := {x ∈ Z | ∀ i, x (Hol.coord D i 1) < ρ}

theorem box_subset (sub : Z ⊆ spec D) (hρ : ρ ∈ Set.Ioo 0 1) : box Z ρ ⊆ ball D ρ := fun _ m => (mem_ball_iff D hρ).2 ⟨sub m.1, fun i => (m.2 i).le⟩

theorem depth_box (h : IsDeepSpace Z m) (sub : Z ⊆ spec D) (hρ : ρ ∈ Set.Ioo 0 1) : IsDeepSpace (box Z ρ) m :=
  h.all fun i _ s h => h.lt_const (roots_coord D i) (fun _ m => (coord_lt (sub (s m)) i).le) hρ

theorem of_box (sub : Z ⊆ spec D) (h : ∀ ρ ∈ Set.Ioo 0 1, Deep (box Z ρ) m) : Deep Z m := of_open fun C s hC => by
  have : ∀ᶠ ρ in 𝓝 1, ∀ x ∈ C, ∀ i, x (Hol.coord D i 1) < ρ := hC.eventually_forall_of_forall_eventually fun x m =>
    eventually_all.2 fun i => (Pt.continuous_val _).snd'.continuousAt.eventually_lt continuousAt_fst (coord_lt (sub (s m)) i)
  obtain ⟨ρ, l, hρ⟩ := ((this.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT one_pos)).exists
  exact ⟨box Z ρ, ⟨{x | ∀ i, x (Hol.coord D i 1) < ρ}, by
    rw [Set.setOf_forall]; exact isOpen_iInter_of_finite fun _ => isOpen_lt (Pt.continuous_val _) continuous_const, rfl⟩, fun x m => ⟨s m, l x m⟩, h ρ hρ⟩

variable (D) in
theorem depth_spec₂ : IsDeepSpace (spec D) (Fintype.card ι) := ⟨isSpace_spec D, fun _ hr _ hj => vanishes_spec D hr hj.ne⟩

end DepthOfSections
end ArtinSoluble.L.BerkovichSpaces
