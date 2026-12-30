import Gln.GaussianModel.Cohomology.CommutingProjectors.Cocycle.HiddenVectors
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Defs
noncomputable section
namespace GaussianCohomology.Spin.Cocycle
open Set Function Filter Topology MeasureTheory GaussianFoundations.Laurent
open scoped RealInnerProductSpace
variable {R : Type} [OpField R] {κ b : ℝ} (o : Overlap R κ b) {ι Ω : Type} [MeasurableSpace Ω] {a a' : Frame} {γ : Sym} {T T' : Set Frame} {x y : R}

open Classical in
def tuple (u : ι → Label R ℝ) : Label R (ι → ℝ) := if h : ∃ P : Label R (ι → ℝ), ∀ i, P.map (· i) = u i then h.choose else .const R 0

theorem tuple_map (P : Label R Ω) {f : ι → Ω → ℝ} {m : ∀ i, Measurable (f i)} :
    tuple (fun i => P.map (f i) (m i)) = P.map (fun ω i => f i ω) (measurable_pi_iff.2 m) := by
  have h : ∃ Q : Label R (ι → ℝ), ∀ i, Q.map (· i) = P.map (f i) (m i) := ⟨P.map fun ω i => f i ω, by simp⟩
  exact (dite_eq_left h).trans (ext_pi fun i => (h.choose_spec i).trans (by simp))

@[simp] theorem smul_tuple (u : ι → Label R ℝ) : γ • tuple u = tuple fun i => γ • u i := by
  by_cases h : ∃ P : Label R (ι → ℝ), ∀ i, P.map (· i) = u i
  · obtain ⟨P, h⟩ := h; obtain rfl := funext h; simp [tuple_map]
  · rw [tuple, tuple, dite_eq_right h, dite_eq_right, Label.smul_const]
    exact fun ⟨P, k⟩ => h ⟨γ⁻¹ • P, fun i => by rw [← Label.smul_map, k, inv_smul_smul]⟩

theorem in_tuple {u : ι → Label R ℝ} {S : Subring R} (c : IsClosed (S : Set R)) (k : ∀ i, (u i).In S) : (tuple u).In S := by
  unfold tuple; split_ifs with h
  exacts [in_pi c fun i => h.choose_spec i ▸ k i, Label.in_const S.zero_mem S.one_mem _]

def part (i : ℕ) : Frame →[Sym] Frame := ⟨fun a => ⟨fun n => a (i.pair n), fun _ _ e => by simpa using a.injective e⟩, fun _ _ => rfl⟩

theorem parts_apart {F : ι → Frame} (sep : Pairwise (F · ⫫ F ·)) : Pairwise fun p q : ι × ℕ => part p.2 (F p.1) ⫫ part q.2 (F q.1) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ n
  obtain rfl | d := eq_or_ne s t
  · exact Frame.apart_frame.2 fun _ _ e => n (Prod.ext rfl (Nat.pair_eq_pair.1 ((F s).injective e)).1)
  · exact (((sep d).hom _).symm.hom _).symm

def parts (T : Set Frame) : Set Frame := range fun p : T × ℕ => part p.2 p.1

theorem mem_parts (h : a ∈ T) (i) : part i a ∈ parts T := ⟨(⟨a, h⟩, i), rfl⟩

theorem pairwise_parts (t : T.Pairwise (· ⫫ ·)) : (parts T).Pairwise (· ⫫ ·) := (parts_apart t.subtype).range_pairwise

def seen (T : Set Frame) : Subring R := .centralizer {x | ∀ a ∈ parts T, ∀ a' ∈ parts T, ∀ S, Commute x (lab o a a' S)}

theorem closed_seen : IsClosed (seen o T : Set R) := Set.isClosed_centralizer _

theorem seen_mono (l : T ⊆ T') : seen o T ≤ seen o T' :=
  have l : parts T ⊆ parts T' := range_subset_iff.2 fun p => mem_parts (l p.1.2) _
  fun _ h x k => h x fun a m a' m' => k a (l m) a' (l m')

theorem seen_commute (t : T.Pairwise (· ⫫ ·)) (h : x ∈ seen o T) (k : y ∈ seen o T) : Commute x y :=
  k x fun _ m _ m' _ => (h _ fun _ n _ n' _ => lab_commute_of_pairwise_apart o (pairwise_parts t) m m' n n' _ _).symm

def block (a a' : Frame) : Label R (ℕ × ℕ → ℝ) := tuple fun p => lab o (part p.1 a) (part p.2 a')

@[simp] theorem smul_block : γ • block o a a' = block o (γ • a) (γ • a') := by simp [block]

theorem in_block (h : a ∈ T := by simp) (k : a' ∈ T := by simp) : (block o a a').In (seen o T) :=
  in_tuple (closed_seen o) fun _ _ _ c => c _ (mem_parts h _) _ (mem_parts k _) _

theorem pairwise_insert (t : T.Pairwise (· ⫫ ·)) (h : ∀ c ∈ T, a ⫫ c) : (insert a T).Pairwise (· ⫫ ·) := t.insert fun c m _ => ⟨h c m, (h c m).symm⟩

variable {n : ℕ} (o : Overlap R κ n) (pos : 0 < κ)
local notation "E" => EuclideanSpace ℝ (Fin n)
include pos

theorem exists_cover : ∃ (Y : Cover R (Orth E)) (s : Frame →[Sym] Label R E), (∀ a, (s a).In (seen o {a})) ∧ ∀ a a', a ⫫ a' →
    (Y a a').In (seen o {a, a'}) ∧ o.g (part 0 a) (part 0 a') = ((Y a a').pair ((s a).pair (s a'))).map fun p => ⟪p.2.1, p.1 • p.2.2⟫ := by
  obtain ⟨σ, c, A, mσ, mc, hσ, hc⟩ := exists_bases E √κ⁻¹
  have model {m} {F : Fin (m + 1) → Frame} (sep : Pairwise (F · ⫫ F ·)) : ∃ P : Label R (Fin (m + 1) × ℕ → E),
      (∀ᵐ w ∂P.law, ∀ s, Ample √κ⁻¹ fun j => w (s, j)) ∧ (∀ s, block o (F s) (F s) = P.map fun w p => off (fun j => w (s, j)) p) ∧
      ∀ s t, s ≠ t → (block o (F s) (F t) = P.map fun w p => ⟪w (s, p.1), w (t, p.2)⟫) ∧
        lab o (part 0 (F s)) (part 0 (F t)) = P.map fun w => ⟪w (s, 0), w (t, 0)⟫ := by
    obtain ⟨P, h⟩ := exists_hidden (parts_apart sep) o pos
    have k s i t j := (h (s, i) (t, j)).symm
    refine ⟨P, ae_all_iff.2 fun s => ae_spans (parts_apart sep) o pos h (Prod.mk_right_injective s), fun s => ?_, fun s t d => ?_⟩
    · simp only [block, k, tuple_map]; congr! 3; simp [off]
    · simp [block, k, tuple_map, off, d]
  refine ⟨⟨.of fun a a' => ((block o a a).pair ((block o a' a').pair (block o a a'))).map c mc, fun a a' a'' h k l => ?_⟩,
    ⟨fun a => (block o a a).map σ mσ, by simp⟩, fun a => (in_block o).map (m := mσ), fun a a' h => ⟨?_, ?_⟩⟩
  · obtain ⟨P, g, d, e⟩ := model (F := ![a, a', a'']) (by frames_apart)
    have d₀ := d 0; have d₁ := d 1; have d₂ := d 2; have e₁ := e 0 1 (by simp); have e₂ := e 0 2 (by simp); have e₃ := e 1 2 (by simp)
    simp only [Matrix.cons_val] at d₀ d₁ d₂ e₁ e₂ e₃
    simp only [Link.of_apply, h, k, l, d₀, d₁, d₂, e₁, e₂, e₃, Label.pair_map, Label.map_map, Label.isMul_iff, Label.commute_map, Label.map_mul_map, true_and]
    exact Label.map_congr _ (g.mono fun w g => by rw [hc _ _ (g 0) (g 1), hc _ _ (g 0) (g 2), hc _ _ (g 1) (g 2)]; group)
  · simp only [Link.of_apply h]
    exact ((in_block o).pair ((in_block o).pair (in_block o) (closed_seen o)) (closed_seen o)).map
  · obtain ⟨P, g, d, e⟩ := model (F := ![a, a']) (by frames_apart)
    have d₀ := d 0; have d₁ := d 1; have e₁ := e 0 1 (by simp)
    simp only [Matrix.cons_val] at d₀ d₁ e₁
    rw [← label_eq₂ o (by apart), e₁.2]
    simp only [DFunLike.coe, Link.of_apply, h, d₀, d₁, e₁, Label.pair_map, Label.map_map]
    exact Label.map_congr _ (g.mono fun w g => by rw [hc _ _ (g 0) (g 1), hσ _ (g 0), hσ _ (g 1), mul_smul, inv_smul_smul, inner_orth])

theorem exists_vector [AlgClosed R] : ∃ v : Frame →[Sym] Label R E,
    (∀ a a', a ⫫ a' → o.g (part 0 a) (part 0 a') = ((v a).pair (v a')).map fun p => ⟪p.1, p.2⟫) ∧
    ∀ x : Frame →[Sym] R, (∀ a a', a ⫫ a' → ∀ S, Commute (x a) (o.g a a' S)) → ∀ a S, Commute (x (part 0 a)) (v a S) := by
  obtain ⟨Y, s, i, y⟩ := exists_cover o pos
  obtain ⟨u, sol⟩ := Cover.iso_one_iff.1 (AlgClosed.iso_one Y)
  have comm {x : R} {a d} (h : d ⫫ a) (k : d ⫫ x) (c : ∀ z ∈ seen o {a, d}, Commute x z) : (u a).In (Subring.centralizer {x}) := by
    rw [← (sol.isMul h.symm).eq]
    exact .mul (fun S => forall_eq.2 (c _ ((y a d h.symm).1 S))) (fun S => forall_eq.2 (Apart.commute (by apart))) (Set.isClosed_centralizer _)
  have mv : Measurable fun p : Orth E × E => p.1⁻¹ • p.2 := by fun_prop
  obtain ⟨v, hv⟩ : ∃ v : Frame →[Sym] Label R E, ∀ a, v a = ((u a).pair (s a)).map _ mv := ⟨⟨fun a => ((u a).pair (s a)).map _ mv, by simp⟩, fun _ => rfl⟩
  refine ⟨v, fun a a' h => ?_, fun x h a S => ?_⟩
  · have t := pairwise_insert (pairwise_singleton a' _) (forall_eq.2 h)
    have i₁ := (i a).mono (seen_mono o (T' := {a, a'}) (by simp))
    have i₂ := (i a').mono (seen_mono o (T' := {a, a'}) (by simp))
    obtain ⟨j, e⟩ := y a a' h
    have k {c} (m : c ∈ ({a, a'} : Set Frame)) : ((Y a a').pair ((s a).pair (s a'))).Commute (u c) := fun A B => by
      have l := j.pair (i₁.pair i₂ (closed_seen o)) (closed_seen o) A
      generalize (Y a a').pair ((s a).pair (s a')) A = x at l
      obtain ⟨d, f⟩ := Frame.exists_fresh (x, a, a')
      simp only [apart_prod] at f
      have f' : ∀ c ∈ ({a, a'} : Set Frame), d ⫫ c := by simp [f]
      exact comm (f' c m) f.1 (fun z q => seen_commute o (pairwise_insert t f') (seen_mono o (by simp) l) (seen_mono o (by grind) q)) B x rfl
    obtain ⟨P, p₁, p₂, p₃⟩ := Label.exists_triple (fun A B => seen_commute o t (j A) (i₁ B)) (fun A B => seen_commute o t (j A) (i₂ B))
      fun A B => seen_commute o t (i₁ A) (i₂ B)
    simp only [← p₁, ← p₂, ← p₃, Label.pair_map, Prod.mk.eta, Label.map_id] at k e
    obtain ⟨Q, rfl, q₁, q₂⟩ := Label.exists_triple (k (c := a) (by simp)) (k (c := a') (by simp)) (Apart.labels (by apart))
    have q := sol h
    simp only [← p₁, ← q₁, ← q₂, Label.map_map, Label.inv_map, Label.map_mul_map, Label.map_eq_map] at q
    simp only [hv, e, ← p₂, ← p₃, ← q₁, ← q₂, Label.map_map, Label.pair_map]
    exact Label.map_congr _ (q.mono fun w q => by rw [q, inner_orth_left, inv_inv, mul_smul])
  · obtain ⟨d, f⟩ := Frame.exists_fresh a
    have t := pairwise_parts (pairwise_insert (pairwise_singleton d _) (forall_eq.2 f.symm))
    have c z (m : z ∈ seen o {a, d}) : Commute (x (part 0 a)) z := m _ fun c k c' k' S => by
      have l a c : Commute (x a) (lab o a c S) := by
        unfold lab; split_ifs with q
        exacts [h _ _ q _, Label.in_const (S := {z | Commute (x a) z}) (.zero_right _) (.one_right _) _ _]
      by_cases n : c = part 0 a; · exact n ▸ l _ _
      by_cases n' : c' = part 0 a; · rw [lab_symm]; exact n' ▸ l _ _
      have m := mem_parts (mem_insert a {d}) 0
      exact (Label.apply_apart ((lab_apart_of_apart o (t k m n) (t k' m n')).symm.hom x).symm).symm.commute
    have := (comm f (by apart) c).pair (fun B => forall_eq.2 (c _ (seen_mono o (by simp) (i a B)))) (Set.isClosed_centralizer _)
    rw [hv]; exact this.map (m := mv) S _ rfl

end GaussianCohomology.Spin.Cocycle
