import Gln.GaussianModel.Cohomology.CommutingProjectors.Overlap
import Gln.GaussianModel.Cohomology.CommutingProjectors.Cocycle.OrthonormalBases
noncomputable section
namespace GaussianCohomology.Spin.Cocycle
open Set Function Filter Topology MeasureTheory GaussianFoundations.Laurent
open scoped RealInnerProductSpace
variable {R : Type} [OpField R] {κ b : ℝ} (o : Overlap R κ b) {ι Ω : Type} [MeasurableSpace Ω] {a a' c c' : Frame} {γ : Sym}

@[simp] theorem not_apart (a : Frame) : ¬a ⫫ a := fun h => Frame.apart_frame.1 h 0 0 rfl

open Classical in
def lab (a a' : Frame) : Label R ℝ := if a ⫫ a' then o.g a a' else .const R 0

theorem label_eq₂ (h : a ⫫ a') : lab o a a' = o.g a a' := ite_eq_left h

@[simp] theorem lab_self_eq_const_zero : lab o a a = .const R 0 := ite_eq_right (not_apart a)

@[simp] theorem smul_label₂ : γ • lab o a a' = lab o (γ • a) (γ • a') := by by_cases h : a ⫫ a' <;> simp [lab, h, o.smul]

theorem lab_symm : lab o a a' = lab o a' a := by
  by_cases h : a ⫫ a'
  · rw [label_eq₂ o h, label_eq₂ o h.symm, o.symm h]
  · rw [lab, lab, ite_eq_right h, ite_eq_right (mt Apart.symm h)]

theorem lab_isSmall : Small (lab o a a') := by unfold lab; split_ifs with h; exacts [o.small h, by simp [Small]]

theorem lab_apart_of_apart {α : Type*} [MulAction Sym α] {z : α} (h : a ⫫ z) (k : a' ⫫ z) : lab o a a' ⫫ z := h.of₂ k (by simp +contextual)

theorem lab_commute_of_pairwise_apart {T : Set Frame} (t : T.Pairwise (· ⫫ ·)) (h : a ∈ T) (h' : a' ∈ T) (k : c ∈ T) (k' : c' ∈ T) : (lab o a a').Commute (lab o c c') := by
  have (a) {c c'} (k : c ∈ T) (k' : c' ∈ T) : (lab o a c).Commute (lab o a c') := by
    obtain rfl | n := eq_or_ne c c'; · simp
    unfold lab; split_ifs with p q <;> simp [o.commute, t k k' n, *]
  by_cases n : a = c ∨ a = c' ∨ a' = c ∨ a' = c'
  · obtain rfl | rfl | rfl | rfl := n
    exacts [this _ h' k', lab_symm o (a' := c) ▸ this _ h' k, lab_symm o (a' := a) ▸ this _ h k', by simpa only [lab_symm] using this a' h k]
  · refine (lab_apart_of_apart o (lab_apart_of_apart o ?_ ?_).symm (lab_apart_of_apart o ?_ ?_).symm).labels <;> apply t <;> grind

variable {F : ι → Frame} (sep : Pairwise (F · ⫫ F ·))
include sep

theorem isArray {P : Label R Ω} {X : ι → ι → Ω → ℝ} (m : ∀ p q, Measurable (X p q)) (s : ∀ p q, X p q = X q p)
    (e : ∀ p q, P.map (X p q) (m p q) = lab o (F p) (F q)) : IsArray P.law X κ b := by
  have l p q : ∀ᵐ ω ∂P.law, |X p q ω| ≤ 1 := small_map.1 (e p q ▸ lab_isSmall o)
  let I (u v : Label R ℝ) := ∫ t, t.1 * t.1 * (t.2 * t.2) ∂(u.pair v).law
  have two p q r s : ∫ ω, X p q ω * X p q ω * (X r s ω * X r s ω) ∂P.law = I (lab o (F p) (F q)) (lab o (F r) (F s)) := by
    simp only [I, ← e, Label.pair_map, Label.law_map]; rw [integral_map] <;> fun_prop
  refine ⟨fun p q => ⟨(m p q).aestronglyMeasurable, l p q⟩, s, fun t n => ?_, ?_, fun p q r s n => ?_⟩
  · have k : Pairwise fun i j => F (t i) ⫫ F (t j) := sep.comp_of_injective (List.nodup_ofFn.1 n)
    rw [← o.cycle k, ← moment_ofFn P (fun _ => m _ _) fun _ => l _ _]
    congr! 3 with i
    rw [e, label_eq₂ o (k (by simp))]
  · obtain ⟨A, k, -⟩ := Frame.exists_family (Fin 3) (default : Frame)
    refine ⟨I (lab o (A 0) (A 1)) (lab o (A 0) (A 2)), fun p q r n => ?_⟩
    obtain ⟨γ, -, h⟩ := Frame.exists_perm (x := (1 : R)) (a := F ∘ ![p, q, r]) (sep.comp_of_injective (List.nodup_ofFn.1 n)) k
      (fun _ => by apart) fun _ => by apart
    simp only [two, I, ← h, ← smul_label₂, ← Label.smul_pair]; rfl
  · rw [two]; unfold I
    rw [Label.law_pair, integral_prod_mul (fun t => t * t) fun t => t * t, ← e, ← e, Label.law_map, Label.law_map, integral_map, integral_map]
    any_goals fun_prop
    refine lab_apart_of_apart o (lab_apart_of_apart o ?_ ?_).symm (lab_apart_of_apart o ?_ ?_).symm <;> apply sep <;> grind

theorem exists_array : ∃ P : Label R (Sym2 ι → ℝ), (∀ p q, P.map (· s(p, q)) = lab o (F p) (F q)) ∧ IsArray P.law (fun p q ω => ω s(p, q)) κ b := by
  obtain ⟨P, e⟩ := exists_joint (Sym2.lift ⟨fun p q => lab o (F p) (F q), fun _ _ => lab_symm o⟩) <| by
    rintro ⟨p, q⟩ ⟨r, s⟩; apply lab_commute_of_pairwise_apart o sep.range_pairwise <;> simp
  exact ⟨P, fun _ _ => e _, isArray o sep (by fun_prop) (by simp [Sym2.eq_swap]) fun _ _ => e _⟩

omit sep in
include o in
theorem exists_nat (pos : 0 < κ) : ∃ n : ℕ, b = n := by
  obtain ⟨F, sep, -⟩ := Frame.exists_family ℕ (default : Frame)
  obtain ⟨P, -, h⟩ := exists_array o sep
  obtain ⟨_, n, e, -⟩ := (h.ae_vectors pos injective_id).exists
  exact ⟨n, e⟩

variable {n : ℕ} (o : Overlap R κ n) (pos : 0 < κ)
include pos

theorem ae_spans [Countable ι] {P : Label R (ι → EuclideanSpace ℝ (Fin n))} (h : ∀ p q, P.map (off · (p, q)) = lab o (F p) (F q)) {e : ℕ → ι} (i : Injective e) :
    ∀ᵐ w ∂P.law, Ample √κ⁻¹ fun j => w (e j) := by
  filter_upwards [(isArray o sep _ (fun p q => by ext; grind [off, real_inner_comm]) h).ae_vectors pos i] with w ⟨m, r, v, k, l, s⟩
  obtain rfl := Nat.cast_injective r
  obtain ⟨A, a⟩ := s.exists_orth (w' := fun j => w (e j)) <| funext fun p => by
    by_cases n : p.1 = p.2 <;> simp [off, n, k, i.eq_iff]
  exact a ▸ ⟨s.smul A, fun j => (A.1.norm_map_of_mem_unitary A.2 _).trans_le (l _)⟩

theorem exists_hidden [Countable ι] [Infinite ι] : ∃ P : Label R (ι → EuclideanSpace ℝ (Fin n)), ∀ p q, P.map (off · (p, q)) = lab o (F p) (F q) := by
  obtain ⟨P, e, h⟩ := exists_array o sep
  obtain ⟨s, _, k⟩ := exists_section (compact_ball (ι := ι) (E := EuclideanSpace ℝ (Fin n)) √κ⁻¹) fun w p => off w p
  classical
  refine ⟨P.map (fun ω => s fun p => if p.1 = p.2 then 0 else ω s(p.1, p.2)) (.comp ‹_› (measurable_pi_iff.2 fun _ => by split_ifs <;> fun_prop)), fun p q => ?_⟩
  obtain rfl | d := eq_or_ne p q; · simp [off, Label.map_const]
  rw [← e, Label.map_map]; apply Label.map_congr
  filter_upwards [h.ae_vectors pos (Infinite.natEmbedding ι).injective] with ω ⟨m, r, v, i, l, _⟩
  obtain rfl := Nat.cast_injective r
  convert congr($((k v l).2) (p, q)) using 4
  · unfold off; grind
  · simp [off, d, i]

end GaussianCohomology.Spin.Cocycle
