import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Defs

namespace AbsoluteGrothendieck.CurveGroupType.WordLifting
noncomputable section
variable {G : Type} [Group G] {ι : Type} {N : ℕ}

def signedLetterValue (e : ι → G) (p : ι × Bool) : G := cond p.2 (e p.1) (e p.1)⁻¹
def liftSignedLetter (e : ι → G) (pt : G → Fin N) (f : G) (p : ι × Bool) : (Fin N × ι) × Bool :=
  ((pt (cond p.2 f (f * (e p.1)⁻¹)), p.1), p.2)
def liftWord (e : ι → G) (pt : G → Fin N) : G → List (ι × Bool) → List ((Fin N × ι) × Bool)
  | _, [] => []
  | f, p :: l => liftSignedLetter e pt f p :: liftWord e pt (f * signedLetterValue e p) l

theorem wordValue_nil₂ (e : ι → G) : ev e [] = 1 := by simp [ev, FreeGroup.lift_mk]

theorem wordValue_cons₂ (e : ι → G) (p : ι × Bool) (l : List (ι × Bool)) : ev e (p :: l) = signedLetterValue e p * ev e l := by
  simp [ev, FreeGroup.lift_mk, signedLetterValue]

theorem wordValue_append₂ (e : ι → G) (l l' : List (ι × Bool)) : ev e (l ++ l') = ev e l * ev e l' := by
  simp [ev, FreeGroup.lift_mk]

theorem nodup_flatten_ofFn_iff {α : Type} {n : ℕ} (w : Fin n → List α) : (List.ofFn w).flatten.Nodup ↔
    (∀ j : Fin n, (w j).Nodup) ∧ ∀ (i j : Fin n) (a : α), a ∈ w i → a ∈ w j → i = j := by
  rw [List.nodup_flatten, List.pairwise_ofFn, List.forall_mem_ofFn_iff]
  refine and_congr_right fun _ => ⟨fun h i j a hi hj => ?_, fun h i j hij a hi hj => hij.ne (h i j a hi hj)⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (h hij hi hj).elim
  · exact hij
  · exact (h hij hj hi).elim

variable {e : ι → G} {pt : G → Fin N} {U : Subgroup G} {σ : Fin N → G}

theorem map_proj_liftWord (f : G) (l : List (ι × Bool)) :
    (liftWord e pt f l).map (fun a : (Fin N × ι) × Bool => (a.1.2, a.2)) = l := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih => simp [liftWord, liftSignedLetter, ih]

theorem proj_mem_of_mem_liftWord {f : G} {l : List (ι × Bool)} {a : (Fin N × ι) × Bool} (h : a ∈ liftWord e pt f l) :
    (a.1.2, a.2) ∈ l := by
  rw [← map_proj_liftWord (e := e) (pt := pt) f l]
  exact List.mem_map.2 ⟨a, h, rfl⟩

theorem nodup_liftWord (f : G) {l : List (ι × Bool)} (h : l.Nodup) : (liftWord e pt f l).Nodup :=
  List.Nodup.of_map _ (by rw [map_proj_liftWord]; exact h)

theorem cosetIndex_mul_right_eq_iff (hT : IsCosetTransversal U σ pt) (f f' g : G) : pt (f * g) = pt (f' * g) ↔ pt f = pt f' := by
  rw [hT.1, hT.1, show f * g * (f' * g)⁻¹ = f * f'⁻¹ by group]

theorem liftSignedLetter_eq_iff (hT : IsCosetTransversal U σ pt) (f f' : G) (p : ι × Bool) :
    liftSignedLetter e pt f p = liftSignedLetter e pt f' p ↔ pt f = pt f' := by
  obtain ⟨i, _ | _⟩ := p <;> simp [liftSignedLetter, cosetIndex_mul_right_eq_iff hT]

theorem liftWord_congr (hT : IsCosetTransversal U σ pt) {f f' : G} (h : pt f = pt f') (l : List (ι × Bool)) :
    liftWord e pt f l = liftWord e pt f' l := by
  induction l generalizing f f' with
  | nil => rfl
  | cons p l ih => rw [liftWord, liftWord, (liftSignedLetter_eq_iff hT f f' p).2 h, ih ((cosetIndex_mul_right_eq_iff hT f f' _).2 h)]

theorem cosetIndex_eq_of_mem_liftWord (hT : IsCosetTransversal U σ pt) {f f' : G} {l : List (ι × Bool)} (hl : l.Nodup) {a : (Fin N × ι) × Bool}
    (h : a ∈ liftWord e pt f l) (h' : a ∈ liftWord e pt f' l) : pt f = pt f' := by
  induction l generalizing f f' with
  | nil => simp [liftWord] at h
  | cons p l ih =>
    rw [List.nodup_cons] at hl
    rw [liftWord, List.mem_cons] at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact (liftSignedLetter_eq_iff hT f f' p).1 (h.symm.trans h')
    · subst h; exact (hl.1 (proj_mem_of_mem_liftWord h')).elim
    · subst h'; exact (hl.1 (proj_mem_of_mem_liftWord h)).elim
    · exact (cosetIndex_mul_right_eq_iff hT f f' _).1 (ih hl.2 h h')

theorem exists_mem_liftWord (hT : IsCosetTransversal U σ pt) {l : List (ι × Bool)} {i : ι} {b : Bool} (h : (i, b) ∈ l) (t : Fin N) :
    ∃ f : G, ((t, i), b) ∈ liftWord e pt f l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rcases List.mem_cons.1 h with h | h
    · subst h
      refine ⟨cond b (σ t) (σ t * e i), List.mem_cons.2 (Or.inl ?_)⟩
      cases b <;> simp [liftSignedLetter, hT.2]
    · obtain ⟨f, hf⟩ := ih h
      refine ⟨f * (signedLetterValue e p)⁻¹, List.mem_cons.2 (Or.inr ?_)⟩
      rwa [inv_mul_cancel_right]

end
end AbsoluteGrothendieck.CurveGroupType.WordLifting
