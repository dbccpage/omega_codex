import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line

variable {k L : Type} [NormedField k]

structure DiscTree (α : L → k) where
  V : Type
  [fintype : Fintype V]
  root : V
  centre : V → k
  radius : V → k
  base : {v // v ≠ root} ⊕ L → V
  radius_ne : ∀ v, radius v ≠ 0
  injective : ∀ v w, ‖radius v‖ = ‖radius w‖ → ‖centre v - centre w‖ ≤ ‖radius v‖ → v = w
  radius_lt : ∀ e, ‖radius e.1‖ < ‖radius (base (.inl e))‖
  inside : ∀ j, ‖Sum.elim (centre ·.1) α j - centre (base j)‖ ≤ ‖radius (base j)‖
  distinct : ∀ i j, base i = base j →
    ‖Sum.elim (centre ·.1) α i - Sum.elim (centre ·.1) α j‖ < ‖radius (base j)‖ → i = j
  cover : ∀ v l, ‖α l - centre v‖ ≤ ‖radius v‖ →
    ∃ j, base j = v ∧ ‖α l - Sum.elim (centre ·.1) α j‖ < ‖radius v‖
  annulus : ∀ e l, ‖α l - centre e.1‖ < ‖radius (base (.inl e))‖ → ‖α l - centre e.1‖ ≤ ‖radius e.1‖
  leaf : ∀ l l', ‖α l' - α l‖ < ‖radius (base (.inr l))‖ → l' = l
  mem_root : ∀ l, ‖α l - centre root‖ ≤ ‖radius root‖

attribute [instance] DiscTree.fintype

variable [IsUltrametricDist k]

theorem norm_sub_le_max (a b c : k) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle_max a b c

theorem nonempty_discTree [Finite L] [Nonempty L] {α : L → k} (hα : Function.Injective α) :
    Nonempty (DiscTree α) := by
  classical
  obtain ⟨S, _, _, hρ, dist⟩ : ∃ (S : Set ℝ) (_ : Finite S) (_ : Nonempty S),
      (∀ s : S, ∃ ρ : k, ρ ≠ 0 ∧ ‖ρ‖ = s) ∧ ∀ l l', l ≠ l' → ‖α l - α l'‖ ∈ S := by
    refine ⟨Set.range fun p : L × L => ‖if p.1 = p.2 then 1 else α p.1 - α p.2‖, inferInstance,
      inferInstance, fun ⟨_, p, e⟩ => ⟨_, ?_, e⟩, fun l l' h => ⟨(l, l'), by simp [h]⟩⟩
    split_ifs with h <;> simp [sub_eq_zero, hα.eq_iff, h]
  choose ρ ρ_ne ρ_norm using hρ
  have pos (s : S) : (0 : ℝ) < s := ρ_norm s ▸ norm_pos_iff.2 (ρ_ne s)
  obtain ⟨V, _, mk, r, c, key, eta⟩ : ∃ (V : Type) (_ : Fintype V) (mk : S → L → V) (r : V → S) (c : V → L),
      (∀ s l s' l', mk s l = mk s' l' ↔ s = s' ∧ ‖α l - α l'‖ ≤ s) ∧ ∀ v, mk (r v) (c v) = v := by
    let E : Setoid (S × L) := ⟨fun a b => a.1 = b.1 ∧ ‖α a.2 - α b.2‖ ≤ a.1,
      fun a => by simp [(pos _).le], fun h => ⟨h.1.symm, by rw [norm_sub_rev, ← h.1]; exact h.2⟩,
      fun h h' => ⟨h.1.trans h'.1, (norm_sub_le_max _ _ _).trans (max_le h.2 (h.1 ▸ h'.2))⟩⟩
    exact ⟨Quotient E, .ofFinite _, fun s l => ⟦(s, l)⟧, (·.out.1), (·.out.2),
      fun _ _ _ _ => Quotient.eq, Quotient.out_eq⟩
  have mk_eq {s l v} : mk s l = v ↔ s = r v ∧ ‖α l - α (c v)‖ ≤ s := by rw [← key, eta]
  have r_mk (s l) : r (mk s l) = s := (mk_eq.1 rfl).1.symm
  have c_mk (s l) : ‖α l - α (c (mk s l))‖ ≤ s := (mk_eq.1 rfl).2
  obtain ⟨top, htop⟩ := Finite.exists_max fun s : S => s
  obtain ⟨bot, hbot⟩ := Finite.exists_min fun s : S => s
  have bound {l l'} {s : S} (h : ∀ d : S, ‖α l - α l'‖ = d → d ≤ s) : ‖α l - α l'‖ ≤ s := by
    rcases eq_or_ne l l' with rfl | ne
    · simp [(pos s).le]
    · exact h ⟨_, dist l l' ne⟩ rfl
  have leaf {l l'} (h : ‖α l - α l'‖ < bot) : l = l' := by_contra fun ne => h.not_ge (hbot ⟨_, dist l l' ne⟩)
  obtain ⟨l₀⟩ := ‹Nonempty L›
  have (e : {v // v ≠ mk top l₀}) : ∃ s, r e ⋖ s := (exists_covBy_le_of_lt ((htop _).lt_of_ne
    fun h => e.2 (mk_eq.2 ⟨h.symm, bound fun d _ => htop d⟩).symm)).imp fun _ => And.left
  choose up hup using this
  have annulus {e l l'} (h : ‖α l - α l'‖ < up e) : ‖α l - α l'‖ ≤ r e :=
    bound fun d hd => (hup e).le_of_lt (show (d : ℝ) < up e from hd ▸ h)
  refine ⟨⟨V, mk top l₀, fun v => α (c v), fun v => ρ (r v), Sum.elim (fun e => mk (up e) (c e)) (mk bot),
    fun _ => ρ_ne _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [ρ_norm, Sum.elim_inl, Sum.elim_inr, r_mk]
  · exact fun v w h h' => (eta v).symm.trans (mk_eq.2 ⟨Subtype.ext h, h'⟩)
  · exact fun e => (hup e).lt
  · rintro (e | l) <;> simp [r_mk, c_mk]
  · rintro (e | l) (e' | l') <;> simp only [Sum.elim_inl, Sum.elim_inr, key, r_mk] <;> rintro ⟨h, -⟩ lt
    · exact congrArg _ (Subtype.ext ((eta e).symm.trans
        (mk_eq.2 ⟨(hup e).unique_left (h ▸ hup e'), annulus (h ▸ lt)⟩)))
    · exact ((hup e).lt.not_ge (h ▸ hbot _)).elim
    · exact ((hup e').lt.not_ge (h ▸ hbot _)).elim
    · rw [leaf lt]
  · intro v l h
    rcases (hbot (r v)).eq_or_lt with e | lt
    · exact ⟨.inr l, mk_eq.2 ⟨e, e ▸ h⟩, by simp [pos]⟩
    obtain ⟨s, -, hs⟩ := exists_le_covBy_of_lt lt
    let e : {v // v ≠ mk top l₀} := ⟨mk s l, fun k => hs.lt.not_ge (((key _ _ _ _).1 k).1 ▸ htop _)⟩
    have he : up e = r v := (hup e).unique_right (by rwa [r_mk])
    have near : ‖α l - α (c e)‖ < r v := (c_mk s l).trans_lt hs.lt
    exact ⟨.inl e, mk_eq.2 ⟨he, he ▸ (norm_sub_le_max _ _ _).trans
      (max_le ((norm_sub_rev _ _).trans_le near.le) h)⟩, near⟩
  · exact fun _ _ => annulus
  · exact fun _ _ => leaf
  · exact fun _ => bound fun d _ => htop d

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
