import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.CharacterConjugation

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {E : Type} [Group E] [TopologicalSpace E] {F : Subgroup E} {M : ℕ+} {n : ℕ} {x : Fin n → E}

def toH {l : E → ZMod M} (hl : IsCharacterModOn F M l) : F →* Multiplicative (ZMod M) :=
  MonoidHom.mk' (fun u => Multiplicative.ofAdd (l u)) (fun u v => by
    rw [← ofAdd_add, ← hl.2 _ u.2 _ v.2]; rfl)

open Classical in
def ofH (t : F →* Multiplicative (ZMod M)) : E → ZMod M :=
  fun e => if h : e ∈ F then Multiplicative.toAdd (t ⟨e, h⟩) else 0

omit [TopologicalSpace E] in
theorem ofH_apply_of_mem (t : F →* Multiplicative (ZMod M)) {e : E} (h : e ∈ F) :
    ofH t e = Multiplicative.toAdd (t ⟨e, h⟩) := dif_pos h

theorem isCharacterModOn_ofH {t : F →* Multiplicative (ZMod M)} (ht : IsLocallyConstant t) : IsCharacterModOn F M (ofH t) := by
  refine ⟨?_, fun u hu v hv => ?_⟩
  · have h : (fun u : F => ofH t u) = Multiplicative.toAdd ∘ t := funext fun u => ofH_apply_of_mem t u.2
    rw [h]
    exact ht.comp _
  · rw [ofH_apply_of_mem t hu, ofH_apply_of_mem t hv, ofH_apply_of_mem t (F.mul_mem hu hv), ← toAdd_mul, ← map_mul]
    rfl

omit [TopologicalSpace E] in
theorem hom_prod {P : Type} [Group P] (t : F →* P) (hx : ∀ c : Fin n, x c ∈ F) (h1 : (List.ofFn x).prod = 1) :
    (List.ofFn fun c => t ⟨x c, hx c⟩).prod = 1 := by
  have h : (List.ofFn fun c => (⟨x c, hx c⟩ : F)).prod = 1 := by
    apply Subtype.val_injective
    have := map_list_prod F.subtype (List.ofFn fun c => (⟨x c, hx c⟩ : F))
    rw [List.map_ofFn] at this
    exact this.trans h1
  have h2 := map_list_prod t (List.ofFn fun c => (⟨x c, hx c⟩ : F))
  rw [h, map_one, List.map_ofFn] at h2
  exact h2.symm

variable [IsTopologicalGroup E]

theorem hasSumZeroCharacters_of_typeZeroN (hp : Pre0 F x) : HasSumZeroCharacters F x := by
  intro M
  refine ⟨fun a => ⟨?_, fun ha => ?_⟩, fun l hl h0 u hu => ?_⟩
  · rintro ⟨l, hl, ha⟩
    have h := hom_prod (toH hl) hp.1 hp.2.1
    rw [List.prod_ofFn] at h
    have h2 := congrArg Multiplicative.toAdd h
    rw [toAdd_prod] at h2
    simp only [← ha]
    exact h2
  · obtain ⟨t, ⟨ht, hv⟩, -⟩ := hp.2.2 (Multiplicative (ZMod M)) (fun c => Multiplicative.ofAdd (a c))
      (by rw [List.prod_ofFn, ← ofAdd_sum, ha]; rfl)
    exact ⟨ofH t, isCharacterModOn_ofH ht, fun c => by rw [ofH_apply_of_mem t (hp.1 c), hv]; rfl⟩
  · obtain ⟨t, -, ht⟩ := hp.2.2 (Multiplicative (ZMod M)) (fun _ => 1) (by simp)
    have h1 := ht (toH hl) ⟨hl.1.comp Multiplicative.ofAdd, fun c h => by
      change Multiplicative.ofAdd (l (x c)) = 1
      rw [h0]; rfl⟩
    have h2 := ht 1 ⟨IsLocallyConstant.const 1, fun c h => rfl⟩
    exact DFunLike.congr_fun (h1.trans h2.symm) ⟨u, hu⟩

theorem ab_eq (hab : HasSumZeroCharacters F x) {l l' : E → ZMod M} (hl : IsCharacterModOn F M l) (hl' : IsCharacterModOn F M l') (d : Fin n)
    (h : ∀ c : Fin n, c ≠ d → l (x c) = l' (x c)) : ∀ u ∈ F, l u = l' u := by
  have hs := isCharacterModOn_sub_mul hl hl' 1
  have h1 := ((hab M).1 _).1 ⟨_, hs, fun c => rfl⟩
  rw [Finset.sum_eq_single d (fun c _ hc => by simp [h c hc]) (by simp)] at h1
  intro u hu
  have h2 := (hab M).2 _ hs (fun c => by
    by_cases hc : c = d
    · rw [hc]; exact h1
    · simp [h c hc]) u hu
  simpa [sub_eq_zero] using h2

theorem prod_solve {P : Type} [Group P] : ∀ (n : ℕ) (ξ : Fin n → P) (d : Fin n) (g : P),
    ∃ p : P, (List.ofFn (Function.update ξ d p)).prod = g := by
  intro n
  induction n with
  | zero => exact fun _ d => d.elim0
  | succ n ih =>
    intro ξ d g
    refine Fin.cases ?_ (fun d' => ?_) d
    · refine ⟨g * (List.ofFn fun i : Fin n => ξ i.succ).prod⁻¹, ?_⟩
      simp [List.ofFn_succ, Function.update_of_ne (Fin.succ_ne_zero _)]
    · obtain ⟨p, hp⟩ := ih (Fin.tail ξ) d' ((ξ 0)⁻¹ * g)
      refine ⟨p, ?_⟩
      have h : (fun i : Fin n => Function.update ξ d'.succ p i.succ) = Function.update (Fin.tail ξ) d' p :=
        Fin.tail_update_succ ξ d' p
      rw [List.ofFn_succ, List.prod_cons, h, hp, Function.update_of_ne (Fin.succ_ne_zero _).symm]
      simp

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
