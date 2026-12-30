import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.SurfaceRelation.LeadingTerm

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Submodule FreeAlgebra Module
open scoped Classical
variable {R S : Type} [CommRing R] {a b : S}
theorem not_infix_append_singleton (n : a ≠ b) {w : List S} (h : ¬ [a, b] <:+: w) : ¬ [a, b] <:+: w ++ [a] := fun o => (List.infix_concat_iff.1 o).elim (fun ⟨t, e⟩ => n (by simpa using (congrArg List.getLast? e).symm)) h
theorem mem_span_words_iff_repr_eq_zero {A : Type} [Ring A] [Algebra R A] {y : S → A} {P : List S → Prop} (e : Basis {w // P w} R A) (h : ∀ w, e w = (w.1.map y).prod) {k : ℕ} {x} : x ∈ span R ((fun w : List S => (w.map y).prod) '' {w | k ≤ w.length ∧ P w}) ↔
    ∀ w, w.1.length < k → e.repr x w = 0 := by
  rw [show (fun w : List S => (w.map y).prod) '' {w | k ≤ w.length ∧ P w} = e '' {w | k ≤ w.1.length} from Set.ext fun _ => ⟨fun ⟨w, m, q⟩ => ⟨⟨w, m.2⟩, m.1, (h _).trans q⟩, fun ⟨w, m, q⟩ => ⟨w, ⟨m, w.2⟩, (h _).symm.trans q⟩⟩, Basis.mem_span_image]
  exact forall_congr' fun w => by simp [not_imp_comm]
variable (R S) in
def freeAugmentationSubmodule : Submodule R (FreeAlgebra R S) := ⊤ * span R (Set.range (ι R))
theorem iota_mem_freeAugmentationSubmodule (s) : ι R s ∈ freeAugmentationSubmodule R S := one_mul (ι R s) ▸ mul_mem_mul mem_top (subset_span ⟨s, rfl⟩)
theorem freeAugmentationSubmodule_properties : freeAugmentationSubmodule R S * freeAugmentationSubmodule R S ≤ freeAugmentationSubmodule R S ∧ 1 ⊔ freeAugmentationSubmodule R S = ⊤ ∧ freeAugmentationSubmodule R S ≤ span R (Set.range (ι R)) ⊔ freeAugmentationSubmodule R S ^ 2 := by
  have h : freeAugmentationSubmodule R S * freeAugmentationSubmodule R S ≤ freeAugmentationSubmodule R S := (mul_assoc _ _ _).ge.trans (mul_le_mul' le_top le_rfl)
  have t : 1 ⊔ freeAugmentationSubmodule R S = ⊤ := eq_top_iff.2 fun x m => by
    clear m
    induction x using FreeAlgebra.induction with
    | grade0 r => exact mem_sup_left (algebraMap_mem r)
    | grade1 s => exact mem_sup_right (iota_mem_freeAugmentationSubmodule s)
    | mul _ _ u v => exact (show (1 ⊔ freeAugmentationSubmodule R S) * (1 ⊔ freeAugmentationSubmodule R S) ≤ _ by simp [Submodule.mul_sup, Submodule.sup_mul, h.trans le_sup_right]) (mul_mem_mul u v)
    | add _ _ u v => exact add_mem u v
  exact ⟨h, t, (mul_le_mul' t.ge le_rfl).trans (by rw [Submodule.sup_mul, one_mul, sq]; exact sup_le_sup_left (mul_le_mul' le_rfl (span_le.2 (Set.range_subset_iff.2 iota_mem_freeAugmentationSubmodule))) _)⟩
abbrev truncatedRelationIdeal (r : FreeAlgebra R S) (c : ℕ) : Ideal (FreeAlgebra R S) := (TwoSidedIdeal.span (insert r (freeAugmentationSubmodule R S ^ c))).asIdeal
variable [Fintype S] (n : a ≠ b) (μ : S × S → R) (m1 : μ (a, b) = 1) (m0 : ∀ s ≠ a, μ (s, b) = 0) {r : FreeAlgebra R S} (hr : r - ∑ s, μ s • (ι R s.1 * ι R s.2) ∈ freeAugmentationSubmodule R S ^ 3)
omit [Fintype S] in
theorem map_freeAugmentationSubmodule_properties (r : FreeAlgebra R S) (c : ℕ) {π J} (e : π = Ideal.Quotient.mkₐ R (truncatedRelationIdeal r c)) (f : J = (freeAugmentationSubmodule R S).map π.toLinearMap) : π r = 0 ∧ J ^ c = ⊥ ∧ (∀ k, ∀ x ∈ freeAugmentationSubmodule R S ^ k, π x ∈ J ^ k) ∧ J * J ≤ J ∧ 1 ⊔ J = ⊤ ∧ (∀ s, π (ι R s) ∈ J) ∧
    J ≤ span R (Set.range (π ∘ ι R)) ⊔ J ^ 2 := by
  have z : ∀ x ∈ insert r ((freeAugmentationSubmodule R S ^ c : Submodule R _) : Set _), π x = 0 := fun x m => e ▸ Ideal.Quotient.eq_zero_iff_mem.2 (TwoSidedIdeal.subset_span m)
  subst f
  refine ⟨z _ (.inl rfl), ?_, fun k x m => Submodule.map_pow _ π k ▸ ⟨x, m, rfl⟩, (Submodule.map_mul _ _ π).ge.trans (map_mono freeAugmentationSubmodule_properties.1), ?_, fun s => ⟨_, iota_mem_freeAugmentationSubmodule s, rfl⟩, (map_mono freeAugmentationSubmodule_properties.2.2).trans ?_⟩
  · rw [← Submodule.map_pow]; exact eq_bot_iff.2 (by rintro _ ⟨x, m, rfl⟩; exact z x (.inr m))
  · rw [← Submodule.map_one π, ← Submodule.map_sup, freeAugmentationSubmodule_properties.2.1, Submodule.map_top, LinearMap.range_eq_top, e]; exact Ideal.Quotient.mk_surjective
  rw [Submodule.map_sup, Submodule.map_pow, map_span, ← Set.range_comp]; rfl
include n m1 m0 hr
theorem span_words_avoiding_pair_eq_top (c : ℕ) {π J} (e : π = Ideal.Quotient.mkₐ R (truncatedRelationIdeal r c)) (f : J = (freeAugmentationSubmodule R S).map π.toLinearMap) (k) : (J ^ k ≤ span R ((fun w : List S => (w.map (π ∘ ι R)).prod) '' {w | k ≤ w.length ∧ w.length < c ∧ ¬ [a, b] <:+: w})) ∧
    ⊤ ≤ span R (Set.range fun w : {w : List S // w.length < c ∧ ¬ [a, b] <:+: w} => (w.1.map (π ∘ ι R)).prod) := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := map_freeAugmentationSubmodule_properties r c e f
  have t : ∀ k, J ^ k ≤ span R ((fun w : List S => (w.map (π ∘ ι R)).prod) '' {w | k ≤ w.length ∧ w.length < c ∧ ¬ [a, b] <:+: w}) := fun k => (le_total k c).elim
    (pow_le_span_words_avoiding_pair q6 q7 q2 n μ m1 (m0 b n.symm) (by simpa [q1] using neg_mem (q3 3 _ hr))) fun l => by rw [← Nat.add_sub_cancel' l, pow_add, q2, bot_mul]; exact bot_le
  have u := fun k => (t k).trans (span_mono (t := Set.range fun w : {w : List S // w.length < c ∧ ¬ [a, b] <:+: w} => (w.1.map (π ∘ ι R)).prod) fun _ ⟨w, m, q⟩ => ⟨⟨w, m.2⟩, q⟩)
  exact ⟨t k, q5.ge.trans (sup_le (pow_zero J ▸ u 0) (pow_one J ▸ u 1))⟩
set_option maxHeartbeats 800000 in
theorem linearIndependent_words_avoiding_infix (c : ℕ) : LinearIndependent R fun w : {w : List S // w.length < c ∧ ¬ [a, b] <:+: w} => (w.1.map (Ideal.Quotient.mkₐ R (truncatedRelationIdeal r c) ∘ ι R)).prod := by
  induction c with
  | zero => have : IsEmpty {w : List S // w.length < 0 ∧ ¬ [a, b] <:+: w} := ⟨fun w => Nat.not_lt_zero _ w.2.1⟩; exact linearIndependent_empty_type
  | succ c ih =>
  obtain ⟨q1, q2, q3, q4, q5, q6, -⟩ := map_freeAugmentationSubmodule_properties r c rfl rfl
  have sp := span_words_avoiding_pair_eq_top n μ m1 m0 hr c rfl rfl
  obtain ⟨e, he⟩ : ∃ e : Basis {w : List S // w.length < c ∧ ¬ [a, b] <:+: w} R _, ∀ w, e w = (w.1.map (Ideal.Quotient.mkₐ R (truncatedRelationIdeal r c) ∘ ι R)).prod := ⟨.mk ih (sp 0).2, Basis.mk_apply _ _⟩
  replace sp := fun k x m => (mem_span_words_iff_repr_eq_zero e he (x := x)).1 ((sp k).1 m)
  generalize Ideal.Quotient.mkₐ R (truncatedRelationIdeal r c) = π at *
  generalize (freeAugmentationSubmodule R S).map π.toLinearMap = J at *
  let ρ := lift R fun s => (LinearMap.inr R R (S → FreeAlgebra R S ⧸ truncatedRelationIdeal r c) ∘ₗ (LinearMap.toSpanSingleton R _ (Pi.single s 1)).coprod (DistribSMul.toLinearMap R _ (π (ι R s))) : End R _)
  have r1 : ∀ t m, ρ t (0, m) = (0, π t • m) := fun t => by
    induction t using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 s => simp [ρ]
    | mul _ _ u v => simp [u, v, mul_smul]
    | add _ _ u v => simp [u, v, add_smul]
  have r2 : ∀ t s, ρ (t * ι R s) (1, 0) = (0, Pi.single s (π t)) := fun t s => by rw [map_mul, End.mul_apply, show ρ (ι R s) (1, 0) = (0, Pi.single s 1) by simp [ρ], r1, ← Pi.single_smul, smul_eq_mul, mul_one]
  clear_value ρ
  have r3 : ∀ k, ∀ t ∈ freeAugmentationSubmodule R S ^ (k + 1), (ρ t (1, 0)).1 = 0 ∧ ∀ s, (ρ t (1, 0)).2 s ∈ J ^ k * ⊤ := fun k t m => by
    rw [pow_succ, show freeAugmentationSubmodule R S ^ k * freeAugmentationSubmodule R S = _ from (mul_assoc _ _ _).symm, ← span_eq (_ * ⊤), span_mul_span] at m
    induction m using span_induction with
    | mem _ m =>
      obtain ⟨u, m, _, ⟨s, rfl⟩, rfl⟩ := m
      refine r2 u s ▸ ⟨rfl, fun s' => ?_⟩
      dsimp only; rw [Pi.single_apply]; split_ifs
      exacts [Submodule.mul_induction_on m (fun x o y _ => map_mul π x y ▸ mul_mem_mul (q3 k x o) mem_top) fun x y u v => map_add π x y ▸ add_mem u v, zero_mem _]
    | zero => simp
    | add _ _ _ _ u v => exact ⟨by simp [u.1, v.1], fun s => by simpa using add_mem (u.2 s) (v.2 s)⟩
    | smul x _ _ u => exact ⟨by simp [u.1], fun s => by simpa using smul_mem _ x (u.2 s)⟩
  obtain ⟨φ, f1, f2⟩ : ∃ φ, ρ r (1, 0) = (0, φ) ∧ ∀ s, φ s - ∑ t, μ (t, s) • π (ι R t) ∈ J ^ 2 := by
    obtain ⟨u, v⟩ := r3 2 _ hr
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, r2] at u v
    exact ⟨_, Prod.ext (by simpa [Prod.fst_sum] using u) rfl, fun s => mul_le.2 (fun x m y _ => (mul_mem_pow_of_one_sup_eq_top q4 q5 two_ne_zero y m).2) (by simpa [Prod.snd_sum, Fintype.sum_prod_type, Pi.single_apply] using v s)⟩
  have sl : ∀ t (z : R × _), ρ t z = z.1 • ρ t (1, 0) + (0, π t • z.2) := fun t z => by rw [← r1, ← map_smul, ← map_add]; simp
  have ki : ∀ t ∈ TwoSidedIdeal.span (insert r (freeAugmentationSubmodule R S ^ (c + 1))), ∀ z, ∃ u : _ ⧸ truncatedRelationIdeal r c, ρ t z = (0, u • φ) := fun t m => by
    induction m using TwoSidedIdeal.span_induction with
    | mem t m =>
      obtain rfl | m := m
      · exact fun z => ⟨algebraMap _ _ z.1, by rw [sl, f1, q1]; simp⟩
      have := r3 c t m
      have u := q3 _ t m
      rw [q2, bot_mul] at this
      rw [pow_succ, q2, bot_mul] at u
      exact fun z => ⟨0, by rw [sl, show ρ t (1, 0) = 0 from Prod.ext this.1 (funext this.2), show π t = 0 from u]; simp⟩
    | zero => exact fun _ => ⟨0, by simp; rfl⟩
    | add _ _ _ _ u v => exact fun z => (u z).elim fun x s => (v z).elim fun y t => ⟨x + y, by simp [s, t, add_smul]⟩
    | neg _ _ u => exact fun z => (u z).elim fun x s => ⟨-x, by simp [s]⟩
    | left_absorb x _ _ u => exact fun z => (u z).elim fun y s => ⟨π x * y, by simp [s, r1, mul_smul]⟩
    | right_absorb x _ _ u => exact fun z => (u (ρ x z)).imp fun _ s => by simpa using s
  refine linearIndependent_iff.2 fun l h => ?_
  obtain ⟨u, hu⟩ := ki (l.sum fun w x => x • (w.1.map (ι R)).prod) (Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mkₐ R (truncatedRelationIdeal r (c + 1)) _ = 0 by
    simpa only [Finsupp.sum, Finsupp.linearCombination_apply, map_sum, map_smul, map_list_prod, List.map_map] using h)) (1, 0)
  have co : ∀ (w : {w : List S // w.length < c + 1 ∧ ¬ [a, b] <:+: w}), (ρ (w.1.map (ι R)).prod (1, 0)).1 = (if w.1 = [] then 1 else 0) ∧ ∀ s v, e.repr ((ρ (w.1.map (ι R)).prod (1, 0)).2 s) v = if w.1 = v.1 ++ [s] then 1 else 0 := by
    rintro ⟨w, l, o⟩
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w t =>
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, r2, map_list_prod, List.map_map, ← he ⟨w, by simpa using l, fun q => o (q.trans (List.prefix_append _ _).isInfix)⟩]
      exact ⟨by simp, fun s v => by by_cases q : s = t <;> simp [q, Finsupp.single_apply, Subtype.ext_iff, eq_comm (a := t)]⟩
  have c1 : ∀ s v, e.repr (u * φ s) v = l.sum fun w x => if w.1 = v.1 ++ [s] then x else 0 := fun s v => by
    simpa [Finsupp.sum, Prod.snd_sum, (co _).2, -map_list_prod] using congrArg (fun z => e.repr (z.2 s) v) hu.symm
  have fb := f2 b
  rw [Finset.sum_eq_single a (fun s _ o => by rw [m0 s o, zero_smul]) (by simp), m1, one_smul] at fb
  have u0 : ∀ k < c, ∀ w, w.1.length < k → e.repr u w = 0 := fun k => by
    induction k with
    | zero => exact fun _ _ => nofun
    | succ k i =>
      refine fun l w o => (Nat.lt_succ_iff_lt_or_eq.1 o).elim (i (k.lt_succ_self.trans l) w) fun o => ?_
      have := LinearMap.eqOn_span' (f := e.coord w) (g := e.coord ⟨w.1 ++ [a], by simpa [o] using l, not_infix_append_singleton n w.2.2⟩ ∘ₗ LinearMap.mulRight R (φ b)) ?_ ((mem_span_words_iff_repr_eq_zero e he).2 (i (k.lt_succ_self.trans l)))
      · exact this.trans ((c1 b _).trans (Finset.sum_eq_zero fun v _ => if_neg fun q => v.2.2 ⟨w, [], by simp [q]⟩))
      rintro _ ⟨v, ⟨v1, v2⟩, rfl⟩
      change e.repr (v.map (π ∘ ι R)).prod w = e.repr ((v.map (π ∘ ι R)).prod * φ b) _
      rw [← sub_add_cancel (φ b) (π (ι R a)), mul_add, map_add, Finsupp.add_apply, sp (v.length + 2) (_ * (φ b - _)) ((pow_add J _ _).ge (mul_mem_mul (list_prod_map_mem_pow_length (y := π ∘ ι R) q6 v) fb)) _ (by simp; omega), zero_add,
        show _ * π (ι R a) = ((v ++ [a]).map (π ∘ ι R)).prod by simp, ← he ⟨v, v2⟩]
      rcases v1.eq_or_lt with q | q
      · rw [← he ⟨v ++ [a], by simpa [← q] using l, not_infix_append_singleton n v2.2⟩]; simp [Finsupp.single_apply, Subtype.ext_iff]
      rw [sp _ _ (list_prod_map_mem_pow_length (y := π ∘ ι R) q6 _) _ (by simp; omega)]
      simp [Finsupp.single_apply, Subtype.ext_iff, show v ≠ w.1 by rintro rfl; omega]
  have ls : ∀ w, l w = ∑ x ∈ l.support, if x.1 = w.1 then l x else 0 := fun w => by simp [← Subtype.ext_iff]
  ext ⟨w, l', o⟩
  rw [ls]
  induction w using List.reverseRecOn with
  | nil => simpa [Finsupp.sum, Prod.fst_sum, (co _).1, -map_list_prod] using congrArg Prod.fst hu
  | append_singleton w t =>
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < c by simp at l'; omega)
    have := c1 t ⟨w, by simpa using l', fun q => o (q.trans (List.prefix_append _ _).isInfix)⟩
    rw [show u * φ t = 0 from LinearMap.eqOn_span' (f := LinearMap.mulRight R (φ t)) (g := 0) ?_ ((mem_span_words_iff_repr_eq_zero e he).2 (u0 c c.lt_succ_self))] at this
    · simpa [Finsupp.sum] using this.symm
    rintro _ ⟨v, ⟨v1, -⟩, rfl⟩
    exact q2.le (submodule_pow_le_pow_of_mul_le q4 c.succ_ne_zero (Nat.succ_le_succ v1) (pow_succ J _ ▸ mul_mem_mul (list_prod_map_mem_pow_length q6 v) ((sub_mem_iff_left _ (sum_mem fun s _ => smul_mem _ _ (q6 s))).1 (q4 (sq J ▸ f2 t)))))
end ProPGrothendieck.VirtuallySolubleAction
