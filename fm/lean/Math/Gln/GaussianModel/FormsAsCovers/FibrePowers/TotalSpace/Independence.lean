import Gln.GaussianModel.FormsAsCovers.FibrePowers.BaseChange.Field
import Gln.GaussianModel.AllRanks.VarietyProperties.ShtukaCover

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F G G' E E' Γ Γ' : Type} [OpField K] [OpField F] [OpField G] [OpField G'] [AddCommGroup E] [AddCommGroup E'] [LinearOrder Γ] [LinearOrder Γ']

theorem hasPoints_trans [Consts K F] [Consts F G] [Consts K G] [HasPoints K F] [HasPoints F G] (tower : ∀ a, emb F G (emb K F a) = emb K G a) : HasPoints K G := by
  have : Serves K G := ⟨by convert (Serves.out (K := K) (F := F)).trans (Serves.out (K := F) (F := G)); ext; exact (tower _).symm⟩
  obtain ⟨I, U, p, _, h⟩ := HasPoints.exists_unbounded F G
  obtain ⟨φ, -, const⟩ := h.exists_hom (.id F)
  exact .of_power φ fun a => tower a ▸ const _

variable [Consts F G] {x : AddChar E G}

variable (F) in
def Leads (v : E → Γ) (x : E → G) : Prop := ∀ k b, ∀ z ∈ span Fᵐᵒᵖ (x '' {l | v l < v k}), ‖b‖ ≤ ‖x k * emb F G b + z‖

variable (F) in
def IsFree (x : E → G) : Prop := ∀ (S : Finset E) (a : E → F) (y : G),
  .ofReal (∑ k ∈ S, ‖a k‖) ≤ Rk (span Fᵐᵒᵖ ((fun k => x k * emb F G (a k)) '' S)) (ideal F y) + S.card * .ofReal ‖y‖

theorem Rk_insert (s : G) (S : Set G) (Y : Submodule Fᵐᵒᵖ G) : Rk (span Fᵐᵒᵖ (insert s S)) Y = Rk (Fᵐᵒᵖ ∙ s) (span Fᵐᵒᵖ S ⊔ Y) + Rk (span Fᵐᵒᵖ S) Y := by
  rw [Submodule.span_insert, sup_comm, Rk.sup_left, add_comm]

omit [AddCommGroup E] in
theorem Leads.isFree {x : E → G} {v : E → Γ} (h : Leads F v x) (inj : Injective v) : IsFree F x := fun S a y => by
  classical
  induction S using Finset.induction_on_max_value v with
  | empty => simp
  | insert k S new max ih =>
    rw [Finset.sum_insert new, Finset.coe_insert, image_insert_eq, Rk_insert, Finset.card_insert_of_notMem new, Nat.cast_succ, add_comm _ 1, one_add_mul, add_add_add_comm]
    refine ENNReal.ofReal_add_le.trans (add_le_add (tsub_le_iff_right.1 ?_) ih)
    rw [Rk_span_eq]
    refine le_iInf fun ⟨b, m⟩ => tsub_le_iff_right.2 ?_
    obtain ⟨z, i, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 m
    have low : z ∈ span Fᵐᵒᵖ (x '' {l | v l < v k}) := by
      refine span_le.2 (image_subset_iff.2 fun l m => ?_) i
      exact (span Fᵐᵒᵖ _).smul_mem (op (a l)) (subset_span (mem_image_of_mem x (show v l < v k from (max l m).lt_of_ne (inj.ne (ne_of_mem_of_not_mem m new)))))
    have := h k (a k - a k * b) (-z) (neg_mem low)
    rw [show x k * emb F G (a k - a k * b) + -z = y * w by simp [eq_sub_of_add_eq' e, mul_sub, mul_assoc, ← sub_eq_add_neg]] at this
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith [rank_mul_le_left y w, rank_mul_le_right (a k) b, norm_sub_norm_le (a k) (a k * b)]

theorem IsFree.leads [Module ℚ E] [Module.Finite ℚ E] [AddCommGroup Γ] [IsOrderedAddMonoid Γ] (h : IsFree F x) (comm : ∀ k s, Commute (x k) s) (v : E →+ Γ) :
    Leads F v x := fun k b z m => by
  classical
  obtain ⟨S, low, c, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 m
  generalize hy : x k * emb F G b + _ = y
  have bound (T : Finset E) : ∀ A ⊆ T, (∀ φ ∈ A, ∀ l ∈ S, l - k + φ ∈ T) → Rk (span Fᵐᵒᵖ (x '' T)) (ideal F y) + A.card * .ofReal ‖b‖ ≤ T.card := by
    induction T using Finset.induction_on_max_value v with
    | empty => simp
    | insert φ T new max ih =>
      intro A sub all
      have mem ψ (i : ψ ∈ A) l (m : l ∈ S) : l - k + ψ ∈ T := (Finset.mem_insert.1 (all ψ i l m)).resolve_left fun e => by
        have : v ψ ≤ v φ := (Finset.mem_insert.1 (sub i)).elim (· ▸ le_rfl) (max ψ)
        exact (show v l < v k from low m).not_ge (by simpa [← e] using this)
      rw [Finset.coe_insert, image_insert_eq, Rk_insert, Finset.card_insert_of_notMem new, Nat.cast_succ]
      grw [← ih (A.erase φ) (Finset.subset_insert_iff.1 sub) fun ψ i => mem ψ (Finset.mem_of_mem_erase i)]
      by_cases i : φ ∈ A
      · obtain ⟨w, r⟩ := OpField.regular b
        have idem : b * w * (b * w) = b * w := by rw [← mul_assoc, r]
        have sum : ENNReal.ofReal ‖1 - b * w‖ + .ofReal ‖b‖ ≤ 1 := by
          rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ENNReal.ofReal_le_one]
          linarith [rank_sylvester (b * w) (1 - b * w), show ‖b * w * (1 - b * w)‖ = 0 by simp [mul_sub, idem], r ▸ rank_mul_le_left (b * w) b]
        have : x φ * emb F G b ∈ span Fᵐᵒᵖ (x '' T) ⊔ ideal F y := by
          convert Submodule.add_mem_sup (S := span Fᵐᵒᵖ (x '' T)) (T := ideal F y) (neg_mem (Submodule.sum_mem _ (t := .univ) fun (l : S) _ =>
            Submodule.smul_mem _ (c l) (subset_span ⟨_, mem φ i l l.2, rfl⟩))) (show y * x (φ - k) ∈ _ by simp) using 1
          rw [← (comm ..).eq, ← hy, mul_add, ← mul_assoc, ← AddChar.map_add_eq_mul, sub_add_cancel, Finset.mul_sum, add_comm (_ * _), eq_neg_add_iff_add_eq]
          congr 2; ext l
          simp only [smul_eq, ← mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; abel
        grw [Rk_span_le_norm (a := 1 - b * w) (by simpa [mul_sub, mul_assoc] using Submodule.smul_mem _ (op w) this), ← Finset.card_erase_add_one i, ← sum]
        exact le_of_eq (by push_cast; ring)
      · grw [Rk_span_le_norm (a := 1) (by simp), Finset.erase_eq_of_notMem i]
        exact le_of_eq (by simp only [norm_one, ENNReal.ofReal_one]; ring)
  obtain ⟨g, mem⟩ := exists_grid (S.image (· - k))
  obtain ⟨e, sub⟩ := (S.eventually_all.2 fun l i => g.mem (mem _ (Finset.mem_image_of_mem _ i))).exists
  refine ge_of_tendsto' (by simpa using (g.tendsto e 0).mul_const ‖y‖) fun J => ?_
  have a := bound (g.box (e + J)) (g.box J) (g.mono (by omega)) fun φ i l m => g.add (sub l m) i
  have free := h (g.box (e + J)) 1 y
  simp only [Pi.one_apply, norm_one, map_one, mul_one, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast] at free
  have := ENNReal.toReal_mono (by finiteness) ((ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top (by simp) (le_self_add.trans a))).1 (a.trans free))
  rw [div_mul_eq_mul_div, le_div_iff₀' (g.card_pos J)]; simpa using this

theorem exists_order (E : Type) [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] : ∃ v : E →+ Lex (Fin (Module.finrank ℚ E) →₀ ℚ), Injective v :=
  ⟨.mk' (fun φ => toLex ((Module.finBasis ℚ E).repr φ)) (by simp), toLex.injective.comp (LinearEquiv.injective _)⟩

omit [AddCommGroup E] [AddCommGroup E'] in
theorem Leads.trans [Consts G G'] [Consts F G'] {v : E → Γ} {w : E' → Γ'} {x : E → G} {y : E' → G'} (h : Leads F v x) (h' : Leads G w y)
    (tower : ∀ a, emb G G' (emb F G a) = emb F G' a) (inj : Injective w) : Leads F (fun p : E' × E => toLex (w p.1, v p.2)) (fun p => y p.1 * emb G G' (x p.2)) := by
  intro k b z m
  obtain ⟨a, i, j⟩ : ∃ a ∈ span Fᵐᵒᵖ (x '' {l | v l < v k.2}), z - y k.1 * emb G G' a ∈ span Gᵐᵒᵖ (y '' {l | w l < w k.1}) := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨l, lt, rfl⟩ := m
      obtain lt | ⟨e, lt⟩ := Prod.Lex.toLex_lt_toLex.1 lt
      · exact ⟨0, zero_mem _, by simpa using Submodule.smul_mem (span Gᵐᵒᵖ (y '' {l | w l < w k.1})) (op (x l.2)) (subset_span ⟨l.1, lt, rfl⟩)⟩
      · exact ⟨_, subset_span ⟨l.2, lt, rfl⟩, by simp [inj e]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ p q => exact let ⟨_, i, j⟩ := p; let ⟨_, i', j'⟩ := q; ⟨_, add_mem i i', by simpa only [map_add, mul_add, add_sub_add_comm] using add_mem j j'⟩
    | smul c _ _ p => exact let ⟨_, i, j⟩ := p; ⟨_, Submodule.smul_mem _ c i, by simpa [tower, sub_mul, mul_assoc] using Submodule.smul_mem _ (op (emb F G c.unop)) j⟩
  grw [h k.2 b a i, h' k.1 _ _ j]
  simp [tower, mul_add, mul_assoc]

theorem exists_total {k B Y : Type} [OpField k] [OpField B] [OpField Y] [Consts k Y] [Consts F Y] [HasPoints k Y] [Consts G' B] [Module ℚ E] [Module.Finite ℚ E]
    [Module ℚ E'] [Module.Finite ℚ E'] (j : k →ₒ G') {x : AddChar E Y} {y : AddChar E' B} (a : IsFree F x) (b : IsFree G' y) (cx : ∀ k s, Commute (x k) s)
    (cy : ∀ k s, Commute (y k) s) : ∃ (T : Type) (_ : OpField T) (_ : Consts B T) (i : Y →ₒ T),
      (HasPoints B T ∧ ∃ (I : Type) (U : Ultrafilter I) (p : I → T → B), IsPoints U p ∧ ∀ ω s, p ω (i s) ∈ range ((emb G' B).comp j)) ∧
      (∀ a, i (emb k Y a) = emb B T (emb G' B (j a))) ∧
      (∀ V : Set Y, V.Finite → ∀ Λ > 0, excess B Λ (i '' V) ∅ = excess k Λ V ∅) ∧ @IsFree F T (E' × E) _ _ ⟨i.comp (emb F Y)⟩ fun p => emb B T (y p.1) * i (x p.2) := by
  obtain ⟨T, _, _, i, pts, const, same, lead⟩ := exists_extension' Y ((emb G' B).comp j)
  obtain ⟨v, inj⟩ := exists_order E
  obtain ⟨w, inj'⟩ := exists_order E'
  let _ : Consts Y T := ⟨i⟩
  let _ : Consts F T := ⟨i.comp (emb F Y)⟩
  refine ⟨T, _, _, i, pts, const, same, Leads.isFree ((a.leads cx v).trans (w := w) (y := (emb B T <| y ·)) (fun φ c z m => ?_) (fun _ => rfl) inj')
    (toLex.injective.comp (inj'.prodMap inj))⟩
  obtain ⟨S, low, u, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 m
  exact lead .univ (fun l : S => y l) (y φ) (fun u c => (j.rank_map c).ge.trans <| b.leads cy w φ _ _ <| sum_mem fun l _ =>
    Submodule.smul_mem _ (op (j (u l))) (subset_span ⟨l, low l.2, rfl⟩)) (fun l => (u l).unop) c

end FormsAsCovers.Powers
