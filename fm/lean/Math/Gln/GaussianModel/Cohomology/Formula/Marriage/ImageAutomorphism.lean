import Gln.GaussianModel.Cohomology.Formula.ApproximateHomomorphisms
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.MarriageTheorem

namespace GaussianCohomology.Formula.Lift
open GaussianFoundations GaussianFoundations.Laurent Submodule Finset
open FormsAsCovers.Hall (IsUnits Forbids Shares entry exists_units IsRank)
open RamanujanBound (IsHard)

section Ring
variable {N : Type} [Ring N] {B : Subring N} {e γ γ' m m' n : N}

variable (B e γ) in
structure IsArrow : Prop where
  idem : e * e = e
  left : e * γ = 0
  right : γ * e = γ
  commute {b} : b ∈ B → Commute e b ∧ Commute γ b

def tri (e γ m m' n : N) : N := m * e + m' * (1 - e) + n * γ

namespace IsArrow
variable (h : IsArrow B e γ) (a : m ∈ B) (b : m' ∈ B) (c : n ∈ B)
include h a b c

theorem idem_mul : e * tri e γ m m' n = m * e := by
  simp [tri, mul_add, mul_sub, (h.commute a).1.left_comm, (h.commute b).1.left_comm, (h.commute b).1.eq, (h.commute c).1.left_comm, h.idem, h.left]

theorem tri_mul (p p' q) : tri e γ p p' q * tri e γ m m' n = tri e γ (p * m) (p' * m') (p' * n + q * m) := by
  have k : γ * tri e γ m m' n = m * γ := by nth_rw 1 [← h.right]; rw [mul_assoc, h.idem_mul a b c, (h.commute a).2.left_comm, h.right]
  rw [tri]; simp only [add_mul, mul_assoc, sub_mul, k, h.idem_mul a b c]; unfold tri; noncomm_ring

theorem relDim_img_span_eq [Norm N] [Neumann N] (I : Submodule N N) : exc (img I e) (N ∙ tri e γ m m' n) = exc (img I e) (img (N ∙ m) e ⊔ img (img (pre ⊥ m') n) γ) := by
  have k : (1 - e) * tri e γ m m' n = m' * (1 - e) + n * γ := by rw [sub_mul, h.idem_mul a b c, tri]; noncomm_ring
  rw [← relDim_inf_self, ← relDim_inf_self (C := _ ⊔ _)]
  refine congrArg _ (le_antisymm ?_ (inf_le_inf_left _ (sup_le ?_ ?_)))
  · rintro _ ⟨⟨x, i, rfl⟩, s⟩
    obtain ⟨v, (s : v * _ = x * e)⟩ := mem_span_singleton.1 s
    have z : v * (m' * (1 - e)) = 0 := by simpa [tri, mul_assoc, add_mul, sub_mul, mul_sub, h.idem, h.right, mul_add] using congr($s * (1 - e))
    refine ⟨⟨x, i, rfl⟩, mem_sup.2 ⟨_, mul_mem_img (mem_span_singleton.2 ⟨v, rfl⟩), _, mul_mem_img (mul_mem_img (v := v * (1 - e)) ?_), .trans ?_ s⟩⟩
    · rwa [mem_pre, mul_assoc, ((Commute.one_left _).sub_left (h.commute b).1).eq]
    · simp [tri, mul_add, z, mul_assoc, sub_mul, (h.commute c).1.left_comm, h.left]
  · rw [img_span, span_singleton_le_iff_mem]; exact mem_span_singleton.2 ⟨e, h.idem_mul a b c⟩
  rw [img_img]
  exact img_le.2 fun v (z : v * m' = 0) => mem_span_singleton.2 ⟨v * (1 - e), by rw [smul_eq_mul, mul_assoc, k, mul_add, ← mul_assoc, z, zero_mul, zero_add]⟩

end IsArrow

def pairs (h : IsArrow B e γ) (h' : IsArrow B e γ') : Subring (N × N) where
  carrier := {x | ∃ m m' n : B, (tri e γ m m' n, tri e γ' m m' n) = x}
  zero_mem' := ⟨0, 0, 0, by simp [tri]⟩
  one_mem' := ⟨1, 1, 0, by simp [tri]⟩
  add_mem' := by rintro _ _ ⟨a, b, c, rfl⟩ ⟨p, q, r, rfl⟩; refine ⟨a + p, b + q, c + r, ?_⟩; ext <;> simp [tri, add_mul] <;> abel
  neg_mem' := by rintro _ ⟨a, b, c, rfl⟩; refine ⟨-a, -b, -c, ?_⟩; ext <;> simp [tri] <;> abel
  mul_mem' := by rintro _ _ ⟨a, b, c, rfl⟩ ⟨p, q, r, rfl⟩; exact ⟨a * p, b * q, b * r + c * p, by simp [h.tri_mul, h'.tri_mul]⟩

theorem diag_mem (h : IsArrow B e γ) (h' : IsArrow B e γ') (a : m ∈ B) : (m, m) ∈ pairs h h' := ⟨⟨m, a⟩, ⟨m, a⟩, 0, by simp [tri, mul_sub]⟩

variable {μ ι κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [Fintype ν]

def fold (F : μ → μ → N) (s : ι → μ) (t : κ → μ) (A : ι → κ → N) : N := ∑ i, ∑ j, F (s i) (t j) * A i j

theorem fold_mul {F : μ → μ → N} (u : IsUnits F) (s : ι → μ) {t : κ → μ} (inj : t.Injective) (r : ν → μ) {A : ι → κ → N}
    (c : ∀ i j k l, Commute (A i j) (F k l)) (D : κ → ν → N) : fold F s t A * fold F t r D = fold F s r fun i k => ∑ j, A i j * D j k := by
  classical
  simp only [fold, sum_mul]; simp [mul_sum, mul_assoc, (c _ _ _ _).left_comm, u.mul', inj.eq_iff]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype μ] [DecidableEq μ] in
theorem map_fold {N' : Type} [Ring N'] (f : N →+* N') (F) (s : ι → μ) (t : κ → μ) (A) : f (fold F s t A) = fold (f <| F · ·) s t (f <| A · ·) := by simp [fold]

end Ring

variable {R J κ B : Type} [OpField R] [Ring B] {S : Set Site} {z : J → R} {g g' : κ → R} {ε : ℝ}

theorem le_of_forbids {α β : B →+* R} (c : S.Countable) (sh : Shares α β S) {e p q : R} (f : Forbids α β p q)
    (h : ∀ a b, exc (R ∙ (e * α a)) (R ∙ α b) ≤ exc (R ∙ (e * β a)) (R ∙ β b)) : ‖e * p‖ ≤ ‖e - q‖ := by
  classical
  obtain ⟨ι, κ, _, _, a, b, k, l, hp, hk, hq⟩ := f
  obtain ⟨T, t, o⟩ := exists_lies (e, p, q, l, (α <| a ·), (α <| b · ·))
  simp only [lies_prod, lies_pi] at o
  obtain ⟨oe, op, oq, ol, oa, ob⟩ := o
  obtain ⟨F, C, u, -, d, lies⟩ := exists_units (Option (ι ⊕ κ)) R (c.union t)
  rw [Set.disjoint_union_left] at d
  have ap {x : R} (o : Lies T x) (i j) := o.apart (lies i j) d.2
  choose G ga gb using fun i j => sh _ ((lies i j).mono d.1.subset_compl_left)
  have s : (some ∘ Sum.inl : ι → Option (ι ⊕ κ)).Injective := fun _ _ => by simp
  have t : (some ∘ Sum.inr : κ → Option (ι ⊕ κ)).Injective := fun _ _ => by simp
  let A := fold G (fun _ : Unit => none) (some ∘ .inl) fun _ => a
  let D := fold G (some ∘ .inr) (some ∘ .inl) b
  let K := fold F (some ∘ .inl) (fun _ : Unit => none) fun i _ => k i
  have e₁ : α A * K = p * F none none := by
    simp only [A, K, map_fold, ga]; rw [fold_mul u _ s _ fun _ _ _ _ => (ap (oa _) ..).commute]; simp [fold, ← hp, (ap op _ _).commute.eq]
  have e₂ : α D * K = 0 := by simp only [D, K, map_fold, ga]; rw [fold_mul u _ s _ fun _ _ _ _ => (ap (ob ..) ..).commute]; simp [fold, hk]
  have e₃ : (fold F (fun _ : Unit => none) (some ∘ .inr) fun _ => l) * β D = q * β A := by
    simp only [A, D, map_fold, gb]; rw [fold_mul u _ t _ fun _ _ _ _ => (ap (ol _) ..).commute]; simp [fold, ← hq, mul_sum, (ap oq _ _).commute.left_comm]
  have e₄ : F none none * β A = β A := by simp [A, fold, gb, mul_sum, u.mul']
  have := ((relDim_img_le _ _ K).trans (h A D)).trans ((relDim_mono le_rfl ((span_singleton_le_iff_mem ..).2 (mem_span_singleton.2 ⟨_, e₃⟩))).trans
    (by simpa only [img_top] using relDim_img_img_le_norm_sub ⊤ (e * β A) (q * β A)))
  rw [img_span, img_span, e₂, span_zero_singleton, relDim_bot, realDim_span_singleton, mul_assoc, e₁, ← sub_mul, ← e₄, ← mul_assoc, ← mul_assoc] at this
  replace this := this.trans (rank_mul_le_left ..)
  rw [((ap oe ..).mul (ap op ..)).rank_mul, ((ap oe ..).sub (ap oq ..)).rank_mul] at this
  exact le_of_mul_le_mul_right this (norm_pos_iff.2 fun z => by simpa [z] using u.norm_corner (x := 1) (by simp) none)

theorem commute_words {f b : R} (l : Lies S f) (hom : ∀ j, Commute (z j) f) (m : b ∈ ratWords S z) : Commute f b :=
  words_le (B := .centralizer {f}) (fun j _ e => e ▸ (hom j).symm) (fun _ m _ e => e ▸ (Apart.commute ⟨S, l, m⟩)) m _ rfl

theorem relDim_sup_iSup_img_eq_add {U V : Submodule R R} (u : ∀ k, g k ∈ keeping U) (v : ∀ k, g k ∈ keeping V) (I) :
    exc I (V ⊔ ⨆ k, img U (g k)) = exc I (U ⊔ V) + exc (I ⊓ (U ⊔ V) ⊔ V) (V ⊔ ⨆ k, img (U ⊔ V) (g k)) := by
  simp only [mem_keeping] at u v
  have e : V ⊔ ⨆ k, img (U ⊔ V) (g k) = V ⊔ ⨆ k, img U (g k) := by
    simp only [img_sup, iSup_sup_eq]; rw [← sup_assoc, sup_eq_left]; exact le_sup_of_le_left (iSup_le v)
  rw [e, relDim_sup, relDim_of_le (le_sup_left (a := V)), add_zero, sup_left_idem, ← relDim_inf, inf_eq_right.2 (sup_le le_sup_right (le_sup_of_le_left (iSup_le u)))]

variable [IsHard (lin R)] [Finite J] [Fintype κ]

theorem _root_.GaussianCohomology.Formula.exists_automorphism (c : S.Countable) (lies : Lies S (z, g, g')) (hom : ∀ j k, Commute (z j) (g k)) (hom' : ∀ j k, Commute (z j) (g' k))
    (h : ∀ U I V, IsFormula (ratWords S z) U I → IsFormula (ratWords S z) I V → exc I (V ⊔ ⨆ k, img U (g k)) ≤ exc I (V ⊔ ⨆ k, img U (g' k))) (pos : 0 < ε) :
    ∃ (a : R) (b : κ → κ → R), (∀ j, ‖z j * a - a * z j‖ ≤ ε) ∧ (∀ l k j, ‖z j * b l k - b l k * z j‖ ≤ ε) ∧ (∀ l, ‖g' l * a - ∑ k, b l k * g k‖ ≤ ε) ∧
      1 ≤ ‖a‖ + ε := by
  classical
  simp only [lies_prod, lies_pi] at lies
  obtain ⟨oz, og, og'⟩ := lies
  obtain ⟨E, T, u, t, d, o⟩ := exists_units (Option κ) R c
  have cE {x : R} (l : Lies S x) (i j) := ((o i j).apart l d.symm).commute
  let B := ratWords (S ∪ T) z
  let γ (g : κ → R) := ∑ k, E (some k) none * g k
  have cB {b} (m : b ∈ B) (i j) := commute_words ((o i j).mono (by simp)) (fun _ => (cE (oz _) ..).symm) m
  have le : B ≤ ratWords S z := words_mono fun _ l => Lies.mono l (by simp)
  have lying {U} (m : Definable B U) : Lying (.id R) (S ∪ Tᶜ) U := fun x l => m.keeps fun _ m =>
    (commute_words (l.mono (by grind)) (fun j => (Apart.commute ⟨S, oz j, l.mono (by simp)⟩)) m).symm
  have arrow {g : κ → R} (og : ∀ k, Lies S (g k)) (hom : ∀ j k, Commute (z j) (g k)) : IsArrow B (E none none) (γ g) :=
    ⟨by simp [u.mul], by simp [γ, mul_sum, u.mul'], by simp [γ, sum_mul, mul_assoc, ← (cE (og _) _ _).eq, u.mul'],
      fun m => ⟨cB m .., .sum_left _ _ _ fun k _ => (cB m ..).mul_left (commute_words (og k) (hom · k) (le m))⟩⟩
  have value {g : κ → R} (og : ∀ k, Lies S (g k)) (hom : ∀ j k, Commute (z j) (g k)) (a m m' n : B) :
      exc (R ∙ (a * E none none)) (R ∙ tri (E none none) (γ g) m m' n) = ‖E none none‖ * exc (R ∙ a.1) (R ∙ m.1 ⊔ ⨆ k, img (img (pre ⊥ m'.1) n) (g k)) := by
    have dU := (Definable.bot.pre m'.2).img n.2
    rw [← img_span, (arrow og hom).relDim_img_span_eq m.2 m'.2 n.2]
    generalize img (pre ⊥ m'.1) n = U at dU
    have k (i j) : img U (E i j) ≤ U := mem_keeping.1 (dU.keeps fun _ m => (cB m ..).symm)
    have e : img U (γ g) = img (⨆ k, img U (g k)) (E none none) := by
      rw [img_iSup]
      refine le_antisymm ((img_sum_le ..).trans (iSup_mono fun l => le_of_eq_of_le ?_ (img_mono (img_mono (k (some l) none)))))
        (iSup_le fun l => le_of_eq_of_le ?_ (img_mono (k none (some l)))) <;> simp [γ, mul_sum, mul_assoc, ← (cE (og _) _ _).eq, u.mul']
    have o' : (GaussianFoundations.Laurent.lying R (S ∪ T)ᶜ : Set R) ⊆ off (.id R) (S ∪ T) := (coeffs_lying (c.union t)).off
    obtain ⟨C, cC, p, q, r⟩ := Site.exists_large (((Definable.span a.2).exists_sites o').and (((Definable.span m.2).exists_sites o').and (dU.exists_sites o')))
    have w {x : R} (l : Lies S x) : x ∈ FormsAsCovers.Hall.wild (.id R) (S ∪ C \ (S ∪ T)) := FormsAsCovers.Hall.wild_of_lies (ρ := .id R) (l.mono (by simp))
    have l := words_le (Λ := (GaussianFoundations.Laurent.lying R (S ∪ T)ᶜ : Set R) ∩ FormsAsCovers.Hall.wild (.id R) (C \ (S ∪ T))) (fun j => w (oz j)) fun _ m => FormsAsCovers.Hall.wild_mono m.2 (by simp)
    rw [e, ← img_sup]
    exact (p.lying l).relDim_img_eq_norm_mul (((q.mono l).sup (.iSup fun k => (r.mono l).img (w (og k)))).lying le_rfl) (c.union (cC.mono Set.sdiff_subset)) ((o ..).mono (by grind))
  let P := pairs (arrow og hom) (arrow og' hom')
  have sh : Shares ((RingHom.fst R R).comp P.subtype) ((RingHom.snd R R).comp P.subtype) (S ∪ T) := fun x l => ⟨⟨_, diag_mem _ _ (mem_words l)⟩, rfl, rfl⟩
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (Fintype.card (Option κ))
  obtain ⟨ψ, near, big⟩ := FormsAsCovers.Hall.marriage (c.union t) sh (fun j : Option J => j.elim ⟨(γ g, γ g'), 0, 0, 1, by simp [tri]⟩
    fun j => ⟨_, diag_mem _ _ (arrow_mem_words z _ j)⟩) (fun _ : Unit => E none none) (fun _ => E none none) (fun _ => ‖E none none‖) (fun _ p q f => by
      refine (IsRank.le_add _ (E none none * p)).trans (add_le_add (by simpa [mul_sub, u.mul] using rank_mul_le_right (E none none) (E none none - p))
        (le_of_forbids (c.union t) sh f ?_))
      rintro ⟨_, a, a', a'', rfl⟩ ⟨_, m, m', n, rfl⟩
      change exc (R ∙ (_ * tri ..)) (R ∙ tri ..) ≤ exc (R ∙ (_ * tri ..)) (R ∙ tri ..)
      rw [(arrow og hom).idem_mul a.2 a'.2 a''.2, (arrow og' hom').idem_mul a.2 a'.2 a''.2, value og hom, value og' hom']
      have dU := (Definable.bot.pre (le m'.2)).img (le n.2)
      have dV := Definable.span (le m.2)
      have dI := ((Definable.span (le a.2)).inf (dU.sup dV)).sup dV
      have k {g : κ → R} (og : ∀ k, Lies S (g k)) (hom : ∀ j k, Commute (z j) (g k)) {U} (d : Definable (ratWords S z) U) (k) : g k ∈ keeping U :=
        d.keeps fun _ m => (commute_words (og k) (hom · k) m).symm
      rw [relDim_sup_iSup_img_eq_add (k og hom dU) (k og hom dV), relDim_sup_iSup_img_eq_add (k og' hom' dU) (k og' hom' dV)]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (h _ _ _ ⟨dU.sup dV, dI, sup_le inf_le_right le_sup_right⟩ ⟨dI, dV, le_sup_right⟩)) (norm_nonneg _)) η0
  have k {x y : R} (l : ‖x - y‖ ≤ η) (i j) : ‖entry E i j y - entry E i j x‖ ≤ ε := by
    rw [norm_sub_rev, ← map_sub]; exact (IsRank.sum_le_card fun _ => (IsRank.mid ..).trans l).trans small.le
  have comm (a b j) : ‖z j * entry E a b ψ - entry E a b ψ * z j‖ ≤ ε := by
    simpa [-Fintype.sum_option, FormsAsCovers.Hall.entry_apply, mul_sum, sum_mul, mul_assoc, (cE (oz j) _ _).eq, (cE (oz j) _ _).left_comm] using k (near (some j)) a b
  refine ⟨entry E none none ψ, fun l k => entry E (some l) (some k) ψ, comm _ _, fun _ _ => comm _ _, fun l => ?_, ?_⟩
  · simpa [γ, mul_sum, sum_mul, u.entry_mul (cE (og _)), u.entry_mul' (cE (og' _))] using k (near none) (some l) none
  have a := u.norm_corner (u.commute · · none none ψ) none
  have b := u.norm_corner (x := 1) (by simp) none
  rw [u.mul_entry] at a; rw [mul_one, norm_one] at b
  linarith [mul_le_mul_of_nonneg_left (big ()) (Fintype.card (Option κ)).cast_nonneg]

end GaussianCohomology.Formula.Lift
