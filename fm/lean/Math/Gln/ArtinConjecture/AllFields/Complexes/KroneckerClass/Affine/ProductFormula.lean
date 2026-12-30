import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.ModularSymbol
noncomputable section
namespace ArtinAllFields.Kron.AffineCocycles
open Matrix
open ArtinSoluble.Z.K (Af Pl idem cob cob_map Witt)
variable {E J J₁ J₂ A W Y : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
  [CommRing A] [TopologicalSpace Y] {P : Set (Pl E)} (e : J₁ ⊕ J₂ ≃ J) (Z : Aux P)

def wide : (Bool ⊕ J₁) ⊕ J₂ ≃ Bool ⊕ J := (Equiv.sumAssoc _ _ _).trans (.sumCongr (.refl _) e)

theorem big_sum (a b : E) (q v t w) : sumLinearVertex (wide e) (big a b q v t, w) = big a b q (sumLinearVertex e (v, w)) (sumRat e t 0) := by
  refine Prod.ext ?_ (Submodule.ext fun _ => and_assoc)
  have : uni a b (sumRat e t 0) = directSumGL (wide e) (uni a b t) 1 ∧ up (directSumGL e v.1 w.1) = directSumGL (wide e) (up v.1) w.1 := by
    constructor <;> ext i j <;> obtain ⟨(i | i) | i, rfl⟩ := (wide e).surjective i <;> obtain ⟨(j | j) | j, rfl⟩ := (wide e).surjective j <;>
      simp [uni_val, up_val, directSumGL_val, wide, heis, sumRat, sumVec, Matrix.one_apply]
  simp [sumLinearVertex, big, this, mul_directSumGL]

theorem pad_sum (t : Rat E J₁) (t') : sumRat (wide e) (pad t) t' = pad (sumRat e t t') := by
  ext i <;> obtain ⟨(i | i) | i, rfl⟩ := (wide e).surjective i <;> simp [pad, sumRat, sumVec, wide]

theorem set_sum (u v i U) : split (wide e) ⁻¹' (Prod.fst ⁻¹' Z.D i ∩ Prod.map (view P u) id ⁻¹' U) =
    Z.D i ∩ view P (v, sumRat e u.2 0) ⁻¹' (split e ⁻¹' U) := by
  refine Set.ext fun z => and_congr .rfl (iff_of_eq (congrArg (· ∈ U) ?_))
  rw [view, split_add, split_pt, pt_zero]; exact Prod.ext rfl (zero_add _).symm

section
variable (Λ : Lim A)
theorem op_sum (c) : opR Λ Z.f Z.D (view P) (pull (sumLinearVertex (wide e)) (split (wide e)) c) =
    pull (fun v => sumVertex e (v.1, v.2, 0)) (split e) (Z.cl Λ c) := by
  ext s U
  simp only [op, pull, Lim.val_map]
  refine Λ.val_congr fun u _ r _ i => congrArg₂ c ?_ (set_sum e Z _ _ _ _)
  simp only [List.map_map, Function.comp_def, Aux.f, big_sum, sumVertex_eq, sub_sumRat, sub_self]

theorem op_sum₂ (c) : opR Λ Z.f₂ Z.D (view P ·.1) (pull (sumVertex (wide e)) (split (wide e)) c) =
    pull (fun v => (sumVertex e (v.1.1, v.2.1, 0), sumRat e v.1.2 v.2.2)) (split e) (op Λ Z.f₂ Z.D (view P ·.1) c) := by
  ext s U
  simp only [op, pull, Lim.val_map]
  refine Λ.val_congr fun u _ r _ i => congrArg₂ c ?_ (set_sum e Z _ _ _ _)
  simp only [List.map_map, Function.comp_def, Aux.f, Aux.f₂, big_sum, sumVertex_eq, sub_sumRat, sub_self, pad_sum]

def trade (t : Rat E J) (v : Vx E J × Rat E J) : Vx E J × Rat E J := ((v.1.1, v.1.2 + t), v.2 - t)

theorem view_pad (v) (t : Rat E J) (u i U) :
    view P (v, pad t) ⁻¹' (Z.D i ∩ view P u ⁻¹' U) = {z | z ∘ .inr ∈ Z.D i ∧ pt P (u.2 + t) + z ∘ .inr ∘ .inr ∈ U} := by
  have : pt P (pad t) = Sum.elim (fun _ => (0 : Af E)) (pt P t) := funext fun i => by cases i <;> simp [pt, pad, sumRat, sumVec]
  ext z; simp [view, this, Aux.D, pt_add, Pi.add_comp, add_assoc, Function.comp_assoc]

theorem op_trade (c) (t : Rat E J) (s U) :
    op Λ Z.f₂ Z.D (view P ·.1) (Z.cl Λ c) (List.map (trade t) s) U = op Λ Z.f₂ Z.D (view P ·.1) (Z.cl Λ c) s U := by
  simp only [op, Lim.val_map]
  refine Λ.val_congr fun u _ r _ i => Λ.val_congr fun u' _ r' _ j => congrArg₂ c ?_ (congrArg _ ?_)
  · simp only [List.map_map, Function.comp_def, Aux.f, Aux.f₂, trade, pad, sub_sumRat, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
  · simp only [Aux.f₂, view_pad, trade, add_add_sub_cancel]

theorem coh_of_empty {χ : Eˣ →* A} {μ c b x} (hb : (aff Empty P χ).IsCocycle 0 b) (sb : HasSymbol P μ fun s => b (s.map (·, 0))) (nil : c [] = 0)
    (h : IsCohomologousToCup (aff J P χ) (aff Empty P χ) false c b (pull (sumVertex (.sumEmpty J Empty)) (split (.sumEmpty J Empty)) x)) : Coh (aff J P χ) x c := by
  obtain ⟨u, h, k, e⟩ := h
  obtain ⟨v, w, one⟩ : ∃ (v : ℤˣ) (w : _), b [w] .univ = (v : ℤ) := by
    obtain ⟨v, s⟩ := sb
    have := s.pi (fun _ => .univ) isEmptyElim
    erw [cube, kuhn_point, Set.pi_univ, Fintype.prod_empty] at this
    exact ⟨v, _, (left_inv_eq_right_inv (by simp [← Int.cast_mul]) this).symm⟩
  have m : Mor (aff J P χ) ((aff J P χ).prod (aff Empty P χ)) (·, w) Prod.fst :=
    ⟨(Homeomorph.prodUnique _ _).isHomeomorph, fun _ _ => ⟨trivial, trivial⟩,
      fun a => ⟨by simpa [Function.comp_def] using a, fun u _ v _ => Subsingleton.elim 0 (u.2 - v.2) ▸ along_zero⟩,
      fun _ _ z a => by simpa [Function.comp_def] using a.1, fun g a => ⟨_, .inl ⟨g, a, rfl⟩, rfl, fun _ => rfl, fun _ => rfl⟩⟩
  refine ⟨u * v, _, m.cochain k, fun s U a t => ?_⟩
  have := e _ U .univ (m.allowed a) t ⟨isCompact_univ, isOpen_univ, le_rfl⟩
  have i (v : Vx E J) : sumVertex (.sumEmpty J Empty) (v, w) = v := Prod.ext (Prod.ext (Units.ext rfl)
    (Submodule.ext fun f => and_iff_left (show _ ∈ w.1.2 by rw [Subsingleton.elim w.1.2 ⊤]; trivial))) rfl
  have j : split (.sumEmpty J Empty) ⁻¹' (Prod.fst ⁻¹' U) = U := rfl
  rw [← cup_not, Bool.not_false, cup_eq _ (n := 0) fun s l => congrFun (hb.deg (s.map Prod.snd) (by simpa using l)) _] at this
  simp only [pull, Set.prod_univ, List.map_map, Function.comp_def, i, j, List.map_id', cob_map, List.drop_zero] at this ⊢
  rw [this]; cases s <;> simp [nil, one, mul_assoc]
end

variable {p : ℕ} [Fact p.Prime] {χ : Eˣ →* Witt p} (Λ : Lim (Witt p))

theorem coh_two {R : Site W Y (Witt p)} (g : Good R) {c} (h : ((two J P χ).prod R).IsCochain c) (cl : Closed ((two J P χ).prod R) c)
    (inv : ∀ t s U, c (List.map (Prod.map (trade t) id) s) U = c s U) :
    Coh ((aff J P χ).prod R) (pull (fun v => ((v.1, 0), v.2)) id c) (pull (fun v => (((v.1.1, 0), v.1.2), v.2)) id c) := by
  refine coh_drift (S := (aff J P χ).prod R) h cl le_rfl _ _ fun M M0 => ?_
  obtain ⟨d, d0, d1⟩ : ∃ d : Multiset (Vx E J × W) → Rat E J, d 0 = 0 ∧ ∀ a m, d (a ::ₘ m) = d m + (M : E)⁻¹ • a.1.2 :=
    ⟨fun m => (M : E)⁻¹ • (m.map (·.1.2)).sum, by simp, fun _ _ => by simp [add_comm]⟩
  have mean (N : Submodule E (Rat E J)) (t m) (e : Multiset.card m = M) (h : ∀ w ∈ m, (w : Vx E J × W).1.2 - t ∈ N) : d m - t ∈ N := by
    suffices d m - (m.card * (M : E)⁻¹) • t ∈ N by simpa [e, M0] using this
    clear e
    induction m using Multiset.induction with
    | empty => simp [d0]
    | cons a m ih =>
      rw [Multiset.forall_mem_cons] at h
      convert N.add_mem (ih h.2) (N.smul_mem (M : E)⁻¹ h.1) using 1
      rw [d1, Multiset.card_cons]; module
  have map (G : Vx E J × W → Vx E J × W) (γ t) (h : ∀ v, (G v).1.2 = t + actRat γ v.1.2) (m) (e : Multiset.card m = M) : d (m.map G) = t + actRat γ (d m) := by
    suffices d (m.map G) = (m.card * (M : E)⁻¹) • t + actRat γ (d m) by simpa [e, M0] using this
    have k (a : E) (t) : actRat γ (a • t) = a • actRat γ t := Prod.ext (smul_vecMul ..) (mulVec_smul ..)
    clear e
    induction m using Multiset.induction with
    | empty => simp [d0]
    | cons a m ih => simp only [Multiset.map_cons, d1, ih, h, actRat_add, k, Multiset.card_cons]; module
  refine ⟨fun v => (((v.1.1.1, d v.2), v.1.1.2 - d v.2), v.1.2), fun _ => by simp [d0], fun v => ?_, fun U a r => ?_, fun s a r hr => ?_, ?_⟩
  · simp [sub_eq_zero.1 (mean ⊥ v.1.2 (.replicate M v) (by simp) fun w a => by simp [Multiset.eq_of_mem_replicate a])]
  · refine .trans ?_ (inv ((M : E)⁻¹ • a.1.2) _ U)
    simp only [List.map_map, Function.comp_def, ad, d1, trade, Prod.map, id, sub_sub]
  · have m {u} (h : u ∈ s) := List.mem_map_of_mem (f := Prod.fst) h
    have k {v u w} (hv : v ∈ r) (hu : u ∈ s) (hw : w ∈ s) : d v.2 - u.1.2 ∈ alongSub w.1.1.2 :=
      mean _ _ _ (hr v hv).2.1 fun x hx => along_all a.1 (m ((hr v hv).2.2 x hx)) (m hu) _ (m hw)
    have sub {T : Type} (f : _ → T) : r.map (f ·.1) ⊆ s.map f := List.forall_mem_map.2 fun v a => List.mem_map_of_mem (hr v a).1
    simp only [Site.prod, two, aff, List.map_map, List.forall_mem_map, Function.comp_def]
    refine ⟨⟨⟨fun u x v y => ?_, fun u x v y => sub_mem_comm_iff.1 (k x (hr u x).1 (hr v y).1)⟩, g.allowed a.2 (sub _)⟩,
      fun n => Set.prod_mono (fun z hz v hv => ?_) (g.supp a.2 (sub _) (by simpa))⟩
    · rw [← sub_sub_sub_cancel_right _ _ v.1.1.2]; exact sub_mem (k x (hr v y).1 (hr v y).1) (k y (hr v y).1 (hr v y).1)
    · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ n
      rw [← sub_add_sub_cancel _ (pt P (d w.2)), ← pt_sub]
      exact stable_add (stable_mono P (sub _) (hz w hw)) (pt_mem_stable P (List.mem_map_of_mem hv) (k hw hv hv))
  · rintro _ (⟨_, ⟨γ, rfl⟩ | ⟨t, rfl⟩, rfl⟩ | ⟨γ, m, rfl⟩)
    · refine ⟨_, .inl ⟨_, .inl ⟨γ, rfl⟩, rfl⟩, rfl, fun v e => ?_⟩
      simp only [both]; rw [map _ γ 0 (fun _ => by simp) _ e]; simp [actRat_sub]
    · refine ⟨_, .inl ⟨_, .inr ⟨t, rfl⟩, rfl⟩, rfl, fun v e => ?_⟩
      simp only [both]; rw [map _ 1 t (fun _ => by simp) _ e]; simp
    · refine ⟨_, .inr ⟨γ, m, rfl⟩, rfl, fun v e => ?_⟩
      simp only [both]; rw [map _ 1 0 (fun _ => by simp) _ e]; simp

theorem product_formula_extended_cocycle {c₁ c₂ c} (h₁ : (lin (Bool ⊕ J₁) P χ).IsCochain c₁) (h₂ : (lin (Bool ⊕ J₂) P χ).IsCochain c₂)
    (hc : (lin (Bool ⊕ Bool ⊕ J) P χ).IsCochain c) (cl : Closed (lin _ P χ) c) (n₁ : ∀ U, Normal (c₁ · U)) (n₂ : ∀ U, Normal (c₂ · U))
    (h : IsCohomologousToCup (lin _ P χ) (lin _ P χ) true c₂ c₁ (pull (sumLinearVertex (wide (rev (wide e)))) (split (wide (rev (wide e)))) c)) :
    IsCohomologousToCup (aff J₁ P χ) (aff J₂ P χ) false (Z.cl Λ c₁) (Z.cl Λ c₂)
      (pull (sumVertex e) (split e) (pull (fun v => ((v.1, 0), v.2)) id (op Λ Z.f₂ Z.D (view P ·.1) (Z.cl Λ c)))) := by
  have x := (Z.lift J₂ χ).pr Λ good_lin h₂ h n₁
  rw [op_sum] at x
  have y := (Z.lift J₁ χ).pr Λ good_aff h₁ x.swap (normal_op Λ n₂)
  have l := (Z.lift₂ J₁ χ).prod (R := aff J₂ P χ) good_aff
  have k := (mor_sum P χ (wide e)).cochain ((Z.lift _ χ).cochain Λ hc)
  have z := coh_two (c := opR Λ Z.f₂ Z.D (view P ·.1) _) good_aff (l.cochain Λ k)
    (l.closed Λ k ((mor_sum P χ (wide e)).closed ((Z.lift _ χ).closed Λ hc cl))) fun t s U => by
      rw [op_sum₂]
      refine .trans ?_ (op_trade Z Λ c (sumRat e t 0) _ _)
      simp only [pull, List.map_map, Function.comp_def, trade, Prod.map, id, sumVertex_eq, add_sumRat, sub_sumRat, add_zero, sub_zero]
  unfold Aux.cl at y ⊢
  generalize op Λ Z.f Z.D (view P) c = a at y z ⊢
  refine (congrArg _ ?_).mp (IsCohomologousToCup.coh ((congrArg _ ?_).mp y) z) <;> funext s U
  · rw [op_sum₂]; simp only [pull, List.map_map, Function.comp_def, sumVertex_eq, sumRat_zero, Set.preimage_id]
  · simp only [pull, op, Lim.val_map, List.map_map, Function.comp_def, sumVertex_rev, Aux.f₂, pad, sumRat_zero]; rfl

end ArtinAllFields.Kron.AffineCocycles
