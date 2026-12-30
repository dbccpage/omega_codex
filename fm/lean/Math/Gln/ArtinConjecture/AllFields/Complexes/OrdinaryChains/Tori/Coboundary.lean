import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.Prisms
noncomputable section
open scoped Classical
namespace ArtinAllFields.Cx.Tori
open Kron.EulerLocalisation Submodule
variable {N V B : Type} [AddCommGroup N] [AddAction N V] [AddCommGroup B] (v : V) {S : Set N} {t : N} {b c : List V → B}

def Per (S : Set N) (c : List V → B) : Prop := c [] = 0 ∧ ∀ l ∈ S, T l c = c

theorem Per.span (h : Per S c) (m : t ∈ span ℤ S) : T t c = c := by
  rw [← mem_toAddSubgroup, span_int_eq_addSubgroupClosure] at m
  induction m using AddSubgroup.closure_induction with
  | mem x m => exact h.2 x m
  | zero => simp
  | add x y _ _ a b => rw [T_add, a, b]
  | neg x _ a => conv_lhs => rw [← a, ← T_add, add_neg_cancel, T_zero]

theorem Per.ω_D (h : Per S b) {ts : List N} (m : ∀ t ∈ ts, t ∈ S) : ω v ts (D b) = 0 := by
  induction ts generalizing b with
  | nil => simpa [ω_nil, D_apply, ArtinSoluble.Z.K.cob_cons] using h.1
  | cons t ts ih =>
    rw [List.forall_mem_cons] at m
    simpa [D_ι, h.2 t m.1, ω_cons] using ih (b := ι t b) ⟨rfl, fun l k => by rw [T_ι, h.2 l k]⟩ m.2

variable (B) in
def Good (S : Set N) : Prop := ∀ c : List V → B, Per S c → D c = 0 → (∀ ts, (∀ t ∈ ts, t ∈ S) → ω v ts c = 0) → ∃ b, Per S b ∧ D b = c

theorem good_empty : Good B v (∅ : Set N) := fun c _ cl z =>
  ⟨cone v c, ⟨z [] (by simp), by simp⟩, (sub_eq_zero.1 (by rw [← cone_D, cl, map_zero])).symm⟩

variable {v}

theorem Good.tors (h : Good B v S) {n : ℕ} (m : n • t ∈ span ℤ S) (one : ∀ b : B, n • b = b) : Good B v (insert t S) := fun c pc cl z => by
  obtain ⟨b, pb, e⟩ := h c ⟨pc.1, fun l m => pc.2 l (.inr m)⟩ cl fun ts m => z ts fun t k => .inr (m t k)
  refine ⟨∑ j ∈ .range n, T (j • t) b, ⟨by simp [T_apply, pb.1], Set.forall_mem_insert.2 ⟨?_, fun l m => ?_⟩⟩, ?_⟩
  · simp only [map_sum, ← T_add, ← succ_nsmul]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => T (j • t) b), pb.span m]; simp
  · rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [T_comm, pb.2 l m]
  · simp only [map_sum, D_T, e, pc.span (nsmul_mem (subset_span (Set.mem_insert _ _)) _)]; ext; simp [one]

theorem exists_prim (f : ℤ → B) : ∃ F : ℤ → B, ∀ n, F (n + 1) - F n = f n := by
  refine ⟨fun n => ∑ i ∈ .range n.toNat, f i - ∑ i ∈ .range (-n).toNat, f (-(i + 1)), fun n => ?_⟩
  rcases le_or_gt 0 n with h | h
  · simp only [show (n + 1).toNat = n.toNat + 1 by omega, show (-(n + 1)).toNat = (-n).toNat by omega, Finset.sum_range_succ]; simp [h]
  · simp only [show (n + 1).toNat = n.toNat by omega, show (-n).toNat = (-(n + 1)).toNat + 1 by omega, Finset.sum_range_succ]
    rw [sub_sub_sub_cancel_left, add_sub_cancel_left]; congr 1; omega

theorem exists_rep (L : Submodule ℤ N) : ∃ r : N → N, (∀ x, r x - x ∈ L) ∧ ∀ l ∈ L, ∀ x, r (l + x) = r x := by
  choose s h using L.mkQ_surjective
  exact ⟨s ∘ L.mkQ, fun x => (Submodule.Quotient.eq L).1 (h _), fun l m x => congrArg s (by simpa)⟩

variable {fr : V → N} (hfr : ∀ (t : N) v, fr (t +ᵥ v) = t + fr v)
include hfr

theorem Good.free (h : Good B v S) (fre : ∀ n : ℤ, n • t ∈ span ℤ S → n = 0) : Good B v (insert t S) := fun c pc cl z => by
  obtain ⟨b, pb, rfl⟩ := h c ⟨pc.1, fun l m => pc.2 l (.inr m)⟩ cl fun ts m => z ts fun t k => .inr (m t k)
  obtain ⟨a, pa, e⟩ := h (T t b - b) ⟨sub_self (b []), fun l m => by rw [map_sub, T_comm, pb.2 l m]⟩
    (by rw [map_sub, D_T, pc.2 t (.inl rfl), sub_self]) fun ts m => by
      have := Per.ω_D v (b := ι t b) ⟨rfl, fun l k => by rw [T_ι, pb.2 l k]⟩ m
      rwa [D_ι, map_sub, ← ω_cons, z _ (List.forall_mem_cons.2 ⟨.inl rfl, fun t k => .inr (m t k)⟩), sub_zero] at this
  obtain ⟨r, r1, r2⟩ := exists_rep (span ℤ (insert t S))
  choose H hH using fun x => mem_span_insert'.1 (r1 x)
  have H1 (x) : H (t + x) = H x + 1 := sub_eq_zero.1 (fre _ (by
    convert sub_mem (hH (t + x)) (hH x) using 1; rw [r2 t (subset_span (.inl rfl))]; module))
  have H2 (l) (m : l ∈ S) (x) : H (l + x) = H x := sub_eq_zero.1 (fre _ (by
    convert add_mem (sub_mem (hH (l + x)) (hH x)) (subset_span m) using 1; rw [r2 l (subset_span (.inr m))]; module))
  choose F hF using exists_prim (B := B)
  let a' (s : List V) : B := s.head?.elim 0 fun w => F (fun j => T ((j - H (fr w)) • t) a s) (H (fr w))
  have val (l : N) (w s) : T l a' (w :: s) = F (fun j => T l (T ((j - H (l + fr w)) • t) a) (w :: s)) (H (l + fr w)) := by rw [← hfr]; rfl
  have a1 : T t a' - a' = a := by
    ext (_ | ⟨w, s⟩)
    · exact (sub_self _).trans pa.1.symm
    simp only [Pi.sub_apply, val, H1, ← T_add, show ∀ j k : ℤ, (j - (k + 1)) • t + t = (j - k) • t by intros; module]
    exact (hF _ _).trans (by simp)
  have a2 (l) (m : l ∈ S) : T l a' = a' := by
    ext (_ | ⟨w, s⟩)
    · rfl
    have (k : N) : T l (T k a) = T k a := by rw [T_comm, pa.2 l m]
    simp only [val, H2 l m, this]; rfl
  refine ⟨b - D a', ⟨by simp [pb.1, D_apply], Set.forall_mem_insert.2 ⟨?_, fun l m => by rw [map_sub, ← D_T, a2 l m, pb.2 l m]⟩⟩, ?_⟩
  · rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← D_T, ← map_sub, a1, e]
  · rw [map_sub, sub_eq_self]; exact funext fun _ => ArtinSoluble.Z.K.cob_cob

variable (tors : ∀ t : N, IsOfFinAddOrder t → ∃ n : ℕ, n • t = 0 ∧ ∀ b : B, n • b = b)
include tors

theorem exists_good (v : V) {L : Submodule ℤ N} (fg : L.FG) : ∃ S, span ℤ S = L ∧ Good B v S := by
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨n, φ, su, ker⟩ : ∃ (n : ℕ) (φ : L →ₗ[ℤ] Fin n → ℤ), Function.Surjective φ ∧ ∀ x, φ x = 0 → IsOfFinAddOrder x := by
    obtain ⟨n, J, _, q, hq, k, ⟨E⟩⟩ := @AddCommGroup.equiv_free_prod_directSum_zmod L _ (Module.Finite.iff_addGroup_fg.1 this)
    have this (i) : NeZero (q i) := ⟨(hq i).ne_zero⟩
    have : Finite (DirectSum J fun i => ZMod (q i ^ k i)) := .of_injective _ DFunLike.coe_injective
    refine ⟨n, AddMonoidHom.toIntLinearMap (.mk' (fun x => (E x).1) (by simp)),
      Finsupp.equivFunOnFinite.surjective.comp (Prod.fst_surjective.comp E.surjective), fun x z => ?_⟩
    have z : (E x).1 = 0 := DFunLike.coe_injective z
    simpa using E.symm.toAddMonoidHom.isOfFinAddOrder (x := E x) (.prod_mk (a := (E x).1) (by simp [z]) (isOfFinAddOrder_of_finite _))
  choose u hu using fun i => su (Pi.single i 1)
  have li : LinearIndependent ℤ fun i => (u i).1 :=
    (LinearIndependent.of_comp φ (v := u) (by simpa [Function.comp_def, hu] using Pi.linearIndependent_single_one (Fin n) ℤ)).map' _ L.ker_subtype
  have g1 (s : Finset (Fin n)) : Good B v ((fun i => (u i).1) '' s) := by
    induction s using Finset.induction with
    | empty => simpa using good_empty v
    | insert i s ni ih =>
      rw [Finset.coe_insert, Set.image_insert_eq]
      exact ih.free hfr fun k m => li.eq_zero_of_smul_mem_span i k (span_mono (Set.image_mono (by grind)) m)
  have g2 (s : Finset N) (le : ∀ x ∈ s, x ∈ L) : Good B v (↑s ∪ Set.range fun i => (u i).1) := by
    induction s using Finset.induction with
    | empty => simpa using g1 .univ
    | insert x s _ ih =>
      rw [Finset.forall_mem_insert] at le
      rw [Finset.coe_insert, Set.insert_union]
      obtain ⟨k, k1, k2⟩ := tors _ (L.subtype.toAddMonoidHom.isOfFinAddOrder
        (ker (⟨x, le.1⟩ - ∑ i, φ ⟨x, le.1⟩ i • u i) (by ext; simp [hu, Pi.single_apply])))
      rw [map_sub, smul_sub, sub_eq_zero, map_sum] at k1
      refine (ih le.2).tors ?_ k2
      erw [k1]
      exact nsmul_mem (sum_mem fun i _ => smul_mem _ _ (subset_span (.inr ⟨i, rfl⟩))) _
  obtain ⟨s, e⟩ := fg
  exact ⟨_, by rw [span_union, e, sup_eq_left, span_le]; rintro _ ⟨i, rfl⟩; exact (u i).2, g2 s fun x m => e ▸ subset_span m⟩

theorem exact_of_tori {X : Type} [AddCommGroup X] (π : N →+ X) (c : X → List V → B) (nil : ∀ x, c x [] = 0) (cl : ∀ x, D (c x) = 0)
    (eqv : ∀ t x, T t (c (π t + x)) = c x) (z : ∀ x ts, (∀ t ∈ ts, π t = 0) → ω v ts (c x) = 0) (s : Finset N) :
    ∃ b : X → List V → B, ∀ x, b x [] = 0 ∧ D (b x) = c x ∧ ∀ t ∈ s, T t (b (π t + x)) = b x := by
  obtain ⟨S, e, g⟩ := exists_good hfr tors v (L := span ℤ s ⊓ LinearMap.ker π.toIntLinearMap) (FG.of_le ⟨s, rfl⟩ inf_le_left)
  have k (l) (m : l ∈ S) : π l = 0 := (e.le (subset_span m)).2
  choose b pb db using fun x => g (c x) ⟨nil x, fun l m => by simpa [k l m] using eqv l x⟩ (cl x) fun ts m => z x ts fun t h => k t (m t h)
  obtain ⟨r, r1, r2⟩ := exists_rep ((span ℤ s).map π.toIntLinearMap)
  choose δ d1 d2 using r1
  replace d2 : ∀ x, π (δ x) = r x - x := d2
  refine ⟨fun x => T (δ x) (b (r x)), fun x => ⟨(pb _).1, by rw [D_T, db, ← eqv (δ x) x, d2, sub_add_cancel], fun t m => ?_⟩⟩
  have : r (π t + x) = r x := r2 _ ⟨t, subset_span m, rfl⟩ x
  simp only [this]
  rw [← T_add, ← sub_add_cancel (δ (π t + x) + t) (δ x), T_add, (pb _).span (e.ge ⟨sub_mem (add_mem (d1 _) (subset_span m)) (d1 _), ?_⟩)]
  simp [d2, this]; abel

end ArtinAllFields.Cx.Tori
