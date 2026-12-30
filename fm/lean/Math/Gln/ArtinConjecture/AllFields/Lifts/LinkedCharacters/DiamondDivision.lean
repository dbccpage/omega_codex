import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.Main
noncomputable section
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open Ideal CyclicPatchedModules LocalRingTheory
variable {p : ℕ} [hp : Fact p.Prime] {R G T ι : Type} [CommRing R] [CommGroup G] [CommGroup T] {K 𝔱 : Ideal R} {Δ m e : ℕ} {u x : R}

def Div (Δ : ℕ) (𝔱 K : Ideal R) (u : R) : Prop := ∀ m < Δ, ∀ x, u * x ∈ K ⊔ 𝔱 ^ (m + 1) → x ∈ K ⊔ 𝔱 ^ m

theorem mem_sup_one : x ∈ K ⊔ span {u} ↔ ∃ c, x - u * c ∈ K := by
  rw [sup_comm, mem_span_singleton_sup]; exact exists_congr fun c => by simp [← eq_sub_iff_add_eq', mul_comm]

theorem Div.of_mem (h : Div Δ 𝔱 K x) (k : x ∈ K ⊔ span {u}) : Div Δ 𝔱 K u := fun m l y a => h m l y <| by
  obtain ⟨c, k⟩ := mem_sup_one.1 k
  exact OneModule₂.mem_eq (Ideal.add_mem _ (mul_mem_left _ c a) (mem_sup_left (mul_mem_left _ y k))) (by ring)

theorem Div.prod {s : Finset ι} {t : ι → R} (h : ∀ i ∈ s, Div Δ 𝔱 K (t i)) (l : m + s.card ≤ Δ) (k : (∏ i ∈ s, t i) * x ∈ K ⊔ 𝔱 ^ (m + s.card)) : x ∈ K ⊔ 𝔱 ^ m := by
  induction s using Finset.cons_induction with
  | empty => simpa using k
  | cons i s n ih =>
    simp only [Finset.card_cons, Finset.prod_cons, Finset.forall_mem_cons, mul_assoc] at h l k
    exact ih h.2 (by omega) (h.1 _ l _ k)

theorem sup_one_le {s : R →+* R} (a : K ≤ K.comap s) (x) : K ⊔ span {x} ≤ (K ⊔ span {s x}).comap s :=
  sup_le (a.trans (comap_mono le_sup_left)) ((span_singleton_le_iff_mem _).2 (mem_comap.2 OneModule₂.self_mem))

theorem Div.conj (h : Div Δ 𝔱 (K ⊔ span {x}) u) {s : R →+* R} (ss : ∀ r, s (s r) = r) (a : K ≤ K.comap s) (b : 𝔱 ≤ 𝔱.comap s) :
    Div Δ 𝔱 (K ⊔ span {s x}) (s u) := fun m l y k => by
  have le (x) (m : ℕ) := (sup_le_sup (sup_one_le a x) ((pow_right_mono b m).trans (le_comap_pow s m))).trans (le_comap_sup s)
  simpa only [mem_comap, ss] using le _ _ (h m l (s y) (by simpa only [mem_comap, _root_.map_mul, ss] using le _ _ k))

theorem exists_factor {s : Finset ι} {t : ι → R} (rel : u * x ∈ K) (h : ∀ k ∈ s, Div Δ 𝔱 (K ⊔ span {t k}) u ∧ ∀ i ∈ s, i ≠ k → Div Δ 𝔱 (K ⊔ span {t k}) (t i))
    (l : m + s.card ^ 2 ≤ Δ) : ∃ g, x - (∏ i ∈ s, t i) * g ∈ K ⊔ 𝔱 ^ m := by
  induction s using Finset.cons_induction generalizing m with
  | empty => exact ⟨x, by simp⟩
  | cons k s n ih =>
    simp only [Finset.card_cons, Finset.forall_mem_cons, add_sq] at h l
    obtain ⟨g, a⟩ := ih (m := m + s.card + 1) (fun k m => (h.2 k m).imp_right And.right) (by omega)
    have b := Div.prod (m := m) (x := g) (fun i m => h.1.2.2 i m (ne_of_mem_of_not_mem m n)) (by omega) (h.1.1 _ (by omega) _
      (sup_le_sup_right (le_sup_left (a := K)) _ (OneModule₂.mem_eq (Ideal.sub_mem _ (mem_sup_left rel) (mul_mem_left _ u a)) (by ring))))
    rw [sup_right_comm, mem_sup_one] at b
    exact b.imp fun c b => OneModule₂.mem_eq (Ideal.add_mem _ (mul_mem_left _ (∏ i ∈ s, t i) b) (sup_le_sup_left (pow_le_pow_right (by omega)) K a))
      (by rw [Finset.prod_cons]; ring)

open Polynomial in
theorem exists_double (d : R) : ∃ (Q : Type) (_ : CommRing Q) (i : R →+* Q) (r : Q →+* R) (ξ : Q), (∀ x, r (i x) = x) ∧ r ξ = d ∧ ξ * ξ = i d * ξ ∧
    ∀ x, ξ * x = 0 → r x = 0 := by
  refine ⟨AdjoinRoot (X * (X - C d)), _, AdjoinRoot.of _, AdjoinRoot.lift (.id R) d (by simp), .root _, by simp, by simp,
    AdjoinRoot.mk_eq_mk.2 ⟨1, by ring⟩, fun x h => ?_⟩
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨c, k⟩ := (AdjoinRoot.mk_eq_zero (g := X * P)).1 h
  rw [AdjoinRoot.lift_mk, isRegular_X.left (k.trans (mul_assoc ..))]; simp

theorem map_augmentationIdeal {Q : Type} [CommRing Q] (f : R →+* Q) (χ : ι → R) : (AugmentationIdeal₃ χ).map f = AugmentationIdeal₃ fun g => f (χ g) := by
  simp [map_span, ← Set.range_comp, Function.comp_def]

theorem exists_deform (χ : G →* R) (p0 : (p : R) = 0) (nil : AugmentationIdeal₃ χ ^ m = ⊥) (l : m < p ^ e) (c : G →* Multiplicative (ZMod (p ^ e))) {g} (cg : c g = .ofAdd 1) :
    ∃ (Q : Type) (_ : CommRing Q) (ψ : G →* Q) (r : Q →+* R), (p : Q) = 0 ∧ AugmentationIdeal₃ ψ ^ (m + 1) ≤ ⊥ ∧ (∀ h, c h = 1 → χ h = 1 → ψ h = 1) ∧ (∀ h, r (ψ h) = χ h) ∧
      ∀ x, (ψ g - 1) * x = 0 → r x = 0 := by
  obtain ⟨Q, _, i, r, ξ, ri, rξ, sq, ann⟩ := exists_double (χ g - 1)
  have q0 : (p : Q) = 0 := by simpa using congrArg i p0
  obtain ⟨F, hF⟩ : ∃ F, F = (AugmentationIdeal₃ χ).map i ⊔ span {ξ} := ⟨_, rfl⟩
  have F2 : F * F ≤ (AugmentationIdeal₃ χ).map i * F := by
    nth_rw 1 [hF]; rw [Ideal.sup_mul]; refine sup_le le_rfl ?_
    nth_rw 1 [hF]; rw [Ideal.mul_sup, span_singleton_mul_span_singleton, sq, sup_le_iff, span_singleton_le_iff_mem, mul_comm]
    exact ⟨mul_mono_right (le_sup_right.trans hF.ge), mul_mem_mul (mem_map_of_mem _ (sub_one_mem_augmentationIdeal χ g)) (hF.ge OneModule₂.self_mem)⟩
  have Fm (m : ℕ) : F ^ (m + 1) ≤ (AugmentationIdeal₃ χ).map i ^ m * F := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; grw [ih, mul_assoc, F2]; rw [pow_succ, mul_assoc]
  specialize Fm m
  rw [← Ideal.map_pow, nil, Ideal.map_bot, bot_mul] at Fm
  have one (h) : Ideal.Quotient.mk F (i (χ h)) = 1 := (Quotient.mk_eq_one_iff_sub_mem _).2 (hF.ge (mem_sup_left (by simpa using mem_map_of_mem i (sub_one_mem_augmentationIdeal χ h))))
  have zero : Ideal.Quotient.mk F ξ = 0 := Quotient.eq_zero_iff_mem.2 (hF.ge OneModule₂.self_mem)
  have pw (u : Q) (h : Ideal.Quotient.mk F u = 1) : u ^ p ^ e = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul, geom_eq q0, ← pow_succ]
    exact pow_eq_zero_of_le (by omega) (Fm (pow_mem_pow ((Quotient.mk_eq_one_iff_sub_mem _).1 h) _))
  have hu := pw (i (χ g⁻¹) * (1 + ξ)) (by simp [one, zero])
  obtain ⟨ψ, hψ⟩ : ∃ ψ : G →* Q, ∀ h, ψ h = i (χ h) * AddChar.zmodChar _ hu (c h).toAdd :=
    ⟨i.toMonoidHom.comp χ * (AddChar.zmodChar _ hu).toMonoidHom.comp c, fun _ => rfl⟩
  have inv : χ g⁻¹ * χ g = 1 := by rw [← _root_.map_mul]; simp
  refine ⟨Q, _, ψ, r, q0, (pow_right_mono (AI_le_iff_sub_one_mem.2 fun h => (Quotient.mk_eq_one_iff_sub_mem _).1 ?_) _).trans Fm, by simp +contextual [hψ],
    by simp [hψ, AddChar.zmodChar_apply, ri, rξ, inv], ?_⟩
  · simp [hψ, AddChar.zmodChar_apply, one, zero]
  rwa [hψ, cg, toAdd_ofAdd, ← Nat.cast_one (R := ZMod _), AddChar.zmodChar_apply', pow_one, mul_left_comm, ← mul_assoc, ← i.map_mul, inv, i.map_one, one_mul,
    add_sub_cancel_left]

theorem div_group [Fintype G] (c : G →* Multiplicative (ZMod (p ^ e))) {g} (cg : c g = .ofAdd 1) (j : ι → G) (cj : ∀ a, c (j a) = 1) :
    Div (p ^ e) (AugmentationIdeal₃ (MonoidAlgebra.of ℤ G)) (span {(p : MonoidAlgebra ℤ G)} ⊔ AugmentationIdeal₃ fun a => MonoidAlgebra.of ℤ G (j a)) (MonoidAlgebra.of ℤ G g - 1) := fun m l x h => by
  generalize hK : _ ⊔ AugmentationIdeal₃ (MonoidAlgebra.of ℤ G) ^ m = K
  have le := (map_mk_eq_bot_of_le hK.le).le
  simp only [Ideal.map_sup, Ideal.map_pow, map_augmentationIdeal, sup_le_iff, AI_le_iff_sub_one_mem] at le
  obtain ⟨Q, _, ψ, r, q0, nil, one, rψ, ann⟩ := exists_deform ((Ideal.Quotient.mk K).toMonoidHom.comp (MonoidAlgebra.of ℤ G))
    (by simpa [map_span] using le.1.1) (bot_unique le.2) l c cg
  have eq : r.comp (ev ψ) = Ideal.Quotient.mk K := MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext (by simp [rψ]))
  rw [← Quotient.eq_zero_iff_mem, ← eq]
  replace h := mem_map_of_mem (ev ψ) h
  simp only [Ideal.map_sup, Ideal.map_pow, map_augmentationIdeal, _root_.map_mul, map_sub, _root_.map_one, show ∀ g, ev ψ (MonoidAlgebra.of ℤ G g) = ψ g by simp] at h
  exact ann _ (sup_le (sup_le (by simp [map_span, q0]) (AI_le_iff_sub_one_mem.2 fun a => mem_bot.2 (sub_eq_zero.2 (one _ (cj a) (sub_eq_zero.1 (le.1.2 a)))))) nil h)

theorem div_flat [Fintype G] {χ : T →* R} {k : G →* T} (fl : FlatOver K (χ.comp k)) (M : Subgroup T) (su : ∀ t, ∃ g, k g / t ∈ M ∧ χ (k g) - χ t ∈ K)
    (c : T →* Multiplicative (ZMod (p ^ e))) (le : M ≤ c.ker) {t} (ct : c t = .ofAdd 1) :
    Div (p ^ e) (AugmentationIdeal₃ χ) (K ⊔ span {(p : R)} ⊔ AugmentationIdeal₃ fun a : M => χ a) (χ t - 1) := by
  choose g a b using su
  have eq (m : ℕ) : (K ⊔ span {(p : R)} ⊔ AugmentationIdeal₃ fun a : M => χ a) ⊔ AugmentationIdeal₃ χ ^ m = (((span {(p : MonoidAlgebra ℤ G)} ⊔ AugmentationIdeal₃ fun a : M.comap k => MonoidAlgebra.of ℤ G a) ⊔
      AugmentationIdeal₃ (MonoidAlgebra.of ℤ G) ^ m).map ((Ideal.Quotient.mk K).comp (ev (χ.comp k)))).comap (Ideal.Quotient.mk K) := by
    rw [sup_assoc K, sup_assoc K, ← comap_map_quotientMk]
    simp only [Ideal.map_sup, Ideal.map_pow, map_augmentationIdeal]
    simp only [map_span, Set.image_singleton, map_natCast, RingHom.comp_apply, show ∀ g, ev (χ.comp k) (MonoidAlgebra.of ℤ G g) = χ (k g) by simp]
    have b (t) := congrArg (· - 1) (Ideal.Quotient.eq.2 (b t))
    refine congrArg _ (congrArg₂ (_ ⊔ · ⊔ · ^ m) ?_ ?_) <;> refine le_antisymm ?_ ?_ <;> refine AI_le_iff_sub_one_mem.2 fun t => subset_span ?_
    exacts [⟨⟨g t, by simpa using M.mul_mem (a t) t.2⟩, b t⟩, ⟨⟨_, t.2⟩, rfl⟩, ⟨_, b t⟩, ⟨_, rfl⟩]
  intro m l x
  rw [eq, eq]
  refine fun h => colon_map fl (div_group (c.comp k) (g := g t) (((MonoidHom.div_mem_ker_iff c).1 (le (a t))).trans ct) (fun a : M.comap k => a.1) (fun a => le a.2) m l) ?_
  exact OneModule₂.mem_eq (mem_comap.1 h) (by simp [Ideal.Quotient.eq.2 (b t)])

end ArtinAllFields.GaloisLifts.LinkedCharacters
