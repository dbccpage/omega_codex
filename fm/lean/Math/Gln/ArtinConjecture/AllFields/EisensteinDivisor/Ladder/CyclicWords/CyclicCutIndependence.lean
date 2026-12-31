import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.RelationsAndForms
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Low
variable {n : ℕ} {R S Γ Λ ι : Type} [CommRing R] [CommRing S] [Monoid Γ] [Fintype ι] [DecidableEq ι] [DecidableEq Λ]

def tup (f : ι → Γ) (g : Γ) : Option ι → Γ := fun i => i.elim g f
@[simp] theorem tup_apply_none (f : ι → Γ) (g) : tup f g none = g := rfl
@[simp] theorem tup_apply_some (f : ι → Γ) (g a) : tup f g (some a) = f a := rfl
@[simp] theorem rel_tup_none_eq_frameDet (c : Γ → ι → R) (f g) : rel c (tup f g) none = frameDet c f := rel_none _ _

def without (X : Set Γ) (ℓ : Λ → Γ) (a : Λ) : Submonoid Γ := Submonoid.closure (X ∪ ℓ '' {a}ᶜ)

variable {𝒟 : Fields R} {x : ConeRepresentation n Γ R} {X : Set Γ} {ℓ : Λ → Γ} {D : Λ → Full n → Derivation ℤ R R}

theorem frame_mem {g} (h : g ∈ X) (a : Λ) : g ∈ without X ℓ a := Submonoid.subset_closure (.inl h)

theorem word_mem {a : Λ} {l : List Λ} (h : a ∉ l) : (l.map ℓ).prod ∈ without X ℓ a :=
  list_prod_mem <| List.forall_mem_map.2 fun j hj =>
    Submonoid.subset_closure (.inr ⟨j, fun e : j = a => h (e ▸ hj), rfl⟩)

theorem without_le {a : Λ} {M : Submonoid Γ} (h : ∀ g ∈ X, g ∈ M) (h' : ∀ j, j ≠ a → ℓ j ∈ M) : without X ℓ a ≤ M :=
  Submonoid.closure_le.2 (Set.union_subset h (Set.image_subset_iff.2 h'))

section
variable (hD : IsDual 𝒟 x X ℓ D)
include hD

theorem d_letter (a c a' i k) : D a c ((x (ℓ a')).m i k) = if a' = a ∧ (i, k) = c then 1 else 0 :=
  hD.dual a c a' (i, k)

theorem d_frame {g} (hg : g ∈ X) (a c i k) : D a c ((x g).m i k) = 0 := hD.frame a c g hg (i, k)

theorem der_without {a g} (h : g ∈ without X ℓ a) (c) : der (D a c) (x g) = 0 :=
  without_le (M := kill x (D a c)) (fun _ hg => der_eq_iff.2 (d_frame hD hg a c))
    (fun j hj => der_eq_iff.2 fun i k => by simp [d_letter hD, hj]) h

theorem levi_without {a' g} (h : g ∈ without X ℓ a') (a) {c : Full n} (hc : ¬ Same c.1 c.2) (e) :
    D a c (levi x g e) = 0 := by
  refine without_le (M := along x (D a c)) (fun _ hg i k _ => d_frame hD hg a c i k) ?_ h _ _ (.inl e.2)
  rintro j - i k (hik | ⟨⟨⟩⟩)
  exact (d_letter hD ..).trans (if_neg (by rintro ⟨-, rfl⟩; exact hc hik))

theorem levi_word (l : List Λ) (a) {c : Full n} (hc : ¬ Same c.1 c.2) (e) : D a c (levi x (l.map ℓ).prod e) = 0 := by
  refine (along x (D a c)).list_prod_mem (l := l.map ℓ) (List.forall_mem_map.2 ?_) _ _ (.inl e.2)
  rintro j - i k (hik | ⟨⟨⟩⟩)
  exact (d_letter hD ..).trans (if_neg (by rintro ⟨-, rfl⟩; exact hc hik))

theorem lie_without {a' g} (h : g ∈ without X ℓ a') (i c j c') : der ⁅D i c, D j c'⁆ (x g) = 0 :=
  without_le (M := kill x ⁅D i c, D j c'⁆)
    (fun _ hg => der_eq_iff.2 fun _ _ => by simp [Derivation.commutator_apply, d_frame hD hg])
    (fun _ _ => der_eq_iff.2 fun _ _ => by
      simp only [Derivation.commutator_apply, d_letter hD]; split_ifs <;> simp) h

theorem secondDerivative_cross {i j : Λ} {v v' : List Λ} (h : (i :: v ++ j :: v').Nodup) (r s : Fin n) :
    D i (r.castSucc, Fin.last n) (D j (Fin.last n, s.castSucc)
      ((x ((i :: v).map ℓ).prod).cross (x ((j :: v').map ℓ).prod))) =
    (x (v.map ℓ).prod).m (Fin.last n) (Fin.last n) * (x (v'.map ℓ).prod).m s.castSucc r.castSucc := by
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 h
  have key : ∀ {i : Λ} {v : List Λ}, (i :: v).Nodup → ∀ c,
      der (D i c) (x ((i :: v).map ℓ).prod) = unit c * x (v.map ℓ).prod := fun {i v} h c => by
    rw [List.map_cons, List.prod_cons, map_mul, der_mul, der_without hD (word_mem (List.nodup_cons.1 h).1),
      mul_zero, add_zero]
    congr 1; ext; simp [d_letter hD, unit]
  rw [d_cross, der_without hD (word_mem fun hj => h3 _ hj _ List.mem_cons_self rfl), zero_cross, zero_add, key h2,
    d_cross, key h1, cross_unit, der_mul,
    der_without hD (word_mem fun hj => h3 _ List.mem_cons_self _ (List.mem_cons_of_mem _ hj) rfl)]
  have : ∀ (ξ : Derivation ℤ R R) (c : Full n), der ξ (unit c) = 0 := fun ξ c => by
    ext; simp only [der_m, unit, Matrix.of_apply]; split_ifs <;> simp
  simp [this]
end

structure Ctx (𝒟 : Fields R) (x : ConeRepresentation n Γ R) (X : Set Γ) (f : Levi n → Γ) (b : Γ → Γ → R) (ℓ : Λ → Γ)
    (D : Λ → Full n → Derivation ℤ R R) : Prop where
  fX : ∀ a, f a ∈ X
  det : IsUnit (frameDet (levi x) f)
  inv : Inv x b
  loc : ∀ g h, Local 𝒟 x (X ∪ {g, h}) (b g h)
  dual : IsDual 𝒟 x X ℓ D

namespace Ctx
variable {f : Levi n → Γ} {b : Γ → Γ → R} (H : Ctx 𝒟 x X f b ℓ D) {i j a a' : Λ} {c c' : Full n}
include H

theorem d_eq_zero {ξ} (hξ : ξ ∈ 𝒟.S) {g h} (hg : g ∈ without X ℓ a) (hh : h ∈ without X ℓ a)
    (h0 : ∀ g ∈ without X ℓ a, der ξ (x g) = 0) : ξ (b g h) = 0 :=
  H.loc g h ξ hξ fun k hk => der_eq_iff.1 <| h0 k <| by
    rcases hk with hk | rfl | rfl
    exacts [frame_mem hk a, hg, hh]

theorem secondDerivative_eq_zero_of_mem_without (ha : a = i ∨ a = j) {g h} (hg : g ∈ without X ℓ a) (hh : h ∈ without X ℓ a) :
    D i c (D j c' (b g h)) = 0 := by
  have h1 := fun c => H.d_eq_zero (H.dual.mem a c) hg hh fun _ hg => der_without H.dual hg c
  have h2 := H.d_eq_zero (𝒟.lie_mem _ (H.dual.mem i c) _ (H.dual.mem j c')) hg hh
    fun _ hg => lie_without H.dual hg ..
  rcases ha with rfl | rfl
  · simpa [Derivation.commutator_apply, h1] using h2
  · simp [h1]

variable (hc : ¬ Same c.1 c.2) (hc' : ¬ Same c'.1 c'.2)
include hc hc'

theorem secondDerivative_onRel {g h : Option (Levi n) → Γ} (hg : ∀ k, g k ∈ without X ℓ a') (hh : ∀ k, h k ∈ without X ℓ a)
    (B : Γ → Γ → R) : D i c (D j c' (onRel (levi x) B g h)) = onRel (levi x) (fun g h => D i c (D j c' (B g h))) g h := by
  rw [d_onRel _ (fun k => levi_without H.dual (hg k) j hc') (fun k => levi_without H.dual (hh k) j hc'),
    d_onRel _ (fun k => levi_without H.dual (hg k) i hc) (fun k => levi_without H.dual (hh k) i hc)]

theorem move (ha : a = i ∨ a = j) {A u : Γ} {h : Option (Levi n) → Γ} (hA : A ∈ without X ℓ a')
    (hu : u ∈ without X ℓ a) (hh : ∀ k, h k ∈ without X ℓ a) :
    ∑ k, rel (levi x) h k * D i c (D j c' (b (A * u) (h k))) =
      ∑ k, rel (levi x) h k * D i c (D j c' (b A (u * h k))) := by
  have e : onRel (levi x) (fun g h => b (g * u) h) (tup f A) h = onRel (levi x) (fun g h => b g (u * h)) (tup f A) h :=
    H.inv.inv (isRel_rel _ _) (isRel_rel _ _) u
  have hg : ∀ k, tup f A k ∈ without X ℓ a' := Option.forall.2 ⟨hA, fun k => frame_mem (H.fX k) _⟩
  replace e := congrArg (fun t => D i c (D j c' t)) e
  simp only [H.secondDerivative_onRel hc hc' hg hh] at e
  rw [onRel_eq, onRel_eq, bil_eq, bil_eq, Fintype.sum_option] at e
  conv_rhs at e => rw [Fintype.sum_option]
  have z1 : ∀ e k, D i c (D j c' (b (f e * u) (h k))) = 0 := fun e k =>
    H.secondDerivative_eq_zero_of_mem_without ha (mul_mem (frame_mem (H.fX e) a) hu) (hh k)
  have z2 : ∀ e k, D i c (D j c' (b (f e) (u * h k))) = 0 := fun e k =>
    H.secondDerivative_eq_zero_of_mem_without ha (frame_mem (H.fX e) a) (mul_mem hu (hh k))
  simp only [tup_apply_some, tup_apply_none, rel_tup_none_eq_frameDet, z1, z2, mul_zero, Finset.sum_const_zero, add_zero] at e
  exact H.det.mul_left_cancel e

theorem cut (ha : a = i ∨ a = j) (ha' : a' = i ∨ a' = j) {A u B : Γ} (hA : A ∈ without X ℓ a')
    (hu : u ∈ without X ℓ a) (hu' : u ∈ without X ℓ a') (hB : B ∈ without X ℓ a) :
    D i c (D j c' (b (A * u) B)) = D i c (D j c' (b A (u * B))) := by
  have e := H.move hc hc' ha hA hu (h := tup f B) (Option.forall.2 ⟨hB, fun k => frame_mem (H.fX k) _⟩)
  have z1 : ∀ e, D i c (D j c' (b (A * u) (f e))) = 0 := fun e =>
    H.secondDerivative_eq_zero_of_mem_without ha' (mul_mem hA hu') (frame_mem (H.fX e) _)
  have z2 : ∀ e, D i c (D j c' (b A (u * f e))) = 0 := fun e =>
    H.secondDerivative_eq_zero_of_mem_without ha' hA (mul_mem hu' (frame_mem (H.fX e) _))
  simp only [Fintype.sum_option, tup_apply_some, tup_apply_none, rel_tup_none_eq_frameDet, z1, z2, mul_zero, Finset.sum_const_zero, add_zero] at e
  exact H.det.mul_left_cancel e

variable {b' : Γ → Γ → R} (H' : Ctx 𝒟 x X f b' ℓ D) (φ : R →+* S) (lam : S)
include H'

theorem word {W l l' : List Λ} (hW : W.Nodup) (hl : (l ++ l') ~r W) (hi : i ∉ l') (hj : j ∉ l)
    (hz : ∀ v v', (i :: v ++ j :: v') ~r W → φ (D i c (D j c' (b ((i :: v).map ℓ).prod ((j :: v').map ℓ).prod))) =
      lam * φ (D i c (D j c' (b' ((i :: v).map ℓ).prod ((j :: v').map ℓ).prod)))) :
    φ (D i c (D j c' (b (l.map ℓ).prod (l'.map ℓ).prod))) =
      lam * φ (D i c (D j c' (b' (l.map ℓ).prod (l'.map ℓ).prod))) := by
  by_cases hi' : i ∈ l
  swap
  · rw [H.secondDerivative_eq_zero_of_mem_without (.inl rfl) (word_mem hi') (word_mem hi), H'.secondDerivative_eq_zero_of_mem_without (.inl rfl) (word_mem hi') (word_mem hi),
      map_zero, mul_zero]
  by_cases hj' : j ∈ l'
  swap
  · rw [H.secondDerivative_eq_zero_of_mem_without (.inr rfl) (word_mem hj) (word_mem hj'), H'.secondDerivative_eq_zero_of_mem_without (.inr rfl) (word_mem hj) (word_mem hj'),
      map_zero, mul_zero]
  obtain ⟨p, v, rfl⟩ := List.append_of_mem hi'
  obtain ⟨p', v', rfl⟩ := List.append_of_mem hj'
  obtain ⟨n1, n2, -⟩ := List.nodup_append.1 (hl.nodup_iff.2 hW)
  have ip : i ∉ p := fun h => (List.nodup_append.1 n1).2.2 _ h _ List.mem_cons_self rfl
  have jp : j ∉ p' := fun h => (List.nodup_append.1 n2).2.2 _ h _ List.mem_cons_self rfl
  rw [List.mem_append, not_or] at hi hj
  have key : ∀ {b}, Ctx 𝒟 x X f b ℓ D → D i c (D j c' (b ((p ++ i :: v).map ℓ).prod ((p' ++ j :: v').map ℓ).prod)) =
      D i c (D j c' (b ((i :: v ++ p').map ℓ).prod ((j :: v' ++ p).map ℓ).prod)) := fun {b} H => by
    simp only [List.map_append, List.prod_append]
    rw [← H.cut hc hc' (.inl rfl) (.inr rfl) (mul_mem (word_mem hj.1) (word_mem hj.2)) (word_mem hi.1) (word_mem jp)
      (word_mem hi.2), H.inv.symm, mul_assoc, ← H.cut hc hc' (.inr rfl) (.inl rfl) (word_mem hi.2) (word_mem hj.1)
      (word_mem ip) (mul_mem (word_mem hj.2) (word_mem jp)), H.inv.symm]
  rw [key H, key H']
  exact hz (v ++ p') (v' ++ p) <| .trans
    (by simpa using List.isRotated_append (l := i :: v ++ p' ++ j :: v') (l' := p)) hl

theorem tuples (p t l : Option (Levi n) → List Λ) (hW : ∀ k k', (p k ++ t k ++ l k').Nodup)
    (hp : ∀ k, j ∉ p k) (ht : ∀ k, i ∉ t k) (hl : ∀ k, i ∉ l k)
    (hz : ∀ k k' v v', (i :: v ++ j :: v') ~r (p k ++ t k ++ l k') →
      φ (D i c (D j c' (b ((i :: v).map ℓ).prod ((j :: v').map ℓ).prod))) =
        lam * φ (D i c (D j c' (b' ((i :: v).map ℓ).prod ((j :: v').map ℓ).prod)))) :
    φ (D i c (D j c' (onRel (levi x) b (fun k => ((p k ++ t k).map ℓ).prod) fun k => ((l k).map ℓ).prod))) = lam *
      φ (D i c (D j c' (onRel (levi x) b' (fun k => ((p k ++ t k).map ℓ).prod) fun k => ((l k).map ℓ).prod))) := by
  have key : ∀ {b}, Ctx 𝒟 x X f b ℓ D →
      D i c (D j c' (onRel (levi x) b (fun k => ((p k ++ t k).map ℓ).prod) fun k => ((l k).map ℓ).prod)) =
      ∑ k, rel (levi x) (fun k => ((p k ++ t k).map ℓ).prod) k * ∑ k', rel (levi x) (fun k => ((l k).map ℓ).prod) k' *
        D i c (D j c' (b ((p k).map ℓ).prod ((t k ++ l k').map ℓ).prod)) := fun {b} H => by
    rw [d_onRel _ (fun k => levi_word H.dual _ j hc') (fun k => levi_word H.dual _ j hc'),
      d_onRel _ (fun k => levi_word H.dual _ i hc) (fun k => levi_word H.dual _ i hc), onRel_eq, bil_eq]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    simp only [List.map_append, List.prod_append]
    exact H.move hc hc' (.inl rfl) (word_mem (hp k)) (word_mem (ht k)) fun k => word_mem (hl k)
  rw [key H, key H']
  simp only [map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [H.word hc hc' H' φ lam (hW k k') (by rw [List.append_assoc]) (by simp [ht, hl]) (hp k) (hz k k')]
  ring

end Ctx
end ArtinAllFields.EisensteinLadder.Low
