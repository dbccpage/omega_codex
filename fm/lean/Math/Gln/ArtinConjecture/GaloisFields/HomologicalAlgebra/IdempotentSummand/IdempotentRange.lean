import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.CohomologyProjection
set_option autoImplicit false
open CategoryTheory
noncomputable section
namespace ArtinGaloisProofs.CommutingIdempotentAlgebra

section mon
variable {K : Type} [Monoid K] {α : Type}

theorem comm_lists (l l' : List K) (h : ∀ x ∈ l, ∀ y ∈ l', Commute x y) : Commute l.prod l'.prod :=
  Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => h x hx y hy

theorem absorb (g : α → K) (p : K) : ∀ l : List α, (∀ a ∈ l, p * g a = p) → p * (l.map g).prod = p
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.prod_cons, ← mul_assoc, h a (by simp)]
    exact absorb g p l fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem prod_mul_mem (g : α → K) (hc : ∀ a b, Commute (g a) (g b)) (hi : ∀ a, g a * g a = g a) :
    ∀ l : List α, ∀ a ∈ l, (l.map g).prod * g a = (l.map g).prod
  | [], a, ha => absurd ha (List.not_mem_nil)
  | b :: l, a, ha => by
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · have : Commute (g a) (l.map g).prod := Commute.list_prod_right _ _ (fun y hy => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; exact hc a c)
      rw [mul_assoc, ← this.eq, ← mul_assoc, hi]
    · rw [mul_assoc, prod_mul_mem g hc hi l a ha]

theorem prod_idem (g : α → K) (hc : ∀ a b, Commute (g a) (g b)) (hi : ∀ a, g a * g a = g a) (l : List α) :
    (l.map g).prod * (l.map g).prod = (l.map g).prod :=
  absorb g _ l (prod_mul_mem g hc hi l)

theorem prod_eq (g : α → K) (hc : ∀ a b, Commute (g a) (g b)) (hi : ∀ a, g a * g a = g a) (τ : α → α)
    (l : List α) (h1 : ∀ a ∈ l, ∃ b ∈ l, g (τ b) = g a) (h2 : ∀ a ∈ l, ∃ b ∈ l, g b = g (τ a)) :
    (l.map (fun a => g (τ a))).prod = (l.map g).prod := by
  have e1 : (l.map g).prod * (l.map (fun a => g (τ a))).prod = (l.map g).prod :=
    absorb _ _ l fun a ha => by
      obtain ⟨b, hb, e⟩ := h2 a ha
      rw [← e]; exact prod_mul_mem g hc hi l b hb
  have e2 : (l.map (fun a => g (τ a))).prod * (l.map g).prod = (l.map (fun a => g (τ a))).prod :=
    absorb _ _ l fun a ha => by
      obtain ⟨b, hb, e⟩ := h1 a ha
      rw [← e]; exact prod_mul_mem (fun a => g (τ a)) (fun a b => hc _ _) (fun a => hi _) l b hb
  have hcm : Commute (l.map g).prod (l.map (fun a => g (τ a))).prod := comm_lists _ _ fun x hx y hy => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy; exact hc _ _
  rw [← e2, ← hcm.eq, e1]

theorem exists_idem_all {G : Type} [Monoid G] [Finite G] : ∃ N, 0 < N ∧ ∀ u : G, u ^ N * u ^ N = u ^ N := by
  classical
  have := Fintype.ofFinite G
  choose N hN0 hN using fun u : G => ArtinGaloisProofs.CochainHomotopyLifting.exists_idem u
  have hpos : 0 < ∏ u, N u := Finset.prod_pos fun u _ => hN0 u
  refine ⟨∏ u, N u, hpos, fun u => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ u)
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [hk, h, mul_zero] at hpos; omega
    · exact h
  rw [hk, ArtinGaloisProofs.CochainHomotopyLifting.idem_mul (hN u) k hk0, hN u]

end mon

theorem exists_list {α K : Type} [Finite K] (g : α → K) (τ : α ≃ α) :
    ∃ l : List α, (∀ a, ∃ b ∈ l, g b = g a) ∧ ∀ a, ∃ b ∈ l, g (τ b) = g a := by
  classical
  have : Fintype (Set.range g) := Fintype.ofFinite _
  choose pre hpre using fun v : Set.range g => (v.2 : ∃ a, g a = v)
  refine ⟨(Finset.univ : Finset (Set.range g)).toList.map pre ++
    (Finset.univ : Finset (Set.range g)).toList.map (fun v => τ.symm (pre v)),
    fun a => ⟨pre ⟨g a, a, rfl⟩, ?_, hpre _⟩, fun a => ⟨τ.symm (pre ⟨g a, a, rfl⟩), ?_, by simp [hpre]⟩⟩
  · exact List.mem_append_left _ (List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)

section lin
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

theorem mem_range_idem {p : Module.End R M} (hp : p * p = p) (x : M) : x ∈ LinearMap.range p ↔ p x = x :=
  ⟨fun ⟨y, hy⟩ => by rw [← hy, ← Module.End.mul_apply, hp], fun h => ⟨x, h⟩⟩

theorem fix_prod {α : Type} (f : α → Module.End R M) (x : M) :
    ∀ l : List α, (∀ a ∈ l, f a x = x) → (l.map f).prod x = x
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
      fix_prod f x l (fun b hb => h b (List.mem_cons_of_mem _ hb)), h a (by simp)]

theorem mem_range_prod {α : Type} (f : α → Module.End R M) (hc : ∀ a b, Commute (f a) (f b))
    (hi : ∀ a, f a * f a = f a) (l : List α) (x : M) :
    x ∈ LinearMap.range (l.map f).prod ↔ ∀ a ∈ l, x ∈ LinearMap.range (f a) := by
  have hr : ∀ a, x ∈ LinearMap.range (f a) ↔ f a x = x := fun a => mem_range_idem (hi a) x
  simp only [hr, mem_range_idem (prod_idem f hc hi l)]
  constructor
  · intro h a ha
    have hca : Commute (f a) (l.map f).prod := Commute.list_prod_right _ _ (fun y hy => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; exact hc a c)
    have e : f a * (l.map f).prod = (l.map f).prod := by rw [hca.eq, prod_mul_mem f hc hi l a ha]
    rw [← h, ← Module.End.mul_apply, e]
  · exact fix_prod f x l

theorem range_one_sub {p : Module.End R M} (hp : p * p = p) : LinearMap.range (1 - p) = LinearMap.ker p := by
  ext x
  rw [mem_range_idem (by rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]) x, LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, Module.End.one_apply]
  constructor
  · intro h; rw [sub_eq_self] at h; exact h
  · intro h; rw [h, sub_zero]

end lin
end ArtinGaloisProofs.CommutingIdempotentAlgebra
