import Mathlib

noncomputable section

namespace PadicSections.G.FiberCardOrbitSum

theorem card_fib {A B : Type} [Finite A] (f : A → B) :
    ∑ᶠ b, Nat.card {a // f a = b} = Nat.card A := by
  classical
  haveI := Fintype.ofFinite A
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image f), Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_sum_card_image f]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro b hb
    obtain ⟨⟨a, ha⟩⟩ := (Nat.card_ne_zero.1 hb).1
    simpa using ⟨a, ha⟩

theorem orbit_sum {G X : Type} [Group G] (a : G → X → X) (hm : ∀ g h x, a (g * h) x = a g (a h x))
    (h1 : ∀ x, a 1 x = x) (H H' : Subgroup G) (hle : H' ≤ H) (hf : H'.relIndex H ≠ 0)
    (D : X → Subgroup G) (hD : ∀ t g, g ∈ D t ↔ g ∈ H ∧ a g t = t) (s : X) (c : ℕ) :
    ∑ᶠ (o : Quot fun s s' : X => ∃ g ∈ H', a g s = s') (_ : ∃ g ∈ H, a g s = o.out),
      H'.relIndex (D o.out) * c = H'.relIndex H * c := by
  classical
  have hE : Equivalence fun s s' : X => ∃ g ∈ H', a g s = s' :=
    ⟨fun x => ⟨1, H'.one_mem, h1 x⟩,
     fun ⟨g, hg, e⟩ => ⟨g⁻¹, H'.inv_mem hg, by rw [← e, ← hm, inv_mul_cancel, h1]⟩,
     fun ⟨g, hg, e⟩ ⟨g', hg', e'⟩ => ⟨g' * g, H'.mul_mem hg' hg, by rw [hm, e, e']⟩⟩
  have hq : ∀ (x : X) (o : Quot fun s s' : X => ∃ g ∈ H', a g s = s'), Quot.mk _ x = o →
      ∃ g ∈ H', a g x = o.out := fun x o h =>
    hE.eqvGen_iff.1 (Quot.eqvGen_exact (h.trans (Quot.out_eq o).symm))
  haveI : Finite (H ⧸ H'.subgroupOf H) := Nat.finite_of_card_ne_zero hf
  let φ : H ⧸ H'.subgroupOf H → Quot fun s s' : X => ∃ g ∈ H', a g s = s' :=
    Quotient.lift (fun g : H => Quot.mk _ (a (g : G)⁻¹ s)) fun g g' h => by
      have h' : (g : G)⁻¹ * g' ∈ H' := by
        simpa [Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.1 h
      exact (Quot.sound ⟨_, h', by rw [← hm]; congr 1; group⟩).symm
  have hφ : ∀ g : H, φ (g : H ⧸ H'.subgroupOf H) = Quot.mk _ (a (g : G)⁻¹ s) := fun _ => rfl
  have key := card_fib (fun x : (H ⧸ H'.subgroupOf H) × Fin c => φ x.1)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin c), Fintype.card_fin] at key
  refine Eq.trans (finsum_congr fun o => ?_) key
  have e0 : Nat.card {x : (H ⧸ H'.subgroupOf H) × Fin c // φ x.1 = o} = Nat.card {x // φ x = o} * c := by
    rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => φ x = o)), Nat.card_prod]
    simp
  rw [e0]
  by_cases ho : ∃ g ∈ H, a g s = o.out
  · rw [finsum_eq_if, if_pos ho]
    congr 1
    obtain ⟨g0, hg0, e⟩ := ho
    let u : D o.out → H := fun d => ⟨g0⁻¹ * d, H.mul_mem (H.inv_mem hg0) ((hD _ _).1 d.2).1⟩
    have hu : ∀ d, φ (u d : H ⧸ H'.subgroupOf H) = o := fun d => by
      rw [hφ]
      have : a ((u d : H) : G)⁻¹ s = o.out := by
        show a (g0⁻¹ * (d : G))⁻¹ s = _
        rw [mul_inv_rev, inv_inv, hm, e]
        exact ((hD _ _).1 ((D o.out).inv_mem d.2)).2
      rw [this, Quot.out_eq]
    have hr : ∀ d d' : D o.out, (u d : H ⧸ H'.subgroupOf H) = u d' ↔
        (d : D o.out ⧸ H'.subgroupOf (D o.out)) = d' := fun d d' => by
      rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      show (g0⁻¹ * (d : G))⁻¹ * (g0⁻¹ * d') ∈ H' ↔ (d : G)⁻¹ * d' ∈ H'
      rw [show (g0⁻¹ * (d : G))⁻¹ * (g0⁻¹ * d') = (d : G)⁻¹ * d' by group]
    refine Nat.card_eq_of_bijective
      (fun x : D o.out ⧸ H'.subgroupOf (D o.out) => (⟨u x.out, hu _⟩ : {x // φ x = o})) ⟨?_, ?_⟩
    · intro x y h
      have := (hr _ _).1 (congrArg Subtype.val h)
      simpa using this
    · rintro ⟨x, hx⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨h, hh, e'⟩ := hq _ _ ((hφ g).symm.trans hx)
      have hd : g0 * g * h⁻¹ ∈ D o.out := (hD _ _).2
        ⟨H.mul_mem (H.mul_mem hg0 g.2) (H.inv_mem (hle hh)), by
          refine Eq.trans ?_ e
          rw [← e', ← hm, ← hm]; congr 1; group⟩
      refine ⟨((⟨_, hd⟩ : D o.out) : D o.out ⧸ H'.subgroupOf (D o.out)), Subtype.ext ?_⟩
      refine ((hr _ ⟨_, hd⟩).2 (QuotientGroup.out_eq' _)).trans ?_
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      show (g0⁻¹ * (g0 * g * h⁻¹))⁻¹ * g ∈ H'
      rwa [show (g0⁻¹ * (g0 * g * h⁻¹))⁻¹ * g = h by group]
  · rw [finsum_eq_if, if_neg ho]
    haveI : IsEmpty {x // φ x = o} := ⟨fun ⟨x, hx⟩ => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨h, hh, e'⟩ := hq _ _ ((hφ g).symm.trans hx)
      exact ho ⟨h * (g : G)⁻¹, H.mul_mem (hle hh) (H.inv_mem g.2), by rw [hm, e']⟩⟩
    simp

end PadicSections.G.FiberCardOrbitSum
