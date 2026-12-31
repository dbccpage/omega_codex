import Gln.AnabelianGeometry.CoveringTowers.Profinite.Completion

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Surface

variable {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
  [TotallyDisconnectedSpace B] [IsProP p B]

omit [Fact p.Prime] in
theorem exists_topology_wreath (C : Type) [Group C] [Finite C] [TopologicalSpace C] [DiscreteTopology C]
    [IsProP p C] : ∃ (_ : TopologicalSpace (B ≀ᵣ C)) (_ : IsTopologicalGroup (B ≀ᵣ C))
      (_ : CompactSpace (B ≀ᵣ C)) (_ : TotallyDisconnectedSpace (B ≀ᵣ C)) (_ : IsProP p (B ≀ᵣ C)),
        (Continuous fun a : B ≀ᵣ C => a.left) ∧ Continuous fun a : B ≀ᵣ C => a.right := by
  let _ : TopologicalSpace (B ≀ᵣ C) := .induced (RegularWreathProduct.equivProd B C) inferInstance
  let e := (RegularWreathProduct.equivProd B C).toHomeomorphOfIsInducing ⟨rfl⟩
  have hl : Continuous fun a : B ≀ᵣ C => a.left := e.continuous.fst
  have hr : Continuous fun a : B ≀ᵣ C => a.right := e.continuous.snd
  have hev : Continuous fun z : (B ≀ᵣ C) × C => z.1.left z.2 :=
    continuous_prod_of_discrete_right.2 fun c => (continuous_apply c).comp hl
  have : IsTopologicalGroup (B ≀ᵣ C) :=
    { continuous_mul := continuous_induced_rng.2 <| (hl.fst'.mul (continuous_pi fun c =>
        hev.comp (continuous_snd.prodMk (hr.fst'.inv.mul_const c)))).prodMk (hr.fst'.mul hr.snd')
      continuous_inv := continuous_induced_rng.2 <| (continuous_pi fun c =>
        (hev.comp (continuous_id.prodMk (hr.mul_const c))).inv).prodMk hr.inv }
  have := e.symm.compactSpace
  have := e.symm.totallyDisconnectedSpace
  refine ⟨_, ‹_›, ‹_›, ‹_›, .of_ker p ⟨RegularWreathProduct.rightHom, hr⟩ ?_, hl, hr⟩
  exact .of_surjective p (H := C → B) ⟨.mk' (fun f => ⟨⟨f, 1⟩, rfl⟩) fun f f' =>
      Subtype.ext (show (⟨f * f', 1⟩ : B ≀ᵣ C) = ⟨f, 1⟩ * ⟨f', 1⟩ by ext <;> simp),
    (e.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩ fun a =>
      ⟨a.1.left, Subtype.ext (RegularWreathProduct.ext rfl (Eq.symm a.2))⟩

theorem exists_hom_derived_one {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {H : Subgroup E} (hH : IsClosed (H : Set E))
    (h : ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
      [TotallyDisconnectedSpace A] [IsProP p A] (a b : A), ∃ f : H →ₜ* A, (∃ x, f x = a) ∧ ∃ y, f y = b)
    (l : List B) : ∃ f : derived H 1 →ₜ* B, ∀ b ∈ l, ∃ x, f x = b := by
  let C := Multiplicative (ZMod (p ^ l.length))
  have : IsProP p C := .of_isPGroup (.of_card (n := l.length) (by simp [C]))
  obtain ⟨_, _, _, _, _, hl, hr⟩ := exists_topology_wreath (p := p) (B := B) C
  obtain ⟨f, ⟨x, hx⟩, y, hy⟩ := h (B ≀ᵣ C) ⟨fun c => (1 :: l).getD c.toAdd.val 1, 1⟩
    (RegularWreathProduct.inl (.ofAdd 1))
  let F : derived H 1 →ₜ* B ≀ᵣ C := f.comp (Profinite.restrict (.id E) fun _ h => derived_le hH 1 h)
  have hF (u) : (F u).right = 1 :=
    derived_one_le_ker (.comp ⟨RegularWreathProduct.rightHom, hr⟩ f) ⊤ ((mem_derived_top_iff hH).2 u.2)
  refine ⟨⟨.mk' (fun u => (F u).left 1) fun u v => by simp [hF],
    (continuous_apply 1).comp (hl.comp F.continuous)⟩, fun b hb => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  refine ⟨⟨_, commutator_mem_derived (y ^ (j + 1))⁻¹.2 x.2⟩, ?_⟩
  have hval : ((j : ZMod (p ^ l.length)) + 1).val = j + 1 := by
    rw [← Nat.cast_succ, ZMod.val_natCast_of_lt]
    exact (Nat.succ_le_of_lt hj).trans_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  have hpow : f (y ^ (j + 1)) = RegularWreathProduct.inl (.ofAdd ((j : ZMod (p ^ l.length)) + 1)) := by
    rw [map_pow, hy, ← map_pow, ← ofAdd_nsmul]
    simp
  change (f ((y ^ (j + 1))⁻¹ * x * (y ^ (j + 1))⁻¹⁻¹ * x⁻¹)).left 1 = _
  simp only [inv_inv, map_mul, map_inv, hpow, hx]
  simp [C, hval, hj, -ofAdd_add]

end Surface

namespace SurfaceGroup

variable {p g : ℕ} [Fact p.Prime]

theorem exists_hom_derived (hg : 2 ≤ g) (i : ℕ) {B : Type} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] [IsProP p B] (l : List B) :
    ∃ f : derived (⊤ : Subgroup (SurfaceGroup p g)) (i + 1) →ₜ* B, ∀ b ∈ l, ∃ x, f x = b := by
  induction i generalizing B with
  | zero =>
    refine Surface.exists_hom_derived_one (p := p) isClosed_univ (fun A _ _ _ _ _ _ a b => ?_) l
    exact ⟨(lift p (Sum.elim (fun i : Fin g => if i.1 = 0 then a else b) 1)
      (by simp [surfaceRelator])).comp (Profinite.subtypeMap ⊤),
      ⟨⟨gen p g (.inl ⟨0, by omega⟩), trivial⟩, lift_gen ..⟩, ⟨gen p g (.inl ⟨1, hg⟩), trivial⟩, lift_gen ..⟩
  | succ i ih =>
    exact Surface.exists_hom_derived_one (p := p) (isClosed_derived_top (i + 1))
      (fun A _ _ _ _ _ _ a b => (ih [a, b]).imp fun f hf => ⟨hf a (by simp), hf b (by simp)⟩) l

theorem exists_surjective_derived (hg : 2 ≤ g) {i n : ℕ} (hn : i = 0 → n ≤ 2 * g) :
    ∃ f : derived (⊤ : Subgroup (SurfaceGroup p g)) i →ₜ* Multiplicative (Fin n → ℤ_[p]),
      Function.Surjective f := by
  have := Profinite.compactSpace_of_isClosed (isClosed_derived_top (E := SurfaceGroup p g) i)
  let b (j : Fin n) : Multiplicative (Fin n → ℤ_[p]) := .ofAdd (Pi.single j 1)
  suffices h : ∃ f : derived (⊤ : Subgroup (SurfaceGroup p g)) i →ₜ* _, ∀ j, ∃ x, f x = b j from
    h.imp fun f hf => (topologicallyGenerates_single p (Fin n)).surjective f (Set.range_subset_iff.2 hf)
  obtain _ | i := i
  · obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin g ⊕ Fin g) :=
      Function.Embedding.nonempty_of_card_le (by simpa [two_mul] using hn rfl)
    exact ⟨(lift p (Function.extend e b 1) (surfaceRelator_eq_one _)).comp (Profinite.subtypeMap ⊤),
      fun j => ⟨⟨gen p g (e j), trivial⟩, (lift_gen ..).trans (e.injective.extend_apply ..)⟩⟩
  · exact (exists_hom_derived hg i (List.ofFn b)).imp fun f hf j => hf _ (by simp)

theorem exists_mem_derived_notMem (hg : 2 ≤ g) (i : ℕ) :
    ∃ x : SurfaceGroup p g, x ∈ derived ⊤ i ∧ x ∉ derived ⊤ (i + 1) := by
  obtain ⟨f, hf⟩ := exists_surjective_derived (p := p) hg (i := i) (n := 1) (by omega)
  obtain ⟨x, hx⟩ := hf.exists.1 (exists_ne 1)
  exact ⟨x, x.2, fun h => hx (derived_one_le_ker f ⊤ ((mem_derived_top_iff (isClosed_derived_top i)).2 h))⟩

end SurfaceGroup

end MainClauses.AnabelianReciprocity.Tower
