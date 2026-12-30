import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.CoprimeAction

namespace AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {p : ℕ} [Fact p.Prime]
  {n g : ℕ} {x : Fin n → F} {N : Subgroup F} {X : LevelGraphWithLegs N n}

omit [Fact p.Prime] in
theorem vertexAction_src_eq_src_dartAction (hX : X.IsAdmissibleLevelGraph p x g) {h : F} (hh : h ∈ SubgroupNormaliser N) (a : X.Dt) : X.av h (X.src a) = X.src (X.ad h a) := by
  unfold LevelGraphWithLegs.src
  rw [(hX.2.1 h hh _).2, (hX.2.1 h hh _).1]

theorem dart_le (hX : X.IsAdmissibleLevelGraph p x g) (H : Subgroup F) (hN : N ≤ H) (hH : H ≤ SubgroupNormaliser N) {y : F} {a : ℕ} (hy : y ∈ H)
    (hq : y ^ p ^ a ∈ N) (c : X.Dt) (hc : X.ad y c = c) :
    CommutatorWithElement (X.K (X.src c) ⊓ H) y ⊔ N ≤ CommutatorWithElement (X.K (X.tgt c) ⊓ H) y ⊔ N := by
  obtain ⟨hr, ha, -, -, -, hK, hD, -⟩ := hX
  refine commutatorWithElement_sup_le_of_coprime (p := p) N _ _ y a hq (hH hy) (le_inf (hK _).1 hN) (le_inf (hK _).1 hN) (inf_le_right.trans hH)
    (fun k hk => ?_) (coprime_relIndex_of_le N _ _ (le_inf (hK _).1 hN) inf_le_left (hK _).2.2.1)
  have hm : k * y * k⁻¹ * y⁻¹ ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hk.2 hy) (H.inv_mem hk.2)) (H.inv_mem hy)
  have h1 : X.ad k (X.rev c) = X.rev c := (hD (X.rev c)).1 k hk.1
  have h2 : X.ad k c = c := by
    have := (ha k (hH hk.2) (X.rev c)).1
    rwa [hr, h1, hr] at this
  have h3 : X.ad y (X.rev c) = X.rev c := by rw [(ha y (hH hy) c).1, hc]
  exact ⟨⟨(hD (X.rev c)).2 k (hH hk.2) y (hH hy) h1 h3, hm⟩, (hD c).2 k (hH hk.2) y (hH hy) h2 hc, hm⟩

theorem commutatorWithElement_src_eq_tgt (hX : X.IsAdmissibleLevelGraph p x g) (H : Subgroup F) (hN : N ≤ H) (hH : H ≤ SubgroupNormaliser N) {y : F} {a : ℕ} (hy : y ∈ H)
    (hq : y ^ p ^ a ∈ N) (c : X.Dt) (hc : X.ad y c = c) :
    CommutatorWithElement (X.K (X.src c) ⊓ H) y ⊔ N = CommutatorWithElement (X.K (X.tgt c) ⊓ H) y ⊔ N := by
  refine le_antisymm (dart_le hX H hN hH hy hq c hc) ?_
  have := dart_le hX H hN hH hy hq (X.rev c) (by rw [(hX.2.1 y (hH hy) c).1, hc])
  unfold LevelGraphWithLegs.src at this ⊢
  rwa [hX.1] at this

theorem exists_fixed_lift_along_dart (hX : X.IsAdmissibleLevelGraph p x g) (N1 H : Subgroup F) (hH : H ≤ SubgroupNormaliser N) (h1 : N1 ≤ H) (hH1 : H ≤ SubgroupNormaliser N1)
    (hN : N ≤ N1) (hc : Nat.Coprime p (N.relIndex N1)) {y : F} {a : ℕ} (hy : y ∈ H) (hq : y ^ p ^ a ∈ N)
    (d : X.Dt) (hd : ∃ m ∈ N1, X.ad y d = X.ad m d) (m : F) (hm : m ∈ N1)
    (hf : X.av y (X.av m (X.src d)) = X.av m (X.src d)) : ∃ m' ∈ N1,
      X.av y (X.av m' (X.tgt d)) = X.av m' (X.tgt d) ∧
      CommutatorWithElement (X.K (X.av m (X.src d)) ⊓ H) y ⊔ N = CommutatorWithElement (X.K (X.av m' (X.tgt d)) ⊓ H) y ⊔ N := by
  obtain ⟨m0, hm0, hd⟩ := hd
  have n1 : ∀ u ∈ N1, u ∈ SubgroupNormaliser N := fun u hu => hH (h1 hu)
  have hyc : ∀ u ∈ N1, y * u * y⁻¹ ∈ N1 := fun u hu => (Subgroup.mem_normalizer_iff.1 (hH1 hy) u).1 hu
  rw [vertexAction_src_eq_src_dartAction hX (n1 m hm)] at hf ⊢
  have hys : y ∈ X.VertexStabiliser (X.src (X.ad m d)) := ⟨hH hy, hf⟩
  have hm1 : y * m * y⁻¹ * m0 * m⁻¹ ∈ N1 := N1.mul_mem (N1.mul_mem (hyc m hm) hm0) (N1.inv_mem hm)
  have he : X.ad y (X.ad m d) = X.ad (y * m * y⁻¹ * m0 * m⁻¹) (X.ad m d) := by
    rw [← X.ad_mul _ (n1 _ hm1) _ (n1 m hm), inv_mul_cancel_right, X.ad_mul _ (n1 _ (hyc m hm)) _ (n1 _ hm0), ← hd,
      ← X.ad_mul _ (n1 _ (hyc m hm)) _ (hH hy), inv_mul_cancel_right, X.ad_mul _ (hH hy) _ (n1 m hm)]
  obtain ⟨m2, hm2, h2⟩ := exists_fixed_in_orbit_of_coprime_relIndex (p := p) N (X.VertexStabiliser (X.src (X.ad m d)) ⊓ N1) (SubgroupNormaliser N) X.ad y a (X.ad m d) X.ad_mul X.ad_N
    (fun u hu => n1 u hu.2) (hH hy)
    (fun u hu => ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hys hu.1) (Subgroup.inv_mem _ hys), hyc u hu.2⟩)
    (coprime_relIndex_of_le N _ N1 (le_inf (fun u hu => ⟨n1 u (hN hu), X.vertexAction_trivial u hu _⟩) hN) inf_le_right hc) hq
    ⟨_, ⟨⟨n1 _ hm1, by rw [vertexAction_src_eq_src_dartAction hX (n1 _ hm1), ← he, ← vertexAction_src_eq_src_dartAction hX (hH hy), hf]⟩, hm1⟩, he⟩
  have hmm : m2 * m ∈ N1 := N1.mul_mem hm2.2 hm
  have ht : X.av (m2 * m) (X.tgt d) = X.tgt (X.ad m2 (X.ad m d)) := by
    rw [(hX.2.1 _ (n1 _ hmm) d).2, X.ad_mul _ (n1 _ hm2.2) _ (n1 m hm)]
  have hs : X.src (X.ad m d) = X.src (X.ad m2 (X.ad m d)) := by
    rw [← vertexAction_src_eq_src_dartAction hX (n1 _ hm2.2)]
    exact hm2.1.2.symm
  refine ⟨m2 * m, hmm, ?_, ?_⟩
  · rw [ht, (hX.2.1 y (hH hy) _).2, h2]
  · rw [ht, hs]
    exact commutatorWithElement_src_eq_tgt hX H (hN.trans h1) hH hy hq _ h2

theorem fixedLifts_of_prime (p : ℕ) [Fact p.Prime] : Lift_Cut p := by
  intro F _ _ _ _ _ _ g n x N2 N1 H X y a hX h2 h1 hN hc hy hq
  have hyc : ∀ u ∈ (N1 : Subgroup F), y * u * y⁻¹ ∈ (N1 : Subgroup F) := fun u hu =>
    (Subgroup.mem_normalizer_iff.1 (h1.2 hy) u).1 hu
  refine ⟨fun v hv => exists_fixed_in_orbit_of_coprime_relIndex (p := p) (N2 : Subgroup F) N1 (SubgroupNormaliser (N2 : Subgroup F)) X.av y a v X.vertexActionMul X.vertexAction_trivial
    (h1.1.trans h2.2) (h2.2 hy) hyc hc hq hv, fun A v v' hA hch => ?_⟩
  let r : X.V → X.V → Prop := fun u u' : X.V => ∃ d : X.Dt, X.src d = u ∧ X.tgt d = u' ∧
    ∃ m ∈ (N1 : Subgroup F), X.ad y d = X.ad m d
  have hsy : ∀ u u' : X.V, r u u' → r u' u := by
    rintro _ _ ⟨d, rfl, rfl, m, hm, hd⟩
    refine ⟨X.rev d, by unfold LevelGraphWithLegs.src; rw [hX.1], rfl, m, hm, ?_⟩
    rw [(hX.2.1 y (h2.2 hy) d).1, (hX.2.1 m (h2.2 (h1.1 hm)) d).1, hd]
  have hmo : ∀ u u' : X.V, X.JoinedByStableDarts N1 A u u' → Relation.ReflTransGen r u u' := by
    intro u u' h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih =>
      obtain ⟨d, e1, e2, e3⟩ := e
      exact ih.tail ⟨d, e1, e2, e3 y hA⟩
  have hr : Relation.ReflTransGen r v v' := by
    rcases hch with h | h
    · exact hmo _ _ h
    · have h' := hmo _ _ h
      clear h
      induction h' with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ e ih => exact Relation.ReflTransGen.head (hsy _ _ e) ih
  clear hch
  intro m hm hf
  induction hr with
  | refl => exact ⟨m, hm, hf, rfl⟩
  | tail _ e ih =>
    obtain ⟨m1, hm1, hf1, e1⟩ := ih
    obtain ⟨d, rfl, rfl, hd⟩ := e
    obtain ⟨m', hm', hf', e'⟩ := exists_fixed_lift_along_dart hX (N1 : Subgroup F) H h2.2 h1.1 h1.2 hN hc hy hq d hd m1 hm1 hf1
    exact ⟨m', hm', hf', e1.trans e'⟩

end AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
