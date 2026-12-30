import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CommonVertexKernel.VertexGroupsCommutativeQuotient

namespace AbsoluteGrothendieck.VertexKernelTriviality.CommonVertexKernel
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ}

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem commutatorWithElement_sup_eq {L U : Subgroup F} [U.FiniteIndex] (hU : U ≤ L) (hL : L ≤ SubgroupNormaliser U) {y : F}
    (hy : ∀ k ∈ L, y * k * y⁻¹ ∈ L) (hf : ∀ s ∈ L, y * s * y⁻¹ * s⁻¹ ∈ U → s ∈ U) : CommutatorWithElement L y ⊔ U = L := by
  refine le_antisymm (sup_le ((Subgroup.closure_le _).mpr ?_) hU) fun t ht => ?_
  · rintro _ ⟨k, hk, rfl⟩
    have := L.mul_mem hk (hy _ (L.inv_mem hk))
    simpa [mul_assoc] using this
  · obtain ⟨k, hk, h⟩ := commutator_map_surjective_mod hL hy hf ht
    have h2 : k * y * k⁻¹ * y⁻¹ ∈ CommutatorWithElement L y := Subgroup.subset_closure ⟨k, hk, rfl⟩
    have h3 := Subgroup.mul_mem _ (Subgroup.mem_sup_left (T := U) ((CommutatorWithElement L y).inv_mem h2)) (Subgroup.mem_sup_right h)
    convert h3 using 1
    group

theorem vertexKernel_vertexAction_inf_eq {U N1 N : Subgroup F} (X : LevelGraphWithLegs U n) {p g : ℕ} {x : Fin n → F} (hX : X.IsAdmissibleLevelGraph p x g)
    (h1 : N1 ≤ SubgroupNormaliser U) (hab : ∀ s ∈ N1, ∀ t ∈ N1, s * t * s⁻¹ * t⁻¹ ∈ U) {v : X.V} {m : F} (hm : m ∈ N1)
    (hmN : m ∈ N) (hv : X.K v ⊓ N ≤ N1) : X.K (X.av m v) ⊓ N = X.K v ⊓ N := by
  have hmi := N1.inv_mem hm
  apply le_antisymm
  · intro k hk
    refine Subgroup.mem_inf.mpr ⟨?_, hk.2⟩
    have h2 := (hX.2.2.2.2.2.1 (X.av m v)).2.2.2 _ (h1 hmi) k hk.1
    rw [vertexAction_inv_vertexAction X (h1 hm)] at h2
    have h3 := hv ⟨h2, N.mul_mem (N.mul_mem (N.inv_mem hmN) hk.2) (N.inv_mem (N.inv_mem hmN))⟩
    have h4 := (X.K v).mul_mem ((hX.2.2.2.2.2.1 v).1 (hab m hm _ h3)) h2
    convert h4 using 1
    group
  · intro k hk
    refine Subgroup.mem_inf.mpr ⟨?_, hk.2⟩
    have h2 := (hX.2.2.2.2.2.1 v).2.2.2 _ (h1 hm) k hk.1
    have h4 := (X.K _).mul_mem ((hX.2.2.2.2.2.1 (X.av m v)).1 (hab k (hv hk) m hm)) h2
    convert h4 using 1
    group
end

theorem commonVertexKernelTrivial_of_fixedLifts (p : ℕ) [Fact p.Prime] (hL : Lift_Cut p) : CommonVertexKernelTrivial p := by
  intro l _ F _ _ _ _ _ _ g n x S N A N1 N' M w v y hl hS hA h1 hA1 hP hC hF hZ hM hM' hvw hy hy1 descentField1
  obtain ⟨⟨hN', hN'1, b, hb⟩, hab, hf⟩ := hZ
  have := openSubgroup_finiteIndex N'
  obtain ⟨x0, hx, hx1, hxd, -⟩ := exists_mem_notMem_fixing_edges_and_legs p hS hA h1 hA1 hP hC hF hy hy1
  obtain ⟨a, ha⟩ := hP
  have hpa : ∀ k ∈ (N : Subgroup F), k ^ p ^ a ∈ (A : Subgroup F) := fun k hk => ha ▸ pow_relIndex_mem_of_le hA.1 hA.2 hk
  have h'1 : Nle N' N1 := ⟨hN'1, h1.1.trans hN'.2⟩
  have hA1' : Nle A N1 := ⟨hA1, h1.1.trans hA.2⟩
  have hcop : Nat.Coprime p l := (Nat.coprime_primes Fact.out Fact.out).mpr hl.symm
  have hz : x0 ^ l ^ b ∈ (N : Subgroup F) := Subgroup.pow_mem _ hx _
  have hz1 : x0 ^ l ^ b ∉ (N1 : Subgroup F) := fun h => hx1 (mem_of_pow_mem_of_coprime (hcop.pow a b) (hA1 (hpa x0 hx)) h)
  have hzp : (x0 ^ l ^ b) ^ p ^ a ∈ (N' : Subgroup F) := by
    rw [← pow_mul, mul_comm, pow_mul, ← hb]
    exact pow_relIndex_mem_of_le h'1.1 h'1.2 (hA1 (hpa x0 hx))
  have hzd : ∀ e : (S.X N1).Dt, (S.X N1).ad (x0 ^ l ^ b) e = e := fun e => (Subgroup.pow_mem _ (hxd e) _).2
  generalize x0 ^ l ^ b = z at hz hz1 hzp hzd
  have hzn : z ∈ SubgroupNormaliser (N' : Subgroup F) ⊓ SubgroupNormaliser (N1 : Subgroup F) := ⟨hN'.2 hz, h1.2 hz⟩
  obtain ⟨-, -, q3, q4, q5, -, q7, -⟩ := hS.2.1 N' N1 h'1
  have hle : ∀ (t : (S.X N').V) (u : (S.X N1).V), S.ov N' N1 t u → (S.X N').K t ⊓ N ≤ N1 := fun t u h k hk =>
    mem_of_mem_vertexKernel_of_pow_mem (S.X N1) (hS.1 N1) ((q5 t u h k ⟨hN'.2 hk.2, h1.2 hk.2⟩).mpr ⟨1, (N1 : Subgroup F).one_mem, by
      rw [one_mul]; exact hk.1⟩) (hA1 (hpa k hk.2))
  have horb : ∀ (t : (S.X N').V) (u : (S.X N1).V), S.ov N' N1 t u → ∀ m ∈ (N1 : Subgroup F),
      (S.X N').K ((S.X N').av m t) ⊓ N = (S.X N').K t ⊓ N := fun t u h m hm =>
    vertexKernel_vertexAction_inf_eq (S.X N') (hS.1 N') h'1.2 hab hm (h1.1 hm) (hle t u h)
  have hsame : ∀ (t t' : (S.X N').V) (u : (S.X N1).V), S.ov N' N1 t u → S.ov N' N1 t' u →
      (S.X N').K t ⊓ N = (S.X N').K t' ⊓ N := by
    intro t t' u h h'
    obtain ⟨m, hm, rfl⟩ := q4 t t' u h h'
    exact (horb t u h m hm).symm
  have hcm : ∀ (t : (S.X N').V) (u : (S.X N1).V), S.ov N' N1 t u → ∀ m ∈ (N1 : Subgroup F),
      (S.X N').av z ((S.X N').av m t) = (S.X N').av m t →
      CommutatorWithElement ((S.X N').K ((S.X N').av m t) ⊓ N) z ⊔ (N' : Subgroup F) = (S.X N').K t ⊓ N := by
    intro t u h m hm hfix
    have e := horb t u h m hm
    rw [← e]
    refine commutatorWithElement_sup_eq (le_inf ((hS.1 N').2.2.2.2.2.1 _).1 hN'.1) (inf_le_right.trans hN'.2) (fun k hk => ⟨?_, ?_⟩)
      fun s hs => hf z hz hz1 s (hle t u h (e ▸ hs))
    · have h2 := ((hS.1 N').2.2.2.2.2.1 _).2.2.2 z hzn.1 k hk.1
      rwa [hfix] at h2
    · exact conj_mem_of_mem_normaliser (Subgroup.le_normalizer hz) hk.2
  obtain ⟨L1, L2⟩ := hL F g n x N' N1 N (S.X N') z a (hS.1 N') hN' h1 hN'1 (hb ▸ hcop.pow_right b) hz hzp
  have hall : ∀ (u u' : (S.X N1).V) (t : (S.X N').V), S.ov N' N1 t u → ∀ t' : (S.X N').V, S.ov N' N1 t' u' →
      (S.X N').K t ⊓ N = (S.X N').K t' ⊓ N := by
    intro u u' t h
    have hc := (hS.1 N1).2.2.2.2.1 u u'
    induction hc with
    | refl => exact fun t' h' => hsame t t' u h h'
    | tail _ hs ih =>
      obtain ⟨e, rfl, rfl, -⟩ := hs
      intro t' h'
      obtain ⟨-, s, s', o, o', ch⟩ := q7 e
      have h2 := q3 z hzn s _ o
      rw [vertexAction_src _ (hS.1 N1) hzn.2, hzd] at h2
      obtain ⟨m, hm, em⟩ := q4 s _ _ o h2
      obtain ⟨m1, hm1, e1⟩ := L1 s ⟨m, hm, em.symm⟩
      obtain ⟨m2, hm2, e2, e3⟩ := L2 _ s s' ⟨hzn, hzd e⟩ (Or.inl ch) m1 hm1 e1
      rw [hcm s _ o m1 hm1 e1, hcm s' _ o' m2 hm2 e2] at e3
      exact (ih s o).trans (e3.trans (hsame s' t' _ o' h'))
  obtain ⟨hMN, hMA, -⟩ := hM
  obtain ⟨u0, hu0⟩ := ((hS.2.1 A N1 hA1').2.2.2.2.2.1 fun t _ _ k hk hk1 =>
    mem_of_mem_vertexKernel_of_pow_mem (S.X A) (hS.1 A) hk (hpa k (h1.1 hk1))).1 w
  have hM1 : Nle M N1 := ⟨fun k hk => hA1 (hMA hk), h1.1.trans hMN.2⟩
  have hMM : Nle M N' := ⟨hM', hN'.1.trans hMN.2⟩
  obtain ⟨v0, o1, o2⟩ := (hS.2.2.1 M N' N1 hMM h'1 hM1 v u0).mp
    ((hS.2.2.1 M A N1 ⟨hMA, hA.1.trans hMN.2⟩ hA1' hM1 v u0).mpr ⟨w, hvw, hu0⟩)
  intro v' u o k hk hkN
  have hk0 : k ∈ (S.X N').K v0 ⊓ N := hall u u0 v' o v0 o2 ▸ (⟨hk, hkN⟩ : k ∈ (S.X N').K v' ⊓ N)
  obtain ⟨m, hm, hmk⟩ := ((hS.2.1 M N' hMM).2.2.2.2.1 v v0 o1 k ⟨hMN.2 hkN, hN'.2 hkN⟩).mp hk0.1
  have h3 := hM' (descentField1.2 _ hmk ((N : Subgroup F).mul_mem (hN'.1 hm) hkN))
  have h4 := hf y hy hy1 (m * k) ((N1 : Subgroup F).mul_mem (hN'1 hm) (hle v0 u0 o2 hk0)) (by
    have := (N' : Subgroup F).inv_mem h3
    show _ ∈ (N' : Subgroup F)
    convert this using 1
    group)
  exact ((N' : Subgroup F).mul_mem_cancel_left hm).mp h4

end AbsoluteGrothendieck.VertexKernelTriviality.CommonVertexKernel
