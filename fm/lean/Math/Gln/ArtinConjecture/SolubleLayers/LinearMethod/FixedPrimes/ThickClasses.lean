import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KolyvaginClassDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.CommutatorPolarisation
namespace ArtinSoluble.L.Fix
open Lines Matrix
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S₀ S : Set (Place p)}

theorem exists_thick {σ : Type} [Finite σ] (h₀ : IsLevel K S₀) (hS : IsLevel K S) {γ : 𝔾 p} (hγ : γ ∈ K) (he : eps p γ = 1)
    (P : σ → Marked p → Prop) (hP : ∀ q, Like K S₀ S γ q → ∃ c, P c q) :
    ∃ c, Thick K (ramKer K S₀) {q | Like K S₀ S γ q ∧ P c q} := by
  classical
  have := Fintype.ofFinite σ
  by_contra! no
  have key : ∀ s : Finset σ, ∃ T, IsLevel K.toSubgroup T ∧ S₀ ∪ S ⊆ T ∧ ∃ O, IsOpen O ∧ (∃ x ∈ ⁅ramKer K S₀, K.toSubgroup⁆, x * γ ∈ O) ∧
      ∀ q, Like K S₀ S γ q → q.w ∉ T → q.φ ∈ O → ∀ c ∈ s, ¬ P c q := by
    refine Finset.induction ⟨_, h₀.union hS.toIsPrimeSet, le_rfl, _, isOpen_univ, ⟨1, one_mem _, trivial⟩, by simp⟩ ?_
    rintro c s - ⟨T, hT, le, O, o, ⟨x, hx, m⟩, H⟩
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (· * (x * γ)) ⁻¹' O) (o.preimage (by fun_prop)) (by simpa)
    have := no c
    simp only [Thick, acc, not_exists, Set.mem_setOf, not_forall] at this
    obtain ⟨y, hy, yU, T', hT', n⟩ := this (x * γ) U.toOpenSubgroup
    exact ⟨_, hT.union hT', le.trans Set.subset_union_left, O \ closure (Marked.φ '' {q | (Like K S₀ S γ q ∧ P c q) ∧ q.w ∉ T'}),
      o.sdiff isClosed_closure, ⟨_, mul_mem hy hx, by rw [mul_assoc]; exact ⟨hU yU, n⟩⟩, fun q l a b =>
      (Finset.forall_mem_insert ..).2 ⟨fun h => b.2 (subset_closure ⟨q, ⟨⟨l, h⟩, mt .inr a⟩, rfl⟩), H q l (mt .inl a) b.1⟩⟩
  obtain ⟨T, hT, le, O, o, ⟨x, hx, m⟩, H⟩ := key .univ
  obtain ⟨⟨xr, (xe : eps p x = 1)⟩, x, (xc : toCl _ S x = 1), (rfl : x.1 = _)⟩ := (Subgroup.commutator_le (H₃ := ramKer K S₀ ⊓ (eps p).toMonoidHom.ker ⊓
    (toCl K.toSubgroup S).toMonoidHom.ker.map K.toSubgroup.subtype)).2 (fun a (ha : a ∈ ramKer K S₀) b (hb : b ∈ K.toSubgroup) => by
      rw [commutatorElement_def]
      have aK := ramKer_le K S₀ ha
      exact ⟨⟨by simpa [mul_assoc] using mul_mem ha (conj_mem_ramKer hb (inv_mem ha)), by simp⟩,
        ⟨a, aK⟩ * ⟨b, hb⟩ * ⟨a, aK⟩⁻¹ * ⟨b, hb⟩⁻¹, MonoidHom.mem_ker.2 (by simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]), rfl⟩) hx
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (x * γ * ·) ⁻¹' O) (o.preimage (by fun_prop)) (by simpa)
  have mK := K.toSubgroup.mul_mem x.2 hγ
  obtain ⟨q, hq, hD, -, new, r, e, -, hM⟩ := chebotarev hT.toIsPrimeSet mK (Set.countable_singleton U.toOpenSubgroup)
  have nq : q.w ∉ T := by simpa using new 1
  have l : Like K S₀ S γ q := by
    refine ⟨⟨hq, (hq.isFrob.isDeep_iff hq.moving.not_mem_pPlaces).2 (by simp [e, he, xe])⟩, hD, mt (le ·) nq, ?_, ?_⟩
    · simpa [mul_assoc] using mul_mem (conj_mem_ramKer (K.toSubgroup.inv_mem hγ) xr) (ramKer_mono le_rfl (Set.subset_union_left.trans le) r)
    · rw [← mul_inv_cancel_left (x * γ) q.φ, cl_mul mK (ramKer_le _ _ r),
        cl_eq_one_of_mem_ramKer (ramKer_mono le_rfl (Set.subset_union_right.trans le) r), cl_mul x.2 hγ, cl_coe, xc, one_mul, mul_one]
  exact (hP q l).elim fun c => H q l nq (by simpa [mul_assoc] using hU (hM _ rfl).2) c (Finset.mem_univ c)

set_option maxHeartbeats 800000 in
open CommutatorPolarisation in
theorem exists_rigid {A k ν : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν]
    {E : ImagQuad p} (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) {W : MatRep K.toSubgroup ν k} (hW : W.IsRep A S)
    (hspan : Submodule.span k (Set.range W) = ⊤) {N : Subgroup (𝔾 p)} {g₀ : K.toSubgroup} (hN : (g₀ : 𝔾 p) ∈ N)
    (he : eps p g₀ = 1) {c : k} (hc : W g₀ = c • 1) (hinf : ∀ n : ℕ, 0 < n → c ^ n ≠ 1)
    {M : Matrix ν ν k} {ℓ : ν → k} (hℓ : IsLineMat 1 M ℓ 0 0) {𝒞 : Set (Marked p)} (ht : Thick K N 𝒞)
    (h𝒞 : ∀ q ∈ 𝒞, q.IsDeep K ∧ q.w.I ≤ K ∧ W (inK K q.φ) = M) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), 0 < n ∧ (∀ i, Q i ∈ 𝒞) ∧ IsNew K S Q ∧ Rigid A W S Q fun _ => ℓ := by
  obtain ⟨e, le, Me⟩ := hℓ.exists_fixed
  have l0 : ℓ ≠ 0 := by rintro rfl; simp at le
  have e0 : e ≠ 0 := by rintro rfl; simp at le
  have : Nonempty ν := (Function.ne_iff.1 l0).nonempty
  have c0 : c ≠ 0 := left_ne_zero_of_smul (hc ▸ ((Group.isUnit g₀).map W).ne_zero)
  have c1 : c ≠ 1 := by simpa using hinf 1 one_pos
  have hc' : W.tate A g₀ = c⁻¹ • 1 := by
    have : W g₀⁻¹ = c⁻¹ • 1 := (eq_inv_smul_iff₀ c0).2 (by simpa [hc] using (map_mul W g₀ g₀⁻¹).symm)
    simp [MatRep.tate_apply, this, epsChar_eq_one he]
  have d := fun q h => (h𝒞 q h).1
  have : FiniteDimensional k (NormalisedCocycles S A W g₀) := Bundle.finiteDim hK hS hW inf_le_left
  have : FiniteDimensional k (NormalisedCocycles S A (W.tate A) g₀) := Bundle.finiteDim hK hS (hW.tate hS.pPlaces_subset) inf_le_left
  obtain ⟨r, ⟨b⟩⟩ : ∃ r, Nonempty (Module.Basis (Fin r) k (NormalisedCocycles S A (W.tate A) g₀)) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  have irr : ∀ b : NormalisedCocycles S A (W.tate A) g₀, (∀ g, e ⬝ᵥ b.1 g = 0) → b = 0 := fun b h => Subtype.ext <| funext fun y =>
    (of_span hspan (x := b.1 y) fun g => by
      rw [dotProduct_mulVec, dotProduct_comm]
      have := h (g⁻¹ * y)
      rw [CommutatorPolarisation.mul b.2.1] at this; simpa [h, MatRep.tate_apply, smul_mulVec, mulVec_transpose] using this).resolve_right e0
  obtain ⟨n, Q, m, new, sel⟩ := select (k := k) (V := (Fin r → NormalisedCocycles S A W g₀) × NormalisedCocycles S A (W.tate A) g₀ × k) hS (fun q =>
    { carrier := {v | ∑ j, (ℓ ⬝ᵥ (v.1 j).1 (inK K q.φ)) * (e ⬝ᵥ (b j).1 (inK K q.φ)) = 0 ∧ e ⬝ᵥ v.2.1.1 (inK K q.φ) = 0 ∧ v.2.2 = 0}
      zero_mem' := by simp
      add_mem' := fun x y => by simp [add_mul, Finset.sum_add_distrib, x.1, x.2, y.1, y.2]
      smul_mem' := fun _ _ x => by simp [mul_assoc, ← Finset.mul_sum, x.1, x.2] }) d <| by
    rintro T hT ⟨a, β, u⟩ h
    refine Prod.ext (funext fun j => Subtype.ext (funext fun y => ?_)) (Prod.ext (irr β fun g => ?_) ?_)
    · have z : ∀ g, ℓ ⬝ᵥ (a j).1 g = 0 := fun g => Fintype.linearIndependent_iff.1 b.linearIndependent (fun j => ℓ ⬝ᵥ (a j).1 g) (irr _ fun g' => by
        simpa [dotProduct_sum] using polarise ht hN d hT c0 hinf hc hc' a b (fun q x y => (h q x y).1) g g') j
      refine (of_span hspan (y := (a j).1 y) fun g => ?_).resolve_left l0
      have := z (g * y)
      rwa [CommutatorPolarisation.mul (a j).2.1, dotProduct_add, z, zero_add] at this
    · obtain ⟨n, n0, Y, ⟨y, hy⟩, F, st⟩ := vanish ht hN d hT (CommutatorPolarisation.cont β.2.1 e) fun q x y => (h q x y).2.1
      simpa [apply_cm hc', F y hy, sub_eq_zero, hinf n n0] using F _ (st 1 g y hy)
    · obtain ⟨_, -, Y, ⟨y, hy⟩, F, -⟩ := vanish (A := A) ht hN d hT (.const u) fun q x y => (h q x y).2.2
      exact F y hy
  have eM := fun i => (h𝒞 _ (m i)).2.2
  have hL : W.Lined A E S (S \ E.P) Q fun _ => ℓ := ⟨hp, .xi hK hS, hW, new, fun i => by rwa [eM]⟩
  have fix : ∀ i, ℓ ⬝ᵥ e = 1 ∧ W (inK K (Q i).φ) *ᵥ e = e := fun i => ⟨le, by rwa [eM]⟩
  have hL' := Bundle.lined_tate hL fix
  have cb : ∀ i x, e ⬝ᵥ cobd (W.tate A).lin x (inK K (Q i).φ) = 0 := fun i x => by
    rw [cobd_eq, dotProduct_sub, dotProduct_mulVec, Bundle.ℓ_φ hL', sub_self]
  refine ⟨n, Q, Nat.pos_of_ne_zero ?_, m, new, fun h hh => ?_, fun κ ko f i => ?_⟩
  · rintro rfl; simpa using sel (0, 0, 1) (·.elim0)
  · have z := congrFun ((Bundle.trivialOn_primes_iff hL' hh.1).1 hh.2)
    obtain ⟨β, x, rfl⟩ := exists_eq_add_coboundary_of_mem_cocycles (hW.tate hS.pPlaces_subset) hc' (by simpa) (Bundle.mem_cocycles_of_s hL' hh.1 fun i => z (.inl i))
    obtain rfl : β = 0 := congrArg (·.2.1) (sel (0, β, 0) fun i => ⟨by simp, by simpa [sf, dotProduct_mulVec, Bundle.ℓ_φ hL' i] using z (.inr i), rfl⟩)
    simp
  choose α x eκ using fun i => exists_eq_add_coboundary_of_mem_cocycles hW hc c1 (Bundle.mem_cocycles_of_s hL (ko.mem i) fun j => (ko.s i j).trans (ite_self 0))
  obtain ⟨t, t0, pt⟩ := exists_strict hL (fun i => (h𝒞 _ (m i)).2.1) fix
  obtain ⟨a, ha⟩ := CommutatorPolarisation.factor (fun i j => e ⬝ᵥ (b j).1 (inK K (Q i).φ)) (fun i => t i • α i) fun v hv => by
    obtain ⟨z, hz, s⟩ := pt v fun h hh => by
      obtain ⟨β, x, rfl⟩ := exists_eq_add_coboundary_of_mem_cocycles (hW.tate hS.pPlaces_subset) hc' (by simpa) hh
      obtain ⟨u, rfl⟩ := b.equivFun.symm.surjective β
      simp only [Pi.add_apply, dotProduct_add, cb, add_zero, b.equivFun_symm_apply, Submodule.coe_sum, Finset.sum_apply, dotProduct_sum, Finset.mul_sum]
      rw [Finset.sum_comm]; simp [mul_left_comm (v _) (u _), ← Finset.mul_sum, hv]
    have := ko.strict z hz
    simp only [zero_smul, zero_sub, neg_mem_iff, s, eκ, smul_add, Finset.sum_add_distrib, ← map_smul, ← map_sum, ← Submodule.coe_smul, ← Submodule.coe_sum] at this
    obtain ⟨y, hy⟩ := (Submodule.add_mem_iff_left _ (LinearMap.mem_range_self _ _)).1 this
    have : W g₀ *ᵥ y - y = 0 := (congrFun hy g₀).trans (∑ i, (v i * t i) • α i).2.2
    obtain rfl : y = 0 := (smul_eq_zero_iff_right (sub_ne_zero.2 c1)).1 (by simpa [hc, smul_mulVec, sub_smul] using this)
    simp only [smul_smul]; exact Subtype.ext (hy.symm.trans (map_zero _))
  obtain rfl : a = 0 := congrArg (·.1) (sel (a, 0, 0) fun i => ⟨by
    have : ℓ ⬝ᵥ (α i).1 (inK K (Q i).φ) = 0 := by simpa [sf, eκ, cobd_eq, dotProduct_mulVec, Bundle.ℓ_φ hL i] using f i
    simpa [this, dotProduct_sum, mul_comm] using congrArg (fun a : NormalisedCocycles S A W g₀ => ℓ ⬝ᵥ a.1 (inK K (Q i).φ)) (ha i).symm, by simp⟩)
  simp [eκ, show α i = 0 by simpa [t0] using ha i]

end ArtinSoluble.L.Fix
