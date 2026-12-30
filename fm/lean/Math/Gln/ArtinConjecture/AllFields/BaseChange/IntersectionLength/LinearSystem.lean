import Mathlib
noncomputable section
namespace ArtinAllFields.BaseChange₃
open IsLocalRing MvPolynomial

namespace CutAux
variable {A K U E ι : Type} [CommRing A] [CommRing K] [IsDomain K] [Fintype U] [Fintype ι]

theorem card_le_height (φ : A →+* MvPolynomial ι K) (h : ∀ k, ∃ L c, c ≠ 0 ∧ φ L = C c * X k) :
    Fintype.card ι ≤ (RingHom.ker (constantCoeff.comp φ)).height := by
  classical
  let ψ (s : Finset ι) : MvPolynomial ι K →+* MvPolynomial ι K := eval₂Hom C fun k => if k ∈ s then 0 else X k
  have (s : Finset ι) : (RingHom.ker ((ψ s).comp φ)).IsPrime := RingHom.ker_isPrime _
  have key (s : Finset ι) : s.card ≤ (RingHom.ker ((ψ s).comp φ)).height := by
    induction s using Finset.induction with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.card_insert_of_notMem hk, Nat.cast_succ]
      refine (add_le_add ih le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime (SetLike.lt_iff_le_and_exists.2 ⟨fun x hx => ?_, ?_⟩))
      · have e : (ψ (insert k s)).comp (ψ s) = ψ (insert k s) :=
          ringHom_ext (by simp [ψ]) fun i => by by_cases hi : i ∈ s <;> simp [ψ, hi]
        rw [← e, RingHom.comp_assoc, RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]
      · obtain ⟨L, c, hc, e⟩ := h k
        exact ⟨L, by simp [e, ψ], by simp [e, ψ, hk, hc]⟩
  refine (key Finset.univ).trans (Ideal.height_mono fun x hx => ?_)
  have e : constantCoeff.comp (ψ Finset.univ) = constantCoeff := ringHom_ext (by simp [ψ]) (by simp [ψ])
  rw [← e, RingHom.comp_assoc, RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]

def aff (a : A) (b : U → A) : MvPolynomial U A := C a + ∑ u, C (b u) * X u

theorem card_le_height_aff (P : Ideal (MvPolynomial U A)) [P.IsPrime] (hP : ∀ a, C a ∈ P → a = 0) (a : ι → A) (b v : ι → U → A)
    (h : ∀ k, aff (a k) (b k) ∈ P) (hv : ∀ k l, ∑ u, b k u * v l u = 0 ↔ l ≠ k) : Fintype.card ι ≤ P.height := by
  obtain ⟨K, _, _, q, rfl⟩ : ∃ (K : Type) (_ : CommRing K) (_ : IsDomain K) (q : MvPolynomial U A →+* K), RingHom.ker q = P :=
    ⟨_, _, inferInstance, Ideal.Quotient.mk P, Ideal.mk_ker⟩
  obtain ⟨φ, hC, hX⟩ : ∃ φ : MvPolynomial U A →+* MvPolynomial ι K, (∀ a, φ (C a) = C (q (C a))) ∧
      ∀ u, φ (X u) = C (q (X u)) + ∑ l, C (q (C (v l u))) * X l := ⟨eval₂Hom (C.comp (q.comp C)) _, eval₂Hom_C _ _, eval₂Hom_X' _ _⟩
  have e : constantCoeff.comp φ = q := ringHom_ext (by simp [hC]) (by simp [hX])
  rw [← e]
  refine card_le_height φ fun k => ⟨aff (a k) (b k), q (C (∑ u, b k u * v k u)), fun h0 => (hv k k).1 (hP _ h0) rfl, ?_⟩
  have : φ (aff (a k) (b k)) = C (q (aff (a k) (b k))) + ∑ l, C (q (C (∑ u, b k u * v l u))) * X l := by
    simp only [aff, map_add, map_sum, map_mul, hC, hX, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, add_assoc]
    rw [Finset.sum_comm]
  rw [this, RingHom.mem_ker.1 (h k), map_zero, zero_add]
  exact Fintype.sum_eq_single k fun l hl => by rw [(hv k l).2 hl]; simp

theorem map_C_eq_ker [IsLocalRing A] : (maximalIdeal A).map (C : A →+* MvPolynomial U A) = RingHom.ker (map (residue A)) := by
  rw [ker_map, ker_residue]

theorem eq_of_dim_le [IsLocalRing A] [IsNoetherianRing A] (P : Ideal (MvPolynomial U A)) [P.IsPrime]
    (hP : P ≤ (maximalIdeal A).map C) (h : ringKrullDim A ≤ P.height) : P = (maximalIdeal A).map C := by
  have : ((maximalIdeal A).map (C : A →+* MvPolynomial U A)).IsPrime := by rw [map_C_eq_ker]; exact RingHom.ker_isPrime _
  have : ((maximalIdeal A).map (C : A →+* MvPolynomial U A)).LiesOver (maximalIdeal A) :=
    ⟨Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' Ideal.le_comap_map⟩
  have e : ((maximalIdeal A).map (C : A →+* MvPolynomial U A)).height = (maximalIdeal A).height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) ((maximalIdeal A).map (C : A →+* MvPolynomial U A)),
      algebraMap_eq, Ideal.map_quotient_self, Ideal.height_bot, add_zero]
  rw [← maximalIdeal_height_eq_ringKrullDim, ← e, WithBot.coe_le_coe] at h
  by_contra hne
  exact (Ideal.height_strict_mono_of_isPrime (hP.lt_of_ne hne)).not_ge h

theorem exists_section [IsLocalRing A] [IsNoetherianRing A] (κ : Type) [Field κ] [Infinite κ] [Algebra κ A]
    (𝔞 : Ideal (MvPolynomial U A)) (h : ∀ P : Ideal _, P.IsPrime → 𝔞 ≤ P → P ≤ (maximalIdeal A).map C → ∀ a ∈ maximalIdeal A, C a ∈ P) :
    ∃ x : U → κ, maximalIdeal A ≤ (𝔞.map (eval fun u => algebraMap κ A (x u))).radical := by
  classical
  have hp : ((maximalIdeal A).map (C : A →+* MvPolynomial U A)).IsPrime := by rw [map_C_eq_ker]; exact RingHom.ker_isPrime _
  let s := (𝔞.finite_minimalPrimes_of_isNoetherianRing).toFinset.filter fun Q => ¬ Q ≤ (maximalIdeal A).map C
  obtain ⟨c, hc, hc'⟩ : ∃ c ∈ s.inf id, c ∉ (maximalIdeal A).map C := SetLike.not_le_iff_exists.1 fun h => by
    obtain ⟨Q, hQ, h⟩ := hp.inf_le'.1 h
    exact (Finset.mem_filter.1 hQ).2 h
  obtain ⟨x, hx⟩ : ∃ x : U → κ, eval (fun u => algebraMap κ A (x u)) c ∉ maximalIdeal A := by
    contrapose! hc'
    rw [map_C_eq_ker, RingHom.mem_ker]
    refine funext_set (fun _ => Set.range ((residue A).comp (algebraMap κ A)))
      (fun _ => Set.infinite_range_of_injective (RingHom.injective _)) fun y hy => ?_
    choose x hx using fun u => hy u trivial
    rw [map_zero, ← (residue_eq_zero_iff _).2 (hc' x), ← _root_.funext hx, eval_map, eval₂_comp]
    rfl
  refine ⟨x, ?_⟩
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hP, hP'⟩ a ha => ?_
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (Ideal.map_le_iff_le_comap.1 hP)
  by_cases hm : Q ≤ (maximalIdeal A).map C
  · simpa using hQP (h Q hQ.1.1 hQ.1.2 hm a ha)
  · exact (hx (le_maximalIdeal hP'.ne_top (hQP (Finset.inf_le (f := id) (s := s) (by simp [s, hQ, hm]) hc)))).elim

theorem exists_general [IsLocalRing A] [IsNoetherianRing A] (κ : Type) [Field κ] [Infinite κ] [Algebra κ A] (I : Ideal A)
    (a : E → A) (b : E → U → A)
    (h : ∀ 𝔭 : Ideal A, 𝔭.IsPrime → I ≤ 𝔭 → ∃ (ι : Type) (_ : Finite ι) (e : ι → E) (v : ι → U → A ⧸ 𝔭),
      ringKrullDim (A ⧸ 𝔭) ≤ Nat.card ι ∧ ∀ k l, ∑ u, Ideal.Quotient.mk 𝔭 (b (e k) u) * v l u = 0 ↔ l ≠ k) :
    ∃ x : U → κ, maximalIdeal A ≤ (I ⊔ Ideal.span (Set.range fun e => a e + ∑ u, b e u * algebraMap κ A (x u))).radical := by
  refine (exists_section κ (I.map C ⊔ Ideal.span (Set.range fun e => aff (a e) (b e))) fun P hP hle hm y hy => ?_).imp
    fun x hx => hx.trans (Ideal.radical_mono ?_)
  · obtain ⟨h1, h2⟩ := sup_le_iff.1 hle
    obtain ⟨𝔭, _, h𝔭⟩ : ∃ 𝔭 : Ideal A, 𝔭.IsPrime ∧ 𝔭 = P.comap C := ⟨P.comap C, inferInstance, rfl⟩
    obtain ⟨ι, _, e, v, hd, hv⟩ := h 𝔭 ‹_› (h𝔭 ▸ Ideal.map_le_iff_le_comap.1 h1)
    have := Fintype.ofFinite ι
    have : IsLocalRing (A ⧸ 𝔭) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
    let π : MvPolynomial U A →+* MvPolynomial U (A ⧸ 𝔭) := map (Ideal.Quotient.mk 𝔭)
    have hπ : Function.Surjective π := map_surjective _ Ideal.Quotient.mk_surjective
    have hk : RingHom.ker π ≤ P := by rw [ker_map, Ideal.mk_ker, h𝔭]; exact Ideal.map_comap_le
    have := Ideal.map_isPrime_of_surjective hπ hk
    have hC (y : A) (hy : C (Ideal.Quotient.mk 𝔭 y) ∈ P.map π) : C y ∈ P :=
      ((Ideal.comap_map_of_surjective π hπ P).le.trans (sup_le le_rfl hk)) (by simpa [π] using hy)
    have hh := card_le_height_aff (P.map π)
      (Ideal.Quotient.mk_surjective.forall.2 fun y hy => Ideal.Quotient.eq_zero_iff_mem.2 (h𝔭.ge (hC y hy)))
      (fun k => Ideal.Quotient.mk 𝔭 (a (e k))) (fun k u => Ideal.Quotient.mk 𝔭 (b (e k) u)) v
      (fun k => by simpa [π, aff] using Ideal.mem_map_of_mem π (h2 (Ideal.subset_span ⟨e k, rfl⟩))) hv
    refine hC y ((eq_of_dim_le (P.map π) ?_ (hd.trans ?_)).ge (Ideal.mem_map_of_mem _ (map_nonunit _ y hy)))
    · refine Ideal.map_le_iff_le_comap.2 (hm.trans (Ideal.map_le_iff_le_comap.2 fun z hz => ?_))
      simpa [π] using Ideal.mem_map_of_mem (C (σ := U)) (map_nonunit (Ideal.Quotient.mk 𝔭) z hz)
    · rw [Nat.card_eq_fintype_card]; exact_mod_cast hh
  · refine Ideal.map_le_iff_le_comap.2 (sup_le (Ideal.map_le_iff_le_comap.2 fun z hz => ?_) (Ideal.span_le.2 ?_))
    · exact Ideal.mem_sup_left (by simpa using hz)
    · rintro _ ⟨e, rfl⟩
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨e, by simp [aff]⟩)

def mono {G σ : Type} [Fintype G] (M : ℕ) (x : σ → A) (u : σ × (G → Option σ)) : A := x u.1 ^ M * ∏ g, (u.2 g).elim 1 x

theorem map_mono {G σ B F : Type} [CommRing B] [FunLike F A B] [RingHomClass F A B] (f : F) [Fintype G] (M : ℕ) (x : σ → A)
    (u : σ × (G → Option σ)) : f (mono M x u) = mono M (fun i => f (x i)) u := by
  simp only [mono, map_mul, map_pow, map_prod]
  congr 2 with g
  cases u.2 g <;> simp

theorem exists_interp {G σ : Type} [Fintype G] [DecidableEq G] [Fintype σ] (M : ℕ) (t : G → σ → K) (x : σ → K) (hx : x ≠ 0) :
    ∃ v : σ × (G → Option σ) → K, ∀ g, ∑ u, mono M (t g) u * v u = 0 ↔ x ≠ t g := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have (g : G) : ∃ c : Option σ → K, ∑ o, o.elim 1 x * c o ≠ 0 ∧ (x ≠ t g → ∑ o, o.elim 1 (t g) * c o = 0) := by
    by_cases h : x = t g
    · exact ⟨fun o => o.elim 1 0, by simp, fun h' => (h' h).elim⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact ⟨fun o => o.elim (-t g j) fun k => if k = j then 1 else 0, by simpa [neg_add_eq_zero] using hj.symm, fun _ => by simp⟩
  choose c h1 h2 using this
  refine ⟨fun u => if u.1 = i then ∏ g, c g (u.2 g) else 0, fun g => ?_⟩
  have e : ∑ u : σ × (G → Option σ), mono M (t g) u * (if u.1 = i then ∏ g, c g (u.2 g) else 0) =
      t g i ^ M * ∏ g', ∑ o, o.elim 1 (t g) * c g' o := by
    rw [Fintype.prod_sum, Fintype.sum_prod_type_right, Finset.mul_sum]
    simp [mono, Finset.prod_mul_distrib, mul_assoc]
  rw [e]
  refine ⟨fun h h' => ?_, fun h => mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ g) (h2 g h))⟩
  rw [← h'] at h
  exact mul_ne_zero (pow_ne_zero _ hi) (Finset.prod_ne_zero_iff.2 fun g _ => h1 g) h
end CutAux
open CutAux

variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {I : Ideal A}

theorem exists_common_params {κ G σ : Type} [Field κ] [Infinite κ] [Algebra κ A] [Finite G] [Finite σ] {D : ℕ}
    (t : G → σ → A) (ht : ∀ g i, t g i ∈ maximalIdeal A)
    (h : ∀ 𝔭 : Ideal A, 𝔭.IsPrime → I ≤ 𝔭 →
      ringKrullDim (A ⧸ 𝔭) ≤ (D * ((Set.range fun g i => Ideal.Quotient.mk 𝔭 (t g i)) \ {0}).ncard : ℕ))
    (f₀ : Fin D → MvPolynomial σ κ) (M : ℕ) :
    ∃ f : Fin D → MvPolynomial σ κ, (∀ j, f j - f₀ j ∈ Ideal.span (Set.range MvPolynomial.X) ^ M) ∧
      maximalIdeal A ≤ (I ⊔ Ideal.span (Set.range fun x : G × Fin D => MvPolynomial.aeval (t x.1) (f x.2))).radical := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite σ
  obtain ⟨x, hx⟩ := exists_general (U := Fin D × σ × (G → Option σ)) κ I (fun e : G × Fin D => aeval (t e.1) (f₀ e.2))
    (fun e u => if u.1 = e.2 then mono M (t e.1) u.2 else 0) fun 𝔭 h𝔭 hI => by
      let S := (Set.range fun g i => Ideal.Quotient.mk 𝔭 (t g i)) \ {0}
      choose g hg using fun s : S => s.2.1
      choose v hv using fun s : S => exists_interp M (fun g i => Ideal.Quotient.mk 𝔭 (t g i)) s.1 s.2.2
      refine ⟨Fin D × S, inferInstance, fun k => (g k.2, k.1), fun l u => if l.1 = u.1 then v l.2 u.2 else 0, ?_, ?_⟩
      · rw [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq]; exact h 𝔭 h𝔭 hI
      rintro ⟨j, s⟩ ⟨j', s'⟩
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single j fun k hk => by simp [hk]]
      by_cases e : j' = j
      · simp only [e, if_true, map_mono]
        dsimp only at hg
        rw [hv, hg]
        simp [Subtype.ext_iff]
      · simp [e]
  refine ⟨fun j => f₀ j + ∑ u, mono M X u * C (x (j, u)), fun j => ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact sum_mem fun u _ => Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self _)) _))
  · convert hx using 5
    funext e
    rw [Fintype.sum_prod_type_right (α₁ := Fin D)]
    simp [map_mono]

theorem trace_sum_group {W B Φ : Type} [CommRing W] [IsDomain W] [CharZero W] [CommRing B] [Algebra W B] [Module.Finite W B]
    [Module.Free W B] [CommGroup Φ] [Fintype Φ] (δ : Φ →* B) :
    Algebra.trace W B (∑ x, δ x) = Fintype.card Φ * Module.finrank W (B ⧸ Ideal.span (Set.range fun x => δ x - 1)) := by
  let I := Ideal.span (Set.range fun x => δ x - 1)
  have hI : I ≤ LinearMap.ker (LinearMap.mulLeft B (∑ x, δ x)) := Ideal.span_le.2 <| Set.range_subset_iff.2 fun y => by
    change (∑ x, δ x) * (δ y - 1) = 0
    rw [mul_sub_one, sub_eq_zero, Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight y) _ _ (by simp)
  let s : (B ⧸ I) →ₗ[W] B := (I.liftQ _ hI).restrictScalars W
  let π : B →ₗ[W] B ⧸ I := I.mkQ.restrictScalars W
  have h1 : Algebra.lmul W B (∑ x, δ x) = s ∘ₗ π := rfl
  have h2 : π ∘ₗ s = (Fintype.card Φ : W) • LinearMap.id := LinearMap.ext <| Ideal.Quotient.mk_surjective.forall.2 fun b => by
    have (x : Φ) : Ideal.Quotient.mk I (δ x) = 1 := Ideal.Quotient.eq.2 (Ideal.subset_span ⟨x, rfl⟩)
    change Ideal.Quotient.mk I ((∑ x, δ x) * b) = (Fintype.card Φ : W) • Ideal.Quotient.mk I b
    simp [this, Algebra.smul_def]
  apply IsFractionRing.injective W (FractionRing W)
  rw [Algebra.trace_apply, h1, ← LinearMap.trace_baseChange, LinearMap.baseChange_comp, LinearMap.trace_comp_comm',
    ← LinearMap.baseChange_comp, h2, LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.map_smul_of_tower, LinearMap.trace_id,
    (TensorProduct.isBaseChange W (B ⧸ I) (FractionRing W)).finrank_eq]
  simp [Algebra.smul_def, I]

end ArtinAllFields.BaseChange₃
