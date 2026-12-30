import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.KummerCharacters.UnramifiedEmbeddingProblems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN
noncomputable section
variable (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
  {n : ℕ} {x : Fin n → F} {d : Fin n → Option (Qb p)} {π : RatFuncAbsGaloisGroup p →* F} {ε : ℕ → Qb p}

theorem exists_factor_of_unramified (h : IsPi p x d π ε) {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (ψ : RatFuncAbsGaloisGroup p →* P)
    (hψ : IsLocallyConstant ψ) (hU : Unr p (Set.range d) ψ) :
    ∃ t : F →* P, IsLocallyConstant t ∧ ∀ γ, t (π γ) = ψ γ := by
  obtain ⟨-, hc, hs, hk, -⟩ := h
  have hle : π.ker ≤ ψ.ker := fun γ hγ => (hk γ).1 hγ ψ.ker inferInstance (hψ {1})
    (by rw [Subgroup.index_ker]; exact IsPGroup.iff_card.1 (hP.to_subgroup _)) hU
  let t : F →* P := π.liftOfSurjective hs ⟨ψ, hle⟩
  have ht : ∀ γ, t (π γ) = ψ γ := fun γ => π.liftOfRightInverse_comp_apply _ _ ⟨ψ, hle⟩ γ
  refine ⟨t, fun s => ?_, ht⟩
  rw [← (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage]
  have : π ⁻¹' (t ⁻¹' s) = ψ ⁻¹' s := by ext γ; simp [ht]
  rw [this]
  exact hψ s

theorem unramified_of_isPi (h : IsPi p x d π ε) : Unr p (Set.range d) π := fun a ha O hO δ hδ =>
  (h.2.2.2.1 δ).2 fun _ _ _ _ h1 => h1 a ha O hO δ hδ

theorem proP_of_isPi (h : IsPi p x d π ε) : ProP p F := by
  intro N hN hNn
  have hp : p.Prime := Fact.out
  obtain ⟨-, hc, hs, hk, -⟩ := h
  let I := {M : Subgroup (RatFuncAbsGaloisGroup p) // M.Normal ∧ IsOpen (M : Set (RatFuncAbsGaloisGroup p)) ∧ (∃ k, M.index = p ^ k) ∧
    ∀ a ∉ Set.range d, ∀ O, IsPlaceOverPoint₃ p O a → ∀ δ, Ine p O δ → δ ∈ M}
  haveI : Nonempty I := ⟨⟨⊤, inferInstance, isOpen_univ, ⟨0, by simp⟩, fun _ _ _ _ _ _ => trivial⟩⟩
  have hN' : IsOpen ((N.comap π : Subgroup (RatFuncAbsGaloisGroup p)) : Set (RatFuncAbsGaloisGroup p)) := hN.preimage hc
  obtain ⟨M, hM⟩ := hN'.isClosed_compl.isCompact.elim_directed_cover (fun M : I => ((M.1 : Set (RatFuncAbsGaloisGroup p)))ᶜ)
    (fun M => (M.1.isClosed_of_isOpen M.2.2.1).isOpen_compl) (fun γ hγ => by
      by_contra hn
      simp only [Set.mem_iUnion, not_exists, Set.mem_compl_iff, not_not] at hn
      have : π γ = 1 := (hk γ).2 fun M h1 h2 h3 h4 => hn ⟨M, h1, h2, h3, h4⟩
      exact hγ (show π γ ∈ N from this ▸ N.one_mem)) (by
      rintro ⟨M1, a1, a2, ⟨k1, a3⟩, a4⟩ ⟨M2, b1, b2, ⟨k2, b3⟩, b4⟩
      refine ⟨⟨M1 ⊓ M2, inferInstance, a2.inter b2, ?_, fun a ha O hO δ hδ => ⟨a4 a ha O hO δ hδ, b4 a ha O hO δ hδ⟩⟩,
        fun γ hγ h => hγ h.1, fun γ hγ h => hγ h.2⟩
      have e : M1 ⊓ M2 = ((QuotientGroup.mk' M1).prod (QuotientGroup.mk' M2)).ker := by
        rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
      have h1 : (M1 ⊓ M2).index ∣ p ^ (k1 + k2) := by
        rw [e, Subgroup.index_ker, pow_add, ← a3, ← b3, Subgroup.index, Subgroup.index, ← Nat.card_prod]
        exact Subgroup.card_subgroup_dvd_card _
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 h1
      exact ⟨k, hk⟩)
  obtain ⟨k, hk⟩ := M.2.2.2.1
  have h1 : (N.comap π).index ∣ p ^ k := hk ▸ Subgroup.index_dvd_of_le fun γ hγ => by
    by_contra hn
    exact hM hn hγ
  rw [Subgroup.index_comap_of_surjective _ hs] at h1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h1
  exact ⟨j, hj⟩

theorem projective_of_isPi (hL : UnramifiedEmbeddingSolutions p) (hn : 0 < n) (h : IsPi p x d π ε) : Proj p F := by
  intro P Q _ _ q hq t ht
  obtain ⟨s, h1, h2, h3⟩ := hL (Set.range d) P Q q (t.comp π) ⟨_, ⟨0, hn⟩, rfl⟩ hq (ht.comp_continuous h.2.1)
    fun a ha O hO δ hδ => by rw [MonoidHom.comp_apply, unramified_of_isPi p h a ha O hO δ hδ, map_one]
  haveI := hq.1
  obtain ⟨s', h4, h5⟩ := exists_factor_of_unramified p h hq.2.1 s h1 h2
  refine ⟨s', h4, fun y => ?_⟩
  obtain ⟨γ, rfl⟩ := h.2.2.1 y
  rw [h5, h3]; rfl

theorem isPGroup_multiplicative_zmod_pow (k : ℕ) : IsPGroup p (Multiplicative (ZMod (p ^ k))) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact IsPGroup.of_card (n := k) (by rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod (p ^ k))), Nat.card_zmod])

theorem exists_character_prime_pow_of_sum_eq_zero (h : IsPi p x d π ε) (k : ℕ) (a : Fin n → ℤ) (ha : ∑ c, a c = 0) :
    ∃ χ : F →* Multiplicative (ZMod (p ^ k)), IsLocallyConstant χ ∧
      ∀ c, χ (x c) = Multiplicative.ofAdd ((a c : ℤ) : ZMod (p ^ k)) := by
  classical
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hε := h.2.2.2.2.1
  obtain ⟨χ, h1, h2⟩ := kummer_characters_holds p ε k (∑ c, Finsupp.single (d c) (a c)) hε (by
    rw [← Finsupp.sum_finset_sum_index (fun _ => rfl) (fun _ _ _ => rfl), ← ha]
    exact Finset.sum_congr rfl fun c _ => Finsupp.sum_single_index rfl)
  obtain ⟨t, h3, h4⟩ := exists_factor_of_unramified p h (isPGroup_multiplicative_zmod_pow p k) χ h1 fun b hb O hO δ hδ => by
    obtain ⟨r, m, hr, hm⟩ := exists_root_uniformizer_apply_eq p ε hε k b δ
    rw [h2 b O δ m r hO hδ hr hm, Finsupp.finset_sum_apply,
      Finset.sum_eq_zero fun c _ => Finsupp.single_eq_of_ne fun e => hb ⟨c, e.symm⟩]
    simp
  refine ⟨t, h3, fun c => ?_⟩
  obtain ⟨O, γ, hγ, hcj⟩ := h.2.2.2.2.2 c
  obtain ⟨r, -, hr, -⟩ := exists_root_uniformizer_apply_eq p ε hε k (d c) γ
  rw [← isConj_iff_eq.1 (t.map_isConj hcj), h4, h2 (d c) O γ 1 r hγ.1 hγ.2.1 hr (by rw [pow_one]; exact hγ.2.2 k r hr),
    Finsupp.finset_sum_apply, Finset.sum_eq_single c (fun c' _ hc' => Finsupp.single_eq_of_ne fun e => hc' (h.1 e).symm)
      (by simp)]
  simp

theorem exists_character_prime_of_sum_eq_zero (h : IsPi p x d π ε) (a : Fin n → ℤ) (ha : ∑ c, a c = 0) :
    ∃ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ ∧
      ∀ c, χ (x c) = Multiplicative.ofAdd ((a c : ℤ) : ZMod p) := by
  obtain ⟨χ, h1, h2⟩ := exists_character_prime_pow_of_sum_eq_zero p h 1 a ha
  let f := AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)).toAddMonoidHom
  refine ⟨f.comp χ, h1.comp f, fun c => ?_⟩
  rw [MonoidHom.comp_apply, h2]
  exact congrArg Multiplicative.ofAdd (map_intCast (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)) (a c))

theorem isPi_conj (h : IsPi p x d π ε) {x' : Fin n → F} (hx : ∀ c, IsConj (x c) (x' c)) : IsPi p x' d π ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun c => ?_⟩
  obtain ⟨O, γ, a1, a2⟩ := h6 c
  exact ⟨O, γ, a1, a2.trans (hx c)⟩

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
