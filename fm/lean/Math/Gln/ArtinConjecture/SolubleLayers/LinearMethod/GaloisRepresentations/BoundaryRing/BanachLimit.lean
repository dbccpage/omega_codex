import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.BigCohenMacaulay
namespace ArtinSoluble.L.Rep
open IsLocalRing

theorem Lim.compact {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (I : Ideal R) [IsAdicComplete I R] (art : ∀ k : ℕ, IsArtinian R (R ⧸ I ^ k))
    (C₀ : Set (V × R × ℕ)) (h : ∀ F ⊆ C₀, F.Finite → ∃ l : V →ₗ[R] R, ∀ x ∈ F, l x.1 ≡ x.2.1 [SMOD I ^ x.2.2]) :
    ∃ l : V →ₗ[R] R, ∀ a c, (∀ k, (a, c, k) ∈ C₀) → l a = c := by
  obtain ⟨C, le, mx⟩ := Order.IsOfFiniteCharacter.exists_maximal
    (F := {C : Set (V × R × ℕ) | ∀ F ⊆ C, F.Finite → ∃ l : V →ₗ[R] R, ∀ x ∈ F, l x.1 ≡ x.2.1 [SMOD I ^ x.2.2]})
    (fun C => ⟨fun h _ a _ F b => h F (b.trans a), fun h F a f => h F a f F le_rfl f⟩) h
  have ex (a k) : ∃ c, (a, c, k) ∈ C := by
    obtain ⟨F, ⟨sub, fin⟩, mn⟩ := exists_minimalFor_of_wellFoundedLT (fun F => F ⊆ C ∧ F.Finite)
      (fun F => (⨅ x ∈ F, Submodule.comap (Module.Dual.eval R V x.1) (I ^ x.2.2)).map ((I ^ k).mkQ ∘ₗ Module.Dual.eval R V a)) ⟨∅, by simp⟩
    obtain ⟨l, hl⟩ := mx.1 F sub fin
    refine ⟨l a, mx.mem_of_prop_insert fun G s f => ?_⟩
    have o : F ∪ G \ {(a, l a, k)} ⊆ C ∧ (F ∪ G \ {(a, l a, k)}).Finite := ⟨Set.union_subset sub (by simpa), fin.union f.diff⟩
    obtain ⟨m, hm⟩ := mx.1 _ o.1 o.2
    obtain ⟨d, hd, e⟩ := mn o (Submodule.map_mono (biInf_mono fun _ => Or.inl)) (Submodule.mem_map_of_mem (r := l - m) (by
      simp only [Submodule.mem_iInf]; exact fun x h => (SModEq.sub_mem (U := I ^ x.2.2)).1 ((hl x h).trans (hm x (.inl h)).symm)))
    simp only [SetLike.mem_coe, Submodule.mem_iInf] at hd
    refine ⟨d + m, fun x h => ?_⟩
    obtain rfl | n := eq_or_ne x (a, l a, k)
    · simpa using SModEq.add (show d a ≡ l a - m a [SMOD I ^ k] from e) (.refl (m a))
    simpa using (SModEq.zero.2 (show d x.1 ∈ I ^ x.2.2 from hd x (.inr ⟨h, n⟩))).add (hm x (.inr ⟨h, n⟩))
  choose c hc using ex
  have sat {x y z} (a : x ∈ C) (b : y ∈ C) (c : z ∈ C) := mx.1 {x, y, z} (by simp [Set.insert_subset_iff, a, b, c]) (Set.toFinite _)
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at sat
  choose l hl using fun a => IsPrecomplete.prec' (I := I) (c a) fun {m n} le => by
    obtain ⟨l, x, y, -⟩ := sat (hc a m) (hc a n) (hc a n)
    simpa using x.symm.trans (y.mono (Ideal.pow_le_pow_right le))
  simp only [smul_eq_mul, Ideal.mul_top] at hl
  have eq {a y} (h : ∀ k, c a k ≡ y [SMOD I ^ k]) : l a = y := (IsHausdorff.eq_iff_smodEq (I := I)).2 fun k => by simpa using (hl a k).symm.trans (h k)
  refine ⟨⟨⟨l, fun a b => eq fun k => ?_⟩, fun r a => eq fun k => ?_⟩, fun a y h => eq fun k => ?_⟩
  · obtain ⟨m, x, y, z⟩ := sat (hc (a + b) k) (hc a k) (hc b k)
    exact x.symm.trans (by simpa using (y.trans (hl a k)).add (z.trans (hl b k)))
  · obtain ⟨m, x, y, -⟩ := sat (hc (r • a) k) (hc a k) (hc a k)
    exact x.symm.trans (by simpa using (y.trans (hl a k)).smul r)
  obtain ⟨m, x, y, -⟩ := sat (hc a k) (le (h k)) (hc a k)
  exact x.symm.trans y

theorem exists_limit (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] :
    ∃ l : (ℕ → R) →ₗ[R] R, l 1 = 1 ∧ ∀ a, (∀ n, a n ∈ maximalIdeal R ^ n) → l a = 0 := by
  have art (k : ℕ) : IsArtinian R (R ⧸ maximalIdeal R ^ k) :=
    have : IsArtinianRing (R ⧸ maximalIdeal R ^ k) := isArtinianRing_iff_krullDimLE_zero.2 (Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2
      fun J ⟨⟨pr, le⟩, _⟩ => (maximalIdeal.isMaximal R).eq_of_le pr.ne_top (pr.le_of_pow_le le) ▸ inferInstance)
    isArtinian_of_surjective_algebraMap (R := R ⧸ maximalIdeal R ^ k) Ideal.Quotient.mk_surjective
  obtain ⟨l, h⟩ := Lim.compact (V := ℕ → R) _ art {x | ∀ᶠ n in .atTop, x.1 n ≡ x.2.1 [SMOD maximalIdeal R ^ x.2.2]}
    fun F s f => (f.eventually_all.2 fun _ m => s m).exists.elim fun n h => ⟨.proj n, h⟩
  exact ⟨l, h _ _ fun _ => .of_forall fun _ => .rfl, fun a m => h _ _ fun k =>
    (Filter.eventually_ge_atTop k).mono fun n le => SModEq.zero.2 (Ideal.pow_le_pow_right le (m n))⟩

end ArtinSoluble.L.Rep
