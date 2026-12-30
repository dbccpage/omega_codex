import Mathlib
set_option autoImplicit false
namespace ArtinGaloisProofs.IdempotentChainMapExistence

theorem span_mul_mem {K H T : Type} [Field K] [AddCommGroup H] [Module K H] [CommRing T]
    (Φ : T →+* Module.End K H) (y : T →+* K) (a : Module.End K H)
    (ha : a ∈ Algebra.adjoin K (Set.range Φ)) (x : Module.End K H)
    (hx : x ∈ Submodule.span K (Set.range fun u : T => Φ u - y u • (1 : Module.End K H))) :
    a * x ∈ Submodule.span K (Set.range fun u : T => Φ u - y u • (1 : Module.End K H)) := by
  set G := Submodule.span K (Set.range fun u : T => Φ u - y u • (1 : Module.End K H))
  induction ha using Algebra.adjoin_induction generalizing x with
  | mem a ha =>
    obtain ⟨v, rfl⟩ := ha
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, rfl⟩ := hz
      have e : Φ v * (Φ u - y u • 1) = (Φ (v * u) - y (v * u) • 1) - y u • (Φ v - y v • 1) := by
        rw [map_mul, map_mul, mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul, mul_comm (y u) (y v)]; abel
      rw [e]
      exact G.sub_mem (Submodule.subset_span ⟨_, rfl⟩) (G.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => simp
    | add p q _ _ hp hq => rw [mul_add]; exact G.add_mem hp hq
    | smul k p _ hp => rw [mul_smul_comm]; exact G.smul_mem k hp
  | algebraMap k =>
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact G.smul_mem k hx
  | add a b _ _ iha ihb => rw [add_mul]; exact G.add_mem (iha x hx) (ihb x hx)
  | mul a b _ _ iha ihb => rw [mul_assoc]; exact iha _ (ihb x hx)

theorem idem_core {K H T : Type} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H] [CommRing T]
    (Φ : T →+* Module.End K H) (y : T →+* K) :
    ∃ (n : ℕ) (k : Fin n → K) (s : Fin n → T),
      (1 - ∑ j, k j • (Φ (s j) - y (s j) • (1 : Module.End K H))) *
        (1 - ∑ j, k j • (Φ (s j) - y (s j) • (1 : Module.End K H))) =
        1 - ∑ j, k j • (Φ (s j) - y (s j) • (1 : Module.End K H)) ∧
      ∀ u : T, ∃ N : ℕ, (Φ u - y u • (1 : Module.End K H)) ^ N *
        (1 - ∑ j, k j • (Φ (s j) - y (s j) • (1 : Module.End K H))) = 0 := by
  classical
  set A := Algebra.adjoin K (Set.range Φ) with hA
  have hcomm : ∀ a ∈ Set.range Φ, ∀ b ∈ Set.range Φ, a * b = b * a := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; rw [← map_mul, ← map_mul, mul_comm]
  letI : CommRing A := Algebra.adjoinCommRingOfComm K (fun a ha b hb _ => hcomm a ha b hb)
  have hmemA : ∀ u : T, Φ u - y u • (1 : Module.End K H) ∈ A := fun u =>
    A.sub_mem (Algebra.subset_adjoin ⟨u, rfl⟩) (A.smul_mem A.one_mem _)
  let g : T → A := fun u => ⟨Φ u - y u • 1, hmemA u⟩
  let J : Ideal A := Ideal.span (Set.range g)
  haveI : Module.Finite K A := Module.Finite.of_injective (Subalgebra.val A).toLinearMap Subtype.val_injective
  haveI : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes
    (⟨fun n => OrderDual.toDual (J ^ n), fun a b hab => Ideal.pow_le_pow_right hab⟩ : ℕ →o (Ideal A)ᵒᵈ)
  set M := N + 1
  have hM : ∀ m, M ≤ m → J ^ m = J ^ M := fun m hm => by
    have h1 := hN m (by omega); have h2 := hN M (by omega)
    exact (OrderDual.toDual.injective h1.symm).trans (OrderDual.toDual.injective h2.symm).symm
  have hidem : IsIdempotentElem (J ^ M) := by
    show J ^ M * J ^ M = J ^ M; rw [← pow_add]; exact hM _ (by omega)
  obtain ⟨f, hf, hfJ⟩ := (Ideal.isIdempotentElem_iff_of_fg (J ^ M) (IsNoetherian.noetherian _)).1 hidem
  have hfmem : f ∈ J := by
    have : f ∈ J ^ M := by rw [hfJ]; exact Submodule.mem_span_singleton_self f
    exact Ideal.pow_le_self (by omega) this
  have hspan : (f : Module.End K H) ∈ Submodule.span K (Set.range fun u : T => Φ u - y u • (1 : Module.End K H)) := by
    have key : ∀ x ∈ J, (x : Module.End K H) ∈
        Submodule.span K (Set.range fun u : T => Φ u - y u • (1 : Module.End K H)) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem z hz => obtain ⟨u, rfl⟩ := hz; exact Submodule.subset_span ⟨u, rfl⟩
      | zero => simp
      | add p q _ _ hp hq => simpa using Submodule.add_mem _ hp hq
      | smul a p _ hp => exact span_mul_mem Φ y a a.2 p hp
    exact key f hfmem
  obtain ⟨n, k, s, hs⟩ : ∃ (n : ℕ) (k : Fin n → K) (s : Fin n → T),
      ∑ j, k j • (Φ (s j) - y (s j) • (1 : Module.End K H)) = (f : Module.End K H) := by
    obtain ⟨n, k, v, hv⟩ := Submodule.mem_span_set'.1 hspan
    have hv' : ∀ j, ∃ u : T, Φ u - y u • (1 : Module.End K H) = (v j : Module.End K H) := fun j => (v j).2
    choose s hs using hv'
    refine ⟨n, k, s, ?_⟩
    rw [← hv]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs j]
  refine ⟨n, k, s, ?_, fun u => ?_⟩
  · rw [hs]
    have : ((f : Module.End K H)) * f = f := congrArg Subtype.val hf.eq
    rw [sub_mul, one_mul, mul_sub, mul_one, this, sub_self, sub_zero]
  · refine ⟨M, ?_⟩
    rw [hs]
    have hgu : g u ^ M ∈ J ^ M := Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self u)) M
    rw [hfJ] at hgu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hgu
    have h0 : g u ^ M * (1 - f) = 0 := by
      rw [← hc, smul_eq_mul, mul_assoc, mul_sub, mul_one, hf.eq, sub_self, mul_zero]
    have := congrArg Subtype.val h0
    simpa [g] using this

end ArtinGaloisProofs.IdempotentChainMapExistence
