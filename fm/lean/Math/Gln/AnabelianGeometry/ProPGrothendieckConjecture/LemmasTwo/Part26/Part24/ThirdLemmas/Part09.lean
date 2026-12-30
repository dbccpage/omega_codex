import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
def pGroupPermKernelMeet (p : ℕ) (I : Type) (j : ℕ) : Subgroup (FreeGroup I) :=
  ⨅ x : (Σ i : Fin (j + 1), {f : FreeGroup I →* Equiv.Perm (Fin i) // IsPGroup p f.range}), x.2.1.ker
theorem mem_pGroupPermKernelMeet_iff {p : ℕ} {I : Type} {j : ℕ} {u : FreeGroup I} : u ∈ pGroupPermKernelMeet p I j ↔ ∀ i ≤ j, ∀ f : FreeGroup I →* Equiv.Perm (Fin i), IsPGroup p f.range → f u = 1 :=
  ⟨fun h i le f hf => Subgroup.mem_iInf.1 h ⟨⟨i, Nat.lt_succ_of_le le⟩, ⟨f, hf⟩⟩, fun h => Subgroup.mem_iInf.2 fun x => h _ (Nat.le_of_lt_succ x.1.2) _ x.2.2⟩
theorem q9_holds : Q9 := by
  intro p _ I _
  refine ⟨pGroupPermKernelMeet p I, fun j j' le u h => mem_pGroupPermKernelMeet_iff.2 fun i l => mem_pGroupPermKernelMeet_iff.1 h i (l.trans le), fun j => ?_, fun H _ _ hH => ?_⟩
  · have nm : (pGroupPermKernelMeet p I j).Normal := ⟨fun n hn g => mem_pGroupPermKernelMeet_iff.2 fun i l f hf => by rw [map_mul, map_mul, mem_pGroupPermKernelMeet_iff.1 hn i l f hf, mul_one, map_inv, mul_inv_cancel]⟩
    refine ⟨nm, ?_, fun f u h => mem_pGroupPermKernelMeet_iff.2 fun i l t ht => mem_pGroupPermKernelMeet_iff.1 h i l (t.comp f) (ht.to_le (by rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩))⟩
    have fin : ∀ i : ℕ, Finite (FreeGroup I →* Equiv.Perm (Fin i)) := fun i => Finite.of_equiv _ FreeGroup.lift
    have fi : (pGroupPermKernelMeet p I j).FiniteIndex := Subgroup.finiteIndex_iInf fun x => inferInstance
    refine IsPGroup.iff_card.1 fun x => x.inductionOn fun u => ?_
    classical
    have := Fintype.ofFinite (Σ i : Fin (j + 1), {f : FreeGroup I →* Equiv.Perm (Fin i) // IsPGroup p f.range})
    have ex : ∀ x : (Σ i : Fin (j + 1), {f : FreeGroup I →* Equiv.Perm (Fin i) // IsPGroup p f.range}), ∃ k : ℕ, x.2.1 u ^ p ^ k = 1 := fun x =>
      (x.2.2 ⟨_, u, rfl⟩).imp fun k e => congrArg Subtype.val e
    choose k hk using ex
    refine ⟨∑ x, k x, (QuotientGroup.eq_one_iff (u ^ p ^ ∑ x, k x)).2 (Subgroup.mem_iInf.2 fun x => ?_)⟩
    obtain ⟨c, hc⟩ := pow_dvd_pow p (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
    rw [MonoidHom.mem_ker, map_pow, hc, pow_mul, hk, one_pow]
  · let ι : H →* Equiv.Perm (Fin (Nat.card H)) := (Finite.equivFin H).permCongrHom.toMonoidHom.comp (MulAction.toPermHom H H)
    have ij : Function.Injective ι := (Finite.equivFin H).permCongrHom.injective.comp MulAction.toPerm_injective
    refine ⟨Nat.card H, fun f u h => ij ?_⟩
    rw [map_one]
    refine mem_pGroupPermKernelMeet_iff.1 h _ le_rfl (ι.comp f) ?_
    rintro ⟨_, x, rfl⟩
    obtain ⟨k, hk⟩ := hH (f x)
    exact ⟨k, Subtype.ext (by show (ι (f x)) ^ p ^ k = 1; rw [← map_pow, hk, map_one])⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
