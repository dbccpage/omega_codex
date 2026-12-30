import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.TwistedArtinianLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.KummerDuality.Kummer
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KummerOrthogonality
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct ArtinAllFieldsProofs.BasePointObstruction

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}

def torsCond (M₁ : Type) [AddCommGroup M₁] (w : Place p) : Submodule ℤ (D.K.G → M₁) :=
  if Wild (D.K.prime w) then DiscreteCohomology.Z1 (Representation.trivial ℤ D.K.G M₁) w.D ⊓
    { carrier := {x | ∀ a : Dec (D.K.prime w), ↑a ∈ Tors (D.K.prime w) → x a = 0}
      add_mem' := fun ha hb a h => by simp [ha a h, hb a h]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r x hx a h => by simp [hx a h] }
  else DiscreteCohomology.Z1 (Representation.trivial ℤ D.K.G M₁) w.D

theorem new_prime_orth {R₀ : Type} [CommRing R₀] [IsCNL R₀] [Algebra ℤ_[p] R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀)
    (hcont : ∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U →
      X (g * u) - X g ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)))
    (S₀ : A.Level) (S : D.K.Lev) (hge : S₀.1 ≤ S) (hlev : D.IsLevel A.set S) (hdeep : S.IsDeep)
    (hk₀ : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 → X x = 1)
    (N₀ : Type) [AddCommGroup N₀] [Module R₀ N₀] [Finite N₀] (e : ℕ) (he₀ : ∀ m : N₀, p ^ e • m = 0)
    (σ : Type) [Fintype σ] (v : σ → Place p) (hv : IsReps D.K.K S.set v) (hvp : ∀ i, (D.K.prime (v i)).place = v i)
    (ρ' : Representation ℤ D.K.G ((MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ ZMod (p ^ e))) (hB : IsDual (obstructionRep X N₀) ρ' AddMonoidHom.eval)
    (y : D.K.G → ((MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ ZMod (p ^ e))) (hy : y ∈ Dual.Z1S ρ' S.set)
    (horth : ∀ i, ∀ x ∈ locCond X N₀ S₀.1 (v i), pair (v i) AddMonoidHom.eval x y = 0) :
    ∀ w ∈ S.primes \ S₀.1.primes, Deep w ∧ y (tau w) = 0 ∧ ∀ a ∈ AuxiliaryPrimeCondition₃ X (frob w), ∀ z : N₀, y (frob w) (a ⊗ₜ[R₀] z) = 0 := by
  intro w hw
  obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
  have hwS : w.place ∈ S := (S.mem_primes).1 hw1
  obtain ⟨i, g, hg, hgi⟩ := hv.surj w.place hwS
  have hi : D.K.prime (v i) = w := by
    rw [← Fld.prime_place D.K w]
    exact ((Fld.prime_eq_iff D.K).2 ⟨g, hg, hgi⟩).symm
  subst hi
  have hpl := hvp i
  have hnS₀ : v i ∉ S₀.1.set := fun h => hw2 ((S₀.1.mem_primes).2 (by rw [hpl]; exact h))
  have hnp : v i ∉ pPlaces p := fun h => hnS₀ (S₀.1.isLevel.pPlaces_subset h)
  have hnw : ¬ Wild (D.K.prime (v i)) := by
    show (D.K.prime (v i)).place ∉ pPlaces p
    rw [hpl]; exact hnp
  have hA : v i ∈ A.set := (hlev.mem (v i) (hv.mem i)).resolve_left hnp
  have hdp : Deep (D.K.prime (v i)) := by
    rcases hdeep (D.K.prime (v i)).place (by rw [hpl]; exact hv.mem i) with h | h
    · rw [hpl] at h; exact absurd h hnp
    · exact h
  have hfr : Fresh (D.K.prime (v i)) S₀.1 := ⟨hw2, hdp, by rw [hpl]; exact (A.split _ hA).trans D.Γ_le_K⟩
  have htr : TrivialOn (obstructionRep X N₀) (D.K.prime (v i)).place.I := by
    rw [hpl]; exact ArtinAllFieldsProofs.DualSelmerKummer.obstructionRep_trivialOn_inertia X S₀.1 hk₀ N₀ (v i) hnS₀
  let N : Submodule R₀ (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) := Submodule.span R₀
    ((Set.range fun jm : Fin n × N₀ => MatrixVectorAlgebra.z jm.1 ⊗ₜ[R₀] jm.2) ∪
      Set.range fun am : ℕ × N₀ => ((X (frob (D.K.prime (v i))) - 1) ^ am.1) ⊗ₜ[R₀] am.2)
  have horth' : ∀ h ∈ Z1 (obstructionRep X N₀) (D.K.prime (v i)).place.D, h (tau (D.K.prime (v i))) ∈ N →
      pair (D.K.prime (v i)).place AddMonoidHom.eval h y = 0 := by
    intro h hz hN
    rw [hpl] at hz ⊢
    apply horth i h
    have hif : ¬ (Wild (D.K.prime (v i)) ∨ v i ∈ S₀.1.set) := not_or.2 ⟨hnw, hnS₀⟩
    unfold locCond
    rw [if_neg hif]
    exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨hz, hN⟩)
  obtain ⟨hτ, hφ⟩ := ArtinAllFields.Gal.Framed.of_orth hB.left hfr htr hB (Z1_anti le_top hy.1) N horth'
  refine ⟨hdp, hτ, fun a ha z => hφ _ ?_ ?_⟩
  · have hle : AuxiliaryPrimeCondition₃ X (frob (D.K.prime (v i))) ≤ N.comap ((TensorProduct.mk R₀ (MatrixVectorAlgebra n R₀) N₀).flip z) := by
      refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span (Or.inl ⟨(j, z), rfl⟩)
      · rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span (Or.inr ⟨(k, z), rfl⟩)
    exact hle ha
  · simp only [obstructionRep, Representation.tprod_apply, TensorProduct.map_tmul, ArtinAllFieldsProofs.DualSelmerKummer.adX_eq_self_of_mem_Wc₂ X _ a ha]
    rfl

theorem dual_trivOn {R₀ : Type} [CommRing R₀] [IsCNL R₀] [Algebra ℤ_[p] R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀)
    (hcont : ∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U →
      X (g * u) - X g ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)))
    (S₀ : D.K.Lev) (hk₀ : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀ → X x = 1)
    (N₀ : Type) [AddCommGroup N₀] [Module R₀ N₀] [Finite N₀] (e : ℕ) (he₀ : ∀ m : N₀, p ^ e • m = 0)
    (ρ' : Representation ℤ D.K.G ((MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ ZMod (p ^ e))) (hB : IsDual (obstructionRep X N₀) ρ' AddMonoidHom.eval) :
    ∀ w ∉ S₀.set, TrivialOn ρ' w.I :=
  ArtinAllFieldsProofs.DualSelmerKummer.dual_triv X S₀ hk₀ N₀ e ρ' hB

theorem kummer_mem_oneCocycles (M₁ : Type) [AddCommGroup M₁] [Finite M₁] (e : ℕ) (he₁ : ∀ m : M₁, p ^ e • m = 0)
    (ρ₁' : Representation ℤ D.K.G (M₁ →+ ZMod (p ^ e)))
    (hB₁ : IsDual (Representation.trivial ℤ D.K.G M₁) ρ₁' AddMonoidHom.eval) (S : D.K.Lev) (f : M₁ →+ ZMod (p ^ e)) :
    (fun g => pmul (D.K.dε g) f) ∈ Dual.Z1S ρ₁' S.set :=
  ArtinAllFieldsProofs.DualSelmerKummer.kummer_mem M₁ e ρ₁' hB₁ S f

theorem kummer_orth (M₁ : Type) [AddCommGroup M₁] [Finite M₁] (e : ℕ) (he₁ : ∀ m : M₁, p ^ e • m = 0)
    (ρ₁' : Representation ℤ D.K.G (M₁ →+ ZMod (p ^ e)))
    (hB₁ : IsDual (Representation.trivial ℤ D.K.G M₁) ρ₁' AddMonoidHom.eval) (S : D.K.Lev) (hlev : D.IsLevel A.set S)
    (w : Place p) (hw : w ∈ S.set) (hwp : (D.K.prime w).place = w) (f : M₁ →+ ZMod (p ^ e)) :
    ∀ x ∈ torsCond (D := D) M₁ w, pair w AddMonoidHom.eval x (fun g => pmul (D.K.dε g) f) = 0 := by
  intro x hx
  by_cases hwild : Wild (D.K.prime w)
  · simp only [torsCond, if_pos hwild] at hx
    obtain ⟨hz, ht⟩ := Submodule.mem_inf.1 hx
    have hDw : ∀ a : Dec (D.K.prime w), ((a : D.K.G) : 𝔾 p) ∈ w.D := fun a => by
      have := (Subgroup.mem_subgroupOf).1 a.2
      rwa [hwp] at this
    have h := kummer_tors hB₁ (fun _ => rfl) (D.K.prime w) hwild x
      (fun a b => by rw [hz.2 a b (hDw a) (hDw b), Representation.trivial_apply])
      (by rw [hwp]; exact hz.1) (fun a ha => ht a ha) f (fun g => ArtinAllFieldsProofs.DualSelmerKummer.dual_triv_eq M₁ e ρ₁' hB₁ g f)
    rwa [hwp] at h
  · have hA : w ∈ A.set := by
      rcases hlev.mem w hw with h | h
      · exact absurd (show (D.K.prime w).place ∈ pPlaces p by rw [hwp]; exact h) hwild
      · exact h
    have h0 : ∀ g : D.K.G, (g : 𝔾 p) ∈ w.D → pmul (D.K.dε g) f = 0 := by
      intro g hg
      have hε' : eps p (g : 𝔾 p) = 1 := MonoidHom.mem_ker.1 (A.split w hA hg).2
      have hε : (D.K.ε g : ℤ_[p]) = 1 := by
        rw [show (D.K.ε g : ℤ_[p]) = (eps p (g : 𝔾 p) : ℤ_[p]) from rfl, hε', Units.val_one]
      have hq := Fld.ε_eq D.K g
      rw [hε] at hq
      have hd : D.K.dε g = 0 := by
        have : (D.K.q : ℤ_[p]) * D.K.dε g = 0 := by linear_combination -hq
        exact (mul_eq_zero.1 this).resolve_left (Fld.cast_q_ne_zero D.K)
      rw [hd]
      simp [pmul]
    unfold pair
    rw [inv_congr (c' := 0) ?_]
    · exact (inv_eq_zero_iff (isTwist_twist _ (IsTorsionKilledByPow.zmod e)) (zero_mem _)).2 (zero_mem _)
    · intro a b ha hb
      have hab : ((a * b : D.K.G) : 𝔾 p) ∈ w.D := by
        rw [Subgroup.coe_mul]; exact mul_mem ha hb
      simp only [cupOneOne, h0 _ hab, h0 _ ha, sub_zero, map_zero, Pi.zero_apply]

end ArtinAllFieldsProofs.KummerOrthogonality
