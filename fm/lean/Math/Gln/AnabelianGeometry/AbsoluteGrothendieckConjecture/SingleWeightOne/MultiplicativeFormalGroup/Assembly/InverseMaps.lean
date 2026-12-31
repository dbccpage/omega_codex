import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def mulGroupLeafExists : Prop :=
  ∃ (L : LeafData S) (Y : leafFunctionData S L),
    (∃ hg : S.g = S.h,
      (∀ i : Fin S.g, Y.ua (Pi.single (Fin.cast hg i) 1) = 1 + X i) ∧
      (∀ (σ : G) (i : Fin S.g),
        Y.act σ (X i) = Y.ua (S.act σ (Pi.single (Fin.cast hg i) 1)) - 1) ∧
      (∀ i, L.pp i = (1 + X i) ^ p - 1) ∧
      ∀ i, Y.ds (X i) = C (S.c 0 (Pi.single (Fin.cast hg i) 1)) * (1 + X i)) ∧
    ∃ C0 : ℝ, ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, S.snorm (Y.dA n x) ≤ C0 * S.snorm x

section K

variable {S hgh}

theorem ainfExpMapScaled_zero (hk : restrictionIdentities S hgh) (hd : S.d = 0) (n : ℕ) : ainfExpMapScaled S hgh n 0 = 0 := by
  have h := (hk hd n).1 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem ainfExpMapScaled_sub (hk : restrictionIdentities S hgh) (hd : S.d = 0) (n : ℕ) (x y : S.Ainf) :
    ainfExpMapScaled S hgh n (x - y) = ainfExpMapScaled S hgh n x - ainfExpMapScaled S hgh n y := by
  have h := (hk hd n).1 (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem eq_of_k (hk : restrictionIdentities S hgh) (hinj : restrictionInjective S hgh) (hd : S.d = 0) (hN : W4Norm S)
    {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {x y : S.Ainf} (hx : x ∈ S.A n ⊤)
    (hy : y ∈ S.A n ⊤) (h : ainfExpMapScaled S hgh n x = ainfExpMapScaled S hgh n y) : x = y := by
  have := hinj hd hN n hT (x - y) (Subring.sub_mem _ hx hy) (by rw [ainfExpMapScaled_sub hk hd, h, sub_self])
  exact sub_eq_zero.mp this

theorem ainfExpMapScaledInv_eq_of_eq (hk : restrictionIdentities S hgh) (hinj : restrictionInjective S hgh) (hd : S.d = 0) (hN : W4Norm S)
    {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {x : S.Ainf} (hx : x ∈ S.A n ⊤) (f : S.PS)
    (hf : ainfExpMapScaled S hgh n x = f) : ainfExpMapScaledInv S hgh n f = x := by
  have hex : ∃ x ∈ S.A n ⊤, ainfExpMapScaled S hgh n x = f := ⟨x, hx, hf⟩
  rw [ainfExpMapScaledInv, dif_pos hex]
  exact eq_of_k hk hinj hd hN hT hex.choose_spec.1 hx (hex.choose_spec.2.trans hf.symm)

theorem ainfExpMapScaledInv_spec {n : ℕ} {f : S.PS} (hex : ∃ x ∈ S.A n ⊤, ainfExpMapScaled S hgh n x = f) :
    ainfExpMapScaledInv S hgh n f ∈ S.A n ⊤ ∧ ainfExpMapScaled S hgh n (ainfExpMapScaledInv S hgh n f) = f := by
  rw [ainfExpMapScaledInv, dif_pos hex]
  exact hex.choose_spec

end K

theorem actA_mem (σ : G) {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n ⊤) :
    ainfAction S σ x ∈ S.A n ⊤ := by
  have hle : S.A n ⊤ ≤ (S.A n ⊤).comap (ainfAction S σ).toRingHom := by
    refine Subring.closure_le.2 ?_
    rintro y ⟨a, ha, f, hf, rfl⟩
    show ainfAction S σ (S.mono a f) ∈ S.A n ⊤
    rw [ainfAction_mono₂]
    exact Subring.subset_closure ⟨S.act σ a, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.act_mem_lat S σ ha, S.semilinearActPowerSeries σ f,
      AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.semilinearActPowerSeries_mem_restricted_top S σ hf, rfl⟩
  exact hle hx

theorem monoC_mem (n : ℕ) (c : Cp) : S.mono 0 (C c) ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨0, (S.lat n).zero_mem, C c, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.C_mem_restricted_top S c, rfl⟩

theorem mono_mem_A_of_mem_lat {n : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    S.mono a f ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨a, ha, f, hf, rfl⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
