import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.ApproximateCharts
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.Pigeonhole
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.MatrixSubmoduleGenerators
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open IsLocalRing ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble

section Ord
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {O B : Type} [CommRing O] [CommRing B] [Algebra O B]
  [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] {β : B} (hβ : β ∈ maximalIdeal B)

def SecondOrderRemainder (y : (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))) : (Matrix (Fin (n + 1)) (Fin (n + 1)) B) := Matrix.of fun i k =>
  evAt β hβ (PowerSeries.mk fun m => (((PowerSeries.coeff (m + 2) (y i k)).val : ℕ) : B))

def Y1 (y : (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))) : (Matrix (Fin (n + 1)) (Fin (n + 1)) B) := (y.map (PowerSeries.coeff 1)).map fun c => ((c.val : ℕ) : B)

theorem matrixLift_sub_one_eq_smul {y : (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))} (hy : y.map PowerSeries.constantCoeff = 1) :
    yB hβ y - 1 = β • Y1 (B := B) y + β ^ 2 • SecondOrderRemainder hβ y := by
  ext i k
  have h0 := congrFun (congrFun hy i) k
  rw [Matrix.map_apply, Matrix.one_apply] at h0
  have e := evAt_trunc hβ (liftPowerSeriesCoeffwise (B := B) (y i k)) 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one, pow_one,
    coeff_coeffLift, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0] at e
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, yB, Y1, SecondOrderRemainder, Matrix.map_apply,
    Matrix.of_apply, Matrix.one_apply]
  rw [e]
  split_ifs <;> simp only [ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero] <;> ring

def OrderSubmodule (Γs : Set (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) (β : B) : Submodule B (Matrix (Fin (n + 1)) (Fin (n + 1)) B) :=
  Submodule.span B ((fun g => (ρ g).map (algebraMap O B)) '' Γs) ⊔ Ideal.span {β} • ⊤

theorem mem_beta_top {M : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)} (h : EntIn (Ideal.span {β}) M) : M ∈ (Ideal.span {β} • ⊤ : Submodule B (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) :=
  (entIn_iff _ _).1 h

end Ord

section Span
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {O B : Type} [CommRing O] [CommRing B] [Algebra O B] [IsLocalRing O]
  [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [IsLocalHom (algebraMap O B)] {β : B} (hβ : β ∈ maximalIdeal B)

theorem single_map (a b : Fin (n + 1)) : (Matrix.single a b (1 : O)).map (algebraMap O B) = Matrix.single a b 1 := by
  rw [Matrix.map_single, map_one]

theorem beta_single_mem (Γs : Set (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) (a b : Fin (n + 1)) :
    β • (Matrix.single a b 1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) ∈ OrderSubmodule Γs ρ β :=
  Submodule.mem_sup_right (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self β) Submodule.mem_top)

theorem beta_top_le (Γs : Set (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) {P : Submodule B (Matrix (Fin (n + 1)) (Fin (n + 1)) B)}
    (h : ∀ a b : Fin (n + 1), β • (Matrix.single a b 1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) ∈ P) : (Ideal.span {β} • ⊤ : Submodule B (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) ≤ P := by
  rw [Submodule.ideal_span_singleton_smul]
  intro v hv
  obtain ⟨V, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hv
  rw [Matrix.matrix_eq_sum_single V, Finset.smul_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [show Matrix.single a b (V a b) = V a b • (Matrix.single a b 1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], smul_comm]
  exact P.smul_mem _ (h a b)

theorem beta_max_mem (Γs : Set (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) {Z : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} (hZ : ∀ a b, Z a b ∈ maximalIdeal O) :
    β • Z.map (algebraMap O B) ∈ maximalIdeal B • OrderSubmodule Γs ρ β := by
  have e : β • Z.map (algebraMap O B) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), algebraMap O B (Z a b) • (β • (Matrix.single a b 1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B))) := by
    ext i k
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp),
      Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp; ring
  rw [e]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem_smul ?_ (beta_single_mem Γs ρ a b)
  exact (mem_maximalIdeal _).2 fun h => ((mem_maximalIdeal _).1 (hZ a b)) (isUnit_of_map_unit _ _ h)

end Span

section Span2
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {O B : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  [IsLocalRing O] [CommRing B] [Algebra O B] [IsLocalRing B] [IsNoetherianRing B]
  [IsAdicComplete (maximalIdeal B) B] [IsLocalHom (algebraMap O B)] {β : B} (hβ : β ∈ maximalIdeal B)

theorem mapA_add (x y : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) : (x + y).map (algebraMap O B) = x.map (algebraMap O B) + y.map (algebraMap O B) :=
  map_add (algebraMap O B).mapMatrix x y

theorem mapA_sub (x y : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) : (x - y).map (algebraMap O B) = x.map (algebraMap O B) - y.map (algebraMap O B) :=
  map_sub (algebraMap O B).mapMatrix x y

theorem mapA_smul (a : O) (x : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) : (a • x).map (algebraMap O B) = algebraMap O B a • x.map (algebraMap O B) := by
  ext i k; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem mapA_sum {ι : Type} (s : Finset ι) (f : ι → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) :
    (∑ i ∈ s, f i).map (algebraMap O B) = ∑ i ∈ s, (f i).map (algebraMap O B) :=
  map_sum (algebraMap O B).mapMatrix f s

theorem map_span_mem {Γs : Set (𝔾 p)} {ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} {Z : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} (hZ : Z ∈ Submodule.span O (ρ '' Γs)) :
    Z.map (algebraMap O B) ∈ Submodule.span B ((fun g => (ρ g).map (algebraMap O B)) '' Γs) := by
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact Submodule.subset_span ⟨g, hg, rfl⟩
  | zero => simpa using Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [mapA_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [mapA_smul]
    exact Submodule.smul_mem _ _ hx

theorem Y1_map (y : (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))) : Y1 (B := B) y = (Y1 (B := O) y).map (algebraMap O B) := by
  ext i k; simp only [Y1, Matrix.map_apply, map_natCast]

theorem span_x [CharP (ResidueField O) p] (Γs : Subgroup (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O))
    (y : Fin ((n + 1) ^ 2 + 1) → 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))) (hres : ∀ i, ∀ g ∈ Γs, (y i g).map PowerSeries.constantCoeff = 1)
    (hind : ∀ X : Fin ((n + 1) ^ 2 + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p), (∀ i, (X i).trace = 0) →
      ∃ g ∈ Γs, ∀ i, (y i g).map (PowerSeries.coeff 1) = X i)
    (h1 : ρ 1 = 1) (hN : ¬ p ∣ n + 1) :
    ∃ i, Submodule.span B ((fun g => xM hβ (ρ g) (y i g)) '' (Γs : Set (𝔾 p))) = OrderSubmodule Γs ρ β := by
  classical
  set Mρ : Submodule O (Matrix (Fin (n + 1)) (Fin (n + 1)) O) := Submodule.span O (ρ '' (Γs : Set (𝔾 p)))
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Matrix.stdBasis O (Fin (n + 1)) (Fin (n + 1))) Mρ
  have hr : r ≤ (n + 1) ^ 2 := by
    have h := b.linearIndependent.map' Mρ.subtype (Submodule.ker_subtype Mρ)
    have h2 := h.fintype_card_le_finrank
    simpa [Module.finrank_matrix, pow_two] using h2
  set k := ResidueField O
  letI : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
  have hρmem : ∀ g : Γs, ρ g ∈ Mρ := fun g => Submodule.subset_span ⟨g, g.2, rfl⟩
  set u : Γs → Fin r → k := fun g i => residue O (b.repr ⟨ρ g, hρmem g⟩ i)
  set w : Fin ((n + 1) ^ 2 + 1) → Γs → Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    fun i g => ((y i g).map (PowerSeries.coeff 1)).map (algebraMap (ZMod p) k)
  set Abar : Submodule k (Matrix (Fin (n + 1)) (Fin (n + 1)) k) :=
    Submodule.span k (Set.range fun g : Γs => (ρ g).map (residue O))
  have hA1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ∈ Abar := by
    have := Submodule.subset_span (R := k) (Set.mem_range_self (f := fun g : Γs => (ρ g).map (residue O)) ⟨1, Γs.one_mem⟩)
    simpa [h1, Matrix.map_one] using this
  have hNk : ((n + 1 : ℕ) : k) ≠ 0 := fun h => hN ((CharP.cast_eq_zero_iff k p _).1 h)
  obtain ⟨i, hi⟩ := pigeon (p := p) hr hNk u w Abar hA1 (fun X hX => by
    obtain ⟨g, hg, e⟩ := hind X hX
    exact ⟨⟨g, hg⟩, fun i => by simp only [w, e i]⟩)
  refine ⟨i, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    simp only [xM, SetLike.mem_coe]
    rw [add_sub_assoc]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨g, hg, rfl⟩))
      (Submodule.mem_sup_right (mem_beta_top (matrixLift_sub_one_mem hβ (hres i g hg))))
  set N := Submodule.span B ((fun g => xM hβ (ρ g) (y i g)) '' (Γs : Set (𝔾 p)))
  set M := OrderSubmodule (Γs : Set (𝔾 p)) ρ β
  let Good : Submodule O (Matrix (Fin (n + 1)) (Fin (n + 1)) O) :=
    { carrier := {Z | β • Z.map (algebraMap O B) ∈ N ⊔ maximalIdeal B • M}
      add_mem' := fun {a c} ha hc => by
        show β • (a + c).map (algebraMap O B) ∈ N ⊔ maximalIdeal B • M
        rw [mapA_add, smul_add]; exact Submodule.add_mem _ ha hc
      zero_mem' := by simp
      smul_mem' := fun a c hc => by
        show β • (a • c).map (algebraMap O B) ∈ N ⊔ maximalIdeal B • M
        rw [mapA_smul, smul_comm]
        exact Submodule.smul_mem _ _ hc }
  have G1 : ∀ Z : (Matrix (Fin (n + 1)) (Fin (n + 1)) O), (∀ a c, Z a c ∈ maximalIdeal O) → Z ∈ Good := fun Z hZ =>
    Submodule.mem_sup_right (beta_max_mem (p := p) Γs ρ hZ)
  have G2 : ∀ Z ∈ Mρ, Z ∈ Good := fun Z hZ =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul hβ (Submodule.mem_sup_left (map_span_mem hZ)))
  set s := Function.surjInv (residue_surjective (R := O))
  have hs : ∀ a, residue O (s a) = a := Function.surjInv_eq _
  have G3 : ∀ c : Γs →₀ k, Finsupp.linearCombination k u c = 0 →
      (∑ g ∈ c.support, s (c g) • Y1 (B := O) (y i g)) ∈ Good := by
    intro c hc
    set R0 := ∑ g ∈ c.support, s (c g) • ρ g
    have hR0 : R0 ∈ maximalIdeal O • Mρ := by
      have hmem : R0 ∈ Mρ := Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hρmem g)
      have hcoord : ∀ j, b.repr ⟨R0, hmem⟩ j ∈ maximalIdeal O := by
        intro j
        rw [← residue_eq_zero_iff]
        have := congrFun hc j
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u,
          Pi.zero_apply] at this
        rw [← this]
        have e : (⟨R0, hmem⟩ : Mρ) = ∑ g ∈ c.support, s (c g) • (⟨ρ g, hρmem g⟩ : Mρ) := by
          ext1; simp [R0]
        rw [e, map_sum, Finsupp.finsetSum_apply, map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hs]
      rw [show R0 = (b.repr ⟨R0, hmem⟩).sum fun j a => a • (b j : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) by
        have := b.linearCombination_repr ⟨R0, hmem⟩
        conv_lhs => rw [show R0 = ((⟨R0, hmem⟩ : Mρ) : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) from rfl, ← this]
        simp [Finsupp.linearCombination_apply, Finsupp.sum]]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hcoord j) (b j).2
    have hR0B : R0.map (algebraMap O B) ∈ maximalIdeal B • M := by
      refine Submodule.smul_induction_on hR0 (fun a ha z hz => ?_) (fun x z hx hz => ?_)
      · rw [mapA_smul]
        exact Submodule.smul_mem_smul ((mem_maximalIdeal _).2 fun h => ((mem_maximalIdeal _).1 ha)
          (isUnit_of_map_unit _ _ h)) (Submodule.mem_sup_left (map_span_mem hz))
      · rw [mapA_add]; exact Submodule.add_mem _ hx hz
    set V := ∑ g ∈ c.support, algebraMap O B (s (c g)) • xM hβ (ρ g) (y i g)
    have hV : V ∈ N := Submodule.sum_mem _ fun g _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, g.2, rfl⟩)
    have hWm : β ^ 2 • (∑ g ∈ c.support, algebraMap O B (s (c g)) • SecondOrderRemainder hβ (y i g)) ∈ maximalIdeal B • M := by
      rw [pow_two, mul_smul]
      refine Submodule.smul_mem_smul hβ (Submodule.mem_sup_right ?_)
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self β) Submodule.mem_top
    have eV : V = R0.map (algebraMap O B) + β • (∑ g ∈ c.support, s (c g) • Y1 (B := O) (y i g)).map (algebraMap O B) +
        β ^ 2 • (∑ g ∈ c.support, algebraMap O B (s (c g)) • SecondOrderRemainder hβ (y i g)) := by
      simp only [V, R0, xM]
      have : ∀ g ∈ c.support, algebraMap O B (s (c g)) • ((ρ g).map (algebraMap O B) + yB hβ (y i g) - 1) =
          (s (c g) • ρ g).map (algebraMap O B) + β • (s (c g) • Y1 (B := O) (y i g)).map (algebraMap O B) +
            β ^ 2 • (algebraMap O B (s (c g)) • SecondOrderRemainder hβ (y i g)) := by
        intro g _
        rw [add_sub_assoc, matrixLift_sub_one_eq_smul hβ (hres i g g.2), Y1_map (O := O), mapA_smul, mapA_smul, smul_add, smul_add,
          smul_comm β, smul_comm (β ^ 2)]
        abel
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, mapA_sum, mapA_sum,
        Finset.smul_sum, Finset.smul_sum]
    show β • (∑ g ∈ c.support, s (c g) • Y1 (B := O) (y i g)).map (algebraMap O B) ∈ N ⊔ maximalIdeal B • M
    have : β • (∑ g ∈ c.support, s (c g) • Y1 (B := O) (y i g)).map (algebraMap O B) =
        V - R0.map (algebraMap O B) - β ^ 2 • (∑ g ∈ c.support, algebraMap O B (s (c g)) • SecondOrderRemainder hβ (y i g)) := by
      rw [eV]; abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.mem_sup_left hV) (Submodule.mem_sup_right hR0B))
      (Submodule.mem_sup_right hWm)
  have key : ∀ Z : (Matrix (Fin (n + 1)) (Fin (n + 1)) O), Z ∈ Good := by
    intro Z
    obtain ⟨a, ha, t, ht, hat⟩ := Submodule.mem_sup.1 (hi (Z.map (residue O)))
    obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ha
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 ht
    set A0 := ∑ g ∈ d.support, s (d g) • ρ g
    set T0 := ∑ g ∈ c.support, s (c g) • Y1 (B := O) (y i ↑g)
    have hA0 : A0 ∈ Good := G2 _ (Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hρmem g))
    have hT0 : T0 ∈ Good := G3 c hc
    have hrest : Z - A0 - T0 ∈ Good := by
      refine G1 _ fun a' c' => ?_
      rw [← residue_eq_zero_iff]
      have e1 : (A0.map (residue O)) = a := by
        rw [← hd]; ext a1 a2; simp [A0, Finsupp.sum, Matrix.sum_apply, hs]
      have hcast : ∀ a : ZMod p, residue O ((a.val : ℕ) : O) = algebraMap (ZMod p) k a := fun a => by
        rw [map_natCast]; show ((a.val : ℕ) : k) = ZMod.castHom (dvd_refl p) k a
        rw [ZMod.castHom_apply, ZMod.natCast_val]
      have e2 : (T0.map (residue O)) = Finsupp.linearCombination k (w i) c := by
        ext a1 a2
        simp only [T0, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, hs,
          Finsupp.linearCombination_apply, Finsupp.sum, w, Y1, hcast]
      have h0 : (residue O).mapMatrix (Z - A0 - T0) = 0 := by
        rw [map_sub, map_sub]
        change Z.map (residue O) - A0.map (residue O) - T0.map (residue O) = 0
        rw [e1, e2, ← hat]; abel
      have := congrFun (congrFun h0 a') c'
      simpa using this
    have := Submodule.add_mem _ (Submodule.add_mem _ hrest hA0) hT0
    rwa [show Z - A0 - T0 + A0 + T0 = Z by abel] at this
  have hfg : M.FG := IsNoetherian.noetherian M
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg (IsLocalRing.maximalIdeal_le_jacobson _) ?_
  have hβtop : (Ideal.span {β} • ⊤ : Submodule B (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) ≤ N ⊔ maximalIdeal B • M :=
    beta_top_le (p := p) (Γs : Set (𝔾 p)) ρ fun a c => by
      have h2 : β • (Matrix.single a c (1 : O)).map (algebraMap O B) ∈ N ⊔ maximalIdeal B • M :=
        key (Matrix.single a c 1)
      rwa [single_map] at h2
  refine sup_le ?_ hβtop
  rw [Submodule.span_le]
  rintro _ ⟨g, hg, rfl⟩
  have e : (ρ g).map (algebraMap O B) = xM hβ (ρ g) (y i g) - (yB hβ (y i g) - 1) := by simp [xM]
  simp only [SetLike.mem_coe]
  rw [e]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨g, hg, rfl⟩))
    (hβtop (mem_beta_top (matrixLift_sub_one_mem hβ (hres i g hg))))

end Span2
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
