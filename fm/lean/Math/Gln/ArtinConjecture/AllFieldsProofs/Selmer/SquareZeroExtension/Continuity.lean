import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.SetTheoreticLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroMatrixContinuity
open ArtinSoluble IsLocalRing

theorem entry_mem_of_smul {A : Type} [CommRing A] {n : ℕ} (I : Ideal A) (N : Submodule A (Matrix (Fin n) (Fin n) A))
    {M : Matrix (Fin n) (Fin n) A} (h : M ∈ I • N) (i j : Fin n) : M i j ∈ I :=
  Submodule.smul_induction_on h (fun _ ha x _ => I.mul_mem_right (x i j) ha) fun _ _ hx hy => I.add_mem hx hy

theorem mem_smul_top_of_entry {A : Type} [CommRing A] {n : ℕ} (I : Ideal A) {M : Matrix (Fin n) (Fin n) A}
    (h : ∀ i j, M i j ∈ I) : M ∈ I • (⊤ : Submodule A (Matrix (Fin n) (Fin n) A)) := by
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have e : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : A) := by simp [Matrix.smul_single]
  rw [e]
  exact Submodule.smul_mem_smul (h i j) Submodule.mem_top

theorem jacobson_pow_le_map {B D : Type} [CommRing B] [CommRing D] [IsLocalRing B] (f : B →+* D)
    (hf : Function.Surjective f) (j : ℕ) : Ring.jacobson D ^ j ≤ (Ring.jacobson B ^ j).map f := by
  rw [Ideal.map_pow, IsLocalRing.ringJacobson_eq_maximalIdeal B]
  refine Ideal.pow_right_mono ?_ j
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective f hf (maximalIdeal.isMaximal B) with h | h
  · rw [h]; exact le_top
  · rw [Ring.jacobson_eq_sInf_isMaximal]; exact sInf_le h

theorem cont_add {B D G : Type} [CommRing B] [CommRing D] [IsLocalRing B] [TopologicalSpace G] {n : ℕ} (f : B →+* D)
    (hf : Function.Surjective f) (ι : D →+ B) (hι : ∀ b, ι (f b) = b * ι 1) {X : G → Matrix (Fin n) (Fin n) B}
    (hX : IsCont B X) {k : G → Matrix (Fin n) (Fin n) D} (hk : IsCont D k) : IsCont B (fun g => X g + (k g).map ι) := by
  obtain ⟨NX, -, -, hX⟩ := hX
  obtain ⟨Nk, -, -, hk⟩ := hk
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun j t => ?_⟩
  filter_upwards [hX j t, hk j t] with s h1 h2
  refine mem_smul_top_of_entry _ fun a b => ?_
  have e1 : (X s - X t) a b ∈ Ring.jacobson B ^ j := entry_mem_of_smul _ NX h1 a b
  have e2 : ι ((k s - k t) a b) ∈ Ring.jacobson B ^ j := by
    obtain ⟨y, hy, hyf⟩ := (Ideal.mem_map_iff_of_surjective f hf).1
      (jacobson_pow_le_map f hf j (entry_mem_of_smul _ Nk h2 a b))
    rw [← hyf, hι]
    exact Ideal.mul_mem_right _ _ hy
  convert add_mem e1 e2 using 1
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, map_sub]
  ring

theorem ext_linear {L U D B : Type} [CommRing L] [CommRing U] [CommRing D] [CommRing B] [Algebra L U] [Algebra L B]
    {m : ℕ} {π : MvPowerSeries (Fin m) L →+* U} {φ : U →+* D} {t : MvPowerSeries (Fin m) L → D} {u : D}
    {q : B →ₐ[L] U} {ψ : MvPowerSeries (Fin m) L →ₐ[L] B} {ι : D →+ B} (hB : ArtinAllFieldsProofs.SquareZeroLiftDefects.IsExt π φ t u q ψ ι)
    (hπ : Function.Surjective π) (b : B) : ι (φ (q b)) = b * ι 1 := by
  obtain ⟨r, hr⟩ := hπ (q b)
  obtain ⟨a, ha⟩ := (hB.ker (b - ψ r)).1 (by rw [map_sub, hB.comp, hr, sub_self])
  have e : b = ψ r + ι a := by rw [← ha]; ring
  conv_rhs => rw [e, add_mul, hB.smul, hB.sq, add_zero, mul_one, hr]

end ArtinAllFieldsProofs.SquareZeroMatrixContinuity
