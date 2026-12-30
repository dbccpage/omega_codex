import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.ModelDeterminant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Koszul
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.Expansion
noncomputable section
namespace ArtinSoluble.L.Rep
open Matrix Lines IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν R} {ℓ : ι → ν → R}

variable (K S) in
structure Tame : Prop where
  odd : p ≠ 2
  complex : TotallyComplex K.toSubgroup
  level : IsLevel K S
  tame : (S \ pPlaces p).Nonempty

theorem Regular.toTame (h : Regular A W S) : Tame K S := ⟨h.odd, h.complex, h.level, h.tame⟩

theorem GModel.exists_map (hT : IsLevel K T) (hZ : IsStable K Z) (hZT : Z ⊆ T) (hW : W.IsRep A T) (M : GModel A W T Z κ)
    {A' R' : Type} [CommRing A'] [CA.IsCNL A'] [CommRing R'] [Algebra A' R'] (j : A →+* A') [IsLocalHom j] (f : R →+* R')
    (h : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) :
    ∃ M' : GModel A' (W.map f) T Z κ, ∀ c, M'.det (Chain.map f ∘ c) = f (M.det c) := by
  algebraize [f, j, f.comp (algebraMap A R)]
  have : IsScalarTower A R R' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A A' R' := .of_algebraMap_eq h
  refine ⟨⟨M.z, M.mem, M.n, M.B.map f, fun t => (M.u t).map f,
    (hW.base R').presents_H1_extend A' hT.toIsPrimeSet hZ (M.presents.base_symbol R')⟩, fun c => ?_⟩
  rw [GModel.det, GModel.det, f.map_det]; congr 1; ext (i | i) j
  exacts [rfl, congrFun (PluckerModels.row_map f (c i)) j]

variable [IsLocalRing R] (hS : Tame K S) (hQ : IsNew K S Q)
include hS hQ

theorem exists_koszul (hW : W.IsRep A (S ∪ primes K Q)) {X Y : ι → R}
    (hℓ : ∀ i, IsLineMat (W (inK K (Q i).τ)) (W (inK K (Q i).φ)) (ℓ i) (X i) (Y i)) {z} (hz : z ∈ S \ pPlaces p) :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n ⊕ Fin (half K ν) ⊕ ι) R) (s f : Matrix ι (Fin n ⊕ Fin (half K ν) ⊕ ι) R) (u : _)
      (H : Matrix (ι ⊕ ι) (Fin n ⊕ ι) R),
      Presents (W.H1 A (S ∪ primes K Q) (S \ pPlaces p)) (fromRows B (diagonal X * f + diagonal Y * s)) u ∧
      fromRows s f = singularFiniteMatrix K.toSubgroup Q ℓ (fun g => u (z, g • z)) + H * fromRows B (diagonal X * f + diagonal Y * s) ∧
      ∀ M : GModel A W (S ∪ primes K Q) ((S ∪ primes K Q) \ pPlaces p) (Fin (half K ν)), ∃ v : Rˣ, ∀ c, (∀ k, c k ∈ cycles W) →
        M.det c = v * (fromRows B (fromRows (.of fun k => (c k).sum fun g a => a ᵥ* u (z, g • z))
          (diagonal X * f + diagonal Y * s))).det := by
  obtain ⟨n, B, s, f, u, P, hC⟩ :=
    PluckerModels.exists_hasModel (κ := Fin (half K ν)) hℓ (PluckerModels.defect hS.complex hS.level hz) hW hQ (Fintype.card_fin _)
  obtain ⟨H, hH⟩ := DetForm.exists_eq_mul (B := fromRows B (diagonal X * f + diagonal Y * s))
    (A := fromRows s f - singularFiniteMatrix K Q ℓ fun g => u (z, g • z)) (by
      rw [DetForm.act_sub, sub_eq_zero]
      exact (hC _ _ (DetForm.act_univ_self _)).trans (mvec_singularFiniteMatrix _ _).symm)
  refine ⟨n, B, s, f, u, H, P, by rw [← hH, add_sub_cancel], fun M => ?_⟩
  have st := PluckerModels.stable_tame hS.level
  obtain ⟨v, P', hv⟩ := PluckerModels.strict hℓ P hC st hz hW (hQ.anti fun _ a => a.1) rfl
  rw [PluckerModels.tame_union hS.level hQ] at P'
  refine (PluckerModels.det_eq (PluckerModels.stable_tame (hS.level.union (isPrimeSet_primes K Q))) M P' (z := z) ⟨.inl hz.1, hz.2⟩
    (.ofBijective (Sum.elim (Sum.map (Sum.map id .inr) id) fun i => .inl (.inr (.inl i)))
      (by simp [Function.Bijective, Function.Injective, Function.Surjective]))).imp fun w hw c hc => ?_
  refine (hw c (fun k => PluckerModels.closed_of_mem (hc k)) _ ⟨?_, fun N _ _ x hx k => ?_⟩).trans
    (congrArg _ (C.Gal.Koszul₄.det_strict B (.of fun k => PluckerModels.row z u (c k)) s f X Y))
  · rintro ((i | i) | i) <;> rfl
  let _ := Module.compHom N (algebraMap A R)
  have : IsScalarTower A R N := .of_algebraMap_smul fun _ _ => rfl
  simp only [PluckerModels.dot_row, fun g => hv N x hx (z, _) ⟨hz, stable st g z hz⟩]
  rw [← PluckerModels.dot_row]; simp [dot_apply, Equiv.ofBijective]

theorem GModel.hasExpansion (hW : W.IsRep A (S ∪ primes K Q)) {X Y : ι → R}
    (hℓ : ∀ i, IsLineMat (W (inK K (Q i).τ)) (W (inK K (Q i).φ)) (ℓ i) (X i) (Y i))
    (M : GModel A W (S ∪ primes K Q) ((S ∪ primes K Q) \ pPlaces p) (Fin (half K ν)))
    {R' : Type} [CommRing R'] [Algebra A R'] (f : R →ₐ[A] R') (hf : ∀ i, f (X i) = 0 ∧ f (Y i) = 0) :
    ∃ M' : LModel A (W.map f.toRingHom) S Q, ∀ c, (∀ k, c k ∈ cycles W) →
      Expansion.HasExpansion f.toRingHom (M.det c) X Y (M'.num Q (fun i => f ∘ ℓ i) (Chain.map f.toRingHom ∘ c)) := by
  obtain ⟨z, hz⟩ := hS.tame
  obtain ⟨n, B, s, t, u, H, P, hH, hM⟩ := exists_koszul hS hQ hW hℓ hz
  obtain ⟨v, hv⟩ := hM M
  have ker (N : Type) [AddCommGroup N] [Module R' N] (x : _ → N) :
      mvec ((fromRows B (diagonal X * t + diagonal Y * s)).map f) x = 0 ↔ mvec (B.map f) x = 0 := by
    rw [fromRows_map, rows_eq_zero]; simp [mvec, hf]
  have P' : Presents ((W.map f.toRingHom).H1 A (S ∪ primes K Q) (S \ pPlaces p)) (B.map f) fun t => (u t).map f.toRingHom := by
    intro N _ _ _ _
    let _ := f.toRingHom.toAlgebra
    have : IsScalarTower A R R' := .of_algHom f
    simp only [← ker]; exact P.base_symbol R' N
  obtain ⟨M₁, h₁⟩ := PluckerModels.exists_model P' hz (.refl _)
  refine (PluckerModels.exists_mul (PluckerModels.stable_tame hS.level) M₁ (v.isUnit.map f)).imp fun M' h' c hc =>
    ⟨1, fun J => v * (fromRows B (fromRows (.of fun k => PluckerModels.row z u (c k)) (.of (J.piecewise t s)))).det, by simp, ?_, fun J => ?_⟩
  · rw [one_mul, hv c hc, PluckerModels.det_comb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ => (mul_assoc ..).symm
  rw [map_one, one_mul, GModel.num, h', map_mul, RingHom.map_det]
  refine congrArg _ (h₁ _ _ ⟨fun _ => rfl, fun N _ _ x hx => ?_⟩).symm
  rintro (k | i)
  · exact congrArg (dot · x) (PluckerModels.row_map f.toRingHom (c k)).symm
  let _ := Module.compHom N f.toRingHom
  have e := congrArg (DetForm.act · x) hH
  rw [DetForm.act_add, DetForm.act_mul, show DetForm.act (fromRows B (diagonal X * t + diagonal Y * s)) x = 0 from (ker N x).2 hx,
    map_zero, add_zero] at e
  replace e := congrFun (e.trans (mvec_singularFiniteMatrix u x))
  rw [Sum.elim_inr, PluckerModels.row_single, ← dot_matVec]
  change dot (if i ∈ J then t i else s i) x = _
  split_ifs
  exacts [e (.inr i), e (.inl i)]

variable (hW : W.IsRep A S) (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0)
include hW hℓ

omit [IsLocalRing R] in
theorem nonempty_lModel : Nonempty (LModel A W S Q) := by
  obtain ⟨z, hz⟩ := hS.tame
  obtain ⟨n, B, s, f, H⟩ := PluckerModels.exists_hasModel (κ := Fin (half K ν)) (X := 0) (Y := 0) (W := W) (Q := Q) (ℓ := ℓ)
    (fun i => hW.unr _ (τ_mem_inertiaOff (hQ.deep i) (hQ.not_mem i)) ▸ hℓ i) (PluckerModels.defect hS.complex hS.level hz)
    (hW.mono Set.subset_union_left) hQ (Fintype.card_fin _)
  obtain ⟨u, P, -⟩ := H.congr (D' := B) fun N _ _ x => by simp [rows_eq_zero, mvec]
  exact ⟨z, hz, n, B, u, P⟩

theorem GModel.num_comp (e : κ ↪ ι) (M : LModel A W S Q) (M' : LModel A W S (Q ∘ e)) :
    ∃ v : Rˣ, ∀ c, (∀ k, c k ∈ cycles W) → ∀ J, M.num Q ℓ c (J.map e) = v * M'.num (Q ∘ e) (ℓ ∘ e) c J := by
  obtain ⟨M₁, h⟩ := PluckerModels.exists_comp (PluckerModels.stable_tame hS.level) hW hQ hℓ e M
  simp only [← h]
  exact PluckerModels.unique_num (PluckerModels.stable_tame hS.level) hW (hQ.comp e) (fun _ => hℓ _) M₁ M'

theorem GModel.num_level {P : κ → Marked p} (hP : IsNew K (S ∪ primes K Q) P) (M : LModel A W S Q)
    (M' : LModel A W (S ∪ primes K P) Q) : ∃ v : Rˣ, ∀ c, (∀ k, c k ∈ cycles W) →
      M'.num Q ℓ c = (v * ∏ i, (1 - W (inK K (P i).φ)).det) • M.num Q ℓ c := by
  have lQ := hS.level.union (isPrimeSet_primes K Q)
  have lP := hS.level.union (isPrimeSet_primes K P)
  have eT : (S ∪ primes K P ∪ primes K Q) \ (S ∪ primes K Q) = primes K P := by
    rw [Set.union_right_comm]; exact Set.ext fun w => ⟨fun a => a.1.resolve_left a.2, fun a => ⟨.inr a, hP.disjoint lQ.stable a⟩⟩
  obtain ⟨N, u, P', hu⟩ := Selmer.presents_level (v := fun i => (P i).w) (φ := fun i => inK K (P i).φ) lQ.stable
    (lP.union (isPrimeSet_primes K Q)).stable (PluckerModels.stable_tame hS.level) (fun _ a => .inl a.1)
    (Set.union_subset_union_left _ Set.subset_union_left) hS.tame (hW.mono Set.subset_union_left) (by rw [eT]; exact hP.isReps)
    (fun i => by rw [coe_φ (hP.deep i)]; exact (hP.deep i).isFrob) M.presents
  rw [eT, PluckerModels.tame_union hS.level (hP.anti Set.subset_union_left)] at P'
  obtain ⟨M₁, h⟩ := PluckerModels.exists_block (PluckerModels.stable_tame hS.level) M (Set.diff_subset_diff_left Set.subset_union_left) P' hu
  refine (PluckerModels.unique_num (PluckerModels.stable_tame lP) hW hQ hℓ M' M₁).imp fun v hv c hc => funext fun J => ?_
  rw [hv c hc, GModel.num, h, det_blockDiagonal, ← mul_assoc]; rfl

end ArtinSoluble.L.Rep
