import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EigenclassSpecialization.SpecialFibre
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EigenclassSpecialization.ReducedSpan
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.CommutingStableLattice

def CEs {Λ F : Type} [CommRing Λ] [Field F] (y : Λ →+* F) {r0 r1 r2 : ℕ} (D0 : Matrix (Fin r1) (Fin r0) Λ)
    (D1 : Matrix (Fin r2) (Fin r1) Λ) {κ : Type} (T : κ → Matrix (Fin r1) (Fin r1) Λ) (μ : κ → Λ) : Set (Fin r1 → F) :=
  {v | D1.map y *ᵥ v = 0 ∧ ∀ k, ∃ n : ℕ, ((T k).map y - y (μ k) • (1 : Matrix (Fin r1) (Fin r1) F)) ^ n *ᵥ v ∈
    LinearMap.range (D0.map y).mulVecLin}

section gen
variable {Λ : Type} [CommRing Λ]

theorem map_shift {S : Type} [CommRing S] (f : Λ →+* S) {r : ℕ} (X : Matrix (Fin r) (Fin r) Λ) (c : Λ) :
    (X - c • (1 : Matrix (Fin r) (Fin r) Λ)).map f = X.map f - f c • (1 : Matrix (Fin r) (Fin r) S) := by
  rw [Matrix.map_sub, Matrix.map_smul', Matrix.map_one f f.map_zero f.map_one]
  all_goals intro a₁ a₂; simp

theorem map_pow' {S : Type} [CommRing S] (f : Λ →+* S) {r : ℕ} (X : Matrix (Fin r) (Fin r) Λ) (m : ℕ) :
    (X ^ m).map f = X.map f ^ m := map_pow f.mapMatrix X m

theorem shift_chain0 {r0 r1 : ℕ} (D0 : Matrix (Fin r1) (Fin r0) Λ) (X : Matrix (Fin r1) (Fin r1) Λ) (c : Λ)
    (h : ∃ X0 : Matrix (Fin r0) (Fin r0) Λ, X * D0 = D0 * X0) :
    ∃ X0 : Matrix (Fin r0) (Fin r0) Λ, (X - c • (1 : Matrix (Fin r1) (Fin r1) Λ)) * D0 = D0 * X0 := by
  obtain ⟨X0, h⟩ := h
  exact ⟨X0 - c • 1, by rw [Matrix.sub_mul, Matrix.mul_sub, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]⟩

theorem shift_chain1 {r1 r2 : ℕ} (D1 : Matrix (Fin r2) (Fin r1) Λ) (X : Matrix (Fin r1) (Fin r1) Λ) (c : Λ)
    (h : ∃ X2 : Matrix (Fin r2) (Fin r2) Λ, D1 * X = X2 * D1) :
    ∃ X2 : Matrix (Fin r2) (Fin r2) Λ, D1 * (X - c • (1 : Matrix (Fin r1) (Fin r1) Λ)) = X2 * D1 := by
  obtain ⟨X2, h⟩ := h
  exact ⟨X2 - c • 1, by rw [Matrix.sub_mul, Matrix.mul_sub, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]⟩

theorem pow_chain0 {r0 r1 : ℕ} (D0 : Matrix (Fin r1) (Fin r0) Λ) (X : Matrix (Fin r1) (Fin r1) Λ)
    (h : ∃ X0 : Matrix (Fin r0) (Fin r0) Λ, X * D0 = D0 * X0) (m : ℕ) :
    ∃ X0 : Matrix (Fin r0) (Fin r0) Λ, X ^ m * D0 = D0 * X0 := by
  obtain ⟨X0, h⟩ := h
  refine ⟨X0 ^ m, ?_⟩
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

variable {F : Type} [Field F] (f : Λ →+* F)

theorem ker_stable_of_intertwine {r1 r2 : ℕ} (D1 : Matrix (Fin r2) (Fin r1) Λ) (X : Matrix (Fin r1) (Fin r1) Λ)
    (h : ∃ X2 : Matrix (Fin r2) (Fin r2) Λ, D1 * X = X2 * D1) :
    Stab (LinearMap.ker (D1.map f).mulVecLin) (X.map f) := by
  obtain ⟨X2, h⟩ := h
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

theorem range_stable_of_intertwine {r0 r1 : ℕ} (D0 : Matrix (Fin r1) (Fin r0) Λ) (X : Matrix (Fin r1) (Fin r1) Λ)
    (h : ∃ X0 : Matrix (Fin r0) (Fin r0) Λ, X * D0 = D0 * X0) :
    Stab (LinearMap.range (D0.map f).mulVecLin) (X.map f) := by
  obtain ⟨X0, h⟩ := h
  rintro _ ⟨w, rfl⟩
  refine ⟨X0.map f *ᵥ w, ?_⟩
  simp only [Matrix.mulVecLin_apply]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, h]

end gen

section val
variable {Λ : Type} [CommRing Λ] [IsDomain Λ] (V : ValuationSubring (FractionRing Λ))
  (hV : ∀ a, algebraMap Λ (FractionRing Λ) a ∈ V)

def toValuationRingHom : Λ →+* V where
  toFun a := ⟨algebraMap Λ (FractionRing Λ) a, hV a⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem vectorCoeToField_mulVec {m m' : ℕ} (X : Matrix (Fin m') (Fin m) Λ) (w : Fin m → V) :
    vectorCoeToField V (X.map (toValuationRingHom V hV) *ᵥ w) = X.map (algebraMap Λ (FractionRing Λ)) *ᵥ vectorCoeToField V w := by
  funext i
  show V.subtype ((X.map (toValuationRingHom V hV) *ᵥ w) i) = _
  rw [RingHom.map_mulVec, Matrix.map_map]
  rfl

theorem vectorReduction_mulVec {L : Type} [Field L] (ρ : V →+* L) (y : Λ →+* L) (hρ : ∀ a, ρ (toValuationRingHom V hV a) = y a)
    {m m' : ℕ} (X : Matrix (Fin m') (Fin m) Λ) (w : Fin m → V) :
    vectorReduction V ρ (X.map (toValuationRingHom V hV) *ᵥ w) = X.map y *ᵥ vectorReduction V ρ w := by
  funext i
  show ρ ((X.map (toValuationRingHom V hV) *ᵥ w) i) = _
  rw [RingHom.map_mulVec, Matrix.map_map]
  have : (⇑ρ ∘ ⇑(toValuationRingHom V hV)) = ⇑y := funext hρ
  rw [this]
  rfl

theorem vectorCoeToField_eq_zero {m : ℕ} (w : Fin m → V) (h : vectorCoeToField V w = 0) : w = 0 :=
  funext fun i => Subtype.ext (congrFun h i)

end val

theorem eigenclass_specialization_over_valuationRing {Λ L : Type} [CommRing Λ] [IsDomain Λ] [Field L] (y : Λ →+* L)
    (V : ValuationSubring (FractionRing Λ)) (hV : ∀ a, algebraMap Λ (FractionRing Λ) a ∈ V) (ρ : V →+* L)
    (hρ : ∀ a, ρ ⟨algebraMap Λ (FractionRing Λ) a, hV a⟩ = y a) {r0 r1 r2 : ℕ}
    (D0 : Matrix (Fin r1) (Fin r0) Λ) (D1 : Matrix (Fin r2) (Fin r1) Λ) {κ : Type}
    (T : κ → Matrix (Fin r1) (Fin r1) Λ) (μ : κ → Λ) (N : Matrix (Fin r1) (Fin r1) Λ) (σ : L)
    (h01 : D1 * D0 = 0)
    (hT : ∀ k, (∃ T0 : Matrix (Fin r0) (Fin r0) Λ, T k * D0 = D0 * T0) ∧
      ∃ T2 : Matrix (Fin r2) (Fin r2) Λ, D1 * T k = T2 * D1)
    (hN0 : ∃ N0 : Matrix (Fin r0) (Fin r0) Λ, N * D0 = D0 * N0)
    (hcomm : ∀ k l v, D1.map y *ᵥ v = 0 →
      (T k * T l - T l * T k).map y *ᵥ v ∈ LinearMap.range (D0.map y).mulVecLin)
    (hgen : ∃ v ∈ CEs (algebraMap Λ (FractionRing Λ)) D0 D1 T μ,
      v ∉ LinearMap.range (D0.map (algebraMap Λ (FractionRing Λ))).mulVecLin)
    (hNK : ∀ v ∈ CEs (algebraMap Λ (FractionRing Λ)) D0 D1 T μ, N.map (algebraMap Λ (FractionRing Λ)) *ᵥ v ∈
      LinearMap.range (D0.map (algebraMap Λ (FractionRing Λ))).mulVecLin)
    (hσ : ∀ v ∈ CEs y D0 D1 T μ, N.map y *ᵥ v - σ • v ∈ LinearMap.range (D0.map y).mulVecLin) : σ = 0 := by
  classical
  by_contra hσ0
  set K := FractionRing Λ
  set φ := algebraMap Λ K
  set φV := toValuationRingHom V hV
  have hρ' : ∀ a, ρ (φV a) = y a := hρ
  set A0 : κ → Matrix (Fin r1) (Fin r1) Λ := fun k => T k - μ k • 1 with hA0
  have hA0c0 : ∀ k m, ∃ X0 : Matrix (Fin r0) (Fin r0) Λ, (A0 k) ^ m * D0 = D0 * X0 := fun k m =>
    pow_chain0 D0 _ (shift_chain0 D0 (T k) (μ k) (hT k).1) m
  have hA0c1 : ∀ k, ∃ X2 : Matrix (Fin r2) (Fin r2) Λ, D1 * A0 k = X2 * D1 := fun k =>
    shift_chain1 D1 (T k) (μ k) (hT k).2
  set BK := LinearMap.range (D0.map φ).mulVecLin with hBK
  set Z := LinearMap.ker (D1.map y).mulVecLin with hZdef
  set Bs := LinearMap.range (D0.map y).mulVecLin with hBs
  set U := RedSpan V ρ BK with hUdef
  set A : κ → Matrix (Fin r1) (Fin r1) L := fun k => (A0 k).map y with hAdef
  have hgenU : ∀ X : Matrix (Fin r1) (Fin r1) Λ, (∃ X0 : Matrix (Fin r0) (Fin r0) Λ, X * D0 = D0 * X0) →
      Stab U (X.map y) := by
    intro X hX
    have hsp : U ≤ U.comap (X.map y).mulVecLin := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      show (X.map y).mulVecLin (vectorReduction V ρ w) ∈ U
      rw [Matrix.mulVecLin_apply, ← vectorReduction_mulVec V hV ρ y hρ']
      refine Submodule.subset_span ⟨X.map φV *ᵥ w, ?_, rfl⟩
      show vectorCoeToField V (X.map φV *ᵥ w) ∈ BK
      rw [vectorCoeToField_mulVec]
      exact range_stable_of_intertwine φ D0 X hX _ hw
    intro w hw
    exact hsp hw
  have hA0c0' : ∀ k, ∃ X0 : Matrix (Fin r0) (Fin r0) Λ, A0 k * D0 = D0 * X0 := fun k => by
    simpa using hA0c0 k 1
  have hZ : ∀ k, Stab Z (A k) := fun k => ker_stable_of_intertwine y D1 (A0 k) (hA0c1 k)
  have hB : ∀ k, Stab Bs (A k) := fun k => range_stable_of_intertwine y D0 (A0 k) (hA0c0' k)
  have hU : ∀ k, Stab U (A k) := fun k => hgenU (A0 k) (hA0c0' k)
  have hBU : Bs ≤ U := by
    rw [hBs, Matrix.range_mulVecLin]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, rfl⟩
    refine Submodule.subset_span ⟨fun i => φV (D0 i c), ?_, ?_⟩
    · show (fun i => φ (D0 i c)) ∈ BK
      rw [hBK, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨c, rfl⟩
    · funext i
      exact hρ' _
  have hc : ∀ k l, CommuteModulo Z Bs (A k) (A l) := by
    intro k l v hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
    simp only [hAdef]
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub (⇑y) (map_sub y)]
    have e : A0 k * A0 l - A0 l * A0 k = T k * T l - T l * T k := by
      simp only [hA0, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_sub]
      rw [smul_smul, smul_smul, mul_comm (μ k) (μ l)]
      abel
    rw [e]
    exact hcomm k l v (LinearMap.mem_ker.mp hv)
  have hNU : Stab U (N.map y) := hgenU N hN0
  have hN : ∀ a ∈ Z, (∀ k, ∃ m : ℕ, A k ^ m *ᵥ a ∈ Bs) → N.map y *ᵥ a - σ • a ∈ Bs := by
    intro a ha hk
    refine hσ a ⟨LinearMap.mem_ker.mp ha, fun k => ?_⟩
    obtain ⟨m, hm⟩ := hk k
    refine ⟨m, ?_⟩
    rw [← map_shift]
    exact hm
  have key : ∀ u : Fin r1 → V, vectorCoeToField V u ∈ CEs φ D0 D1 T μ → vectorReduction V ρ u ∈ U := by
    intro u hu
    refine mem_of_scalar Z Bs U A hZ hB hU hBU hc (N.map y) hNU σ hσ0 hN _ ?_ ?_ ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← vectorReduction_mulVec V hV ρ y hρ']
      have h0 : D1.map φV *ᵥ u = 0 := by
        have := hu.1
        rw [← vectorCoeToField_mulVec V hV] at this
        exact vectorCoeToField_eq_zero V _ this
      rw [h0]
      funext i
      simp [vectorReduction]
    · intro k
      obtain ⟨m, hm⟩ := hu.2 k
      refine ⟨m, ?_⟩
      rw [show A k ^ m = ((A0 k) ^ m).map y from (map_pow' y _ m).symm, ← vectorReduction_mulVec V hV ρ y hρ']
      refine Submodule.subset_span ⟨_, ?_, rfl⟩
      show vectorCoeToField V (((A0 k) ^ m).map φV *ᵥ u) ∈ BK
      rw [vectorCoeToField_mulVec, map_pow', map_shift]
      exact hm
    · rw [← vectorReduction_mulVec V hV ρ y hρ']
      refine Submodule.subset_span ⟨_, ?_, rfl⟩
      show vectorCoeToField V (N.map φV *ᵥ u) ∈ BK
      rw [vectorCoeToField_mulVec]
      exact hNK _ hu
  obtain ⟨v0, hv0, hv0B⟩ := hgen
  set S := BK ⊔ Submodule.span K {v0} with hS
  have hSCE : ∀ z ∈ S, z ∈ CEs φ D0 D1 T μ := by
    intro z hz
    obtain ⟨b, hb, c, hc', rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hc'
    obtain ⟨w, rfl⟩ := hb
    refine ⟨?_, fun k => ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv0.1, smul_zero, add_zero, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, ← Matrix.map_mul, h01, Matrix.map_zero _ (map_zero φ), Matrix.zero_mulVec]
    · obtain ⟨m, hm⟩ := hv0.2 k
      refine ⟨m, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      refine BK.add_mem ?_ (BK.smul_mem t hm)
      rw [← map_shift, ← map_pow']
      exact range_stable_of_intertwine φ D0 _ (hA0c0 k m) _ ⟨w, rfl⟩
  have hlt : BK < S := lt_of_le_of_ne le_sup_left fun h =>
    hv0B (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v0))
  have h1 : Module.finrank K BK < Module.finrank K S := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : Module.finrank K S ≤ Module.finrank L (RedSpan V ρ S) := le_finrank_redSpan V ρ S
  have h3 : RedSpan V ρ S ≤ U := Submodule.span_le.mpr (by
    rintro _ ⟨w, hw, rfl⟩
    exact key w (hSCE _ hw))
  have h4 : Module.finrank L (RedSpan V ρ S) ≤ Module.finrank L U := Submodule.finrank_mono h3
  have h5 : Module.finrank L U ≤ Module.finrank K BK := finrank_redSpan_le V ρ BK
  omega

end ArtinGaloisProofs.CommutingStableLattice
