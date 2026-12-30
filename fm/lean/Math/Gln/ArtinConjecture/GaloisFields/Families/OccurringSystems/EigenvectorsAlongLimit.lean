import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter Topology ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenLimitMap
variable {B : Base} {D : Datum B} {c : Coef B}

theorem bd_of_pos {L : Type} [Field L] (y : bT D c →+* L) (rk : ℕ → ℕ) (h : 0 < rankAtPoint y rk) : Bd y rk := by
  by_cases hex : ∃ r, y (ind {n | rk n = r}) = 1
  · have e : rankAtPoint y rk = Nat.find hex := dif_pos hex
    unfold Bd; rw [e]; exact Nat.find_spec hex
  · rw [show rankAtPoint y rk = 0 from dif_neg hex] at h; exact absurd h (lt_irrefl 0)

theorem mulVec_mem_cycles_at_point {H : Type} (C : Cx D c H) {L : Type} [Field L] (y : bT D c →+* L) (t : bT D c) (i : ℕ)
    (x : Fin (rankAtPoint y (fun n => C.rk n i)) → L) (hx : x ∈ CyclesAtPoint₂ y C.rk C.d i) :
    (matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) *ᵥ x ∈ CyclesAtPoint₂ y C.rk C.d i := by
  rcases Nat.eq_zero_or_pos (rankAtPoint y (fun n => C.rk n (i + 1))) with h1 | h1
  · rw [CyclesAtPoint₂, LinearMap.mem_ker]
    funext a
    exact absurd (a.isLt.trans_eq h1) (Nat.not_lt_zero _)
  rcases Nat.eq_zero_or_pos (rankAtPoint y (fun n => C.rk n i)) with h0 | h0
  · have e : ((matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) *ᵥ x) = 0 := funext fun a => absurd (a.isLt.trans_eq h0) (Nat.not_lt_zero _)
    rw [e]; exact zero_mem _
  have b0 := bd_of_pos y _ h0
  have b1 := bd_of_pos y _ h1
  have hd : (matrixFamilyAtPoint y fun n => C.d n i) *ᵥ x = 0 := hx
  rw [CyclesAtPoint₂, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← matrixAtPoint_mul y b0 b0 b1]
  rw [show (fun n => C.d n i * C.opT n (t.at n) i) = fun n => C.opT n (t.at n) (i + 1) * C.d n i from
    funext fun n => C.opT_isChain n (t.at n) i, matrixAtPoint_mul y b0 b1 b1, ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_zero]

theorem sub_closed {L : Type} [Field L] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L] {m : ℕ}
    (W : Submodule L (Fin m → L)) : IsClosed (W : Set (Fin m → L)) := by
  let g : (Fin m → L) →ₗ[L] (Fin (Module.finrank L ((Fin m → L) ⧸ W)) → L) :=
    (Module.finBasis L ((Fin m → L) ⧸ W)).equivFun.toLinearMap ∘ₗ W.mkQ
  have e : (W : Set (Fin m → L)) = g ⁻¹' {0} := by
    ext v
    simp [g, Submodule.Quotient.mk_eq_zero]
  rw [e]
  exact isClosed_singleton.preimage (LinearMap.continuous_on_pi g)

theorem lim_mem {m : ℕ} (W : Submodule (Ql B.p) (Fin m → Ql B.p)) (a : ℕ → Fin m → Ql B.p) (b : ℕ → Fin m → Ql B.p)
    (a0 v : Fin m → Ql B.p) (hb : ∀ n, b n ∈ W) (ha : ∀ᶠ n in NatHyperfilter₂, a n = a0)
    (hl : Tendsto (fun n => a n + b n) NatHyperfilter₂ (𝓝 v)) : v - a0 ∈ W := by
  have h2 : Tendsto (fun n => a0 + b n) NatHyperfilter₂ (𝓝 v) := hl.congr' (ha.mono fun n hn => by rw [hn])
  have h3 : Tendsto b NatHyperfilter₂ (𝓝 (v - a0)) := by simpa using h2.sub_const a0
  exact (sub_closed W).mem_of_tendsto h3 (Eventually.of_forall hb)

theorem iterate {L V V' : Type} [Field L] [AddCommGroup V] [Module L V] [AddCommGroup V'] [Module L V'] (ι : V →ₗ[L] V')
    (M : Module.End L V) (A : Module.End L V') (Z : Submodule L V) (W : Submodule L V') (hM : ∀ z ∈ Z, M z ∈ Z)
    (hA : ∀ w ∈ W, A w ∈ W) (h : ∀ z ∈ Z, ι (M z) - A (ι z) ∈ W) (s : L) (x : V) (hx : x ∈ Z) (k : ℕ) :
    ((M - s • (1 : Module.End L V)) ^ k) x ∈ Z ∧
      ι (((M - s • (1 : Module.End L V)) ^ k) x) - ((A - s • (1 : Module.End L V')) ^ k) (ι x) ∈ W := by
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    obtain ⟨hz, hw⟩ := ih
    rw [pow_succ' (M - s • (1 : Module.End L V)), pow_succ' (A - s • (1 : Module.End L V'))]
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    set z := ((M - s • (1 : Module.End L V)) ^ k) x
    set u := ((A - s • (1 : Module.End L V')) ^ k) (ι x)
    refine ⟨sub_mem (hM z hz) (Z.smul_mem s hz), ?_⟩
    have e : ι (M z) - s • ι z - (A u - s • u) = (ι (M z) - A (ι z)) + A (ι z - u) - s • (ι z - u) := by
      rw [map_sub, smul_sub]; abel
    rw [e]
    exact sub_mem (add_mem (h z hz) (hA _ hw)) (W.smul_mem s hw)

end ArtinGaloisProofs.GenEigenLimitMap
