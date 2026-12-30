import Gln.ArtinConjecture.GaloisFields.Families.ScalarAction.Eigenvectors
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HomotopyTransferScalarAction
open ArtinGalois.Fam

theorem h_eq {rk : ℕ → ℕ} {R S : Type} [CommRing R] [CommRing S] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}
    (q : R →+* S) {i : ℕ} (hq : ∀ j ≤ i, (d j).map q = 0) {t u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}
    (h : ChainHomotopic d t u) : (t i).map q = (u i).map q := by
  obtain ⟨h, h0, hs⟩ := h
  rw [← sub_eq_zero, ← Matrix.map_sub _ (map_sub q)]
  cases i with
  | zero => rw [h0, Matrix.map_mul, hq 0 le_rfl, Matrix.mul_zero]
  | succ i => rw [hs i, Matrix.map_add _ (map_add q), Matrix.map_mul, Matrix.map_mul, hq i (by omega), hq (i+1) le_rfl,
      Matrix.zero_mul, Matrix.mul_zero, add_zero]

theorem scalar_of_comm {n : ℕ} {S : Type} [CommRing S] {M : Matrix (Fin n) (Fin n) S} (i0 : Fin n)
    (h : ∀ N : Matrix (Fin n) (Fin n) S, N * M = M * N) : M = M i0 i0 • (1 : Matrix (Fin n) (Fin n) S) := by
  obtain ⟨a, rfl⟩ := Matrix.mem_range_scalar_of_commute_single fun i j _ => h (Matrix.single i j 1)
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply]

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {R : Type} [CommRing R] {σ : bS D c →+* R}
  {C : Cx D c H} {r : ℕ → ℕ} {K : Type} [Field K] {ρ : R →+* K} {y : bT D c →+* K} {e : List (bT D c × R)}
  {Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} {rD : ℕ → ℕ}
  {dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R} {f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R}
  {g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R}

theorem gB (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangedBoundaries₃ σ r ρ i) :
    (g i).map ρ *ᵥ x = 0 := by
  cases i with
  | zero => simp only [Cx.BaseChangedBoundaries₃, Submodule.mem_bot] at hx; rw [hx, mulVec_zero]
  | succ i =>
    obtain ⟨z, rfl⟩ := hx
    rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, ← hD.2.2.2.2.1 i, Matrix.map_mul,
      show (dD i).map ρ = 0 from Matrix.ext fun a b => hD.2.2.1 i a b, Matrix.zero_mul, zero_mulVec]

theorem fZ (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) {i : ℕ} (v : Fin (rD i) → K) :
    (f i).map ρ *ᵥ v ∈ C.BaseChangeCycles₂ σ r ρ i := by
  rw [Cx.BaseChangeCycles₂, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, hD.2.2.2.1 i, Matrix.map_mul,
    show (dD i).map ρ = 0 from Matrix.ext fun a b => hD.2.2.1 i a b, Matrix.mul_zero, zero_mulVec]

theorem gf1 (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) (i : ℕ) (v : Fin (rD i) → K) :
    (g i).map ρ *ᵥ ((f i).map ρ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Matrix.map_mul,
    h_eq ρ (fun j _ => Matrix.ext fun a b => hD.2.2.1 j a b) hD.2.2.2.2.2.1, Pi.one_apply,
    Matrix.map_one _ (map_zero ρ) (map_one ρ), one_mulVec]

theorem gz (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) {t u : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R}
    (h : ChainHomotopic (C.baseChangedDifferential σ r) t u) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) :
    (g i).map ρ *ᵥ ((t i).map ρ *ᵥ x) = (g i).map ρ *ᵥ ((u i).map ρ *ᵥ x) := by
  have := gB hD (mulVec_sub_mem_BR_of_chainHomotopic h hx)
  rwa [mulVec_sub, sub_eq_zero] at this

theorem gEp (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) :
    (g i).map ρ *ᵥ ((Ep i).map ρ *ᵥ x) = (g i).map ρ *ᵥ x := by
  rw [← gz hD hD.2.2.2.2.2.2 hx, Matrix.map_mul, ← mulVec_mulVec, gf1 hD]

theorem below (hE : C.IsIdempotentChainMapData σ r ρ y e Ep) (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) (hS : C.Simple D.β y) :
    ∀ i < D.β, rD i = 0 := by
  obtain ⟨hP, hy, -, -, -, -, -, -, -, hEG⟩ := hE
  intro i hi
  by_contra hne
  have hv : ∀ v : Fin (rD i) → K, v = 0 := fun v => by
    by_contra hv0
    refine hS.1 i hi ((occurs_iff_exists_genEigenvector_not_coboundary hP hy i).2 ⟨_, hEG i _ (fZ hD v), fun hB => hv0 ?_⟩)
    have := gB hD hB
    rwa [gEp hD (fZ hD v), gf1 hD] at this
  exact one_ne_zero (congrFun (hv fun _ => (1 : K)) ⟨0, Nat.pos_of_ne_zero hne⟩)

theorem rank_pos (hE : C.IsIdempotentChainMapData σ r ρ y e Ep) (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) (hS : C.Simple D.β y) :
    0 < rD D.β := by
  obtain ⟨hP, hy, hye, -, -, hEe, -, -, -, -⟩ := hE
  by_contra hne
  have h00 : rD D.β = 0 := by omega
  obtain ⟨x, hx, hxn⟩ := (occurs_iff_exists_genEigenvector_not_coboundary hP hy _).1 hS.2.1
  obtain ⟨z, hz, hzn, hze⟩ := eig_vec y hP hx hxn (e.map Prod.fst)
  have hop := opE_mulVec_sub_smul_mem_coboundaries y e (i := D.β) fun p hp => hze _ (List.mem_map_of_mem hp)
  rw [hye, one_smul] at hop
  have h1 := mulVec_sub_mem_BR_of_chainHomotopic (h_trans hD.2.2.2.2.2.2 hEe) hz.1
  rw [Matrix.map_mul, ← mulVec_mulVec] at h1
  have h2 : (g D.β).map ρ *ᵥ z = 0 := funext fun a => (Fin.cast h00 a).elim0
  rw [h2, mulVec_zero, zero_sub] at h1
  have := add_mem h1 hop
  rw [neg_add_eq_sub, sub_sub_cancel_left] at this
  exact hzn (by simpa using neg_mem this)

theorem pi_d (h0 : ∀ i < D.β, rD i = 0) : ∀ j ≤ D.β, (dD j).map (Ideal.Quotient.mk (firstDifferentialIdeal dD D.β)) = 0 := by
  intro j hj
  ext a b
  rcases hj.lt_or_eq with h | h
  · exact (Fin.cast (h0 j h) b).elim0
  · subst h
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨a, b, rfl⟩)

section phi
variable (f g) {S : Type} [CommRing S] (q : R →+* S)

def phi (b : ℕ) (t : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) : Matrix (Fin (rD b)) (Fin (rD b)) S :=
  (g b * t b * f b).map q

variable {f g} {q} {b : ℕ}

theorem phi_h (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) (hq : ∀ j ≤ b, (dD j).map q = 0)
    {t u : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (h : ChainHomotopic (C.baseChangedDifferential σ r) t u) : phi f g q b t = phi f g q b u :=
  h_eq q hq (h_phi hD.2.2.2.1 hD.2.2.2.2.1 h)

theorem phi_m (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) (hq : ∀ j ≤ b, (dD j).map q = 0)
    {t u : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (ht : IsChain (C.baseChangedDifferential σ r) t) (hu : IsChain (C.baseChangedDifferential σ r) u)
    (hc : ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Ep i * t i) (fun i => t i * Ep i)) :
    phi f g q b (fun i => t i * u i) = phi f g q b t * phi f g q b u :=
  ((Matrix.map_mul).symm.trans
    (h_eq q hq (phi_mul hD.2.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2.2 hD.2.2.2.2.2.1 ht hu hc))).symm

theorem phi_1 (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) (hq : ∀ j ≤ b, (dD j).map q = 0) : phi f g q b 1 = 1 := by
  rw [phi, Pi.one_apply, Matrix.mul_one]
  exact (h_eq q hq hD.2.2.2.2.2.1).trans (Matrix.map_one q (map_zero q) (map_one q))

theorem phi_eq_one_of_isMinimalModelOfSummand (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) (hq : ∀ j ≤ b, (dD j).map q = 0) : phi f g q b Ep = 1 :=
  (h_eq q hq (phi_E hD.2.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2.2 hD.2.2.2.2.2.1)).trans
    (Matrix.map_one q (map_zero q) (map_one q))

theorem phi_a (t u : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    phi f g q b (fun i => t i + u i) = phi f g q b t + phi f g q b u := by
  simp only [phi, Matrix.mul_add, Matrix.add_mul, Matrix.map_add _ (map_add q)]

theorem phi_s (a : R) (t : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    phi f g q b (fun i => a • t i) = q a • phi f g q b t := by
  simp only [phi, Matrix.mul_smul, Matrix.smul_mul, Matrix.map_smul' _ _ _ (map_mul q)]

theorem phi_scalar (hE : C.IsIdempotentChainMapData σ r ρ y e Ep) (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) (hq : ∀ j ≤ b, (dD j).map q = 0)
    (hsurj : Function.Surjective q)
    (hspan : ∀ M : Matrix (Fin (rD b)) (Fin (rD b)) R,
      M ∈ Submodule.span R (Set.range fun h : H => g b * C.hR σ r h b * f b))
    (i0 : Fin (rD b)) (t : bT D c) :
    phi f g q b (C.tR σ r t) = phi f g q b (C.tR σ r t) i0 i0 • (1 : Matrix (Fin (rD b)) (Fin (rD b)) S) := by
  obtain ⟨hP, -, -, -, -, -, hET, hEH, -, -⟩ := hE
  refine scalar_of_comm i0 fun N => ?_
  obtain ⟨M, rfl⟩ : ∃ M : Matrix (Fin (rD b)) (Fin (rD b)) R, M.map q = N :=
    ⟨fun a a' => (hsurj (N a a')).choose, Matrix.ext fun a a' => (hsurj (N a a')).choose_spec⟩
  induction hspan M using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    change phi f g q b (C.hR σ r h) * _ = _ * phi f g q b (C.hR σ r h)
    rw [← phi_m hD hq (isChain_hR hP h) (tR_c hP t) (hEH h), ← phi_m hD hq (tR_c hP t) (isChain_hR hP h) (hET t)]
    exact phi_h hD hq (hR_mul_tR_comm_homotopic hP h t)
  | zero => simp [Matrix.map_zero]
  | add a a' _ _ ha hb => rw [Matrix.map_add _ (map_add q), Matrix.add_mul, Matrix.mul_add, ha, hb]
  | smul a x _ hx => rw [Matrix.map_smul' _ _ _ (map_mul q), Matrix.smul_mul, Matrix.mul_smul, hx]

end phi

theorem val_eq (hE : C.IsIdempotentChainMapData σ r ρ y e Ep) (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) {b : ℕ} (i0 : Fin (rD b))
    (t : bT D c) (a : K) (hM : (g b * C.tR σ r t b * f b).map ρ = a • (1 : Matrix (Fin (rD b)) (Fin (rD b)) K)) :
    a = y t := by
  obtain ⟨hP, -, -, -, -, -, hET, -, -, hEG⟩ := hE
  have gT : ∀ {w : Fin (r b) → K}, w ∈ C.BaseChangeCycles₂ σ r ρ b →
      (g b).map ρ *ᵥ ((C.tR σ r t b).map ρ *ᵥ w) = a • ((g b).map ρ *ᵥ w) := by
    intro w hw
    have hz := chain_Z (tR_c hP t) hw
    have e1 := gz hD (hET t) hw
    simp only [Matrix.map_mul, ← mulVec_mulVec] at e1
    rw [gEp hD hz] at e1
    have e2 := gz hD (h_mul_left _ (tR_c hP t) hD.2.2.2.2.2.2) hw
    simp only [Matrix.map_mul, ← mulVec_mulVec] at e2
    rw [e1, ← e2, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hM, smul_mulVec, one_mulVec]
  let v : Fin (rD b) → K := fun _ => 1
  let w := (Ep b).map ρ *ᵥ ((f b).map ρ *ᵥ v)
  have hw : w ∈ C.GeneralizedEigenCycles σ r y ρ b := hEG _ _ (fZ hD v)
  have hgw : (g b).map ρ *ᵥ w = v := by simp only [w]; rw [gEp hD (fZ hD v), gf1 hD]
  have hk : ∀ k, (g b).map ρ *ᵥ (nR σ C r ρ y t b ^ k *ᵥ w) = (a - y t) ^ k • v := by
    intro k
    induction k with
    | zero => simp [hgw]
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, nR_mul, mulVec_sub, mulVec_smul, gT (nR_pow_mulVec_mem_cocycles y hP t k hw.1), ih, ← sub_smul,
        smul_smul, ← pow_succ']
  obtain ⟨k, hk'⟩ := hw.2 t
  have h2 := congrFun ((hk k).symm.trans (gB hD hk')) i0
  simp only [Pi.smul_apply, v, smul_eq_mul, mul_one, Pi.zero_apply] at h2
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h2)

end ArtinGaloisProofs.HomotopyTransferScalarAction
