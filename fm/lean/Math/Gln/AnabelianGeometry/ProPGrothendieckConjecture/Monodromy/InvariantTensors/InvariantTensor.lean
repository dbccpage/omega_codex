import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.Projector

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Matrix Finset Module
open scoped Kronecker
section
variable {R S n m a b : Type} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ρ d : n → R} {P : Matrix n m R} {Q : Matrix m n R}
def IsSubquotientCoordinates (ρ d : n → R) (P : Matrix n m R) (Q : Matrix m n R) : Prop := Q * P = 1 ∧ Q *ᵥ ρ = 0 ∧ d ᵥ* P = 0 ∧ ∃ e f, P * Q = 1 - vecMulVec e d - vecMulVec ρ f
theorem IsSubquotientCoordinates.mp (h : IsSubquotientCoordinates ρ d P Q) (ε : R →+* S) : IsSubquotientCoordinates (ε ∘ ρ) (ε ∘ d) (P.map ε) (Q.map ε) := ⟨by rw [← Matrix.map_mul, h.1, Matrix.map_one _ ε.map_zero ε.map_one], funext fun i => by rw [← ε.map_mulVec, h.2.1]; exact ε.map_zero,
  funext fun i => by rw [← ε.map_vecMul, h.2.2.1]; exact ε.map_zero, let ⟨e, f, o⟩ := h.2.2.2; ⟨ε ∘ e, ε ∘ f, by rw [← Matrix.map_mul, o]; ext; simp [vecMulVec_apply, one_apply]⟩⟩
theorem IsSubquotientCoordinates.cx (h : IsSubquotientCoordinates ρ d P Q) {Y : Matrix a n R} {X : Matrix n b R} (y : Y *ᵥ ρ = 0) (x : d ᵥ* X = 0) : Y * P * (Q * X) = Y * X := by
  obtain ⟨e, f, o⟩ := h.2.2.2
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, o]
  ext; simp [Matrix.sub_mul, Matrix.mul_sub, vecMulVec_mul, mul_vecMulVec, x, y, vecMulVec_apply]
variable (R) in
def SelectionMatrix₃ (c : m → n) (i : n) : Matrix m (n × n) R := of fun l s => if s = (i, c l) then 1 else 0
omit [Fintype m] [DecidableEq m] in
theorem sm_mul_wm_apply (c : m → n) (i l r) : (SelectionMatrix₃ R c i * WedgeMatrix₂ ρ) l r = ρ i * (if c l = r then 1 else 0) - (if i = r then 1 else 0) * ρ (c l) := by simp [SelectionMatrix₃, mul_apply, WedgeMatrix₂, wg, Pi.single_apply]
theorem wm_mulVec_self : WedgeMatrix₂ ρ *ᵥ ρ = 0 := (wm_mulVec_eq_wg ..).trans (funext fun _ => sub_self _)
theorem transpose_mul_eq_smul_one_sub_vecMulVec {c : m → n} {i j} (o : i ≠ j) (ci : c.Injective) (h : ∀ r, r ∉ Set.range c ↔ r = i ∨ r = j) (z : d ⬝ᵥ ρ = 0) : SelectionMatrix₃ R c i * WedgeMatrix₂ ρ * (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ = (ρ i * d j) • (1 : Matrix m m R) ∧
    (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ * (SelectionMatrix₃ R c i * WedgeMatrix₂ ρ) = (ρ i * d j) • 1 - vecMulVec (Pi.single j (ρ i)) d - vecMulVec ρ (Pi.single i (d j)) := by
  have n (l) : c l ≠ i ∧ c l ≠ j := not_or.1 (mt (h _).2 (by simp))
  refine ⟨Matrix.ext fun l l' => ?_, Matrix.ext fun r r' => ?_⟩ <;> rw [mul_apply] <;> simp only [transpose_apply, sm_mul_wm_apply]
  · simp [sub_mul, mul_sub, ci.eq_iff, n, o, one_apply, (n _).1.symm]
  rw [Fintype.sum_of_injective c ci _ (fun x => (d j * (if x = r then 1 else 0) - (if j = r then 1 else 0) * d x) * (ρ i * (if x = r' then 1 else 0) - (if i = r' then 1 else 0) * ρ x)) (fun x q => by obtain rfl | rfl := (h x).1 q <;> simp) fun _ => rfl]
  simp [sub_mul, mul_sub, one_apply, vecMulVec_apply, Pi.single_apply, show ∑ x, ρ x * d x = 0 from (dotProduct_comm ρ d).trans z, eq_comm, mul_comm]
theorem kronecker_mul_wm (J : Matrix n n R) (u) : J ⊗ₖ J * WedgeMatrix₂ u = WedgeMatrix₂ (J *ᵥ u) * J := ext_iff_mulVec.2 fun w => by
  simp only [← mulVec_mulVec, wm_mulVec_eq_wg]
  ext; simp [wg, mulVec, dotProduct, Fintype.sum_prod_type, mul_sub, sum_mul_sum, mul_mul_mul_comm]
omit [Fintype n] in
theorem wm_smul (c : R) : WedgeMatrix₂ (c • ρ) = c • WedgeMatrix₂ ρ := by ext; simp [WedgeMatrix₂, wg]; ring
omit [Fintype n] in
theorem wedgeMatrix_map (ε : R →+* S) : (WedgeMatrix₂ ρ).map ε = WedgeMatrix₂ (ε ∘ ρ) := by ext; simp [WedgeMatrix₂, wg, Pi.single_apply, apply_ite ε]
theorem entry_eq_wedgeMatrix_mul (x : Matrix n n R) (s) : en ρ d x s = (WedgeMatrix₂ ρ * (x * (WedgeMatrix₂ d)ᵀ)) s.1 s.2 := .trans (congrArg (wg ρ · s.1) (funext fun l => (congrFun ((vecMul_transpose ..).trans (wm_mulVec_eq_wg ..)) s.2).symm)) (congrFun (wm_mulVec_eq_wg ..) s.1).symm
theorem prod_smul_tn {r : ℕ} (c : Fin r → R) (M : Fin r → Matrix a b R) : (∏ j, c j) • tn M = tn fun j => c j • M j := by ext; simp [tn, prod_mul_distrib]
theorem map_tn_mulVec {r : ℕ} [Fintype b] (ε : R →+* S) (M : Fin r → Matrix a b R) (t) : ε ∘ (tn M *ᵥ t) = tn (fun j => (M j).map ε) *ᵥ (ε ∘ t) := by ext; simp [tn, mulVec, dotProduct]
def CoordinatesToTensorSlots (ρ d : n → R) (P : Matrix n m R) (Q : Matrix m n R) := tn ![WedgeMatrix₂ ρ * P, WedgeMatrix₂ d * Qᵀ, WedgeMatrix₂ ρ * P, WedgeMatrix₂ d * Qᵀ]
end
variable {K n m Γ : Type} [Field K] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ρ d : n → K} {P : Matrix n m K} {Q : Matrix m n K}
theorem isSubquotientCoordinates_of_ne_zero {c : m → n} {i j} (o : i ≠ j) (ci : c.Injective) (h : ∀ r, r ∉ Set.range c ↔ r = i ∨ r = j) (z : d ⬝ᵥ ρ = 0) (k : ρ i * d j ≠ 0) : IsSubquotientCoordinates ρ d (SelectionMatrix₃ K c j * WedgeMatrix₂ d)ᵀ ((ρ i * d j)⁻¹ • (SelectionMatrix₃ K c i * WedgeMatrix₂ ρ)) :=
  ⟨by rw [Matrix.smul_mul, (transpose_mul_eq_smul_one_sub_vecMulVec o ci h z).1, inv_smul_smul₀ k], by rw [smul_mulVec, ← mulVec_mulVec, wm_mulVec_self, mulVec_zero, smul_zero], by rw [vecMul_transpose, ← mulVec_mulVec, wm_mulVec_self, mulVec_zero], _, _,
    by rw [Matrix.mul_smul, (transpose_mul_eq_smul_one_sub_vecMulVec o ci h z).2, smul_sub, smul_sub, inv_smul_smul₀ k, ← smul_vecMulVec, ← vecMulVec_smul _ ρ]⟩
theorem span_or_scalar_of_invariant_tensor [CharZero K] [Nonempty m] (F : IsSubquotientCoordinates ρ d P Q) (ρ0 : ρ ≠ 0) (d0 : d ≠ 0) {σ : Γ → RingAut K} {J : Γ → GL n K} {u u' : Γ → K} {N : Set (Matrix n n K)} (n1 : en ρ d 1 ∈ en ρ d '' N) (n2 : ∀ b ∈ N, (∃ u u', PreservesLinesSemilinearly ρ d id b u u') ∧ ∀ b' ∈ N, en ρ d (b * b') ∈ en ρ d '' N)
    (g1 : ∀ g, PreservesLinesSemilinearly ρ d (σ g) (J g).1 (u g) (u' g) ∧ (fun b => en ρ d ((J g).1 * b.map (σ g) * (J g)⁻¹.1)) '' N = en ρ d '' N) (sm : ∀ W : Submodule K (m → K), (∀ g w, d ⬝ᵥ w = 0 → Q *ᵥ w ∈ W → Q *ᵥ (J g).1 *ᵥ (σ g ∘ w) ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ D, IsAlgebraProjector 1 1 D ∧ (∀ g, u' g ^ 2 • ac ![true, false, true, false] (J g) *ᵥ (σ g ∘ (CoordinatesToTensorSlots ρ d P Q *ᵥ D)) = u g ^ 2 • CoordinatesToTensorSlots ρ d P Q *ᵥ D) ∧ ∀ f ∈ [pr D, ca D], Fintype.card m ^ 2 < 2 * finrank K (LinearMap.range f) →
      (∀ b u u', PreservesLinesSemilinearly ρ d id b u u' → en ρ d b ∈ Submodule.span K (en ρ d '' N)) ∨ ∀ b ∈ N, ∃ c : K, en ρ d b = c • en ρ d 1 := by
  let τ g : K →+* K := σ g
  have F' g := F.mp (τ g)
  have k1 {a : Type} {σ b u u'} {Y : Matrix a n K} (k : PreservesLinesSemilinearly ρ d σ b u u') (y : Y *ᵥ ρ = 0) : (Y * b) *ᵥ (σ ∘ ρ) = 0 := by rw [← mulVec_mulVec, k.1, mulVec_smul, y, smul_zero]
  have k2 {a : Type} {σ b u u'} {X : Matrix n a K} (k : PreservesLinesSemilinearly ρ d σ b u u') (y : (σ ∘ d) ᵥ* X = 0) : d ᵥ* (b * X) = 0 := by rw [← vecMul_vecMul, k.2, smul_vecMul, y, smul_zero]
  have j1 g : u g • (J g)⁻¹.1 *ᵥ ρ = τ g ∘ ρ := by rw [← mulVec_smul, ← (g1 g).1.1, mulVec_mulVec, Units.inv_mul, one_mulVec]; rfl
  have j2 g : u' g • (τ g ∘ d) ᵥ* (J g)⁻¹.1 = d := by rw [← smul_vecMul]; erw [← (g1 g).1.2]; rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
  have j3 g : (Q.map (τ g) * (J g)⁻¹.1) *ᵥ ρ = 0 := (smul_eq_zero.1 (by rw [← mulVec_mulVec, ← mulVec_smul, j1, (F' g).2.1])).resolve_left fun z : u g = 0 => ρ0 (funext fun i => by simpa [z] using (congrFun (j1 g) i).symm)
  have j4 g : (τ g ∘ d) ᵥ* ((J g)⁻¹.1 * P) = 0 := (smul_eq_zero.1 (by rw [← vecMul_vecMul, ← smul_vecMul, j2, F.2.2.1])).resolve_left fun z : u' g = 0 => d0 (by simpa [z] using (j2 g).symm)
  have j5 g : Q * (J g).1 * P.map (τ g) * (Q.map (τ g) * ((J g)⁻¹.1 * P)) = 1 := by rw [(F' g).cx (k1 (g1 g).1 F.2.1) (j4 g), Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P, Units.mul_inv, Matrix.one_mul, F.1]
  let γ g : RingAut K × GL m K := (σ g, ⟨_, _, j5 g, mul_eq_one_comm.1 (j5 g)⟩)
  have wd : d ᵥ* (WedgeMatrix₂ d)ᵀ = 0 := (vecMul_transpose ..).trans wm_mulVec_self
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix m m K →ₗ[K] _, ∀ b u u', PreservesLinesSemilinearly ρ d id b u u' → en ρ d b = Φ (Q * (b * P)) := ⟨⟨⟨fun x s => (WedgeMatrix₂ ρ * P * x * (Q * (WedgeMatrix₂ d)ᵀ)) s.1 s.2, fun _ _ => by ext; simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by ext; simp⟩, fun b _ _ k => funext fun s => by
    rw [entry_eq_wedgeMatrix_mul, ← Matrix.mul_assoc, ← F.cx (k1 k wm_mulVec_self) wd, Matrix.mul_assoc _ b, ← F.cx wm_mulVec_self (k2 k F.2.2.1)]; rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : _ → _, ∀ b, Ψ (en ρ d b) = Q * (b * P) := by
    obtain ⟨i, p⟩ := Function.ne_iff.1 ρ0
    obtain ⟨j, q⟩ := Function.ne_iff.1 d0
    have w {ρ : n → K} {i} {Q : Matrix m n K} (p : ρ i ≠ 0) (z : Q *ᵥ ρ = 0) : Q * ContractionMatrix (Pi.single i (ρ i)⁻¹) * WedgeMatrix₂ ρ = Q := ext_iff_mulVec.2 fun w => by simp [← mulVec_mulVec, wm_mulVec_eq_wg, contractionMatrix_mulVec_wedge, mulVec_sub, mulVec_smul, z, p]
    refine ⟨fun t => Q * ContractionMatrix (Pi.single i (ρ i)⁻¹) * (of fun s s' => t (s, s')) * (Pᵀ * ContractionMatrix (Pi.single j (d j)⁻¹))ᵀ, fun b => ?_⟩
    simp only [entry_eq_wedgeMatrix_mul]
    rw [show (of fun s s' => (WedgeMatrix₂ ρ * (b * (WedgeMatrix₂ d)ᵀ)) s s') = WedgeMatrix₂ ρ * (b * (WedgeMatrix₂ d)ᵀ) from rfl, ← Matrix.mul_assoc, w p F.2.1, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, w q ((mulVec_transpose ..).trans F.2.2.1), transpose_transpose]
  have p1 : Ψ (en ρ d 1) = 1 := by rw [hΨ, Matrix.one_mul, F.1]
  let A := (Submodule.span K (Ψ '' (en ρ d '' N))).toSubalgebra (Submodule.subset_span ⟨_, n1, p1⟩) fun x y i j => (Submodule.span_mul_span ..).le.trans (Submodule.span_mono (by
    rintro _ ⟨_, ⟨_, ⟨b, i, rfl⟩, rfl⟩, _, ⟨_, ⟨b', j, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨⟨_, _, k⟩, l⟩ := n2 b i
    obtain ⟨_, _, k'⟩ := (n2 b' j).1
    exact ⟨_, l b' j, by simp only [hΨ]; rw [← Matrix.mul_assoc Q b, F.cx (k1 k F.2.1) (k2 k' F.2.2.1), Matrix.mul_assoc, Matrix.mul_assoc]⟩)) (Submodule.mul_mem_mul i j)
  obtain ⟨D, al, iv, fi⟩ := exists_invariant_projector (G := Set.range γ) (A := A) (fun W h => sm W fun g w z o => Set.mem_of_eq_of_mem (by
      have := congrArg (· *ᵥ 1) ((F' g).cx (k1 (g1 g).1 F.2.1) (X := replicateCol Unit (τ g ∘ w)) (funext fun _ => ((τ g).map_dotProduct ..).symm.trans (z ▸ map_zero _)))
      simp only [← mulVec_mulVec, show replicateCol Unit (τ g ∘ w) *ᵥ 1 = τ g ∘ w from funext fun _ => by simp [mulVec, dotProduct]] at this
      exact this.symm.trans (by rw [mulVec_mulVec, mulVec_mulVec _ (Q * _)]; exact congrArg _ (funext fun i => ((τ g).map_mulVec ..).symm))) (h _ ⟨g, rfl⟩ _ o)) (Set.forall_mem_range.2 fun g a => by
    have : RingHomSurjective (τ g) := ⟨(σ g).surjective⟩
    let f : Matrix m m K →ₛₗ[τ g] Matrix m m K := ⟨⟨cj (γ g), map_add _⟩, fun c x => by simp only [semilinearConj_apply]; rw [← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext; exact map_mul (σ g) ..⟩
    refine .trans (Iff.of_eq (congrArg (f a ∈ Submodule.span K ·) ?_)) (Submodule.apply_mem_span_image_iff_mem_span (f := f) (cj (γ g)).injective)
    conv_lhs => rw [← (g1 g).2]
    simp only [Set.image_image, hΨ]
    refine Set.image_congr fun b i => Eq.symm (show Q * (J g).1 * P.map (τ g) * (Q * (b * P)).map (τ g) * (Q.map (τ g) * ((J g)⁻¹.1 * P)) = _ from ?_)
    obtain ⟨_, _, k⟩ := (n2 b i).1
    rw [Matrix.map_mul, (F' g).cx (k1 (g1 g).1 F.2.1) (funext fun i => ((τ g).map_vecMul ..).symm.trans (by rw [k2 k F.2.2.1]; exact map_zero _)), Matrix.map_mul, ← Matrix.mul_assoc _ (b.map _), (F' g).cx _ (j4 g)]
    · simp only [Matrix.mul_assoc]; rfl
    rw [← mulVec_mulVec, show b.map (τ g) *ᵥ (τ g ∘ ρ) = τ g _ • (σ g ∘ ρ) from funext fun i => ((τ g).map_mulVec ..).symm.trans ((congrArg _ (congrFun k.1 i)).trans (map_mul ..)), mulVec_smul, k1 (g1 g).1 F.2.1, smul_zero])
  refine ⟨D, al, fun g => ?_, fun f i l => (fi f i l).imp (fun t b _ _ k => hΦ _ _ _ k ▸ Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span Φ (t.ge trivial))) fun t b i => (t.le (Submodule.subset_span ⟨_, ⟨b, i, rfl⟩, rfl⟩)).imp fun c e => ?_⟩
  · have a1 : (1 : K) • ((J g).1 ⊗ₖ (J g).1 * (WedgeMatrix₂ ρ * P).map (τ g)) = u g • (WedgeMatrix₂ ρ * P * (γ g).2.1) := by
      rw [one_smul, Matrix.map_mul, wedgeMatrix_map, ← Matrix.mul_assoc, kronecker_mul_wm]
      erw [(g1 g).1.1]
      rw [wm_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← F.cx wm_mulVec_self (k2 (g1 g).1 (F' g).2.2.1), ← Matrix.mul_assoc Q]
    have a2 : u' g • ((J g)⁻¹.1ᵀ ⊗ₖ (J g)⁻¹.1ᵀ * (WedgeMatrix₂ d * Qᵀ).map (τ g)) = (1 : K) • (WedgeMatrix₂ d * Qᵀ * (γ g).2⁻¹.1ᵀ) := by
      rw [one_smul, Matrix.map_mul, wedgeMatrix_map, ← Matrix.mul_assoc, kronecker_mul_wm, ← Matrix.smul_mul, ← Matrix.smul_mul, ← wm_smul, mulVec_transpose, j2]
      refine transpose_injective ?_
      simp only [transpose_mul, transpose_transpose, transpose_map]
      rw [← Matrix.mul_assoc, ← F.cx (j3 g) wd, Matrix.mul_assoc (Q.map _) _ P]; rfl
    conv_rhs => rw [← iv _ ⟨g, rfl⟩]
    rw [show u' g ^ 2 = ∏ j, ![1, u' g, 1, u' g] j by simp [Fin.prod_univ_four, sq], show u g ^ 2 = ∏ j, ![u g, 1, u g, 1] j by simp [Fin.prod_univ_four, sq], CoordinatesToTensorSlots, show σ g ∘ _ = _ from map_tn_mulVec (τ g) _ D, mulVec_mulVec, mulVec_mulVec, ← smul_mulVec, ← smul_mulVec,
      show ac _ (J g) = tn fun j => (bif ![true, false, true, false] j then (J g).1 else (J g)⁻¹.1ᵀ) ⊗ₖ (bif ![true, false, true, false] j then (J g).1 else (J g)⁻¹.1ᵀ) from rfl, kroneckerFamily_mul₂, kroneckerFamily_mul₂, prod_smul_tn, prod_smul_tn]
    exact congrArg (tn · *ᵥ (σ g ∘ D)) (funext fun j => by fin_cases j; exacts [a1, a2, a1, a2])
  · rintro _ ⟨_, ⟨_, ⟨b, i, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨_, _, k⟩ := (n2 b i).1
    exact ⟨b, i, by rw [hΨ, hΦ _ _ _ k]⟩
  obtain ⟨_, _, k⟩ := (n2 b i).1
  rw [hΦ _ _ _ k, hΦ 1 1 1 ⟨by simp, by simp⟩, ← hΨ, ← hΨ, p1, ← e, ← map_smul]
  exact congrArg Φ (Algebra.algebraMap_eq_smul_one c)
end ProPGrothendieck.MonodromyTensorLemmas.K
