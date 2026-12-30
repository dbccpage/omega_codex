import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.IntertwinerStableLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part02

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Finset Module ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker
variable {R K n m Γ : Type} [CommRing R] [Field K] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Group Γ] {σ : Γ →* RingAut R} {τ : Γ →* RingAut K} {ρ d : n → R} {c : m → n} {i j : n} {J : Γ → GL n R} {u : Γ → R}
omit [Fintype n] [Fintype m] [DecidableEq m] in
theorem selection_matrix_map {S : Type} [CommRing S] (ε : R →+* S) : (SelectionMatrix₃ _ c i).map ε = SelectionMatrix₃ _ c i := Matrix.ext fun _ _ => by simp [SelectionMatrix₃, apply_ite ε]
omit [Fintype m] [DecidableEq m] in
theorem selection_mul_wedge_mulVec_self : (SelectionMatrix₃ R c i * WedgeMatrix₂ ρ) *ᵥ ρ = 0 := by rw [← mulVec_mulVec, wm_mulVec_self, mulVec_zero]
theorem subquotient_action_intertwines_kronecker_square {ψ : R →+* K} (h : ∀ g x, τ g (ψ x) = ψ (σ g x)) (ci : IsComplementIndexing c i j) (z : d ⬝ᵥ ρ = 0) (k0 : (ψ ∘ ρ) i * (ψ ∘ d) j ≠ 0) (ke : ∀ g, PreservesLinesSemilinearly ρ d (σ g) (J g).1 1 (u g))
    (lw : ∀ e e' w, d ⬝ᵥ w = 0 → (J (e * e')).1 *ᵥ (σ (e * e') ∘ w) = (J e).1 *ᵥ (σ e ∘ ((J e').1 *ᵥ (σ e' ∘ w)))) : ∃ γ : Γ → GL m K, ∀ g, (γ g).1 = (ψ (ρ i * d j))⁻¹ • (SelectionMatrix₃ R c i * WedgeMatrix₂ ρ * (J g).1 * (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ.map (σ g)).map ψ ∧ (∀ g', (γ (g * g')).1 = (γ g).1 * (γ g').1.map (τ g)) ∧
    (∀ V, V = WedgeMatrix₂ (ψ ∘ ρ) * (SelectionMatrix₃ K c j * WedgeMatrix₂ (ψ ∘ d))ᵀ → (1 : K) • (((J g).1 ⊗ₖ (J g).1).map ψ * V.map (τ g)) = V * (γ g).1) ∧ ∀ V, V = WedgeMatrix₂ (ψ ∘ d) * (((ψ ∘ ρ) i * (ψ ∘ d) j)⁻¹ • (SelectionMatrix₃ K c i * WedgeMatrix₂ (ψ ∘ ρ)))ᵀ → ψ (u g) • (((J g)⁻¹.1ᵀ ⊗ₖ (J g)⁻¹.1ᵀ).map ψ * V.map (τ g)) = V * (γ g)⁻¹.1ᵀ := by
  have e (M : Matrix n m R) g : (M.map ψ).map (τ g) = (M.map (σ g)).map ψ := Matrix.ext fun _ _ => h ..
  have p : (SelectionMatrix₃ K c j * WedgeMatrix₂ (ψ ∘ d))ᵀ = (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ.map ψ := by rw [transpose_map, Matrix.map_mul, wedgeMatrix_map, selection_matrix_map]
  have kr (M : Matrix n n R) : (M ⊗ₖ M).map ψ = M.map ψ ⊗ₖ M.map ψ := Matrix.ext fun _ _ => map_mul ψ ..
  obtain ⟨I, a⟩ : ∃ I : Γ → GL n K, ∀ g, (I g).1 = (J g).1.map ψ ∧ (I g)⁻¹.1ᵀ = (J g)⁻¹.1ᵀ.map ψ := ⟨fun g => Units.map ψ.mapMatrix.toMonoidHom (J g), fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨γ, o⟩ := frame_cocycle_intertwines_kronecker_square (σ := τ) (isSubquotientCoordinates_of_ne_zero ci.1 ci.2.1 ci.2.2 (by rw [← ψ.map_dotProduct, z, map_zero]) k0) (fun o => k0 (by rw [o]; simp)) (fun o => k0 (by rw [o]; simp)) (J := I) (u := 1) (u' := ψ ∘ u)
    (fun g => (a g).1.symm ▸ ⟨funext fun s => .trans (by rw [show τ g ∘ ψ ∘ ρ = ψ ∘ σ g ∘ ρ from funext fun _ => h ..]; exact (ψ.map_mulVec ..).symm) ((congrArg ψ (congrFun (ke g).1 s)).trans (by simp)),
      funext fun s => (ψ.map_vecMul ..).symm.trans ((congrArg ψ (congrFun (ke g).2 s)).trans ((map_mul ..).trans (congrArg _ (h ..).symm)))⟩) fun g g' => by
    rw [(a _).1, (a _).1, (a _).1, p, e, e, ← Matrix.map_mul, ← Matrix.map_mul, e, ← Matrix.map_mul]
    exact congrArg (Matrix.map · ψ) (Matrix.ext fun s l => congrFun (lw g g' ((SelectionMatrix₃ R c j * WedgeMatrix₂ d) l) ((dotProduct_comm ..).trans (congrFun selection_mul_wedge_mulVec_self l))) s)
  refine ⟨γ, fun g => ⟨?_, (o g).2.1, ?_, ?_⟩⟩
  · rw [(o g).1, (a g).1, p, e, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, wedgeMatrix_map, selection_matrix_map, map_mul, Matrix.smul_mul, Matrix.smul_mul]; rfl
  · rintro _ rfl
    rw [kr, ← (a g).1]; exact (o g).2.2.1.trans (one_smul ..)
  rintro _ rfl
  rw [kr, ← (a g).2]; exact (o g).2.2.2.trans (one_smul ..)
omit [Group Γ] in
theorem mul_ne_zero_of_span_subquotientMatrix_eq_top [Nonempty m] (ci : IsComplementIndexing c i j) (z : d ⬝ᵥ ρ = 0) (ke : ∀ g, PreservesLinesSemilinearly ρ d id (J g).1 1 (u g)) (ε : R →+* K) (sp : Submodule.span K (Set.range fun g => (subquotientMatrix ρ d c i j (J g).1).map ε) = ⊤) : ρ i * d j ≠ 0 := fun o => by
  have e g g' : subquotientMatrix ρ d c i j (J g).1 * subquotientMatrix ρ d c i j (J g').1 = 0 := by
    have a : (SelectionMatrix₃ R c i * WedgeMatrix₂ ρ * (J g).1) *ᵥ ρ = 0 := by rw [← mulVec_mulVec, show _ *ᵥ ρ = _ from (ke g).1, one_smul, selection_mul_wedge_mulVec_self]
    have b : d ᵥ* ((J g').1 * (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ) = 0 := by rw [← vecMul_vecMul, (ke g').2, smul_vecMul, vecMul_transpose, Function.id_comp, selection_mul_wedge_mulVec_self, smul_zero]
    rw [subquotientMatrix, subquotientMatrix, Matrix.mul_assoc _ (J g').1, Matrix.mul_assoc, ← Matrix.mul_assoc _ (_ * WedgeMatrix₂ ρ), (transpose_mul_eq_smul_one_sub_vecMulVec ci.1 ci.2.1 ci.2.2 z).2, o]
    simp only [zero_smul, Matrix.sub_mul, Matrix.mul_sub, vecMulVec_mul, mul_vecMulVec, a, b, vecMulVec_zero, zero_vecMulVec, Matrix.zero_mul, Matrix.mul_zero, sub_zero]
  have t {f : Matrix m m K →ₗ[K] Matrix m m K} (h : ∀ g, f ((subquotientMatrix ρ d c i j (J g).1).map ε) = 0) : f 1 = 0 := LinearMap.congr_fun (LinearMap.ext_on_range (g := 0) sp h) 1
  exact one_ne_zero (t (f := .id) fun g => (mul_one _).symm.trans (t (f := .mulLeft K _) fun g' => Matrix.map_mul.symm.trans (by rw [e]; simp)))
omit [DecidableEq m] in
theorem wedge_tensor_mulVec_mem_mixed_tensors {l} {a b : Fin l → n → R} {M : Fin l → Matrix m n R} (h : ∀ x, M x *ᵥ b x = 0) (D) : tn (fun x => WedgeMatrix₂ (a x) * (M x)ᵀ) *ᵥ D ∈ WedgePureTensorSpan a b := by
  rw [mulVec_eq_sum]
  exact sum_mem fun s _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨fun x => M x (s x), fun x => (dotProduct_comm ..).trans (congrFun (h x) _), funext fun t => show ∏ x, (WedgeMatrix₂ (a x) * (M x)ᵀ) (t x) (s x) = ∏ x, _ from prod_congr rfl fun x _ => congrFun (wm_mulVec_eq_wg (a x) (M x (s x))) (t x)⟩)
omit [DecidableEq n] in
theorem exists_primitive_vector_on_stable_line [IsDomain R] [UniqueFactorizationMonoid R] [Algebra R K] [IsFractionRing R K] (h : ∀ g x, τ g (algebraMap R K x) = algebraMap R K (σ g x)) {A : Γ → Matrix n n R} {T : n → K} {s : Γ → K} (s1 : s 1 = 1)
    (e : ∀ g, (A g).map (algebraMap R K) *ᵥ (τ g ∘ T) = s g • T ∧ ∀ g', s (g * g') = s g * τ g (s g')) {v : n → R} (v0 : v ≠ 0) {x : K} (w : algebraMap R K ∘ v = x • T) : ∃ δ, IsPrimitiveVector₂ δ ∧ (A 1 *ᵥ δ = δ ∧ ∀ e e', A (e * e') *ᵥ (σ (e * e') ∘ δ) = A e *ᵥ (σ e ∘ (A e' *ᵥ (σ e' ∘ δ)))) ∧
      (∀ e, ∃ a ≠ (0 : R), ∃ b : R, a • A e *ᵥ (σ e ∘ δ) = b • δ) ∧ ∃ q ≠ (0 : R), q • δ = v := by
  classical
  have i := IsFractionRing.injective R K
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  obtain ⟨y, y0⟩ := Function.ne_iff.1 v0
  obtain ⟨δ, p, q⟩ := extract_gcd v ⟨y, mem_univ _⟩
  generalize univ.gcd v = f at p
  obtain rfl : f • δ = v := funext fun s => (p s (mem_univ _)).symm
  have f0 : f ≠ 0 := left_ne_zero_of_smul v0
  obtain ⟨x, w⟩ : ∃ x : K, algebraMap R K ∘ δ = x • T := ⟨(algebraMap R K f)⁻¹ * x, by rw [mul_smul, ← w, eq_inv_smul_iff₀ (by simpa)]; exact funext fun _ => (map_mul ..).symm⟩
  have x0 : x ≠ 0 := by rintro rfl; exact right_ne_zero_of_mul y0 (i (by simpa using congrFun w y))
  have k g {v x} (w : algebraMap R K ∘ v = x • T) : algebraMap R K ∘ (A g *ᵥ (σ g ∘ v)) = (τ g x * s g) • T := by
    rw [mul_smul, ← (e g).1, ← mulVec_smul, show τ g x • τ g ∘ T = algebraMap R K ∘ σ g ∘ v from funext fun y => (map_mul (τ g) ..).symm.trans ((congrArg _ (congrFun w y).symm).trans (h ..))]
    exact funext fun _ => RingHom.map_mulVec ..
  refine ⟨δ, fun x o => isUnit_of_dvd_one (q ▸ dvd_gcd fun s _ => o s), ⟨i.comp_left (by simpa [s1, ← w] using k 1 w), fun g g' => i.comp_left ((k _ w).trans (.trans (by simp [(e g).2]; ring_nf) (k g (k g' w)).symm))⟩, fun g => ?_, f, f0, rfl⟩
  obtain ⟨b, a, a0, t⟩ := IsFractionRing.div_surjective (A := R) (τ g x * s g / x)
  replace a0 := nonZeroDivisors.ne_zero a0
  refine ⟨a, a0, b, funext fun y => i ?_⟩
  have a1 := congrFun (k g w) y
  have a2 := congrFun w y
  rw [div_eq_div_iff (by simpa) x0] at t
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul] at a1 a2 ⊢
  rw [a1, a2]; linear_combination -T y * t
omit [DecidableEq m] in
theorem tensor_pair_mulVec_eq_mul_mul (M M' F : Matrix m m K) : (tn ![Mᵀ, M'] *ᵥ fun x => F (x 1) (x 0)) = fun x => (M' * F * M) (x 1) (x 0) := funext fun x => by
  rw [mulVec, dotProduct, ← (piFinTwoEquiv fun _ => m).symm.sum_comp, Fintype.sum_prod_type, mul_apply]
  exact sum_congr rfl fun k _ => by rw [mul_apply, sum_mul]; exact sum_congr rfl fun l _ => by simp [tn]; ring
omit [DecidableEq n] in
theorem eq_zero_of_tensor_mulVec_eq_zero [IsDomain R] {l} {U : Fin l → Matrix m n R} {M : Fin l → Matrix n m R} {κ : Fin l → R} {D} (o : tn M *ᵥ D = 0) (k : ∀ x, κ x ≠ 0) (h : ∀ x, U x * M x = κ x • (1 : Matrix m m R)) : D = 0 := by
  have := congrArg (tn U *ᵥ ·) o
  simp only [mulVec_zero, mulVec_mulVec, kroneckerFamily_mul₂, h] at this
  rwa [← prod_smul_tn, kroneckerFamily_one₂, smul_mulVec, one_mulVec, smul_eq_zero, or_iff_right (prod_ne_zero_iff.2 fun x _ => k x)] at this
set_option maxHeartbeats 800000 in
theorem exists_primitive_stable_mixed_tensor {S k : Type} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] [Field k] {σ' : Γ →* RingAut S} {π : Bool → R →+* S} (h : ∀ b, Function.Injective (π b) ∧ ∀ e f, π b (σ e f) = σ' e (π b f)) {r} [Nonempty (Fin r)] {c : Fin r → n} (ci : IsComplementIndexing c i j) (z : d ⬝ᵥ ρ = 0) (ke : ∀ g, PreservesLinesSemilinearly ρ d (σ g) (J g).1 1 (u g))
    (lw : ∀ e e' w, d ⬝ᵥ w = 0 → (J (e * e')).1 *ᵥ (σ (e * e') ∘ w) = (J e).1 *ᵥ (σ e ∘ ((J e').1 *ᵥ (σ e' ∘ w)))) {N : Subgroup Γ} (nn : N.Normal) (s1 : ∀ e ∈ N, σ e = 1) (ε : R →+* k) (sp : Submodule.span k (Set.range fun g : N => (subquotientMatrix ρ d c i j (J g).1).map ε) = ⊤)
    (tr : ∀ g ∈ N, π false (subquotientMatrix ρ d c i j (J g).1).trace * π true (ρ i * d j) = π true (subquotientMatrix ρ d c i j (J g).1).trace * π false (ρ i * d j)) {A} (hA : A = fun e => π false (u e) • tn ![((J e)⁻¹.1ᵀ ⊗ₖ (J e)⁻¹.1ᵀ).map (π false), ((J e).1 ⊗ₖ (J e).1).map (π true)]) :
    ∃ δ, IsPrimitiveVector₂ δ ∧ (A 1 *ᵥ δ = δ ∧ ∀ e e', A (e * e') *ᵥ (σ' (e * e') ∘ δ) = A e *ᵥ (σ' e ∘ (A e' *ᵥ (σ' e' ∘ δ)))) ∧ (∀ e, ∃ a ≠ (0 : S), ∃ b : S, a • A e *ᵥ (σ' e ∘ δ) = b • δ) ∧ ∃ q ≠ (0 : S), q • δ ∈ WedgePureTensorSpan ![π false ∘ d, π true ∘ ρ] ![π false ∘ ρ, π true ∘ d] := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra S K), IsFractionRing S K := ⟨FractionRing S, _, _, inferInstance⟩
  obtain ⟨τ, t⟩ : ∃ τ : Γ →* RingAut K, ∀ g x, τ g (algebraMap S K x) = algebraMap S K (σ' g x) := ⟨(IsFractionRing.ringEquivOfRingEquivHom S K).comp σ', fun g => IsFractionRing.ringEquivOfRingEquiv_algebraMap (σ' g)⟩
  have iι := IsFractionRing.injective S K
  have κ0 := mul_ne_zero_of_span_subquotientMatrix_eq_top (J := fun g : N => J g) ci z (fun g => by simpa [s1 g g.2] using ke g) ε sp
  let ψ b := (algebraMap S K).comp (π b)
  have iψ b : Function.Injective (ψ b) := iι.comp (h b).1
  have k0 b : ψ b (ρ i * d j) ≠ 0 := (map_ne_zero_iff _ (iψ b)).2 κ0
  have t' b g x : τ g (ψ b x) = ψ b (σ g x) := (t ..).trans (congrArg _ ((h b).2 ..).symm)
  choose γ g1 g2 g3 g4 using fun b => subquotient_action_intertwines_kronecker_square (t' b) ci z ((map_mul ..).symm.trans_ne (k0 b)) ke lw
  have g0 b e (o : e ∈ N) : (γ b e).1 = (ψ b (ρ i * d j))⁻¹ • (subquotientMatrix ρ d c i j (J e).1).map (ψ b) := by rw [g1, s1 e o]; rfl
  obtain ⟨f, f0, s, s0, e⟩ := exists_intertwiner_spanning_stable_line g2 nn (fun b e o g => Matrix.ext fun _ _ => by simp only [g1, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul (τ e), map_inv₀, t', s1 e o, RingAut.one_apply])
    (top_unique ((span_matrix_eq_top_of_span_specialization_eq_top ε (iψ false) _ sp).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun e => (Submodule.smul_mem_iff _ (inv_ne_zero (k0 false))).1 (Submodule.subset_span ⟨e, g0 _ _ e.2⟩))))) fun e o => by
      rw [g0 _ e o, g0 _ e o, trace_smul, trace_smul, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace, smul_eq_mul, smul_eq_mul, inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (k0 _) (k0 _)]
      exact (map_mul ..).symm.trans ((congrArg (algebraMap S K) (tr e o)).trans (map_mul ..))
  obtain ⟨q, D⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S) fun x : Fin 2 → Fin r => f (x 1) (x 0)
  choose D w using D
  replace w : algebraMap S K ∘ D = algebraMap S K q • fun x => f (x 1) (x 0) := funext fun x => (w x).trans (Algebra.smul_def ..)
  obtain ⟨V, hV⟩ : ∃ V, V = WedgeMatrix₂ (ψ false ∘ d) * (((ψ false ∘ ρ) i * (ψ false ∘ d) j)⁻¹ • (SelectionMatrix₃ K c i * WedgeMatrix₂ (ψ false ∘ ρ)))ᵀ := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V', V' = WedgeMatrix₂ (ψ true ∘ ρ) * (SelectionMatrix₃ K c j * WedgeMatrix₂ (ψ true ∘ d))ᵀ := ⟨_, rfl⟩
  have zz b : π b ∘ d ⬝ᵥ π b ∘ ρ = 0 := by rw [← RingHom.map_dotProduct, z, map_zero]
  refine (exists_primitive_vector_on_stable_line t (A := A) (T := tn ![V, V'] *ᵥ fun x => f (x 1) (x 0)) s0 (fun g => ⟨?_, (e g).2⟩) (v := tn (fun x => WedgeMatrix₂ (![π false ∘ d, π true ∘ ρ] x) * (![SelectionMatrix₃ S c i * WedgeMatrix₂ (π false ∘ ρ), SelectionMatrix₃ S c j * WedgeMatrix₂ (π true ∘ d)] x)ᵀ) *ᵥ D) (fun o => ?_)
    (x := algebraMap S K q * ∏ x, ![ψ false (ρ i * d j), 1] x) ?_).imp fun δ => .imp_right (.imp_right (.imp_right (.imp fun _ => .imp_right fun o => Set.mem_of_eq_of_mem o (wedge_tensor_mulVec_mem_mixed_tensors (Fin.forall_fin_two.2 ⟨selection_mul_wedge_mulVec_self, selection_mul_wedge_mulVec_self⟩) D))))
  · rw [show (A g).map (algebraMap S K) = (∏ x, ![ψ false (u g), 1] x) • tn ![((J g)⁻¹.1ᵀ ⊗ₖ (J g)⁻¹.1ᵀ).map (ψ false), ((J g).1 ⊗ₖ (J g).1).map (ψ true)] from Matrix.ext fun _ _ => by simp [hA, tn, ψ], show τ g ∘ _ = _ from map_tn_mulVec (τ g : K →+* K) _ _, mulVec_mulVec, Matrix.smul_mul, kroneckerFamily_mul₂, prod_smul_tn, ← mulVec_smul,
      ← show tn ![(γ false g)⁻¹.1ᵀ, (γ true g).1] *ᵥ (τ g ∘ fun x => f (x 1) (x 0)) = s g • fun x => f (x 1) (x 0) from (tensor_pair_mulVec_eq_mul_mul _ _ (f.map (τ g))).trans (funext fun x => congrFun₂ (e g).1 (x 1) (x 0)), mulVec_mulVec, kroneckerFamily_mul₂]
    exact congrArg (tn · *ᵥ _) (funext (Fin.forall_fin_two.2 ⟨g4 false g V hV, g3 true g V' hV'⟩))
  · have := eq_zero_of_tensor_mulVec_eq_zero (U := ![SelectionMatrix₃ S c j, SelectionMatrix₃ S c i]) (κ := fun x => π (![false, true] x) (ρ i * d j)) o (fun x => (map_ne_zero_iff _ (h _).1).2 κ0) (Fin.forall_fin_two.2
      ⟨(Matrix.mul_assoc ..).symm.trans ((transpose_mul_eq_smul_one_sub_vecMulVec ci.1.symm ci.2.1 (fun r => (ci.2.2 r).trans or_comm) ((dotProduct_comm ..).trans (zz false))).1.trans (by simp [mul_comm])), (Matrix.mul_assoc ..).symm.trans ((transpose_mul_eq_smul_one_sub_vecMulVec ci.1 ci.2.1 ci.2.2 (zz true)).1.trans (by simp))⟩)
    exact f0 (Matrix.ext fun x y => by simpa [this, nonZeroDivisors.coe_ne_zero] using congrFun w ![y, x])
  rw [map_tn_mulVec, w, mulVec_smul, mul_smul, ← smul_mulVec (∏ _, _), prod_smul_tn]
  refine congrArg (_ • tn · *ᵥ _) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;> simp only [cons_val_zero, cons_val_one, hV, hV', Matrix.map_mul, wedgeMatrix_map, transpose_map, selection_matrix_map, one_smul, transpose_smul, Matrix.mul_smul, Function.comp_apply, ← map_mul, smul_inv_smul₀ (k0 _)] <;> rfl
end ProPGrothendieck.BigImage₂

namespace ProPGrothendieck.BigImage₂
open ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M
open scoped MvPowerSeries.WithPiTopology Kronecker Matrix
set_option maxHeartbeats 800000 in
theorem existsIntertwinerTensor_holds : ExistsIntertwinerTensor := by
  rintro p _ G _ _ _ W X k g σ π - pd N r c i j _ nn le ci rfl ⟨ev, sp⟩ tr
  have := CharacterVariety.uniqueFactorizationMonoid_series_ring (p := p) (h := k)
  have : Nonempty (Fin r) := by_contra fun n => by
    have := X.U.sf.1
    have := (Finset.card_le_card (s := .univ) (t := {i, j}) fun y _ => by simpa using (ci.2.2 y).1 fun ⟨x, _⟩ => n ⟨x⟩).trans Finset.card_le_two
    simp at this; omega
  rw [Set.image_eq_range] at sp
  obtain ⟨δ, a, b, e, f⟩ := exists_primitive_stable_mixed_tensor (σ := X.σ) (J := X.J) (u := X.u) (π := π) (σ' := σ) (fun b => ⟨(pd.2 b).2.1, (pd.2 b).2.2.1⟩) ci ((X.z _).2 ⟨_, character_sub_one_mem_cocycles X.c, X.hr.symm⟩) X.ke (fun e e' w o => (X.l e e' o).2) nn (fun _ o => ringAction_eq_one_of_mem_ker X (le o)) ev sp tr rfl
  obtain ⟨x, y⟩ := exists_isLineMultiplier (σ := σ) (A := fun e => π false (X.u e) • K.tn ![((X.J e)⁻¹.1ᵀ ⊗ₖ (X.J e)⁻¹.1ᵀ).map (π false), ((X.J e).1 ⊗ₖ (X.J e).1).map (π true)]) a b e
  exact ⟨δ, x, a, y, f⟩
end ProPGrothendieck.BigImage₂
