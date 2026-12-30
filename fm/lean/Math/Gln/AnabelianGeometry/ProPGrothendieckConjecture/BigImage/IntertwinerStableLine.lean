import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.LieAlgebraStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.SkolemNoether

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Finset Module ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker
variable {K n m Γ : Type} [Field K] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Group Γ] {σ : Γ →* RingAut K}
theorem frame_cocycle_intertwines_kronecker_square {ρ d : n → K} {P : Matrix n m K} {Q : Matrix m n K} (F : IsSubquotientCoordinates ρ d P Q) (ρ0 : ρ ≠ 0) (d0 : d ≠ 0) {J : Γ → GL n K} {u u' : Γ → K} (g1 : ∀ g, PreservesLinesSemilinearly ρ d (σ g) (J g).1 (u g) (u' g))
    (l : ∀ g g', (J (g * g')).1 * P.map (σ (g * g')) = (J g).1 * ((J g').1 * P.map (σ g')).map (σ g)) : ∃ γ : Γ → GL m K, ∀ g, (γ g).1 = Q * (J g).1 * P.map (σ g) ∧ (∀ g', (γ (g * g')).1 = (γ g).1 * (γ g').1.map (σ g)) ∧
    (1 : K) • ((J g).1 ⊗ₖ (J g).1 * (WedgeMatrix₂ ρ * P).map (σ g)) = u g • (WedgeMatrix₂ ρ * P * (γ g).1) ∧ u' g • ((J g)⁻¹.1ᵀ ⊗ₖ (J g)⁻¹.1ᵀ * (WedgeMatrix₂ d * Qᵀ).map (σ g)) = (1 : K) • (WedgeMatrix₂ d * Qᵀ * (γ g)⁻¹.1ᵀ) := by
  let τ g : K →+* K := σ g
  have F' g := F.mp (τ g)
  have k1 {a : Type} {σ b u u'} {Y : Matrix a n K} (k : PreservesLinesSemilinearly ρ d σ b u u') (y : Y *ᵥ ρ = 0) : (Y * b) *ᵥ (σ ∘ ρ) = 0 := by rw [← mulVec_mulVec, k.1, mulVec_smul, y, smul_zero]
  have k2 {a : Type} {σ b u u'} {X : Matrix n a K} (k : PreservesLinesSemilinearly ρ d σ b u u') (y : (σ ∘ d) ᵥ* X = 0) : d ᵥ* (b * X) = 0 := by rw [← vecMul_vecMul, k.2, smul_vecMul, y, smul_zero]
  have j1 g : u g • (J g)⁻¹.1 *ᵥ ρ = τ g ∘ ρ := by rw [← mulVec_smul, ← (g1 g).1, mulVec_mulVec, Units.inv_mul, one_mulVec]; rfl
  have j2 g : u' g • (τ g ∘ d) ᵥ* (J g)⁻¹.1 = d := by rw [← smul_vecMul]; erw [← (g1 g).2]; rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
  have j3 g : (Q.map (τ g) * (J g)⁻¹.1) *ᵥ ρ = 0 := (smul_eq_zero.1 (by rw [← mulVec_mulVec, ← mulVec_smul, j1, (F' g).2.1])).resolve_left fun z : u g = 0 => ρ0 (funext fun i => by simpa [z] using (congrFun (j1 g) i).symm)
  have j4 g : (τ g ∘ d) ᵥ* ((J g)⁻¹.1 * P) = 0 := (smul_eq_zero.1 (by rw [← vecMul_vecMul, ← smul_vecMul, j2, F.2.2.1])).resolve_left fun z : u' g = 0 => d0 (by simpa [z] using (j2 g).symm)
  have j5 g : Q * (J g).1 * P.map (τ g) * (Q.map (τ g) * ((J g)⁻¹.1 * P)) = 1 := by rw [(F' g).cx (k1 (g1 g) F.2.1) (j4 g), Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P, Units.mul_inv, Matrix.one_mul, F.1]
  let γ g : RingAut K × GL m K := (σ g, ⟨_, _, j5 g, mul_eq_one_comm.1 (j5 g)⟩)
  have wd : d ᵥ* (WedgeMatrix₂ d)ᵀ = 0 := (vecMul_transpose ..).trans wm_mulVec_self
  have a1 g : (1 : K) • ((J g).1 ⊗ₖ (J g).1 * (WedgeMatrix₂ ρ * P).map (τ g)) = u g • (WedgeMatrix₂ ρ * P * (γ g).2.1) := by
    rw [one_smul, Matrix.map_mul, wedgeMatrix_map, ← Matrix.mul_assoc, kronecker_mul_wm]
    erw [(g1 g).1]
    rw [wm_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← F.cx wm_mulVec_self (k2 (g1 g) (F' g).2.2.1), ← Matrix.mul_assoc Q]
  have a2 g : u' g • ((J g)⁻¹.1ᵀ ⊗ₖ (J g)⁻¹.1ᵀ * (WedgeMatrix₂ d * Qᵀ).map (τ g)) = (1 : K) • (WedgeMatrix₂ d * Qᵀ * (γ g).2⁻¹.1ᵀ) := by
    rw [one_smul, Matrix.map_mul, wedgeMatrix_map, ← Matrix.mul_assoc, kronecker_mul_wm, ← Matrix.smul_mul, ← Matrix.smul_mul, ← wm_smul, mulVec_transpose, j2]
    refine transpose_injective ?_
    simp only [transpose_mul, transpose_transpose, transpose_map]
    rw [← Matrix.mul_assoc, ← F.cx (j3 g) wd, Matrix.mul_assoc (Q.map _) _ P]; rfl
  refine ⟨fun g => (γ g).2, fun g => ⟨rfl, fun g' => ?_, a1 g, a2 g⟩⟩
  change Q * (J _).1 * P.map (σ _) = Q * (J g).1 * P.map (τ g) * (Q * (J g').1 * P.map (τ g')).map (τ g)
  rw [Matrix.mul_assoc, l, Matrix.mul_assoc Q (J g').1, Matrix.map_mul (L := Q), (F' g).cx (k1 (g1 g) F.2.1) (funext fun s => ((τ g).map_vecMul ..).symm.trans (by rw [k2 (g1 g') (F' g').2.2.1]; exact map_zero _)), Matrix.mul_assoc]
  rfl
theorem exists_intertwiner_spanning_stable_line {r} {γ : Bool → Γ → GL (Fin r) K} (mu : ∀ b g g', (γ b (g * g')).1 = (γ b g).1 * (γ b g').1.map (σ g)) {N : Subgroup Γ} (nn : N.Normal) (n1 : ∀ b, ∀ e ∈ N, ∀ g, (γ b g).1.map (σ e) = γ b g)
    (sp : Submodule.span K (Set.range fun e : N => (γ false e).1) = ⊤) (tr : ∀ e ∈ N, (γ false e).1.trace = (γ true e).1.trace) [Nonempty (Fin r)] :
    ∃ f ≠ (0 : Matrix (Fin r) (Fin r) K), ∃ s : Γ → K, s 1 = 1 ∧ ∀ g, (γ true g).1 * f.map (σ g) * (γ false g)⁻¹.1 = s g • f ∧ ∀ g', s (g * g') = s g * σ g (s g') := by
  let φ b : N →* GL (Fin r) K := .mk' (fun e => γ b e) fun e _ => Units.ext ((mu ..).trans (congrArg _ (n1 b _ e.2 _)))
  obtain ⟨f, h⟩ := IR.equalTracesIntertwiner_holds K N r ((Units.coeHom _).comp (φ false)) ((Units.coeHom _).comp (φ true)) sp fun e => tr e e.2
  have cn b g (e : N) : (γ b g).1 * (γ b (g⁻¹ * e * g)).1.map (σ g) = (γ b e).1 * γ b g := by rw [← mu, ← n1 b _ e.2 g, ← mu]; congr 2; group
  have mm g (A B : Matrix (Fin r) (Fin r) K) : (A * B).map (σ g) = A.map (σ g) * B.map (σ g) := Matrix.map_mul (f := (σ g : K →+* K))
  choose s e using fun g => (h ((γ true g).1 * f.1.map (σ g) * (γ false g)⁻¹.1)).1 fun e => show _ * (γ false e).1 = (γ true e).1 * _ by
    rw [← mul_assoc, ← mul_assoc, ← cn, mul_assoc _ _ (f.1.map _), ← mm, ← show f.1 * (γ false _).1 = (γ true _).1 * f from (h f).2 ⟨1, (one_smul ..).symm⟩ ⟨_, nn.conj_mem' _ e.2 g⟩, mm, Units.eq_mul_inv_iff_mul_eq, mul_assoc, ← cn]
    simp [mul_assoc]
  have i := smul_left_injective K f.ne_zero
  refine ⟨f, f.ne_zero, s, i ((e 1).symm.trans (by simp [show ∀ b, γ b 1 = 1 from fun b => (φ b).map_one])), fun g => ⟨e g, fun g' => i ((e _).symm.trans ?_)⟩⟩
  have := congrArg (Matrix.map · (σ g)) ((Units.mul_inv_eq_iff_eq_mul ..).1 (e g'))
  simp only [mm] at this
  rw [Units.mul_inv_eq_iff_eq_mul, mu, mu, mul_assoc, map_mul, show f.1.map ⇑(σ g * σ g') = (f.1.map (σ g')).map (σ g) from rfl, this, show (s g' • f.1).map (σ g) = σ g (s g') • f.1.map (σ g) from Matrix.ext fun _ _ => map_mul (σ g) .., ← mul_assoc,
    mul_smul_comm, (Units.mul_inv_eq_iff_eq_mul ..).1 (e g)]
  simp [mul_assoc, smul_smul, mul_comm]
omit [Group Γ] in
theorem span_eq_top_of_span_specialization_eq_top {R k : Type} [CommRing R] [Field k] (ε : R →+* k) {ψ : R →+* K} (i : Function.Injective ψ) (b : Γ → n → R) (h : Submodule.span k (Set.range fun e => ε ∘ b e) = ⊤) : Submodule.span K (Set.range fun e => ψ ∘ b e) = ⊤ := by
  obtain ⟨y, a, -, c⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range fun e => ε ∘ b e)
  choose x a using a
  obtain ⟨t⟩ : Nonempty (n ≃ _) := Fintype.card_eq.1 (.trans (by rw [h]; simp) (Fintype.card_fin (finrank k (Submodule.span k (Set.range fun e => ε ∘ b e)))).symm)
  let M : Matrix n n R := of fun s => b (x (t s))
  have e : (ε.mapMatrix M).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ((funext fun s => a (t s) : (ε.mapMatrix M).row = y ∘ t) ▸ c.comp t t.injective))).ne_zero
  refine top_unique (((linearIndependent_rows_of_det_ne_zero (A := ψ.mapMatrix M) fun z => e ?_).span_eq_top_of_card_eq_finrank' (by simp)).ge.trans (Submodule.span_mono (by rintro _ ⟨s, rfl⟩; exact ⟨_, rfl⟩)))
  rw [← RingHom.map_det, map_eq_zero_iff ψ i] at z
  rw [← RingHom.map_det, z, map_zero]
omit [Group Γ] in
theorem span_matrix_eq_top_of_span_specialization_eq_top {R k : Type} [CommRing R] [Field k] (ε : R →+* k) {ψ : R →+* K} (i : Function.Injective ψ) (b : Γ → Matrix m m R) (h : Submodule.span k (Set.range fun e => (b e).map ε) = ⊤) : Submodule.span K (Set.range fun e => (b e).map ψ) = ⊤ := by
  have t {k : Type} [Field k] (ε : R →+* k) : Submodule.span k (Set.range fun e => (b e).map ε) = ⊤ ↔ Submodule.span k (Set.range fun e => ε ∘ fun s : m × m => b e s.1 s.2) = ⊤ :=
    (Submodule.map_eq_top_iff (e := (Matrix.ofLinearEquiv k).symm.trans (LinearEquiv.curry k k m m).symm)).symm.trans (by rw [Submodule.map_span, ← Set.range_comp]; rfl)
  exact (t ψ).2 (span_eq_top_of_span_specialization_eq_top ε i _ ((t ε).1 h))
end ProPGrothendieck.BigImage₂
