import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Summands.Retraction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Op.OperatorSummands
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ MatrixComplex₂ LevelCochainComplex₄)
open ZetaEigenvalues (coboundaryLinearMap co bd capBilinearMap₂)
variable {K : IntermediateField ℚ Qb} [NumberField K] {N m n : ℕ} {R A F V δ : Type} [CommRing R] [CommRing A] [Field F] [Fintype δ] [DecidableEq δ]
  [AddCommGroup V] [Module A V] {L : Level K N R δ} {y : R →+* A} {rk : ℕ → ℕ} {C : MatrixComplex₂ R rk}

def lift (h : (Fin n → R) →ₛₗ[y] V) : (Fin n → A) →ₗ[A] V := Fintype.linearCombination A fun i => h (Pi.single i 1)

theorem lift_comp (h : (Fin n → R) →ₛₗ[y] V) (x) : lift h (y ∘ x) = h x := by
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [lift, Fintype.linearCombination_apply]

variable (y) in
theorem span_comp {W : Submodule A (Fin n → A)} (h : ∀ x, y ∘ x ∈ W) (x) : x ∈ W := by
  rw [pi_eq_sum_univ' x]
  exact sum_mem fun i _ => W.smul_mem _ (by convert h (Pi.single i 1); ext; simp [Pi.single_apply])

theorem map_vec (d : Matrix (Fin m) (Fin n) R) (x) : d.map y *ᵥ y ∘ x = y ∘ (d *ᵥ x) := funext fun _ => (y.map_mulVec _ _ _).symm

theorem on_cycles {W : Submodule A V} (G : (Fin n → A) →ₗ[A] V) (h : (Fin m → R) →ₛₗ[y] V) {d : Matrix (Fin m) (Fin n) R} {x}
    (z : d.map y *ᵥ x = 0) (e : ∀ x, G (y ∘ x) - h (d *ᵥ x) ∈ W) : G x ∈ W := by
  simpa [z] using span_comp y (W := W.comap (G - lift h ∘ₗ (d.map y).mulVecLin)) (by simpa [map_vec, lift_comp] using e) x

def sphericalHeckeLinearMap (w : RamanujanSelberg.Pl K) (g : GL (Fin N) (w.adicCompletion K)) : AdelicCochain K N R δ →ₗ[R] AdelicCochain K N R δ := ∑ h ∈ StandardTests.orb g, ZetaEigenvalues.tr (finitePlaceInclusion₂ w h.out)

theorem sph_eq (w g) (η : AdelicCochain K N R δ) : sph w g η = sphericalHeckeLinearMap w g η := funext₂ fun s a => by
  rw [sph, finsum_mem_eq_finite_toFinset_sum _ (StandardTests.finite_orb g)]; simp [sphericalHeckeLinearMap, StandardTests.orb]

def IsCoc (L : Level K N R δ) (k : Ker K N R δ δ) : Prop := IsKer L L (top K N) k ∧ cob k = 0

def Scal (L : Level K N F δ) (f : Chain K N) (k : Ker K N F δ δ) (H : RamanujanSelberg.Pl K → Polynomial F) (c : F) : Prop :=
  ∀ η, IsClass L.IsCo H η → cap f k η - c • η ∈ bd L

variable {S : Set (RamanujanSelberg.Pl K)} {T : RamanujanSelberg.Pl K → ℕ → ArtinGalois.Z.GradedMatrixEnd rk R} {I : ∀ n, (Fin (rk n) → R) →ₗ[R] co L} {r : ∀ n, co L →ₗ[R] Fin (rk n) → R}

variable (L C S T) in
def IsEig (y : R →+* F) (H : RamanujanSelberg.Pl K → Polynomial F) (x : Fin (rk n) → F) : Prop := (C.d n).map y *ᵥ x = 0 ∧
  ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, w ∉ S ∧ (∀ g, ∀ η ∈ bd (lev L y), sph w g η ∈ bd (lev L y)) ∧
    ∀ j ≤ N, ∃ e : ℕ, ((T w j n).map y - eigen w (H w) j • 1) ^ e *ᵥ x ∈ C.Bd y n

variable (y I) in
def incl (n) : (Fin (rk n) → A) →ₗ[A] AdelicCochain K N A δ := lift (y := y) ((bc y).comp ((co L).subtype ∘ₗ I n))

theorem incl_comp (x) : incl y I n (y ∘ x) = bc y (I n x).1 := lift_comp _ x

theorem isCo_incl (x) : (lev L y).IsCo (incl y I n x) :=
  span_comp y (W := (co (lev L y)).comap (incl y I n)) (fun x => by rw [Submodule.mem_comap, incl_comp]; exact isCochain_baseChange L y (I n x).2) x

theorem IsCochainSummand.cob_incl (h : IsCochainSummand L C S T I r) (x) : cob (incl y I n x) = incl y I (n + 1) ((C.d n).map y *ᵥ x) :=
  span_comp y (W := LinearMap.eqLocus (coboundaryLinearMap ∘ₗ incl y I n) (incl y I (n + 1) ∘ₗ ((C.d n).map y).mulVecLin)) (fun x => by
    simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, map_vec, incl_comp, ← h.dI]; exact coboundary_cochain_formula y _) x

theorem IsCochainSummand.isClass (h : IsCochainSummand L C S T I r) {y : R →+* F} {H x} (hn : n = low K N) (e : IsEig L C S T y H x) :
    IsClass (lev L y).IsCo H (incl y I n x) := by
  refine ⟨isCo_incl x, fun s hs => ?_, by rw [h.cob_incl, e.1, map_zero], e.2.mono fun w ⟨hw, b, k⟩ ϖ u j hj => (k j hj).imp fun m hm => ?_⟩
  · ext; simp [incl, lift, Fintype.linearCombination_apply, h.deg n _ s (hn ▸ hs)]
  obtain ⟨d, g, hg⟩ := h.hecke w hw ϖ u j hj n
  generalize eigen w (H w) j = c at *
  simp only [sph_eq] at b hg ⊢
  have step {x} (z : (C.d n).map y *ᵥ x = 0) := on_cycles (W := bd (lev L y))
    (incl y I n ∘ₗ ((T w j n).map y).mulVecLin - sphericalHeckeLinearMap w (RamanujanSelberg.blockScalarDiagonal j ϖ) ∘ₗ incl y I n) (bc y ∘ₛₗ g) z fun x => by
      obtain ⟨θ, m, e⟩ := hg x
      refine ⟨_, isCochain_baseChange L y m, (coboundary_cochain_formula y θ).trans ((congrArg _ e).trans ?_)⟩
      ext; simp [map_vec, incl_comp, sphericalHeckeLinearMap]
  have key (m : ℕ) : (C.d n).map y *ᵥ ((T w j n).map y - c • 1) ^ m *ᵥ x = 0 ∧
      (fun θ => sphericalHeckeLinearMap w (RamanujanSelberg.blockScalarDiagonal j ϖ) θ - c • θ)^[m] (incl y I n x) - incl y I n (((T w j n).map y - c • 1) ^ m *ᵥ x) ∈ bd (lev L y) := by
    induction m with
    | zero => simp [e.1]
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec]
      generalize ((T w j n).map y - c • 1) ^ m *ᵥ x = z at ih
      rw [sub_mulVec, smul_mulVec, one_mulVec]
      refine ⟨by rw [mulVec_sub, mulVec_mulVec, ← Matrix.map_mul, d, Matrix.map_mul, ← mulVec_mulVec, mulVec_smul, ih.1]; simp, ?_⟩
      convert sub_mem (sub_mem (b (RamanujanSelberg.blockScalarDiagonal j ϖ) _ ih.2) (Submodule.smul_mem _ c ih.2)) (step ih.1) using 1
      simp [smul_sub]; abel
  have bdry : ∀ n, ∀ z ∈ C.Bd y n, incl y I n z ∈ bd (lev L y)
    | 0, z, (e : z = 0) => by simp [e]
    | n + 1, _, ⟨z, e⟩ => e ▸ ⟨_, isCo_incl z, h.cob_incl z⟩
  exact (Submodule.sub_mem_iff_left _ (bdry _ _ hm)).1 (key m).2

def mat {J : Type} [Fintype J] (x : J → List (GL (Fin N) K × GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N × FiniteAdelicGeneralLinear₂ K N × δ × δ) (c : J → ArtinGalois.Z.GradedMatrixEnd rk R) (y : R →+* A)
    (k : Ker K N A δ δ) : ArtinGalois.Z.GradedMatrixEnd rk A := fun n => ∑ j, k (x j).1 (x j).2.1 (x j).2.2.1 (x j).2.2.2.1 (x j).2.2.2.2 • (c j n).map y

theorem IsCochainSummand.exists_mat [IsTotallyComplex K] (h : IsCochainSummand L C S T I r) {f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N} (hf : IsFund f) :
    ∃ (J : Type) (_ : Fintype J) (x : J → _) (c : J → ArtinGalois.Z.GradedMatrixEnd rk R),
      (∀ (A : Type) [CommRing A] (y : R →+* A) k, IsCoc (lev L y) k → C.Chain y (mat x c y k)) ∧
      ∀ (F : Type) [Field F] (y : R →+* F) k H s, Scal (lev L y) (f L.U) k H s →
        ∀ n, n = low K N → ∀ z, IsEig L C S T y H z → mat x c y k n *ᵥ z - s • z ∈ C.Bd y n := by
  obtain ⟨r, h, J, c, e⟩ := h.finite
  let q {A : Type} [CommRing A] (y : R →+* A) (n) : AdelicCochain K N A δ →ₗ[A] Fin (rk n) → A :=
    ⟨⟨fun η => ∑ x ∈ J, η x.1.1 x.1.2 x.2 • y ∘ c n x, by simp [add_smul, Finset.sum_add_distrib]⟩, by simp [mul_smul, Finset.smul_sum]⟩
  have hq {A : Type} [CommRing A] (y : R →+* A) (n) (η : co L) : q y n (bc y η.1) = y ∘ r n η := by ext; simp [q, e]
  have ch {A : Type} [CommRing A] (y : R →+* A) {η} (m : (lev L y).IsCo η) :
      q y 0 (cob η) = 0 ∧ ∀ n, q y (n + 1) (cob η) = (C.d n).map y *ᵥ q y n η := by
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    have ct (n : ℕ) : Continuous (q y n) := show Continuous fun η : AdelicCochain K N A δ => ∑ x ∈ J, η x.1.1 x.1.2 x.2 • y ∘ c n x by fun_prop
    have d (n η m) : q y n (coboundaryLinearMap (bc y η)) = y ∘ r n (dd L ⟨η, m⟩) := (congrArg _ (coboundary_cochain_formula y η)).trans (hq y n (dd L ⟨η, m⟩))
    exact ⟨ext_of_baseChange L y (q y 0 ∘ₗ coboundaryLinearMap) 0 ((ct 0).comp continuous_cob) continuous_const (fun η m => by simp [d _ η m, h.r0]) m,
      fun n => ext_of_baseChange L y (q y _ ∘ₗ coboundaryLinearMap) (((C.d n).map y).mulVecLin ∘ₗ q y n) ((ct _).comp continuous_cob) (continuous_const.matrix_mulVec (ct n))
        (fun η m => by simp [d _ η m, h.rd, hq y n ⟨η, m⟩, map_vec]) m⟩
  obtain ⟨J', _, x, c', E⟩ : ∃ (J : Type) (_ : Fintype J) (x : J → _) (c : J → ArtinGalois.Z.GradedMatrixEnd rk R),
      ∀ (A : Type) [CommRing A] (y : R →+* A) k n z, mat x c y k n *ᵥ z = q y n (cap (f L.U) k (incl y I n z)) := by
    choose l m s t a _ E using exists_cap_eq (f L.U)
    refine ⟨Σ x : J, Fin (l x.1.1.1) × δ, inferInstance, fun x => (t _ x.2.1, x.1.1.1.2, a _ x.2.1, x.2.2, x.1.1.2),
      fun x n => .of fun u v => m _ x.2.1 * (I n (Pi.single v 1)).1 (s _ x.2.1) (a _ x.2.1) x.2.2 * c n x.1 u, fun A _ y k n z => ?_⟩
    rw [mat, sum_mulVec]; ext u
    simp [q, E, ← J.sum_attach, Fintype.sum_sigma, Fintype.sum_prod_type, incl, lift, Fintype.linearCombination_apply, vecMul, mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  clear_value q
  refine ⟨J', ‹_›, x, c', fun A _ y k hk n => ext_iff_mulVec.2 fun z => ?_, fun F _ y k H s sc n hn z ez => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, E, E, ← (ch y (hk.1.isCo_cap _ _)).2, ← h.cob_incl]
    exact congrArg _ (hk.1.cob_cap hk.2 hf (isCo_incl z))
  obtain ⟨θ, m, e⟩ := sc _ (h.isClass hn ez)
  have a : ∀ n, q y n (coboundaryLinearMap θ) ∈ C.Bd y n
    | 0 => (ch y m).1
    | n + 1 => ⟨_, ((ch y m).2 n).symm⟩
  have b : ∀ n, ∀ z ∈ bdR C n, y ∘ z ∈ C.Bd y n
    | 0, z, (e : z = 0) => by simp [e]
    | n + 1, _, ⟨z, e⟩ => e ▸ ⟨_, map_vec _ z⟩
  obtain ⟨g, hg⟩ := h.rI n
  have := on_cycles (W := C.Bd y n) (q y n ∘ₗ incl y I n - .id) (y := y) ⟨⟨fun x => y ∘ g x, by intros; ext; simp⟩, by intros; ext; simp⟩ ez.1
    fun x => by convert b n _ (hg x) using 1; ext; simp [incl_comp, hq]
  simpa [e, E, smul_sub] using add_mem (a n) (Submodule.smul_mem _ s this)

end ArtinSoluble.L.Op.OperatorSummands
