import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes)
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
open scoped Classical
namespace ArtinSoluble.X.CyclicBaseChange₂.Tr
variable {F L : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] {σ : L ≃ₐ[F] L} {m n : ℕ}

theorem Left.factor {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Pl L} (hw : Function.Injective w) (A : ArchimedeanGL₄ L n → ℂ) (f i) :
    ∃ E : GA L (Fin n) → ℂ, (∀ φ, ProductTestFunction₃ w A (Function.update f i φ) = fun y => φ (cp (w i) y.2) * E y) ∧ ∀ a b y, E (finitePlaceEmbeddingGL (w i) a * y * finitePlaceEmbeddingGL (w i) b) = E y := by
  refine ⟨fun y => A y.1 * ((∏ j ∈ Finset.univ.erase i, f j (cp (w j) y.2)) * if ∀ x ∉ Set.range w, cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0),
    fun φ => funext fun y => ?_, fun a b y => ?_⟩
  · rw [ProductTestFunction₃, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_assoc, mul_left_comm,
      Finset.prod_congr (g := fun j => f j (cp (w j) y.2)) rfl fun j h => by rw [Function.update_of_ne (Finset.ne_of_mem_erase h)]]
  have e {x} (h : x ≠ w i) : cp x (finitePlaceEmbeddingGL (w i) a * y * finitePlaceEmbeddingGL (w i) b).2 = cp x y.2 := by
    simp only [Prod.snd_mul, MonoidHom.map_mul, Glob.cp_jF_of_ne h, mul_one, one_mul]
  refine congrArg₂ _ (congrArg A ((mul_one _).trans (one_mul _))) (congrArg₂ _ (Finset.prod_congr rfl fun j h => ?_) (if_congr (forall₂_congr fun x h => ?_) rfl rfl))
  · rw [e (hw.ne (Finset.ne_of_mem_erase h))]
  · rw [e fun k => h ⟨i, k.symm⟩]

theorem Left.exists_tw {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Pl L} (hw : Function.Injective w) (hn : 0 < n) {c : ℝ} (hc : 0 < c) {s : L2Setting L n c}
    {A} (hA : TensorTestFunction.T4 (mI L n) A) {P : Cusp L (Fin n)} (hP : Triv c P) (f : ∀ i, GLv (Fin n) (w i) → ℂ) (lcc : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) (i j) (ne : j ≠ i)
    (cusp : CuspLoc (f j)) {u : Pl F} (e : SimpleTraceFormula.LocalCyclicExtension u (w i) m) (I : s.π.E →L[ℂ] s.π.E) (hI : ∀ x, I * s.π.L (finitePlaceEmbeddingGL (w i) (e.θ n x)) = s.π.L (finitePlaceEmbeddingGL (w i) x) * I) :
    ∃ Λ, IsTw e (P.loc (w i)) Λ ∧ ∀ φ, IsLocallyConstantCompactSupport₂ φ → HasTr (s.p P * (I * s.R (ProductTestFunction₃ w A (Function.update f i φ))) * s.p P) (Λ φ) := by
  obtain ⟨adm, van⟩ := side L n c s hn hc ι w A hw hA
  obtain ⟨uniq, lin, cyc, -⟩ := traceCalculus_holds s.π.E
  have l {φ} (h : IsLocallyConstantCompactSupport₂ φ) : ∀ k, IsLocallyConstantCompactSupport₂ (Function.update f i φ k) := (Function.forall_update_iff f fun _ => IsLocallyConstantCompactSupport₂).2 ⟨h, fun k _ => lcc k⟩
  have int {φ} (h : IsLocallyConstantCompactSupport₂ φ) : Integrable (ProductTestFunction₃ w A (Function.update f i φ)) s.μ := (Side.continuous_and_hasCompactSupport_Tf (soft L n) hw (hA.cc (soft L n)) (l h)).elim (Side.int_cc _)
  have ex (φ) (h : IsLocallyConstantCompactSupport₂ φ) : ∃ t, HasTr (s.p P * (I * s.R (ProductTestFunction₃ w A (Function.update f i φ))) * s.p P) t := by
    obtain ⟨_, a⟩ := trc s hn hc (adm _ (l h) ⟨j, by rwa [Function.update_of_ne ne]⟩) I
    obtain ⟨_, a, -⟩ := cyc _ (s.p P) _ a
    exact (cyc _ _ _ a).imp fun _ => And.right
  choose! Λ tr using ex
  obtain ⟨E, eq, inv⟩ := Left.factor hw A f i
  have sm (a : ℂ) {φ : GLv (Fin n) (w i) → ℂ} (h : IsLocallyConstantCompactSupport₂ φ) : IsLocallyConstantCompactSupport₂ (a • φ) := ⟨h.1.comp (a * ·), h.2.comp_left (mul_zero a)⟩
  have add (a : ℂ) {φ ψ} (h : IsLocallyConstantCompactSupport₂ φ) (k : IsLocallyConstantCompactSupport₂ ψ) : Λ (a • φ + ψ) = a * Λ φ + Λ ψ := by
    refine uniq _ _ _ (tr _ ⟨(sm a h).1.add k.1, (sm a h).2.add k.2⟩) ?_
    have : ProductTestFunction₃ w A (Function.update f i (a • φ + ψ)) = a • ProductTestFunction₃ w A (Function.update f i φ) + ProductTestFunction₃ w A (Function.update f i ψ) :=
      funext fun _ => by simp only [eq, Pi.add_apply, Pi.smul_apply, add_mul, smul_mul_assoc]
    rw [this, L2Setting.R, SimpleTraceFormulaKernel.Op_lin _ (int h) (int k), mul_add, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
    exact lin _ _ _ _ a (tr _ h) (tr _ k)
  refine ⟨Λ, ⟨fun _ _ h k => by simpa using add 1 h k, fun a _ h => by simpa [sub_smul, sub_mul] using add (a - 1) h h,
    fun φ h z => uniq _ _ _ (tr _ h) ?_, fun φ x h => ?_⟩, tr⟩
  · rw [mul_assoc, mul_assoc, show s.R (ProductTestFunction₃ w A (Function.update f i φ)) * s.p P = 0 from
      ContinuousLinearMap.ext fun y => (van P hP).1 _ (l h) (.inl ⟨i, by rwa [Function.update_self]⟩) _ (Side.p_mem s P y), mul_zero, mul_zero]
    exact Side.tr_zero
  let H := (Homeomorph.mulLeft (e.θ n x)⁻¹).trans (.mulRight x)
  refine uniq _ _ _ (tr (fun y => φ ((e.θ n x)⁻¹ * y * x)) ⟨h.1.comp_continuous H.continuous, h.2.comp_homeomorph H⟩) ?_
  have R : s.R (ProductTestFunction₃ w A (Function.update f i fun y => φ ((e.θ n x)⁻¹ * y * x))) =
      s.π.L (finitePlaceEmbeddingGL (w i) (e.θ n x)) * (s.R (ProductTestFunction₃ w A (Function.update f i φ)) * s.π.L (finitePlaceEmbeddingGL (w i) x)⁻¹) := by
    rw [← SimpleTraceFormulaKernel.Op_right _ (int h), ← SimpleTraceFormulaKernel.Op_left _ ((int h).comp_mul_right _), inv_inv, ← (finitePlaceEmbeddingGL (w i)).map_inv]
    simp only [eq, inv, Prod.snd_mul, MonoidHom.map_mul, Glob.cp_jF_self₂]
  have cm (g) : Commute (s.p P) (s.π.L g) := by
    have hZ : s.π.IrrSub (s.Z P) := ((cuspidalModelComparison_holds L n c s.μ s.D s.hD hn hc).2.2.1 _).2 ⟨P, hP, rfl⟩
    have : CompleteSpace (s.Z P) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    ext y; exact hZ.1.proj _ _
  rw [R, ← mul_assoc I, hI]
  generalize finitePlaceEmbeddingGL (w i) x = g
  obtain ⟨_, -, a⟩ := cyc _ (s.π.L g⁻¹) _ (tr _ h)
  obtain ⟨_, a, b⟩ := cyc _ (s.π.L g) _ a
  rw [mul_assoc _ _ (s.π.L g), show s.π.L g⁻¹ * s.π.L g = 1 from
    ContinuousLinearMap.ext fun y => (s.π.mul _ _ y).symm.trans (by rw [inv_mul_cancel]; exact s.π.one y), mul_one] at b
  simpa only [uniq _ _ _ b (tr _ h), mul_assoc, (cm _).left_comm, (cm _).eq] using a

theorem exists_tw (pr : (m + 1).Prime) (fr : Module.finrank F L = m + 1) (ord : orderOf σ = m + 1) (hn : 0 < n) {c : ℝ} (hc : 0 < c) {s : L2Setting L n c} {I}
    (hI : s.IsGaloisIntertwiner₂ σ.toRingEquiv I) {T N} (b : BaseChangeDecomposition σ m n T N) (ok : Ok L T N) {A} (hA : TensorTestFunction.T4 (mI L n) A) {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)} (co : ∀ u, IsCompactOpenSubgroup₄ (J u))
    (v : T) (t : SimpleSupercuspidalType v.1 n) (κ) {Φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ} (lcc : ∀ u, IsLocallyConstantCompactSupport₂ (Φ u)) (u : N) {P : Cusp L (Fin n)} (hP : Triv c P) :
    ∃ Λ, IsTw (b.le u) (P.loc (b.w u)) Λ ∧ ∀ φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ, IsLocallyConstantCompactSupport₂ (φ u) → (∀ x ≠ u, φ x = Φ x) →
      HasTr (s.p P * (cl I * s.R (ProductTestFunction₃ (placesAboveIndexed b) A (fL b J v t κ φ))) * s.p P) (Λ (φ u)) := by
  obtain ⟨l1, l2, -⟩ := local_field_facts_hold F L σ m n pr fr ord hn
  have dj : ∀ u ∈ T, u ∉ N := fun u a c => ok.2.1 u c (ok.1 u a)
  have re : IsEmpty (AutomorphicRepresentationsGL.RP L) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (w.1.comap (algebraMap F L))) (w.2.comap _)⟩
  have LT (u k) := (loct_holds₂ F L n _ _ (b.ιT u k) (b.ιT_ext u k).2.1).1 (fT J v t (κ k) u)
  refine (Left.exists_tw (Loct.indexedPlace_injective b l2 dj) hn hc hA hP (fL b J v t κ Φ) (Sum.forall.2 ⟨fun p => (LT p.2 p.1).1 (lcc_fT hn co _ _), lcc⟩) (.inr u) (.inl (0, v))
    Sum.inl_ne_inr ((LT v 0).2 (lcc_fT hn co _ _) (cuspLoc_fT hn _)) (b.le u) (cl I) fun x => ?_).imp fun Λ h => ⟨h.1, fun φ l e => ?_⟩
  · have := hI.int (finitePlaceEmbeddingGL (b.w u) x)
    rw [Loct.galois_conj_localEmbedding b l2 dj l1 re u x] at this
    exact ContinuousLinearMap.ext this
  rw [show fL b J v t κ φ = Function.update (fL b J v t κ Φ) (.inr u) (φ u) from
    Function.eq_update_iff.2 ⟨rfl, Sum.forall.2 ⟨fun _ _ => rfl, fun x k => e x (ne_of_apply_ne Sum.inr k)⟩⟩]
  exact h.2 _ l

end ArtinSoluble.X.CyclicBaseChange₂.Tr
