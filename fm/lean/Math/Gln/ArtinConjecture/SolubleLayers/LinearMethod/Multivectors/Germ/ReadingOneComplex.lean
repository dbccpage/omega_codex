import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ReadingSchur
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ReadingTrace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ReadingScalarProjection
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Operator
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.CyclicExtensions.Global
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.Pairing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.ApproximateEquivariance
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors.GermScalars
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {S : Set (RamanujanSelberg.Pl K)} {Z : Zeta F N 𝔰.𝔭 X} {Λ : ∀ v, Line (𝒦 v) N}

open ArtinGalois.Z (Geo Lev WittExtendedSubring auxiliaryObject₂)
variable {ι : Type} [Fintype ι]

variable (K N) in
abbrev KernelEvaluationPoint : Type := List (GL (Fin N) K × GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N × FiniteAdelicGeneralLinear₂ K N

variable (𝒦 𝒱 ι) in
abbrev Coords : Type := ((AllEmbeddings 𝒦 → 𝒱.d) → (AllEmbeddings 𝒦 → 𝒱.d) → ℂ_[p]) →L[ℂ_[p]] ι → ℂ_[p]

def flat (c : Coords 𝒦 𝒱 ι) : Kern K 𝒦 𝒱 →L[ℂ_[p]] KernelEvaluationPoint K N × ι → ℂ_[p] :=
  ⟨⟨⟨fun k z => c (k z.1.1 z.1.2.1 z.1.2.2) z.2, fun _ _ => funext fun z => congrFun (c.map_add _ _) z.2⟩, fun r _ => funext fun z => congrFun (c.map_smul r _) z.2⟩,
    continuous_pi fun z => (continuous_apply z.2).comp (c.continuous.comp (show Continuous fun k : Kern K 𝒦 𝒱 => k z.1.1 z.1.2.1 z.1.2.2 by fun_prop))⟩

variable (U S Z Λ) in
structure Stage {star Mx} {G : Geo B.toZ star Mx} (D : Lev G) (c : Coords 𝒦 𝒱 ι)
    (ℓ : (D.R →+* ℂ_[p]) → ArtinSoluble.Z.Form → (KernelEvaluationPoint K N × ι → ℂ_[p]) →L[ℂ_[p]] ℂ_[p]) : Prop where
  neat : IsNeat U
  fitsHolds : Fits X 𝒱 neat 1 S Λ
  scal : ∀ w : KernelEvaluationPoint K N × ι → Witt p, ∃ e, D.Scal e ∧ ∀ y π, D.OccursInComplex (.id _) y π → D.Acts (.id _) e y π (ℓ y π (w ·))
  ne : ∀ y π, D.OccursInComplex (.id _) y π → ∃ η, ClassOf X neat 1 π η ∧ ¬ Exact (X.level 𝒱 neat 1).IsCo η
  eq : ∀ y π, D.OccursInComplex (.id _) y π → ∀ k, Good U S Z Λ k → OperatorSummands.Scal (X.level 𝒱 neat 1) (Z.fund U) k (fun w => (eulerAt K π w).map 𝔰.Q.ι) (ℓ y π (flat c k))

theorem exists_cycle [IsTotallyComplex K] {ϰ π η} (fit : Fits X 𝒱 hU ϰ S Λ) (cl : ClassOf X hU ϰ π η) (ne : ¬ Exact (X.level 𝒱 hU ϰ).IsCo η) :
    ∃ z : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d) →L[ℂ_[p]] ℂ_[p], z η = 1 ∧ ∀ ξ, Exact (X.level 𝒱 hU ϰ).IsCo ξ → z ξ = 0 := by
  obtain ⟨w, hw, z, -, z2, z3⟩ := KernelPairing.exists_cycle (KernelPairing.norm_σ fit) cl.mem cl.closed
  have n : z η ≠ 0 := fun e => ne (((KernelPairing.bd _).add_mem_iff_left hw).1 (by
    rw [show η + w = 0 from funext₃ fun s a i => by simpa [e] using z3 s a i]; exact zero_mem _))
  exact ⟨(z η)⁻¹ • z, inv_mul_cancel₀ n, fun ξ h => mul_eq_zero_of_right _ (z2 ξ h)⟩

theorem exists_hasSum {A : Op.Aux p K} (fit : Fits X 𝒱 hU 1 S Λ) (le : S ⊆ A.S) {f : (FiniteAdeles₈ K)ˣ → ℂ_[p]} (hf : IsRay A.S f) (val : ∀ y, f y = 0 ∨ f y = 1)
    (c : Coords 𝒦 𝒱 ι) (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) :
    ∃ w : KernelEvaluationPoint K N × ι → _ → Witt p, ∀ z, HasSum (fun α => w z α * c (KernelTranslationLemmas.tv t α) z.2) (flat c (kerOf (1 : U →* ℂ_[p]ˣ) Z A f t) z) := by
  have std := fit.std_of_le le
  have reg : IsReg A.cut A.S (A.fn (1 : U →* ℂ_[p]ˣ)) := std.isReg
  refine ⟨fun z α => ⟨Z.coef A.cut A.S f (A.fn (1 : U →* ℂ_[p]ˣ)) z.1.1 z.1.2.1 z.1.2.2 α, ?_⟩, fun z =>
    (Pi.hasSum.mp (c.hasSum (Z.hasSum_ker reg hf (KernelTranslationLemmas.null_tensorVector t) z.1.1 z.1.2.1 z.1.2.2)) z.2).congr_fun fun α => (congrFun (c.map_smul _ _) z.2).symm⟩
  have : Op.Level.IsStd p (⟨U, hU, 1⟩ : Op.Level K N (Witt p) Unit) A.S 1 := ⟨std.le, std.prod, fun a h => (std.full a h).imp fun _ h => ⟨h.1, rfl⟩, .const 1, by simp⟩
  let V : Subgroup (FiniteAdeles₈ K)ˣ := ⟨⟨⟨{u | ∀ y, f (y * part A.S u) = f y}, fun a b y => by rw [map_mul, ← mul_assoc, b, a]⟩, by simp⟩, fun h y => by rw [← h]; simp⟩
  obtain ⟨n, y, m, e⟩ := Z.exists_coef_eq this.isReg ⟨V, V.isOpen_of_mem_nhds hf⟩ z.1.2.1 z.1.2.2
  have k := Aux.map_fn (A := A) (algebraMap (Witt p) ℂ_[p]) (U := U) 1
  rw [MonoidHom.comp_one] at k
  rw [← k]
  refine Set.mem_of_eq_of_mem (e _ (Algebra.ofId _ _) f (fun _ => id) _ _) ((Witt p).sum_mem fun i _ => mul_mem ?_ (m ..).2)
  obtain e | e := val (y i) <;> simp [e]

theorem continuous_read {V I T : Type} [AddCommGroup V] [Module ℂ_[p] V] (f : V →ₗ[ℂ_[p]] ℂ_[p]) (t : Finset T) (x : ι → T → I) (v : ι → T → V) :
    Continuous fun k : I → ℂ_[p] => f (∑ j, ∑ u ∈ t, k (x j u) • v j u) := by
  simp only [map_sum, map_smul]; fun_prop

theorem under_iff {v w} : ArtinGalois.Z.Under K v w ↔ w = C.Zeta.pl K v := (IsDedekindDomain.HeightOneSpectrum.ext_iff (y := C.Zeta.pl K v)).symm

theorem pls_above_eq_of_tame (sub : S ⊆ tame p K) : auxiliaryObject₂ K (above p S \ {v | v.char = p}) = S := Set.ext fun w =>
  ⟨fun ⟨v, h, u⟩ => (h.1.resolve_left h.2).elim fun w' k => by rw [under_iff.mp u, ← under_iff.mp k.2]; exact k.1,
    fun h => (C.Zeta.CyclicExtensions.place_surjective₅ w).imp fun v e => have u := under_iff.mpr e.symm; ⟨⟨.inr ⟨w, h, u⟩, (mem_tame u).mp (sub h)⟩, u⟩⟩

section
variable {δ δ' A : Type} [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] [CommRing A] [Algebra ℂ_[p] A]

def coords {b} {V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]} {ρ : FiniteAdelicGeneralLinear₂ K N → Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p]} (c : OperatorSummands.Conj b V ρ) : Coords 𝒦 𝒱 (δ × δ) := LinearMap.toContinuousLinearMap
  ⟨⟨fun k z => (c.A * Matrix.of k * c.A') z.1 z.2, fun _ _ => by simp only [← of_add_of, Matrix.mul_add, Matrix.add_mul]; rfl⟩,
    fun _ _ => by simp only [← smul_of, Matrix.mul_smul, Matrix.smul_mul]; rfl⟩

theorem isCoc_conj {σ σ'} {k : Ker K N A δ' δ'} (e : FiniteAdelicGeneralLinear₂ K N →* ℂ_[p]) (gl : ∀ γ, e (iK K N γ) = 1) (M : Matrix δ δ' A) (M' : Matrix δ' δ A) (inv : M' * M = 1)
    (H : OperatorSummands.IsCoc ⟨U, hU, σ'⟩ k) (h : ∀ u : U, M * σ' u * M' = e u • (σ : U →* Matrix δ δ A) u) :
    OperatorSummands.IsCoc ⟨U, hU, σ⟩ fun τ a a' => e (a' / a) • (M * k τ a a' * M') := by
  refine ⟨⟨fun t n => by ext; simp [H.1.deg t n], fun t n => by ext; simp [H.1.rel t n], fun γ t a a' => ?_, fun (u : U) (u' : U) t a a' => ?_⟩, ?_⟩
  · simp only [H.1.left, map_div, map_mul, gl, one_mul]
  · have := congrArg (M * · * M') (H.1.right u u' t a a')
    have i (x : Matrix δ' δ A) : M' * (M * x) = x := by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]
    simp only [← fun u => (inv_smul_eq_iff₀ ((Group.isUnit _).map e).ne_zero).mpr (h u), Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul, map_div, map_mul, i] at this ⊢
    rw [this]; congr 1; have := ((Group.isUnit u'.1).map e).ne_zero; field_simp
  · funext t a a'
    have := congrArg (e (a' / a) • mulRightLinearMap δ ℂ_[p] M' ∘ₗ mulLeftLinearMap δ' ℂ_[p] M :) (congrFun₃ H.2 t a a')
    rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply] at this ⊢
    rw [ArtinSoluble.Z.K.map_cob] at this
    exact this.trans (LinearMap.map_zero _)

variable {G : Geo B.toZ false {v | v.char = p}} (D : Lev G)

def pushLinearMap (y : D.R →+* A) : D.GradedEndomorphismCoordinates ℂ_[p] →ₗ[ℂ_[p]] ArtinGalois.Z.GradedMatrixEnd G.rk A :=
  ⟨⟨(D.push · y), fun _ _ => by ext; simp [Lev.push, add_smul, Finset.sum_add_distrib]⟩, fun _ _ => by ext; simp [Lev.push, mul_smul, Finset.smul_sum]⟩

def ofEnd (e : ArtinGalois.Z.GradedMatrixEnd G.rk D.R) : D.GradedEndomorphismCoordinates ℂ_[p] := fun n a b β => D.b.repr (e n a b) β

theorem push_ofEnd {y : D.R →+* A} (h : D.IsCoefficientAlgebraMap (.id _) y) (e n a b) : pushLinearMap D y (ofEnd D e) n a b = y (e n a b) := by
  rw [← D.b.sum_repr (e n a b), map_sum]
  change ∑ β, ofEnd D e n a b β • y (D.b β) = _
  exact Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, h]; rfl

theorem exists_scalar (y π) (o : D.OccursInComplex (.id _) y π) : ∃ φ : D.GradedEndomorphismCoordinates ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p], ∀ e s, D.Acts (.id _) e y π s → φ e = s := by
  obtain ⟨-, -, x, m, n⟩ := o
  obtain ⟨f, ne, z⟩ := Submodule.exists_le_ker_of_notMem n
  refine ⟨⟨⟨fun e => f (pushLinearMap D y e G.q *ᵥ x) / f x, by simp [add_mulVec, add_div]⟩, by simp [smul_mulVec, mul_div_assoc]⟩, fun e s h => (div_eq_iff ne).mpr ?_⟩
  exact (LinearMap.sub_mem_ker_iff.mp (z (h x m))).trans (f.map_smul _ _)

theorem exists_rows (fin : (auxiliaryObject₂ G.K G.S).Finite) :
    ∃ (h : Op.IsNeat D.U) (σ : D.U →* Matrix (Fin G.nd) (Fin G.nd) D.R), (∀ u x, D.ρ u⁻¹ x = x ᵥ* σ u) ∧
      (∀ u i j, ∃ o : G.O, o = G.V u.1⁻¹ j i ∧ σ u i j = (D.κ u)⁻¹.val * algebraMap _ _ o) ∧ Op.Level.IsStd p ⟨D.U, h, σ⟩ (auxiliaryObject₂ G.K G.S ∩ Op.tame p G.K) D.κ⁻¹ := by
  have lev : ArtinGalois.Z.IsLevelK (auxiliaryObject₂ G.K G.S) D.U D.κ⁻¹ := by
    obtain ⟨J, J', a, b, c, d, e⟩ := D.lev
    have le : auxiliaryObject₂ G.K (G.S \ {v | v.char = p}) ⊆ auxiliaryObject₂ G.K G.S := fun _ ⟨v, h, u⟩ => ⟨v, h.1, u⟩
    exact ⟨J, J', a, fun w n => b w fun h => n (le h), c, d, fun u h => inv_eq_one.mpr (e u fun w k => h w (le k))⟩
  let σ : D.U →* Matrix (Fin G.nd) (Fin G.nd) D.R := ⟨⟨fun u => (D.ρ u⁻¹).toMatrix'ᵀ, by simp⟩, by simp [LinearMap.toMatrix'_mul]⟩
  have ⟨J, _, o, _, _, m, _⟩ := lev
  have int (u : D.U) := G.lat.2.1 u.1⁻¹ fun w => (o w).2.1 ((m _).1 u⁻¹.2 w)
  have e (u i j) : σ u i j = (D.κ u)⁻¹.val * algebraMap G.O _ ⟨_, int u j i⟩ := by simp [σ, D.coef u⁻¹ (.of fun i j => ⟨_, int u i j⟩) rfl]
  refine ⟨Op.isNeat_of_isLevel fin lev, σ, by simp [σ, vecMul_transpose], fun u i j => ⟨⟨_, int u j i⟩, rfl, e u i j⟩,
    Fam.Source.isStd_of_level fin lev fun (u : D.U) t => show σ u = (D.κ u)⁻¹.val • 1 from ?_⟩
  have : G.V u.1⁻¹ = G.V 1 := by rw [← OperatorSummands.lat_tame G.lat u.1⁻¹, map_inv]; exact congrArg (G.V ·⁻¹) t.symm
  rw [← σ.map_one]; ext i j; rw [Matrix.smul_apply, e, e]; simp [this]

variable [Algebra B.F₀ G.K] [IsScalarTower B.F₀ G.K Qb] {X : Frame 𝔰.Q G.K 𝒦} {𝒱 : Weight G.N} {b : ℕ}

theorem exists_bridge (odd : G.N = 2 * b + 1) (c : OperatorSummands.Conj b G.V (X.rep 𝒱)) (hU : IsNeat D.U) :
    ∃ (σ : D.U →* Matrix (Fin G.nd) (Fin G.nd) D.R) (I r : _), OperatorSummands.IsCochainSummand ⟨D.U, hU, σ⟩ D.C (auxiliaryObject₂ G.K G.S) D.Tm I r ∧
      (∀ (A : Type) [CommRing A] [Algebra ℂ_[p] A] (y : D.R →+* A), D.IsCoefficientAlgebraMap (.id _) y → ∀ u i j, y (σ u i j) = y ↑(D.κ u)⁻¹ * algebraMap _ A (G.V u.1⁻¹ j i)) ∧
      ∀ y π, D.OccursInComplex (.id _) y π → ∀ x ∈ D.E (.id _) y π, OperatorSummands.IsEig ⟨D.U, hU, σ⟩ D.C (auxiliaryObject₂ G.K G.S) D.Tm y
        (fun w => ((eulerAt G.K π w).map 𝔰.Q.ι).comp (.C ((Ideal.absNorm w.asIdeal : ℂ_[p]) ^ b) * .X)) x := by
  have fin := finite_pls_of_isFinitePlaceSet G.mod.finS
  obtain ⟨_, σ, hρ, hσ, std⟩ := exists_rows D fin
  obtain ⟨I, r, summ⟩ := OperatorSummands.exists_isCochainSummand (L := ⟨D.U, hU, σ⟩) hρ D.summ
  refine ⟨σ, I, r, summ, fun A _ _ y h u i j => ?_, fun y π ⟨_, ⟨wt, _⟩, _⟩ x hx => ⟨hx.1, ?_⟩⟩
  · obtain ⟨o, a, b⟩ := hσ u i j
    rw [b, map_mul, h o, a]; rfl
  replace std : (OperatorSummands.lev ⟨D.U, hU, σ⟩ y).IsStd p (auxiliaryObject₂ G.K G.S ∩ tame p G.K) ((Units.map y.toMonoidHom).comp D.κ⁻¹) :=
    ⟨std.le, std.prod, fun a h => (std.full a h).imp fun u e => ⟨e.1, by rw [MonoidHom.comp_apply, e.2, map_one]⟩, std.smooth.comp (Units.map y.toMonoidHom), fun u e =>
      (congrArg y.mapMatrix (std.σ_eq u e)).trans (by rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ y.map_mul, Matrix.map_one _ y.map_zero y.map_one]; rfl)⟩
  filter_upwards [fin.eventually_cofinite_notMem, (X.range_place ▸ Set.finite_range X.pl).eventually_cofinite_notMem] with w hw tm
  refine ⟨hw, ?_, fun j le => ?_⟩
  · rintro g _ ⟨θ, m, rfl⟩
    obtain ⟨c, hc, e, -⟩ := StandardTests.exists_cor std ⟨not_not.mp tm, fun m => hw m.1⟩ g
    exact ⟨_, hc.isCo_hecke m, (hc.cob_hecke θ).trans (e _ (OperatorSummands.isCo_cob _ m))⟩
  obtain ⟨v, e⟩ := C.Zeta.CyclicExtensions.place_surjective₅ w
  have u := under_iff.mpr e.symm
  have := hx.2 v (fun h => hw ⟨v, h, u⟩) w u j (wt.2.1 ▸ le)
  rw [wt.2.1.trans odd] at this
  rw [Fam.Source.eigen_eq _ _ (le.trans odd.le), eulerAt_eq wt.1 u, 𝔰.ι_eq]
  exact this

set_option maxHeartbeats 600000 in
theorem exists_stage (Z : Zeta F G.N 𝔰.𝔭 X) {Λ : ∀ v, Line (𝒦 v) G.N} (max : ∀ v, (Λ v).IsMax) {g} (hX : X.Along g) (odd : G.N = 2 * b + 1)
    (c : OperatorSummands.Conj b G.V (X.rep 𝒱)) (wt : G.k = fun _ => 𝒱.wt) {S : Set (RamanujanSelberg.Pl G.K)} (fin : S.Finite) (sub : S ⊆ tame p G.K) (eS : G.S = above p S) :
    ∃ U ℓ, Stage U S Z Λ D (coords c) ℓ := by
  have := X.totallyComplex
  have lev := D.lev
  rw [eS, pls_above_eq_of_tame sub] at lev
  have hU := isNeat_of_isLevel fin lev
  have le (u : D.U) (w) : ArtinGalois.Z.cpt w u.1 ∈ RamanujanSelberg.KO w G.N := by obtain ⟨J, _, a, -, -, b, -⟩ := lev; exact (a w).2.1 ((b u).mp u.2 w)
  obtain ⟨U, neat, t, fit, tr⟩ := exists_trace 𝒱 hU Z lev fin sub max
  obtain ⟨σ, I, r, summ, eσ, eig⟩ := exists_bridge D odd c hU
  obtain ⟨J, _, x, a, chain, acts⟩ := summ.exists_mat Z.isFund
  obtain ⟨pr, scal, fix⟩ := exists_proj D (by simp [wt])
  let ϰ {A : Type} [CommRing A] (y : D.R →+* A) : D.U →* Aˣ := (Units.map y.toMonoidHom).comp D.κ⁻¹
  have eϰ {A : Type} [CommRing A] (y : D.R →+* A) (u) : (ϰ y u : A) = y ↑(D.κ u)⁻¹ := rfl
  have ker {A : Type} [CommRing A] (y : D.R →+* A) : D.κ.ker ≤ (ϰ y).ker := fun u (h : _ = _) => Units.ext (by simp [eϰ, h])
  clear_value ϰ
  obtain ⟨M, eM⟩ : ∃ M : (KernelEvaluationPoint G.K G.N × Fin G.nd × Fin G.nd → ℂ_[p]) →ₗ[ℂ_[p]] D.GradedEndomorphismCoordinates ℂ_[p], ∀ k, M k = ∑ j, ∑ u ∈ t,
      k (((x j).1, (x j).2.1, (x j).2.2.1 * u), (x j).2.2.2) • c.e ((x j).2.2.1 / (x j).2.1) • ofEnd D ((D.κ u)⁻¹.1 • a j) :=
    ⟨{ toFun k := ∑ j, ∑ u ∈ t, k (((x j).1, (x j).2.1, (x j).2.2.1 * u), (x j).2.2.2) • c.e ((x j).2.2.1 / (x j).2.1) • ofEnd D ((D.κ u)⁻¹.1 • a j)
       map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' _ _ := by simp [mul_smul, Finset.smul_sum] }, fun _ => rfl⟩
  have push {A : Type} [CommRing A] [Algebra ℂ_[p] A] {y : D.R →+* A} (h : D.IsCoefficientAlgebraMap (.id _) y) (k : Kern G.K 𝒦 𝒱) : D.push (M (flat (coords c) k)) y =
      OperatorSummands.mat x a y fun τ a a' => c.e (a' / a) • (c.A.map (algebraMap _ A) * trace t (ϰ y) k τ a a' * c.A'.map (algebraMap _ A)) := by
    change pushLinearMap D y _ = _
    ext n i i'
    have e (z) : flat (coords c) k z = (c.A * k z.1.1 z.1.2.1 z.1.2.2 * c.A') z.2.1 z.2.2 := rfl
    simp only [eM, map_sum, map_smul, OperatorSummands.mat, GermScalars.trace, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, Finset.sum_apply, Matrix.sum_apply,
      Pi.smul_apply, Matrix.smul_apply, push_ofEnd D h, Finset.smul_sum, Finset.sum_smul, Matrix.map_apply, smul_eq_mul, e, eϰ]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Algebra.smul_def, map_mul]; ring
  replace chain (k : Kern G.K 𝒦 𝒱) (g : Good U S Z Λ k) : D.Chain (.id _) (M (flat (coords c) k)) := fun A _ _ y h => by
    rw [push h]
    refine chain A y _ (isCoc_conj c.e c.character_rationalPoint_eq_one _ _ (by rw [← Matrix.map_mul, c.inv']; simp) ((tr k g).1 A _ (ker y)) fun u => ?_)
    change c.A.map (algebraMap ℂ_[p] A) * ((ϰ y u : A) • (X.rep 𝒱 u).map (algebraMap ℂ_[p] A)) * c.A'.map (algebraMap ℂ_[p] A) = _
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, c.eq _ (le u)]
    ext; simp [eσ A y h, eϰ]; rw [Algebra.smul_def, mul_left_comm]; rfl
  replace acts {k : Kern G.K 𝒦 𝒱} (g : Good U S Z Λ k) {y π s} (o : D.OccursInComplex (.id _) y π)
      (h : OperatorSummands.Scal (X.level 𝒱 neat 1) (Z.fund U) k (fun w => (eulerAt G.K π w).map 𝔰.Q.ι) s) : D.Acts (.id _) (M (flat (coords c) k)) y π s := fun z m => by
    rw [push o.1]
    refine acts _ y _ _ s ?_ _ ?_ z (eig y π o z m)
    · have e (η : AdelicCochain G.K G.N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)) : ZetaEigenvalues.tr 1 η = η := funext₂ fun s a => congrArg (η s) (mul_one a)
      have := c.scal (hU := hU) (σ := y.mapMatrix.toMonoidHom.comp σ) (σ' := (X.level 𝒱 hU (ϰ y)).σ) (d := 1) (x := 1) (k := trace t (ϰ y) k) (f := Z.fund D.U) (s := s)
        (H := fun w => (eulerAt G.K π w).map 𝔰.Q.ι) (fun u => by
          change c.A * ((ϰ y u : ℂ_[p]) • X.rep 𝒱 u) * c.A' = _
          rw [Matrix.mul_smul, Matrix.smul_mul, c.eq _ (le u)]
          ext; simp [eσ _ y o.1, eϰ]; rw [mul_left_comm]; rfl) fun η m => by rw [one_smul, e]; exact (tr k g).2 _ (ker y) _ _ h η m
      unfold OperatorSummands.Conj.ker at this
      simp only [one_mul, mul_one, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at this ⊢
      exact this
    obtain ⟨n, e⟩ := (Nat.even_mul_pred_self G.N).two_dvd
    rw [Geo.q, ArtinGalois.Z.deg, low, Nat.choose_two_right, e, IsTotallyComplex.finrank G.K, mul_mul_mul_comm]; simp
  choose! φ hφ using exists_scalar D
  refine ⟨U, fun y π => ⟨φ y π ∘ₗ pr ∘ₗ M, ?_⟩, neat, fit, fun w => ?_, fun y π o => ?_, fun y π o k g => ?_⟩
  · change Continuous fun k => φ y π (pr (M k))
    simp only [eM, ← LinearMap.comp_apply (φ y π) pr]; exact continuous_read _ _ _ _
  · have h := scal (M (w ·)) fun _ _ _ _ => by
      simp only [eM, Finset.sum_apply]
      exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (le_sup_right (a := G.O) (w _).2) (mul_mem (le_sup_right (a := G.O) (c.witt _)) (le_sup_left (a := G.O) (Subtype.prop _)))
    refine ⟨_, h, fun y π o => ?_⟩
    obtain ⟨s, h⟩ := h.2.2 y π o
    obtain rfl := hφ y π o _ _ h
    exact h
  · by_contra! ex
    have g : Good (𝒱 := 𝒱) U S Z Λ 0 := ⟨⟨∅, Set.finite_empty, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, by funext t; exact (ArtinSoluble.Z.K.map_cob (0 : ℤ →+ FiniteAdelicGeneralLinear₂ G.K G.N → FiniteAdelicGeneralLinear₂ G.K G.N → Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p]) 0 t).symm,
      fun s _ _ => by cases s <;> ext <;> simp [kernelTranslate], by simp⟩, fun e _ => e.map_zero, fun _ s _ => by cases s <;> ext <;> simp [kernelTranslate]⟩
    have key (s : ℂ_[p]) := hφ y π o _ s (acts g o fun η m => sub_mem (by
      obtain ⟨s, h⟩ := g.scal hX sub fit max (wt ▸ o.2.1.1)
      exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem (ZetaEigenvalues.bd _) s (ex η m))).mp (h η m)) (Submodule.smul_mem _ s (ex η m)))
    exact zero_ne_one ((key 0).symm.trans (key 1))
  have schur {y π} (o : D.OccursInComplex (.id _) y π) := g.scal hX sub fit max (π := π) (wt ▸ o.2.1.1)
  obtain ⟨s, h⟩ := schur o
  have := hφ y π o _ _ (acts g o h)
  rw [← fix _ (chain k g) fun y π o => (schur o).imp fun _ => acts g o] at this
  subst this; exact h

end

theorem rep_congr (Y : Frame 𝔰.Q K 𝒦) (π : ∀ v, FiniteAdeles₈ K →+* 𝒦 v) (ct : ∀ v, Continuous (π v))
    (e : ∀ σ x, 𝔰.Q.j (Y.emb σ x) = σ.2 (π σ.1 (algebraMap K _ x))) : Y.rep 𝒱 = 𝒱.twist (fun σ : AllEmbeddings 𝒦 => (embIn ℂ_[p] σ.2).comp (π σ.1)) 1 := by
  obtain rfl : Y.π = π := funext fun v => DFunLike.ext' (ArtinSoluble.Z.K.Ad.denseRange_algebraMap.equalizer (Y.cont v) (ct v)
    (funext fun x => (𝒦 v).val.injective ((Y.j_emb ⟨v, (𝒦 v).val⟩ x).symm.trans (e _ x))))
  rfl

variable (𝔰 F) in
theorem exists_coords (G : Geo B.toZ false {v | v.char = p}) {π} (wt : ArtinGalois.Z.HasWeights₂ π G.K G.k) (wt' : ArtinGalois.Z.HasWeights₂ π G.K fun _ => 𝒱.wt) (max : ∀ v, (Λ v).IsMax) :
    ∃ s : Set (Coords 𝒦 𝒱 (Fin G.nd × Fin G.nd)), s.Finite ∧ ∀ {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K] [IsScalarTower B.F₀ K Qb]
      {X : Frame 𝔰.Q K 𝒦} (Z : Zeta F N 𝔰.𝔭 X), K = G.K → ∀ g, X.Along g →
      ∀ S : Set (RamanujanSelberg.Pl K), S.Finite → S ⊆ tame p _ → ∀ S' T mod rk (D : Lev ({ G with S := S', T := T, mod := mod, rk := rk } : Geo B.toZ false {v | v.char = p})),
        S' = above p S → ∃ c ∈ s, ∃ U ℓ, Stage U S Z Λ D c ℓ := by
  obtain rfl : G.N = N := wt.2.1.symm.trans wt'.2.1
  have hk : G.k = fun _ => 𝒱.wt := funext fun σ => by
    obtain ⟨g, e⟩ := CentralCharacterReciprocity.exists_aut G.K Qb.toC σ (Subsingleton.elim _ _)
    have := (wt.2.2 g).symm.trans (wt'.2.2 g)
    obtain rfl : σ = Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap G.K Qb)) := RingHom.ext e
    exact ((G.lat.1 _).range_inj 𝒱.anti).mp (by simpa [← Finset.coe_inj] using this)
  obtain ⟨b, odd⟩ := G.odd
  have (e : AllEmbeddings 𝒦 ≃ (G.K →+* ℂ)) : ∃ d, ∀ [Algebra B.F₀ G.K] [IsScalarTower B.F₀ G.K Qb] (X : Frame 𝔰.Q G.K 𝒦) g,
      X.Along g → X.emb = e → ∃ c : OperatorSummands.Conj b G.V (X.rep 𝒱), coords c = d := by
    by_contra! n
    obtain ⟨_, _, X, g, hX, eq, -⟩ := n 0
    have c := OperatorSummands.nonempty_conj hX odd 𝒱 (hk ▸ G.lat)
    have a := X.j_emb
    have ct := X.cont
    rw [rep_congr X _ ct a] at c
    obtain ⟨c⟩ := c
    obtain ⟨_, _, Y, -, -, eq', n⟩ := n (coords c)
    rw [eq, ← eq'] at a
    rw [rep_congr Y _ ct a] at n
    exact n c rfl
  choose d hd using this
  refine ⟨_, Set.finite_range d, ?_⟩
  rintro K _ _ _ X Z rfl g hX S fin sub S' T mod rk D eS
  obtain ⟨c, e⟩ := hd _ X g hX rfl
  exact ⟨_, ⟨_, e.symm⟩, exists_stage D Z max hX odd c hk fin sub eS⟩

end ArtinSoluble.L.Multivectors.GermScalars
