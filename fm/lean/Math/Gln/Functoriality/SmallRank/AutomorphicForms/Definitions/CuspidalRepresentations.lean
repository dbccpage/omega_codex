import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable (K : Type) [Field K] [NumberField K]
abbrev RP := {w : InfinitePlace K // w.IsReal}
abbrev CP := {w : InfinitePlace K // w.IsComplex}
abbrev FiniteAdeles₄ := FiniteAdeleRing (𝓞 K) K
variable {K}
def ev (v : Pl K) : FiniteAdeles₄ K →+* Fv K v where
  toFun a := a v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
theorem ext_ev {a b : FiniteAdeles₄ K} (h : ∀ v, ev v a = ev v b) : a = b := FiniteAdeleRing.ext K h
instance instFintypeRP : Fintype (RP K) := Fintype.ofFinite _
instance instFintypeCP : Fintype (CP K) := Fintype.ofFinite _
def reE (w : RP K) : K →+* ℝ := InfinitePlace.embedding_of_isReal w.2
def coE (w : CP K) : K →+* ℂ := w.1.embedding
variable (K)
abbrev IdeleGroup₃ := ((RP K → ℝˣ) × (CP K → ℂˣ)) × (FiniteAdeles₄ K)ˣ
def principalIdele₂ : Kˣ →* IdeleGroup₃ K :=
  ((MonoidHom.pi fun w => Units.map (reE w).toMonoidHom).prod
    (MonoidHom.pi fun w => Units.map (coE w).toMonoidHom)).prod (FiniteAdeleRing.unitEmbedding (𝓞 K) K)
structure Hecke where
  χ : IdeleGroup₃ K →* ℂˣ
  cont : Continuous χ
  triv : ∀ a, χ (principalIdele₂ K a) = 1
variable {K}
def abI (x : IdeleGroup₃ K) : ℝ := (∏ w, |(x.1.1 w : ℝ)|) * (∏ w, ‖(x.1.2 w : ℂ)‖ ^ 2) * ∏ᶠ v, ‖ev v x.2.val‖
open Classical in
def upd (v : Pl K) (a : FiniteAdeles₄ K) (x : Fv K v) : FiniteAdeles₄ K := ⟨Function.update (fun w => a w) v x, by
  filter_upwards [a.2, (Set.finite_singleton v).eventually_cofinite_notMem] with w h h'
  rw [Function.update_of_ne h']; exact h⟩
theorem ev_update_self (v : Pl K) (a : FiniteAdeles₄ K) (x : Fv K v) : ev v (upd v a x) = x := by
  classical
  show Function.update (fun w => a w) v x v = x
  simp
theorem ev_update_ne {v w : Pl K} (h : w ≠ v) (a : FiniteAdeles₄ K) (x : Fv K v) : ev w (upd v a x) = ev w a := by
  classical
  show Function.update (fun w => a w) v x w = a w
  simp [h]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def jM (v : Pl K) : Matrix ι ι (Fv K v) →* Matrix ι ι (FiniteAdeles₄ K) where
  toFun g := of fun a b => upd v ((1 : Matrix ι ι (FiniteAdeles₄ K)) a b) (g a b)
  map_one' := by
    refine Matrix.ext fun a b => ext_ev fun w => ?_
    by_cases h : w = v
    · subst h; simp [ev_update_self, one_apply, apply_ite (ev w)]
    · simp [ev_update_ne h]
  map_mul' g g' := by
    refine Matrix.ext fun a b => ext_ev fun w => ?_
    by_cases h : w = v
    · subst h; simp [ev_update_self, mul_apply]
    · simp [ev_update_ne h, mul_apply, one_apply, apply_ite (ev w)]
def localIdeleEmbedding₂ (v : Pl K) (x : (Fv K v)ˣ) : IdeleGroup₃ K := (1, ⟨upd v 1 x.val, upd v 1 x⁻¹.val,
  ext_ev fun w => by
    by_cases h : w = v
    · subst h; simp [ev_update_self]
    · simp [ev_update_ne h],
  ext_ev fun w => by
    by_cases h : w = v
    · subst h; simp [ev_update_self]
    · simp [ev_update_ne h]⟩)
variable (K ι)
abbrev GA := ((RP K → GL ι ℝ) × (CP K → GL ι ℂ)) × GL ι (FiniteAdeles₄ K)
def rationalToAdelicGL₄ : GL ι K →* GA K ι :=
  ((MonoidHom.pi fun w => GeneralLinearGroup.map (reE w)).prod
    (MonoidHom.pi fun w => GeneralLinearGroup.map (coE w))).prod
    (GeneralLinearGroup.map (algebraMap K (FiniteAdeles₄ K)))
variable {K ι}
def adelicDet (g : GA K ι) : IdeleGroup₃ K :=
  ((fun w => GeneralLinearGroup.det (g.1.1 w), fun w => GeneralLinearGroup.det (g.1.2 w)),
    GeneralLinearGroup.det g.2)
def scA (z : IdeleGroup₃ K) : GA K ι :=
  ((fun w => GeneralLinearGroup.scalar ι (z.1.1 w), fun w => GeneralLinearGroup.scalar ι (z.1.2 w)),
    GeneralLinearGroup.scalar ι z.2)
def aI (t : ℝ) : IdeleGroup₃ K := ((fun _ => Units.mk0 (Real.exp t) (Real.exp_ne_zero t),
  fun _ => Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t)), 1)
def finitePlaceEmbeddingGL (v : Pl K) : GL ι (Fv K v) →* GA K ι := (MonoidHom.inr _ _).comp (Units.map (jM v))
open Classical in
def jR (w : RP K) : GL ι ℝ →* GA K ι :=
  (MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL ι ℝ) w))
open Classical in
def jC (w : CP K) : GL ι ℂ →* GA K ι :=
  (MonoidHom.inl _ _).comp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL ι ℂ) w))
variable (K ι)
def G1 : Subgroup (GA K ι) := Subgroup.closure {g | abI (adelicDet g) = 1}
instance (priority := high) g1Meas : MeasurableSpace (G1 K ι) := borel _
def Γ1 : Subgroup (G1 K ι) := (rationalToAdelicGL₄ K ι).range.subgroupOf _
def adelicUnipotentRadical (wt : ι → ℤ) : Subgroup (GA K ι) := Subgroup.closure
  {g | (∀ w, SymplecticTransfer.Rad wt (g.1.1 w).val) ∧ (∀ w, SymplecticTransfer.Rad wt (g.1.2 w).val) ∧ SymplecticTransfer.Rad wt g.2.val}
variable [LinearOrder ι]
def 𝒩 : Set (Subgroup (G1 K ι)) := {U | ∃ c : ι, (∃ b, c < b) ∧
  U = (adelicUnipotentRadical K ι fun a => if a ≤ c then 1 else 0).subgroupOf _}
variable {K ι}
def res1 : (GA K ι → ℂ) →ₗ[ℂ] (G1 K ι → ℂ) := LinearMap.funLeft ℂ ℂ Subtype.val
def Cen (V : Submodule ℂ (GA K ι → ℂ)) (s : ℂ) : Prop :=
  ∀ φ ∈ V, ∀ (t : ℝ) g, φ (scA (aI t) * g) = Complex.exp (s * t) * φ g
def IsCusp (V : Submodule ℂ (GA K ι → ℂ)) : Prop := (∃ s, Cen V s) ∧
  ∃ (μ : Measure (G1 K ι)) (D : Set (G1 K ι)), μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K ι) D μ ∧
    SymplecticTransfer.CuspRep (Γ1 K ι) (𝒩 K ι) μ D (V.map res1)
def Cusp (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] :
    Type := {V : Submodule ℂ (GA K ι → ℂ) // IsCusp V}
open Classical in
def Cusp.orElse (π : Cusp K ι) (V : Submodule ℂ (GA K ι → ℂ)) : Cusp K ι :=
  if h : IsCusp V then ⟨V, h⟩ else π
def Cusp.Unitary (π : Cusp K ι) : Prop := ∃ s : ℂ, s.re = 0 ∧ Cen π.1 s
def Cusp.IsLoc (π : Cusp K ι) (v : Pl K) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι v)) : Prop := ρ.Good ∧
  ∃ j : ρ.Y →ₗ[ℂ] (GA K ι → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π.1) ∧ ∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (finitePlaceEmbeddingGL v g) (j y)
instance {H : Type} [Group H] : Nonempty (AutomorphicComparison.Rp H) := ⟨⟨ℂ, 1⟩⟩
def Cusp.loc (π : Cusp K ι) (v : Pl K) : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι v) := Classical.epsilon (π.IsLoc v)
def Cusp.IsCC (π : Cusp K ι) (ω : Hecke K) : Prop := ∀ φ ∈ π.1, ∀ z g, φ (scA z * g) = ω.χ z * φ g
def mulFn {X : Type} (c : X → ℂ) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f x := c x * f x
  map_add' f g := by ext; simp [mul_add]
  map_smul' a f := by ext; simp [mul_left_comm]
def Cusp.tw (π : Cusp K ι) (χ : Hecke K) : Cusp K ι :=
  π.orElse (π.1.map (mulFn fun g => χ.χ (adelicDet g)))
def Cusp.twAbs (π : Cusp K ι) (z : ℂ) : Cusp K ι :=
  π.orElse (π.1.map (mulFn fun g => (abI (adelicDet g) : ℂ) ^ z))
def Cusp.IsChar (π : Cusp K ι) (χ : Hecke K) : Prop :=
  π.1 = Submodule.span ℂ {fun g => (χ.χ (adelicDet g) : ℂ)}
def adelicOuterInvolution {n : ℕ} (g : GA K (Fin n)) : GA K (Fin n) :=
  ((fun w => SymplecticTransfer.starGL (g.1.1 w), fun w => SymplecticTransfer.starGL (g.1.2 w)), SymplecticTransfer.starGL g.2)
def Cusp.dual {n : ℕ} (π : Cusp K (Fin n)) : Cusp K (Fin n) :=
  π.orElse (π.1.map (LinearMap.funLeft ℂ ℂ adelicOuterInvolution))
section conj
variable {L : Type} [Field L] [NumberField L]
def Along (σ : K ≃+* L) (e : GA K ι ≃ₜ* GA L ι) : Prop :=
  (∀ γ, e ((rationalToAdelicGL₄ K ι γ).1, 1) = ((rationalToAdelicGL₄ L ι (GeneralLinearGroup.map σ.toRingHom γ)).1, 1)) ∧
  ∃ c : FiniteAdeles₄ K ≃+* FiniteAdeles₄ L, Continuous c ∧ (∀ a, c (algebraMap K _ a) = algebraMap L _ (σ a)) ∧
    ∀ h, e (1, h) = (1, GeneralLinearGroup.map c.toRingHom h)
def IsConj (σ : K ≃+* L) (π' : Cusp K ι) (π : Cusp L ι) : Prop :=
  ∃ e, Along σ e ∧ π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ e)
open Classical in
def Cusp.cj (π : Cusp K ι) (σ : K ≃+* K) : Cusp K ι :=
  if h : ∃ π', IsConj σ π' π then h.choose else π
end conj
end AutomorphicRepresentationsGL
