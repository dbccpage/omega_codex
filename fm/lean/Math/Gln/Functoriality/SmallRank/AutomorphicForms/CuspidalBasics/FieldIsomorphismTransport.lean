import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CuspForms
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
def infE (σ : K ≃+* L) : InfinitePlace L ≃ InfinitePlace K where
  toFun w := w.comap (σ : K →+* L)
  invFun w := w.comap (σ.symm : L →+* K)
  left_inv w := by simp [← InfinitePlace.comap_comp, InfinitePlace.comap_id]
  right_inv w := by simp [← InfinitePlace.comap_comp, InfinitePlace.comap_id]
def rpE (σ : K ≃+* L) : RP L ≃ RP K := (infE σ).subtypeEquiv fun _ => (InfinitePlace.isReal_comap_iff σ).symm
def cpE (σ : K ≃+* L) : CP L ≃ CP K := (infE σ).subtypeEquiv fun _ => by
  rw [← InfinitePlace.not_isReal_iff_isComplex, ← InfinitePlace.not_isReal_iff_isComplex]
  exact (InfinitePlace.isReal_comap_iff σ).symm.not
variable (σ : K ≃+* L)
theorem realEmbedding_transport (w : RP L) (a : K) : reE (rpE σ w) a = reE w (σ a) := Complex.ofReal_injective (by
  rw [reE, reE, InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_of_isReal_apply]
  exact RingHom.congr_fun (InfinitePlace.comap_embedding_of_isReal _ (rpE σ w).2) a)
theorem exists_tau (w : CP L) : ∃ τ : ℂ →+* ℂ, (τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ) ∧
    ∀ a, τ (coE (cpE σ w) a) = coE w (σ a) := by
  have : InfinitePlace.mk (coE (cpE σ w)) = InfinitePlace.mk ((coE w).comp (σ : K →+* L)) := by
    rw [← InfinitePlace.comap_mk, coE, coE, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding]; rfl
  rcases InfinitePlace.mk_eq_iff.1 this with h | h
  · exact ⟨_, .inl rfl, RingHom.congr_fun h⟩
  · exact ⟨_, .inr rfl, RingHom.congr_fun h⟩
def tau (w : CP L) : ℂ →+* ℂ := (exists_tau σ w).choose
theorem tau_or (w : CP L) : tau σ w = RingHom.id ℂ ∨ tau σ w = starRingEnd ℂ := (exists_tau σ w).choose_spec.1
theorem complexEmbedding_transport (w : CP L) (a) : tau σ w (coE (cpE σ w) a) = coE w (σ a) := (exists_tau σ w).choose_spec.2 a
theorem tau_cont (w : CP L) : Continuous (tau σ w) := by
  rcases tau_or σ w with h | h <;> rw [h]
  exacts [continuous_id, Complex.continuous_conj]
theorem norm_tau (w : CP L) (z) : ‖tau σ w z‖ = ‖z‖ := by rcases tau_or σ w with h | h <;> simp [h]
theorem tau_real (w : CP L) (x : ℝ) : tau σ w x = x := by rcases tau_or σ w with h | h <;> simp [h]
def cjI (x : IdeleGroup₃ K) : IdeleGroup₃ L := ((fun w => x.1.1 (rpE σ w), fun w => Units.map (tau σ w).toMonoidHom (x.1.2 (cpE σ w))),
  Units.map (afH σ).toMonoidHom x.2)
theorem idelicNorm_ideleTransport (x : IdeleGroup₃ K) : abI (cjI σ x) = abI x := by
  rw [ideleNorm_eq_prod, ideleNorm_eq_prod, ← (rpE σ).prod_comp, ← (cpE σ).prod_comp, ← finiteIdelicNorm_finiteAdeleTransport (σ := σ) x.2]
  exact congrArg₂ _ (congrArg₂ _ rfl (Finset.prod_congr rfl fun w _ => congrArg (· ^ 2) (norm_tau σ w _))) rfl
theorem ideleTransport_archIdele (t : ℝ) : cjI σ (aI t) = aI t := Prod.ext (Prod.ext rfl (funext fun w => Units.ext (by
  change tau σ w (Complex.exp t) = Complex.exp t
  rw [← Complex.ofReal_exp, tau_real]))) (map_one _)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def cjG (g : GA K ι) : GA L ι := ((fun w => g.1.1 (rpE σ w),
  fun w => GeneralLinearGroup.map (tau σ w) (g.1.2 (cpE σ w))), GeneralLinearGroup.map (afH σ) g.2)
theorem adelicTransport_mul (a b : GA K ι) : cjG σ (a * b) = cjG σ a * cjG σ b :=
  Prod.ext (Prod.ext rfl (funext fun _ => map_mul _ _ _)) (map_mul _ _ _)
theorem glmap_cont {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    {f : A →+* B} (h : Continuous f) : Continuous (GeneralLinearGroup.map f : GL ι A → GL ι B) :=
  Continuous.units_map _ (continuous_id.matrix_map h)
theorem continuous_adelicTransport : Continuous (cjG σ : GA K ι → _) :=
  ((continuous_pi fun w => (continuous_apply (rpE σ w)).comp continuous_fst.fst).prodMk
    (continuous_pi fun w => (glmap_cont (tau_cont σ w)).comp
      ((continuous_apply (cpE σ w)).comp continuous_fst.snd))).prodMk
    ((glmap_cont (continuous_finiteAdeleTransport (σ := σ))).comp continuous_snd)
theorem adelicTransport_rational (γ : GL ι K) : cjG σ (rationalToAdelicGL₄ K ι γ) = rationalToAdelicGL₄ L ι (GeneralLinearGroup.map σ.toRingHom γ) :=
  Prod.ext (Prod.ext (funext fun w => Units.ext (Matrix.ext fun _ _ => realEmbedding_transport σ w _))
    (funext fun w => Units.ext (Matrix.ext fun _ _ => complexEmbedding_transport σ w _))) (Units.ext (Matrix.ext fun _ _ => finiteAdeleTransport_algebraMap _))
theorem adelicTransport_rational_infinite (γ : GL ι K) :
    cjG σ ((rationalToAdelicGL₄ K ι γ).1, 1) = ((rationalToAdelicGL₄ L ι (GeneralLinearGroup.map σ.toRingHom γ)).1, 1) :=
  Prod.ext (congrArg Prod.fst (adelicTransport_rational σ γ) :) (map_one _)
theorem adelicTransport_finite (h : GL ι (FiniteAdeles₄ K)) : cjG σ (1, h) = (1, GeneralLinearGroup.map (afH σ) h) :=
  Prod.ext (Prod.ext rfl (funext fun _ => map_one _)) rfl
theorem adelicTransport_symm_apply (g : GA K ι) : cjG σ.symm (cjG σ g) = g :=
  congrFun (hom_ext (f := fun g => cjG σ.symm (cjG σ g)) (f' := id) (fun a b => by rw [adelicTransport_mul, adelicTransport_mul])
    (fun _ _ => rfl) ((continuous_adelicTransport _).comp (continuous_adelicTransport _)) continuous_id (fun γ => by
      rw [adelicTransport_rational_infinite, adelicTransport_rational_infinite, show GeneralLinearGroup.map σ.symm.toRingHom (GeneralLinearGroup.map σ.toRingHom γ) = γ
        from Units.ext (Matrix.ext fun _ _ => σ.symm_apply_apply _)]; rfl) fun h => by
      rw [adelicTransport_finite, adelicTransport_finite]
      exact Prod.ext rfl (Units.ext (Matrix.ext fun _ _ => finiteAdeleTransport_symm_apply _))) g
def cjE : GA K ι ≃ₜ* GA L ι where
  toFun := cjG σ
  invFun := cjG σ.symm
  left_inv := adelicTransport_symm_apply σ
  right_inv := adelicTransport_symm_apply σ.symm
  map_mul' := adelicTransport_mul σ
  continuous_toFun := continuous_adelicTransport σ
  continuous_invFun := continuous_adelicTransport σ.symm
theorem adelicDet_adelicTransport (g : GA K ι) : adelicDet (cjG σ g) = cjI σ (adelicDet g) :=
  Prod.ext (Prod.ext rfl (funext fun _ => det_map' _ _)) (det_map' _ _)
theorem adelicTransport_adelicScalar (z : IdeleGroup₃ K) : cjG σ (scA z : GA K ι) = scA (cjI σ z) :=
  Prod.ext (Prod.ext rfl (funext fun w => (scalar_map' (tau σ w) _).symm)) (scalar_map' (afH σ) _).symm
theorem adelicTransport_mem_unipotentRadical {wt : ι → ℤ} {g : GA K ι} (h : g ∈ adelicUnipotentRadical K ι wt) : cjG σ g ∈ adelicUnipotentRadical L ι wt := by
  obtain ⟨h1, h2, h3⟩ := mem_adelicUnipotentRadical.1 h
  exact mem_adelicUnipotentRadical.2 ⟨fun _ => h1 _, fun _ => (h2 _).map _, h3.map _⟩
variable [LinearOrder ι]
theorem along_adelicTransportEquiv : Along σ (cjE σ : GA K ι ≃ₜ* GA L ι) :=
  ⟨adelicTransport_rational_infinite σ, finiteAdeleRingEquiv σ, continuous_finiteAdeleTransport, finiteAdeleTransport_algebraMap, adelicTransport_finite σ⟩
theorem Along.eq {σ : K ≃+* L} {e : GA K ι ≃ₜ* GA L ι} (h : Along σ e) : e = cjE σ := by
  obtain ⟨h1, c, c1, c2, c3⟩ := h
  have : (c : FiniteAdeles₄ K → FiniteAdeles₄ L) = afH σ := ring_ext c1 continuous_finiteAdeleTransport fun a => by rw [c2, finiteAdeleTransport_algebraMap]
  exact DFunLike.coe_injective (hom_ext (map_mul e) (adelicTransport_mul σ) e.continuous (continuous_adelicTransport σ)
    (fun γ => (h1 γ).trans (adelicTransport_rational_infinite σ γ).symm) fun h => by
      rw [c3, show c.toRingHom = afH σ from DFunLike.coe_injective this]; exact (adelicTransport_finite σ h).symm)
theorem isCusp_map_adelicTransport {V : Submodule ℂ (GA L ι → ℂ)} (h : IsCusp V) :
    IsCusp (V.map (LinearMap.funLeft ℂ ℂ (cjE σ : GA K ι ≃ₜ* GA L ι))) := by
  have r : ∀ wt (u : GA K ι), u ∈ adelicUnipotentRadical K ι wt ↔ cjG σ u ∈ adelicUnipotentRadical L ι wt := fun wt u =>
    ⟨adelicTransport_mem_unipotentRadical σ, fun h => adelicTransport_symm_apply σ u ▸ adelicTransport_mem_unipotentRadical σ.symm h⟩
  refine isCusp_iso (cjE σ) (fun g => ?_) (fun g => ⟨?_, ?_⟩) (fun c hc => ⟨c, hc, r _⟩)
    (fun c hc => ⟨c, hc, r _⟩) 1 (fun t => ?_) h
  · change _ ↔ cjG σ g ∈ _
    rw [mem_normOneSubgroup, mem_normOneSubgroup, adelicDet_adelicTransport, idelicNorm_ideleTransport]
  · rintro ⟨γ, rfl⟩; exact ⟨_, (adelicTransport_rational σ γ).symm⟩
  · rintro ⟨γ, e⟩; exact ⟨_, (adelicTransport_rational σ.symm γ).symm.trans ((congrArg _ e).trans (adelicTransport_symm_apply σ g))⟩
  · change cjG σ _ = _
    rw [adelicTransport_adelicScalar, ideleTransport_archIdele, one_mul]
theorem isConj_iff {π' : Cusp K ι} {π : Cusp L ι} :
    IsConj σ π' π ↔ π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) :=
  ⟨fun ⟨_, h, e⟩ => by rw [e, h.eq]; rfl, fun e => ⟨_, along_adelicTransportEquiv σ, e⟩⟩
theorem conj : T.Conj := fun _ _ _ _ _ _ σ _ => ⟨⟨_, along_adelicTransportEquiv σ, fun _ h => h.eq⟩, fun π =>
  ⟨⟨_, isCusp_map_adelicTransport σ π.2⟩, (isConj_iff σ).2 rfl, fun _ h => Subtype.ext ((isConj_iff σ).1 h)⟩⟩
theorem Cusp.isConj_cusp_conj (π : Cusp K ι) (σ : K ≃+* K) : IsConj σ (π.cj σ) π := by
  have h : ∃ π', IsConj σ π' π := ⟨⟨_, isCusp_map_adelicTransport σ π.2⟩, (isConj_iff σ).2 rfl⟩
  rw [Cusp.cj, dif_pos h]; exact h.choose_spec
end AutomorphicRepresentationsGL
