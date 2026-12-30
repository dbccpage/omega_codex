import Gln.GaussianModel.Cohomology.GenericFibre.RationalFunctionField.CountingPolynomials

noncomputable section
namespace GaussianCohomology
open GaussianFoundations.Laurent Set Function TensorProduct Extend

variable {k K R R' E : Type} [Field k] [Field K] [Algebra k K] [OpField R] [OpField R'] [OpField E] [Algebra k R] [Algebra k R'] [Algebra K R']
  [IsScalarTower k K R'] {i : R →ₒ[k] R'}

variable (k K) in
theorem Extend.exists_copy (g : GaussianFoundations.Laurent.Sym) (p : R ⊗[k] K) : ∃ q, ∀ (E : Type) [OpField E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    (j : R →ₒ[k] E), g • ev K j p = ev K j q := by
  induction p using TensorProduct.inductionOn with
  | tmul r v => exact ⟨(g • r) ⊗ₜ v, by simp [Algebra.smul_def, RamanujanBound.smul_algebraMap]⟩
  | add x y a b => obtain ⟨p, a⟩ := a; obtain ⟨q, b⟩ := b; exact ⟨p + q, fun _ _ _ _ _ _ => by simp [a, b]⟩

namespace IsRational
variable (h : IsRational K i)
include h

theorem generates_ev : Generates (ev K i) := fun φ N m =>
  h.generates φ N (Sum.forall.2 ⟨fun x => by simpa using m (x ⊗ₜ 1), fun c => by simpa [Algebra.smul_def] using m (1 ⊗ₜ c)⟩)

theorem exists_emb [Algebra k E] [Algebra K E] [IsScalarTower k K E] (j : R →ₒ[k] E) (n : Indep k j.toOpHom (range (algebraMap K E))) :
    ∃ φ : R' →ₒ[K] E, ∀ x, φ (i x) = j x := by
  obtain ⟨φ, e⟩ := Generates.extend (a := (ev K i).toRingHom) h.generates_ev (ev K j).toRingHom Algebra.TensorProduct.includeLeftRingHom i.toOpHom j.toOpHom
    (by simp) (fun p => (rank_ev_le n h.indep p).antisymm (rank_ev_le h.indep n p)) fun g p => (exists_copy k K g p).imp fun _ e => ⟨e _ i, e _ j⟩
  exact ⟨⟨φ, fun c => by simpa [Algebra.smul_def] using e (1 ⊗ₜ c)⟩, fun x => show φ _ = _ by simpa using e (x ⊗ₜ 1)⟩

theorem exists_hom (j : R →ₒ E) (f : K →+* Scalar E) (e : ∀ c, algebraMap _ E (f (algebraMap k K c)) = j (algebraMap k R c))
    (n : Indep k j (range fun c => algebraMap _ E (f c))) : ∃ φ : R' →ₒ E, (∀ x, φ (i x) = j x) ∧ ∀ c, φ (algebraMap K R' c) = algebraMap _ E (f c) :=
  let _ := algebraAlong k j
  let _ := algebraOfScalar f
  have : IsScalarTower k K E := .of_algebraMap_eq fun c => (e c).symm
  let ⟨φ, q⟩ := h.exists_emb ⟨j, fun _ => rfl⟩ n
  ⟨φ.toOpHom, q, φ.commutes'⟩

theorem exists_ser [Algebra K E] (ψ : R' →ₒ[K] E) (σ : K →+* LaurentSeries K) (e : ∀ c, σ (algebraMap k K c) = HahnSeries.C (algebraMap k K c)) :
    ∃ φ : R' →ₒ Ser E, (∀ x, φ (i x) = Ser.C (ψ (i x))) ∧ ∀ c, φ (algebraMap K R' c) = Ser.of (Formal.map (algebraMap K E) (σ c)) := by
  let f : K →+* Scalar (Ser E) := ((Ser.of.comp (Formal.map (algebraMap K E))).comp σ).codRestrict (lying _ ∅) fun c => Lies.of_fixed fun g => by
    simp only [RingHom.comp_apply, ← Ser.of_smul]; congr 1; ext; simp [RamanujanBound.smul_algebraMap]
  have n : Indep k (ψ.toOpHom.comp i.toOpHom) (range (algebraMap K E)) :=
    (h.indep.map _).mono (range_subset_iff.2 fun c => ⟨_, ⟨c, rfl⟩, ψ.commutes' c⟩)
  refine h.exists_hom (Ser.C.comp (ψ.toOpHom.comp i.toOpHom)) f (fun c => ?_) (n.laurent.mono (range_subset_iff.2 fun _ => ⟨_, rfl⟩))
  change Ser.of (Formal.map (algebraMap K E) (σ _)) = Ser.C (ψ (i _))
  rw [e, AlgHomClass.commutes i, IsScalarTower.algebraMap_apply k K R', AlgHomClass.commutes ψ, Ser.C_def]
  congr 1; ext n
  by_cases z : n = 0 <;> simp [z]

end IsRational

open MvPolynomial in
variable (k K) in
theorem exists_scaling {σ : Type} [Algebra (MvPolynomial σ k) K] [IsScalarTower k (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K] (c : σ → k) :
    ∃ f : K →+* LaurentSeries K, (∀ c, f (algebraMap k K c) = HahnSeries.C (algebraMap k K c)) ∧ ∀ a,
      f (algebraMap (MvPolynomial σ k) K (X a)) = HahnSeries.C (algebraMap k K (c a)) + .single 1 (algebraMap (MvPolynomial σ k) K (X a)) := by
  let t a := algebraMap (MvPolynomial σ k) K (X a)
  let g : MvPolynomial σ k →ₐ[k] Polynomial K := aeval fun a => .C (algebraMap k K (c a)) + .C (t a) * .X
  have a : ((Polynomial.aeval (1 : K)).restrictScalars k).comp g = (IsScalarTower.toAlgHom k (MvPolynomial σ k) K).comp (aeval fun a => C (c a) + X a) := by
    ext; simp [g, t, IsScalarTower.algebraMap_apply k (MvPolynomial σ k) K]
  have b : (aeval fun a => (X a - C (c a) : MvPolynomial σ k)).comp (aeval (R := k) fun a => C (c a) + X a) = .id _ _ := algHom_ext (by simp)
  have inj : Injective g := fun p q e => by
    have := IsFractionRing.injective _ K ((AlgHom.congr_fun a p).symm.trans (.trans (congrArg (Polynomial.aeval (1 : K)) e) (AlgHom.congr_fun a q)))
    have := congrArg (aeval (R := k) fun a => X a - C (c a)) this
    simp only [AlgHom.coe_toRingHom, ← AlgHom.comp_apply] at this
    rwa [b] at this
  refine ⟨IsFractionRing.lift (g := ((HahnSeries.ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).comp g.toRingHom)
    ((HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective K)).comp inj), fun c => ?_, fun a => ?_⟩
  · nth_rw 1 [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) K]; simp
  · simp [g, t]

theorem isRational_ratFn [Algebra k (RatFn R)] [Algebra K (RatFn R)] (i : R →ₒ[k] RatFn R) (e : i.toOpHom = RatFn.C) (σ : K →+* LaurentSeries k)
    (s : ∀ c, RatFn.expansion 0 (algebraMap K (RatFn R) c) = Ser.of (Formal.map (algebraMap k R) (σ c)))
    {t : K} (v : algebraMap K (RatFn R) t = algebraMap _ _ (RatFn.var R)) : IsRational K i := by
  refine ⟨.of_map (RatFn.expansion 0) ?_, fun φ N m => RatFn.generates φ N (Sum.forall.2 ⟨fun x => e ▸ m (.inl x), fun _ => by simpa [v] using m (.inr t)⟩)⟩
  rw [e, RatFn.expansion_comp_C]
  exact (Indep.laurent (f := algebraMap k R) (.self k (.id R))).mono (by rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨_, (s c).symm⟩)

end GaussianCohomology
