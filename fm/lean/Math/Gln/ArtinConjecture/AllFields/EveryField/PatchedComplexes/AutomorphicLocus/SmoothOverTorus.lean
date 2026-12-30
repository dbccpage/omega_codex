import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.SmoothStalks
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.IntegralFunctions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FlatOffDiscriminant
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
variable {p : ℕ} [Fact p.Prime] {A R C K O₀ O σ Γ : Type} [CommRing A] [CommRing R] [CommRing C] [IsCNL C] [Field K] [CommRing O₀] [IsCoef p O₀] [CommRing O] [IsScal p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [Fintype σ]

theorem exists_over [IsDomain C] (o : R →+* A) (fin : o.Finite) (g : R →+* C) (q : A →+* K) (le : ∀ a, q (o a) = 0 → g a = 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsCNL B) (j : C →+* B) (f : A →+* B), IsLocalHom j ∧ Injective j ∧ (∀ a, f (o a) = j (g a)) ∧ ∀ a, q a = 0 → f a = 0 := by
  algebraize [o, g]
  have := RingHom.ker_isPrime g
  obtain ⟨P, l, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker g) (RingHom.ker q) le
  obtain ⟨k, _, a, ha⟩ := exists_field P
  obtain ⟨k', _, b, hb⟩ := exists_field (⊥ : Ideal C)
  obtain ⟨Ω, _, i, i', c⟩ := exists_common (a.comp o) (b.comp g) fun x => (hb _).trans ((ha _).trans (SetLike.ext_iff.1 e x)).symm
  let := (i'.comp (b.comp g)).toAlgebra
  let F := (Algebra.TensorProduct.productMap (R := R) ⟨i'.comp b, fun _ => rfl⟩ ⟨i.comp a, c⟩).toRingHom
  have fj : (F.rangeRestrict.comp (algebraMap C _)).Finite := .comp (.of_surjective _ F.rangeRestrict_surjective) (RingHom.finite_algebraMap.2 inferInstance)
  have inj : Injective (F.rangeRestrict.comp (algebraMap C _)) := (injective_iff_map_eq_zero _).2 fun x z => by
    have : i' (b x) * i (a 1) = 0 := congrArg Subtype.val z
    simpa [hb] using this
  exact ⟨F.range, _, inferInstance, isCNL_of_finite_of_isDomain _ fj, _, F.rangeRestrict.comp Algebra.TensorProduct.includeRight.toRingHom, fj.to_isIntegral.isLocalHom inj, inj,
    fun x => congrArg F.rangeRestrict (Algebra.TensorProduct.includeRight.commutes x), fun x z => Subtype.ext (show _ * i (a x) = 0 by simp [(ha x).2 (l z)])⟩

theorem local_over [IsLocalRing R] [IsLocalRing A] (o : R →+* A) (fin : o.Finite) (f : A →+* C) (l : IsLocalHom (f.comp o)) : IsLocalHom f :=
  ((local_hom_TFAE f).out 5 1).1 (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' o fin.to_isIntegral _ (by
    rw [Ideal.comap_comap, maximalIdeal_comap]; infer_instance)))

variable (p) in
include p in
theorem regular_cut [IsCNL A] (e : MvPowerSeries σ O ≃+* A) (w : σ) : IsRegularLocalRing (A ⧸ Ideal.span {e (.X w)}) := by
  have : IsRegularLocalRing A := .of_ringEquiv e
  have m : PowerSeries.X ∈ maximalIdeal (PowerSeries (ResidueField O)) := PowerSeries.X_irreducible.1
  have : IsCNL (PowerSeries (ResidueField O)) := by
    have : IsAdicComplete (maximalIdeal (PowerSeries (ResidueField O))) (PowerSeries (ResidueField O)) := by rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
    constructor <;> assumption
  obtain ⟨f, l, -, x, -⟩ := RankInduction₂.NumberedRoots.ps_ex (l := ⟨fun a u => .of_map (residue O) a (by simpa using u.map PowerSeries.constantCoeff)⟩) (PowerSeries.C.comp (residue O)) _ fun _ : σ => m
  have : IsLocalHom (f.comp e.symm.toRingHom) := ⟨fun a u => .of_map e.symm a (l.1 _ u)⟩
  have := (indep_of_map (f.comp e.symm.toRingHom) (r := fun _ : Fin 1 => e (.X w)) ⟨fun _ => by simpa [x] using m, fun c k => by
    simpa [x, PowerSeries.maximalIdeal_eq_span_X, sq, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, mul_dvd_mul_iff_right (PowerSeries.X_prime (R := ResidueField O)).1] using k⟩).quotient
  rwa [Set.range_const] at this

variable (p O) in
def HasCoords (χ : Γ → A) (w d : A) : Prop := ∃ (m : ℕ) (s : MvPowerSeries (Fin m) O →+* A) (k₀ : _) (γ : _ → Γ), s (.X k₀) = w ∧ (∀ k ≠ k₀, χ (γ k) = 1 + s (.X k)) ∧
  (∀ K : Subgroup Γ, IsClosed (K : Set Γ) → (∀ a, IsOfFinOrder a → a ∈ K) → (∀ k ≠ k₀, γ k ∈ K) → ∀ a, a ∈ K) ∧
  ∀ (B : Type) [CommRing B] (u : A →+* B), PEtale p u → IsUnit (u d) → PEtale p (u.comp s)

variable [CharP K p] [IsAlgClosed K] {δ : ArtinAllFields.Pt O₀ Γ A} {w d : A} (co : HasCoords p O (fun a => (δ.chr a).1) w d) (tf : tors O₀ Γ ≤ RingHom.ker δ) (g : A →+* K)
  (hw : g w = 0) (hd : g d ≠ 0)
include co tf hw hd

theorem exists_lift (r : C →+* K) (y : ArtinAllFields.Pt O₀ Γ C) (su : Surjective r) (z : (p : C) = 0) (ty : tors O₀ Γ ≤ RingHom.ker y) (e : r.comp y = g.comp δ) :
    ∃ ρ : A →+* C, δ.map ρ = y ∧ r.comp ρ = g ∧ ρ w = 0 := by
  obtain ⟨m, s, k₀, γ, rfl, x, gen, et⟩ := co
  have : FFinite p O := .of_completeNoetherianLocal p O
  obtain ⟨c, hc⟩ : ∃ c : K →+* C, ∀ a, r (c a) = a := by
    obtain ⟨f, ⟨-, h⟩, -⟩ := ArtinAllFields.Stalk.lift (PEtale.wittVector (p := p) (A := K)) su (Int.castRingHom C) WittVector.constantCoeff (Subsingleton.elim ..)
    have onto := WittVector.constantCoeff_surjective p (R := K)
    refine ⟨RingHom.liftOfSurjective _ onto ⟨f, fun a k => ?_⟩, onto.forall.2 fun a => ?_⟩
    · obtain ⟨b, rfl⟩ := (ArtinAllFields.Stalk.witt_ker p a).1 k; simp [z]
    · rw [RingHom.liftOfSurjective_comp_apply]; exact congr($h a)
  have res (a) : r (y.chr a) = g (δ.chr a) := congr($e _)
  obtain ⟨ρ, h, hX⟩ : ∃ ρ : A →+* C, r.comp ρ = g ∧ ∀ k, ρ (s (.X k)) = if k = k₀ then 0 else (y.chr (γ k)).1 - 1 := by
    obtain ⟨ρ, ⟨a, b⟩, -⟩ := ArtinAllFields.Stalk.lift ((et (Localization.Away d) _ (ArtinAllFields.Stalk.etale_loc _) (IsLocalization.Away.algebraMap_isUnit d)).comp (.mvPowerSeries p O (Fin m))) su
      (MvPolynomial.eval₂Hom ((c.comp g).comp (s.comp MvPowerSeries.C)) fun k => if k = k₀ then 0 else (y.chr (γ k)).1 - 1) (IsLocalization.Away.lift d hd.isUnit)
      (MvPolynomial.ringHom_ext (by simp [hc]) fun k => by by_cases h : k = k₀; exacts [by simp [h, hw], by simp [h, res, show (δ.chr _).1 = _ from x k h]])
    exact ⟨ρ.comp (algebraMap _ _), by rw [← RingHom.comp_assoc, b]; simp, fun k => by simpa using congr($a (.X k))⟩
  have hp : (p : C) ∈ maximalIdeal C := z ▸ zero_mem _
  have near (μ) : δ.map ρ μ - y μ ∈ maximalIdeal C := fun u => (u.map r).ne_zero ((RingHom.sub_mem_ker_iff r).2 (congr($h _).trans congr($e μ).symm))
  refine ⟨ρ, ArtinAllFields.Pt.ext_of_sub_mem _ hp near (MonoidHom.ext fun a => div_eq_one.1 ?_), h, by simp [hX]⟩
  refine gen _ (RankInduction₂.NumberedRoots.closed_eq hp (χ := (δ.map ρ).chr / y.chr) (ψ := 1) (fun a => ?_) (by simp)) (fun a t => div_eq_one.2 ?_) (fun k n => div_eq_one.2 (Units.ext ?_)) a
  · rw [← Ideal.mul_unit_mem_iff_mem _ (y.chr a).isUnit, sub_one_mul, ← Units.val_mul, MonoidHom.div_apply, div_mul_cancel]; exact near _
  · ext; rw [y.augIdeal_le_ker.1 ty a t, ArtinAllFields.Pt.coe_chr_map, δ.augIdeal_le_ker.1 tf a t]; exact map_one ρ
  · simp [show (δ.chr _).1 = _ from x k n, hX, n]

theorem exists_pair [IsCNL A] (E : MvPowerSeries σ O ≃+* A) {k} (hk : E (.X k) = w) (o : R →+* A) (fl : o.Flat) {w₀} (h₀ : o w₀ = w) :
    ∃ (B₀ B : Type) (_ : CommRing B₀) (_ : IsCNL B₀) (_ : CommRing B) (_ : IsCNL B) (y : ArtinAllFields.Pt O₀ Γ B₀) (f : A →+* B) (f' : R ⧸ Ideal.span {w₀} →+* B) (h : B₀ →+* B)
      (κ : B →+* K), IsRegularLocalRing B ∧ IsLocalHom h ∧ IsLocalHom κ ∧ ArtinAllFields.IsStalk p y (residue B₀) ∧ IsAlgClosed (ResidueField B₀) ∧ f'.Flat ∧
      (∀ a, f' (Ideal.Quotient.mk _ a) = f (o a)) ∧ δ.map f = y.map h ∧ κ.comp f = g ∧
      ∀ (C : Type) [CommRing C] (q : B₀ →+* C), (p : C) = 0 → tors O₀ Γ ≤ RingHom.ker (q.comp y) → ∃ ρ : B →+* C, ρ.comp h = q := by
  have e : (Ideal.span {w₀}).map o = .span {w} := by simp [Ideal.map_span, h₀]
  have le {C : Type} [CommRing C] (ρ : A →+* C) (z : ρ w = 0) : (Ideal.span {w₀}).map o ≤ RingHom.ker ρ := by simpa [e]
  have : IsRegularLocalRing (A ⧸ (Ideal.span {w₀}).map o) := by rw [e, ← hk]; exact regular_cut p E k
  have : FFinite p O := .of_completeNoetherianLocal p O
  have : IsRegularRing (A ⧸ (Ideal.span {w₀}).map o) := by apply RegularLocalRings.isRegularRing
  have : FFinite p O₀ := .of_completeNoetherianLocal p O₀
  have : FFinite p A := ArtinAllFields.Stalk.isFFinite p (r := ((residue O).comp MvPowerSeries.constantCoeff).comp E.symm.toRingHom) ((ArtinAllFields.Stalk.const_surj residue_surjective).comp E.symm.surjective)
  obtain ⟨B₀, B, _, _, _, _, y, f, h, κ, reg, lh, lκ, st, cl, ff, eq, res, ρ, hρ⟩ := exists_stalks (p := p) ((Ideal.Quotient.mk _).comp δ) (Ideal.Quotient.lift _ g (le g hw))
    (tors O₀ Γ ⊔ .span {↑p}) (sup_le (fun a m => by simp [show δ a = 0 from tf m]) (by simp)) fun C _ _ r y su l e => by
      obtain ⟨ρ, a, b, c⟩ := exists_lift co tf g hw hd r y su (by simpa using le_sup_right.trans l) (le_sup_left.trans l) e
      exact ⟨Ideal.Quotient.lift _ ρ (le ρ c), a, Ideal.Quotient.ringHom_ext b⟩
  exact ⟨B₀, B, _, ‹_›, _, ‹_›, y, f.comp (Ideal.Quotient.mk _), _, h, κ, reg, lh, lκ, st, cl, (ArtinAllFields.Stalk.flat_quotient fl _).comp ff, fun _ => rfl, eq.symm,
    congrArg (RingHom.comp · (Ideal.Quotient.mk _)) res, fun C _ q z t =>
    ⟨(Ideal.Quotient.lift _ q ((Ideal.map_le_iff_le_comap (K := RingHom.ker q)).2 (sup_le t (by simpa)))).comp ρ, by rw [RingHom.comp_assoc, hρ]; rfl⟩⟩

end ArtinAllFields.EF.Sh.AutomorphicLocus
