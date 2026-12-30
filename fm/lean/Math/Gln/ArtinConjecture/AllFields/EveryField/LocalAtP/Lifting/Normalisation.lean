import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.Nagata
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.JetLifting
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
open LocalRingUniversalProperty
variable {p : ℕ} [Fact p.Prime] {O U T A σ : Type} [CommRing O] [CommRing U] [CommRing T] [CommRing A] [IsDomain A]

theorem residue_quot [IsScal p O] (J : Ideal (Ser O σ)) [IsLocalRing (_ ⧸ J)] : CharP (ResidueField (_ ⧸ J)) p ∧ IsAlgClosed (ResidueField (_ ⧸ J)) := by
  have mk := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap O (_ ⧸ J)) := ⟨fun a u => (AnalyticLocalRing.loc (B := Ser O σ)).1 a (mk.1 _ u)⟩
  let e := RingEquiv.ofBijective (ResidueField.map (algebraMap O (_ ⧸ J))) ⟨RingHom.injective _, residue_surjective.forall.2 <| Ideal.Quotient.mk_surjective.forall.2 fun r =>
    ⟨residue O (Ser.const O r), (Ideal.Quotient.eq.2 (map_nonunit (Ideal.Quotient.mk J) _
      ((Ideal.span_le (I := maximalIdeal _)).2 (Set.range_subset_iff.2 Ser.X_mem) (Ser.sub_const_mem r)))).symm⟩⟩
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff (p : O)).2 IsScal.p_mem)
  exact ⟨charP_of_injective_ringHom e.toRingHom.injective p, .of_ringEquiv _ _ e⟩

theorem germ_data {B R : Type} [CommRing R] [CommRing B] [IsDomain B] [IsCNL B] (res : CharP (ResidueField B) p ∧ IsAlgClosed (ResidueField B)) [Algebra U B] [Algebra U A]
    (su : Surjective (algebraMap U B)) (ker : ∀ a, algebraMap U A a = 0 ↔ algebraMap U B a = 0) (f : B →+* R)
    (unit : ∀ a, IsUnit (algebraMap U A a) → IsUnit (f (algebraMap U B a))) (surj : ∀ x, ∃ a b, IsUnit (algebraMap U A b) ∧ algebraMap U A b * x = algebraMap U A a) :
    (∃ ψ : A →+* R, ∀ a, ψ (algebraMap U A a) = f (algebraMap U B a)) ∧ ∃ s : Finset A, ∀ a, IsIntegral U a → a ∈ Submodule.span U (s : Set A) := by
  obtain ⟨g, e⟩ : ∃ g : B →+* A, g.comp (algebraMap U B) = algebraMap U A := ⟨_, RingHom.liftOfRightInverse_comp _ _ (rightInverse_surjInv su) ⟨_, fun a => (ker a).2⟩⟩
  let := g.toAlgebra
  have : IsScalarTower U B A := .of_algebraMap_eq' e.symm
  simp only [IsScalarTower.algebraMap_apply U B A] at ker unit surj ⊢
  let M := (IsUnit.submonoid A).comap (algebraMap B A)
  have inj := (injective_iff_map_eq_zero' (algebraMap B A)).2 (su.forall.2 ker)
  have : IsLocalization M A := (isLocalization_iff ..).2 ⟨fun m => m.2, fun x => let ⟨a, b, u, e⟩ := surj x; ⟨(_, ⟨_, u⟩), (mul_comm ..).trans e⟩, fun e => ⟨1, by rw [inj e]⟩⟩
  have u : ∀ b, IsUnit (algebraMap B A b) → IsUnit (f b) := su.forall.2 unit
  refine ⟨⟨IsLocalization.lift (M := M) (g := f) fun m => u _ m.2, fun _ => IsLocalization.lift_eq ..⟩, ?_⟩
  obtain ⟨_, _⟩ := res
  have := finite_integralClosure p B (FractionRing B) (FractionRing B)
  let ι : A →ₐ[B] FractionRing B := IsLocalization.liftAlgHom (M := M) (f := Algebra.ofId ..) fun m => by simpa using ne_zero_of_map (f := algebraMap B A) (IsUnit.ne_zero m.2)
  have i : Injective ι.toRingHom := (IsLocalization.injective_iff_map_algebraMap_eq M _).2 fun x y => by simp [inj.eq_iff]
  have : Module.Finite B (integralClosure B A) := .of_injective ι.mapIntegralClosure.toLinearMap fun _ _ e => Subtype.ext (i (congrArg Subtype.val e))
  obtain ⟨s, e⟩ := (Module.Finite.iff_fg (N := (integralClosure B A).toSubmodule)).1 this
  exact ⟨s, fun a h => (Submodule.restrictScalars_span U B su _).le (e.ge h.tower_top)⟩

theorem exists_norm [IsIntegrallyClosed A] [Algebra T A] {I : Ideal T} (ker : ∀ a, algebraMap T A a = 0 ↔ a ∈ I) : Nonempty (integralClosure T (FractionRing (T ⧸ I)) →ₐ[T] A) := by
  obtain rfl : RingHom.ker (Algebra.ofId T A) = I := Ideal.ext ker
  have := RingHom.ker_isPrime (Algebra.ofId T A)
  have f : FractionRing (T ⧸ RingHom.ker (Algebra.ofId T A)) →ₐ[T] FractionRing A := IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom T A _).comp (Ideal.kerLiftAlg (Algebra.ofId T A))) ((IsFractionRing.injective A _).comp (Ideal.kerLiftAlg_injective _))
  exact ⟨((IsIntegralClosure.lift A A (FractionRing A) (S := integralClosure A (FractionRing A))).restrictScalars T).comp
    ((f.comp (Subalgebra.val _)).codRestrict ((integralClosure A _).restrictScalars T) fun x => (IsIntegral.map f x.2).tower_top)⟩

variable [Algebra O U] [Algebra O T] {E : Scal O} {R : ArtinLocalAlgebra E.κ} [IsIntegrallyClosed E.Λ]

theorem exists_tay {H : Type} [CommRing H] [Algebra O H] (f : H →ₐ[O] R) (fin : ∃ M : Submodule E.Λ R, M.FG ∧ ∀ a, f a ∈ M)
    (frac : ∀ x, ∃ a b : E.Λ, R.r (f x) = algebraMap _ _ a / algebraMap _ _ b) (int : ∀ x, IsIntegral E.Λ (R.r (f x))) : ∃! h : Tay E H R, h.f = f := by
  have inj := FaithfulSMul.algebraMap_injective E.Λ E.κ
  have res (x) : ∃ c : E.Λ, R.r (f x) = algebraMap _ _ c := by
    have ι : FractionRing E.Λ →ₐ[E.Λ] E.κ := IsFractionRing.liftAlgHom (g := Algebra.ofId ..) inj
    obtain ⟨a, b, e⟩ := frac x
    have e : R.r (f x) = ι (algebraMap _ _ a / algebraMap _ _ b) := by simpa using e
    exact (IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff ι ι.injective).1 (e ▸ int x))).imp fun c k => by rw [e, ← k, ι.commutes]
  choose ρ hρ using res
  exact ⟨⟨f, ⟨.mk' ⟨⟨ρ, inj (by simp only [← hρ]; simp)⟩, fun _ _ => inj (by simp [← hρ])⟩ fun _ _ => inj (by simp [← hρ]),
    fun c => inj ((hρ _).symm.trans (by rw [f.commutes]; exact Lat.r_const _))⟩, hρ, fin⟩, rfl,
    fun h e => Tay.ext e (AlgHom.ext fun a => inj (by rw [← h.res, e]; exact hρ a))⟩

theorem bounded {Λ R : Type} [CommRing Λ] [CommRing R] [Algebra Λ R] [Algebra U A] (ψ : A →+* R) (s : Finset A)
    (h : ∃ M : Submodule Λ R, M.FG ∧ ∀ a, ψ (algebraMap U A a) ∈ M) : ∃ M : Submodule Λ R, M.FG ∧ ∀ a ∈ Submodule.span U (s : Set A), ψ a ∈ M := by
  obtain ⟨M, fg, h⟩ := h
  refine ⟨_, fg.mul (Submodule.fg_span (s.finite_toSet.image ψ)), fun a m => ?_⟩
  obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 m
  simp only [map_sum, Algebra.smul_def, map_mul]
  exact Submodule.sum_mem _ fun i m => Submodule.mul_mem_mul (h _) (Submodule.subset_span (Set.mem_image_of_mem _ m))

theorem norm_frac {I : Ideal T} [I.IsPrime] (θ : integralClosure T (FractionRing (T ⧸ I))) : ∃ s t : T, t ∉ I ∧ t • θ = algebraMap _ _ s := by
  obtain ⟨⟨⟨s⟩, ⟨t⟩, n⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (T ⧸ I)) θ.1
  exact ⟨s, t, mt Ideal.Quotient.eq_zero_iff_mem.2 (nonZeroDivisors.ne_zero n), Subtype.ext ((Algebra.smul_def t θ.1).trans ((mul_comm ..).trans e))⟩

theorem above {H : Type} [CommRing H] [Algebra O H] [Algebra T H] [IsScalarTower O T H] [Algebra.IsIntegral T H] (d : T →ₐ[O] U) {J : Ideal U} [q : J.IsPrime] [IsCNL (U ⧸ J)]
    (res : CharP (ResidueField (U ⧸ J)) p ∧ IsAlgClosed (ResidueField (U ⧸ J))) (frac : ∀ θ : H, ∃ s t : T, d t ∉ J ∧ t • θ = algebraMap _ _ s)
    (norm : ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra T A], (∀ a, algebraMap T A a = 0 ↔ d a ∈ J) → Nonempty (H →ₐ[T] A))
    (x : Tay E U R) (l : J ≤ x.ker) (r : RegAt J x.prime) :
    ∃! h : Tay E H R, ∀ θ, ∃ a b, IsRegular (x.f b) ∧ x.f b * h.f θ = x.f a ∧ ∀ s t : T, t • θ = algebraMap _ _ s → d t * a - d s * b ∈ J := by
  obtain ⟨A, _, _, _, φ, g⟩ := exists_germ r
  have := RegularLocalRings.ufd A
  have ker (a) : φ a = 0 ↔ a ∈ J := by rw [g.ker, (sat_le q le_rfl r.le).antisymm (le_sat g.prime)]
  have un {b} (n : b ∉ x.prime) : IsUnit (x.f b) := Lat.unit_iff_r.2 (by simpa [x.res] using n)
  let := φ.toAlgebra
  obtain ⟨⟨ψ, hψ : ∀ a, ψ (φ a) = x.f a⟩, s, sp⟩ := germ_data (U := U) (A := A) res Ideal.Quotient.mk_surjective (fun a => (ker a).trans Ideal.Quotient.eq_zero_iff_mem.symm)
    (Ideal.Quotient.lift J x.f.toRingHom l) (fun a u => un (g.unit.1 u)) fun y => let ⟨a, b, n, e⟩ := g.surj y; ⟨a, b, g.unit.2 n, e⟩
  obtain ⟨j, hj, int⟩ : ∃ j : H →+* A, (∀ t, j (algebraMap T H t) = φ (d t)) ∧ ∀ θ, IsIntegral U (j θ) := by
    let := (φ.comp d.toRingHom).toAlgebra
    let := d.toRingHom.toAlgebra
    have : IsScalarTower T U A := .of_algebraMap_eq' rfl
    obtain ⟨j⟩ := norm A fun _ => ker _
    exact ⟨j, j.commutes, fun θ => ((Algebra.IsIntegral.isIntegral (R := T) θ).map j).tower_top⟩
  have rel {θ : H} {s t : T} (e : t • θ = algebraMap _ _ s) (a b) : d t * a - d s * b ∈ J ↔ φ b * j θ = φ a ∨ d t ∈ J := by
    rw [← ker, ← ker, map_sub, map_mul, map_mul, ← hj s, ← e, Algebra.smul_def, map_mul, hj, sub_eq_zero, mul_assoc, mul_eq_mul_left_iff, mul_comm, eq_comm]
  have val {θ a b} (e : φ b * j θ = φ a) : x.f b * ψ (j θ) = x.f a := by rw [← hψ, ← ψ.map_mul, e, hψ]
  obtain ⟨f, hf⟩ : ∃ f : H →ₐ[O] R, ∀ θ, f θ = ψ (j θ) :=
    ⟨⟨ψ.comp j, fun c => show ψ (j _) = _ by rw [IsScalarTower.algebraMap_apply O T H, hj, hψ, d.commutes, x.f.commutes]⟩, fun _ => rfl⟩
  refine (existsUnique_congr fun h => AlgHom.ext_iff.trans (forall_congr' fun θ => ?_)).1 (exists_tay f ?_ (fun θ => ?_) fun θ => ?_) <;> simp only [hf]
  · refine ⟨fun k => ?_, fun ⟨a, b, r, e, k⟩ => ?_⟩
    · obtain ⟨a, b, n, e⟩ := g.surj (j θ)
      exact ⟨a, b, (un n).isRegular, by rw [k, val e], fun s t k => (rel k a b).2 (.inl e)⟩
    · obtain ⟨s, t, n, c⟩ := frac θ
      exact r.1 (e.trans (val (((rel c a b).1 (k s t c)).resolve_right n)).symm)
  · exact (bounded (U := U) ψ s (x.fin.imp fun _ h => ⟨h.1, fun a => Set.mem_of_eq_of_mem (hψ a) (h.2 a)⟩)).imp fun _ h => ⟨h.1, fun θ => h.2 _ (sp _ (int θ))⟩
  · obtain ⟨a, b, n, e⟩ := g.surj (j θ)
    exact ⟨x.pt a, x.pt b, by rw [← x.res, ← x.res, ← val e, map_mul, mul_div_cancel_left₀ _ (Lat.unit_iff_r.1 (un n))]⟩
  · exact (int θ).map_of_comp_eq x.pt.toRingHom (R.r.toRingHom.comp ψ) (RingHom.ext fun a => ((congrArg R.r (hψ a)).trans (x.res a)).symm)

theorem above_ser [IsScal p O] (d : T →ₐ[O] Ser O σ) {J : Ideal (Ser O σ)} [J.IsPrime] (_ : IsCNL (_ ⧸ J)) {I} (e : J.comap d = I) (x : Tay E (Ser O σ) R) (l : J ≤ x.ker)
    (r : RegAt J x.prime) : ∃! h : Tay E (integralClosure T (FractionRing (T ⧸ I))) R, J ≤ x.ker ∧
      ∀ θ, ∃ a b, IsRegular (x.f b) ∧ x.f b * h.f θ = x.f a ∧ ∀ s t : T, t • θ = algebraMap _ _ s → d t * a - d s * b ∈ J := by
  have : I.IsPrime := e ▸ inferInstance
  have e (a) : d a ∈ J ↔ a ∈ I := e ▸ .rfl
  simp only [l, true_and]
  exact above d (residue_quot J) (by simp only [e]; exact norm_frac) (fun _ _ _ _ _ k => exists_norm fun a => (k a).trans (e a)) x l r

end ArtinAllFields.EF.LocalAtP.JetLifting
