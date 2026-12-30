import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FramePolydisc
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Defs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalSupport
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ RankInduction₂.Fr IsLocalRing Function TensorProduct
open EveryFieldAutomorphy (Dom IntegerSubring₂)
variable {p n : ℕ} [Fact p.Prime] {O A B C σ : Type} [CommRing O] [CommRing A] [CommRing B] [Field C] [Finite σ]

theorem ultra_bij [IsCNL A] [Finite (ResidueField A)] : Bijective (algebraMap A (UltraRing A)) := by
  have : IsHausdorff ((maximalIdeal A).map (algebraMap A (UltraRing A))) (UltraRing A) := by rw [← UltraRing.maximalIdeal_eq]; infer_instance
  refine ⟨FaithfulSMul.algebraMap_injective _ _, surjective_of_mk_map_comp_surjective (I := maximalIdeal A) _
    (Ideal.Quotient.mk_surjective.forall.2 (UltraRing.mk_surjective.forall.2 fun a => ?_))⟩
  obtain ⟨c, h⟩ := residue_surjective.exists.1 (Ultrafilter.eventually_exists_iff.1 (Filter.Eventually.of_forall (f := NatHyperfilter) fun i => exists_eq (a' := residue A (a i))))
  have := (UltraRing.mk_mem_maximalIdeal (a := (fun _ => c) - a)).2 (h.mono fun _ => Ideal.Quotient.eq.1)
  rw [map_sub, UltraRing.maximalIdeal_eq] at this
  exact ⟨c, Ideal.Quotient.eq.2 this⟩

variable (A) in
theorem const_bij [IsCNL A] [Finite (ResidueField A)] : Bijective (Fr.const A) :=
  have : IsCNL (UltraRing A) := ⟨⟩
  have := EveryFieldAutomorphy.DomainFamilyAlgebra.finite_res _ (.of_surjective _ (ultra_bij (A := A)).2)
  (ultra_bij (A := UltraRing A)).comp ultra_bij

theorem exists_artinian_jet [Algebra O A] [Algebra O C] [Module.Finite O A] [Module.Flat O C] (β : A →ₐ[O] C) : ∃ (R : ArtinLocalAlgebra C) (f : A →+* R),
    (∀ a, f (algebraMap O A a) = algebraMap C R (algebraMap O C a)) ∧ (∀ a, R.r (f a) = β a) ∧ ∀ c, f c = 0 → ∃ s, s * c = 0 ∧ β s ≠ 0 := by
  have loc {T : Type} [CommRing T] [Algebra C T] [Module.Finite C T] (π : T →ₐ[C] C) :
      ∃ (R : ArtinLocalAlgebra C) (f : T →ₐ[C] R), (∀ a, R.r (f a) = π a) ∧ ∀ c, f c = 0 → ∃ s, π s ≠ 0 ∧ s * c = 0 := by
    have := RingHom.ker_isPrime π
    have := IsArtinianRing.of_finite C T
    let M := (RingHom.ker π).primeCompl
    have : Module.Finite C (Localization M) := .of_surjective (IsScalarTower.toAlgHom C T _).toLinearMap (IsArtinianRing.localization_surjective M _)
    have u (m : M) : IsUnit (π m) := Ne.isUnit m.2
    exact ⟨⟨Localization.AtPrime (RingHom.ker π), IsLocalization.liftAlgHom u⟩, IsScalarTower.toAlgHom C T (Localization M), IsLocalization.lift_eq (g := π.toRingHom) u,
      fun c z => ((IsLocalization.map_eq_zero_iff M (Localization M) c).1 z).elim fun m h => ⟨m, m.2, h⟩⟩
  obtain ⟨R, f, e, k⟩ := loc (Algebra.TensorProduct.lift (AlgHom.id C C) β fun _ _ => .all _ _)
  let i : A →ₐ[O] C ⊗[O] A := Algebra.TensorProduct.includeRight
  refine ⟨R, f.toRingHom.comp i, fun a => (congrArg f (i.commutes a)).trans (f.commutes (algebraMap O C a)), by simp [e, i], fun c z => ?_⟩
  obtain ⟨m, ne, h⟩ := k (1 ⊗ₜ c) z
  have mul (m : C ⊗[O] A) : (LinearMap.mulRight O c).lTensor C m = m * 1 ⊗ₜ c := m.inductionOn (by simp) fun _ _ a b => by simp [a, b, add_mul]
  obtain ⟨m, rfl⟩ := (Module.Flat.lTensor_exact C (LinearMap.mulRight O c).exact_subtype_ker_map m).1 ((mul m).trans h)
  contrapose! ne
  exact m.inductionOn (fun _ s => by simp [ne s s.2]) fun _ _ a b => by simp [a, b]

theorem exists_jet_aux [IsCNL O] [IsCNL B] [IsDomain B] [Finite (ResidueField B)] [Algebra O B] [IsLocalHom (algebraMap O B)] [Algebra O C] [Module.Flat O C]
    (β : B →ₐ[O] C) (int : ∀ a, IsIntegral O (β a)) {c : B} (ne : c ≠ 0) :
    ∃ (R : ArtinLocalAlgebra C) (f : B →+* R), (∀ a, f (algebraMap O B a) = algebraMap C R (algebraMap O C a)) ∧ (∀ a, R.r (f a) = β a) ∧ f c ≠ 0 := by
  let P := RingHom.ker β
  have : P.IsPrime := RingHom.ker_isPrime β
  contrapose! ne
  refine (FaithfulSMul.algebraMap_eq_zero_iff B (Localization.AtPrime P)).1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top).le
    (Ideal.mem_iInf.2 fun k => Ideal.pow_le_pow_right k.le_succ ?_))
  have le : P ^ (k + 1) ≤ P := Ideal.pow_le_self k.succ_ne_zero
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top this.ne_top le)
  have s := Ideal.Quotient.mk_surjective (I := P ^ (k + 1))
  have := isCNL_of_surjective_of_nontrivial _ s
  have := IsLocalHom.of_surjective _ s
  have := EveryFieldAutomorphy.DomainFamilyAlgebra.finite_res _ (.of_surjective _ s)
  have : IsLocalHom (algebraMap O (B ⧸ P ^ (k + 1))) := RingHom.isLocalHom_comp (Ideal.Quotient.mk _) (algebraMap O B)
  have : Module.Finite O (B ⧸ P ^ (k + 1)) := EveryFieldAutomorphy.DomainFamilyAlgebra.finite_of_le <| Eq.ge <| radical_map_maximalIdeal <| s.forall.2 fun a => by
    obtain ⟨Q, m, z⟩ := int a
    refine ⟨_, m.pow (k + 1), (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ O _) a _).trans (Ideal.Quotient.eq_zero_iff_mem.2 ?_)⟩
    rw [map_pow]; exact Ideal.pow_mem_pow (I := P) ((Polynomial.aeval_algHom_apply β a Q).symm.trans z) _
  obtain ⟨R, f, a, b, h⟩ := exists_artinian_jet (Ideal.Quotient.liftₐ (P ^ (k + 1)) β fun _ h => le h)
  obtain ⟨u, z, hu⟩ := s.exists.1 (h _ (ne R (f.comp (Ideal.Quotient.mk _)) a fun _ => b _))
  rw [← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ (⟨u, hu⟩ : P.primeCompl)), ← map_mul, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 z)

variable (C) in
theorem exists_jet [Algebra (PadicAlgCl p) C] {E : L.PField p} {B : Dom E} (b : B.Pt) {c : B} (ne : c ≠ 0) : ∃ (R : ArtinLocalAlgebra C) (f : B →+* R),
    (∀ a : IntegerSubring₂ E, f (algebraMap _ B a) = algebraMap C R (algebraMap (PadicAlgCl p) C a)) ∧ (∀ a, R.r (f a) = algebraMap _ C (b.f a)) ∧ f c ≠ 0 := by
  have := B.fd
  have fl (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O C] (h : Injective (algebraMap O C)) : Module.Flat O C :=
    have := (faithfulSMul_iff_algebraMap_injective O C).2 h
    inferInstance
  have := fl (IntegerSubring₂ E) ((algebraMap (PadicAlgCl p) C).injective.comp Subtype.val_injective)
  let i : PadicAlgCl p →ₐ[IntegerSubring₂ E] C := ⟨algebraMap _ _, fun _ => rfl⟩
  exact exists_jet_aux (i.comp ⟨b.f, b.lin⟩) (fun a => (EveryFieldAutomorphy.DomainFamilyAlgebra.integral E (b.le a)).map i) ne

theorem max_le [IsLocalRing O] {I : Ideal (MvPowerSeries σ O)} (c : ∀ a ∈ maximalIdeal O, algebraMap _ _ a ∈ I) (x : ∀ k, .X k ∈ I) : maximalIdeal _ ≤ I := fun f m =>
  (Submodule.sub_mem_iff_left _ (c _ (mt MvPowerSeries.isUnit_iff_constantCoeff.2 m))).1 (Ideal.span_le.2 (Set.range_subset_iff.2 x) (Iwasawa.Adic.sub_C_mem f))

section
variable [IsCNL O] [Finite (ResidueField O)] [Algebra O A]
variable (O σ) in
theorem finite_series : Finite (ResidueField (MvPowerSeries σ O)) :=
  have : IsLocalHom (MvPowerSeries.constantCoeff (σ := σ) (R := O)) := ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩
  .of_injective _ (ResidueField.map (MvPowerSeries.constantCoeff (σ := σ) (R := O))).injective

open Polynomial in
theorem finite_quot (f : MvPowerSeries σ O →ₐ[O] A) (s : Surjective f) (int : ∀ k, IsIntegral O (f (.X k))) : Module.Finite O A := by
  cases subsingleton_or_nontrivial A; infer_instance
  have := finite_series O σ
  have := isCNL_of_surjective_of_nontrivial f.toRingHom s
  have l := IsLocalHom.of_surjective f.toRingHom s
  have := EveryFieldAutomorphy.DomainFamilyAlgebra.finite_res _ (.of_surjective f.toRingHom s)
  have lo : IsLocalHom (algebraMap O A) := ⟨fun a u => (l.1 (algebraMap _ _ a) (by simpa using u)).map MvPowerSeries.constantCoeff⟩
  refine EveryFieldAutomorphy.DomainFamilyAlgebra.finite_of_le ((Ideal.radical_eq_sInf _).ge.trans' (le_sInf fun I ⟨le, pr⟩ => s.forall.2 fun a m => ?_))
  refine max_le (I := I.comap f) (fun a m => by simpa using le (Ideal.mem_map_of_mem _ m)) (fun k => by_contra fun (n : f _ ∉ I) => ?_) (mt (IsUnit.map f) m)
  have m : f (.X k) ∈ maximalIdeal A := map_nonunit f.toRingHom _ (X_mem k)
  have step (Q : O[X]) (h : aeval (f (.X k)) Q ∈ I) : Q.coeff 0 ∈ maximalIdeal O ∧ aeval (f (.X k)) Q.divX ∈ I := by
    rw [← X_mul_divX_add Q, map_add, map_mul, aeval_X, aeval_C] at h
    have c : Q.coeff 0 ∈ maximalIdeal O := mt (IsUnit.map _) ((Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ m)).1 (le_maximalIdeal pr.ne_top h))
    exact ⟨c, (pr.mem_or_mem ((I.add_mem_iff_left (le (Ideal.mem_map_of_mem _ c))).1 h)).resolve_left n⟩
  have all (i) (Q : O[X]) (h : aeval (f (.X k)) Q ∈ I) : Q.coeff i ∈ maximalIdeal O := by
    induction i generalizing Q with
    | zero => exact (step Q h).1
    | succ i ih => exact coeff_divX (p := Q) ▸ ih _ (step Q h).2
  obtain ⟨Q, mo, z⟩ := int k
  exact all Q.natDegree Q (by rw [aeval_def, z]; exact zero_mem _) (by simp [mo])

theorem series_ext {f g : MvPowerSeries σ O →ₐ[O] A} (int : ∀ k, IsIntegral O (f (.X k))) (e : ∀ k, f (.X k) = g (.X k)) (a) : f a = g a := by
  have fin (f : MvPowerSeries σ O →ₐ[O] A) (int : ∀ k, IsIntegral O (f (.X k))) := finite_quot f.rangeRestrict f.rangeRestrict_surjective fun k =>
    (isIntegral_algHom_iff f.range.val Subtype.val_injective).1 (int k)
  have := fin f int
  have := fin g fun k => e k ▸ int k
  have := Subalgebra.finite_sup f.range g.range
  have key {T : Type} [CommRing T] [Algebra O T] [Module.Finite O T] (f g : MvPowerSeries σ O →ₐ[O] T) (e : ∀ k, f (.X k) = g (.X k)) : f = g := by
    have := IsNoetherianRing.of_finite O T
    have : IsHausdorff (⊥ : Ideal T).jacobson T := .of_le_jacobson _ _ le_rfl
    have i : f.toRingHom.IsIntegral := .tower_top (algebraMap O _) _ (f.comp_algebraMap ▸ algebraMap_isIntegral_iff.2 inferInstance)
    exact SerAux.alg_ext (⊥ : Ideal T).jacobson (fun k => Ideal.mem_sInf.2 fun I ⟨_, _⟩ =>
      (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i I)).ge (X_mem k)) e
  exact congr(($(key (f.codRestrict (f.range ⊔ g.range) fun a => Algebra.mem_sup_left ⟨a, rfl⟩) (g.codRestrict _ fun a => Algebra.mem_sup_right ⟨a, rfl⟩)
    fun k => Subtype.ext (e k)) a).1)
end

variable {E : ImagQuad p} {F : Fld E} {S : F.Lev}

inductive CriticalCoordinate (n : ℕ) (S : F.Lev) : Type
  | w | δ (v : WildPrime F) (i : Fin (n + 1)) (g : Dec v.1) | η (v : Sh.Tame S) (i : Fin (n + 1)) | s (v : Sh.Tame S) (i : Fin (n + 1))

def CriticalCoordinate.of (y : Sh.Datum (n + 1) A S) (x : A) : CriticalCoordinate n S → A
  | w => x | δ v i g => y.δ i (S.loc v.1.place g.1) | η v i => y.η v i | s v i => y.s v i
def CriticalCoordinate.dat (P : Dat F n A) : CriticalCoordinate n S → A
  | w => P.w | δ v i g => P.δ v g i | η v i => P.η ⟨v.1.1, v.2⟩ i | s v i => (-1) ^ (i.1 + 1) * P.rev ⟨v.1.1, v.2⟩ (i + 1)
def CriticalCoordinate.base (k : CriticalCoordinate n S) : ℤ := k.dat ⟨⟨0, 1⟩, 0, 0⟩

theorem CriticalCoordinate.map_dat (f : A →+* B) (P : Dat F n A) (k : CriticalCoordinate n S) : f (k.dat P) = k.dat (P.map f) := by
  cases k <;> simp [dat, map_rev f (P := P) (P' := P.map f) fun _ => rfl]

theorem CriticalCoordinate.dat_small [IsLocalRing A] {P : Dat F n A} (h : ∀ a, P.co a ∈ maximalIdeal A) (k : CriticalCoordinate n S) : k.dat P - k.base ∈ maximalIdeal A := by
  have h (a) := (residue_eq_zero_iff _).2 (h a)
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, map_intCast, ← eq_intCast (Int.castRingHom _), base, map_dat, map_dat]
  congr 1
  refine Dat.ext ?_ (funext₃ fun v g i => ?_) (funext₂ fun v i => ?_) (funext₂ fun v i => ?_)
  · simpa [Dat.co, Par.co] using h (.par .w)
  · simpa [Dat.co, Par.co, sub_eq_zero] using h (.par (.δ v g i))
  · simpa [Dat.co] using h (.η v i)
  · simpa [Dat.co] using h (.a v i)

structure IsUniv (c : O →+* A) (y : Sh.Datum (n + 1) A S) (w : A) : Prop where
  p_mem : ¬ IsUnit (p : A)
  small : y.Small
  ext : ∀ {R : Type} [CommRing R] (f g : A →+* R), (∀ a, g (c a) = f (c a)) → (∀ a, (f.comp c).IsIntegralElem (f a)) → (∀ k, f (CriticalCoordinate.of y w k) = g (CriticalCoordinate.of y w k)) → ∀ a, f a = g a
  ex : ∀ {B : Type} [CommRing B] [IsCNL B], ¬ IsUnit (p : B) → ∀ (a : O →+* B) (z : CriticalCoordinate n S → B), (∀ k, z k - k.base ∈ maximalIdeal B) →
    (∀ v i, IsChar fun g => z (.δ v i g)) → ∃ φ : A →+* B, IsLocalHom φ ∧ (∀ x, φ (c x) = a x) ∧ ∀ k, φ (CriticalCoordinate.of y w k) = z k

variable (n S) in
theorem exists_univ [IsDomain O] {ζ : ℤ_[p] →+* O} (fin : ζ.Finite) :
    ∃ (U : Type) (_ : CommRing U) (_ : IsCNL U) (_ : Finite (ResidueField U)) (c : O →+* U) (y : Sh.Datum (n + 1) U S) (w : U), IsUniv c y w := by
  have := isCNL_of_finite_of_isDomain ζ fin
  have rad := radical_map_maximalIdeal fin.to_isIntegral
  have : IsLocalHom ζ := ((local_hom_TFAE ζ).out 1 3).2 (Ideal.le_radical.trans rad.le)
  have := EveryFieldAutomorphy.DomainFamilyAlgebra.finite_res ζ fin
  choose m g b using fun v : WildPrime F => exists_basis v.1
  have hp : (p : MvPowerSeries (Var n S m) O) ∈ maximalIdeal _ := fun u => map_nonunit ζ p PadicInt.p_nonunit (by simpa using u.map MvPowerSeries.constantCoeff)
  choose χ sm c val using fun i v => (b v).ex hp (fun k => .X (.δ v i k)) fun _ => X_mem _
  choose δ sm' _ loc using fun i => exists_prod S (χ i) (sm i) (c i)
  refine ⟨_, _, inferInstance, finite_series O (Var n S m), algebraMap _ _, ⟨δ, fun v i => .X (.η v i), fun v i => .X (.a v i) + (CriticalCoordinate.s v i).base⟩, .X .w, hp,
    ⟨sm', fun _ _ => X_mem _⟩, fun f f' sc int e => ?_, fun {B} _ _ hp a z small ch => ?_⟩
  · let := (f.comp (algebraMap O _)).toAlgebra
    refine series_ext (f := ⟨f, fun _ => rfl⟩) (g := ⟨f', sc⟩) (fun _ => int _) ?_
    rintro (_ | ⟨v, i, k⟩ | ⟨v, i⟩ | ⟨v, i⟩)
    exacts [e .w, by simpa [CriticalCoordinate.of, loc, val] using e (.δ v i (g v k)), e (.η v i), by simpa [CriticalCoordinate.of] using e (.s v i)]
  let := a.toAlgebra
  let ν : Var n S m → CriticalCoordinate n S | .w => .w | .δ v i k => .δ v i (g v k) | .η v i => .η v i | .a v i => .s v i
  obtain ⟨φ, h⟩ := CA.exists_eval (R := O) (maximalIdeal B) _ fun k => small (ν k)
  have le : maximalIdeal O ≤ (maximalIdeal B).comap a := by
    rw [← rad, Ideal.IsPrime.radical_le_iff inferInstance, Ideal.map_le_iff_le_comap, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem]; simpa using hp
  have l : IsLocalHom φ.toRingHom := ((local_hom_TFAE φ.toRingHom).out 1 4).2
    (max_le (I := (maximalIdeal B).comap φ) (fun x m => by rw [Ideal.mem_comap, φ.commutes]; exact le m) fun k => by rw [Ideal.mem_comap, h]; exact small _)
  refine ⟨_, l, φ.commutes, ?_⟩
  rintro (_ | ⟨v, i, k⟩ | ⟨v, i⟩ | ⟨v, i⟩)
  on_goal 2 => simp only [CriticalCoordinate.of, loc]; refine (b v).ext (Rep.char_map φ.toRingHom (c i v)) (ch v i) (fun k => ?_) k
  all_goals simp [CriticalCoordinate.of, h, ν, val, CriticalCoordinate.base, CriticalCoordinate.dat]

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalSupport
