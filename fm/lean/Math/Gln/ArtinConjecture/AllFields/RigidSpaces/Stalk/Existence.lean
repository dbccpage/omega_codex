import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk.Basic
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk.CohenRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
namespace ArtinAllFields.Stalk
open IsLocalRing ArtinSoluble CA

variable {p : ℕ} {A B S K : Type} [CommRing A] [CommRing B] [CommRing S] [Field K]

variable (p) in
def Good (x : A →+* K) : Prop := ∃ (S : Type) (_ : CommRing S) (f : A →+* S) (r : S →+* K), IsStalk p f r ∧ r.comp f = x ∧
  IsRegularLocalRing (S ⧸ (RingHom.ker x).map f)

theorem Good.comp {x : B →+* K} (h : Good p x) {φ : A →+* B} (et : PEtale p φ) (fl : φ.Flat)
    (k : (RingHom.ker (x.comp φ)).map φ = RingHom.ker x) : Good p (x.comp φ) := by
  obtain ⟨S, _, f, r, h, rfl, reg⟩ := h
  exact ⟨S, _, f.comp φ, r, ⟨h.cnl, h.surj, h.etale.comp et, fl.comp h.flat⟩, rfl, by rwa [← Ideal.map_map, k]⟩

theorem flat_quotient {f : A →+* B} (h : f.Flat) (I : Ideal A) : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Flat := by
  algebraize [f]
  exact RingHom.flat_algebraMap_iff.2 (Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv)

theorem quotient {f : A →+* S} {r : S →+* K} (h : IsStalk p f r) (I : Ideal A) (le : I.map f ≤ RingHom.ker r) :
    IsStalk p (Ideal.quotientMap (I.map f) f Ideal.le_comap_map) (Ideal.Quotient.lift (I.map f) r le) :=
  have := h.cnl
  have := (Ideal.Quotient.lift (I.map f) r le).domain_nontrivial
  ⟨isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective, .of_comp (g := Ideal.Quotient.mk _) h.surj, h.etale.quotient I, flat_quotient h.flat I⟩

theorem Good.of_surjective {x : B →+* K} {φ : A →+* B} (su : Function.Surjective φ) (h : Good p (x.comp φ)) : Good p x := by
  obtain ⟨S, _, f, r, h, e, reg⟩ := h
  have le : RingHom.ker φ ≤ RingHom.ker (x.comp φ) := fun a (h : φ a = 0) => by simp [h]
  have q := quotient h (RingHom.ker φ) (by rwa [Ideal.map_le_iff_le_comap, RingHom.comap_ker, e])
  let i := (RingHom.quotientKerEquivOfSurjective su).symm
  have c : ((Ideal.quotientMap ((RingHom.ker φ).map f) f Ideal.le_comap_map).comp i.toRingHom).comp φ = (Ideal.Quotient.mk _).comp f := by
    ext; simp [i]
  refine ⟨_, _, _, _, ⟨q.cnl, q.surj, q.etale.comp (.of_bijective (f := i.toRingHom) i.bijective), .comp (.of_bijective i.bijective) q.flat⟩, ?_, ?_⟩
  · rw [← RingHom.cancel_right su, RingHom.comp_assoc, c]
    exact e
  · rw [← Ideal.map_comap_of_surjective φ su (RingHom.ker x), Ideal.map_map, c, ← Ideal.map_map]
    exact .of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_mono (f := f) le)).symm

open MvPowerSeries in
theorem series_ker {σ : Type} {π : A →+* B} (h : ∀ a, π a = 0 → (p : A) ∣ a) (z : MvPowerSeries σ A) (e : map π z = 0) :
    (p : MvPowerSeries σ A) ∣ z := by
  choose w hw using fun d => h (coeff d z) congr(coeff d $e)
  rw [← map_natCast C]
  exact ⟨w, ext fun d => (hw d).trans (coeff_C_mul d w _).symm⟩

theorem series_surj {σ : Type} {π : A →+* B} (h : Function.Surjective π) : Function.Surjective (MvPowerSeries.map (σ := σ) π) :=
  h.comp_left (α := σ →₀ ℕ)

theorem const_surj {σ : Type} {π : A →+* B} (h : Function.Surjective π) :
    Function.Surjective (π.comp (MvPowerSeries.constantCoeff (σ := σ))) := fun b => (h b).elim fun a e => ⟨.C a, by simpa⟩

variable [Fact p.Prime] [CharP K p] [PerfectRing K p]

open MvPowerSeries in
theorem good_series {V ι : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [FFinite p V] [Fintype ι] (σ : Type) [Fintype σ]
    {g : V →+* MvPowerSeries ι (WittVector p K)} (h : PEtale p g) (y : V →+* K) [IsLocalHom y] (ky : ∀ v, y v = 0 → (p : V) ∣ v)
    (e : (WittVector.constantCoeff.comp constantCoeff).comp g = y) : Good p (y.comp (constantCoeff (σ := σ))) := by
  have := wittVector_isCompleteNoetherianLocal p K
  have sW := WittVector.constantCoeff_surjective p (R := K)
  let π : MvPowerSeries σ (MvPowerSeries ι (WittVector p K)) →+* MvPowerSeries ι K := (map WittVector.constantCoeff).comp constantCoeff
  have k : (RingHom.ker (y.comp (constantCoeff (σ := σ)))).map (map g) = RingHom.ker π := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun z m => ?_) fun z m => ?_
    · obtain ⟨v, hv⟩ := ky (constantCoeff z) m
      have : (p : MvPowerSeries ι K) = 0 := by rw [← map_natCast C, CharP.cast_eq_zero, map_zero]
      simp [π, hv, this]
    rw [← sub_add_cancel z (C (constantCoeff z))]
    refine add_mem (span_range_le.2 (fun i => ?_) (Iwasawa.Adic.sub_C_mem z))
      (Ideal.mem_of_dvd _ (map_dvd C (series_ker (fun w => (witt_ker p w).1) (constantCoeff z) m)) ?_)
    · rw [← map_X g]
      exact Ideal.mem_map_of_mem _ (by simp)
    · rw [map_natCast, ← map_natCast (map (σ := σ) g)]
      exact Ideal.mem_map_of_mem _ (by simp)
  have i := (Ideal.quotEquivOfEq k).trans (RingHom.quotientKerEquivOfSurjective (const_surj (series_surj sW)))
  have c : ((WittVector.constantCoeff.comp constantCoeff).comp constantCoeff).comp (map (σ := σ) g) = y.comp constantCoeff := by rw [← e]; rfl
  refine ⟨_, _, _, _, ⟨{}, const_surj (const_surj sW), etale_map h σ, ?_⟩, c, .of_ringEquiv i.symm⟩
  have l : IsLocalHom (y.comp (constantCoeff (σ := σ))) := ⟨fun z u => isUnit_iff_constantCoeff.2 (.of_map y _ u)⟩
  have d := ringKrullDim_eq_of_ringEquiv i
  rw [RingHom.ker_eq_comap_bot, ← maximalIdeal_eq_bot, maximalIdeal_comap] at d
  rw [← c] at l
  have := @isLocalHom_of_comp _ _ _ _ _ _ _ _ l
  have mir {P Q : Type} [CommRing P] [CommRing Q] [IsRegularLocalRing P] [IsRegularLocalRing Q] (f : P →+* Q) [l : IsLocalHom f] :
      ringKrullDim P + ringKrullDim (Q ⧸ (maximalIdeal P).map f) ≤ ringKrullDim Q → f.Flat :=
    let := f.toAlgebra
    have : IsLocalHom (algebraMap P Q) := l
    have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ Q
    RegularLocalRings.flat P Q
  apply mir
  rw [d]
  simp only [ringKrullDim_mvPowerSeries]
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one V, IsDiscreteValuationRing.ringKrullDim_eq_one (WittVector p K),
    ringKrullDim_eq_zero_of_field, zero_add, add_right_comm]

theorem good_comp_of_isCompleteNoetherianLocal [IsCNL A] {k : Type} [Field k] [FFinite p k] (ρ : A →+* k) (su : Function.Surjective ρ) (x : k →+* K) :
    Good p (x.comp ρ) := by
  have := x.charP x.injective p
  have := wittVector_isCompleteNoetherianLocal p K
  obtain ⟨V, _, _, _, co, π, sπ, p0, kπ⟩ := exists_cohen p k
  have mx : maximalIdeal V = .span {(p : V)} := by ext; rw [← ker_eq_maximalIdeal π sπ, Ideal.mem_span_singleton, ← kπ]; rfl
  have : IsCNL V := { isAdicComplete := by rwa [mx] }
  have := isFFinite p sπ
  obtain ⟨n, t, inj, sur⟩ := exists_pBasis p k
  obtain ⟨t, rfl⟩ := sπ.comp_left t
  have et := PEtale.of_pBasis (p := p) t (mem_nonZeroDivisors_of_ne_zero p0) (fun c => by simpa [← kπ] using inj (π ∘ c)) fun a => by
    obtain ⟨c, e⟩ := sur (π a)
    obtain ⟨c, rfl⟩ := sπ.comp_left c
    exact ⟨c, by simp [← kπ, ← e]⟩
  choose u hu using fun i => su (π (t i))
  obtain ⟨j, ⟨-, hj⟩, -⟩ := lift et su (MvPolynomial.eval₂Hom (Int.castRingHom A) u) π
    (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [hu]))
  have : IsCNL (MvPowerSeries (Fin n) (WittVector p K)) := {}
  obtain ⟨a, ea, ha⟩ : ∃ a : MvPolynomial (Fin n) ℤ →+* MvPowerSeries (Fin n) (WittVector p K), PEtale p a ∧
      ∀ i, a (.X i) = .C (WittVector.teichmuller p (x (π (t i)))) + .X i :=
    ⟨_, etale_series (PEtale.wittVector p K) fun i => WittVector.teichmuller p (x (π (t i))), by simp⟩
  obtain ⟨g, ⟨rfl, hg⟩, -⟩ := lift et (const_surj (WittVector.constantCoeff_surjective p)) a (x.comp π)
    (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [ha]))
  obtain ⟨m, y, hy⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (RingHom.ker ρ))
  obtain ⟨φ, sφ, -, -, e⟩ := exists_surjective j ρ (hj ▸ sπ) y (span_range_le.1 hy.le) (le_sup_of_le_right ((ker_eq_maximalIdeal ρ su).ge.trans hy.ge))
  refine .of_surjective sφ ?_
  rw [RingHom.comp_assoc, e, hj]
  have := IsLocalHom.of_surjective π sπ
  exact good_series (Fin m) (ea.of_comp et) (x.comp π) (by simp [kπ]) hg

variable [IsNoetherianRing A] [FFinite p A]

theorem good_local [IsLocalRing A] (x : ResidueField A →+* K) : Good p (x.comp (residue A)) := by
  have : IsCNL (AdicCompletion (maximalIdeal A) A) := {}
  let ρ : AdicCompletion (maximalIdeal A) A →+* ResidueField A := (AdicCompletion.evalOneₐ (maximalIdeal A)).toRingHom
  have e : ρ.comp (algebraMap A _) = residue A := (AdicCompletion.evalOneₐ (maximalIdeal A)).comp_algebraMap
  have su : Function.Surjective ρ := AdicCompletion.evalOneₐ_surjective _
  rw [← e]
  refine (good_comp_of_isCompleteNoetherianLocal ρ su x).comp (PEtale.adicCompletion p A _) (RingHom.flat_algebraMap_iff.2 inferInstance) ?_
  rw [RingHom.comp_assoc, e, RingHom.ker_comp_of_injective _ x.injective, RingHom.ker_comp_of_injective _ x.injective,
    ker_eq_maximalIdeal ρ su, ker_residue, AdicCompletion.maximalIdeal_eq_map]

omit [Fact p.Prime] [IsNoetherianRing A] [FFinite p A] in
theorem etale_loc (M : Submonoid A) : PEtale p (algebraMap A (Localization M)) :=
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization M) M
  .of_formallyEtale

variable (p) in
theorem good (x : A →+* K) : Good p x := by
  have := RingHom.ker_isPrime x
  let y := Ideal.ResidueField.lift (RingHom.ker x) x le_rfl fun a h => IsUnit.mk0 (x a) h
  have e : (y.comp (residue _)).comp (algebraMap A _) = x := RingHom.ext (Ideal.ResidueField.lift_algebraMap (RingHom.ker x) x le_rfl fun a h => IsUnit.mk0 (x a) h)
  exact (congrArg (Good p) e).mp ((good_local y).comp (etale_loc _) (RingHom.flat_algebraMap_iff.2 inferInstance)
    (IsLocalization.map_under (RingHom.ker x).primeCompl _ (RingHom.ker (y.comp (residue _)))))

theorem isStalk [IsCNL S] {f : A →+* S} {r : S →+* K} (h : PEtale p f) (su : Function.Surjective r) :
    IsStalk p f r ∧ IsRegularLocalRing (S ⧸ (RingHom.ker (r.comp f)).map f) := by
  obtain ⟨S', _, f', r', h', e, reg⟩ := good p (r.comp f)
  have := h'.cnl
  obtain ⟨g, hg, -⟩ := unique h'.etale h h'.surj su e
  exact ⟨⟨‹_›, su, h, hg ▸ h'.flat.comp (.of_bijective g.bijective)⟩,
    .of_ringEquiv (Ideal.quotientEquiv ((RingHom.ker (r.comp f)).map f') _ g (by rw [Ideal.map_map, hg]))⟩

end ArtinAllFields.Stalk
