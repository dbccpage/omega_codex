import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.UniversalProperty

noncomputable section

namespace ArtinSoluble

open IsLocalRing

variable {p : ℕ} {ι A B C G H : Type} [CommRing A] [CommRing B] [CommRing C] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]

namespace Iwasawa

theorem ringHom_ext_basis [Fact p.Prime] [Finite ι] [DecidableEq ι] [PComplete p A] (e : G ≃ₜ* Multiplicative (ι → ℤ_[p]))
    (J : Ideal B) [IsHausdorff J B] {F F' : Iwasawa A G →+* B}
    (hJ : ∀ i, F (of A (e.symm (.ofAdd (Pi.single i 1)))) - 1 ∈ J) (hA : ∀ a, F (algebraMap A _ a) = F' (algebraMap A _ a))
    (hG : ∀ i, F (of A (e.symm (.ofAdd (Pi.single i 1)))) = F' (of A (e.symm (.ofAdd (Pi.single i 1))))) : F = F' := by
  have := IsFiniteZpModule.of_equiv e
  refine Adic.ext_of_span J ((fun g => of A g - 1) ∘ fun i => e.symm (.ofAdd (Pi.single i 1)))
    (fun x => ⟨_, hA (aug A G x), ?_⟩) (by simpa using hJ) (by simpa using hG)
  rw [Set.range_comp]
  have h : x - algebraMap A _ (aug A G x) ∈ augIdeal A (Set.univ : Set G) := by simp [← ker_aug]
  refine mem_augIdeal_iff.2 fun U hU => mem_augIdeal_iff.1 h U fun g _ => ?_
  rw [← e.symm_apply_apply g]
  exact IsFiniteZpModule.apply_mem (e.symm : Multiplicative (ι → ℤ_[p]) →ₜ* G) U.toSubgroup U.isClosed (fun i => hU ⟨i, rfl⟩) _

variable (A) in
theorem exists_coords [Fact p.Prime] [Finite ι] [DecidableEq ι] [PComplete p A] (e : G ≃ₜ* Multiplicative (ι → ℤ_[p])) :
    ∃ Φ : Iwasawa A G ≃ₐ[A] MvPowerSeries ι A,
      ∀ i, Φ (of A (e.symm (.ofAdd (Pi.single i 1)))) = 1 + MvPowerSeries.X i := by
  have := IsFiniteZpModule.of_equiv e
  have := PComplete.out (p := p) (A := A)
  let J := (Ideal.span {(p : A)}).comap (MvPowerSeries.constantCoeff (σ := ι))
  obtain ⟨χ, hχ, -, h1⟩ := (IsFreeFamily.of_hom (e : G →ₜ* Multiplicative (ι → ℤ_[p]))
    fun i => e.apply_symm_apply _).exists_char J (by simp [J]) (fun i => 1 + MvPowerSeries.X i) (by simp [J])
  obtain ⟨F', hF'⟩ := Adic.exists_eval (A := A) (pIdeal p A G) (fun i => of A (e.symm (.ofAdd (Pi.single i 1))) - 1)
    fun i => of_sub_one_mem_adicIdeal _ _
  obtain ⟨F, hA, hG⟩ : ∃ F : Iwasawa A G →+* MvPowerSeries ι A, (∀ a, F (algebraMap A _ a) = algebraMap A _ a) ∧
      ∀ g, F (of A g) = χ g := ⟨eval (algebraMap A _) J χ hχ, by simp, by simp⟩
  have e1 : RingHom.id _ = F.comp F'.toRingHom := Adic.series_ext J (by simp [J]) (by simp [hA]) (by simp [hF', hG, h1])
  have e2 : RingHom.id _ = F'.toRingHom.comp F :=
    ringHom_ext_basis e (pIdeal p A G) (fun i => of_sub_one_mem_adicIdeal _ _) (by simp [hA]) (by simp [hF', hG, h1])
  exact ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom F F'.toRingHom e1.symm e2.symm) hA, fun i => (hG _).trans (h1 i)⟩

variable (A) in
def coords [Fact p.Prime] [Finite ι] [DecidableEq ι] [PComplete p A] (e : G ≃ₜ* Multiplicative (ι → ℤ_[p])) :
    Iwasawa A G ≃ₐ[A] MvPowerSeries ι A := (exists_coords A e).choose

@[simp] theorem coords_of_basis [Fact p.Prime] [Finite ι] [DecidableEq ι] [PComplete p A]
    (e : G ≃ₜ* Multiplicative (ι → ℤ_[p])) (i : ι) :
    coords A e (of A (e.symm (.ofAdd (Pi.single i 1)))) = 1 + MvPowerSeries.X i := (exists_coords A e).choose_spec i


theorem constantCoeff_coords [Fact p.Prime] [Finite ι] [DecidableEq ι] [PComplete p A]
    (e : G ≃ₜ* Multiplicative (ι → ℤ_[p])) (x : Iwasawa A G) :
    MvPowerSeries.constantCoeff (coords A e x) = aug A G x :=
  DFunLike.congr_fun (ringHom_ext_basis e ⊥ (F := MvPowerSeries.constantCoeff.comp (coords A e).toAlgHom.toRingHom)
    (F' := (aug A G).toRingHom) (by simp) (by simp [MvPowerSeries.algebraMap_apply]) (by simp)) x

theorem coords_mapCoeff [Fact p.Prime] [Finite ι] [DecidableEq ι] [PComplete p A] [PComplete p B]
    (e : G ≃ₜ* Multiplicative (ι → ℤ_[p])) (f : A →+* B) (x : Iwasawa A G) :
    coords B e (mapCoeff G f x) = MvPowerSeries.map f (coords A e x) :=
  DFunLike.congr_fun (ringHom_ext_basis e ((⊥ : Ideal B).comap (MvPowerSeries.constantCoeff (σ := ι)))
    (F := (coords B e).toAlgHom.toRingHom.comp (mapCoeff G f))
    (F' := (MvPowerSeries.map f).comp (coords A e).toAlgHom.toRingHom) (by simp)
    (by simp [MvPowerSeries.algebraMap_apply]) (by simp)) x

theorem _root_.ArtinSoluble.IsFreeFamily.exists_powerSeries [Fact p.Prime] [Finite ι] [IsFiniteZpModule p G] {g : ι → G}
    (hg : IsFreeFamily p g) (J : Ideal A) [IsAdicComplete J A] (hp : (p : A) ∈ J) (α : ι → A) (hα : ∀ i, α i - 1 ∈ J) :
    ∃ (N : Subgroup G) (_ : IsFiniteZpModule p N) (Φ : Iwasawa A G ≃ₐ[A] MvPowerSeries ι (Iwasawa A N)),
      (∀ n : N, Φ (of A (n : G)) = MvPowerSeries.C (of A n)) ∧
      ∀ i, Φ (algebraMap A _ (α i) * of A (g i) - 1) = MvPowerSeries.X i := by
  classical
  have := PComplete.of_mem J hp
  obtain ⟨N, _, e, hN, he⟩ := hg.exists_equiv
  obtain ⟨χ, hχ, h0, h1⟩ : ∃ χ : G →* Aˣ, AdicCont J χ ∧ (∀ n : N, χ n = 1) ∧ ∀ i, (χ (g i) : A) = α i := by
    obtain ⟨χ, hχ, -, h1⟩ := (IsFreeFamily.of_hom (.id (Multiplicative (ι → ℤ_[p])))
      (g := fun i => .ofAdd (Pi.single i 1)) fun i => rfl).exists_char J hp α hα
    exact ⟨_, hχ.comp ((ContinuousMonoidHom.snd _ _).comp (e : G →ₜ* N × Multiplicative (ι → ℤ_[p]))),
      fun n => show χ (e n).2 = 1 by simp [hN], fun i => show (χ (e (g i)).2 : A) = _ by simp [he, h1]⟩
  refine ⟨N, ‹_›, (twist J hp χ hχ).symm.trans ((pushEquiv A e).trans ((prodEquiv A _ _).trans
    ((coords (Iwasawa A N) (.refl (Multiplicative (ι → ℤ_[p])))).restrictScalars A))), fun n => ?_, fun i => ?_⟩
  · have : (twist J hp χ hχ).symm (of A (n : G)) = of A (n : G) := by simp [AlgEquiv.symm_apply_eq, h0]
    simp [this, hN, MvPowerSeries.algebraMap_apply]
  · rw [map_sub, map_one, ← h1, ← twist_of J hp χ hχ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, sub_eq_iff_eq_add']
    refine Eq.trans ?_ (coords_of_basis (.refl (Multiplicative (ι → ℤ_[p]))) i)
    simp [he, -coords_of_basis]
    rfl

instance instIsNoetherianRing [IsFiniteZpModule p G] [PComplete p A] [IsNoetherianRing A] :
    IsNoetherianRing (Iwasawa A G) := by
  classical
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  obtain ⟨ι, _, f, hf⟩ := IsFiniteZpModule.exists_surjective (p := p) G
  have := isNoetherianRing_of_ringEquiv _ (coords A (.refl (Multiplicative (ι → ℤ_[p])))).symm.toRingEquiv
  exact isNoetherianRing_of_surjective _ _ (push A f).toRingHom (push_surjective hf)

instance instIsDomain [IsFiniteZpModule p G] [IsMulTorsionFree G] [PComplete p A] [IsDomain A] : IsDomain (Iwasawa A G) := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  have : IsDomain (MvPowerSeries (Fin n) A) := NoZeroDivisors.to_isDomain _
  exact (coords A e).toMulEquiv.isDomain

theorem exists_weights (hp : 1 < p) {n : ℕ} (S : Set (Fin n → ℕ)) (hS : S.Nonempty) :
    ∃ a : Fin n → ℕ, ∃ d ∈ S, ∀ d' ∈ S, ∑ i, d' i * p ^ a i = ∑ i, d i * p ^ a i → d' = d := by
  obtain ⟨b, hb⟩ := (WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain (· ∈ S))).bddAbove
  let w : (Fin n → ℕ) → ℕ := fun d => ∑ i, d i * (p ^ ∑ j, b j) ^ (i : ℕ)
  have hw : StrictMono w := fun d d' h => by
    obtain ⟨h, i, hi⟩ := Pi.lt_def.1 h
    exact Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_right _ (h j))
      ⟨i, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_right hi (by positivity)⟩
  obtain ⟨d, hd, hmin⟩ := (InvImage.wf w wellFounded_lt).has_min S hS
  have hlt : ∀ d' ∈ S, w d' = w d → ∀ i, d' i < p ^ ∑ j, b j := fun d' hd' e i =>
    ((hb (minimal_iff_forall_lt.2 ⟨hd', fun y hy hyS => hmin y hyS ((hw hy).trans_eq e)⟩) i).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).trans_lt (Nat.lt_pow_self hp)
  refine ⟨fun i => (∑ j, b j) * i, d, hd, fun d' hd' e => ?_⟩
  simp only [pow_mul] at e
  have : (fun i => Fin.mk _ (hlt d' hd' e i)) = fun i => Fin.mk _ (hlt d hd rfl i) :=
    finFunctionFinEquiv.injective (Fin.ext (by simpa only [finFunctionFinEquiv_apply] using e))
  exact funext fun i => congrArg Fin.val (congrFun this i)

open MvPowerSeries hiding C in
theorem exists_push_ne_zero [Fact p.Prime] [CharP A p] [IsFiniteZpModule p G] [IsMulTorsionFree G] {x : Iwasawa A G} (hx : x ≠ 0) :
    ∃ π : G →ₜ* Multiplicative ℤ_[p], push A π x ≠ 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  obtain ⟨a, _, ⟨d, hd, rfl⟩, hu⟩ := exists_weights hp.one_lt ((⇑) '' {d : Fin n →₀ ℕ | coeff d (coords A e x) ≠ 0})
    (Set.Nonempty.image _ ((ne_zero_iff_exists_coeff_ne_zero _).1 (by simpa using hx)))
  obtain ⟨π, hπ⟩ := IsFiniteZpModule.exists_lift (p := p) fun i => Multiplicative.ofAdd (1 : ℤ_[p]) ^ p ^ a i
  let J := (⊥ : Ideal A).comap (constantCoeff (σ := Unit))
  have : CharP (MvPowerSeries Unit A) p := charP_of_injective_ringHom (C_injective (σ := Unit) (R := A)) p
  obtain ⟨χ, hχ, h1⟩ := exists_char_padicInt (p := p) J (by simp) (b := 1 + X ()) (by simp [J])
  obtain ⟨E, hA, hG⟩ := exists_ringHom (algebraMap A _) J (p := p) (by simp) ((Units.coeHom _).comp χ) hχ
  have hs : HasSubst fun i => (X () : MvPowerSeries Unit A) ^ p ^ a i :=
    hasSubst_of_constantCoeff_zero fun i => by simp [hp.ne_zero]
  have key : ((substAlgHom (R := A) hs).comp (coords A e).toAlgHom).toRingHom =
      E.comp (push A (π.comp (e : G →ₜ* Multiplicative (Fin n → ℤ_[p])))).toRingHom :=
    ringHom_ext_basis e J (by simp [J, -substAlgHom_apply, -coe_substAlgHom, substAlgHom_X, hp.ne_zero]) (by simp [hA, -substAlgHom_apply])
      (by simp [-substAlgHom_apply, -coe_substAlgHom, substAlgHom_X, hπ, hG, h1, add_pow_char_pow])
  refine ⟨π.comp (e : G →ₜ* Multiplicative (Fin n → ℤ_[p])), fun h0 => hd ?_⟩
  have h2 : subst (fun i => (X () : MvPowerSeries Unit A) ^ p ^ a i) (coords A e x) = 0 := by
    simpa [h0] using DFunLike.congr_fun key x
  have h3 := congrArg (coeff (Finsupp.single () (∑ i, d i * p ^ a i))) h2
  have h4 : ∀ d : Fin n →₀ ℕ, (d.prod fun i k => ((X () : MvPowerSeries Unit A) ^ p ^ a i) ^ k) = X () ^ ∑ i, d i * p ^ a i :=
    fun d => by rw [Finsupp.prod_pow, ← Finset.prod_pow_eq_pow_sum]; simp only [pow_mul']
  rw [coeff_subst hs, finsum_eq_single _ d] at h3
  · rwa [h4, coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one] at h3
  · intro d' hne
    by_cases hd' : coeff d' (coords A e x) = 0
    · rw [hd', zero_smul]
    rw [h4, coeff_X_pow, if_neg, smul_zero]
    exact fun h => hne (DFunLike.coe_injective (hu _ ⟨d', hd', rfl⟩ (Finsupp.single_injective _ h).symm))

end Iwasawa
end ArtinSoluble
