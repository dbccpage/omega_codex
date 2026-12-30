import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.RankTwoFibres
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.JacobiCount
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.LefschetzFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SpecialisationIsomorphisms
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.CrystallineLefschetz
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatDiagonalActionJacobiCount
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m] {D : FermatVarietyData m M}

section
variable {A : Type} [CommRing A] {toQ : A →+* Qb} (t : FermatModelOver D toQ)

theorem bcMap_fst {R B : Type} [CommRing R] [CommRing B] {X Y : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp R} {f' : Y ⟶ UnitarySimilitudeShimura.Sp R}
    (φ : R →+* B) (c : X ⟶ Y) (h : c ≫ f' = f) : UnitarySimilitudeShimura.bcMap φ c h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ c :=
  pullback.lift_fst _ _ _

theorem bcMap_snd {R B : Type} [CommRing R] [CommRing B] {X Y : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp R} {f' : Y ⟶ UnitarySimilitudeShimura.Sp R}
    (φ : R →+* B) (c : X ⟶ Y) (h : c ≫ f' = f) : UnitarySimilitudeShimura.bcMap φ c h ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem specMap_id₅ {R : Type} [CommRing R] : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id R) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]

theorem baseChange_map_comp_eq_comp_diagonal {u : Fin (M + 1) → A} {ξ : Fin (M + 1) → rootsOfUnity m Qb}
    (hu : ∀ k, toQ (u k) = ((ξ k : Qbˣ) : Qb)) (α) (ho : α ≫ t.fA = t.fA)
    (hE : Eff t.mA.i₂ t.mA.i₂ (RingHom.id A) u α) : UnitarySimilitudeShimura.bcMap toQ α ho ≫ t.τ = t.τ ≫ D.h ξ := by
  have e1 : Eff t.B.i₂ t.B.i₂ (RingHom.id Qb) (fun k => toQ (u k)) (UnitarySimilitudeShimura.bcMap toQ α ho) := by
    refine t.B.lift _ _ _ _ ?_ ?_
    · rw [bcMap_snd, specMap_id₅, Category.comp_id, t.B.snd]
    · rw [bcMap_fst]
      have := Eff.comp t.B.fst hE
      simpa using this
  have e2 := Eff.comp e1 (tau_eff toQ t.mA D.mQ t.B)
  have e3 := Eff.comp (tau_eff toQ t.mA D.mQ t.B) (D.eff ξ)
  refine Eff.uniq e2 ?_
  convert e3 using 2
  simp [hu]

variable (W : UnitarySimilitudeShimura.Coh l) (hW : UnitarySimilitudeShimura.WeilCoh W)

theorem pull_baseChange_map_eq_conj_rho {u : Fin (M + 1) → A} {ξ : Fin (M + 1) → rootsOfUnity m Qb}
    (hu : ∀ k, toQ (u k) = ((ξ k : Qbˣ) : Qb)) (α) (ho : α ≫ t.fA = t.fA)
    (hE : Eff t.mA.i₂ t.mA.i₂ (RingHom.id A) u α) (i : ℕ) :
    W.pull (UnitarySimilitudeShimura.bcMap toQ α ho) i = (t.Tq W hW i).conj (D.rho W hW i ξ) := by
  ext y
  obtain ⟨x, rfl⟩ := (t.Tq W hW i).surjective y
  have e := congrArg (fun f => W.pull f i x) (baseChange_map_comp_eq_comp_diagonal t hu α ho hE)
  simp only [hW.pull_comp] at e
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact e
end

theorem op_gr {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (t : FermatModelOver D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (W : UnitarySimilitudeShimura.Coh l) (hW : UnitarySimilitudeShimura.WeilCoh W)
    (hM : 1 ≤ M) (α) (ho : α ≫ t.fA = t.fA) (i : ℕ) :
    W.op (gr t.fA α ho) i = W.pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α ho) i := by
  have e : UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 _) (Category.id_comp t.fA) = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [bcMap_fst]; simp
    · rw [bcMap_snd]; simp
  have sp : UnitarySimilitudeShimura.SP (M - 1) (t.B.i₂ ≫ ProjSpace.π Qb M) := smoothProper_fermat (Nat.pos_of_ne_zero (NeZero.ne m)) hM
    (by simpa using (NeZero.ne m)) t.hB
  have tr1 := hW.tr_pull (t.B.i₂ ≫ ProjSpace.π Qb M) (𝟙 _) (M - 1) 1 sp ⟨inferInstance, inferInstance⟩
    (fun p _ => by
      have : Unique {x : UnitarySimilitudeShimura.Sp Qb ⟶ t.Y // x ≫ 𝟙 _ = p} :=
        ⟨⟨⟨p, Category.comp_id _⟩⟩, fun x => Subtype.ext (by simpa using x.2)⟩
      exact Nat.card_unique) i
  rw [hW.pull_id] at tr1
  have tr2 : W.tr (𝟙 t.Y) i = LinearMap.id := by simpa using tr1
  change W.tr (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 _) (Category.id_comp t.fA)) i ∘ₗ _ = _
  rw [e, tr2]
  rfl

section lef
variable (D) in
theorem fermat_lefschetz_trace_eq_count {k : Fld} [FiniteDimensional ℚ k] {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w)
    (t : FermatModelOver D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (hM : 1 ≤ M) (hl : (l : Zb) ∉ v.P) (hm : (m : Zb) ∉ v.P) {φ : G}
    (hφ : IsFrob k v.P φ) {u : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w} {ξ : Fin (M + 1) → rootsOfUnity m Qb}
    (hu : ∀ k', UnitarySimilitudeShimura.LocalizedIntegers.toQ w (u k') = ((ξ k' : Qbˣ) : Qb)) (α) (ho : α ≫ t.fA = t.fA)
    (hE : Eff t.mA.i₂ t.mA.i₂ (RingHom.id _) u α)
    (s : UnitarySimilitudeShimura.Pts t.fA v.toRes → UnitarySimilitudeShimura.Pts t.fA (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (hs : ∀ z, v.Red (s z) z) (r : ℕ) (hr : 1 ≤ r) :
    ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1) ^ i * LinearMap.trace ℚ_[l] _
      (D.rho (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) i ξ * D.galoisCohomologyAction (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) i (φ⁻¹ ^ r)) =
    ∑ᶠ z, (((gr t.fA α ho).cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : ℚ_[l]) := by
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat (Nat.pos_of_ne_zero (NeZero.ne m)) hM (m_unit v hm) t.hA
  have iso : IsIso (gr t.fA α ho).c₂ := by change IsIso (𝟙 _); infer_instance
  have key := (ellAdicLefschetzFormula_holds l k w v t.fA (M - 1) (gr t.fA α ho) s φ sp hl hφ hs iso r hr).2
  rw [← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hg : φ⁻¹ ^ r ∈ Gal k := (Gal k).pow_mem ((Gal k).inv_mem hφ.1) r
  have e2 : ∀ A B : Module.End ℚ_[l] ((EtaleCohomologyTheory.W l).H D.BaseChangeToQbar₂ i),
      (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).conj A * (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).conj B = (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).conj (A * B) :=
    fun A B => (LinearEquiv.conj_comp _ B A).symm
  rw [op_gr t _ (EtaleCohomologyTheory.weilCoh l) hM, pull_baseChange_map_eq_conj_rho t _ (EtaleCohomologyTheory.weilCoh l) hu α ho hE,
    FermatModelOver.gal_conj _ (EtaleCohomologyTheory.weilCoh l) t i _ (toQ_fix w hg), e2, LinearMap.trace_conj']
end lef
end FermatDiagonalActionJacobiCount
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatDiagonalActionJacobiCount
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m]

theorem fd_cyc' (N : ℕ) [NeZero N] : FiniteDimensional ℚ (cyc N) := inferInstance

theorem mu_lift {k : Fld} (w : HeightOneSpectrum (𝓞 k)) (hk : ∀ z : Qb, z ^ m = 1 → z ∈ k) (z : Qb) (hz : z ^ m = 1) :
    ∃ u : (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ, UnitarySimilitudeShimura.LocalizedIntegers.toQ w (u : UnitarySimilitudeShimura.LocalizedIntegers w) = z ∧ u ^ m = 1 := by
  let x : k := ⟨z, hk z hz⟩
  have hx : x ^ m = 1 := Subtype.ext hz
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (NeZero.pos m) (by rw [hx]; exact isIntegral_one)
  let y : 𝓞 k := ⟨x, hi⟩
  have hy : y ^ m = 1 := by
    apply RingOfIntegers.coe_injective
    show algebraMap (𝓞 k) k (y ^ m) = algebraMap (𝓞 k) k 1
    rw [map_pow, map_one]
    exact hx
  let u₀ : UnitarySimilitudeShimura.LocalizedIntegers w := algebraMap (𝓞 k) _ y
  have hu : u₀ ^ m = 1 := by rw [← map_pow, hy, map_one]
  refine ⟨Units.ofPowEqOne u₀ m hu (NeZero.ne m), ?_, Units.ext (by simpa using hu)⟩
  have e : UnitarySimilitudeShimura.LocalizedIntegers.toK w u₀ = x := by
    simp only [UnitarySimilitudeShimura.LocalizedIntegers.toK, u₀]
    rw [IsLocalization.lift_eq]
    rfl
  simp only [Units.val_ofPowEqOne, UnitarySimilitudeShimura.LocalizedIntegers.toQ, RingHom.comp_apply, e]
  rfl

theorem exists_integral_lift_rootOfUnity (z : Qb) (hz : z ^ m = 1) : ∃ y : Zb, (y : Qb) = z :=
  ⟨⟨z, IsIntegral.of_pow (NeZero.pos m) (by rw [hz]; exact isIntegral_one)⟩, rfl⟩

theorem jc' (k : Fld) [FiniteDimensional ℚ k] {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {X : UnitarySimilitudeShimura.SmallScheme₃}
    {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)} (ξ : Fin (M + 1) → (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ) (η : Fin (M + 1) → Zb) (α : X ⟶ X)
    (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M)
    (s : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes → UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (r : ℕ)
    (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (hE : Eff i i (RingHom.id _) (fun k => (ξ k : UnitarySimilitudeShimura.LocalizedIntegers w)) α)
    (hη : ∀ k, (η k : Qb) * UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k) = 1) (hs : ∀ z, v.Red (s z) z) (hr : 1 ≤ r) :
    (∑ᶠ z, (((gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : ℚ_[l])) *
      (((Nat.card (𝓞 k ⧸ w.asIdeal) ^ r : ℕ) : ℚ_[l]) - 1) =
    (Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
      ∀ i, x i ^ (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) = Ideal.Quotient.mk v.P (η i) * x i} : ℚ_[l]) := by
  have hp : UnitarySimilitudeShimura.IsProj (i ≫ ProjSpace.π _ M) := ⟨M, i, by have := h.1; infer_instance, rfl⟩
  obtain ⟨hf, hc⟩ := FermatPointCount.main_card v h (fun l => (ξ l : UnitarySimilitudeShimura.LocalizedIntegers w)) (fun l => UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l))
    (fun l => FermatPointCount.inv_res v (hη l)) hE hα r hr
  have e1 : ∀ z, (gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) =
      if v.Fr r (z.map α hα) z then 1 else 0 := fun z => FermatPointCount.cnt_eq v hp α hα _ z _ (hs z)
  simp only [e1]
  rw [FermatPointCount.finsum_ind (fun z => v.Fr r (z.map α hα) z), FermatPointCount.card_quot, hc, Nat.cast_mul,
    Nat.cast_sub (FermatPointCount.one_le_Q v r), Nat.cast_one]

theorem sum_van {Γ K : Type} [CommGroup Γ] [Fintype Γ] [Field K] (c t : Γ → K) (e : Γ)
    (hc : ∀ ξ, c (ξ * e) = c ξ * c e) (ht : ∀ ξ, t (ξ * e) = t ξ) (h1 : c e ≠ 1) : ∑ ξ, c ξ * t ξ = 0 := by
  have e0 : ∑ ξ, c (ξ * e) * t (ξ * e) = ∑ ξ, c ξ * t ξ := Equiv.sum_comp (Equiv.mulRight e) (fun ξ => c ξ * t ξ)
  have e1 : ∑ ξ, c ξ * t ξ = c e * ∑ ξ, c ξ * t ξ := by
    refine e0.symm.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hc, ht]
    ring
  have : (1 - c e) * ∑ ξ, c ξ * t ξ = 0 := by linear_combination e1
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm h1))

variable (j : Qb →+* Ql l)

theorem chi_e (a : Fin (M + 1) → ZMod m) {j₀ : Fin (M + 1)} (ha : a j₀ ≠ 0) {ζ : rootsOfUnity m Qb}
    (hζ : IsPrimitiveRoot ((ζ : Qbˣ) : Qb) m) : chi j a (Function.update 1 j₀ ζ) ≠ 1 := by
  have e : chi j a (Function.update 1 j₀ ζ) = j ((ζ : Qbˣ) : Qb) ^ (a j₀).val := by
    rw [chi, Finset.prod_eq_single j₀]
    · simp
    · intro b _ hb
      simp [Function.update_of_ne hb]
    · simp
  rw [e]
  have hp := hζ.map_of_injective j.injective
  exact hp.pow_ne_one_of_pos_of_lt (fun h => ha ((ZMod.val_eq_zero _).1 h)) (ZMod.val_lt _)

theorem rho_e (D : FermatVarietyData m M) {k : Fld} [FiniteDimensional ℚ k] {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w)
    (hk : ∀ z : Qb, z ^ m = 1 → z ∈ k) (hM : 2 ≤ M) (hl : (l : Zb) ∉ v.P) (hm : (m : Zb) ∉ v.P) (j₀ : Fin (M + 1))
    (ζ : rootsOfUnity m Qb) (r : ℕ) (hr : r ≠ M - 1) :
    D.rho (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) r (Function.update 1 j₀ ζ) = 1 := by
  obtain ⟨t⟩ := tw_ne D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have hζ : ((ζ : Qbˣ) : Qb) ^ m = 1 := by
    have := ζ.2
    rw [mem_rootsOfUnity] at this
    simpa using congrArg Units.val this
  obtain ⟨u, hu, hum⟩ := mu_lift w hk _ hζ
  let U : Fin (M + 1) → (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ := Function.update (fun _ => 1) j₀ u
  have hU : ∀ k, U k ^ m = 1 := fun k => by
    by_cases h : k = j₀
    · subst h; simpa [U] using hum
    · simp [U, Function.update_of_ne h]
  obtain ⟨α, -, hE⟩ := eff_aut t.hA U 1 (eval_fermat_diagonalForm_scaling (m := m) U hU)
  have ho : α ≫ t.fA = t.fA := by
    have := hE.1
    rwa [specMap_id₅, Category.comp_id] at this
  have := diagonal_aut_trivial_off_middle l k w v M m (fun _ => 1) _ t.mA.i₂ α j₀ u hM (NeZero.pos m) (m_unit v hm) (fun _ => isUnit_one)
    hl t.hA hum hE.2 ho r hr
  have h2 := pull_baseChange_map_eq_conj_rho t (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) (u := fun k => (U k : UnitarySimilitudeShimura.LocalizedIntegers w))
    (ξ := Function.update 1 j₀ ζ) (fun k => by
      by_cases h : k = j₀
      · subst h; simpa [U] using hu
      · simp [U, Function.update_of_ne h]) α ho hE r
  rw [this] at h2
  ext x
  have h3 := LinearMap.congr_fun h2 (t.Tq _ (EtaleCohomologyTheory.weilCoh l) r x)
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.id_apply] at h3
  exact ((t.Tq _ (EtaleCohomologyTheory.weilCoh l) r).injective h3).symm
end FermatDiagonalActionJacobiCount
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatDiagonalActionJacobiCount
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m] (j : Qb →+* Ql l)

theorem f_tr (D : FermatVarietyData m M) (hM : 1 ≤ M) (a : Fin (M + 1) → ZMod m) (P : Ideal Zb) (φ : G) (r : ℕ) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hm : (m : Zb) ∉ P) (hφ : IsFrob (cyc m) P φ) (hr : 1 ≤ r) (hne : ∃ i, a i ≠ 0) :
    (-1) ^ (M - 1) * ∑ ξ, chi j a ξ * algebraMap ℚ_[l] (Ql l) (LinearMap.trace ℚ_[l] _
      (D.rho (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) (M - 1) ξ * D.galoisCohomologyAction (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) (M - 1) (φ⁻¹ ^ r))) =
    (m : Ql l) ^ (M + 1) * j (DworkFamily.fermatJacobiTwistedCount m (M + 1) a P (GaloisComparison.qq (cyc m) P ^ r)) := by
  haveI : FiniteDimensional ℚ (cyc m) := fd_cyc' m
  haveI : NumberField (cyc m) := { to_finiteDimensional := inferInstance }
  obtain ⟨w, v, rfl⟩ := over_ex (cyc m) P hP
  obtain ⟨t⟩ := tw_ne D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have hk : ∀ z : Qb, z ^ m = 1 → z ∈ cyc m := fun z hz => IntermediateField.subset_adjoin _ _ hz
  have hξ : ∀ (ξ : Fin (M + 1) → rootsOfUnity m Qb) k', ((ξ k' : Qbˣ) : Qb) ^ m = 1 := fun ξ k' => by
    have := (ξ k').2
    rw [mem_rootsOfUnity] at this
    simpa using congrArg Units.val this
  choose U hU hU1 using fun ξ k' => mu_lift w hk _ (hξ ξ k')
  choose α _ hE using fun ξ => eff_aut t.hA (U ξ) 1 (eval_fermat_diagonalForm_scaling (m := m) (U ξ) (hU1 ξ))
  have ho : ∀ ξ, α ξ ≫ t.fA = t.fA := fun ξ => by
    have := (hE ξ).1
    rwa [specMap_id₅, Category.comp_id] at this
  obtain ⟨s, hs⟩ := jl (cyc m) w v M m _ t.mA.i₂ hM (NeZero.pos m) hm t.hA
  choose η hη using fun (ξ : Fin (M + 1) → rootsOfUnity m Qb) k' =>
    exists_integral_lift_rootOfUnity (m := m) (((ξ k' : Qbˣ) : Qb)⁻¹) (by rw [inv_pow, hξ, inv_one])
  have hη' : ∀ ξ k', ((η ξ k' : Zb) : Qb) * ((ξ k' : Qbˣ) : Qb) = 1 := fun ξ k' => by
    rw [hη]; exact inv_mul_cancel₀ (Units.ne_zero _)
  have hq : GaloisComparison.qq (cyc m) v.P = Nat.card (𝓞 (cyc m) ⧸ w.asIdeal) := by
    rw [GaloisComparison.qq, show v.P.under (𝓞 (cyc m)) = w.asIdeal from v.ov.symm]
  have hQ1 : 1 < GaloisComparison.qq (cyc m) v.P ^ r := Nat.one_lt_pow (by omega) (WeilDeligneTheory.one_lt_residueCard₁₃ _ _)
  have hQ0 : ((GaloisComparison.qq (cyc m) v.P ^ r : ℕ) : Ql l) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hQ1.ne'
  let T : ℕ → (Fin (M + 1) → rootsOfUnity m Qb) → Ql l := fun i ξ => algebraMap ℚ_[l] (Ql l) (LinearMap.trace ℚ_[l] _
    (D.rho (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) i ξ * D.galoisCohomologyAction (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) i (φ⁻¹ ^ r)))
  have key : ∀ ξ, ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1) ^ i * T i ξ =
      (Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
        ∀ i, x i ^ (GaloisComparison.qq (cyc m) v.P ^ r) = Ideal.Quotient.mk v.P (η ξ i) * x i} : Ql l) /
        (((GaloisComparison.qq (cyc m) v.P ^ r : ℕ) : Ql l) - 1) := fun ξ => by
    have e1 := fermat_lefschetz_trace_eq_count (l := l) D v t hM hl hm hφ (fun k' => hU ξ k') (α ξ) (ho ξ) (hE ξ) s hs r hr
    have e2 := jc' (l := l) (m := m) (cyc m) v (U ξ) (η ξ) (α ξ) (ho ξ) s r t.hA (hE ξ)
      (fun k' => by rw [hU]; exact hη' ξ k') hs hr
    rw [← e1, ← hq] at e2
    rw [eq_div_iff hQ0]
    have e3 := congrArg (algebraMap ℚ_[l] (Ql l)) e2
    simpa [T, map_sum, map_mul, map_pow, map_sub, map_natCast] using e3
  have van : ∀ i ∈ Finset.range (2 * (M - 1) + 1), i ≠ M - 1 → ∑ ξ, chi j a ξ * T i ξ = 0 := fun i hi hne' => by
    have hM2 : 2 ≤ M := by
      have := Finset.mem_range.1 hi
      omega
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨ζ₀, h₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
    let ζ : rootsOfUnity m Qb := rootsOfUnity.mkOfPowEq ζ₀ h₀.pow_eq_one
    have hζ : IsPrimitiveRoot ((ζ : Qbˣ) : Qb) m := by simpa [ζ] using h₀
    have hρ := rho_e (l := l) D v hk hM2 hl hm j₀ ζ i hne'
    refine sum_van _ _ (Function.update 1 j₀ ζ) (fun ξ => JacobiEigenspaceCharacter.chi_mul a ξ _) (fun ξ => ?_) (chi_e j a hj₀ hζ)
    simp only [T, map_mul, hρ, mul_one]
  have js' := js l j m M a v.P (GaloisComparison.qq (cyc m) v.P ^ r) η hP hm hQ1 hη'
  rw [← js']
  simp only [← key]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single (M - 1)]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [T]
    ring
  · intro i hi hne'
    have := van i hi hne'
    calc ∑ ξ, chi j a ξ * ((-1) ^ i * T i ξ) = (-1) ^ i * ∑ ξ, chi j a ξ * T i ξ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ξ _ => by ring
      _ = 0 := by rw [this, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem m_notin {P : Ideal Zb} (hP : P.IsMaximal) (hl : ¬ l ∣ m) (hlP : (l : Zb) ∈ P) : (m : Zb) ∉ P := fun hm => by
  have hc : IsCoprime (l : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (((Fact.out : l.Prime).coprime_iff_not_dvd).2 hl)
  obtain ⟨x, y, e⟩ := hc
  have e' := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e'
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ P.add_mem (P.mul_mem_left _ hlP) (P.mul_mem_left _ hm)))

def fermatCohomologyOfVariety (D : FermatVarietyData m M) (hM : 1 ≤ M) (hl : ¬ l ∣ m) : FermatCohomologyData l j m M :=
  haveI : FiniteDimensional ℚ (cyc m) := fd_cyc' m
  { V := (EtaleCohomologyTheory.W l).H D.BaseChangeToQbar₂ (M - 1)
    fin := ((EtaleCohomologyTheory.weilCoh l).fin D.fQ (M - 1) (D.smoothProper_fQ hM)).1 _
    ρ := D.rho _ (EtaleCohomologyTheory.weilCoh l) _
    gal := D.galoisCohomologyAction _ (EtaleCohomologyTheory.weilCoh l) _
    gal_ρ := fun g ξ ξ' h => D.galoisCohomologyAction_mul_rho _ _ _ g h
    cont := fun x u => D.f_cont hM (cyc m) _ x u
    unr := fun P hP hl' hm g hg => D.f_unr hM P (cyc m) hP hl' hm _ g hg
    tr := fun a P φ r hP hl' hm hφ hr hne _ => f_tr j D hM a P φ r hP hl' hm hφ hr hne
    b := (D.f_b hM).choose
    b_nondegenerate := (D.f_b hM).choose_spec.1
    b_ρ := (D.f_b hM).choose_spec.2.1
    b_gal := (D.f_b hM).choose_spec.2.2
    cris := fun P r hP hlP hr hs => D.f_cris hM P (cyc m) hP hlP (m_notin hP hl hlP) r hr hs }

def thK (pk : ∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → FermatCohomologyData l j m M) (m : ℕ) :
    (s : ℕ) → (Fin s → ZMod m) → G → (Ol l)ˣ
  | 0, _, _ => 1
  | M + 1, a, g =>
    if h : 0 < m ∧ ¬ l ∣ m ∧ 1 ≤ M then
      haveI : NeZero m := ⟨h.1.ne'⟩
      JacobiEigenspaceCharacter.thU (pk m M h.2.1 h.2.2) a g
    else 1

theorem thK_eq_thU (pk : ∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → FermatCohomologyData l j m M) {m M : ℕ} [NeZero m]
    (hl : ¬ l ∣ m) (hM : 1 ≤ M) (a : Fin (M + 1) → ZMod m) :
    thK j pk m (M + 1) a = JacobiEigenspaceCharacter.thU (pk m M hl hM) a := by
  funext g
  rw [thK, dif_pos ⟨NeZero.pos m, hl, hM⟩]

open JacobiEigenspaceCharacter in
theorem exists_jacobi_th_eq_thK (pk : ∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → FermatCohomologyData l j m M) :
    ∃ J : DworkFamily.Jac l j, ∀ m s, J.th m s = thK j pk m s := by
  refine ⟨{ th := fun m s => thK j pk m s, rep := ?_, unr := ?_, frob := ?_, cris := ?_, dual := ?_, conj := ?_ }, fun _ _ => rfl⟩
  · intro m s a hm hl hs ha hsum
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [thK_eq_thU j pk hl hM]
    exact rep_p _ ⟨hM, ha, hsum⟩
  · intro m s a P hm hl hs ha hsum hP hlP hmP
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [thK_eq_thU j pk hl hM]
    exact unr_p _ ⟨hM, ha, hsum⟩ P hP hlP hmP
  · intro m s a P φ hm hl hs ha hsum hP hlP hmP hφ
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [thK_eq_thU j pk hl hM]
    exact frob_p _ ⟨hM, ha, hsum⟩ P φ hP hlP hmP hφ
  · intro m s a P hm hl hs ha hsum hP hlP
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    simp only [thK_eq_thU j pk hl hM]
    have e : M + 1 - 2 = M - 1 := by omega
    rw [e]
    exact cris_p _ ⟨hM, ha, hsum⟩ P hP hlP
  · intro m s a hm hl hs ha hsum g hg
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    have h : Gd a := ⟨hM, ha, hsum⟩
    simp only [thK_eq_thU j pk hl hM]
    have e : M + 1 - 2 = M - 1 := by omega
    rw [e, coe_galoisEigenvalueUnit _ h hg, coe_galoisEigenvalueUnit _ h.neg hg]
    exact galoisEigenvalue_mul_neg_mul_pow_eq_one _ h hg
  · intro m s a hm hl hs ha hsum c hc g hg
    obtain ⟨M, rfl⟩ : ∃ M, s = M + 1 := ⟨s - 1, by omega⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    have hM : 1 ≤ M := by omega
    have h : Gd a := ⟨hM, ha, hsum⟩
    simp only [thK_eq_thU j pk hl hM]
    refine Units.ext (Subtype.ext ?_)
    rw [coe_galoisEigenvalueUnit _ h.neg hg, coe_galoisEigenvalueUnit _ h (conj_mem hg)]
    exact galoisEigenvalue_neg_eq_conj _ h hc hg

def pk0 (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m M : ℕ) [NeZero m] (hl : ¬ l ∣ m) (hM : 1 ≤ M) : FermatCohomologyData l j m M :=
  fermatCohomologyOfVariety j (fd_ne m M hM).some hM hl

def J0 (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) : DworkFamily.Jac l j := (exists_jacobi_th_eq_thK j (pk0 l j)).choose

theorem J0_th (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m s : ℕ) : (J0 l j).th m s = thK j (pk0 l j) m s :=
  (exists_jacobi_th_eq_thK j (pk0 l j)).choose_spec m s
end FermatDiagonalActionJacobiCount

theorem jac : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Nonempty (DworkFamily.Jac l j) :=
  fun l _ j => ⟨FermatDiagonalActionJacobiCount.J0 l j⟩
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local irreducible] EtaleCohomologyTheory.W
namespace FermatDiagonalActionJacobiCount
open DworkFibreRepresentation JacobiEigenspaceCharacter
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m] (j : Qb →+* Ql l)

theorem rank_zero (p : FermatCohomologyData l j m M) (hM : 1 ≤ M) {a : Fin (M + 1) → ZMod m} (h0 : ∃ k, a k = 0) (h1 : ∃ k, a k ≠ 0)
    (hs : ∑ k, a k = 0) : L p a = ⊥ := by
  haveI : NumberField (cyc m) := NumberField.mk
  have l0 : 0 < l := (Fact.out : l.Prime).pos
  obtain ⟨P, hP, hl, hm⟩ := exists_P l m l0 (NeZero.pos m)
  haveI := hP
  obtain ⟨φ, hφ⟩ := exists_frob (cyc m) P
  have hin : φ⁻¹ ∈ Gal (cyc m) := inv_mem hφ.1
  have S : (gb p φ⁻¹).restrict (L_stable p a hin) * (gb p φ).restrict (L_stable p a hφ.1) = 1 := by
    ext v
    show gb p φ⁻¹ (gb p φ v) = v
    rw [← Module.End.mul_apply, ← map_mul]
    simp
  obtain ⟨A, hc, hA, ht⟩ := exists_eig _ _ S
  obtain ⟨p0, f, pp, pP, fpos, qe⟩ := residueCard_eq_prime_pow (cyc m) P
  have hq1 := residueCard_cyclotomic_modEq_one hm hφ
  have e0 : A = 0 := (exp_repaired (Ql l) A 0).1 (fun r hr => by
    rw [← ht, tr_L p a P φ r hP hl hm hφ hr h1 hs]
    have := (DworkFamily.G.jg m (M + 1) a P (GaloisComparison.qq (cyc m) P ^ r) (NeZero.pos m) (by omega) hP hm
      ⟨p0, f * r, pp, pP, Nat.mul_pos fpos (by omega), by rw [qe, pow_mul]⟩
      (by simpa using hq1.pow r) hs).2 h0 h1
    simp [this]) hA (by simp)
  rw [e0] at hc
  exact Submodule.finrank_eq_zero.1 (by simpa using hc.symm)

section tr
variable {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ Qb M)} (D : FermatVarietyData m M)

theorem sig_ex (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) : ∃ (σ : X ⟶ D.BaseChangeToQbar₂) (σ' : D.BaseChangeToQbar₂ ⟶ X),
    ScalesAndPermutesCoordinates i D.mQ.i₂ (RingHom.id Qb) (fun _ => 1) 1 σ ∧ ScalesAndPermutesCoordinates D.mQ.i₂ i (RingHom.id Qb) (fun _ => 1) 1 σ' ∧
    σ ≫ σ' = 𝟙 _ ∧ σ' ≫ σ = 𝟙 _ := by
  have := h.1
  obtain ⟨σ, h1⟩ := DworkGenericSpecialisation.exists_substitution_map_perm_scaling (RingHom.id Qb) D.hQ h (fun _ => 1) 1 (fun B _ φ a e => by simpa using e)
  obtain ⟨σ', h2⟩ := DworkGenericSpecialisation.exists_substitution_map_perm_scaling (RingHom.id Qb) h D.hQ (fun _ => 1) 1 (fun B _ φ a e => by simpa using e)
  have u1 := ScalesAndPermutesCoordinates.comp h1 h2
  have u2 := ScalesAndPermutesCoordinates.comp h2 h1
  refine ⟨σ, σ', by simpa using h1, by simpa using h2, ?_, ?_⟩
  · exact ScalesAndPermutesCoordinates.uniq (by simpa using u1) ScalesAndPermutesCoordinates.id'
  · exact ScalesAndPermutesCoordinates.uniq (by simpa using u2) ScalesAndPermutesCoordinates.id'

theorem pbc {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (r : ℕ) : pb l (a ≫ b) r = pb l a r ∘ₗ pb l b r := by
  simp only [pb, (EtaleCohomologyTheory.weilCoh l).pull_comp, LinearMap.baseChange_comp]

theorem cohomologyPullback_id₃ (X : Scheme.{0}) (r : ℕ) : pb l (𝟙 X) r = LinearMap.id := by
  simp only [pb, (EtaleCohomologyTheory.weilCoh l).pull_id, LinearMap.baseChange_id]

theorem pullback_comp_apply {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (r : ℕ) (x) : pb l (a ≫ b) r x = pb l a r (pb l b r x) := by
  rw [pbc]
  rfl

variable {D}
variable {σ : X ⟶ D.BaseChangeToQbar₂} {σ' : D.BaseChangeToQbar₂ ⟶ X}

theorem substitution_eq_conj_diagonal (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (h1 : ScalesAndPermutesCoordinates i D.mQ.i₂ (RingHom.id Qb) (fun _ => 1) 1 σ)
    (h2 : ScalesAndPermutesCoordinates D.mQ.i₂ i (RingHom.id Qb) (fun _ => 1) 1 σ') (e1 : σ ≫ σ' = 𝟙 _) (e2 : σ' ≫ σ = 𝟙 _)
    (ξ : Fin (M + 1) → rootsOfUnity m Qb) :
    sm i (fun k => ((ξ k : Qbˣ) : Qb)) 1 = σ ≫ D.h ξ ≫ σ' := by
  have := h.1
  have u := ScalesAndPermutesCoordinates.comp h1 (ScalesAndPermutesCoordinates.comp (ScalesAndPermutesCoordinates.of_eff (D.eff ξ)) h2)
  have hi : IsIso (σ ≫ D.h ξ ≫ σ') := by
    haveI : IsIso σ := ⟨σ', e1, e2⟩
    haveI : IsIso σ' := ⟨σ, e2, e1⟩
    infer_instance
  exact substitutionMap_unique (by simpa using u) hi

theorem back (e1 : σ ≫ σ' = 𝟙 _) (r : ℕ) (v) : pb l σ r (pb l σ' r v) = v := by
  have := congrArg (fun f => f v) (pbc (l := l) σ σ' r)
  simp only [e1, cohomologyPullback_id₃] at this
  exact this.symm

theorem fwd (e2 : σ' ≫ σ = 𝟙 _) (r : ℕ) (x) : pb l σ' r (pb l σ r x) = x := by
  have := congrArg (fun f => f x) (pbc (l := l) σ' σ r)
  simp only [e2, cohomologyPullback_id₃] at this
  exact this.symm

theorem mem_eigenspace_iff_model (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (h1 : ScalesAndPermutesCoordinates i D.mQ.i₂ (RingHom.id Qb) (fun _ => 1) 1 σ)
    (h2 : ScalesAndPermutesCoordinates D.mQ.i₂ i (RingHom.id Qb) (fun _ => 1) 1 σ') (e1 : σ ≫ σ' = 𝟙 _) (e2 : σ' ≫ σ = 𝟙 _)
    (a : Fin (M + 1) → ZMod m) (r : ℕ) (v : V l X r) : v ∈ DiagonalEigenspace l j i a r ↔
      ∀ ξ, pb l (D.h ξ) r (pb l σ' r v) = (chi j a ξ)⁻¹ • pb l σ' r v := by
  have key : ∀ ξ : Fin (M + 1) → rootsOfUnity m Qb, pb l (sm i (fun k => ((ξ k : Qbˣ) : Qb)) 1) r v =
      pb l σ r (pb l (D.h ξ) r (pb l σ' r v)) := fun ξ => by
    rw [substitution_eq_conj_diagonal h h1 h2 e1 e2 ξ, pullback_comp_apply, pullback_comp_apply]
  constructor
  · intro hv ξ
    have := hv (fun k => ((ξ k : Qbˣ) : Qb)) (fun k => by
      have := (ξ k).2
      rw [mem_rootsOfUnity] at this
      simpa using congrArg Units.val this)
    rw [key] at this
    have e3 := congrArg (pb l σ' r) this
    rw [fwd e2, map_smul] at e3
    exact e3
  · intro hv ξ hξ
    let ξ' : Fin (M + 1) → rootsOfUnity m Qb := fun k => rootsOfUnity.mkOfPowEq (ξ k) (hξ k)
    have e := key ξ'
    have c : (fun k => ((ξ' k : Qbˣ) : Qb)) = ξ := by funext k; simp [ξ']
    rw [c, hv ξ', map_smul, back e1] at e
    rw [e]
    congr 2
end tr

section fin
variable {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ Qb M)}

theorem mk_T (D : FermatVarietyData m M) (hM : 1 ≤ M) (hl : ¬ l ∣ m) :
    ∃ T : (fermatCohomologyOfVariety j D hM hl).V ≃ₗ[ℚ_[l]] (EtaleCohomologyTheory.W l).H D.BaseChangeToQbar₂ (M - 1),
      (∀ ξ x, T ((fermatCohomologyOfVariety j D hM hl).ρ ξ x) = (EtaleCohomologyTheory.W l).pull (D.h ξ) (M - 1) (T x)) ∧
      ∀ g x, T ((fermatCohomologyOfVariety j D hM hl).gal g x) = (EtaleCohomologyTheory.W l).pull (D.gm g) (M - 1) (T x) :=
  ⟨LinearEquiv.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩

section abs
variable {j} (p : FermatCohomologyData l j m M) {H : Type} [AddCommGroup H] [Module ℚ_[l] H] (T : p.V ≃ₗ[ℚ_[l]] H)

def PadicClosureBaseChangeEquiv : BaseChangedCohomology p ≃ₗ[Ql l] (Ql l ⊗[ℚ_[l]] H) := LinearEquiv.baseChange ℚ_[l] (Ql l) p.V H T

theorem Tb_baseChange_comm (A : Module.End ℚ_[l] p.V) (A' : Module.End ℚ_[l] H) (h : ∀ x, T (A x) = A' (T x)) (y : BaseChangedCohomology p) :
    PadicClosureBaseChangeEquiv p T (A.baseChange (Ql l) y) = A'.baseChange (Ql l) (PadicClosureBaseChangeEquiv p T y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [PadicClosureBaseChangeEquiv, LinearEquiv.baseChange, h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem symm_mem_eigenspace_iff (R : (Fin (M + 1) → rootsOfUnity m Qb) → Module.End ℚ_[l] H) (hR : ∀ ξ x, T (p.ρ ξ x) = R ξ (T x))
    (a : Fin (M + 1) → ZMod m) (x : Ql l ⊗[ℚ_[l]] H) :
    (PadicClosureBaseChangeEquiv p T).symm x ∈ L p a ↔ ∀ ξ, (R ξ).baseChange (Ql l) x = (chi j a ξ)⁻¹ • x := by
  refine forall_congr' fun ξ => ?_
  rw [← (PadicClosureBaseChangeEquiv p T).injective.eq_iff, rootsOfUnityAction_eq_baseChange, Tb_baseChange_comm p T _ _ (hR ξ), map_smul]
  simp only [LinearEquiv.apply_symm_apply]
end abs

theorem exists_equiv_eigenspace_eq_map (D : FermatVarietyData m M) (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (p : FermatCohomologyData l j m M)
    (T : p.V ≃ₗ[ℚ_[l]] (EtaleCohomologyTheory.W l).H D.BaseChangeToQbar₂ (M - 1))
    (hT : ∀ ξ x, T (p.ρ ξ x) = (EtaleCohomologyTheory.W l).pull (D.h ξ) (M - 1) (T x))
    (a : Fin (M + 1) → ZMod m) : ∃ E : BaseChangedCohomology p ≃ₗ[Ql l] V l X (M - 1), DiagonalEigenspace l j i a (M - 1) = (L p a).map E.toLinearMap := by
  obtain ⟨σ, σ', h1, h2, e1, e2⟩ := sig_ex D h
  let E₀ : V l D.BaseChangeToQbar₂ (M - 1) ≃ₗ[Ql l] V l X (M - 1) :=
    LinearEquiv.ofLinearMap (pb l σ _) (pb l σ' _) (LinearMap.ext fun v => back e1 _ v)
      (LinearMap.ext fun x => fwd e2 _ x)
  refine ⟨(PadicClosureBaseChangeEquiv p T).trans E₀, ?_⟩
  ext v
  have hz : v ∈ DiagonalEigenspace l j i a (M - 1) ↔ (PadicClosureBaseChangeEquiv p T).symm (E₀.symm v) ∈ L p a :=
    (mem_eigenspace_iff_model j h h1 h2 e1 e2 a _ v).trans (symm_mem_eigenspace_iff p T _ hT a _).symm
  rw [hz]
  constructor
  · intro hv
    exact ⟨_, hv, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
end fin
end FermatDiagonalActionJacobiCount
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local irreducible] EtaleCohomologyTheory.W

open FermatDiagonalActionJacobiCount DworkFibreRepresentation JacobiEigenspaceCharacter in
theorem finrank_fermat_eigenspace_middle (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m M : ℕ) (hm : 0 < m) (hl : ¬ l ∣ m) (hM : 1 ≤ M)
    {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)) (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (a : Fin (M + 1) → ZMod m)
    (hs : ∑ k, a k = 0) (hn : ∃ k, a k ≠ 0) :
    ((∀ k, a k ≠ 0) → Module.finrank (Ql l) (DiagonalEigenspace l j i a (M - 1)) = 1) ∧
    ((∃ k, a k = 0) → DiagonalEigenspace l j i a (M - 1) = ⊥) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨D⟩ := fd_ne m M hM
  obtain ⟨T, hT, -⟩ := mk_T j D hM hl
  obtain ⟨E, e⟩ := exists_equiv_eigenspace_eq_map j D h _ T hT a
  constructor
  · intro ha
    rw [e, LinearEquiv.finrank_map_eq]
    exact rank_L _ ⟨hM, ha, hs⟩
  · intro ha
    rw [e, rank_zero j _ hM ha hn hs]
    simp

open FermatDiagonalActionJacobiCount DworkFibreRepresentation JacobiEigenspaceCharacter in
theorem fermat_eigenspace_eq_bot_of_ne_middle (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m M : ℕ) (hm : 0 < m) (hM : 1 ≤ M)
    {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)) (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (a : Fin (M + 1) → ZMod m)
    (hn : ∃ k, a k ≠ 0) (r : ℕ) (hr : r ≠ M - 1) : DiagonalEigenspace l j i a r = ⊥ := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NumberField (cyc m) := NumberField.mk
  obtain ⟨D⟩ := fd_ne m M hM
  obtain ⟨σ, σ', h1, h2, e1, e2⟩ := sig_ex D h
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have hv' := (mem_eigenspace_iff_model j h h1 h2 e1 e2 a r v).1 hv
  suffices hx : pb l σ' r v = 0 by
    rw [← back (l := l) e1 r v, hx, map_zero]
  by_cases hM2 : 2 ≤ M
  · obtain ⟨j₀, hj₀⟩ := hn
    obtain ⟨ζ₀, h₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
    let ζ : rootsOfUnity m Qb := rootsOfUnity.mkOfPowEq ζ₀ h₀.pow_eq_one
    have hζ : IsPrimitiveRoot ((ζ : Qbˣ) : Qb) m := by simpa [ζ] using h₀
    obtain ⟨P, hP, hl, hmP⟩ := exists_P l m (Fact.out : l.Prime).pos (NeZero.pos m)
    obtain ⟨w, u, rfl⟩ := over_ex (cyc m) P hP
    have hρ := rho_e (l := l) D u (fun z hz => IntermediateField.subset_adjoin _ _ hz) hM2 hl hmP j₀ ζ r hr
    have hc := chi_e j a hj₀ hζ
    have e := hv' (Function.update 1 j₀ ζ)
    have hp : pb l (D.h (Function.update 1 j₀ ζ)) r = LinearMap.id := by
      have : (EtaleCohomologyTheory.W l).pull (D.h (Function.update 1 j₀ ζ)) r = LinearMap.id := hρ
      rw [pb, this, LinearMap.baseChange_id]
    rw [hp, LinearMap.id_apply] at e
    have c0 : chi j a (Function.update 1 j₀ ζ) ≠ 0 := chi_ne a _
    by_contra hne
    have : (1 - (chi j a (Function.update 1 j₀ ζ))⁻¹) • pb l σ' r v = 0 := by
      rw [sub_smul, one_smul, ← e, sub_self]
    rcases smul_eq_zero.1 this with h3 | h3
    · exact hc (inv_eq_one.1 (sub_eq_zero.1 h3).symm)
    · exact hne h3
  · have hM1 : M = 1 := by omega
    subst hM1
    have hr0 : 2 * (1 - 1) < r := by omega
    have hss := ((EtaleCohomologyTheory.weilCoh l).fin D.fQ _ (D.smoothProper_fQ hM)).2 r hr0
    induction (pb l σ' r v) using TensorProduct.induction_on with
    | zero => rfl
    | tmul c y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]

theorem fermat_hypersurface_eigenspaces (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) : T.FermatEigenspaceRanks l j := fun m M hm hl hM _ i h a hs hn =>
  ⟨(finrank_fermat_eigenspace_middle l j m M hm hl hM i h a hs hn).1, (finrank_fermat_eigenspace_middle l j m M hm hl hM i h a hs hn).2,
    fun r hr => fermat_eigenspace_eq_bot_of_ne_middle l j m M hm hM i h a hn r hr⟩

open FermatDiagonalActionJacobiCount DworkFibreRepresentation JacobiEigenspaceCharacter in
theorem jacobi_character_on_eigenlines (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) : T.JacobiCharacterOnEigenlines l j (J0 l j) := by
  intro m M hm hl hM X i a g Γ h hs ha hg hΓ v hv
  haveI : NeZero m := ⟨hm.ne'⟩
  have := h.1
  have := (fd_ne m M hM).some.mQ.mono
  let D := (fd_ne m M hM).some
  obtain ⟨σ, σ', h1, h2, e1, e2⟩ := sig_ex D h
  have u1 := ScalesAndPermutesCoordinates.comp hΓ h1
  have u2 := ScalesAndPermutesCoordinates.comp h1 (ScalesAndPermutesCoordinates.of_eff (D.gm_eff g))
  have comm : Γ ≫ σ = σ ≫ D.gm g := ScalesAndPermutesCoordinates.uniq (by simpa using u1) (by simpa using u2)
  have hGd : Gd a := ⟨hM, ha, hs⟩
  obtain ⟨T, hT, hT2⟩ := mk_T j D hM hl
  have hx := (symm_mem_eigenspace_iff _ T _ hT a (pb l σ' _ v)).2 ((mem_eigenspace_iff_model j h h1 h2 e1 e2 a _ v).1 hv)
  have ht := galoisAction_eq_eigenvalue_smul (fermatCohomologyOfVariety j D hM hl) hGd hg hx
  have hth : ((J0 l j).th m (M + 1) a g : Ql l) = tq (fermatCohomologyOfVariety j D hM hl) a g := by
    rw [J0_th, thK_eq_thU j (pk0 l j) hl hM, coe_galoisEigenvalueUnit _ hGd hg]
    rfl
  have e3 := congrArg (PadicClosureBaseChangeEquiv _ T) ht
  rw [galoisAction_eq_baseChange, Tb_baseChange_comm _ T _ _ (hT2 g), map_smul, LinearEquiv.apply_symm_apply] at e3
  have e4 : pb l (D.gm g) (M - 1) (pb l σ' _ v) = tq (fermatCohomologyOfVariety j D hM hl) a g • pb l σ' _ v := e3
  rw [hth]
  conv_lhs => rw [← back (l := l) e1 (M - 1) v]
  rw [← pullback_comp_apply, comm, pullback_comp_apply, e4, map_smul, back e1]
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkEquationEvaluation

theorem tr_eq {l : ℕ} [Fact l.Prime] (W : UnitarySimilitudeShimura.Coh l) (hW : UnitarySimilitudeShimura.WeilCoh W) {Y Y' : Scheme.{0}} (e : Y ⟶ Y') [IsIso e]
    (a b : Y ⟶ Y) (a' b' : Y' ⟶ Y') (ha : a ≫ e = e ≫ a') (hb : b ≫ e = e ≫ b') (i : ℕ) :
    LinearMap.trace ℚ_[l] _ (W.pull a i * W.pull b i) = LinearMap.trace ℚ_[l] _ (W.pull a' i * W.pull b' i) := by
  let E : W.H Y' i ≃ₗ[ℚ_[l]] W.H Y i := LinearEquiv.ofLinear (W.pull e i) (W.pull (inv e) i)
    (by rw [← hW.pull_comp, IsIso.hom_inv_id, hW.pull_id])
    (by rw [← hW.pull_comp, IsIso.inv_hom_id, hW.pull_id])
  have cj : ∀ (p : Y ⟶ Y) (p' : Y' ⟶ Y'), p ≫ e = e ≫ p' → W.pull p i = E.conj (W.pull p' i) := fun p p' h => by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    have h2 := congrArg (fun f => W.pull f i x) h
    simp only [hW.pull_comp] at h2
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact h2
  have cm : E.conj (W.pull a' i) * E.conj (W.pull b' i) = E.conj (W.pull a' i * W.pull b' i) := by
    ext y
    simp [LinearEquiv.conj_apply, Module.End.mul_apply]
  rw [cj a a' ha, cj b b' hb, cm, LinearMap.trace_conj']

theorem op_gr {l : ℕ} [Fact l.Prime] (W : UnitarySimilitudeShimura.Coh l) (hW : UnitarySimilitudeShimura.WeilCoh W) {k : Fld} {w : HeightOneSpectrum (𝓞 k)}
    {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d : ℕ) (hf : UnitarySimilitudeShimura.SP d f) (α : X ⟶ X) (ho : α ≫ f = f) (i : ℕ) :
    W.op (gr f α ho) i = W.pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α ho) i := by
  have e : UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 _) (Category.id_comp f) = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [FermatDiagonalActionJacobiCount.bcMap_fst]; simp
    · rw [FermatDiagonalActionJacobiCount.bcMap_snd]; simp
  have tr2 := DiagonalHypersurfaceVanishing.tr_id hW _ d (EtaleCohomologyTheory.sp_pullback_snd_spm hf (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) i
  change W.tr (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 _) (Category.id_comp f)) i ∘ₗ _ = _
  rw [e, tr2]
  rfl

theorem mu_lift {m : ℕ} [NeZero m] {k : Fld} (w : HeightOneSpectrum (𝓞 k)) (hk : ∀ z : Qb, z ^ m = 1 → z ∈ k) (z : Qb)
    (hz : z ^ m = 1) : ∃ u : (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ, UnitarySimilitudeShimura.LocalizedIntegers.toQ w (u : UnitarySimilitudeShimura.LocalizedIntegers w) = z ∧ u ^ m = 1 := by
  let x : k := ⟨z, hk z hz⟩
  have hx : x ^ m = 1 := Subtype.ext hz
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (NeZero.pos m) (by rw [hx]; exact isIntegral_one)
  let y : 𝓞 k := ⟨x, hi⟩
  have hy : y ^ m = 1 := by
    apply RingOfIntegers.coe_injective (K := k)
    rw [map_pow, map_one]
    exact hx
  let u₀ : UnitarySimilitudeShimura.LocalizedIntegers w := algebraMap (𝓞 k) _ y
  have hu : u₀ ^ m = 1 := by rw [← map_pow, hy, map_one]
  refine ⟨Units.ofPowEqOne u₀ m hu (NeZero.ne m), ?_, Units.ext (by simpa using hu)⟩
  have e : UnitarySimilitudeShimura.LocalizedIntegers.toK w u₀ = x := by
    simp only [UnitarySimilitudeShimura.LocalizedIntegers.toK, u₀]
    rw [IsLocalization.lift_eq]
    rfl
  simp only [Units.val_ofPowEqOne, UnitarySimilitudeShimura.LocalizedIntegers.toQ, RingHom.comp_apply, e]
  rfl

theorem toQ_inj {k : Fld} [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) :
    Function.Injective (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  exact (algebraMap k Qb).injective.comp EllipticTateModule.Cr.toK_injective₂
end DworkEquationEvaluation

theorem dwork_lefschetz_number : T.DworkLefschetzNumber := by
  intro l _ M hM n u k c τ P cb τb φ r ξ η hfd hK0 hcyc hc ht hP hlP hNP hG hφ hr hQ hξ hτ hη
  have := hfd
  obtain ⟨w, v, X', i', c', τ', e, rfl, hc', ht', hH, -, -, -, hSP, hiso, hgal, hsm⟩ :=
    dwork_integral_model hM n u k c τ P cb τb hK0 hc ht hP hNP hG
  obtain ⟨c₀, τ₀, ec, et, hc0, -, rfl, rfl⟩ := hG
  have : NeZero (M + 1) := ⟨Nat.succ_ne_zero _⟩
  have hk : ∀ z : Qb, z ^ (M + 1) = 1 → z ∈ k := fun z hz =>
    hcyc (IntermediateField.subset_adjoin _ _ hz)
  choose ξ' h1 h2 using fun i => DworkEquationEvaluation.mu_lift w hk (ξ i) (hξ i)
  have eξ : (fun i => UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ' i : UnitarySimilitudeShimura.LocalizedIntegers w)) = ξ := funext h1
  have hτ' : τ' * ∏ i, (ξ' i : UnitarySimilitudeShimura.LocalizedIntegers w) = τ' := DworkEquationEvaluation.toQ_inj w (by
    rw [map_mul, map_prod, ht']
    simpa only [h1] using hτ)
  obtain ⟨α, a1, a2, a3⟩ := aut (UnitarySimilitudeShimura.LocalizedIntegers w) M _ X' i' ξ' 1 1 hH
    (fun B _ φ a => DworkFibreRepresentation.eval_dworkForm_substitution ξ' 1 rfl h2 hτ' B φ a)
  have hE := (DworkFibreRepresentation.isSub_iff.1 ⟨a1, a2, a3⟩).2
  have hbc := hsm ξ' α a2 hE (fun i => by rw [h1]; exact hξ i) (by simpa only [h1] using hτ)
  rw [eξ] at hbc
  have rc : v.toRes c' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P c₀ := by
    change IsLocalRing.residue _ (v.toO c') = _
    rw [DworkEquationEvaluation.toO_eq_algebraMap v (hc'.trans ec.symm)]; rfl
  have rt : v.toRes τ' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P τ₀ := by
    change IsLocalRing.residue _ (v.toO τ') = _
    rw [DworkEquationEvaluation.toO_eq_algebraMap v (ht'.trans et.symm)]; rfl
  choose s hs using DworkEquationEvaluation.exists_lift v hM hH (hc'.trans ec.symm) (ht'.trans et.symm) hc0
  have iso : IsIso (gr (i' ≫ ProjSpace.π _ M) α a2).c₂ := by change IsIso (𝟙 _); infer_instance
  have key := (ellAdicLefschetzFormula_holds l k w v (i' ≫ ProjSpace.π _ M) (M - 1) (gr _ α a2) s φ hSP hlP hφ hs iso r hr).2
  have hg : φ⁻¹ ^ r ∈ Gal k := (Gal k).pow_mem ((Gal k).inv_mem hφ.1) r
  have hq : GaloisComparison.qq k v.P = Nat.card (𝓞 k ⧸ w.asIdeal) := congrArg (fun I => Nat.card (𝓞 k ⧸ I)) v.ov.symm
  have hsum : ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : ℚ_[l]) ^ i * LinearMap.trace ℚ_[l] _
      ((EtaleCohomologyTheory.W l).pull (DworkFibreRepresentation.sm (DworkFibreRepresentation.iq hM n u c τ) ξ 1) i * (EtaleCohomologyTheory.W l).pull (DworkFibreRepresentation.gm hM n u c τ (φ⁻¹ ^ r)) i) =
      ∑ᶠ z, (((gr _ α a2).cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : ℚ_[l]) := by
    rw [← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [DworkEquationEvaluation.op_gr _ (EtaleCohomologyTheory.weilCoh l) _ (M - 1) hSP]
    exact (DworkEquationEvaluation.tr_eq _ (EtaleCohomologyTheory.weilCoh l) e _ _ _ _ hbc (hgal _ hg) i).symm
  rw [hsum, hq]
  exact DworkEquationEvaluation.point_count_dwork_form v rc rt ξ' η α a2 s r hH hE (fun i => by rw [h1]; exact hη i) hs hr
end DworkFamily.G
end
end
