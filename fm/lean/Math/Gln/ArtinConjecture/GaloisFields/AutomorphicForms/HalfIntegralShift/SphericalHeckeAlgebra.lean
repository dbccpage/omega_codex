import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.GeneralizedEigenspaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.SphericalUniqueness
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.LeviDoubleCosets
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank} {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin L.N) L.K) M)
  {U : Subgroup (FiniteAdelicGL₁₂ L)} {Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S : Set (RamanujanSelberg.Pl L.K)}
  {w : RamanujanSelberg.Pl L.K}

theorem inducedCohomologyMap_add (a b : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U σ) (i : ℕ) : InducedCohomologyMap (a + b) i = InducedCohomologyMap a i + InducedCohomologyMap b i := by
  have h1 : (groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map (a + b) =
      (groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map a +
        (groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map b := Functor.map_add _
  change (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map (a + b)) i).hom =
    (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map a) i).hom +
    (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map b) i).hom
  rw [h1, HomologicalComplex.homologyMap_add]
  rfl

theorem inducedCohomologyMap_zero (i : ℕ) : InducedCohomologyMap (0 : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U σ) i = 0 := by
  have := inducedCohomologyMap_add σ (0 : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U σ) 0 i
  simpa using this

theorem inducedCohomologyMap_sum {ι : Type} (s : Finset ι) (a : ι → (LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U σ)) (i : ℕ) :
    InducedCohomologyMap (∑ x ∈ s, a x) i = ∑ x ∈ s, InducedCohomologyMap (a x) i := by
  induction s using Finset.induction_on with
  | empty => simpa using inducedCohomologyMap_zero σ i
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, inducedCohomologyMap_add, ih]

theorem levelFunctionRep_hom_sum_apply {ι : Type} (s : Finset ι) (a : ι → (LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U σ)) (f : LevelFunctions₂ L (R := ℂ) (M := M) U) (g : FiniteAdelicGL₁₂ L) :
    ((∑ x ∈ s, a x).hom f).1 g = ∑ x ∈ s, ((a x).hom f).1 g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl

abbrev K₀ (L : NumberFieldOddRank) (w : RamanujanSelberg.Pl L.K) : Subgroup (GL' L w) := SymplecticTransfer.IntegralGLSubgroup w (Fin L.N)

variable (hL : Lev L U Uw S) (hw : Uw w = K₀ L w)

include hL hw in
theorem loc_K {k : GL' L w} (hk : k ∈ K₀ L w) : loc w k ∈ U := loc_mem hL.1 (hw ▸ hk)

include hw in
theorem orbit_J (g : GL' L w) {J : Finset (GL' L w)} (hJ : DefiniteUnitaryGroup.IsReps (K₀ L w) g J) :
    (orbit_fin hL (loc w g)).toFinset = J.image (fun x => ((loc w x : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U)) ∧
      Set.InjOn (fun x => ((loc w x : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U)) J := by
  have mem : ∀ x : FiniteAdelicGL₁₂ L, x ∈ U → at' w x ∈ K₀ L w := fun x hx => hw ▸ (mem_U hL.1 x).1 hx w
  refine ⟨Finset.ext fun c => ?_, fun a ha b hb e => ?_⟩
  · rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨j, ⟨hj, hj2⟩, -⟩ := hJ.2 (at' w u.1) (mem _ u.2) 1 (one_mem _)
      refine ⟨j, hj, ?_⟩
      show _ = ((u.1 * loc w g : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U)
      rw [QuotientGroup.eq, mem_U hL.1]
      intro v
      by_cases hv : v = w
      · subst hv
        rw [map_mul, map_inv, map_mul, at_loc, at_loc, hw]
        simpa using hj2
      · rw [map_mul, map_inv, map_mul, at_loc_ne hv, at_loc_ne hv, mul_one, inv_one, one_mul]
        exact (mem_U hL.1 u.1).1 u.2 v
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hJ.1 j hj
      refine ⟨⟨loc w a, loc_K hL hw ha⟩, ?_⟩
      show ((loc w a * loc w g : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) = _
      rw [map_mul, map_mul, QuotientGroup.mk_mul_of_mem _ (loc_K hL hw hb)]
  · rw [QuotientGroup.eq, ← map_inv, ← map_mul] at e
    have h := mem _ e
    rw [at_loc] at h
    obtain ⟨u, hu, v, hv, e'⟩ := hJ.1 b hb
    obtain ⟨j, hj, huniq⟩ := hJ.2 u hu v hv
    rw [huniq a ⟨ha, e' ▸ h⟩, huniq b ⟨hb, by rw [← e', inv_mul_cancel]; exact one_mem _⟩]

include hw in
theorem heckeOperator_apply_of_isReps (g : GL' L w) {J : Finset (GL' L w)} (hJ : DefiniteUnitaryGroup.IsReps (K₀ L w) g J) (f : LevelFunctions₂ L (R := ℂ) (M := M) U) (y : FiniteAdelicGL₁₂ L) :
    ((hop σ hL (loc w g)).hom f).1 y = ∑ x ∈ J, f.1 (y * loc w x) := by
  show ∑ c ∈ (orbit_fin hL (loc w g)).toFinset, f.1 (y * c.out) = _
  rw [(orbit_J hL hw g hJ).1, Finset.sum_image (orbit_J hL hw g hJ).2]
  exact Finset.sum_congr rfl fun x _ => levelFunction_apply_out f y _

include hw in
theorem card_J (g : GL' L w) {J : Finset (GL' L w)} (hJ : DefiniteUnitaryGroup.IsReps (K₀ L w) g J) :
    (orbit_fin hL (loc w g)).toFinset.card = J.card := by
  rw [(orbit_J hL hw g hJ).1, Finset.card_image_of_injOn (orbit_J hL hw g hJ).2]

def ah (g : GL' L w) : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U σ :=
  ((orbit_fin hL (loc w g)).toFinset.card : ℂ)⁻¹ • hop σ hL (loc w g)

include hw in
theorem ah_apply_average (g : GL' L w) (f : LevelFunctions₂ L (R := ℂ) (M := M) U) (y : FiniteAdelicGL₁₂ L) (φ : M →ₗ[ℂ] ℂ) :
    φ (((ah σ hL g).hom f).1 y) = ArtinGaloisProofs.a12_satake.avg (fun z => φ (f.1 (y * loc w z))) g := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (v := w) (n := L.N) g
  show φ (((orbit_fin hL (loc w g)).toFinset.card : ℂ)⁻¹ • ((hop σ hL (loc w g)).hom f).1 y) = _
  rw [heckeOperator_apply_of_isReps σ hL hw g hJ, card_J hL hw g hJ, map_smul, map_sum,
    ArtinGaloisProofs.a12_satake.fib' (Φ := fun z => φ (f.1 (y * loc w z))) (fun a k hk => by
      simp only [map_mul, ← mul_assoc]
      rw [f.2 _ (loc_K hL hw hk)]) hJ, smul_eq_mul, inv_mul_cancel_left₀]
  exact_mod_cast ArtinGaloisProofs.a12_satake.card_ne hJ

include hw in
theorem heckeOperator_comp_ah_eq_sum (g t : GL' L w) {J : Finset (GL' L w)} (hJ : DefiniteUnitaryGroup.IsReps (K₀ L w) t J) :
    hop σ hL (loc w t) ≫ ah σ hL g = ∑ h ∈ J, ah σ hL (g * h) := levelFunctionRep_hom_ext fun f y => by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (fun φ => ?_) |> sub_eq_zero.1
  rw [map_sub, sub_eq_zero, levelFunctionRep_hom_sum_apply, map_sum]
  show φ (((ah σ hL g).hom ((hop σ hL (loc w t)).hom f)).1 y) = _
  have hR : ArtinGaloisProofs.a12_satake.IsRightIntegralInvariant₃ (fun z : GL' L w => φ (f.1 (y * loc w z))) := fun a k hk => by
    simp only [map_mul, ← mul_assoc]
    rw [f.2 _ (loc_K hL hw hk)]
  rw [ah_apply_average σ hL hw, Finset.sum_congr rfl fun h _ => ah_apply_average σ hL hw (g * h) f y φ,
    ArtinGaloisProofs.a12_satake.avg_sum hR]
  congr 1
  funext z
  rw [heckeOperator_apply_of_isReps σ hL hw t hJ, map_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [map_mul, mul_assoc]

theorem reps_one : DefiniteUnitaryGroup.IsReps (K₀ L w) (1 : GL' L w) {1} := by
  refine ⟨fun j hj => ⟨1, one_mem _, 1, one_mem _, by simpa using hj⟩, fun u hu v hv => ⟨1, ⟨by simp, ?_⟩, fun j hj => by simpa using hj.1⟩⟩
  simpa using mul_mem hu hv

include hw in
theorem ah_doubleCoset (g : GL' L w) {a b : GL' L w} (ha : a ∈ K₀ L w) (hb : b ∈ K₀ L w) :
    ah σ hL (a * g * b) = ah σ hL g := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (v := w) (n := L.N) g
  have hJ' := ArtinGaloisProofs.a12_satake.reps_congr ha hb rfl hJ
  refine levelFunctionRep_hom_ext fun f y => ?_
  show ((orbit_fin hL (loc w (a * g * b))).toFinset.card : ℂ)⁻¹ • ((hop σ hL (loc w (a * g * b))).hom f).1 y =
    ((orbit_fin hL (loc w g)).toFinset.card : ℂ)⁻¹ • ((hop σ hL (loc w g)).hom f).1 y
  rw [card_J hL hw g hJ, card_J hL hw _ hJ', heckeOperator_apply_of_isReps σ hL hw g hJ, heckeOperator_apply_of_isReps σ hL hw _ hJ']

include hw in
theorem localHeckeOperator_one : ah σ hL (1 : GL' L w) = 𝟙 _ := levelFunctionRep_hom_ext fun f y => by
  show ((orbit_fin hL (loc w (1 : GL' L w))).toFinset.card : ℂ)⁻¹ • ((hop σ hL (loc w (1 : GL' L w))).hom f).1 y = f.1 y
  rw [card_J hL hw _ reps_one, heckeOperator_apply_of_isReps σ hL hw _ reps_one]
  simp

include hw in
theorem local_heckeOperators_commute (g h : GL' L w) :
    hop σ hL (loc w g) ≫ hop σ hL (loc w h) = hop σ hL (loc w h) ≫ hop σ hL (loc w g) := levelFunctionRep_hom_ext fun f y => by
  let x : LocalCorrespondence.LF := LocalCorrespondence.lf w
  let e : ∀ a : GL' L w, ArtinGaloisProofs.JacquetOperatorsCommute.Lev x L.N 0 := fun a => ⟨a, ArtinGaloisProofs.JacquetOperatorsCommute.lev_all (x := x) (n := L.N) (fun h => Nat.lt_irrefl 0 h.1) a⟩
  let τ : ArtinGaloisProofs.JacquetOperatorsCommute.Lev x L.N 0 →* Module.End ℂ (FiniteAdelicGL₁₂ L → M) :=
    { toFun := fun a => LinearMap.funLeft ℂ M (fun z => z * loc w a.1)
      map_one' := LinearMap.ext fun φ => funext fun z => by
        show φ (z * loc w 1) = φ z
        rw [map_one, mul_one]
      map_mul' := fun a b => LinearMap.ext fun φ => funext fun z => by
        show φ (z * loc w (a.1 * b.1)) = φ (z * loc w a.1 * loc w b.1)
        rw [map_mul, mul_assoc] }
  have hK : ∀ a : ArtinGaloisProofs.JacquetOperatorsCommute.Lev x L.N 0, a ∈ ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x L.N 0 ↔ a.1 ∈ K₀ L w := fun a => by
    rw [Subgroup.mem_subgroupOf, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  have key : ∀ (a : GL' L w) (F : LevelFunctions₂ L (R := ℂ) (M := M) U),
      ArtinGaloisProofs.JacquetOperatorsCommute.op τ (ArtinGaloisProofs.JacquetOperatorsCommute.hfn (e a)) F.1 = ((hop σ hL (loc w a)).hom F).1 := fun a F => by
    obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (v := w) (n := L.N) a
    funext z
    rw [ArtinGaloisProofs.JacquetOperatorsCommute.op_apply, heckeOperator_apply_of_isReps σ hL hw a hJ]
    let q : GL' L w → ArtinGaloisProofs.JacquetOperatorsCommute.Lev x L.N 0 ⧸ ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x L.N 0 := fun j => (e j : _ ⧸ ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x L.N 0)
    have qi : Set.InjOn q J := fun i hi j hj h => by
      obtain ⟨u, hu, v, hv, e'⟩ := hJ.1 j hj
      obtain ⟨k, hk, huniq⟩ := hJ.2 u hu v hv
      have h' := (hK _).1 (QuotientGroup.eq.1 h)
      rw [huniq i ⟨hi, e' ▸ h'⟩, huniq j ⟨hj, by rw [← e', inv_mul_cancel]; exact one_mem _⟩]
    rw [finsum_eq_sum_of_support_subset (s := J.image q) _ ?_, Finset.sum_image qi, Finset.sum_apply]
    · refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x L.N 0) (e j)
      obtain ⟨u, hu, v, hv, e'⟩ := hJ.1 j hj
      rw [if_pos ⟨e u, (hK _).2 hu, e v * k.1, mul_mem ((hK _).2 hv) k.2, by
        rw [show (q j).out = e j * k.1 from hk]
        apply Subtype.ext
        show j * k.1.1 = u * a * (v * k.1.1)
        rw [e', mul_assoc (u * a) v]⟩, one_smul]
      show F.1 (z * loc w (q j).out.1) = _
      rw [show (q j).out = e j * k.1 from hk]
      show F.1 (z * loc w (j * k.1.1)) = _
      rw [map_mul, ← mul_assoc]
      exact F.2 _ (loc_K hL hw ((hK _).1 k.2)) _
    · intro δ hδ
      have hδ' : δ.out ∈ ArtinGaloisProofs.JacquetOperatorsCommute.LeviDoubleCoset (e a) := by
        by_contra h
        exact hδ (by simp [if_neg h])
      obtain ⟨u, hu, v, hv, e'⟩ := hδ'
      obtain ⟨j, ⟨hj, hj2⟩, -⟩ := hJ.2 u.1 ((hK _).1 hu) v.1 ((hK _).1 hv)
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, hj, ?_⟩)
      rw [← QuotientGroup.out_eq' δ]
      refine QuotientGroup.eq.2 ((hK _).2 ?_)
      rw [e']
      exact hj2
  have h1 := ArtinGaloisProofs.JacquetOperatorsCommute.op_comm (τ := τ) (ArtinGaloisProofs.JacquetOperatorsCommute.hfn (e g)) (ArtinGaloisProofs.JacquetOperatorsCommute.hfn (e h))
    (ArtinGaloisProofs.JacquetOperatorsCommute.gelfand (ArtinGaloisProofs.JacquetOperatorsCommute.hfn (e g)) (ArtinGaloisProofs.JacquetOperatorsCommute.hfn (e h))) (y := f.1)
    (fun k hk => funext fun z => f.2 _ (loc_K hL hw ((hK k).1 hk)) z)
  rw [key, key, key, key] at h1
  exact (congrFun h1 y).symm

end ArtinGaloisProofs.HalfIntegralShiftReduction
