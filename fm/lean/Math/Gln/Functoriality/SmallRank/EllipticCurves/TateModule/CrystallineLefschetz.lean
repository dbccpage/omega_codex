import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SpecializationData
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.DirectSums
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain CategoryTheory Limits AlgebraicGeometry UnitarySimilitudeShimura IsLocalRing
open EtaleCohomologyTheory.Van LinearMap
open scoped Classical Matrix
noncomputable section
namespace EllipticTateModule.Cr
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)}
def ov (k : Fld) [NumberField k] (P : Ideal Zb) [h : P.IsMaximal] :
    Over k ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩ := ⟨P, h, rfl⟩
lemma toK_algebraMap₄ (a : 𝓞 k) : LocalizedIntegers.toK w (algebraMap _ _ a) = a := IsLocalization.lift_eq _ _
lemma toK_injective₂ : Function.Injective (LocalizedIntegers.toK w) := (IsLocalization.lift_injective_iff _).2 fun x y =>
  ⟨fun h => congrArg _ (IsLocalization.injective _ w.asIdeal.primeCompl_le_nonZeroDivisors h),
    fun h => congrArg _ (RingOfIntegers.coe_injective h)⟩
lemma rng {x : k} {a s : 𝓞 k} (hs : s ∉ w.asIdeal) (h : x * s = a) : x ∈ (LocalizedIntegers.toK w).range := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units (LocalizedIntegers w) (⟨s, hs⟩ : w.asIdeal.primeCompl)
  refine ⟨algebraMap _ _ a * ↑u⁻¹, ?_⟩
  rw [map_mul, toK_algebraMap₄, ← h, ← toK_algebraMap₄ (w := w) s, ← hu, mul_assoc, ← map_mul]; simp
lemma rng_O (v : Over k w) {O} (hO : IsValuationRingOf O v.P) {x : k} (hx : (x : Qb) ∈ O) : x ∈ (LocalizedIntegers.toK w).range := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) x
  have b0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := k) hb
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) w.ne_bot (LocalizedIntegers w)
  rcases ValuationRing.dvd_total (algebraMap _ (LocalizedIntegers w) a) (algebraMap _ (LocalizedIntegers w) b) with ⟨c, h⟩ | ⟨c, h⟩
  · obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective w.asIdeal.primeCompl c
    have e : algebraMap _ k a / algebraMap _ k b * c = (s : 𝓞 k) := by
      have := congrArg (fun z => LocalizedIntegers.toK w (z * algebraMap _ _ (s : 𝓞 k))) h
      simp only [mul_assoc, IsLocalization.mk'_spec, map_mul, toK_algebraMap₄] at this
      field_simp; linear_combination -this
    refine rng (fun hc => s.2 ?_) e
    replace hc := v.ov.le hc
    refine v.ov.ge ((hO _).2.2 ?_)
    have := congrArg (fun z : k => O.valuation z) e
    simp only [IntermediateField.coe_mul, map_mul] at this
    exact this.symm.trans_lt ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hx)).trans_lt ((hO _).2.1 hc))
  · refine ⟨c, ?_⟩
    have := congrArg (LocalizedIntegers.toK w) h
    simp only [map_mul, toK_algebraMap₄] at this
    field_simp; linear_combination -this
lemma rng_ae (x : k) : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ w (v : Over k w), v.P = P → x ∈ (LocalizedIntegers.toK w).range := by
  obtain ⟨⟨n, hn⟩, a, h⟩ := IsLocalization.exists_integer_multiple' (Algebra.algebraMapSubmonoid (𝓞 k) (nonZeroDivisors ℤ)) x
  obtain ⟨n, n0, rfl⟩ := hn
  refine ⟨n.natAbs.primeFactors, fun P m o w v e => rng (s := n) (fun hn => ?_) h.symm⟩
  rw [v.ov, Ideal.mem_comap, map_intCast, e] at hn
  have hn : ((n.natAbs : ℕ) : Zb) ∈ P := by
    rcases Int.natAbs_eq n with e | e
    · rwa [e, Int.cast_natCast] at hn
    · rwa [e, Int.cast_neg, Int.cast_natCast, neg_mem_iff] at hn
  have n0 := Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero n0)
  rw [← Nat.prod_primeFactorsList n0, Nat.cast_list_prod] at hn
  obtain ⟨_, hp, h⟩ := m.isPrime.multiset_prod_mem_iff_exists_mem _ |>.1 (by rwa [← Multiset.prod_coe] at hn)
  obtain ⟨p, hq, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hp)
  exact o p (List.mem_toFinset.2 hq) (Nat.prime_of_mem_primeFactorsList hq) h
lemma ex_psi (R : Subring k) (h : R ≤ (LocalizedIntegers.toK w).range) : ∃ ψ : R →+* LocalizedIntegers w, (LocalizedIntegers.toK w).comp ψ = R.subtype := by
  let e := RingEquiv.ofBijective (LocalizedIntegers.toK w).rangeRestrict
    ⟨fun _ _ h => toK_injective₂ (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  exact ⟨e.symm.toRingHom.comp (Subring.inclusion h), RingHom.ext fun x =>
    congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion h x))⟩

omit [NumberField k] in
lemma good (hP : T.PointMapAdditive) (P : Ideal Zb) [P.IsMaximal] (V : WeierstrassCurve (ClosureValuationRing P)) (hV : IsUnit V.Δ)
    {W : WeierstrassCurve Qb} {C : VariableChange Qb} (hC : (C.u : Qb) ∈ k ∧ C.r ∈ k ∧ C.s ∈ k ∧ C.t ∈ k)
    (e : C • W = V.map (ClosureValuationRing.toQ P)) : GoodAt k W P (T.trF (V.map (residue _)) (normOfPlaceUnder k P)) := by
  have r : ∀ x : Tr.VS P, rs _ x.1 = residue _ x := fun x => dif_pos x.2
  have le := (Tr.VS P).valuation_le_one_iff
  have m : ∀ y, (Tr.VS P).valuation (ClosureValuationRing.toQ P y) ≤ 1 := fun y => (le _).2 ⟨y, rfl⟩
  refine ⟨Tr.VS P, C, _, fun x => ⟨⟨_, Tr.toQ_alg P x⟩, ?_⟩, hC, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, rfl⟩, ?_⟩
  · rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (ClosureValuationRing P) P, show (x : Qb) = (Tr.eqv P (algebraMap _ _ x) : Qb) from
      (Tr.toQ_alg P x).symm, ← ValuationSubring.valuation_lt_one_iff, mem_maximalIdeal, mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff (Tr.eqv P)]
  · exact (r 1).trans (map_one _)
  · exact fun x y hx hy => (r (⟨x, (le _).1 hx⟩ + ⟨y, (le _).1 hy⟩)).trans (by rw [map_add, ← r, ← r])
  · exact fun x y hx hy => (r (⟨x, (le _).1 hx⟩ * ⟨y, (le _).1 hy⟩)).trans (by rw [map_mul, ← r, ← r])
  · exact fun x hx => by
      rw [r ⟨x, (le _).1 hx⟩, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  · rw [e]; refine ⟨m _, m _, m _, m _, m _, ?_⟩
    rw [map_Δ]; exact ((Tr.VS P).valuation_eq_one_iff (Tr.eqv P V.Δ)).1 (hV.map _)
  · rw [← traceFrobenius_map_ringEquiv hP _ (ResidueField.mapEquiv (Tr.eqv P)), e]; congr 1
    ext <;> exact (r (Tr.eqv P _)).symm

variable {l : ℕ} [Fact l.Prime] {H : Coh l}
lemma count (hH : WeilCoh H) (v : Over k w) {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (hf : SP 1 f) (hl : (l : Zb) ∉ v.P) {φ : G}
    (hφ : IsFrob k v.P φ) (lift : ∀ z : Pts f v.toRes, ∃ y : Pts f v.toO, spectrumMap₂ (residue _) ≫ y.1 = z.1) :
    ∀ᶠ r in Filter.atTop, trace ℚ_[l] _ (H.gal f (LocalizedIntegers.toQ w) 0 (φ⁻¹ ^ r)) + trace ℚ_[l] _ (H.gal f (LocalizedIntegers.toQ w) 2 (φ⁻¹ ^ r)) =
      trace ℚ_[l] _ (H.gal f (LocalizedIntegers.toQ w) 1 (φ⁻¹ ^ r)) + Nat.card {z : Pts f v.toRes // v.Fr r z z} := by
  have fe : IsFiniteEtale (bcMap (LocalizedIntegers.toQ w) (𝟙 X) (Category.id_comp f)) := by rw [ShimuraTowerCohomology.bcMap_id]; exact ⟨inferInstance, inferInstance⟩
  let c : IntegralCorrespondence f := ⟨X, f, 𝟙 X, 𝟙 X, Category.id_comp f, Category.id_comp f, inferInstance, fe⟩
  choose y hy using lift
  let s : Pts f v.toRes → Pts f (LocalizedIntegers.toQ w) := fun z => ⟨spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (y z).1, by
    rw [Category.assoc, (y z).2, ← toQ_comp v, ← Spec.map_comp]; rfl⟩
  have hs : ∀ z, v.Red (s z) z := fun z => ⟨y z, rfl, hy z⟩
  have op : ∀ i, H.op c i = 1 := fun i => by
    rw [Coh.op, hH.tr_pull _ _ 1 1 (ShimuraTowerCohomology.smoothProjective_baseChange _ hf) fe fun p _ => by simp [ShimuraTowerCohomology.bcMap_id]]; simp; rfl
  have mi : ∀ y : Pts f (LocalizedIntegers.toQ w), y.map (𝟙 X) (Category.id_comp f) = y := fun y => Subtype.ext (Category.comp_id _)
  have cn : ∀ z (T : _ → Prop), c.cnt v (s z) T = if T z then 1 else 0 := fun z T => by
    simp only [IntegralCorrespondence.cnt, c, mi]
    split_ifs with h
    · exact Nat.card_eq_one_iff_exists.2 ⟨⟨s z, rfl, z, hs z, h⟩, fun y => Subtype.ext y.2.1⟩
    · refine Nat.card_eq_zero.2 (Or.inl ⟨?_⟩)
      rintro ⟨_, rfl, z', a, b⟩; exact h (ShimuraTowerCohomology.red_unique v hf.2 a (hs z) ▸ b)
  filter_upwards [hH.lefschetzWeights k w v f 1 c s φ hf hl hφ hs] with r ⟨fi, h⟩
  simp only [cn, op, one_mul, Finset.sum_range_succ, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at fi h
  rw [finsum_eq_sum_of_support_subset (s := fi.toFinset) _ (fun z => by simp), Finset.sum_congr rfl (g := fun _ => 1)
    (fun z => by simp +contextual)] at h
  rw [show Nat.card {z : Pts f v.toRes // v.Fr r z z} = _ from Nat.card_eq_card_finite_toFinset fi]
  simp at h ⊢
  rw [Finset.filter_true_of_mem (p := fun x => v.Fr r x x) (fun z hz => (fi.mem_toFinset.1 hz : v.Fr r z z))] at h
  linear_combination h
lemma tr_eq (hH : WeilCoh H) {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} {ι : R →+* k} {ψ : R →+* LocalizedIntegers w}
    (e : (LocalizedIntegers.toK w).comp ψ = ι) (i : ℕ) {g : G} (hg : g ∈ Gal k) :
    trace ℚ_[l] _ (H.gal (pullback.snd f (spectrumMap₂ ψ)) (LocalizedIntegers.toQ w) i g) =
      trace ℚ_[l] _ (H.gal (pullback.snd f (spectrumMap₂ ι)) (algebraMap k Qb) i g) := by
  have e' : spectrumMap₂ (LocalizedIntegers.toK w) ≫ spectrumMap₂ ψ = spectrumMap₂ ι := by rw [← e, ← Spec.map_comp]; rfl
  have h : IsPullback (pullback.lift (pullback.fst f (spectrumMap₂ ι)) (pullback.snd _ _ ≫ spectrumMap₂ (LocalizedIntegers.toK w))
      (by rw [Category.assoc, e', pullback.condition])) (pullback.snd f (spectrumMap₂ ι)) (pullback.snd f (spectrumMap₂ ψ)) (spectrumMap₂ (LocalizedIntegers.toK w)) :=
    IsPullback.of_right (by rw [pullback.lift_fst, e']; exact .of_hasPullback _ _) (pullback.lift_snd _ _ _)
      (.of_hasPullback _ _)
  rw [← trace_conj' _ (ShimuraTowerCohomology.pullEq hH (ShimuraTowerCohomology.isoGen h) i)]; congr 1
  rw [LinearEquiv.conj_apply, LinearEquiv.comp_toLinearMap_symm_eq]
  exact (hH.pull_comp _ _ _).symm.trans ((congrArg (H.pull · i) (ShimuraTowerCohomology.isoGen_gal h hg)).trans (hH.pull_comp _ _ _))
end EllipticTateModule.Cr
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain CategoryTheory Limits AlgebraicGeometry UnitarySimilitudeShimura IsLocalRing
open EtaleCohomologyTheory.Van LinearMap
open scoped Classical Matrix TensorProduct
noncomputable section
namespace EllipticTateModule
namespace Cr
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {X : SmallScheme₃} {l : ℕ} [Fact l.Prime] {H : Coh l}
lemma spc (φ : S →+* A) (ψ : R →+* S) : spectrumMap₂ φ ≫ spectrumMap₂ ψ = spectrumMap₂ (φ.comp ψ) := (Spec.map_comp _ _).symm
def ptE (f : X ⟶ Sp R) (ψ : R →+* S) (φ : S →+* A) : Pts (pullback.snd f (spectrumMap₂ ψ)) φ ≃ Pts f (φ.comp ψ) where
  toFun z := ⟨z.1 ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, ← Category.assoc, z.2, spc]⟩
  invFun z := ⟨pullback.lift z.1 (spectrumMap₂ φ) (z.2.trans (spc _ _).symm), pullback.lift_snd _ _ _⟩
  left_inv z := Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans z.2.symm))
  right_inv z := Subtype.ext (pullback.lift_fst _ _ _)
lemma card_fr (hP : T.PointMapAdditive) (h2 : T.N2) (v : Over k w) {f : X ⟶ Sp R} (ψ : R →+* LocalizedIntegers w) (V : WeierstrassCurve (primeResidueField v.P))
    (hV : ∀ F : primeResidueField v.P →+* primeResidueField v.P, F.comp v.toRes = v.toRes → V.map F = V) (hΔ : V.Δ ≠ 0)
    (b : Pts f (v.toRes.comp ψ) ≃ Pt V) (hb : ∀ (σ : primeResidueField v.P →+* primeResidueField v.P) (z z' : Pts f (v.toRes.comp ψ)),
      σ.comp (v.toRes.comp ψ) = v.toRes.comp ψ → (z'.1 = spectrumMap₂ σ ≫ z.1 ↔ b z' = pm _ _ σ (b z)))
    (M : Matrix (Fin 2) (Fin 2) (Ql l)) (ht : M.trace = T.trF V (normOfPlaceUnder k v.P)) (hd : M.det = normOfPlaceUnder k v.P) (r : ℕ) :
    (Nat.card {z : Pts (pullback.snd f (spectrumMap₂ ψ)) v.toRes // v.Fr (r + 1) z z} : Ql l) =
      1 - (M ^ (r + 1)).trace + M.det ^ (r + 1) := by
  have eq : normOfPlaceUnder k v.P = Nat.card (𝓞 k ⧸ w.asIdeal) := by rw [v.ov]; rfl
  have := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  letI := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  let i := Ideal.Quotient.lift w.asIdeal (v.toRes.comp (algebraMap _ _)) fun _ => UnitaryShimuraModels.AffineOrdinaryLocusAux.toRes_mem v
  obtain ⟨p, _⟩ := CharP.exists (𝓞 k ⧸ w.asIdeal)
  obtain ⟨n, hp, hq⟩ := FiniteField.card (𝓞 k ⧸ w.asIdeal) p
  have : CharP (primeResidueField v.P) p := (i.charP_iff_charP p).1 inferInstance
  have := Fact.mk hp
  have hq' : Nat.card (𝓞 k ⧸ w.asIdeal) = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card]; convert hq
  let F := iterateFrobenius (primeResidueField v.P) p n
  have hF : ∀ x, F x = x ^ normOfPlaceUnder k v.P := fun x => by rw [eq, hq']; rfl
  have hr : ∀ m x, (F ^ m) x = x ^ normOfPlaceUnder k v.P ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => intro x; rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hF, ih, ← pow_mul, ← pow_succ]
  have fx : ∀ m, (F ^ m).comp v.toRes = v.toRes := fun m =>
    IsLocalization.ringHom_ext w.asIdeal.primeCompl (RingHom.ext fun x => by
      show (F ^ m) (i (Ideal.Quotient.mk _ x)) = i (Ideal.Quotient.mk _ x)
      rw [hr, ← map_pow, eq, Nat.card_eq_fintype_card, FiniteField.pow_card_pow])
  rw [← fix_pow hP h2 hp n.2 (eq.trans hq') hF (hV _ (pow_one F ▸ fx 1)) hΔ M ht hd r]
  congr 1
  refine Nat.card_congr (((ptE f ψ _).trans b).subtypeEquiv fun z => ?_)
  rw [Equiv.trans_apply, eq_comm, ← hb _ _ _ (by rw [← RingHom.comp_assoc, fx])]
  refine ⟨fun ⟨σ, a, e⟩ => ?_, fun e => ⟨_, eq ▸ hr _, pullback.hom_ext (by rw [Category.assoc]; exact e) ?_⟩⟩
  · rw [show F ^ (r + 1) = σ from RingHom.ext fun x => by rw [hr, a, eq]]
    exact (congrArg (· ≫ pullback.fst _ _) e).trans (Category.assoc _ _ _)
  · rw [Category.assoc, z.2, spc, fx]
def rp (hH : WeilCoh H) (f : X ⟶ Sp R) {φ : R →+* Qb} (h : ∀ {g : G}, g ∈ Gal k → (g : Qb →+* Qb).comp φ = φ) (i : ℕ) :
    Gal k →* Module.End (Ql l) (Ql l ⊗[ℚ_[l]] H.H (bc f φ) i) where
  toFun g := (H.gal f φ i g).baseChange _
  map_one' := by rw [Coh.gal, OneMemClass.coe_one, ShimuraTowerCohomology.coe_one, ShimuraTowerCohomology.galMap_id, hH.pull_id, baseChange_id]; rfl
  map_mul' a b := by
    rw [Coh.gal, Subgroup.coe_mul, ShimuraTowerCohomology.coe_mul, ShimuraTowerCohomology.galMap_comp _ _ (h a.2) (h b.2), hH.pull_comp, baseChange_comp]; rfl
lemma cont (hH : WeilCoh H) {f : X ⟶ Sp k} (hf : SP 1 f) (i : ℕ) : ContinuousOn (fun g =>
    algebraMap ℚ_[l] (Ql l) (trace ℚ_[l] _ (H.gal f (algebraMap k Qb) i g))) (Gal k) := by
  have := (hH.fin _ 1 (ShimuraTowerCohomology.smoothProjective_baseChange (algebraMap k Qb) hf)).1 i
  simp only [trace_eq_matrix_trace ℚ_[l] (Module.finBasis ℚ_[l] _), Matrix.trace, Matrix.diag, toMatrix_apply]
  exact (continuous_algebraMap _ _).comp_continuousOn (continuousOn_finsetSum _ fun j _ =>
    hH.cont k f 1 i hf (Module.finBasis ℚ_[l] _ j) ((Module.finBasis ℚ_[l] _).coord j))
def tt (H : Coh l) (f : X ⟶ Sp k) (i : ℕ) (g : G) : Ql l :=
  algebraMap ℚ_[l] (Ql l) (trace ℚ_[l] _ (H.gal f (algebraMap k Qb) i g))
lemma exists_lift_point_baseChange (v : Over k w) {f : X ⟶ Sp R} (ψ : R →+* LocalizedIntegers w)
    (lift : ∀ z : Pts f ((residue (ClosureValuationRing v.P)).comp (v.toO.comp ψ)), ∃ y : Pts f (v.toO.comp ψ), spectrumMap₂ (residue _) ≫ y.1 = z.1)
    (z : Pts (pullback.snd f (spectrumMap₂ ψ)) v.toRes) : ∃ y : Pts (pullback.snd f (spectrumMap₂ ψ)) v.toO, spectrumMap₂ (residue _) ≫ y.1 = z.1 :=
  (lift (ptE f ψ _ z)).elim fun y hy => ⟨(ptE f ψ _).symm y, pullback.hom_ext
    (by rw [Category.assoc]; exact (congrArg _ (pullback.lift_fst _ _ _)).trans hy)
    (by rw [Category.assoc, ((ptE f ψ _).symm y).2, z.2, spc]; rfl)⟩
set_option maxHeartbeats 1000000 in
lemma frob_id (hH : WeilCoh H) (hP : T.PointMapAdditive) (h2 : T.N2) (hT : T.TateModuleGoodReduction) {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]}
    (hW : IsEllipticCurveOver k W) (hρ : Tate k W e ρ) (hom : IsHom (Gal k) ρ) (rep : IsRep (Gal k) (du ρ)) {R : Subring k}
    (V : WeierstrassCurve R) (hV : IsUnit V.Δ) {f : X ⟶ Sp R} (hf : SP 1 f)
    (b : ∀ (K : Type) [Field K] (φ : R →+* K), UnitarySimilitudeShimura.Pts f φ ≃ Pt (V.map φ))
    (hb : ∀ (K : Type) [Field K] (φ : R →+* K) (σ : K →+* K) (z z' : UnitarySimilitudeShimura.Pts f φ), σ.comp φ = φ →
        (z'.1 = UnitarySimilitudeShimura.spectrumMap₂ σ ≫ z.1 ↔ b K φ z' = pm _ _ σ (b K φ z)))
    (lift : ∀ (P : Ideal Zb) [P.IsMaximal] (φ : R →+* UnitarySimilitudeShimura.ClosureValuationRing P) (z : UnitarySimilitudeShimura.Pts f ((IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P)).comp φ)),
      ∃ y : UnitarySimilitudeShimura.Pts f φ, UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P)) ≫ y.1 = z.1)
    {C : VariableChange Qb} (hC : (C.u : Qb) ∈ k ∧ C.r ∈ k ∧ C.s ∈ k ∧ C.t ∈ k)
    (e₁ : C • W = V.map ((algebraMap k Qb).comp R.subtype)) {P : Ideal Zb} [P.IsMaximal] (hl : (l : Zb) ∉ P)
    (hR : ∀ x ∈ R, x ∈ (LocalizedIntegers.toK (w := ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩)).range) {φ : G}
    (hφ : IsFrob k P φ) : let t := tt H (pullback.snd f (spectrumMap₂ R.subtype))
    t 0 φ⁻¹ + t 2 φ⁻¹ + (AutomorphyLiftingStatement.gen (du ρ) φ⁻¹).val.trace = t 1 φ⁻¹ + 1 + (AutomorphyLiftingStatement.gen (du ρ) φ⁻¹).val.det := by
  intro t
  have hg : IsHom (Gal k) (AutomorphyLiftingStatement.gen (du ρ)) := UnitarySimilitudeShimura.Cr.genHom rep.1
  let μ : Gal k →* Module.End (Ql l) (Fin 2 → Ql l) := Matrix.toLinAlgEquiv'.toMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg)
  have tμ : ∀ g : Gal k, trace _ _ (μ g) = (AutomorphyLiftingStatement.gen (du ρ) g).val.trace := fun g => Matrix.trace_toLin'_eq _
  let v := ov k P
  obtain ⟨ψ, eψ⟩ := ex_psi R fun x hx => hR x hx
  have fin := (hH.fin _ 1 (ShimuraTowerCohomology.smoothProjective_baseChange (LocalizedIntegers.toQ _) (ShimuraTowerCohomology.smoothProjective_baseChange ψ hf))).1
  have tr : ∀ i (g : Gal k), trace _ _ (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ i g) =
      algebraMap ℚ_[l] (Ql l) (trace ℚ_[l] _ (H.gal (pullback.snd f (spectrumMap₂ R.subtype)) (algebraMap k Qb) i g)) :=
    fun i g => by have := fin i; exact (trace_baseChange _ _).trans (congrArg _ (tr_eq hH eψ i g.2))
  obtain ⟨a1, a2, -⟩ := (hT l k W e ρ P _ hW hρ v.max (good hP v.P (V.map (v.toO.comp ψ)) (by rw [map_Δ]; exact hV.map _)
    hC (by rw [e₁, map_map, ← RingHom.comp_assoc, toQ_comp v, LocalizedIntegers.toQ, RingHom.comp_assoc, eψ])) hl).2 φ hφ
  have hM : (AutomorphyLiftingStatement.gen (du ρ) φ⁻¹).val = (ρ φ).valᵀ.map ((algebraMap (Ol l) (Ql l)).comp (zO l)) := by
    rw [show ρ φ = (ρ φ⁻¹)⁻¹ from eq_inv_of_mul_eq_one_left (by
      rw [← hom _ hφ.1 _ (inv_mem hφ.1), mul_inv_cancel, hom.one])]; rfl
  have cd := card_fr hP h2 v ψ (V.map (v.toRes.comp ψ)) (fun F e => by rw [map_map, ← RingHom.comp_assoc, e])
    (by rw [map_Δ]; exact (hV.map _).ne_zero) (b _ _) (hb _ _) (AutomorphyLiftingStatement.gen (du ρ) φ⁻¹).val
    (by rw [hM, ← AddMonoidHom.map_trace, Matrix.trace_transpose, a1, map_intCast]; rfl)
    (by rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose, a2, map_natCast]; rfl)
  let g : Gal k := ⟨φ⁻¹, inv_mem hφ.1⟩
  have := tr_one (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 1 g) (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 0 g) (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 2 g) (μ g)
    (AutomorphyLiftingStatement.gen (du ρ) φ⁻¹).det_ne_zero (by
    filter_upwards [count hH v (ShimuraTowerCohomology.smoothProjective_baseChange ψ hf) hl hφ (exists_lift_point_baseChange v ψ (lift P _)), Filter.eventually_ge_atTop 1] with r h hr
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have T := fun i => tr_eq (f := f) hH eψ i (g := φ⁻¹ ^ (r + 1)) (pow_mem (inv_mem hφ.1) _)
    rw [T 0, T 1, T 2] at h
    have h := congrArg (algebraMap ℚ_[l] (Ql l)) h
    simp only [map_add, map_natCast, cd] at h
    have u : (AutomorphyLiftingStatement.gen (du ρ) (g ^ (r + 1) :)).val = (AutomorphyLiftingStatement.gen (du ρ) φ⁻¹).val ^ (r + 1) := map_pow (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg) g _
    simp only [← map_pow, tr, tμ, u]
    simp only [t, tt, SubgroupClass.coe_pow, g]; linear_combination h)
  simp only [tr, tμ] at this
  exact this
end Cr
open Cr in
theorem crys (hc : UnitarySimilitudeShimura.HasCoh) (hCh : CharactersWithLocalConditions.Chebotarev) (hS : T.WeierstrassProjectiveModel) (hP : T.PointMapAdditive) (hX : T.TateModuleExistence) (_hB : T.GoodReductionBasics)
    (hT : T.TateModuleGoodReduction) (_hD : T.TateDeterminantCyclotomic) (h2 : T.N2) : T.GoodReductionCrystalline := by
  intro l _ k W e ρ P a hW hρ hI hm ⟨O, C, W', hO, hC, hG, _⟩ hl
  have fd := hW.fd
  have := nf k
  obtain ⟨H, hH, hCr⟩ := hc l
  obtain ⟨hom, rep, -⟩ := ((hX k W hW).2.2.2.2 l).2 e ρ hρ
  obtain ⟨W₁, e₁⟩ : ∃ W₁ : WeierstrassCurve k, C • W = W₁.map (algebraMap k Qb) :=
    ⟨(⟨Units.mk0 ⟨_, hC.1⟩ fun h => C.u.ne_zero (congrArg Subtype.val h), ⟨_, hC.2.1⟩, ⟨_, hC.2.2.1⟩, ⟨_, hC.2.2.2⟩⟩ :
      VariableChange k) • ⟨⟨_, hW.a₁⟩, ⟨_, hW.a₂⟩, ⟨_, hW.a₃⟩, ⟨_, hW.a₄⟩, ⟨_, hW.a₆⟩⟩, by
      rw [← map_variableChange]; congr 1; ext <;> rfl⟩
  obtain ⟨i1, i2, i3, i4, i6, iΔ⟩ := e₁ ▸ hG.int
  rw [map_Δ] at iΔ
  have Δ0 : W₁.Δ ≠ 0 := fun h => by simp [h] at iΔ
  let R := Subring.closure {W₁.a₁, W₁.a₂, W₁.a₃, W₁.a₄, W₁.a₆, W₁.Δ⁻¹}
  have m := @Subring.subset_closure _ _ {W₁.a₁, W₁.a₂, W₁.a₃, W₁.a₄, W₁.a₆, W₁.Δ⁻¹}
  let V : WeierstrassCurve R := ⟨⟨W₁.a₁, m (by simp)⟩, ⟨W₁.a₂, m (by simp)⟩, ⟨W₁.a₃, m (by simp)⟩,
    ⟨W₁.a₄, m (by simp)⟩, ⟨W₁.a₆, m (by simp)⟩⟩
  have hV : IsUnit V.Δ := .of_mul_eq_one ⟨W₁.Δ⁻¹, m (by simp)⟩
    (Subtype.ext (((V.map_Δ R.subtype).symm ▸ mul_inv_cancel₀ Δ0 : R.subtype V.Δ * _ = 1)))
  obtain ⟨X, f, hf, b, hb, lift⟩ := hS R V hV
  have hg : IsHom (Gal k) (gen (du ρ)) := UnitarySimilitudeShimura.Cr.genHom rep.1
  let μ : Gal k →* Module.End (Ql l) (Fin 2 → Ql l) := Matrix.toLinAlgEquiv'.toMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg)
  have tμ : ∀ g : Gal k, trace _ _ (μ g) = (gen (du ρ) g).val.trace := fun g => Matrix.trace_toLin'_eq _
  let t := tt H (pullback.snd f (spectrumMap₂ R.subtype))
  have fin := fun {w : HeightOneSpectrum (𝓞 k)} (ψ : R →+* LocalizedIntegers w) =>
    (hH.fin _ 1 (ShimuraTowerCohomology.smoothProjective_baseChange (LocalizedIntegers.toQ w) (ShimuraTowerCohomology.smoothProjective_baseChange ψ hf))).1
  have tr : ∀ {w : HeightOneSpectrum (𝓞 k)} {ψ : R →+* LocalizedIntegers w}, (LocalizedIntegers.toK w).comp ψ = R.subtype → ∀ i (g : Gal k),
      trace _ _ (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ i g) = t i g := fun {_ ψ} e i g => by
    have := fin ψ i
    exact (trace_baseChange _ _).trans (congrArg _ (tr_eq hH e i g.2))
  have key : ∀ g ∈ Gal k, t 0 g + t 2 g + (gen (du ρ) g).val.trace = t 1 g + 1 + (gen (du ρ) g).val.det := fun g hg' => by
    have c := fun i => cont hH (ShimuraTowerCohomology.smoothProjective_baseChange R.subtype hf) i
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob hCh fd (((c 0).add (c 2)).add (continuous_id.matrix_trace.comp_continuousOn rep.2))
      (((c 1).add continuousOn_const).add (continuous_id.matrix_det.comp_continuousOn rep.2))
      (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_l (l := l)) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₁) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₂)
        (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₃) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₄) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₆) (rng_ae W₁.Δ⁻¹)))))))
        fun P _ ⟨hl, j1, j2, j3, j4, j6, jΔ⟩ φ hφ => ?_) hg'
    exact frob_id hH hP h2 hT hW hρ hom rep V hV hf b hb lift hC (e₁.trans (by rw [← map_map]; rfl)) hl
      (Subring.closure_le.2 (by simp only [Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨j1 _ (ov k P) rfl,
        j2 _ (ov k P) rfl, j3 _ (ov k P) rfl, j4 _ (ov k P) rfl, j6 _ (ov k P) rfl, jΔ _ (ov k P) rfl⟩)) hφ
  let v := ov k P
  have le := O.valuation_le_one_iff
  obtain ⟨ψ, eψ⟩ := ex_psi R (Subring.closure_le.2 (by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨rng_O v hO ((le _).1 i1), rng_O v hO ((le _).1 i2), rng_O v hO ((le _).1 i3), rng_O v hO ((le _).1 i4),
      rng_O v hO ((le _).1 i6), rng_O v hO ((le _).1 (by rw [IntermediateField.coe_inv, map_inv₀]; exact (inv_eq_one.2 iΔ).le))⟩))
  have := fin ψ
  let L := fun {B : Type} [Ring B] [Algebra (Ql l) B] (x : Gal k →* B) => MonoidAlgebra.lift (Ql l) B (Gal k) x
  obtain ⟨S, π, hπ, h⟩ := core (L (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 1)) (L (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 0))
    (L (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 2)) (μ := L μ) (L 1) (L (Matrix.detMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg)))
    (fun U hU => hI U fun g hg' x hx => by simpa [L, μ, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH] using hU (.of _ _ ⟨g, hg'⟩) x hx) (by simp) fun x => by
      induction x using MonoidAlgebra.induction_on with
      | of g => simp only [L, MonoidAlgebra.lift_of, tr eψ, tμ, MonoidHom.one_apply, MonoidHom.comp_apply,
        Matrix.coe_detMonoidHom]; exact key _ g.2
      | add x y a b => simp only [map_add]; linear_combination a + b
      | smul c x a => simp only [map_smul, smul_eq_mul]; linear_combination c * a
  have := hCr k _ v _ 1 1 2 (du ρ) (ShimuraTowerCohomology.smoothProjective_baseChange ψ hf) hl ⟨fun a ha b hb => rep.1 a ha.2 b hb.2, rep.2.mono fun _ h => h.2⟩
    ⟨S, π, hπ, fun g hg x => by simpa [L, μ, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, rp] using h (.of _ _ ⟨g, hg.2⟩) x⟩
  exact ⟨this, this.1, this.2.imp fun M h => ⟨h.1, fun j _ => h.2 j⟩⟩
end EllipticTateModule
end
end
