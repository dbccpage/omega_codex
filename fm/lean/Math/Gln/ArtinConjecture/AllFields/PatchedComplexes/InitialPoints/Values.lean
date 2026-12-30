import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.TopDegree
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Measure
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
variable {e : ℕ → Bool} {𝔰 : Ideal (S.𝔸 O (n + 1))} {z : List (S.LevelClassGroup → S.𝔸 O (n + 1))} {x : Pt O Γ R} {δ : S.Tor (n + 1) →ₜ* Γ}
  {Γ' : Type} [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ']

structure IsEisensteinNeighbourhoodPoint (𝔰 : Ideal (S.𝔸 O N)) (y : Pt O (S.Tor N) R) : Prop where
  nil : ∃ k : ℕ, S.eis O N ^ k ≤ RingHom.ker y
  unit : ∀ a ∉ 𝔰, IsUnit (y a)

section
variable {y : Pt O (S.Tor (n + 1)) R}
theorem IsEisensteinNeighbourhoodPoint.over (h : IsEisensteinNeighbourhoodPoint 𝔰 y) : S.Over 𝔰 y := ⟨complete_of_nilpotent (nil_iff.2 h.1), h.2⟩
theorem IsEisensteinNeighbourhoodPoint.map (h : IsEisensteinNeighbourhoodPoint 𝔰 y) (g : R →+* R') : IsEisensteinNeighbourhoodPoint 𝔰 (y.map g) :=
  ⟨h.1.imp fun _ k _ m => (congrArg g (k m)).trans g.map_zero, fun a k => (h.2 a k).map g⟩
theorem IsEisensteinNeighbourhoodPoint.of_le [IsLocalRing R] (h : S.Nil y) (le : y.centre ≤ 𝔰) : IsEisensteinNeighbourhoodPoint 𝔰 y := ⟨h.2, fun _ k => not_not.1 fun m => k (le m)⟩
end

def pw (φ : Γ →ₜ* Γ') (z : List (S.LevelClassGroup → Iwasawa O Γ)) : List (S.LevelClassGroup → Iwasawa O Γ') := z.map (push O φ ∘ ·)

theorem pushWord_pushWord (φ : Γ →ₜ* Γ') : pw φ (pw δ z) = pw (φ.comp δ) z := by simp only [pw, List.map_map, Function.comp_def, push_push]
theorem pushWord_id (z : List (S.LevelClassGroup → Iwasawa O Γ)) : pw (.id _) z = z := by simp only [pw, Function.comp_def, push_id, List.map_id']

theorem word_map {𝔰 z} (h : Pa.IsSeedWord δ 𝔰 z) (φ : Γ →ₜ* Γ') {δ'} (eq : δ' = φ.comp δ) (par : IsPar δ') {𝔱 : Ideal (Iwasawa O Γ')} (pr : 𝔱.IsPrime)
    (seed : S.IsSeedPt (𝔱.comap (push O δ'))) (le : 𝔱.comap (push O φ) ≤ 𝔰) : Pa.IsSeedWord δ' 𝔱 (pw φ z) := by
  subst eq
  refine ⟨h.toIsAdapted.map φ (Ideal.map_le_iff_le_comap.2 fun a m => ?_) le, h.full, par, pr, seed⟩
  rw [Ideal.mem_comap, Ideal.mem_comap, push_push]; exact Ideal.mem_map_of_mem _ m

theorem word_push [IsLocalRing R] (h : Pa.IsSeedWord (.id _) 𝔰 z) (par : IsPar δ) (seed : S.IsSeedPt (x.pull δ).centre) (le : (x.pull δ).centre ≤ 𝔰) :
    Pa.IsSeedWord δ x.centre (pw δ z) := word_map h δ rfl par inferInstance seed le

theorem par_inl : IsPar (.inl (S.Tor N) Γ) := ⟨.fst _ _, fun _ => rfl⟩

theorem letter_of (χ : T.LevelClassGroup →ₜ* Γ) : IsLetter fun g => of O (χ g) := by
  simpa only [Function.comp_def, push_of] using PolarWords.letter_push (φ := χ) (isLetter_of (Λ := O) (G := T.LevelClassGroup))

theorem letter_fn (χ : T.LevelClassGroup →ₜ* Γ) {f : T.LevelClassGroup → ℤ_[p]} (hf : Continuous f) : IsLetter fun g => padicIntHom p O (f g) • of O (χ g) := by
  simp only [Algebra.smul_def, map_padicIntHom₂]; exact (isLetter_padicIntHom_comp hf).mul (letter_of χ)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
attribute [-instance] IsTopologicalAddTorsor.regularSpace IsTopologicalAddTorsor.t0Space IsTopologicalTorsor.regularSpace IsTopologicalTorsor.t0Space PolynormableSpace.continuousSMul instNontrivialTopologyOfT0SpaceOfNontrivial Ring.HasFiniteQuotients.instFiniteQuotientIdealOfNeZero IsLocalRing.instFiniteQuotientIdealHPowNatMaximalIdealOfIsNoetherianRingOfResidueField instIsMulCommutativeSubtypeMemMinOfIsConcreteLE instIsMulCommutativeSubtypeMemMinOfIsConcreteLE_1 instInfiniteSubtypeMemSubgroupOfIsCyclicOfNontrivial instInfiniteSubtypeMemAddSubgroupOfIsAddCyclicOfNontrivial Matrix.instBorelSpaceOfCountableOfSecondCountableTopology Pi.instCharZero Pi.instExpChar Matrix.instCharZero Matrix.instExpChar Algebra.HasSeparableResidueFieldsAt.isSeparable Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient UniqueFactorizationMonoid.instWfDvdMonoidOfSubsingleton Sigma.isEmpty_fibers CategoryTheory.instIsDiscreteOfSubsingletonOfIsThin CategoryTheory.instLocallySmallOfIsAccessibleCategory in
attribute [local instance 2000] Module.Free.of_divisionRing DivisionSemiring.to_moduleIsTorsionFree FiniteDimensional.finiteDimensional_submodule MeasureTheory.Measure.IsHaarMeasure.sigmaFinite MeasureTheory.Measure.IsAddHaarMeasure.sigmaFinite MeasureTheory.instSFiniteOfSigmaFinite IsTopologicalGroup.regularSpace instR1Space sigmaCompactSpace_of_locallyCompact_secondCountable TopologicalSpace.SecondCountableTopology.to_firstCountableTopology BorelSpace.opensMeasurable Subtype.borelSpace Prod.borelSpace secondCountableTopologyEither_of_right in
theorem linear_mem {K : Ideal R} {μ ν : Iwasawa R Γ} (L : Iwasawa R Γ →ₗ[R] R) (h : μ - ν ∈ K.map (algebraMap R _)) : L μ - L ν ∈ K :=
  L.map_sub μ ν ▸ (Ideal.mul_top K).le (OperatorCalculus.Mod.Sm.map ((Ideal.smul_top_eq_map K).ge h) L)

set_option backward.isDefEq.respectTransparency false in
theorem integ_eq {μ ν : Iwasawa (Iwasawa O Γ) T.LevelClassGroup} (h : mapCoeff _ x μ = mapCoeff _ x ν) {l} (hl : IsLetter l) : x (integ μ l) = x (integ ν l) := by
  rw [← RingHom.sub_mem_ker_iff] at h ⊢
  rw [ker_mapCoeff _ (IsNoetherian.noetherian _)] at h
  exact linear_mem (hl.integ_linear.mk' _) h

theorem map_shift (x : Pt O Γ R) (χ : T.LevelClassGroup →ₜ* Γ) (μ) : mapCoeff _ x (shift χ μ) = (x.pull χ).taylor μ := by
  rw [shift, ← Pt.map_apply _ (mapCoeff _ x), ← Pt.taylor_map]; rfl

theorem exists_finite {f : Γ → ℤ_[p]} (hf : Continuous f) (k : ℕ) : ∃ (Q : Type) (_ : CommGroup Q) (_ : TopologicalSpace Q) (_ : IsFiniteZpModule p Q)
    (_ : Fintype Q) (_ : DiscreteTopology Q) (q : Γ →ₜ* Q) (c : Q → ℤ_[p]), ∀ g, (p : ℤ_[p]) ^ k ∣ f g - c (q g) := by
  obtain ⟨U, c, h⟩ : ∃ U c, PointAux.ApproximatesModPow f k U c := (PointAux.eventually_exists_approximatesModPow hf k).exists
  have : IsClosed (U.toSubgroup : Set Γ) := U.isClosed
  exact ⟨Γ ⧸ U.toSubgroup, _, _, inferInstance, .ofFinite _, inferInstance, ⟨QuotientGroup.mk' _, continuous_quot_mk⟩, fun a => c a, h⟩

variable (H : Pa.Imports) (hS : S.Polar)
include H hS

theorem val_sum (le : S ≤ T) {w : End ((Pa.ch δ).Y (S.ends e _))} {j} {ι : Type} (s : Finset ι) (b : ι → Iwasawa O Γ) {l : ι → _} {r : ι → R}
    (hl : ∀ i, IsLetter (l i)) (h : ∀ i, OperatorCalculus.Val x w j ((Pa.ch δ).Z _ T (l i)) (r i)) {l'} (eq : ∀ g, l' g = ∑ i ∈ s, b i * l i g) :
    IsLetter l' ∧ OperatorCalculus.Val x w j ((Pa.ch δ).Z _ T l') (∑ i ∈ s, x (b i) * r i) := by
  obtain rfl : l' = ∑ i ∈ s, b i • l i := funext fun g => by simp [eq]
  clear eq
  induction s using Finset.cons_induction with
  | empty =>
    have := Z_smul (e := e) H hS.1 δ le (isLetter_const 0) 0
    rw [zero_smul, zero_smul] at this
    exact ⟨isLetter_const 0, by rw [Finset.sum_empty, this]; exact val_zero⟩
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, (basic H hS.1 δ e).linear T le _ _ _ (hl a) ih.1]
    exact ⟨((hl a).smul _).add ih.1, ((h a).smul _).add ih.2⟩

theorem Z_null (le : S ≤ T) {l l'} (a : IsLetter l) (b : IsLetter l') (c : ∀ g, x (l g) = x (l' g)) :
    OperatorCalculus.Null x ((Pa.ch δ).Z (S.ends e _) T l - (Pa.ch δ).Z _ T l') := fun i => OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.rankAt <| .hasRankModIdealHomotopy_of_rankModIdeal <| .of_mem <|
  OperatorCalculus.Mod.Sm.map (H.Z_sub_mem (δ := δ) hS.1 (isSupport_ends e) le a b fun g => (RingHom.sub_mem_ker_iff x).2 (c g))
    ⟨⟨fun f => f.f i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (h : Pa.IsSeedWord (.id _) 𝔰 z)
include h

theorem cuts_on (e) {y : Pt O _ R} (o : IsEisensteinNeighbourhoodPoint 𝔰 y) : OperatorCalculus.Cuts y (Pa.on (.id _) e z) (topDeg F (n + 1)) :=
  (inv H hS e n).cuts h (by rw [Pt.pull_id]; exact nil_iff.2 o.1) o.2

theorem cuts_push (e) (o : IsEisensteinNeighbourhoodPoint 𝔰 (x.pull δ)) : OperatorCalculus.Cuts x (Pa.on δ e (pw δ z)) (topDeg F (n + 1)) := by
  obtain ⟨L, k, -⟩ := exists_lift H hS.1 (.id _) e δ δ rfl
  rw [pw, ← k _ h.letter]; exact L.cuts (cuts_on H hS h e o)

theorem exists_splitAt (e) (k : ℕ) : ∃ a, ∀ {R : Type} [CommRing R] {x : Pt O Γ R}, IsEisensteinNeighbourhoodPoint 𝔰 (x.pull δ) → S.eis O _ ^ k ≤ RingHom.ker (x.pull δ) →
    OperatorCalculus.SplitAt x (Pa.on δ e (pw δ z)) (topDeg F (n + 1)) a := by
  have := h.prime
  obtain ⟨B, _, u, c⟩ := AdicCompletionLimits.exists_isLocalisedAdicCompletion (S.eis O (n + 1)) 𝔰.primeCompl
  obtain ⟨a, ⟨r, s⟩, Q, un, t⟩ := (cuts_on H hS h e (y := (Ideal.Quotient.mk ((S.eis O _ ^ k).map u)).comp u)
    ⟨⟨k, fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem u m)⟩, fun a m => (c.isUnit a m).map (Ideal.Quotient.mk _)⟩).riesz (topDeg F (n + 1))
  refine ⟨a, fun {R _ x} o le => ?_⟩
  obtain ⟨L, w, -⟩ := exists_lift H hS.1 (.id _) e δ δ rfl
  rw [pw, ← w _ h.letter]
  refine L.splitAt (show OperatorCalculus.SplitAt (x.pull δ) _ _ _ from ?_)
  obtain ⟨g, eq⟩ := c.lift ⟨o.over.1, o.2⟩
  rw [eq] at le ⊢
  obtain ⟨g, rfl⟩ := AdicCompletionLimits.exists_factor (g := g) Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le (Ideal.map_le_iff_le_comap.2 le))
  exact ⟨⟨r, s.of_ker (fun _ k => (congrArg g k).trans g.map_zero) fun _ k => k.map g⟩, Q, un.map g,
    t.of_ker (fun _ k => (congrArg g k).trans g.map_zero) fun _ k => k.map g⟩

theorem val_push (e) (φ : Γ →ₜ* Γ') {x : Pt O Γ' R} {δ'} (eq : δ' = φ.comp δ) (o : IsEisensteinNeighbourhoodPoint 𝔰 (x.pull δ')) :
    OperatorCalculus.ideal x (Pa.on δ' e (pw δ' z)) (topDeg F (n + 1)) = OperatorCalculus.ideal (x.pull φ) (Pa.on δ e (pw δ z)) (topDeg F (n + 1)) ∧
    ∀ T ≥ S, ∀ {l r}, IsLetter l → OperatorCalculus.Val (x.pull φ) (Pa.on δ e (pw δ z)) (topDeg F (n + 1)) ((Pa.ch δ).Z _ T l) r →
      OperatorCalculus.Val x (Pa.on δ' e (pw δ' z)) (topDeg F (n + 1)) ((Pa.ch δ').Z _ T (push O φ ∘ l)) r := by
  obtain ⟨L, k, t, -⟩ := exists_lift H hS.1 δ e φ δ' eq
  have c := cuts_push H hS h e (x := x.pull φ) (δ := δ) (by rwa [Pt.pull_pull, ← eq])
  rw [show Pa.on δ' e (pw δ' z) = L.map (Pa.on δ e (pw δ z)) by
    rw [k (pw δ z) (List.forall_mem_map.2 fun l m => PolarWords.letter_push (φ := δ) (h.letter l m)), ← pw, pushWord_pushWord, ← eq]]
  exact ⟨OperatorCalculus.Cuts.ideal_lift L c, fun T le l r hl v => by rw [← t T le l hl]; exact (OperatorCalculus.Cuts.val_lift L c).2 v⟩

theorem exists_katzOf (e) : ∃ θ : S.BoundedMeasures 𝔰, Pa.IsKatzOf e z θ := by
  have := h.prime
  choose C _ u pr ov lift using BoundedMeasures.exists_pair 𝔰
  have (T : F.Lev) : ∃ I v, OperatorCalculus.Defines (u T) ((S.eis O _).map (u T).fst) (Pa.on (.inl _ T.LevelClassGroup) e (pw (.inl _ T.LevelClassGroup) z)) (topDeg F (n + 1)) I v :=
    have := (pr T).noetherian
    have := (ov T).1
    OperatorCalculus.exists_defines (cuts_push H hS h e ⟨⟨1, (pow_one _).trans_le fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem (u T).fst m)⟩,
      fun a m => ((ov T).2 a m).map (Ideal.Quotient.mk _)⟩)
  choose I v d using this
  obtain ⟨θ, eq⟩ := BoundedMeasures.exists_of_pair pr fun T => v T ((Pa.ch (.inl (S.Tor _) T.LevelClassGroup)).Z _ T fun g => of O (1, g))
  refine ⟨θ, fun T _ R _ y o nil => ?_⟩
  obtain ⟨g, rfl⟩ := lift T R y o
  rw [θ.val_map T _ g (ov T) o, eq]
  exact (d T R g (by rw [Ideal.map_map]; exact nil)).2.2 _

variable {θ : S.BoundedMeasures 𝔰} (k : Pa.IsKatzOf e z θ) (le : S ≤ T)
include k le

theorem val_of (o : IsEisensteinNeighbourhoodPoint 𝔰 (x.pull δ)) (χ : T.LevelClassGroup →ₜ* Γ) :
    OperatorCalculus.Val x (Pa.on δ e (pw δ z)) (topDeg F (n + 1)) ((Pa.ch δ).Z _ T fun g => of O (χ g)) (θ.val T (x.pull (δ.coprod χ))) := by
  have eq : δ = (δ.coprod χ).comp (.inl _ _) := ContinuousMonoidHom.ext fun _ => by simp
  have o' : IsEisensteinNeighbourhoodPoint 𝔰 (x.pull (δ.coprod χ)).fst := by rwa [Pt.fst, Pt.pull_pull, ← eq]
  rw [show (fun g => of O (χ g)) = push O (δ.coprod χ) ∘ fun g => of O (1, g) from funext fun g => by simp]
  exact (val_push H hS h e _ eq o).2 T le (letter_of (.inr (S.Tor (n + 1)) T.LevelClassGroup)) (k T le _ o'.over (nil_iff.2 o'.1))

set_option backward.isDefEq.respectTransparency false in
theorem val_eq_moments [PComplete p R] (o : IsEisensteinNeighbourhoodPoint 𝔰 (x.pull δ)) (χ : T.LevelClassGroup →ₜ* Γ) {f : T.LevelClassGroup → ℤ_[p]} (hf : Continuous f) :
    OperatorCalculus.Val x (Pa.on δ e (pw δ z)) (topDeg F (n + 1)) ((Pa.ch δ).Z _ T fun g => padicIntHom p O (f g) • of O (χ g))
      (measureIntegral (θ.val T ((x.germ T.LevelClassGroup).pull ((δ.coprod χ).prod (.snd _ _)))) f) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (p : R) ^ m = 0 := o.1.imp fun m l => by
    simpa only [RingHom.mem_ker, map_pow, map_natCast] using l (Ideal.pow_mem_pow p_mem_eis m)
  obtain ⟨Q, _, _, _, _, _, q, c, ap⟩ := exists_finite hf m
  have := Classical.decEq Q
  have ct (c : Q → ℤ_[p]) : Continuous c := continuous_of_discreteTopology
  have lt (a) : IsLetter fun g => if q g = a then of O (χ g) else 0 := by
    simpa using letter_fn (O := O) χ ((ct fun b => if b = a then 1 else 0).comp (map_continuous q))
  have cu := cuts_push H hS h e o
  choose r hr using fun a => cu.exists_val ((Pa.ch δ).Z _ T fun g => if q g = a then of O (χ g) else 0)
  have og (Δ : Type) [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] : IsEisensteinNeighbourhoodPoint 𝔰 ((x.germ Δ).pull (.comp (.inl Γ Δ) δ)) := by
    rw [← Pt.pull_pull, ← Pt.fst, Pt.germ_fst]; exact o.map (algebraMap R (Iwasawa R Δ))
  obtain ⟨i, t⟩ := val_push H hS h e (.inl Γ Q) rfl (og Q)
  rw [← Pt.fst, Pt.germ_fst] at i t
  have v₁ := (val_sum H hS le .univ (fun a => of O (1, a)) (fun a => PolarWords.letter_push (φ := .inl Γ Q) (lt a))
    (fun a => t T le (lt a) (cu.val_map _ (hr a))) (l' := fun g => of O (χ.prod q g)) fun g => by simp [apply_ite (push O _), ← map_mul]).2
  have mem := (i.trans (cu.ideal_map _)).le (v₁.iff.1 (val_of H hS h k le (og Q) (χ.prod q)))
  have o₁ : IsEisensteinNeighbourhoodPoint 𝔰 ((x.germ T.LevelClassGroup).pull ((δ.coprod χ).prod (.snd _ _))).fst := by
    rw [Pt.fst, Pt.pull_pull, show ((δ.coprod χ).prod (.snd _ _)).comp (.inl _ _) = .comp (.inl Γ T.LevelClassGroup) δ from ContinuousMonoidHom.ext fun _ => by simp]
    exact og _
  have eq := θ.val_map T _ (push R q).toRingHom o₁.over (o₁.map (push R q).toRingHom).over
  rw [← Pt.map_pull, Pt.germ_push, Pt.pull_pull, show (ContinuousMonoidHom.prodMap (.id Γ) q).comp ((δ.coprod χ).prod (.snd _ _)) =
    (ContinuousMonoidHom.comp (.inl Γ Q) δ).coprod (χ.prod q) from ContinuousMonoidHom.ext fun _ => by simp] at eq
  rw [eq] at mem
  generalize θ.val T ((x.germ T.LevelClassGroup).pull ((δ.coprod χ).prod (.snd _ _))) = μ at mem ⊢
  obtain ⟨l₂, v₂⟩ := val_sum H hS le .univ (fun a => padicIntHom p _ (c a)) lt hr (l' := fun g => padicIntHom p _ (c (q g)) * of O (χ g)) fun g => by simp
  refine (v₂.iff.2 ?_).congr (null_self _) (Z_null H hS le l₂ (letter_fn χ hf) fun g => ?_)
  · obtain ⟨L, hL⟩ : ∃ L : Iwasawa R Q →ₗ[R] R, ∀ μ, L μ = measureIntegral μ c :=
      ⟨⟨⟨fun μ => measureIntegral μ c, fun μ ν => moment_add_left μ ν (ct c)⟩, fun r μ => moment_smul_left μ (ct c) r⟩, fun _ => rfl⟩
    convert linear_mem L mem using 2
    · rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pt.germ_of, map_one, Units.val_one, map_one, one_mul, mul_comm (of R a), ← Algebra.smul_def, map_smul, hL, measureIntegral_of (ct c), map_padicIntHom₂]
      exact mul_comm _ _
    · have := dvd_moment_sub μ hf ((ct c).comp (map_continuous q)) ap
      rw [map_pow, map_natCast, hm, zero_dvd_iff, sub_eq_zero] at this
      rw [hL, this]; exact (moment_push (ct c) q μ).symm
  · have := map_dvd (padicIntHom p R) (ap g)
    rw [map_pow, map_natCast, hm, zero_dvd_iff, map_sub, sub_eq_zero] at this
    simp only [Algebra.smul_def, map_mul, map_padicIntHom₂, this]

theorem val_divBy [PComplete p R] {δ₁ : T.Tor (n + 2) →ₜ* Γ} (hδ : δ = (δ₁.comp (T.trunc _)).comp (S.toTor T _ le_rfl)) (o : IsEisensteinNeighbourhoodPoint 𝔰 (x.pull δ))
    {f} (hf : T.IsFn f) : OperatorCalculus.Val x (Pa.on δ e (pw δ z)) (topDeg F (n + 1)) ((Pa.ch δ).Z _ T (divBy O (δ₁.comp (T.glob (Fin.last _))) f))
      (T.int (θ.L (x.pull δ₁)) f) := by
  rw [BoundedMeasures.L, Pt.germ_pull, Pt.pull_pull, show (δ₁.prodMap (.id T.LevelClassGroup)).comp (S.divTw T _) = (δ.coprod (δ₁.comp (T.glob (Fin.last _)))⁻¹).prod (.snd _ _) by
    subst hδ; exact ContinuousMonoidHom.ext fun a => Prod.ext (map_mul_inv δ₁ _ (T.glob (Fin.last _) a.2)) rfl]
  exact val_eq_moments H hS h k le o (δ₁.comp (T.glob (Fin.last _)))⁻¹ hf.continuous

end ArtinAllFields.CyclicPatchedModules.Sd
