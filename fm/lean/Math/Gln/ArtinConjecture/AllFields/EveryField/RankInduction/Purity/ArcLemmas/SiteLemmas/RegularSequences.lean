import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Crossing.FlatDescent
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CommonCurve.Depth
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.BoundedAbove
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.ExteriorSigns
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.CohenMacaulayFlatness
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapLemmas.CyclicResolutions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapLemmas.Independence
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Germs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
open IsLocalRing RingTheory.Sequence
open Function (Surjective)
open Sh.PatchedCrossing (Col)
variable {A B R C : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing C] {g : A →+* R} {I K P T X : Ideal A} {l l' : List A} {a : A}

def Along (r : Ideal A → A → Prop) : Ideal A → List A → Prop
  | _, [] => True
  | I, a :: l => r I a ∧ Along r (I ⊔ .span {a}) l

abbrev AlongRegularLocalRings : Ideal A → List A → Prop := Along CyclicPatchedModules.Reg

theorem along_append {r} : Along r I (l ++ l') ↔ Along r I l ∧ Along r (I ⊔ .ofList l) l' := by
  induction l generalizing I with
  | nil => simp [Along]
  | cons a l ih => simp only [List.cons_append, Along, ih, Ideal.ofList_cons, sup_assoc, and_assoc]

theorem regularSeq_bot_iff_isWeaklyRegular : AlongRegularLocalRings ⊥ l ↔ IsWeaklyRegular A l := by
  induction l using List.reverseRecOn with
  | nil => exact iff_of_true trivial (.nil ..)
  | append_singleton l a ih => simp only [CyclicPatchedModules.CommonCurve.reg_snoc, ← ih, AlongRegularLocalRings, along_append, Along, bot_sup_eq, and_true]

theorem map_step : (I ⊔ .span {a}).map g = I.map g ⊔ .span {g a} := by rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]

theorem col_iff : Col g K ⊥ ↔ ∀ (I I' : Ideal A) a y, K ≤ I → (∀ b, a * b ∈ I → b ∈ I') → g a * y ∈ I.map g → y ∈ I'.map g := by simp only [Col, bot_sup_eq]

theorem regularSeq_map (c : Col g K ⊥) (le : K ≤ I) (h : AlongRegularLocalRings I l) : AlongRegularLocalRings (I.map g) (l.map g) := by
  induction l generalizing I with
  | nil => trivial
  | cons a l ih => exact ⟨fun y => col_iff.1 c I I a y le h.1, by rw [← map_step]; exact ih (le_sup_of_le_left le) h.2⟩

theorem regularSeq_of_map (c : ∀ J : Ideal A, (J.map g).comap g ≤ J ⊔ K) (le : K ≤ I) (h : AlongRegularLocalRings (I.map g) (l.map g)) : AlongRegularLocalRings I l := by
  induction l generalizing I with
  | nil => trivial
  | cons a l ih =>
    exact ⟨fun y m => (c I).trans (sup_le le_rfl le) (h.1 (g y) (by rw [← map_mul]; exact Ideal.mem_map_of_mem _ m)), ih (le_sup_of_le_left le) (by rw [map_step]; exact h.2)⟩

theorem col_mk {W : Ideal R} : Col ((Ideal.Quotient.mk W).comp g) K ⊥ ↔ Col g K W := by
  simp only [Col, bot_sup_eq, Ideal.Quotient.mk_surjective.forall, ← Ideal.map_map, RingHom.comp_apply, ← map_mul, Ideal.mem_quotient_iff_mem_sup, sup_comm W]

theorem col_quot (fl : g.Flat) {W} (e : K.map g = W) : Col ((Ideal.Quotient.mk W).comp g) K ⊥ := col_mk.2 fun I I' a y le h m =>
  Ideal.mem_sup_right (col_iff.1 (.of_flat fl) I I' a y bot_le h (sup_le (e.ge.trans (Ideal.map_mono le)) le_rfl m))

theorem col_comp {W} {f : R →+* C} (h : Col g K W) (k : Col f W ⊥) (z : W ≤ RingHom.ker f) : Col (f.comp g) K ⊥ := col_iff.2 fun I I' a y le c => by
  have := col_iff.1 k (W ⊔ I.map g) (W ⊔ I'.map g) (g a) y le_sup_left fun _ => h le c
  simpa only [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker f).2 z, bot_sup_eq, Ideal.map_map, RingHom.comp_apply] using this

theorem regularSeq_bot_map_mk_iff : AlongRegularLocalRings ⊥ (l.map (Ideal.Quotient.mk I)) ↔ AlongRegularLocalRings I l := by
  rw [← Ideal.map_quotient_self]
  exact ⟨regularSeq_of_map (K := I) (fun _ _ => Ideal.mem_quotient_iff_mem_sup.1) le_rfl, regularSeq_map (col_quot (.id A) I.map_id) le_rfl⟩

theorem exists_prime_height_add_length_le (h : AlongRegularLocalRings X l) {Q : Ideal A} (q : Q.IsPrime) (le : X ⊔ .ofList l ≤ Q) : ∃ P : Ideal A, P.IsPrime ∧ X ≤ P ∧ P.height + l.length ≤ Q.height := by
  induction l generalizing X with
  | nil => exact ⟨Q, q, le_sup_left.trans le, by simp⟩
  | cons a l ih =>
    obtain ⟨P, _, on, ht⟩ := ih h.2 (by rwa [sup_assoc, ← Ideal.ofList_cons])
    obtain ⟨M, min, le⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans on)
    have := min.1.1
    refine ⟨M, this, min.1.2, le_trans ?_ ht⟩
    rw [List.length_cons, Nat.cast_succ, ← add_assoc, add_right_comm]
    refine add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime (le.lt_of_ne fun e => ?_)) le_rfl
    obtain ⟨y, n, m⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes min (e.ge (on (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))))
    exact n (h.1 y m)

section
variable [IsLocalRing A] [IsNoetherianRing A]

theorem le_of_regularSeq_of_le_sup (h : AlongRegularLocalRings X l) (m : .ofList l ≤ maximalIdeal A) (le : T ≤ X) (k : X ≤ T ⊔ .ofList l) : X ≤ T := by
  induction l generalizing X T with
  | nil => simpa using k
  | cons a l ih =>
    rw [Ideal.ofList_cons] at m k
    have := ih h.2 (le_sup_right.trans m) (sup_le_sup_right le _) (sup_le (by rwa [sup_assoc]) (le_sup_of_le_left le_sup_right))
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) ((le_sup_left.trans m).trans (maximalIdeal_le_jacobson _)) fun x hx => ?_
    obtain ⟨c, e⟩ := CyclicPatchedModules.ExteriorSigns.mem_sup_span.1 (this (Ideal.mem_sup_left hx))
    exact Submodule.mem_sup.2 ⟨_, e, a • c, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) (h.1 c ((X.sub_mem_iff_right hx).1 (le e))), sub_add_cancel ..⟩

theorem regular_sequence_at_crossing [IsCM (A ⧸ T)] {u k : A} (e : X = T ⊔ .span {k}) (ne : ¬ X ≤ T) (h : AlongRegularLocalRings X (l ++ [u])) (x : X ≤ maximalIdeal A) (m : .ofList l ≤ maximalIdeal A)
    (mu : u ∈ maximalIdeal A) (br : ∀ Q : Ideal A, Q.IsPrime → T ≤ Q → X ≤ Q ∨ u ∈ Q) :
    AlongRegularLocalRings T l ∧ u ∉ (T ⊔ .ofList l).radical ∧ k ∉ T ⊔ .ofList l ∧ CyclicPatchedModules.Reg (T ⊔ .ofList l) (u + k) := by
  have le : T ≤ X := le_sup_left.trans e.ge
  have hk : k ∈ X := e.ge (Ideal.mem_sup_right (Ideal.mem_span_singleton_self k))
  have up {Q} (a : T ≤ Q) (b : k ∈ Q) : X ≤ Q := e.le.trans (sup_le a ((Ideal.span_singleton_le_iff_mem _).2 b))
  have sn {v} {Q : Ideal A} : .ofList (l ++ [v]) ≤ Q ↔ .ofList l ≤ Q ∧ v ∈ Q := by rw [Ideal.ofList_append, sup_le_iff, Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem]
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (le.trans x))
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := T))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := T))
  have key : AlongRegularLocalRings T (l ++ [u + k]) := by
    refine regularSeq_bot_map_mk_iff.1 (regularSeq_bot_iff_isWeaklyRegular.2 (IsCM.isRegular (List.forall_mem_map.2 fun a i => map_nonunit _ _ (sn.2 ⟨m, add_mem mu (x hk)⟩ (Ideal.subset_span i))) ?_).1)
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q q => ?_
    obtain ⟨q, on⟩ := q.1
    rw [← Ideal.map_ofList, Ideal.map_le_iff_le_comap, sn] at on
    have t : T ≤ Q.comap (Ideal.Quotient.mk T) := Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)
    have hu := (br _ inferInstance t).elim (fun c => (Ideal.add_mem_iff_left _ (c hk)).1 on.2) id
    obtain ⟨P, -, -, ht⟩ := exists_prime_height_add_length_le (regularSeq_map (g := Ideal.Quotient.mk T) (col_quot (.id A) T.map_id) le h) q (by
      rw [← Ideal.map_ofList, ← Ideal.map_sup]
      exact Ideal.map_le_of_le_comap (sup_le (up t ((Ideal.add_mem_iff_right _ hu).1 on.2)) (sn.2 ⟨on.1, hu⟩)))
    simpa using le_add_self.trans ht
  obtain ⟨h, r, -⟩ := along_append.1 h
  refine ⟨(along_append.1 key).1, ?_, fun c => ne (le_of_regularSeq_of_le_sup h m le (up le_sup_left c)), (along_append.1 key).2.1⟩
  rintro ⟨n, c⟩
  replace c := sup_le_sup_right le _ c
  induction n with
  | zero => exact sup_le x m c (by simp)
  | succ n ih => exact ih (r _ (by rwa [← pow_succ']))

theorem cm_local [IsLocalRing R] [IsNoetherianRing R] [IsCM R] [IsCM (A ⧸ I)] [IsLocalHom g] (fl : g.Flat) (ne : I.map g ≠ ⊤) : IsCM (R ⧸ I.map g) := by
  have ni : I ≠ ⊤ := fun e => ne (e ▸ Ideal.map_top g)
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := Ideal.Quotient.nontrivial_iff.2 ni
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I))
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I.map g))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I.map g))
  have := ((CyclicPatchedModules.LocalRingTheory.cm_iff fl ‹_›).1 ‹_›).2
  refine (CyclicPatchedModules.LocalRingTheory.cm_iff (ArtinAllFields.Stalk.flat_quotient fl I) ⟨Ideal.Quotient.mk_surjective.forall.2 fun a h =>
    (IsUnit.of_map ((Ideal.Quotient.mk (I.map g)).comp g) a h).map _⟩).2 ⟨‹_›, ?_⟩
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, Ideal.map_map, Ideal.quotientMap_comp_mk, ← Ideal.map_map]
  exact .of_equiv (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_mono (le_maximalIdeal ni))).symm
end

theorem cm_flat [IsNoetherianRing A] [IsLocalRing R] [IsNoetherianRing R] [IsCM R] [IsCM (A ⧸ I)] (fl : g.Flat) (ne : I.map g ≠ ⊤) : IsCM (R ⧸ I.map g) := by
  obtain ⟨P, _, un⟩ : ∃ P : Ideal A, P.IsPrime ∧ ∀ a, a ∉ P ↔ IsUnit (g a) := ⟨(maximalIdeal R).comap g, inferInstance, fun _ => not_not⟩
  obtain ⟨f, e⟩ : ∃ f : Localization.AtPrime P →+* R, f.comp (algebraMap _ _) = g := ⟨_, IsLocalization.lift_comp fun a : P.primeCompl => (un _).1 a.2⟩
  have : IsCM (_ ⧸ I.map (algebraMap A (Localization.AtPrime P))) := .of_isLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) P.primeCompl)
  have : IsLocalHom f := ⟨fun x h => by
    obtain ⟨⟨a, s⟩, k⟩ := IsLocalization.surj P.primeCompl x
    subst e
    have := h.mul ((un s).1 s.2)
    rw [RingHom.comp_apply, ← map_mul, k] at this
    exact isUnit_of_dvd_unit ⟨_, k.symm⟩ (IsLocalization.map_units (M := P.primeCompl) _ ⟨a, (un a).2 this⟩)⟩
  rw [← e, ← Ideal.map_map] at ne ⊢
  refine cm_local ?_ ne
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  have : IsScalarTower A (Localization.AtPrime P) R := .of_algebraMap_eq' e.symm
  exact (Module.flat_iff_of_isLocalization (Localization.AtPrime P) P.primeCompl R).2 fl

theorem flat_of_col [IsNoetherianRing A] (c : Col g K ⊥) {s} (un : IsUnit (g s)) (z : ∀ a ∈ K, s * a = 0) : g.Flat := AdicCompletionLimits.flat_of_colon g fun J J' a y h m => by
  refine (Ideal.unit_mul_mem_iff_mem _ un).1 (Sh.PatchedCrossing.mul_map (g := g) (Y := Submodule.comap (LinearMap.mulLeft A s) J') (fun b m => by rw [← map_mul]; exact Ideal.mem_map_of_mem _ m) _
    (col_iff.1 c (J ⊔ K) _ a y le_sup_right (fun b m => h (s * b) ?_) (Ideal.map_mono le_sup_left m)))
  obtain ⟨x, hx, k, hk, e⟩ := Submodule.mem_sup.1 m
  rw [mul_left_comm, ← e, mul_add, z k hk, add_zero]
  exact J.mul_mem_left _ hx

theorem line_list {E : CyclicPatchedModules.Cx A} {j} (h : CyclicPatchedModules.IsLine E K j I) (ff : CyclicPatchedModules.IsTermwiseFiniteFree E) (k : AlongRegularLocalRings K l) (i : AlongRegularLocalRings I l) : ∀ n ≠ j, CyclicPatchedModules.cyc E (K ⊔ .ofList l) n ≤ CyclicPatchedModules.boundary₂ E (K ⊔ .ofList l) n := by
  induction l generalizing K I with
  | nil => rw [Ideal.ofList_nil, sup_bot_eq]; exact fun n c => c.lt_or_gt.elim (h.below n) (h.above n)
  | cons a l ih =>
    obtain ⟨v, gen⟩ := CyclicPatchedModules.ExteriorSigns.exists_gen h.toIsTop
    have r := gen.reduce h ff k.1 i.1
    rw [sup_comm _ K] at r
    rw [Ideal.ofList_cons, ← sup_assoc]
    exact ih ⟨⟨fun n c y m => (Submodule.Quotient.mk_eq_zero _).1 (r.2 n c.ne' y m), v, r.1.mem, fun _ m => (r.1.gen m).imp fun _ e => (Submodule.Quotient.eq _).1 e,
      fun _ => (Submodule.Quotient.mk_eq_zero _).symm.trans r.1.ann⟩, fun n c y m => (Submodule.Quotient.mk_eq_zero _).1 (r.2 n c.ne y m)⟩ k.2 i.2

theorem one_tmul {M : Type} [AddCommGroup M] [Module A M] [Algebra A C] (su : Surjective (algebraMap A C)) (m : M) :
    (1 : C) ⊗ₜ[A] m = 0 ↔ m ∈ RingHom.ker (algebraMap A C) • (⊤ : Submodule A M) := by
  have e := (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A C) su).symm
  rw [← ((e.toLinearEquiv.rTensor M).trans (TensorProduct.quotTensorEquivQuotSMul M _)).map_eq_zero_iff, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
    AlgEquiv.toLinearEquiv_apply, map_one, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  exact Submodule.Quotient.mk_eq_zero _

theorem exact_quot {E : CyclicPatchedModules.Cx A} {j} (h : CyclicPatchedModules.CommonCurve.IsRes E j I) (k : AlongRegularLocalRings ⊥ l) (i : AlongRegularLocalRings I l) (su : Surjective g) (ker : RingHom.ker g = .ofList l) {n} (ne : n ≠ j) :
    ((ArtinAllFields.OperatorCalculus.tens g).cx.obj E).ExactAt n := by
  have le := line_list h.line h.ff k i n ne
  rw [bot_sup_eq, ← ker] at le
  let _ := g.toAlgebra
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp), CategoryTheory.ShortComplex.moduleCat_exact_iff]
  intro x z
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective A (E.X n) R su x
  obtain ⟨_, ⟨y, rfl⟩, c, m, rfl⟩ := Submodule.mem_sup.1 (@le x ((one_tmul (C := R) su _).1 z))
  have : (1 : R) ⊗ₜ[A] CyclicPatchedModules.dif E (n - 1) n y = 1 ⊗ₜ (CyclicPatchedModules.dif E (n - 1) n y + c) := by rw [TensorProduct.tmul_add, (one_tmul (C := R) su c).2 m, add_zero]
  exact ⟨(1 : R) ⊗ₜ[A] y, this⟩

def Param (P I : Ideal A) (a : A) : Prop := a ∈ P ∧ ∀ s, s * a ∈ I ⊔ P ^ 2 → s ∈ P

theorem param_of_der [IsDomain R] (ker : RingHom.ker g = P) (d : A →+ R) (mul : ∀ a b, d (a * b) = g a * d b + g b * d a) {S : Set A} (z : ∀ x ∈ S, x ∈ P ∧ d x = 0)
    (m : a ∈ P) (ne : d a ≠ 0) : Param P (.span S) a := by
  subst ker
  let K : Ideal A := ⟨⟨⟨{x | g x = 0 ∧ d x = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual [mul]⟩
  have : .span S ⊔ RingHom.ker g ^ 2 ≤ K := sup_le (Ideal.span_le.2 z) ((sq _).le.trans (Ideal.mul_le.2 (by simp +contextual [K, mul])))
  exact ⟨m, fun s h => by simpa [mul, RingHom.mem_ker.1 m, ne] using (this h).2⟩

theorem along_of_der [IsDomain R] (ker : RingHom.ker g = P) {ι : Type} (y : ι → A) (d : ι → A →+ R) (mul : ∀ i a b, d i (a * b) = g a * d i b + g b * d i a)
    (m : ∀ i, y i ∈ P) (ne : ∀ i, d i (y i) ≠ 0) (off : ∀ i, ∀ k ≠ i, d i (y k) = 0) {l : List ι} (nd : l.Nodup) (S : Set A) (z : ∀ i ∈ l, ∀ x ∈ S, x ∈ P ∧ d i x = 0) :
    Along (Param P) (.span S) (l.map y) := by
  induction l generalizing S with
  | nil => trivial
  | cons i l ih =>
    refine ⟨param_of_der ker _ (mul i) (z i (by simp)) (m i) (ne i), ?_⟩
    rw [← Ideal.span_union]
    refine ih nd.of_cons _ ?_
    rintro k hk x (h | rfl)
    exacts [z k (by simp [hk]) x h, ⟨m i, off _ _ fun e => nd.notMem (e ▸ hk)⟩]

theorem along_comap {P J : Ideal R} (h : Along (Param P) J (l.map g)) (le : I.map g ≤ J) : Along (Param (P.comap g)) I l := by
  induction l generalizing I J with
  | nil => trivial
  | cons a l ih =>
    refine ⟨⟨h.1.1, fun s m => h.1.2 _ ?_⟩, ih h.2 (map_step.le.trans (sup_le_sup_right le _))⟩
    have := Ideal.mem_map_of_mem g m
    rw [map_mul, Ideal.map_sup, Ideal.map_pow] at this
    exact sup_le_sup le (Ideal.pow_right_mono Ideal.map_comap_le 2) this

theorem regular_sequence_map_of_along_param (c : Col g K ⊥) (un : ∀ a ∉ P, IsUnit (g a)) (le : K ≤ I) (r : RegAt I P) (h : Along (Param P) I l) : AlongRegularLocalRings (I.map g) (l.map g) := by
  induction l generalizing I with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨q, r⟩ := r
    have mem := IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)
    have off : algebraMap A _ a ∉ I.map (algebraMap _ _) ⊔ maximalIdeal (Localization.AtPrime P) ^ 2 := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, ← Ideal.map_sup, mem]
      exact fun ⟨s, n, m⟩ => n (h.1.2 s m)
    have pr := ((Ideal.Quotient.isDomain_iff_prime _).1 (@ArtinAllFields.RegularLocalRings.isDomain _ _ r)).comap (algebraMap A _)
    refine ⟨fun y m => Ideal.map_le_of_le_comap (fun x m => ?_)
      (col_iff.1 c I _ a y le (fun b m => (pr.mem_or_mem (Ideal.le_comap_map m)).resolve_left fun m => off (Ideal.mem_sup_left m)) m), ?_⟩
    · obtain ⟨s, n, m⟩ := (mem I x).1 m
      exact ((I.map g).unit_mul_mem_iff_mem (un s n)).1 (by rw [← map_mul]; exact Ideal.mem_map_of_mem _ m)
    · rw [← map_step]
      refine ih (le_sup_of_le_left le) ⟨q, ?_⟩ h.2
      rw [map_step]
      exact Ex.GoodMapLemmas.regular_sup ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).2 h.1.1) off

theorem regular_sequence_map_of_flat [IsRegularLocalRing A] [IsLocalRing R] (fl : g.Flat) (h : Along (Param ((maximalIdeal R).comap g)) ⊥ l) : AlongRegularLocalRings ⊥ (l.map g) := by
  rw [← Ideal.map_bot (f := g)]
  refine regular_sequence_map_of_along_param (.of_flat fl) (fun _ => not_not.1) le_rfl ⟨inferInstance, ?_⟩ h
  have := ArtinAllFields.RegularLocalRings.isRegularRing A
  rw [Ideal.map_bot]
  exact .of_ringEquiv (RingEquiv.quotientBot _).symm

theorem regular_sequence_map_of_isPrime [IsLocalRing R] [IsNoetherianRing R] [IsCM R] (c : Col g K ⊥) (z : K ≤ RingHom.ker g) {Q : Ideal R} [q : Q.IsPrime] (e : .ofList (l.map g) = Q)
    (r : RegAt K (Q.comap g)) (h : Along (Param (Q.comap g)) K l) : AlongRegularLocalRings ⊥ (l.map g) := by
  have := regular_sequence_map_of_along_param (P := Q.comap g) (col_comp (f := algebraMap R (Localization.AtPrime Q)) c (.of_flat (RingHom.flat_algebraMap_iff.2 inferInstance)) bot_le)
    (fun a n => IsLocalization.map_units (M := Q.primeCompl) _ ⟨g a, n⟩) le_rfl r h
  rw [← Ideal.map_map, (Ideal.map_eq_bot_iff_le_ker g).2 z, Ideal.map_bot, regularSeq_bot_iff_isWeaklyRegular] at this
  have := IsCM.length_le_height this
  rw [← Ideal.map_ofList, ← Ideal.map_map, Ideal.map_ofList, e, Localization.AtPrime.map_eq_maximalIdeal, ← IsLocalization.height_under Q.primeCompl,
    Localization.AtPrime.under_maximalIdeal, List.length_map] at this
  exact regularSeq_bot_iff_isWeaklyRegular.2 (IsCM.isRegular (fun a m => le_maximalIdeal q.ne_top (e.le (Ideal.subset_span m))) (by rwa [e, List.length_map])).1

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
