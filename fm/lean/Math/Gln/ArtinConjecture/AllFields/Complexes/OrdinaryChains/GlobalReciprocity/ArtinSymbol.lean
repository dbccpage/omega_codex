import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GlobalReciprocity.ClassFieldTheory
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.LocalReciprocity
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
noncomputable section
open scoped Classical
namespace ArtinAllFields.Cx.GlobalReciprocity
open ArtinSoluble Function Lc Filter
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} (F : Fld E) {A : Type} [CommGroup A]

theorem choose_ae {X : ℕ → Type} [∀ m, Nonempty (X m)] {P : ∀ m, X m → Prop} (h : ∀ᶠ m in NatHyperfilter, ∃ x, P m x) : ∃ x : ∀ m, X m, ∀ᶠ m in NatHyperfilter, P m (x m) :=
  skolem.1 h

omit hp in
theorem eq_one_of_pows [TopologicalSpace A] [IsFiniteZpModule p A] {a : A} (h : ∀ j : ℕ, ∃ b, b ^ p ^ j = a) : a = 1 :=
  IsFiniteZpModule.eq_one fun U => let ⟨j, m⟩ := IsFiniteZpModule.exists_pow_mem U; let ⟨b, e⟩ := h j; e ▸ m b

theorem smooth_mk [TopologicalSpace A] [IsTopologicalGroup A] {U : Subgroup A} (o : IsOpen (U : Set A)) : IsLocallyConstant (QuotientGroup.mk' U) :=
  have := QuotientGroup.discreteTopology o
  (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

theorem exists_target {n : ℕ} (hn : 0 < n) : ∃ (A : Type) (_ : CommGroup A), Finite A ∧ (∀ a : A, a ^ n = 1) ∧
    ∀ {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (W : Subgroup G), IsOpen (W : Set G) → (∀ y : G, y ^ n ∈ W) →
      ∀ x ∉ W, ∃ χ : G →* A, IsLocallyConstant χ ∧ (∀ y, ∀ w ∈ W, χ (y * w) = χ y) ∧ χ x ≠ 1 := by
  refine ⟨(powMonoidHom n : Multiplicative (AddCircle (1 : ℚ)) →* _).ker, inferInstance, (AddCircle.finite_torsion (1 : ℚ) hn).to_subtype,
    fun a => Subtype.ext a.2, fun {G} _ _ _ W o pw x hx => ?_⟩
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (a := Additive.ofMul (x : G ⧸ W)) (mt (QuotientGroup.eq_one_iff x).1 hx)
  let f : G ⧸ W →* Multiplicative (AddCircle (1 : ℚ)) := AddMonoidHom.toMultiplicativeRight c
  let g := f.codRestrict (powMonoidHom n : Multiplicative (AddCircle (1 : ℚ)) →* _).ker (QuotientGroup.forall_mk.2 fun y => show f y ^ n = 1 by
    rw [← map_pow, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 (pw y), map_one])
  exact ⟨g.comp (QuotientGroup.mk' W), (smooth_mk o).comp g, fun y w h => congrArg g (QuotientGroup.mk_mul_of_mem y h), fun e => hc congr($(e).1)⟩

def art (m : ℕ) : (Af (F.StageField m))ˣ → (F.field m).fixingSubgroup := (exists_rec F m).choose
theorem isRec (m : ℕ) : Rec p _ (F.under m) (F.symbol m) (art F m) := (exists_rec F m).choose_spec

variable {F} (S : F.Lev)

def seq (g : ∀ m, (F.field m).fixingSubgroup) : F.G := ⟨ofSeq p (g ·), (F.ofSeq_mem _).2 (.of_forall fun m => (g m).2)⟩
def artin (x : F.IdeleSequence) : F.G := seq fun m => art F m (x m)

theorem tendsto_eps (x : F.IdeleSequence) : Tendsto (fun m => Cx.eps p .univ ℤ_[p] (x m)) NatHyperfilter (nhds (F.ε (artin x))) := by
  have := tendsto_ultralimit fun m => (art F m (x m)).1
  rw [← toAbsGaloisRat_ofSeq (p := p)] at this
  exact (((Cheb.padicCyclotomicCharacter₂ p).continuous.tendsto _).comp this).congr fun m => ((isRec F m).eps _).symm

theorem setSeq : Z.IsSetSeq S.set fun m => F.under m ⁻¹' S.st m := fun u => by
  refine S.prime_mem_primes.symm.trans ((eventually_const (f := (NatHyperfilter : Filter ℕ))).symm.trans (eventually_congr ?_))
  filter_upwards [S.mem_st (F.prime (.ofSeq p u)), (Fld.prime_ofSeq (F := F) _ u).1 rfl] with m a b
  rw [← a, ← b]; rfl

theorem exists_chr {f : S.LevelClassGroup →* A} (h : IsLocallyConstant f) : ∃ χ : ∀ m, (Af (F.StageField m))ˣ →* A, (∀ m, IsClassFn (S.st m) (χ m)) ∧
    (∀ x : F.IdeleSequence, ∀ᶠ m in NatHyperfilter, χ m (x m) = f (S.toCl (artin x))) ∧ ∀ (u : ℕ → QPlace) (x : F.IdeleSequence),
      ∀ᶠ m in NatHyperfilter, χ m (part {F.under m (u m)} (x m)) = f (S.toCl (seq fun m => ⟨_, ((isRec F m).mem (u m) (x m)).2⟩)) := by
  let : TopologicalSpace A := ⊥
  have := discreteTopology_bot A
  obtain ⟨θ, c, e⟩ := Z.exists_locallyConstant_seq (L := F.K) (f := fun g => f (S.toCl g)) (h.comp_continuous S.toCl.continuous)
  have e' (g : ∀ m, (F.field m).fixingSubgroup) : ∀ᶠ m in NatHyperfilter, θ m (g m) = f (S.toCl (seq g)) := e _ (seq g).2
  have mul : ∀ᶠ m in NatHyperfilter, ∀ a b : (F.field m).fixingSubgroup, θ m (a * b).1 = θ m a * θ m b :=
    Fld.eventually_forall fun a => Fld.eventually_forall fun b => by
      filter_upwards [e' fun m => a m * b m, e' a, e' b] with m x y z
      rw [x, y, z, ← map_mul, ← map_mul]
      exact congrArg _ (congrArg _ (Subtype.ext ((ofSeq p).map_mul (a ·) (b ·))))
  have unr : ∀ᶠ m in NatHyperfilter, ∀ u, F.under m u ∉ S.st m → ∀ g : (F.field m).fixingSubgroup, ↑g ∈ u.I → θ m g = 1 :=
    Z.los_eventually_forall fun u hu => Fld.eventually_forall fun g => Z.los_eventually_imp fun i => (e' g).mono fun m x =>
      x.trans ((congrArg f (toCl_inertia (x := seq g) (((setSeq S).not_mem u).2 hu) (Z.ofSeq_mem_I i))).trans f.map_one)
  have (m : ℕ) : Nonempty {χ : (Af (F.StageField m))ˣ →* A // IsClassFn (S.st m) χ} := ⟨1, .const 1, fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨χ, k⟩ := choose_ae (X := fun m => {χ : (Af (F.StageField m))ˣ →* A // IsClassFn (S.st m) χ})
    (P := fun m χ => (∀ x, χ.1 x = θ m (art F m x)) ∧ ∀ u x, χ.1 (part {F.under m u} x) = θ m (F.symbol m u x)) <| (mul.and unr).mono fun m k =>
      let ⟨χ, a, b⟩ := (isRec F m).chr (S.st m) (.mk' (θ m ·) k.1) ((c m).continuous.comp continuous_subtype_val) k.2; ⟨⟨χ, a⟩, b⟩
  exact ⟨fun m => (χ m).1, fun m => (χ m).2, fun x => (k.and (e' fun m => art F m (x m))).mono fun m k => (k.1.1 _).trans k.2,
    fun u x => (k.and (e' fun m => ⟨_, ((isRec F m).mem (u m) (x m)).2⟩)).mono fun m k => (k.1.2 _ _).trans k.2⟩

theorem cl_ext {a b : S.LevelClassGroup} (h : ∀ (A : Type) [CommGroup A] (f : S.LevelClassGroup →* A), IsLocallyConstant f → ∀ᶠ _ in (NatHyperfilter : Filter ℕ), f a = f b) : a = b :=
  inv_mul_eq_one.1 (IsFiniteZpModule.eq_one fun U => QuotientGroup.eq.1 (eventually_const.1 (h _ _ (smooth_mk (U := U.toSubgroup) U.isOpen))))

def rc : F.IdeleSequence →* S.LevelClassGroup := .mk' (fun x => S.toCl (artin x)) fun x y => cl_ext S fun A _ f h => by
  obtain ⟨χ, -, e, -⟩ := exists_chr S h
  filter_upwards [e (x * y), e x, e y] with m a b c
  rw [f.map_mul, ← a, ← b, ← c, Pi.mul_apply, MonoidHom.map_mul]

theorem rc_apply (x) : rc S x = S.toCl (artin x) := rfl

theorem rc_congr {x y : F.IdeleSequence} (h : ∀ᶠ m in NatHyperfilter, ∃ u a, u ∈ SU (S.st m) ∧ x m = y m * princ a * part (S.st m)ᶜ u) : rc S x = rc S y :=
  cl_ext S fun A _ f hf => by
    obtain ⟨χ, c, e, -⟩ := exists_chr S hf
    filter_upwards [e x, e y, h] with m a b ⟨u, _, hu, e⟩
    rw [rc_apply, rc_apply, ← a, ← b, e, (c m).unram _ _ hu, (c m).princ]

theorem localArtinSymbol_congr_part {x y : F.IdeleSequence} (h : ∀ᶠ m in NatHyperfilter, part (S.st m) (x m) = part (S.st m) (y m)) : S.localArtinSymbol x = S.localArtinSymbol y := by
  rw [← div_eq_one, ← MonoidHom.map_div]
  exact eq_one_of_pows fun j => (S.exists_pow_eq_localArtinSymbol_iff j _).2 (h.mono fun m e => ⟨1, by rw [one_pow, Pi.div_apply, MonoidHom.map_div, e, div_self']⟩)

theorem prod_part {K ι : Type} [Field K] [NumberField K] {s : Finset ι} {T : Set (Pl K)} {f : ι → Pl K} (h : Set.BijOn f s T) (x : (Af K)ˣ) :
    ∏ i ∈ s, part {f i} x = part T x := by
  rw [← Finset.prod_image (f := fun v : Pl K => part {v} x) h.injOn, ← h.image_eq]
  exact idele_ext fun v => by simp

theorem rc_unram (x : F.IdeleSequence) (h : ∀ᶠ m in NatHyperfilter, x m ∈ SU (S.st m)) : rc S x = S.art (S.localArtinSymbol x) := by
  let y (v : F.Prime) : F.IdeleSequence := fun m => part {v.st m} (x m)
  have e : ∀ᶠ m in NatHyperfilter, (∏ v ∈ S.primes, y v) m = part (S.st m) (x m) := S.bijOn_st.mono fun m b => (Finset.prod_apply ..).trans (prod_part b _)
  rw [rc_congr S (y := ∏ v ∈ S.primes, y v) ((h.and e).mono fun m k => ⟨_, 1, k.1, by rw [k.2, MonoidHom.map_one, mul_one, part_mul_compl]⟩),
    localArtinSymbol_congr_part S (y := ∏ v ∈ S.primes, y v) (e.mono fun m k => by rw [k, part_part, Set.inter_self]), map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  have mem (m) := (isRec F m).mem (v.seq m) (x m)
  refine .trans (cl_ext S fun A _ f hf => ?_) ((congrArg S.art (S.localArtinSymbol_single v.seq x)).trans
    (S.artin_loc ((setSeq S v.seq).2 ((S.mem_st v).mono fun m k => k.2 hv)) (seq fun m => ⟨_, (mem m).2⟩) (Z.ofSeq_mem_D (.of_forall fun m => (mem m).1)))).symm
  obtain ⟨χ, -, e, k⟩ := exists_chr S hf
  filter_upwards [e (y v), k v.seq x] with m a b using a.symm.trans b

theorem rc_part (x : F.IdeleSequence) : rc S (fun m => part (S.st m) (x m)) = S.art (S.localArtinSymbol x) :=
  (rc_unram S _ (.of_forall fun _ => part_mem_sUnits _ _)).trans (congrArg _ (localArtinSymbol_congr_part S (.of_forall fun m => by rw [part_part, Set.inter_self])))

theorem unif_mem (w m) : unif ((F.prime w).st m) ∈ SU ((S.add w).st m) := fun v h => by
  rw [S.st_add] at h; rw [valuation_unif, if_neg fun e => h (.inl e)]

theorem isRecCl_rc : S.IsRecCl (rc S) where
  princ u := (rc_congr S (y := 1) (.of_forall fun m => ⟨1, u m, one_mem _, by rw [MonoidHom.map_one, mul_one, Pi.one_apply, one_mul]⟩)).trans (rc S).map_one
  unram := rc_unram S
  frob w hw φ hφ := by
    obtain ⟨ψ, hψ, e⟩ := (S.add w).exists_frobenius_localArtinSymbol_uniformiser w
    have := rc_unram (S.add w) (fun m => unif ((F.prime w).st m)) (.of_forall (unif_mem S w))
    rw [← e, (S.add w).artin_loc (S.mem_add_self w) ⟨ψ, hψ.mem⟩ hψ.mem_D] at this
    refine Eq.trans (b := S.toCl ⟨ψ, hψ.mem⟩) (QuotientGroup.eq.2 (S.clKer_anti (S.le_add w) (QuotientGroup.eq.1 this))) (inv_mul_eq_one.1 ?_)
    rw [← map_inv, ← map_mul]
    exact toCl_inertia hw (hψ.isFrob_iff.1 hφ).1

theorem exists_frob (c : S.LevelClassGroup) : ∃ w ∉ S, rc S (fun m => unif ((F.prime w).st m)) = c := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
  obtain ⟨q, o, -, -, n, e, -⟩ := chebotarev (K := F.K) S.isLevel.toIsPrimeSet g.2 Set.countable_empty
  have n : q.w ∉ S := one_smul (𝔾 p) q.w ▸ n 1
  refine ⟨_, n, ((isRecCl_rc S).frob q.w n ⟨_, o.isFrob.mem⟩ o.isFrob).trans (inv_mul_eq_one.1 ?_).symm⟩
  exact (cl_coe (S := S.set) (g⁻¹ * ⟨_, o.isFrob.mem⟩)).symm.trans (cl_eq_one_of_mem_ramKer e)

theorem exists_lim [Finite A] {j : ℕ} (hA : ∀ a : A, a ^ p ^ j = 1) {χ : ∀ m, (Af (F.StageField m))ˣ →* A} (h : ∀ᶠ m in NatHyperfilter, IsClassFn (S.st m) (χ m)) :
    ∃ f : S.LevelClassGroup →* A, ∀ x : F.IdeleSequence, ∀ᶠ m in NatHyperfilter, χ m (x m) = f (rc S x) := by
  let : TopologicalSpace A := ⊥
  have := discreteTopology_bot A
  obtain ⟨X⟩ := FixedSeq.nonempty (K := F.K) S.isLevel.toIsPrimeSet
  suffices k : ∀ᶠ m in NatHyperfilter, ∃ f : X.Cl' m →ₜ* A, ∀ x, χ m x = f (cl _ _ (ofAbsGaloisRat p (art F m x))) by
    obtain ⟨f, k⟩ := choose_ae k
    obtain ⟨g, e⟩ := X.exists_lim ⟨j, hA⟩ f
    exact ⟨g.toMonoidHom, fun x => (k.and (e _ (artin x).2)).mono fun m k => (k.1 _).trans (k.2.trans (congrArg g (cl_coe (artin x))))⟩
  filter_upwards [h, Z.IsFieldSeq.unique (L := F.K) (G₁ := fun m => (X.K' m).toSubgroup.comap (ofAbsGaloisRat p)) F.ofSeq_mem X.field,
    (setSeq S).unique (T' := fun m => Place.ofQ p ⁻¹' X.S' m) X.set] with m h eK eS
  obtain ⟨θ, c, unr, e⟩ := (isRec F m).gal _ _ h
  let π : (X.K' m).toSubgroup →ₜ* (F.field m).fixingSubgroup := ⟨((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _
    fun g => eK.le ((FixedSeq.ofAbsGaloisRat_mem (X.fixed m)).2 g.2), ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨f, k⟩ := Cl.exists_lift (S := X.S' m) (A := A) (fun a h => ⟨⟨⊥, isOpen_discrete _⟩, h, j, hA⟩) (.comp ⟨θ, c⟩ π) fun w hw g i => by
    by_cases fx : w.IsFixed
    · obtain ⟨v, -, ⟨a, ha, rfl⟩, -, b, -⟩ := fx.exists_qPlace
      exact unr v (fun h => hw (X.stable m a (X.fixed m a ha) _ (eS.le h))) (π g) (b.mapsTo i)
    · exact (congrArg θ (Subtype.ext (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia fx i) : π g = 1)).trans θ.map_one
  refine ⟨f, fun x => ?_⟩
  rw [cl_of_mem (K := (X.K' m).toSubgroup) (eK.ge (art F m x).2), k, e]
  exact congrArg θ (Subtype.ext (toAbsGaloisRat_ofAbsGaloisRat _).symm)

theorem open_pows (j : ℕ) : ∀ᶠ m in NatHyperfilter, ∀ᶠ x : (Af (F.StageField m))ˣ in nhds 1, ∃ y, y ^ p ^ j = part (S.st m) x := by
  obtain ⟨χ, h⟩ : ∃ χ, S.IsChrH (QuotientGroup.mk' (powMonoidHom (p ^ j) : S.H →* S.H).range) χ :=
    ⟨_, S.isChrH (smooth_mk (IsFiniteZpModule.isOpen_range_pow (p := p) S.H j))⟩
  have k : ∀ᶠ m in NatHyperfilter, ∀ x, χ m x = 1 → ∃ y, y ^ p ^ j = part (S.st m) x := Fld.eventually_forall fun x => Z.los_eventually_imp fun e =>
    let ⟨_, a, b⟩ := ((h.lim x).and e).exists; (S.exists_pow_eq_localArtinSymbol_iff j x).1 ((QuotientGroup.eq_one_iff _).1 (a.symm.trans b))
  exact k.mono fun m k => ((h.smooth m).eventually_eq 1).mono fun x e => k x (e.trans (χ m).map_one)

theorem rc_pow (j : ℕ) (x : F.IdeleSequence) : (∃ c, c ^ p ^ j = rc S x) ↔
    ∀ᶠ m in NatHyperfilter, ∃ (y u : (Af (F.StageField m))ˣ) (a : (F.StageField m)ˣ), IsSUnit (S.st m) u ∧ x m = y ^ p ^ j * princ a * part (S.st m)ᶜ u := by
  refine ⟨fun ⟨c, hc⟩ => by_contra fun no => ?_, fun h => ?_⟩
  swap
  · obtain ⟨y, h⟩ := choose_ae h
    exact ⟨_, ((rc_congr S (y := y ^ p ^ j) h).trans ((rc S).map_pow _ _)).symm⟩
  obtain ⟨A, _, _, hA, sep⟩ := exists_target (pow_pos hp.out.pos j)
  have key {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} {x : (Af K)ˣ} (o : ∀ᶠ x : (Af K)ˣ in nhds 1, ∃ y, y ^ p ^ j = part T x)
      (no : ¬ ∃ (y u : (Af K)ˣ) (a : Kˣ), IsSUnit T u ∧ x = y ^ p ^ j * princ a * part Tᶜ u) : ∃ χ : (Af K)ˣ →* A, IsClassFn T χ ∧ χ x ≠ 1 := by
    refine (sep ((powMonoidHom (p ^ j)).range ⊔ princ.range ⊔ (SU T).map (part Tᶜ)) (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_)
      (fun y => Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨y, rfl⟩)) x fun h => no ?_).imp fun χ ⟨a, b, c⟩ =>
        ⟨⟨a, fun _ u => b _ _ (Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨u, rfl⟩)), fun _ u h => b _ _ (Subgroup.mem_sup_right ⟨u, h, rfl⟩)⟩, c⟩
    · filter_upwards [o, (isOpen_sUnits T).mem_nhds (SU T).one_mem] with x a b
      exact Subgroup.mem_sup.2 ⟨_, Subgroup.mem_sup_left a, _, ⟨x, b, rfl⟩, part_mul_compl T x⟩
    · obtain ⟨_, k, _, ⟨u, hu, rfl⟩, e⟩ := Subgroup.mem_sup.1 h
      obtain ⟨_, ⟨y, rfl⟩, _, ⟨a, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 k
      exact ⟨y, u, a, hu, e.symm⟩
  obtain ⟨χ, h⟩ := choose_ae (((open_pows S j).and (Ultrafilter.eventually_not.2 no)).mono fun m h => key h.1 h.2)
  obtain ⟨f, e⟩ := exists_lim S hA (h.mono fun _ => And.left)
  obtain ⟨m, a, b⟩ := (h.and (e x)).exists
  exact a.2 (by rw [b, ← hc, f.map_pow, hA])

theorem isRecCl : S.IsRecCl S.recCl := Classical.epsilon_spec ⟨_, isRecCl_rc S⟩

theorem part_mem {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} (T' : Set (Pl K)) {x} (h : x ∈ SU T) : part T' x ∈ SU T :=
  fun v n => by rw [valuation_part, h v n, ite_self]

theorem hom_ext [TopologicalSpace A] [IsFiniteZpModule p A] {r r' : F.IdeleSequence →* A} (pr : ∀ u : ∀ m, (F.StageField m)ˣ, r (fun m => princ (u m)) = r' fun m => princ (u m))
    (su : ∀ x : F.IdeleSequence, (∀ᶠ m in NatHyperfilter, IsSUnit (S.st m) (x m)) → r x = r' x)
    (fr : ∀ w ∉ S, r (fun m => unif ((F.prime w).st m)) = r' fun m => unif ((F.prime w).st m)) : r = r' := MonoidHom.ext fun x => by
  obtain ⟨z, e, hz⟩ : ∃ z, rc S z = rc S x ∧ r z = r' z := let ⟨w, n, e⟩ := exists_frob S (rc S x); ⟨_, e, fr w n⟩
  suffices r (x / z) / r' (x / z) = 1 by rwa [r.map_div, r'.map_div, hz, div_eq_one, div_left_inj] at this
  have o : rc S (x / z) = 1 := by rw [MonoidHom.map_div, e, div_self']
  generalize x / z = x at o
  refine eq_one_of_pows fun j => ?_
  obtain ⟨y, h⟩ := choose_ae ((rc_pow S j x).1 ⟨1, by rw [o, one_pow]⟩)
  obtain ⟨u, h⟩ := choose_ae h
  obtain ⟨a, h⟩ := choose_ae h
  have k : ∀ᶠ m in NatHyperfilter, (x / (y ^ p ^ j * fun m => princ (a m))) m ∈ SU (S.st m) := h.mono fun m k => by
    rw [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, k.2, mul_div_cancel_left]; exact part_mem _ k.1
  have := su _ k
  rw [r.map_div, r'.map_div, div_eq_div_iff_div_eq_div, r.map_mul, r'.map_mul, pr, mul_div_mul_right_eq_div, r.map_pow, r'.map_pow, ← div_pow] at this
  exact ⟨_, this.symm⟩

theorem recCl_eq : S.recCl = rc S :=
  have a := isRecCl S; have b := isRecCl_rc S
  hom_ext S (fun u => (a.princ u).trans (b.princ u).symm) (fun x h => (a.unram x h).trans (b.unram x h).symm) fun w n =>
    let ⟨φ, h⟩ := w.exists_isFrob F.K; (a.frob w n ⟨φ, h.mem⟩ h).trans (b.frob w n ⟨φ, h.mem⟩ h).symm

end ArtinAllFields.Cx.GlobalReciprocity
