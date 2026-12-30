import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.NeighbourhoodDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
open scoped TensorProduct
namespace ArtinAllFields.EF.RankInduction₂.Ex.NeighbourhoodExistence
open IsLocalRing Function
variable {A T B H k : Type} [CommRing A] [CommRing T] [CommRing B] [CommRing H] [Field k] {f : A →+* B}

abbrev Stalk (J 𝔮 : Ideal T) [𝔮.IsPrime] : Type := Localization.AtPrime 𝔮 ⧸ J.map (algebraMap T (Localization.AtPrime 𝔮))

theorem local_quot [IsLocalRing A] {I : Ideal A} (h : I ≤ maximalIdeal A) : IsLocalRing (A ⧸ I) :=
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' h)
  .of_surjective' _ Ideal.Quotient.mk_surjective

theorem flat_quot (fl : f.Flat) {a : A →+* T} (s : Surjective a) {I : Ideal B} (e : (RingHom.ker a).map f = I) {g : T →+* B ⧸ I}
    (c : ∀ x, g (a x) = Ideal.Quotient.mk I (f x)) : g.Flat := by
  algebraize [f]
  obtain rfl : (RingHom.ker a).map (algebraMap A B) = I := e
  have := RingHom.flat_algebraMap_iff.2 (Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (RingHom.ker a)).toLinearEquiv)
  let E := RingHom.quotientKerEquivOfSurjective s
  convert RingHom.Flat.comp (f := E.symm.toRingHom) (.of_bijective E.symm.bijective) this using 1
  refine RingHom.ext (E.surjective.forall.2 fun x => .trans ?_ (congrArg (algebraMap _ _) (E.symm_apply_apply x).symm))
  exact Quotient.inductionOn x c

theorem flat_loc (M : Submonoid A) (L : Type) [CommRing L] [Algebra A L] [IsLocalization M L] (fl : f.Flat) (u : ∀ x ∈ M, IsUnit (f x)) :
    ∃ g : L →+* B, g.Flat ∧ ∀ x, g (algebraMap A L x) = f x := by
  obtain ⟨g, rfl⟩ : ∃ g : L →+* B, g.comp (algebraMap A L) = f := ⟨_, IsLocalization.lift_comp (M := M) fun x => u x x.2⟩
  let := g.toAlgebra; let := (g.comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L B := .of_algebraMap_eq' rfl
  exact ⟨g, (Module.flat_iff_of_isLocalization L M B).2 fl, fun _ => rfl⟩

theorem isLocalHom [IsLocalRing A] [IsLocalRing B] (e : (maximalIdeal A).map f = maximalIdeal B) : IsLocalHom f :=
  ⟨fun _ u => by_contra fun n => e.le (Ideal.mem_map_of_mem f n) u⟩

theorem injective [IsLocalRing A] [IsLocalRing B] (fl : f.Flat) (e : (maximalIdeal A).map f = maximalIdeal B) : Injective f := by
  algebraize [f]
  have : IsLocalHom (algebraMap A B) := isLocalHom e
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective A B

theorem regular [IsRegularLocalRing A] [IsLocalRing B] [IsNoetherianRing B] (fl : f.Flat) (e : (maximalIdeal A).map f = maximalIdeal B) : IsRegularLocalRing B := by
  algebraize [f]
  have : IsLocalHom (algebraMap A B) := isLocalHom e
  refine .of_spanFinrank_maximalIdeal_le B ((Nat.mono_cast (e ▸ Ideal.spanFinrank_map_le_of_fg f (maximalIdeal A).fg_of_isNoetherianRing)).trans ?_)
  rw [IsRegularLocalRing.spanFinrank_maximalIdeal, ← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B)]
  exact WithBot.coe_mono le_self_add

def Lifts (ρ : A →+* B) : Prop := ∀ (R : Type) [CommRing R] [ArtinSoluble.CA.IsCNL R] (a : A →+* R) (s : B →+* ResidueField R), IsLocalHom s →
  s.comp ρ = (residue R).comp a → ∃ f : B →+* R, f.comp ρ = a ∧ (residue R).comp f = s

theorem Lifts.comp {g : B →+* H} (h : Lifts f) (k : Lifts g) (_ : IsLocalHom g) : Lifts (g.comp f) := fun R _ _ a s l e => by
  obtain ⟨b, rfl, e'⟩ := h R a (s.comp g) inferInstance e
  obtain ⟨c, rfl, E⟩ := k R b s l e'.symm
  exact ⟨c, rfl, E⟩

theorem lifts_loc (M : Submonoid A) : Lifts (algebraMap A (Localization M)) := fun R _ _ a s _ e => by
  have u (m : M) : IsUnit (a m) := isUnit_of_map_unit (residue R) _ <| by
    rw [← RingHom.comp_apply, ← e]; exact (IsLocalization.map_units (Localization M) m).map s
  exact ⟨IsLocalization.lift u, IsLocalization.lift_comp u, IsLocalization.ringHom_ext M (by rw [RingHom.comp_assoc, IsLocalization.lift_comp, e])⟩

theorem lifts_compl [IsLocalRing B] [IsNoetherianRing B] : Lifts (algebraMap B (AdicCompletion (maximalIdeal B) B)) := fun R _ _ a s _ e => by
  have : IsLocalHom ((residue R).comp a) := by rw [← e]; infer_instance
  have := isLocalHom_of_comp a (residue R)
  have le (n : ℕ) : maximalIdeal B ^ n ≤ (maximalIdeal R ^ n).comap a := (Ideal.pow_right_mono (maximalIdeal_comap a).ge n).trans (Ideal.le_comap_pow a n)
  let q (n : ℕ) := (Ideal.quotientMap _ a (le n)).comp (AdicCompletion.evalₐ (maximalIdeal B) n).toRingHom
  obtain ⟨f, h⟩ : ∃ f : AdicCompletion (maximalIdeal B) B →+* R, ∀ n x, Ideal.Quotient.mk _ (f x) = q n x :=
    ⟨_, IsAdicComplete.mk_liftRingHom (maximalIdeal R) q fun {m n} l => RingHom.ext fun x => by
      obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective _ _ x
      simpa [q] using congrArg (Ideal.quotientMap _ a (le m)) (AdicCompletion.Ideal.mk_eq_mk _ l x)⟩
  have c (x) : f (algebraMap B _ x) = a x := (IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)).2 fun n => by
    rw [smul_eq_mul, Ideal.mul_top]
    exact (h n _).trans (congrArg (Ideal.quotientMap _ a (le n)) ((AdicCompletion.evalₐ (maximalIdeal B) n).commutes x))
  replace c : f.comp (algebraMap B _) = a := RingHom.ext c
  have : IsLocalHom f := ((local_hom_TFAE f).out 1 3).2 (by rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, c]; exact map_maximalIdeal_le a)
  have : ∀ x, ResidueField.lift ((residue R).comp f) x = ResidueField.lift s x :=
    ((AdicCompletion.residueField_map_bijective B).2.comp residue_surjective).forall.2 fun x => (congrArg (residue R) congr($c x)).trans congr($e.symm x)
  exact ⟨f, c, RingHom.ext fun x => this (residue _ x)⟩

open Polynomial in
theorem lifts_root [IsLocalRing A] {F : A[X]} (m : F.Monic) (sep : (F.map (residue A)).Separable) (_ : IsLocalHom (AdjoinRoot.of F)) : Lifts (AdjoinRoot.of F) := by
  intro R _ _ a s _ e
  obtain ⟨x, hx⟩ := residue_surjective (s (.root F))
  have v (P : A[X]) : residue R ((P.map a).eval x) = (P.map (residue A)).eval₂ (ResidueField.lift (s.comp (AdjoinRoot.of F))) (s (.root F)) := by
    rw [eval_map, hom_eval₂, eval₂_map, ResidueField.lift_comp_residue, e, hx]
  have z : residue R ((F.map a).eval x) = 0 := by rw [v, eval₂_map, ResidueField.lift_comp_residue, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  have d := sep.eval₂_derivative_ne_zero _ ((v F).symm.trans z)
  rw [derivative_map, ← v, ← derivative_map] at d
  obtain ⟨y, r, c⟩ := HenselianRing.is_henselian (I := maximalIdeal R) _ (m.map a) x ((residue_eq_zero_iff _).1 z) d.isUnit
  rw [IsRoot, eval_map] at r
  refine ⟨AdjoinRoot.lift a y r, AdjoinRoot.lift_comp_of r, AdjoinRoot.ringHom_ext (by rw [RingHom.comp_assoc, AdjoinRoot.lift_comp_of, e]) ?_⟩
  rw [RingHom.comp_apply, AdjoinRoot.lift_root, ← hx]; exact Ideal.Quotient.eq.2 c

variable (A k) in
open Polynomial in
theorem exists_lift [IsRegularLocalRing A] [Algebra (ResidueField A) k] [Module.Finite (ResidueField A) k] [Algebra.IsSeparable (ResidueField A) k] :
    ∃ (B : Type) (_ : CommRing B) (_ : ArtinSoluble.CA.IsCNL B) (f : A →+* B) (r : B →+* k), Lifts f ∧ f.Flat ∧ (maximalIdeal A).map f = maximalIdeal B ∧ Surjective r ∧
      ∀ a, r (f a) = algebraMap _ k (residue A a) := by
  obtain ⟨B, _, _, _, _, r, s, li, e, c⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Module.Finite A B) (_ : Module.Free A B) (r : B →+* k), Surjective r ∧
      (IsLocalHom (algebraMap A B) → Lifts (algebraMap A B)) ∧ RingHom.ker r ≤ (maximalIdeal A).map (algebraMap A B) ∧ ∀ a, r (algebraMap A B a) = algebraMap _ k (residue A a) := by
    have b := Field.powerBasisOfFiniteOfSeparable (ResidueField A) k
    have s := map_surjective (residue A) residue_surjective
    obtain ⟨F, e, -, m⟩ := lifts_and_degree_eq_and_monic (s _) (minpoly.monic b.isIntegral_gen)
    let r := AdjoinRoot.lift (f := F) ((algebraMap _ k).comp (residue A)) b.gen (by rw [← eval₂_map, e]; exact minpoly.aeval ..)
    have v (P) : r (.mk F P) = aeval b.gen (P.map (residue A)) := (AdjoinRoot.lift_mk ..).trans (eval₂_map ..).symm
    refine ⟨AdjoinRoot F, _, _, m.finite_adjoinRoot, m.free_adjoinRoot, r, fun x => ?_, lifts_root m (e ▸ Algebra.IsSeparable.isSeparable (ResidueField A) b.gen), fun P z => ?_, fun _ => AdjoinRoot.lift_of _⟩
    · obtain ⟨P, rfl⟩ := s.exists.1 (b.exists_eq_aeval' x); exact ⟨_, v P⟩
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective P
    obtain ⟨G, d⟩ := s.exists.1 (minpoly.dvd _ _ ((v P).symm.trans z))
    have : P - F * G ∈ RingHom.ker (mapRingHom (residue A)) := by simp [d, e]
    replace := Ideal.mem_map_of_mem (AdjoinRoot.mk F) this
    rwa [ker_mapRingHom, ker_residue, Ideal.map_map, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero] at this
  have le (M : Ideal B) (_ : M.IsMaximal) : (maximalIdeal A).map (algebraMap A B) ≤ M :=
    Ideal.map_le_of_le_comap (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)).ge
  have mx := RingHom.ker_isMaximal_of_surjective r s
  have : IsLocalRing B := .of_unique_max_ideal ⟨_, mx, fun M m => (mx.eq_of_le m.ne_top (e.trans (le M m))).symm⟩
  replace e := ((le _ mx).antisymm e).trans (eq_maximalIdeal mx)
  have : IsNoetherianRing B := .of_finite A B
  have fl : (algebraMap A B).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  have := regular fl e
  have := ArtinAllFields.RegularLocalRings.adicCompletion (maximalIdeal.isMaximal B).ne_top
  have := IsLocalHom.of_surjective r s
  obtain ⟨r', E⟩ : ∃ r' : AdicCompletion (maximalIdeal B) B →+* k, ∀ x, r' (algebraMap B _ x) = r x :=
    let E := RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective B)
    ⟨(ResidueField.lift r).comp (E.symm.toRingHom.comp (residue _)), fun x => congrArg (ResidueField.lift r) (E.symm_apply_apply (residue B x))⟩
  exact ⟨AdicCompletion (maximalIdeal B) B, inferInstance, ⟨⟩, (algebraMap B _).comp (algebraMap A B), r', (li (isLocalHom e)).comp lifts_compl inferInstance,
    fl.comp (RingHom.flat_algebraMap_iff.2 inferInstance),
    by rw [← Ideal.map_map, e, AdicCompletion.maximalIdeal_eq_map], s.forall.2 fun x => ⟨_, E x⟩, fun a => (E _).trans (c a)⟩

theorem exists_idem [IsNoetherianRing A] [Algebra A H] (M : Submonoid A) [IsLocalization M H] (s : Surjective (algebraMap A H)) :
    ∃ e, algebraMap A H e = 1 ∧ ∀ x, algebraMap A H x = 0 → e * x = 0 := by
  obtain ⟨n, x, E⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (RingHom.ker (algebraMap A H)).fg_of_isNoetherianRing
  choose m z using fun i => (IsLocalization.map_eq_zero_iff M H (x i)).1 (E.le (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨r, e⟩ := s.exists.1 (IsLocalization.map_units H (∏ i, m i)).exists_left_inv
  refine ⟨_, (map_mul ..).trans e, fun y k => (Submodule.span_le (p := LinearMap.ker (LinearMap.mulLeft A (r * _)))).2 (Set.range_subset_iff.2 fun i => ?_) (E.ge k)⟩
  exact zero_dvd_iff.1 (z i ▸ mul_dvd_mul_right ((map_dvd M.subtype (Finset.dvd_prod_of_mem m (Finset.mem_univ i))).mul_left r) (x i))

variable [Algebra A T]
open Algebra.TensorProduct

theorem factor [Algebra A B] [ArtinSoluble.CA.IsCNL B] [Module.Finite A T] (q : Ideal T) [q.IsPrime] [Algebra.IsUnramifiedAt A q] (r : B →ₐ[A] q.ResidueField) (s : Surjective r) :
    ∃ (H : Type) (_ : CommRing H) (F : B ⊗[A] T →+* H), F.Flat ∧ Surjective (F.comp includeLeftRingHom) ∧
      (∀ x, IsUnit (F x) ↔ productMap r (IsScalarTower.toAlgHom A T _) x ≠ 0) ∧ ∃ e, F e = 1 ∧ ∀ x, F x = 0 → e * x = 0 := by
  let φ := productMap r (IsScalarTower.toAlgHom A T _)
  have := RingHom.ker_isPrime φ
  let M := (RingHom.ker φ).primeCompl
  let H := Localization.AtPrime (RingHom.ker φ)
  have un (x) : IsUnit (algebraMap _ H x) ↔ φ x ≠ 0 := IsLocalization.AtPrime.isUnit_to_map_iff H (RingHom.ker φ) x
  have : IsNoetherianRing (B ⊗[A] T) := .of_finite B _
  suffices S : Surjective (algebraMap B H) from
    ⟨H, _, algebraMap _ H, RingHom.flat_algebraMap_iff.2 (IsLocalization.flat H M), S, un, exists_idem M (.of_comp (g := algebraMap B _) S)⟩
  have : IsLocalHom (algebraMap B H) := ⟨fun b u => (IsLocalHom.of_surjective r.toRingHom s).1 b (by simpa [φ] using (un (b ⊗ₜ 1)).1 u)⟩
  obtain ⟨j, hj⟩ : ∃ j : Localization.AtPrime q →ₐ[A] H, ∀ t, j (algebraMap T _ t) = algebraMap (B ⊗[A] T) H (1 ⊗ₜ t) :=
    ⟨IsLocalization.liftAlgHom (M := q.primeCompl) (f := (IsScalarTower.toAlgHom A (B ⊗[A] T) H).comp includeRight) fun t =>
      (un (1 ⊗ₜ t.1)).2 (by simpa [φ] using show t.1 ∉ q from t.2), IsLocalization.lift_eq _⟩
  have : Algebra.FormallyUnramified B H := Algebra.FormallyUnramified.iff_comp_injective.2 fun C _ _ I z a b e => by
    let := Algebra.compHom C (algebraMap A B)
    have : IsScalarTower A B C := .of_algebraMap_eq' rfl
    have : (a.restrictScalars A).comp j = (b.restrictScalars A).comp j := Algebra.FormallyUnramified.ext I ⟨2, z⟩ fun x => congr($e (j x))
    exact IsLocalization.algHom_ext M (ext (Subsingleton.elim ..) (AlgHom.ext fun t =>
      (congrArg a (hj t)).symm.trans (.trans congr($this (algebraMap T _ t)) (congrArg b (hj t)))))
  have mx := Algebra.FormallyUnramified.map_maximalIdeal (R := B) (S := H)
  have : IsHausdorff ((maximalIdeal B).map (algebraMap B H)) H := by rw [mx]; infer_instance
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal B) _ (Ideal.Quotient.mk_surjective.forall.2 fun x => ?_)
  obtain ⟨⟨a, m⟩, e⟩ := IsLocalization.surj M x
  obtain ⟨b, h⟩ := s (φ a / φ m)
  refine ⟨b, Ideal.Quotient.eq.2 ?_⟩
  rw [mx, ← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units H m), sub_mul, e, IsScalarTower.algebraMap_apply B (B ⊗[A] T) H, ← map_mul, ← map_sub]
  exact fun u => (un _).1 u (by rw [map_sub, map_mul, show φ (algebraMap B _ b) = r b by simp [φ], h, div_mul_cancel₀ _ m.2, sub_self])

theorem base [IsRegularLocalRing A] [Module.Finite A T] (q : Ideal T) [q.IsPrime] [CharZero q.ResidueField]
    (un : ∀ t ∈ q, ∃ u ∉ q, u * t ∈ (q.under A).map (algebraMap A T)) : Algebra.IsUnramifiedAt A q ∧ ∃ (B : Type) (_ : CommRing B) (_ : ArtinSoluble.CA.IsCNL B) (_ : Algebra A B)
      (r : B →ₐ[A] q.ResidueField), IsRegularLocalRing B ∧ Lifts (algebraMap A B) ∧ Module.Flat A B ∧ (q.under A).map (algebraMap A B) = maximalIdeal B ∧ Surjective r := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under A) q
  have := (algebraMap (q.under A).ResidueField q.ResidueField).charZero
  have U : Algebra.IsUnramifiedAt A q := (Algebra.isUnramifiedAt_iff_map_eq A (q.under A) q).2 ⟨inferInstance, by
    rw [IsScalarTower.algebraMap_eq A T, ← Ideal.map_map, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact (Ideal.map_mono Ideal.map_comap_le).antisymm (Ideal.map_le_of_le_comap fun t m => (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl _ _ t).2 (un t m))⟩
  have := ArtinAllFields.RegularLocalRings.isRegularRing A
  obtain ⟨B, _, c, f, r, li, fl, mx, s, e⟩ := exists_lift (Localization.AtPrime (q.under A)) q.ResidueField
  let i := (f.comp (algebraMap A _)).toAlgebra
  exact ⟨U, B, _, c, i, ⟨r, fun a => (e _).trans (IsScalarTower.algebraMap_apply A (q.under A).ResidueField _ a).symm⟩, regular fl mx, (lifts_loc _).comp li (isLocalHom mx),
    RingHom.Flat.comp (RingHom.flat_algebraMap_iff.2 inferInstance) fl, by rw [← mx, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]; rfl, s⟩

theorem main [IsRegularLocalRing A] {N 𝔮 : Ideal T} [Module.Finite A (T ⧸ N)] [𝔮.IsPrime] [CharZero (T ⧸ 𝔮)] (le : N ≤ 𝔮)
    (un : ∀ t ∈ 𝔮, ∃ u ∉ 𝔮, u * t ∈ N ⊔ (𝔮.under A).map (algebraMap A T)) : ∃ (B H : Type) (_ : CommRing B) (_ : CommRing H) (_ : ArtinSoluble.CA.IsCNL B) (ρ : A →+* B) (π : B →+* H)
      (g : _), IsRegularLocalRing B ∧ Lifts ρ ∧ IsNbhd (algebraMap A T) N 𝔮 ρ π g := by
  have S := Ideal.Quotient.mk_surjective (I := N)
  obtain ⟨q, _, rfl⟩ : ∃ q : Ideal (T ⧸ N), q.IsPrime ∧ q.comap (Ideal.Quotient.mk N) = 𝔮 := ⟨_, Ideal.map_isPrime_of_surjective S (by simpa), Ideal.comap_map_mk le⟩
  have : CharZero q.ResidueField := charZero_of_inj_zero fun n z => (Nat.cast_eq_zero (R := T ⧸ q.comap (Ideal.Quotient.mk N))).1 <|
    (Ideal.Quotient.eq_zero_iff_mem (a := (n : T))).2 ((Ideal.algebraMap_residueField_eq_zero (I := q)).1 ((map_natCast _ n).trans z))
  obtain ⟨_, B, _, c, _, r, reg, li, fl, mx, s⟩ := base (A := A) q <| S.forall.2 fun t m => S.exists.2 <| (un t m).imp fun u => And.imp_right fun m => by
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk N) m
    rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_map] at this
  obtain ⟨H, _, F, fl', su, u, e, one, z⟩ := factor q r s
  refine ⟨B, H, _, _, c, algebraMap A B, _, F.comp (includeRight.toRingHom.comp (Ideal.Quotient.mk N)), reg, li, ‹_›, fun a => congrArg F (includeRight.commutes a), su,
    RingHom.flat_algebraMap_iff.2 fl, mx, fun t => by simp [u], fun t m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m], ?_, su.forall.2 fun x => ?_, ?_⟩
  · let E := Algebra.TensorProduct.comm A (T ⧸ N) B
    convert (RingHom.Flat.comp (f := algebraMap (T ⧸ N) _) (g := E.toRingHom) (RingHom.flat_algebraMap_iff.2 inferInstance) (.of_bijective E.bijective)).comp fl' using 1
    exact Ideal.Quotient.ringHom_ext rfl
  · obtain ⟨a, b, m, e⟩ := (Ideal.Quotient.mk_surjective.comp S).exists₂.1 (IsFractionRing.div_surjective ((T ⧸ N) ⧸ q) (r x))
    have n : Ideal.Quotient.mk N b ∉ q := mt Ideal.Quotient.eq_zero_iff_mem.2 (nonZeroDivisors.ne_zero m)
    refine ⟨a, b, n, ?_⟩
    simp only [RingHom.comp_apply, ← F.map_mul, ← F.map_sub, u]
    simp [← e, n]
  obtain ⟨m, x, t, rfl⟩ := TensorProduct.exists_sum_tmul_eq e
  obtain ⟨t, rfl⟩ := S.comp_left t
  refine ⟨m, x, t, by simp only [RingHom.comp_apply, ← F.map_mul]; simpa using one, fun C _ π g c k a b e => ?_⟩
  let := (π.comp (algebraMap A B)).toAlgebra
  have := congrArg (productMap (R := A) ⟨π, fun _ => rfl⟩ ⟨Ideal.Quotient.lift N g k, c⟩) (z (1 ⊗ₜ Ideal.Quotient.mk N a - b ⊗ₜ 1) ((RingHom.sub_mem_ker_iff F).2 e))
  simp at this; exact this

end ArtinAllFields.EF.RankInduction₂.Ex.NeighbourhoodExistence
