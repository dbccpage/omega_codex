import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.GaloisOpenSubgroupFixing
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.Comparison
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CurveOverIntermediateField
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
def cv (E : IntermediateField K (Cl K)) (Z : ValuationSubringSet K) : AffineCurveCorrespondences.Cv K := ⟨E, {v | v.comap (algebraMap K E) ∈ Z}⟩
theorem gd (E : IntermediateField K (Cl K)) : AffineCurveCorrespondences.Gd (cv E Z).F (cv E Z).S s ↔ IsPlaceOff Z s := Iff.rfl
theorem cover_excludedPlaces_finite (E : IntermediateField K (Cl K)) [FiniteDimensional K E] (hZ : Z.Finite) : (cv E Z).S.Finite := by
  refine ((hZ.biUnion fun V _ => finite_places_above₅ _ E.fixingSubgroup_isOpen V).image fun o => o.out.comap (algebraMap E (Cl K))).subset fun v hv => ?_
  obtain ⟨w, rfl⟩ := ValuationSubringExistsOver.exists_over (Y := Cl K) v
  obtain ⟨a, ha, e⟩ := (mk_eq (s := w) (mk E.fixingSubgroup w)).1 rfl
  refine ⟨mk _ w, Set.mem_biUnion hv (by show below _ = _; rw [← e, below_act]; rfl), ?_⟩
  show ValuationSubring.comap _ _ = _
  rw [← e]; exact AffineCurveCorrespondences.comap_act_eq_of_mem_group (X := cv E Z) ⟨a, ha⟩ w
theorem exists_finite_separable_fixingSubgroup_eq (hH : IsOpenGaloisSubgroup₂ H) : ∃ E : IntermediateField K (Cl K), FiniteDimensional K E ∧ E.fixingSubgroup = H ∧ ∀ y ∈ E, IsSeparable K y := by
  obtain ⟨E, h1, rfl⟩ := exists_fixingSubgroup_eq_of_isOpen K H hH
  refine ⟨E ⊓ separableClosure K (Cl K), Module.Finite.of_injective (IntermediateField.inclusion inf_le_left).toLinearMap
    (IntermediateField.inclusion_injective inf_le_left), le_antisymm (fun g hg => ?_) (IntermediateField.fixingSubgroup_le inf_le_left), fun y h => h.2⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  obtain ⟨q, hq⟩ := ExpChar.exists (separableClosure K (Cl K))
  have := expChar_of_injective_algebraMap (algebraMap (separableClosure K (Cl K)) (Cl K)).injective q
  obtain ⟨k, y, e⟩ := IsPurelyInseparable.pow_mem (separableClosure K (Cl K)) q x
  apply iterateFrobenius_inj (Cl K) q k
  show g x ^ q ^ k = x ^ q ^ k
  rw [← map_pow]; exact hg _ ⟨pow_mem hx _, e ▸ y.2⟩
theorem mem_of_isSeparable_of_fixed (E : IntermediateField K (Cl K)) {y : Cl K} (h : IsSeparable K y) (h' : ∀ g : GK K, (∀ x ∈ E, g x = x) → g y = y) : y ∈ E := by
  have : IsAlgClosure E (Cl K) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) E⟩
  have hy : y ∈ separableClosure E (Cl K) := h.tower_top E
  have := (InfiniteGalois.mem_bot_iff_fixed (k := E) (⟨y, hy⟩ : separableClosure E (Cl K))).2 fun f => Subtype.ext
    ((AlgEquiv.liftNormal_commutes f (Cl K) ⟨y, hy⟩).symm.trans (h' ((f.liftNormal (Cl K)).restrictScalars K) fun x hx => (f.liftNormal (Cl K)).commutes ⟨x, hx⟩))
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 this
  obtain rfl : a.1 = y := congrArg Subtype.val ha
  exact a.2
theorem tw (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hn : 1 ≤ n) (hp : IsFrobeniusPowerOnConstants p F n) (hF : ∀ h, h ∈ H ↔ F * h * F⁻¹ ∈ H) :
    ∃ H', IsOpenGaloisSubgroup₂ H' ∧ F ∈ H' ∧ GeometricGaloisSubgroup₇ p H' = GeometricGaloisSubgroup₇ p H ∧ ∀ A, H ≤ A → F ∈ A → H' ≤ A := by
  have := chp hB
  have : CharP K p := (algebraMap K (Cl K)).charP (algebraMap K (Cl K)).injective p
  have : Fact p.Prime := ⟨hB.1⟩
  have cd : ∀ a, 1 ≤ a → Nat.card {x : Cl K // x ^ p ^ a = x} = p ^ a := fun a ha => AffineCurveCorrespondences.card_fixed_pow_prime_pow p a ha
  have fn : ∀ a, 1 ≤ a → Finite {x : Cl K // x ^ p ^ a = x} := fun a ha => Nat.finite_of_card_ne_zero ((cd _ ha).trans_ne (pow_ne_zero _ hB.1.ne_zero))
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (fi hH).index_ne_zero F
  have nm := Nat.mul_pos hn m0
  let B := fixingSubgroup (GK K) {x : Cl K | x ^ p ^ (n * m) = x}
  have mB : ∀ g, g ∈ B ↔ ∀ x : Cl K, x ^ p ^ (n * m) = x → g x = x := fun g => mem_fixingSubgroup_iff _
  have cB : ∀ a : GK K, ∀ g ∈ B, a * g * a⁻¹ ∈ B := fun a g hg => (mB _).2 fun x hx => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mB _).1 hg _ (by rw [← map_pow, hx]), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have gB : ∀ A, GeometricGaloisSubgroup₇ p A ≤ B := fun A g hg => (mB _).2 fun x hx => (mem_ge.1 hg).2 x ⟨_, nm, hx⟩
  have oB : IsOpen (B : Set (GK K)) := by
    have := fn _ nm
    convert isOpen_iInter_of_finite fun x : {x : Cl K // x ^ p ^ (n * m) = x} => Corestriction₂.ev x.1 {x.1}
    ext g; simp [mB]
  have fB : F ^ m ∈ B := (mB _).2 fun x hx => (actsAsFrobeniusPow_pow_mul hp m x ⟨_, nm, hx⟩).trans hx
  refine ⟨H ⊓ B ⊔ Subgroup.zpowers F, Subgroup.isOpen_mono le_sup_left (IsOpen.inter hH oB), Subgroup.mem_sup_right (Subgroup.mem_zpowers F),
    le_antisymm (fun g hg => ge_of hg ?_) fun g hg => ge_of hg (Subgroup.mem_sup_left ⟨hg.1, gB _ hg⟩),
    fun A h h' => sup_le (inf_le_left.trans h) (Subgroup.zpowers_le.2 h')⟩
  have k : g ∈ ((H ⊓ B ⊔ Subgroup.zpowers F : Subgroup (GK K)) : Set (GK K)) := hg.1
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ (Subgroup.zpowers_le.2 (Subgroup.mem_normalizer_iff.2 fun h =>
    and_congr (hF h) ⟨cB F h, fun e => by simpa [mul_assoc] using cB F⁻¹ _ e⟩))] at k
  obtain ⟨h, hh, _, ⟨k, rfl⟩, rfl⟩ := k
  have k1 : F ^ k ∈ B := (B.mul_mem_cancel_left hh.2).1 (gB _ hg)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (Int.natCast_ne_zero.2 m0.ne'))
  have r1 : r < m := by have := Int.emod_lt_of_pos k (Int.natCast_pos.2 m0); omega
  have e : F ^ k = (F ^ m) ^ (k / m) * F ^ r := by rw [← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add, ← hr, Int.mul_ediv_add_emod]
  simp only [e] at k1 ⊢
  replace k1 := (B.mul_mem_cancel_left (B.zpow_mem fB _)).1 k1
  obtain rfl : r = 0 := by
    by_contra r0
    have nr := Nat.mul_pos hn (Nat.pos_of_ne_zero r0)
    have := fn _ nr
    have := Nat.card_le_card_of_injective (Subtype.map (p := fun x : Cl K => x ^ p ^ (n * m) = x) (q := fun x => x ^ p ^ (n * r) = x) id fun x hx => by
      rw [id, ← actsAsFrobeniusPow_pow_mul hp r x ⟨_, nm, hx⟩, (mB _).1 k1 x hx]) (Subtype.map_injective _ Function.injective_id)
    rw [cd _ nm, cd _ nr, Nat.pow_le_pow_iff_right hB.1.one_lt] at this
    exact absurd (Nat.le_of_mul_le_mul_left this hn) r1.not_ge
  rw [pow_zero, mul_one]
  exact H.mul_mem hh.1 (H.zpow_mem hm _)
theorem nn (hB : IsFunctionFieldCharPrimeToEll l p ka K) (E : IntermediateField K (Cl K)) [FiniteDimensional K E] (U : Subgroup (GeometricGaloisSubgroup₇ p E.fixingSubgroup)) (ho : IsOpen (U : Set (GeometricGaloisSubgroup₇ p E.fixingSubgroup)))
    (hi : ∀ g : GeometricGaloisSubgroup₇ p E.fixingSubgroup, g.1 ∈ InertiaOff₂ Z → g ∈ U) (e : ℕ) (he : ∀ g, g ^ l ^ e ∈ U) (g : GeometricGaloisSubgroup₇ p E.fixingSubgroup) (hg : g.1 ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (cv E Z)) : g ∈ U := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  obtain ⟨O, o1, o2⟩ := isOpen_induced_iff.1 ho
  have o3 : ∀ x : GeometricGaloisSubgroup₇ p E.fixingSubgroup, x.1 ∈ O ↔ x ∈ U := fun x => Set.ext_iff.1 o2 x
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o1.inter E.fixingSubgroup_isOpen) ⟨(o3 1).2 U.one_mem, one_mem E.fixingSubgroup⟩
  have cj : ∀ h ∈ E.fixingSubgroup, ∀ x ∈ GeometricGaloisSubgroup₇ p E.fixingSubgroup, h * x * h⁻¹ ∈ GeometricGaloisSubgroup₇ p E.fixingSubgroup := fun h hh x hx =>
    conj_mem_geometricSubgroup_of_mem hx (mul_mem (mul_mem hh hx.1) (inv_mem hh))
  let A : Subgroup (GK K) := ⨅ h ∈ E.fixingSubgroup, (U.map (Subgroup.subtype _)).comap (MulAut.conj h).toMonoidHom
  have mA : ∀ x, x ∈ A ↔ ∀ h ∈ E.fixingSubgroup, ∃ u ∈ U, u.1 = h * x * h⁻¹ := fun x => by
    simp only [A, Subgroup.mem_iInf, Subgroup.mem_comap]; rfl
  have A1 : ∀ x ∈ A, ∃ u ∈ U, u.1 = x := fun x hx => by simpa using (mA x).1 hx 1 (one_mem _)
  have := hg (A ⊔ V.toSubgroup) (Subgroup.isOpen_mono le_sup_right V.isOpen)
    (sup_le (fun x hx => by obtain ⟨u, -, rfl⟩ := A1 x hx; exact u.2.1) fun x hx => (hV hx).2)
    (fun h hh u hu => by
      obtain ⟨a, ha, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hu
      rw [show h * (a * v) * h⁻¹ = h * a * h⁻¹ * (h * v * h⁻¹) by group]
      refine Subgroup.mul_mem_sup ((mA _).2 fun k hk => ?_) (V.isNormal'.conj_mem v hv h)
      rw [show k * (h * a * h⁻¹) * k⁻¹ = k * h * a * (k * h)⁻¹ by group]
      exact (mA a).1 ha _ (mul_mem hk hh))
    (fun w hw i h1 h2 => Subgroup.mem_sup_left ((mA _).2 fun k hk =>
      ⟨⟨_, cj k hk i (ge_in hB hw.1 h2 h1)⟩, hi _ (conj_mem_inertiaOff₃ Z i ⟨w, hw, h2⟩ k), rfl⟩))
    (fun h hh => ⟨e, Subgroup.mem_sup_left ((mA _).2 fun k hk => ⟨_, he ⟨_, cj k hk h (mem_ge.2 hh)⟩, by simp⟩)⟩)
  obtain ⟨a, ha, v, hv, e⟩ := Subgroup.mem_sup_of_normal_right.1 this
  obtain ⟨u, hu, rfl⟩ := A1 a ha
  refine (U.mul_mem_cancel_left (U.inv_mem hu)).1 ((o3 _).1 ?_)
  rw [Subgroup.coe_mul, ← e, Subgroup.coe_inv, inv_mul_cancel_left]
  exact (hV hv).1
variable [Fact p.Prime] [CharP K p] {E : IntermediateField K (Cl K)} {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (Cl K)]
  {S : Set (B.HPlace (kF (K := K) p) L)} {rs : (cv E Z).G →* RingAut (twT (kF (K := K) p) L (Cl K) l S)}
theorem exE (h : AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) L S rs) : ∃ M : IntermediateField K (Cl K), (∀ x, x ∈ M ↔ x ∈ (algebraMap L (Cl K)).range) ∧
    ∀ g : GK K, (∀ x ∈ M, g x = x) ↔ g ∈ GeometricGaloisSubgroup₇ p E.fixingSubgroup := by
  have k : ∀ x ∈ (E : Set (Cl K)) ∪ kSet (K := K) p, x ∈ (algebraMap L (Cl K)).fieldRange := fun x hx => h.2.1 ▸ Subfield.subset_closure hx
  refine ⟨(algebraMap L (Cl K)).fieldRange.toIntermediateField fun x => k _ (.inl (E.algebraMap_mem x)), fun _ => Iff.rfl, fun g => ⟨fun hg =>
    mem_ge.2 ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hg x (k x (.inl hx)), fun x hx => hg x (k x (.inr hx))⟩, ?_⟩⟩
  rintro hg _ ⟨r, rfl⟩
  exact AffineCurveCorrespondences.GeometricPartFixesCompositum.fixes_compositum_of_mem_geometricPart (X := cv E Z) h.2.1 ⟨g, hg.1⟩ (mem_ge.1 hg) r
theorem cjL (h : AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) L S rs) (w w' : ClosureValuationSubring K) : w.comap (algebraMap L (Cl K)) = w'.comap (algebraMap L (Cl K)) ↔
    ∃ g ∈ GeometricGaloisSubgroup₇ p E.fixingSubgroup, act g w = w' := by
  obtain ⟨M, m1, m2⟩ := exE h
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨g, a, b⟩ := valuationSubringsConjugate_holds K M w w' (by
      ext ⟨x, hx⟩
      obtain ⟨r, rfl⟩ := (m1 x).1 hx
      exact SetLike.ext_iff.1 e r)
    exact ⟨g, (m2 g).1 a, b⟩
  · rintro ⟨g, hg, rfl⟩
    ext r
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_act, (m2 _).2 (inv_mem hg) _ ((m1 _).2 ⟨r, rfl⟩)]
theorem exists_place_map_of_cover (h : AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) L S rs) : ∃ b : B.HPlace (kF (K := K) p) L ≃ {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p E.fixingSubgroup) // o.out ≠ ⊤},
    ∀ x, (b x).1.out.comap (algebraMap L (Cl K)) = x.1 ∧ (x ∈ S ↔ below (b x).1.out ∈ Z) := by
  let c : {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p E.fixingSubgroup) // o.out ≠ ⊤} → B.HPlace (kF (K := K) p) L := fun o => AffineCurveCorrespondences.placeUnderClosure h o.1.out (AffineCurveCorrespondences.comap_ne_top_of_ne_top o.2)
  have hc : Function.Bijective c := ⟨fun o o' e => Subtype.ext (o.1.out_eq.symm.trans ((mk_eq o'.1).2 ((cjL h _ _).1 (congrArg Subtype.val e)))), fun x => by
    obtain ⟨w, hw⟩ := ValuationSubringExistsOver.exists_over (Y := Cl K) x.1
    have e := ((cjL h _ _).2 ((mk_eq (s := w) (mk (GeometricGaloisSubgroup₇ p E.fixingSubgroup) w)).1 rfl)).symm.trans hw
    exact ⟨⟨mk (GeometricGaloisSubgroup₇ p E.fixingSubgroup) w, fun k => x.2.2 (by rw [← e, k]; rfl)⟩, Subtype.ext e⟩⟩
  refine ⟨(Equiv.ofBijective c hc).symm, fun x => ?_⟩
  have e := congrArg Subtype.val ((Equiv.ofBijective c hc).apply_symm_apply x)
  refine ⟨e, (h.2.2.2.2.2.1 _ x e).trans ?_⟩
  rw [gd, IsPlaceOff, not_and, not_not]
  exact ⟨fun k => k ((Equiv.ofBijective c hc).symm x).2, fun k _ => k⟩
theorem nn_ge (h : AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) L S rs) (g : (cv E Z).G) (hg : g.1 ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (cv E Z)) : g.1 ∈ GeometricGaloisSubgroup₇ p E.fixingSubgroup :=
  mem_ge.2 (AffineCurveCorrespondences.GeometricPartFixesCompositum.mem_geometricPart_of_fixes_compositum h.1 h.2.2.2.2.2.2.1 g fun r => by rw [(h.2.2.2.2.2.2.2.1 g).2 hg]; rfl)
theorem mem_nn_of_mem_fixingSubgroup_of_mem_iz (hg : g ∈ E.fixingSubgroup) (hi : g ∈ InertiaOff₂ Z) : g ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (cv E Z) :=
  fun _ _ _ _ hU _ => let ⟨w, a, b⟩ := hi; hU w a g hg b
theorem exists_restriction_to_towerGaloisGroup (h : AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) L S rs) (hT : AffineCurveCorrespondences.TowerTopologyClause p l (cv E Z) L S rs) : ∃ res : GeometricGaloisSubgroup₇ p E.fixingSubgroup →* towerGaloisGroup₂ (kF (K := K) p) L (Cl K) l S,
    Continuous res ∧ Function.Surjective res ∧ (∀ g y, (res g y : Cl K) = g.1 y) ∧ ∀ g, res g = 1 ↔ g.1 ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (cv E Z) := by
  have h7 := h.2.2.2.2.2.2.1
  let r : GeometricGaloisSubgroup₇ p E.fixingSubgroup → towerGaloisGroup₂ (kF (K := K) p) L (Cl K) l S := fun g => AffineCurveCorrespondences.towerElementOfGeometric h ⟨g.1, g.2.1⟩ (mem_ge.1 g.2)
  have e : ∀ g y, (r g y : Cl K) = g.1 y := fun g y => h7 _ _
  let res : GeometricGaloisSubgroup₇ p E.fixingSubgroup →* towerGaloisGroup₂ (kF (K := K) p) L (Cl K) l S := MonoidHom.mk' r fun a b => AlgEquiv.ext fun y => Subtype.ext (by
    rw [AlgEquiv.mul_apply, e, e, e]; rfl)
  refine ⟨res, continuous_of_continuousAt_one res ?_, fun σ => ?_, e, fun g => ?_⟩
  · rw [ContinuousAt, map_one]
    intro A hA
    obtain ⟨M, _, hM⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hA
    obtain ⟨U, u1, u2⟩ := hT.2 _ M.fixingSubgroup_isOpen
    rw [Filter.mem_map]
    refine Filter.mem_of_superset ((u1.preimage continuous_subtype_val).mem_nhds
      ((u2 1 (mem_ge.1 (one_mem _))).1 ⟨1, one_mem _, fun t => by rw [map_one]; rfl⟩)) fun g hg => ?_
    obtain ⟨σ, a, b⟩ := (u2 ⟨g.1, g.2.1⟩ (mem_ge.1 g.2)).2 hg
    exact hM ((AlgEquiv.ext b : res g = σ) ▸ a)
  · obtain ⟨g, hg⟩ := h.2.2.2.2.2.2.2.2.1 σ
    exact ⟨⟨g.1, mem_ge.2 (AffineCurveCorrespondences.GeometricPartFixesCompositum.mem_geometricPart_of_fixes_compositum h.1 h7 g fun r => by rw [hg]; exact σ.commutes r)⟩, AlgEquiv.ext hg⟩
  · rw [← h.2.2.2.2.2.2.2.1 ⟨g.1, g.2.1⟩]
    exact ⟨fun k => RingEquiv.ext (AlgEquiv.ext_iff.1 k), fun k => AlgEquiv.ext (RingEquiv.ext_iff.1 k)⟩
theorem isSeparable_of_mem_constants {x : Cl K} (hx : x ∈ kSet (K := K) p) : IsSeparable K x := by
  obtain ⟨n, hn, e⟩ := hx
  exact (galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))).of_dvd (minpoly.dvd K x (by simp [e]))
theorem fxL (h : AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) L S rs) (hE : ∀ y ∈ E, IsSeparable K y) (y : Cl K) :
    ProductFormulaTraceTheory.IsSeparableFixedBy (GeometricGaloisSubgroup₇ p E.fixingSubgroup) y ↔ y ∈ (algebraMap L (Cl K)).range := by
  obtain ⟨M, m1, m2⟩ := exE h
  refine ⟨fun k => (m1 y).1 (mem_of_isSeparable_of_fixed M k.1 fun g hg => k.2 g ((m2 g).1 hg)), fun k => ⟨?_, fun g hg => (m2 g).2 hg y ((m1 y).2 k)⟩⟩
  have : (algebraMap L (Cl K)).fieldRange ≤ (separableClosure K (Cl K)).toSubfield := h.2.1 ▸ Subfield.closure_le.2 fun x hx => hx.elim (hE x) isSeparable_of_mem_constants
  exact this k
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CurveOverIntermediateField
