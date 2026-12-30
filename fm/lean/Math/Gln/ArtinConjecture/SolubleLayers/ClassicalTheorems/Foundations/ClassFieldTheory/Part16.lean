import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part15
namespace ComplementsTheory
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {l : ℕ} {E : Dat l}
theorem eq_smul_of_placeLiesOver {σ : E.Γ} {v w : IdelicClassFields.Pl E.K} (h : Ov σ.1.toRingHom v w) : w = σ • v := by
  refine HeightOneSpectrum.ext ?_
  change _ = (v.asIdeal.comap (RingOfIntegers.mapRingHom (σ⁻¹).1.toRingHom))
  rw [← h, Ideal.comap_comap]
  have : (RingOfIntegers.mapRingHom σ.1.toRingHom).comp
      (RingOfIntegers.mapRingHom (σ⁻¹).1.toRingHom) = RingHom.id _ := by
    have : (σ * σ⁻¹).1 = 1 := by simp
    exact RingHom.ext fun x => RingOfIntegers.ext (congrArg (fun τ : RingAut E.K => τ (x : E.K)) this)
  rw [this, Ideal.comap_id]
variable (E) in
def ptK (Q : Ideal AlgebraicIntegers₂) (hQ : Q.IsMaximal) : IdelicClassFields.Pl E.K := (ptP E.K E.fd Q hQ).v
variable (E) in
theorem smul_pt (h : Gal E.F) (Q : Ideal AlgebraicIntegers₂) (hQ : Q.IsMaximal) :
    E.p h • ptK E Q hQ = ptK E ((h : G) • Q) (WeilGroupLocal.A.max_smul hQ _) :=
  (eq_smul_of_placeLiesOver (liesOver_of_smul_prime (x := ptP E.K E.fd Q hQ) (y := ptP E.K E.fd ((h : G) • Q) (WeilGroupLocal.A.max_smul hQ _))
    (E.p h).1.toRingHom (h : G) (fun a => E.p_val h a) rfl)).symm
variable (E) in
theorem pt_same {Q Q' : Ideal AlgebraicIntegers₂} (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal)
    (e : ptK E Q hQ = ptK E Q' hQ') : ∃ k ∈ Gal E.K, Q' = k • Q :=
  trans_primes E.K Q Q' (congrArg HeightOneSpectrum.asIdeal e)
variable (E) in
theorem pt_congr {Q Q' : Ideal AlgebraicIntegers₂} (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal) (e : Q = Q') :
    ptK E Q hQ = ptK E Q' hQ' := by subst e; rfl
theorem y_eq (P : E.T) : E.y P = ptK E P.1 (E.reps.1 P.1 P.2) := rfl
variable (E) in
def xF (P : E.T) : Pt := ptP E.F E.tr.1 P.1 (E.reps.1 P.1 P.2)
theorem baseLocalPoint_le (P : E.T) : (xF E P).FieldWithPlaceLe (E.x P) := ⟨E.gal.1, rfl⟩
theorem memD {P : E.T} {n : Gal E.F} : n ∈ E.D P ↔ (n : G) ∈ WW E.F P.1 := Iff.rfl
theorem mem_weil_of_mem_decomposition {P : E.T} {n : Gal E.F} (h1 : n ∈ E.D P) (h2 : E.p n = 1) : (n : G) ∈ (E.x P).W := by
  rw [(weil.sub _ _ (baseLocalPoint_le P)).1]
  exact ⟨h1, E.p_one.1 h2⟩
theorem weilGroup_le_gal_extensionField (P : E.T) : (E.x P).W ≤ Gal E.K := (weil.le _).2.trans loc_le
theorem mem_baseWeilGroup_of_mem_weilGroup (P : E.T) (g : G) (h : g ∈ (E.x P).W) : g ∈ WW E.F P.1 :=
  ((weil.sub _ _ (baseLocalPoint_le P)).1 ▸ h).1
theorem D_dec {P : E.T} {n : Gal E.F} (h : n ∈ E.D P) : (n : G) • P.1 = P.1 :=
  ((weil.le (xF E P)).2 (memD.1 h)).1
variable (O : Obj E)
theorem ρ_of (P : E.T) (n : Gal E.F) (h : (n : G) ∈ (E.x P).W) :
    O.ρ P n = ActionModule.mk _ (atI (E.y P) (localWeilReciprocity (E.x P) ⟨n, h⟩)⁻¹).2 := dif_pos h
theorem finiteIdeleAction_singleIdele (σ : E.Γ) {w w' : IdelicClassFields.Pl E.K} (ho : Ov σ.1.toRingHom w w') {f : AdicCompletionAt w →+* AdicCompletionAt w'}
    (hf : IsCompletionExtension σ.1.toRingHom f) (b : (AdicCompletionAt w)ˣ) : O.aJ σ (atI w b).2 = (atI w' (un f b)).2 := by
  obtain rfl := eq_smul_of_placeLiesOver ho
  have : ((1, O.aJ σ (atI w b).2) : IdeleGroup₂ E.K) = atI (σ • w) (un f b) := by
    refine idele_ext₂ (isLocalIdeleAt_localIdele _ _).1.symm fun u => ?_
    obtain ⟨u', rfl⟩ : ∃ u', u = σ • u' := ⟨σ⁻¹ • u, (smul_inv_smul σ u).symm⟩
    obtain ⟨f', hf'⟩ := (ovS E σ u').ex
    rw [finiteComponent_finiteIdeleAction O σ u' hf', one_at]
    by_cases e : u' = w
    · subst e
      rw [(isLocalIdeleAt_localIdele _ _).self, (isLocalIdeleAt_localIdele _ _).self, hf'.uniq hf]
    · rw [(isLocalIdeleAt_localIdele _ _).ne e, (isLocalIdeleAt_localIdele _ _).ne fun e' => e (MulAction.injective σ e'), map_one]
  exact congrArg Prod.snd this
theorem finiteIdeleAction_singleIdele_inv (σ : E.Γ) {w w' : IdelicClassFields.Pl E.K} (ho : Ov σ.1.toRingHom w w') {f : AdicCompletionAt w →+* AdicCompletionAt w'}
    (hf : IsCompletionExtension σ.1.toRingHom f) (b : (AdicCompletionAt w)ˣ) : O.aJ σ (atI w b⁻¹).2 = (atI w' (un f b)⁻¹).2 := by
  rw [finiteIdeleAction_singleIdele O σ ho hf, map_inv]
end ProjectiveDimensionLeOneAt
open ProjectiveDimensionLeOneAt
variable {l : ℕ}
theorem f_y_inj (E : Dat l) (_O : Obj E) : ∀ i i' (γ : E.Γ), γ • E.y i = E.y i' → i = i' := fun i i' γ e => by
  obtain ⟨h, rfl⟩ := E.p_surj γ
  rw [y_eq, y_eq, smul_pt] at e
  obtain ⟨k, hk, e2⟩ := pt_same E _ _ e
  exact Subtype.ext (E.reps.2 _ i.2 _ i'.2 ⟨k * h, mul_mem (gal_le hk) h.2, by rw [e2, mul_smul]⟩)
theorem f_stab (E : Dat l) (_O : Obj E) : ∀ i, MulAction.stabilizer E.Γ (E.y i) = (E.D i).map E.p := fun i => by
  ext γ
  obtain ⟨h, rfl⟩ := E.p_surj γ
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_map]
  constructor
  · intro e
    rw [y_eq, smul_pt] at e
    obtain ⟨k, hk, e2⟩ := pt_same E _ _ e
    have hm : k * (h : G) ∈ (xF E i).D := ⟨by
        change (k * (h : G)) • (xF E i).P = (xF E i).P; rw [mul_smul]; exact e2.symm,
      mul_mem (gal_le hk) h.2⟩
    obtain ⟨w, hw, hw2⟩ := weil.dense (xF E i) E.K inferInstance _ hm
    have wF : w ∈ Gal E.F := ((weil.le _).2.trans loc_le) hw
    refine ⟨⟨w, wF⟩, hw, ?_⟩
    have : E.p (⟨w, wF⟩⁻¹ * (⟨k, gal_le hk⟩ * h)) = 1 := E.p_one.2 hw2
    rw [map_mul, map_mul, (E.p_one (g := ⟨k, gal_le hk⟩)).2 hk, one_mul, map_inv, inv_mul_eq_one] at this
    exact this
  · rintro ⟨n, hn, e⟩
    rw [← e, y_eq, smul_pt]
    exact pt_congr E _ _ (D_dec hn)
theorem f_ρ_eqv (E : Dat l) (O : Obj E) : ∀ i, Eqv E.p (E.D i) (O.ρ i) := fun i => by
  refine ⟨fun n hn n' hn' h1 h2 => ?_, fun g hg n hn h1 => ?_⟩
  · have m1 := mem_weil_of_mem_decomposition hn h1
    have m2 := mem_weil_of_mem_decomposition hn' h2
    rw [ρ_of O i n m1, ρ_of O i n' m2, ρ_of O i _ (mul_mem m1 m2)]
    refine ActionModule.ext ?_
    have e : localWeilReciprocity (E.x i) ⟨((n * n' : Gal E.F) : G), mul_mem m1 m2⟩ =
        localWeilReciprocity (E.x i) ⟨n, m1⟩ * localWeilReciprocity (E.x i) ⟨n', m2⟩ := map_mul (localWeilReciprocity (E.x i)) ⟨n, m1⟩ ⟨n', m2⟩
    have key : ∀ a b : (AdicCompletionAt (E.y i))ˣ, (atI (E.y i) (a * b)⁻¹).2 =
        (atI (E.y i) a⁻¹).2 * (atI (E.y i) b⁻¹).2 := fun a b => by rw [mul_inv, map_mul]; rfl
    rw [ActionModule.val_add, ActionModule.val_mk, ActionModule.val_mk, ActionModule.val_mk, e]
    exact key _ _
  · have m1 := mem_weil_of_mem_decomposition hn h1
    have m2 : ((g * n * g⁻¹ : Gal E.F) : G) ∈ (E.x i).W :=
      mem_weil_of_mem_decomposition (mul_mem (mul_mem hg hn) (inv_mem hg)) (by simp [h1])
    rw [ρ_of O i n m1, ρ_of O i _ m2]
    refine ActionModule.ext ?_
    rw [ActionModule.val_smul, ActionModule.val_mk, ActionModule.val_mk]
    obtain ⟨F, t⟩ := exists_completion_transport (x := E.x i) (x' := E.x i) (σ := (E.p g).1) (s := (g : G))
      (fun a => E.p_val g a) (D_dec hg).symm
    obtain ⟨w', e1, e2⟩ := t.rc IdelicClassFields.classFieldTheoryStatements_holds ⟨n, m1⟩
    have e3 : w' = ⟨_, m2⟩ := Subtype.ext (by rw [e1]; rfl)
    have := finiteIdeleAction_singleIdele_inv O (E.p g) t.ov t.ex (localWeilReciprocity (E.x i) ⟨n, m1⟩)
    rw [← e3, e2]
    exact this.symm
theorem f_ρ_range (E : Dat l) (O : Obj E) :
    ∀ i a, O.pr (E.y i) a = a ↔ ∃ n ∈ E.D i, E.p n = 1 ∧ O.ρ i n = a := fun i a => by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := rec_surj IdelicClassFields.classFieldTheoryStatements_holds (E.x i) (evI (E.y i) (1, a.val))⁻¹
    have wK := weilGroup_le_gal_extensionField i w.2
    refine ⟨⟨w, gal_le wK⟩, mem_baseWeilGroup_of_mem_weilGroup i w w.2, E.p_one.2 wK, ?_⟩
    rw [ρ_of O i _ w.2]
    refine ActionModule.ext ?_
    rw [ActionModule.val_mk, ← h, O.hpr]
    exact congrArg (fun b => (atI (E.y i) b).2) ((congrArg (·⁻¹) hw).trans (inv_inv _))
  · rintro ⟨n, hn, h1, rfl⟩
    rw [ρ_of O i n (mem_weil_of_mem_decomposition hn h1)]
    refine ActionModule.ext ?_
    rw [O.hpr, ActionModule.val_mk, one_at, (isLocalIdeleAt_localIdele _ _).self]
theorem f_ρ_Φ (E : Dat l) (O : Obj E) : ∀ i, ∀ n ∈ E.D i, E.p n = 1 → O.Φ (O.ρ i n) = O.r n :=
  fun i n hn h1 => by
    have m := mem_weil_of_mem_decomposition hn h1
    rw [ρ_of O i n m, r_of O n (E.p_one.1 h1)]
    refine ActionModule.ext ?_
    rw [O.hΦ, ActionModule.val_mk, ActionModule.val_mk, one_at]
    have e : localArtinMap (E.x i) (localWeilReciprocity (E.x i) ⟨n, m⟩)⁻¹ = toAb (weilToDecomposition (E.x i) ⟨n, m⟩) := by
      rw [map_inv, localArtinMap_reciprocity_eq_toAb_inv IdelicClassFields.classFieldTheoryStatements_holds, toAb_inv, inv_inv]
    exact (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr E.K).2.1 _ _ _ (E.x i).ov _ _ _ (isLocalIdeleAt_localIdele _ _) e
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {l : ℕ} {E : Dat l}
def GaloisPreimage (S : Subgroup E.Γ) : Subgroup G where
  carrier := {g | ∃ h : g ∈ Gal E.F, E.p ⟨g, h⟩ ∈ S}
  one_mem' := ⟨one_mem _, by convert S.one_mem using 1; exact map_one E.p⟩
  mul_mem' := fun {a b} ⟨h1, s1⟩ ⟨h2, s2⟩ => ⟨mul_mem h1 h2, by
    convert S.mul_mem s1 s2 using 1; exact map_mul E.p ⟨a, h1⟩ ⟨b, h2⟩⟩
  inv_mem' := fun {a} ⟨h1, s1⟩ => ⟨inv_mem h1, by
    convert S.inv_mem s1 using 1; exact map_inv E.p ⟨a, h1⟩⟩
theorem gal_extensionField_le_galoisPreimage (S : Subgroup E.Γ) : Gal E.K ≤ GaloisPreimage S := fun g hg =>
  ⟨gal_le hg, by rw [(E.p_one (g := ⟨g, gal_le hg⟩)).2 hg]; exact S.one_mem⟩
theorem isClosed_galoisPreimage (S : Subgroup E.Γ) : IsClosed (GaloisPreimage S : Set G) :=
  haveI := E.fd
  Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (gal_extensionField_le_galoisPreimage S) (isOpen_Gal E.K))
def SubgroupFixedField₂ (S : Subgroup E.Γ) : Fld := IntermediateField.fixedField (GaloisPreimage S)
theorem gal_subgroupFixedField (S : Subgroup E.Γ) : Gal (SubgroupFixedField₂ S) = GaloisPreimage S :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨GaloisPreimage S, isClosed_galoisPreimage S⟩
theorem subgroupFixedField_le (S : Subgroup E.Γ) : SubgroupFixedField₂ S ≤ E.K := fun a ha =>
  mem_of_fixed fun g hg => ha ⟨g, gal_extensionField_le_galoisPreimage S hg⟩
theorem finiteDimensional_subgroupFixedField (S : Subgroup E.Γ) : FiniteDimensional ℚ (SubgroupFixedField₂ S) :=
  haveI := E.fd
  FiniteDimensional.of_injective (IntermediateField.inclusion (subgroupFixedField_le S)).toLinearMap
    (IntermediateField.inclusion (subgroupFixedField_le S)).injective
theorem coe_mem_galoisPreimage_iff {S : Subgroup E.Γ} {g : Gal E.F} : (g : G) ∈ GaloisPreimage S ↔ E.p g ∈ S :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨g.2, h⟩⟩
def xs (S : Subgroup E.Γ) (w : IdelicClassFields.Pl E.K) : Pt :=
  ptP (SubgroupFixedField₂ S) (finiteDimensional_subgroupFixedField S) (ptV E.K w).P (ptV E.K w).max
theorem fixedFieldPoint_le (S : Subgroup E.Γ) (w : IdelicClassFields.Pl E.K) : (xs S w).FieldWithPlaceLe (ptV E.K w) := ⟨subgroupFixedField_le S, rfl⟩
theorem mem_fixedFieldPoint_decomposition_iff (S : Subgroup E.Γ) (w : IdelicClassFields.Pl E.K) {g : G} :
    g ∈ (xs S w).D ↔ g ∈ Dec (ptV E.K w).P ∧ g ∈ GaloisPreimage S := by
  change g ∈ Dec _ ⊓ Gal (SubgroupFixedField₂ S) ↔ _
  rw [gal_subgroupFixedField]; rfl
theorem fixedFieldPoint_conj_mem_decomposition (S : Subgroup E.Γ) (w : IdelicClassFields.Pl E.K) :
    ∀ g ∈ (xs S w).D, ∀ h ∈ (ptV E.K w).D, g * h * g⁻¹ ∈ (ptV E.K w).D := fun g hg h hh => by
  obtain ⟨g1, ⟨gF, -⟩⟩ := (mem_fixedFieldPoint_decomposition_iff S w).1 hg
  exact ⟨(Dec _).mul_mem ((Dec _).mul_mem g1 hh.1) ((Dec _).inv_mem g1), E.gal.2 g gF h hh.2⟩
theorem placeOfPrime_localPoint (w : IdelicClassFields.Pl E.K) : ptK E (ptV E.K w).P (ptV E.K w).max = w :=
  HeightOneSpectrum.ext (ptV E.K w).ov
theorem out_w {w : IdelicClassFields.Pl E.K} (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) : Out E.F E.T (ptV E.K w).P :=
  fun P' hP' ⟨g, hg, e⟩ => hw ⟨P', hP'⟩ (E.p ⟨g, hg⟩) (by
    rw [y_eq, smul_pt]
    refine Eq.trans ?_ (placeOfPrime_localPoint w)
    exact pt_congr E _ _ e.symm)
theorem fixedFieldPoint_inertia_le_decomposition (S : Subgroup E.Γ) {w : IdelicClassFields.Pl E.K} (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) :
    InertiaSubgroupOver (xs S w).k (xs S w).P ≤ (ptV E.K w).D := fun g ⟨g1, g2⟩ => by
  have gF : g ∈ Gal E.F := ((gal_subgroupFixedField S ▸ g2 : g ∈ GaloisPreimage S)).1
  exact ⟨Ine_le_Dec _ g1, E.unr _ (ptV E.K w).max (out_w hw) ⟨g1, gF⟩⟩
theorem exists_decomposition_lift_of_le_stabilizer (S : Subgroup E.Γ) {w : IdelicClassFields.Pl E.K} (hS : S ≤ MulAction.stabilizer E.Γ w) {σ : E.Γ}
    (hσ : σ ∈ S) : ∃ d : Gal E.F, (d : G) ∈ (xs S w).D ∧ E.p d = σ := by
  obtain ⟨h, rfl⟩ := E.p_surj σ
  have e : E.p h • w = w := hS hσ
  rw [← placeOfPrime_localPoint w, smul_pt] at e
  obtain ⟨k, hk, e2⟩ := pt_same E _ _ e
  let d : Gal E.F := ⟨k, gal_le hk⟩ * h
  have pd : E.p d = E.p h := by
    rw [map_mul, (E.p_one (g := ⟨k, gal_le hk⟩)).2 hk, one_mul]
  refine ⟨d, (mem_fixedFieldPoint_decomposition_iff S w).2 ⟨?_, coe_mem_galoisPreimage_iff.2 (pd ▸ hσ)⟩, pd⟩
  change (k * (h : G)) • (ptV E.K w).P = (ptV E.K w).P
  rw [mul_smul]; exact e2.symm
theorem placeLiesOver_self_of_smul_eq {σ : E.Γ} {w : IdelicClassFields.Pl E.K} (h : σ • w = w) : Ov σ.1.toRingHom w w := by
  have := ovS E σ w
  rwa [h] at this
theorem eq_one_of_valuation_pow_eq_one {a : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = 1) : a = 1 := by
  induction a using WithZero.recZeroCoe with
  | zero => rw [zero_pow hn] at h; exact absurd h zero_ne_one
  | coe k =>
    rw [← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at h
    rw [← WithZero.coe_one, WithZero.coe_inj]
    have : n • Multiplicative.toAdd k = 0 := by rw [← toAdd_pow, h]; rfl
    rw [smul_eq_zero] at this
    rcases this with h0 | h0
    · exact absurd h0 hn
    · exact Multiplicative.toAdd.injective (h0.trans rfl)
theorem cont_iso {w : IdelicClassFields.Pl E.K} (f : AdicCompletionAt w →+* AdicCompletionAt w) (h : ∀ b, Valued.v (f b) = Valued.v b) :
    Continuous f := by
  refine continuous_of_continuousAt_zero f fun s hs => ?_
  rw [map_zero] at hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
  exact Filter.mem_map.2 (Valued.mem_nhds_zero.2 ⟨γ, fun x hx => hγ (by
    simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
    rw [h]; exact hx)⟩)
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter IdelicClassFields.D
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
variable {l : ℕ} {E : Dat l} (O : Obj E) {S : Subgroup (Gal E.F)} {E' : Fld}
  (hE' : Gal E' = S.map (Gal E.F).subtype) [NumberField E'] (hS : E.p.ker ≤ S)
lemma finiteComponent_action_of_smul_eq {σ : E.Γ} {w : IdelicClassFields.Pl E.K} (h : σ • w = w) {f : AdicCompletionAt w →+* AdicCompletionAt w} (hf : IsCompletionExtension σ.1.toRingHom f)
    (a : E.FiniteIdeles) : evI w (1, O.aJ σ a) = un f (evI w (1, a)) := by
  rw [O.haJ]; exact ideleComponent_ideleInclusion (ProjectiveDimensionLeOneAt.placeLiesOver_self_of_smul_eq h) hf _
include hE' hS
lemma loc_desc (j : ActionModule O.aJ) (hj : ∀ s ∈ S, o (E.p s) • j = j) (v : IdelicClassFields.Pl E') {w : IdelicClassFields.Pl E.K}
    (hw : w ∈ placesOver₂ (le_K hE' hS) v) :
    ∃ z : (AdicCompletionAt v)ˣ, un (exT (c := (IntermediateField.inclusion (le_K hE' hS)).toRingHom) ⟨w, hw⟩) z =
      evI w (1, j.val) := by
  set hle := le_K hE' hS
  let x := mid hle hw
  let y := ptV E.K w
  have le : x.FieldWithPlaceLe y := mid_le hle hw
  let f : x.K →+* y.K := exT (c := (IntermediateField.inclusion hle).toRingHom) ⟨w, hw⟩
  have hf : x.IsExt y f := (isExt_iff le.1).2 (isCompletionExtension_placesAboveAlong _)
  have xD : ∀ d : x.D, (d : G) ∈ Dec y.P ∧ (d : G) ∈ Gal E' := fun d => d.2
  have nrm' : ∀ g ∈ x.D, ∀ h ∈ y.D, g * h * g⁻¹ ∈ y.D := fun g hg h hh =>
    ⟨(Dec _).mul_mem ((Dec _).mul_mem hg.1 hh.1) ((Dec _).inv_mem hg.1), nrm hE' g hg.2 h hh.2⟩
  obtain ⟨hG, r, rs, rk, rv, rc⟩ := IdelicClassFields.locGal x y le nrm' f hf
  let _ := f.toAlgebra
  have e := (isExt_iff le.1).1 hf
  have := e.smul
  have := e.fin
  set c := evI w (1, j.val)
  have fix : ∀ τ : (y.K ≃ₐ[x.K] y.K), τ c.val = c.val := fun τ => by
    obtain ⟨d, rfl⟩ := rs τ
    have dF : (d : G) ∈ Gal E.F := gal_intermediate_le_gal_baseField hE' (xD d).2
    let s : Gal E.F := ⟨d, dF⟩
    have sS : s ∈ S := (coe_mem_gal_iff_mem_subgroup hE' s).1 (xD d).2
    have hσw : E.p s • w = w := by
      have := ProjectiveDimensionLeOneAt.smul_pt E s y.P y.max
      rw [ProjectiveDimensionLeOneAt.placeOfPrime_localPoint] at this
      rw [this]
      exact (ProjectiveDimensionLeOneAt.pt_congr E _ _ (xD d).1).trans (ProjectiveDimensionLeOneAt.placeOfPrime_localPoint w)
    have hex : IsCompletionExtension (E.p s).1.toRingHom (r d).toAlgHom.toRingHom :=
      ⟨ProjectiveDimensionLeOneAt.cont_iso (E := E) _ (rv d), fun a => rc d a _ (E.p_val s a)⟩
    have h1 := finiteComponent_action_of_smul_eq O hσw hex j.val
    have h2 : O.aJ (E.p s) j.val = j.val := by
      have := congrArg ActionModule.val (hj s sS)
      rwa [ActionModule.val_smul] at this
    rw [h2] at h1
    exact (congrArg Units.val h1).symm
  obtain ⟨z0, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := x.K) (E := y.K) c.val).2 fix
  have z0 : z0 ≠ 0 := by rintro rfl; rw [map_zero] at hz; exact c.ne_zero hz.symm
  exact ⟨Units.mk0 _ z0, Units.ext hz⟩
theorem desc (j : ActionModule O.aJ) (hj : ∀ s ∈ S, o (E.p s) • j = j) : ∃ a : IdeleGroup₂ E', a.1 = 1 ∧
    (io (IntermediateField.inclusion (le_K hE' hS)).toRingHom a).2 = j.val := by
  set hle := le_K hE' hS
  set c := (IntermediateField.inclusion hle).toRingHom
  have exw : ∀ v : IdelicClassFields.Pl E', ∃ w, w ∈ placesOver₂ hle v := fun v => by
    obtain ⟨w, hw⟩ := exists_place_over₄ c v
    exact ⟨w, F.mem_placesAboveAlong_iff.2 hw⟩
  choose W hW using exw
  choose z hz using fun v => loc_desc O hE' hS j hj v (hW v)
  have hT : {w : IdelicClassFields.Pl E.K | Valued.v (evI w (1, j.val) : AdicCompletionAt w) ≠ 1}.Finite :=
    (FiniteAdeleRing.isUnit_iff.1 j.val.isUnit).2
  have Winj : Function.Injective W := fun v v' e => by
    have h1 := F.mem_placesAboveAlong_iff.1 (hW v)
    have h2 := F.mem_placesAboveAlong_iff.1 (hW v')
    rw [e] at h1
    exact HeightOneSpectrum.ext (h1.symm.trans h2)
  have h1 : ∀ᶠ v in Filter.cofinite, Valued.v ((z v : AdicCompletionAt v)) = 1 := by
    refine (hT.preimage Winj.injOn).subset fun v hv => ?_
    intro e
    apply hv
    obtain ⟨n, hn, he⟩ := (isCompletionExtension_placesAboveAlong (c := c) ⟨W v, hW v⟩).val (F.mem_placesAboveAlong_iff.1 (hW v))
    have hzv := congrArg (fun t : (AdicCompletionAt (W v))ˣ => Valued.v (t : AdicCompletionAt (W v))) (hz v)
    change Valued.v (exT (c := c) ⟨W v, hW v⟩ (z v : AdicCompletionAt v)) = _ at hzv
    rw [he, e] at hzv
    exact ProjectiveDimensionLeOneAt.eq_one_of_valuation_pow_eq_one hn hzv
  obtain ⟨y, hy⟩ := exists_unit (E := E') (fun v => (z v : AdicCompletionAt v)) (fun v => (z v).ne_zero) h1
  refine ⟨(1, y), rfl, ?_⟩
  have key : ∀ v u (h : Ov c v u), evI u (io c (1, y)) = evI u (1, j.val) := by
    intro v u h
    obtain ⟨fu, hfu⟩ := h.ex
    rw [ideleComponent_ideleInclusion h hfu]
    have ev : evI v ((1, y) : IdeleGroup₂ E') = z v := Units.ext (hy v)
    rw [ev]
    have hu : u ∈ placesOver₂ hle v := F.mem_placesAboveAlong_iff.2 h
    obtain ⟨g, hg, eg⟩ := trans_primes E' (ptV E.K (W v)).P (ptV E.K u).P
      ((under_eq_asIdeal_of_mem_placesOver hle (hW v)).trans (under_eq_asIdeal_of_mem_placesOver hle hu).symm)
    let s : Gal E.F := ⟨g, gal_intermediate_le_gal_baseField hE' hg⟩
    have sS : s ∈ S := (coe_mem_gal_iff_mem_subgroup hE' s).1 hg
    have hσ : E.p s • W v = u := by
      have := ProjectiveDimensionLeOneAt.smul_pt E s (ptV E.K (W v)).P (ptV E.K (W v)).max
      rw [ProjectiveDimensionLeOneAt.placeOfPrime_localPoint] at this
      rw [this]
      exact (ProjectiveDimensionLeOneAt.pt_congr E _ _ eg.symm).trans (ProjectiveDimensionLeOneAt.placeOfPrime_localPoint u)
    obtain ⟨fσ, hfσ⟩ := (ProjectiveDimensionLeOneAt.ovS E (E.p s) (W v)).ex
    have h3 := ProjectiveDimensionLeOneAt.finiteComponent_finiteIdeleAction O (E.p s) (W v) hfσ j.val
    have h2 : O.aJ (E.p s) j.val = j.val := by
      have := congrArg ActionModule.val (hj s sS)
      rwa [ActionModule.val_smul] at this
    rw [h2] at h3
    have hcomp : (E.p s).1.toRingHom.comp c = c := RingHom.ext fun t => Subtype.ext (by
      change (((E.p s).1 (c t) : E.K) : Qb) = ((c t : E.K) : Qb)
      rw [E.p_val]; exact mem_Gal.1 hg _ t.2)
    have hex := hfσ.comp (isCompletionExtension_placesAboveAlong (c := c) ⟨W v, hW v⟩)
    rw [hcomp] at hex
    subst hσ
    rw [h3, ← hz v, IsCompletionExtension.uniq hfu hex]
    rfl
  exact congrArg Prod.snd (idele_ext₂ (ideleInclusion_fst _) fun u => key _ u (liesOver_placeUnder c u))
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter IdelicClassFields.D
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
theorem h90 {K Δ : Type} [Field K] [Group Δ] [Fintype Δ] (ι : Δ →* RingAut K) (hι : Function.Injective ι)
    (B : Δ → Kˣ) (hB : ∀ σ τ, B (σ * τ) = B σ * Units.map (ι σ).toMonoidHom (B τ)) :
    ∃ W : Kˣ, ∀ σ, B σ = Units.map (ι σ).toMonoidHom W / W := by
  have li : LinearIndependent K (fun σ : Δ => ((ι σ).toMonoidHom : K → K)) :=
    (linearIndependent_monoidHom K K).comp (fun σ => (ι σ).toMonoidHom) fun σ τ e =>
      hι (RingEquiv.ext fun a => DFunLike.congr_fun e a)
  obtain ⟨z, hz⟩ : ∃ z, ∑ σ, (B σ : K) * ι σ z ≠ 0 := by
    by_contra h
    push Not at h
    have := (Fintype.linearIndependent_iff.1 li) (fun σ => (B σ : K)) (funext fun a => by
      simpa [Finset.sum_apply] using h a) 1
    exact (B 1).ne_zero this
  set s := ∑ σ, (B σ : K) * ι σ z
  have key : ∀ τ, ι τ s * B τ = s := fun τ => by
    simp only [s, map_sum, map_mul, Finset.sum_mul]
    refine (Fintype.sum_bijective (τ * ·) (Group.mulLeft_bijective τ) _ _ fun σ => ?_)
    have := congrArg Units.val (hB τ σ)
    simp only [Units.val_mul, Units.coe_map] at this
    rw [this, map_mul]
    change _ = _ * (ι τ * ι σ) z
    simp [mul_comm, mul_left_comm, mul_assoc]
  refine ⟨(Units.mk0 s hz)⁻¹, fun τ => Units.ext ?_⟩
  have h1 := key τ
  have hs : ι τ s ≠ 0 := by simpa using hz
  simp only [Units.val_div_eq_div_val, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
  change (B τ : K) = ι τ s⁻¹ / s⁻¹
  rw [map_inv₀, inv_div_inv, eq_div_iff hs, mul_comm]; exact h1
variable {l : ℕ} {E : Dat l} (O : Obj E)
lemma exists_eq_add_nsmul_of_mem_ker {n : ℕ} (hn : 0 < n) (b : ActionModule O.aJ) (h : O.Φ b = 0) : ∃ a b', O.Φ b' = 0 ∧ b = O.κ a + n • b' := by
  have h1 : globalArtinMap E.K (1, b.val) = 1 := by rw [← O.hΦ, h]; rfl
  obtain ⟨u, e, ⟨e1, e2⟩, e3, e4⟩ := exists_finitePart_eq_principal_mul_pow (noReal E) hn h1
  refine ⟨ActionModule.mk _ u, jm E O e, ActionModule.ext (by rw [val_Φ, e3]; rfl), ActionModule.ext ?_⟩
  rw [ActionModule.val_add, ActionModule.val_nsmul, O.hκ]
  exact congrArg Prod.snd e4
lemma mem_range_of_nsmul_mem_range {n : ℕ} (hn : 0 < n) (b : ActionModule O.aJ) (a) (h : O.Φ b = 0) (e : n • b = O.κ a) : ∃ a', O.κ a' = b := by
  have h1 : globalArtinMap E.K (1, b.val) = 1 := by rw [← O.hΦ, h]; rfl
  have e2 : (n • b).val = (O.κ a).val := congrArg ActionModule.val e
  rw [ActionModule.val_nsmul, O.hκ] at e2
  obtain ⟨u, hu⟩ := exists_finitePart_eq_principal_of_pow_eq (noReal E) (l := n) hn h1 (a := a.val) (Prod.ext (by simp [fp_apply]) (by
    simpa [fp_apply] using e2))
  exact ⟨ActionModule.mk _ u, ActionModule.ext (by rw [O.hκ]; exact (congrArg Prod.snd hu).symm)⟩
theorem h1_kill (Δ : Subgroup E.Γ) (c : Δ → ActionModule O.aJ) (hc : ∀ σ τ, c (σ * τ) = c σ + o (σ : E.Γ) • c τ)
    (hΦ : ∀ σ, O.Φ (c σ) = 0) : ∃ k, O.Φ k = 0 ∧ ∀ σ : Δ, c σ = o (σ : E.Γ) • k - k := by
  have : Fintype Δ := Fintype.ofFinite _
  set n := Fintype.card Δ
  have hn : 0 < n := Fintype.card_pos
  set d := ∑ τ, c τ
  have hd : ∀ σ : Δ, o (σ : E.Γ) • d = d - n • c σ := by
    intro σ
    rw [Finset.smul_sum]
    have : ∀ τ : Δ, o (σ : E.Γ) • c τ = c (σ * τ) - c σ := fun τ => by rw [hc]; abel
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    rw [Fintype.sum_bijective (σ * ·) (Group.mulLeft_bijective σ) (fun τ => c (σ * τ)) (fun τ => c τ)
      (fun _ => rfl)]
  have hΦd : O.Φ d = 0 := by simp [d, map_sum, hΦ]
  obtain ⟨u, e, he, hde⟩ := exists_eq_add_nsmul_of_mem_ker O hn d hΦd
  have hq : ∀ σ : Δ, ∃ β, O.κ β = c σ - e + o (σ : E.Γ) • e := fun σ => by
    refine mem_range_of_nsmul_mem_range O hn _ (u - o (σ : E.Γ) • u) ?_ ?_
    · rw [map_add, map_sub, LinearMap.map_smul, hΦ, he, smul_zero]; simp
    · have h1 : n • c σ = d - o (σ : E.Γ) • d := by rw [hd σ]; abel
      rw [map_sub, LinearMap.map_smul, smul_add, smul_sub, h1, hde, smul_add, smul_comm n (o (σ : E.Γ)) e]
      abel
  choose β hβ using hq
  have hβc : ∀ σ τ, β (σ * τ) = β σ + o (σ : E.Γ) • β τ := fun σ τ => f_inj E O (by
    rw [map_add, LinearMap.map_smul, hβ, hβ, hβ, hc, Subgroup.coe_mul, map_mul, mul_smul]
    simp only [smul_add, smul_sub]
    abel)
  let ι : Δ →* RingAut E.K := (E.res.range.subtype).comp Δ.subtype
  have hι : Function.Injective ι := fun a b h => Subtype.ext (Subtype.ext h)
  obtain ⟨W, hW⟩ := h90 ι hι (fun σ => (β σ).val) fun σ τ => by
    rw [hβc, ActionModule.val_add, ActionModule.val_smul]; rfl
  refine ⟨O.κ (ActionModule.mk _ W) - e, by rw [map_sub, f_ker E O, he, sub_zero], fun σ => ?_⟩
  have hb : β σ = o (σ : E.Γ) • ActionModule.mk _ W - ActionModule.mk _ W := ActionModule.ext (by
    rw [hW σ, sub_eq_add_neg, ActionModule.val_add, ActionModule.val_neg, ActionModule.val_smul, ActionModule.val_mk, div_eq_mul_inv]; rfl)
  have := hβ σ
  rw [hb, map_sub, LinearMap.map_smul] at this
  rw [smul_sub, show o (σ : E.Γ) • O.κ (ActionModule.mk _ W) = c σ - e + o (σ : E.Γ) • e + O.κ (ActionModule.mk _ W) by
    rw [← this]; abel]
  abel
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter IdelicClassFields.D
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
variable {l : ℕ} {E : Dat l} (O : Obj E)
lemma exists_isTransferImage (S : Subgroup (Gal E.F)) (g : Gal E.F) : ∃ x, IsTransferImage E.p O.r S g x := by
  have ht : ∀ γ, γ ∈ S.map E.p → ∃ s, s ∈ S ∧ E.p s = γ := fun γ ⟨s, hs, e⟩ => ⟨s, hs, e⟩
  let t : E.Γ → Gal E.F := fun γ => if h : γ ∈ S.map E.p then (ht γ h).choose else 1
  exact ⟨_, t, fun γ hγ => by simp only [t, dif_pos hγ]; exact (ht γ hγ).choose_spec, rfl⟩
theorem f_globalRecSurjective : ∀ S : Subgroup (Gal E.F), E.p.ker ≤ S → IsPGroup l (S.map E.p) → ∀ x : ActionModule O.aX,
    (∀ s ∈ S, o (E.p s) • x = x) → ∃ g ∈ S, IsTransferImage E.p O.r S g x := by
  intro S hS _ x hx
  obtain ⟨E', fd, hE'⟩ := ex_fld S hS
  have : NumberField E' := TB9.nf E'
  let Δ := S.map E.p
  obtain ⟨j, rfl⟩ := f_Φ_surj O x
  have hxΔ : ∀ σ : Δ, o (σ : E.Γ) • O.Φ j = O.Φ j := fun σ => by
    obtain ⟨s, hs, e⟩ := σ.2
    rw [← e]; exact hx s hs
  obtain ⟨k, hk, hck⟩ := h1_kill O Δ (fun σ => o (σ : E.Γ) • j - j) (fun σ τ => by
      rw [Subgroup.coe_mul, map_mul, mul_smul, smul_sub]; abel)
    fun σ => by rw [map_sub, LinearMap.map_smul, hxΔ, sub_self]
  let j₀ := j - k
  have hj₀ : ∀ s ∈ S, o (E.p s) • j₀ = j₀ := fun s hs => by
    show o (E.p s) • (j - k) = j - k
    have := hck ⟨E.p s, s, hs, rfl⟩
    simp only at this
    rw [smul_sub]
    rw [show o (E.p s) • k = o (E.p s) • j - j + k by rw [this]; abel]
    abel
  have hΦ0 : O.Φ j₀ = O.Φ j := by rw [map_sub, hk, sub_zero]
  obtain ⟨a, a1, ha⟩ := desc O hE' hS j₀ hj₀
  obtain ⟨g', hg'⟩ := toAb_surj (globalArtinMap E' a)
  let g : S := (eS hE').symm g'
  have eg : eS hE' g = g' := (eS hE').apply_symm_apply g'
  obtain ⟨x', hx'⟩ := exists_isTransferImage O S g
  have kk := key O hE' hS g x' hx' a (by rw [eg, hg'])
  have : x' = O.Φ j := by
    refine ActionModule.ext ?_
    rw [kk, ← hΦ0, O.hΦ, ← phi_fp (noReal E)]
    congr 1
    exact Prod.ext rfl ha
  exact ⟨g, g.2, this ▸ hx'⟩
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
namespace GaloisLiftingCohomology
namespace GaloisCohomology
theorem f_globalRecSurjective {l} (E : Dat l) (O : Obj E) : ∀ S : Subgroup (Gal E.F), E.p.ker ≤ S → IsPGroup l (S.map E.p) →
    ∀ x : ActionModule O.aX, (∀ s ∈ S, o (E.p s) • x = x) → ∃ g ∈ S, IsTransferImage E.p O.r S g x := IdelicGaloisModules.f_globalRecSurjective O
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter IdelicClassFields.D
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
theorem transfer_res {A C : Type} [Group A] [CommGroup C] {H : Subgroup A} [H.FiniteIndex] (ψ : A →* C)
    (g : A) : (ψ.comp H.subtype).transfer g = ψ g ^ H.index := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, H.index_eq_sum_minimalPeriod g,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, map_inv, map_pow]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
section
variable {k : Fld} [NumberField k]
def cc (w : {w : InfinitePlace k // w.IsReal}) : Gal k :=
  ⟨(ex_conj (k := k) w.1).choose, conj_mem w.2 (ex_conj (k := k) w.1).choose_spec⟩
lemma cc_spec (w : {w : InfinitePlace k // w.IsReal}) : IsConjAt k w.1 (cc w) :=
  (ex_conj (k := k) w.1).choose_spec
theorem phi_inf_gen (x) :
    globalArtinMap k (x, 1) = ∏ w ∈ Finset.univ.filter fun w => (x.1 w : ℝ) < 0, toAb (cc w) := by
  have hs := globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr k
  have e := idele_eq_real_mul_complex_mul_finite ((x, 1) : IdeleGroup₂ k)
  rw [e, map_mul, map_mul, hs.2.2.2, mul_one, show ((1, (((x, 1) : IdeleGroup₂ k)).2) : IdeleGroup₂ k) = 1 from rfl,
    map_one, mul_one, map_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun w _ => ?_
  split_ifs with h
  · exact (hs.2.2.1 w _).2 h _ (cc_spec w)
  · exact (hs.2.2.1 w _).1 (lt_of_le_of_ne (not_lt.1 h) (Units.ne_zero _).symm)
theorem phi_onto (g : Gal k) : ∃ a, globalArtinMap k a = toAb g := by
  obtain ⟨C, c1, c2⟩ := cpt_cov' (k := k)
  let xT : Finset {w : InfinitePlace k // w.IsReal} → IdeleGroup₂ k := fun T =>
    ((fun w => if w ∈ T then -1 else 1, 1), 1)
  have hxT : ∀ x, ∃ T, globalArtinMap k (x, 1) = globalArtinMap k (xT T) := fun x => by
    refine ⟨Finset.univ.filter fun w => (x.1 w : ℝ) < 0, ?_⟩
    rw [phi_inf_gen, show xT _ = (((xT (Finset.univ.filter fun w => (x.1 w : ℝ) < 0)).1), 1) from rfl,
      phi_inf_gen]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, xT]
    split_ifs with h <;> simp [h]
  let P : Finset (Ab (Gal k)) := Finset.univ.powerset.image fun T => globalArtinMap k (xT T)
  have hZ : IsCompact (globalArtinMap k '' C * (P : Set (Ab (Gal k)))) :=
    (c1.image (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr k).1).mul P.finite_toSet.isCompact
  have a := dense_phi IdelicClassFields.classFieldTheoryStatements_holds hZ.isClosed (fun a => by
    obtain ⟨c, hc', u, x, rfl⟩ := c2 a
    obtain ⟨T, hT⟩ := hxT x
    refine ⟨globalArtinMap k c, ⟨c, hc', rfl⟩, globalArtinMap k (x, 1), ?_, ?_⟩
    · rw [hT]; exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨T, Finset.mem_powerset.2 (Finset.subset_univ _), rfl⟩)
    · rw [map_mul, map_mul, (IdelicClassFields.classFieldTheoryStatements_holds.gr k).2.1, one_mul]) g
  obtain ⟨_, ⟨c, -, rfl⟩, p, hp, e⟩ := a
  obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
  exact ⟨c * xT T, by rw [map_mul]; exact e⟩
end
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter IdelicClassFields.D
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
variable {l : ℕ} {E : Dat l} (O : Obj E) {S : Subgroup (Gal E.F)} {E' : Fld}
  (hE' : Gal E' = S.map (Gal E.F).subtype) [NumberField E'] (hS : E.p.ker ≤ S)
include hE' hS
lemma comp_c (s : Gal E.F) (hs : s ∈ S) :
    (E.p s).1.toRingHom.comp (IntermediateField.inclusion (le_K hE' hS)).toRingHom =
      (IntermediateField.inclusion (le_K hE' hS)).toRingHom := RingHom.ext fun t => Subtype.ext (by
  change (((E.p s).1 _ : E.K) : Qb) = _
  rw [E.p_val]; exact mem_Gal.1 ((coe_mem_gal_iff_mem_subgroup hE' s).2 hs) _ t.2)
lemma smul_finiteIdeleMap_inclusion_eq (a : IdeleGroup₂ E') : ∀ s ∈ S, o (E.p s) • (ActionModule.mk O.aJ (io (IntermediateField.inclusion
    (le_K hE' hS)).toRingHom a).2) = ActionModule.mk O.aJ (io (IntermediateField.inclusion (le_K hE' hS)).toRingHom a).2 :=
  fun s hs => ActionModule.ext (by
    rw [ActionModule.val_smul, ActionModule.val_mk]
    have := O.haJ (E.p s) (io (IntermediateField.inclusion (le_K hE' hS)).toRingHom a).2
    rw [ProjectiveDimensionLeOneAt.finiteIdeleMap_finitePart, ← ProjectiveDimensionLeOneAt.finiteIdeleMap_comp, comp_c hE' hS s hs] at this
    exact congrArg Prod.snd this)
lemma exists_eq_unitsMap_inclusion_of_fixed (u : ActionModule E.aK) (hu : ∀ s ∈ S, o (E.p s) • u = u) :
    ∃ v₀ : E'ˣ, u.val = Units.map (IntermediateField.inclusion (le_K hE' hS)).toRingHom.toMonoidHom v₀ := by
  have mem : ((u.val : E.K) : Qb) ∈ E' := mem_of_fixed fun g hg => by
    let s : Gal E.F := ⟨g, gal_intermediate_le_gal_baseField hE' hg⟩
    have := congrArg (fun x : ActionModule E.aK => ((x.val : E.K) : Qb)) (hu s ((coe_mem_gal_iff_mem_subgroup hE' s).1 hg))
    simp only [ActionModule.val_smul] at this
    exact (E.p_val s _).symm.trans this
  have z0 : (⟨_, mem⟩ : E') ≠ 0 := fun e => u.val.ne_zero (Subtype.ext (by simpa using congrArg Subtype.val e))
  exact ⟨Units.mk0 _ z0, Units.ext (Subtype.ext rfl)⟩
omit hE' hS in
lemma finitePart_eq_of_finiteIdeleMap_eq {k L : Fld} [NumberField k] [NumberField L] (c : k →+* L) {a b : IdeleGroup₂ k}
    (h : (io c a).2 = (io c b).2) : a.2 = b.2 := by
  have := idele_ext₂ (a := ((1, a.2) : IdeleGroup₂ k)) (b := (1, b.2)) rfl fun v => by
    obtain ⟨w, hw⟩ := exists_place_over₄ c v
    obtain ⟨f, hf⟩ := hw.ex
    have h1 := ideleComponent_ideleInclusion hw hf a
    have h2 := ideleComponent_ideleInclusion hw hf b
    have e : evI w (io c a) = evI w (io c b) := by
      change evI w (1, (io c a).2) = evI w (1, (io c b).2); rw [h]
    rw [h1, h2] at e
    exact Units.ext (f.injective (congrArg Units.val e))
  have h2 := congrArg (fun x : IdeleGroup₂ k => x.2) this
  exact h2
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter IdelicClassFields.D
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
variable {l : ℕ} {E : Dat l} (O : Obj E) {S : Subgroup (Gal E.F)} {E' : Fld}
  (hE' : Gal E' = S.map (Gal E.F).subtype) [NumberField E'] (hS : E.p.ker ≤ S)
omit [NumberField E'] in
include hE' in
theorem decomp {n : ℕ} (hn : 0 < n) (j : ActionModule O.aJ) (hj0 : O.Φ j = 0) (hjS : ∀ s ∈ S, o (E.p s) • j = j) :
    ∃ u e, (∀ s ∈ S, o (E.p s) • u = u) ∧ (∀ s ∈ S, o (E.p s) • e = e) ∧ O.Φ e = 0 ∧
      j = O.κ u + n • e := by
  obtain ⟨u, e, he, hj⟩ := exists_eq_add_nsmul_of_mem_ker O hn j hj0
  let Δ := S.map E.p
  have inv : ∀ σ : Δ, o (σ : E.Γ) • j = j := fun σ => by
    obtain ⟨s, hs, e⟩ := σ.2; rw [← e]; exact hjS s hs
  have hne : n • e = j - O.κ u := by rw [hj]; abel
  have hq : ∀ σ : Δ, ∃ β, O.κ β = o (σ : E.Γ) • e - e := fun σ => by
    refine mem_range_of_nsmul_mem_range O hn _ (u - o (σ : E.Γ) • u) ?_ ?_
    · rw [map_sub, LinearMap.map_smul, he, smul_zero, sub_zero]
    · rw [smul_sub, smul_comm n (o (σ : E.Γ)) e, hne, smul_sub, inv σ, map_sub, LinearMap.map_smul]; abel
  choose β hβ using hq
  have hβc : ∀ σ τ, β (σ * τ) = β σ + o (σ : E.Γ) • β τ := fun σ τ => f_inj E O (by
    rw [map_add, LinearMap.map_smul, hβ, hβ, hβ, Subgroup.coe_mul, map_mul, mul_smul, smul_sub]; abel)
  let ι : Δ →* RingAut E.K := (E.res.range.subtype).comp Δ.subtype
  obtain ⟨W, hW⟩ := h90 ι (fun a b h => Subtype.ext (Subtype.ext h)) (fun σ => (β σ).val) fun σ τ => by
    rw [hβc, ActionModule.val_add, ActionModule.val_smul]; rfl
  have hb : ∀ σ, β σ = o (σ : E.Γ) • ActionModule.mk _ W - ActionModule.mk _ W := fun σ => ActionModule.ext (by
    rw [hW σ, sub_eq_add_neg, ActionModule.val_add, ActionModule.val_neg, ActionModule.val_smul, ActionModule.val_mk, div_eq_mul_inv]; rfl)
  set w := ActionModule.mk E.aK W
  have he' : ∀ s ∈ S, o (E.p s) • (e - O.κ w) = e - O.κ w := fun s hs => by
    have := hβ ⟨E.p s, s, hs, rfl⟩
    rw [hb, map_sub, LinearMap.map_smul] at this
    simp only at this
    rw [smul_sub, show o (E.p s) • e = o (E.p s) • O.κ w - O.κ w + e by rw [this]; abel]; abel
  refine ⟨u + n • w, e - O.κ w, fun s hs => f_inj E O ?_, he', by rw [map_sub, f_ker E O, he, sub_zero], ?_⟩
  · have h1 : O.κ (u + n • w) = j - n • (e - O.κ w) := by rw [map_add, map_nsmul, hj]; rw [smul_sub]; abel
    rw [LinearMap.map_smul, h1, smul_sub, hjS s hs, smul_comm _ n, he' s hs]
  · rw [map_add, map_nsmul, hj, smul_sub]; abel
include hE' hS
theorem kill (b : IdeleGroup₂ E') (hΦ : globalArtinMap E.K (1, (io (IntermediateField.inclusion (le_K hE' hS)).toRingHom b).2) = 1)
    (h' : Gal E') (hh : globalArtinMap E' b = toAb h') : toAb h' ^ ((Gal E.K).subgroupOf (Gal E')).index = 1 := by
  have := fi2 hE' hS
  apply ab_sep
  intro χ hχ F hF
  let χK : Gal E.K →* ℂˣ := χ.comp (Subgroup.inclusion (gal_extensionField_le_gal_intermediate hE' hS))
  have hχK : HasFiniteLevel₃ χK := hχ.res _
  let χ' := χ.comp ((Gal E.K).subgroupOf (Gal E')).subtype
  have e' : ∀ (g : (Gal E.K).subgroupOf (Gal E')) (g' : Gal E.K), ((g : Gal E') : G) = g' → χ' g = χK g' :=
    fun g g' e => congrArg χ (Subtype.ext e)
  have hV := finiteLevel_transfer E.fd hχK χ' e'
  have h3 := hecke_spec hV.cont b h' hh
  rw [hecke_transfer_eq_hecke_ideleInclusion (le_K hE' hS) (noReal E) (nrm hE') hχK χ' e' b] at h3
  obtain ⟨F', -, -, h4⟩ := hecke_lift hχK.cont
  rw [h4, ← phi_fp (noReal E)] at h3
  change (F' (globalArtinMap E.K (1, (io (IntermediateField.inclusion (le_K hE' hS)).toRingHom b).2)))⁻¹ = _ at h3
  rw [hΦ, map_one, inv_one, eq_comm, inv_eq_one, transfer_res] at h3
  rw [map_pow, hF, h3, map_one]
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical commutatorElement
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace Closed
variable {G : Type} [Group G]
theorem comap_comm (M : Subgroup G) [M.Normal] :
    (commutator (G ⧸ M)).comap (QuotientGroup.mk' M) = commutator G ⊔ M := by
  have h : commutator (G ⧸ M) = (commutator G).map (QuotientGroup.mk' M) := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
  rw [h, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
def cm (A : Subgroup G) [hN : A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (s : G) : A →* G where
  toFun n := s * n * s⁻¹ * (n : G)⁻¹
  map_one' := by simp
  map_mul' a b := by
    have h1 : s * b * s⁻¹ ∈ A := hN.conj_mem _ b.2 s
    have h3 := hA _ h1 _ (inv_mem a.2)
    have h2 : (b : G)⁻¹ * (a : G)⁻¹ = (a : G)⁻¹ * (b : G)⁻¹ := hA _ (inv_mem b.2) _ (inv_mem a.2)
    simp only [Subgroup.coe_mul, mul_inv_rev]
    calc s * (a * b) * s⁻¹ * ((b : G)⁻¹ * (a : G)⁻¹)
        = s * a * s⁻¹ * (((s * b * s⁻¹) * (a : G)⁻¹) * (b : G)⁻¹) := by rw [h2]; group
      _ = _ := by rw [h3]; group
theorem cm_apply (A : Subgroup G) [A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (s : G) (n : A) :
    cm A hA s n = ⁅s, (n : G)⁆ := rfl
theorem compact_sup {A H K : Subgroup G} [TopologicalSpace G] [IsTopologicalGroup G]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hH : H ≤ A) (hK : K ≤ A)
    (cH : IsCompact (H : Set G)) (cK : IsCompact (K : Set G)) :
    IsCompact ((H ⊔ K : Subgroup G) : Set G) := by
  have c : ∀ h ∈ A, ∀ k ∈ A, h * k * h⁻¹ = k := fun h hh k hk => by
    rw [hA h hh k hk, mul_inv_cancel_right]
  have hn : H ≤ Subgroup.normalizer K := by
    intro h hh
    rw [Subgroup.mem_normalizer_iff]
    intro k
    constructor
    · intro hk
      rwa [c h (hH hh) k (hK hk)]
    · intro hk
      have := c h⁻¹ (inv_mem (hH hh)) _ (hK hk)
      simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at this
      rw [this]; simpa [mul_assoc] using hk
  rw [Subgroup.coe_mul_of_left_le_normalizer_right H K hn]
  exact cH.mul cK
theorem compact_finset {ι : Type} {A : Subgroup G} [TopologicalSpace G] [IsTopologicalGroup G]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (K : ι → Subgroup G) (hK : ∀ i, K i ≤ A)
    (cK : ∀ i, IsCompact (K i : Set G)) (F : Finset ι) :
    IsCompact ((F.sup K : Subgroup G) : Set G) ∧ F.sup K ≤ A := by
  induction F using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i F _ ih =>
    rw [Finset.sup_insert]
    exact ⟨compact_sup hA (hK i) ih.2 (cK i) ih.1, sup_le (hK i) ih.2⟩
theorem comm_central {R : Type} [Group R] (u v α β : R) (hα : ∀ z, α * z = z * α)
    (hβ : ∀ z, β * z = z * β) : ⁅u * α, v * β⁆ = ⁅u, v⁆ := by
  have e1 : u * α * (v * β) = u * v * (α * β) := by
    simp only [mul_assoc]; rw [← mul_assoc α v, hα v, mul_assoc]
  have e2 : v * β * (u * α) = v * u * (α * β) := by
    simp only [mul_assoc]; rw [← mul_assoc β u, hβ u, mul_assoc, hβ α]
  have e3 : ∀ x y : R, ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := fun x y => by
    simp [commutatorElement_def, mul_assoc]
  rw [e3, e3, e1, e2]
  simp [mul_assoc]
theorem fin_comm (A B : Subgroup G) [B.Normal] [Finite (G ⧸ A)] (hB : ⁅(⊤ : Subgroup G), A⁆ ≤ B) :
    Finite (commutator (G ⧸ B)) := by
  have central : ∀ a ∈ A, ∀ z : G ⧸ B, (a : G ⧸ B) * z = z * (a : G ⧸ B) := by
    intro a ha z
    induction z using QuotientGroup.induction_on with | _ x =>
    have h1 : ⁅x, a⁆ ∈ B := hB (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) ha)
    have h2 : QuotientGroup.mk' B ⁅x, a⁆ = 1 := (QuotientGroup.eq_one_iff _).2 h1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
    exact h2.symm
  have hs : (commutatorSet (G ⧸ B)).Finite := by
    refine (Set.finite_range fun q : (G ⧸ A) × (G ⧸ A) =>
      ⁅((q.1.out : G) : G ⧸ B), ((q.2.out : G) : G ⧸ B)⁆).subset ?_
    rintro _ ⟨x, y, rfl⟩
    induction x using QuotientGroup.induction_on with | _ x =>
    induction y using QuotientGroup.induction_on with | _ y =>
    have key : ∀ z : G, (z : G ⧸ A).out⁻¹ * z ∈ A := fun z =>
      QuotientGroup.eq.1 (QuotientGroup.out_eq' (z : G ⧸ A))
    refine ⟨((x : G ⧸ A), (y : G ⧸ A)), ?_⟩
    have hx : (x : G ⧸ B) = (((x : G ⧸ A).out : G) : G ⧸ B) * (((x : G ⧸ A).out⁻¹ * x : G) : G ⧸ B) := by
      rw [← QuotientGroup.mk_mul, mul_inv_cancel_left]
    have hy : (y : G ⧸ B) = (((y : G ⧸ A).out : G) : G ⧸ B) * (((y : G ⧸ A).out⁻¹ * y : G) : G ⧸ B) := by
      rw [← QuotientGroup.mk_mul, mul_inv_cancel_left]
    show _ = ⁅(x : G ⧸ B), (y : G ⧸ B)⁆
    rw [hx, hy, comm_central _ _ _ _ (central _ (key x)) (central _ (key y))]
  have : Finite (commutatorSet (G ⧸ B)) := hs
  infer_instance
theorem closed_comm [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (A : Subgroup G) [A.Normal] (ho : IsOpen (A : Set G)) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    IsClosed (commutator G : Set G) := by
  have hfin : Finite (G ⧸ A) := A.quotient_finite_of_isOpen ho
  have := Fintype.ofFinite (G ⧸ A)
  have hcA : IsCompact (A : Set G) := (A.isClosed_of_isOpen ho).isCompact
  have : CompactSpace A := isCompact_iff_compactSpace.1 hcA
  let K : G ⧸ A → Subgroup G := fun q => (cm A hA q.out).range
  have cK : ∀ q, IsCompact (K q : Set G) := fun q => by
    show IsCompact ((cm A hA q.out).range : Set G)
    rw [MonoidHom.coe_range]
    apply isCompact_range
    show Continuous fun n : A => q.out * (n : G) * q.out⁻¹ * (n : G)⁻¹
    fun_prop
  have hK : ∀ q, K q ≤ A := by
    rintro q _ ⟨n, rfl⟩
    rw [cm_apply]
    exact Subgroup.commutator_le_right (⊤ : Subgroup G) A
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) n.2)
  have hBK : ⁅(⊤ : Subgroup G), A⁆ = Finset.univ.sup K := by
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro s _ n hn
      have hs : (s : G ⧸ A).out⁻¹ * s ∈ A := QuotientGroup.eq.1 (QuotientGroup.out_eq' (s : G ⧸ A))
      refine (Finset.le_sup (f := K) (Finset.mem_univ (s : G ⧸ A))) ⟨⟨n, hn⟩, ?_⟩
      rw [cm_apply]
      obtain ⟨a, ha, e⟩ : ∃ a ∈ A, s = (s : G ⧸ A).out * a := ⟨_, hs, by simp⟩
      generalize (s : G ⧸ A).out = w at e
      have h1 := hA a ha n hn
      simp only [commutatorElement_def]
      rw [e]
      calc w * n * w⁻¹ * n⁻¹ = w * (n * a) * a⁻¹ * w⁻¹ * n⁻¹ := by group
        _ = _ := by rw [← h1]; group
    · refine Finset.sup_le fun q _ => ?_
      rintro _ ⟨n, rfl⟩
      rw [cm_apply]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) n.2
  have cB : IsClosed ((⁅(⊤ : Subgroup G), A⁆ : Subgroup G) : Set G) := by
    rw [hBK]
    exact (compact_finset hA K hK cK _).1.isClosed
  have hfc : Finite (commutator (G ⧸ (⁅(⊤ : Subgroup G), A⁆ : Subgroup G))) :=
    fin_comm A _ le_rfl
  have hc : IsClosed (commutator (G ⧸ (⁅(⊤ : Subgroup G), A⁆ : Subgroup G)) :
      Set (G ⧸ (⁅(⊤ : Subgroup G), A⁆ : Subgroup G))) := by
    have : T1Space (G ⧸ (⁅(⊤ : Subgroup G), A⁆ : Subgroup G)) :=
      QuotientGroup.t1Space_iff.2 cB
    exact (Set.toFinite _).isClosed
  have h2 := hc.preimage (QuotientGroup.continuous_mk (N := (⁅(⊤ : Subgroup G), A⁆ : Subgroup G)))
  have h3 : (commutator G ⊔ ⁅(⊤ : Subgroup G), A⁆ : Subgroup G) = commutator G :=
    sup_eq_left.2 (by rw [commutator_def]; exact Subgroup.commutator_mono le_rfl le_top)
  rw [← h3, ← comap_comm]
  exact h2
end Closed
open Closed in
theorem closed : T.Closed := by
  intro S _ _ _ _ _ N _ ho
  let M := (⁅N, N⁆ : Subgroup S).topologicalClosure
  have hMn : M.Normal := Subgroup.is_normal_topologicalClosure _
  have hMc : IsClosed (M : Set S) := Subgroup.isClosed_topologicalClosure _
  let A : Subgroup (S ⧸ M) := N.map (QuotientGroup.mk' M)
  have hAn : A.Normal := Subgroup.Normal.map ‹_› _ (QuotientGroup.mk'_surjective M)
  have hoA : IsOpen (A : Set (S ⧸ M)) := by
    rw [Subgroup.coe_map]
    exact QuotientGroup.isOpenMap_coe _ ho
  have hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 : ⁅a, b⁆ ∈ M := Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator ha hb)
    have h2 : QuotientGroup.mk' M ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).2 h1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
    exact h2
  have cl := closed_comm A hoA hA
  have h3 := cl.preimage (QuotientGroup.continuous_mk (N := M))
  have h4 : IsClosed (((commutator (S ⧸ M)).comap (QuotientGroup.mk' M) : Subgroup S) : Set S) := h3
  rw [comap_comm] at h4
  exact Subgroup.topologicalClosure_minimal _ le_sup_left h4
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter IdelicClassFields.D
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
variable {l : ℕ} {E : Dat l}
theorem conj_form {c : G} (φ : Qb →+* ℂ) (hφ : ∀ z, φ (c z) = starRingEnd ℂ (φ z)) :
    ∃ j, ∃ h : Gal E.F, c = ((h * E.c j * h⁻¹ : Gal E.F) : G) := by
  have : IsTotallyReal E.F := E.tr.2
  set v := InfinitePlace.mk (φ.comp (algebraMap E.F Qb))
  obtain ⟨φv, hv1, hv2⟩ := E.hc v
  have rv : ∀ ψ : E.F →+* ℂ, ComplexEmbedding.IsReal ψ := fun ψ =>
    InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  have e1 : φ.comp (algebraMap E.F Qb) = φv.comp (algebraMap E.F Qb) := by
    have := hv1.trans rfl
    rw [InfinitePlace.mk_eq_iff, ComplexEmbedding.isReal_iff.1 (rv _), or_self] at this
    exact this.symm
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := E.F) φ φv e1
  have hφ' : ∀ y, φ y = φv (σ y) := fun y => by rw [← hσ]; simp
  let h : G := σ.symm.restrictScalars ℚ
  have hF : h ∈ Gal E.F := mem_Gal.2 fun x hx => by
    change σ.symm x = x
    exact (σ.symm.commutes ⟨x, hx⟩ : _)
  refine ⟨v, ⟨h, hF⟩, AlgEquiv.ext fun z => φ.injective ?_⟩
  rw [hφ, hφ', hφ']
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, h]
  change _ = φv (σ (σ.symm ((E.c v : G) ((σ.symm.restrictScalars ℚ)⁻¹ z))))
  rw [AlgEquiv.apply_symm_apply, hv2]
  congr 2
variable (O : Obj E)
theorem f_globalRecInjective : ∀ S : Subgroup (Gal E.F), E.p.ker ≤ S → IsPGroup l (S.map E.p) → ∀ g ∈ S,
    IsTransferImage E.p O.r S g 0 → g ∈ Subgroup.closure (CommutatorSet₂ S ∪ {n | E.p n = 1 ∧ O.r n = 0} ∪
      {x | x ∈ S ∧ ∃ j h, x = h * E.c j * h⁻¹}) := by
  intro S hS _ g hg hv
  obtain ⟨E', fd, hE'⟩ := ex_fld S hS
  have : NumberField E' := TB9.nf E'
  set Z := Subgroup.closure (CommutatorSet₂ S ∪ {n | E.p n = 1 ∧ O.r n = 0} ∪ {x | x ∈ S ∧ ∃ j h, x = h * E.c j * h⁻¹})
  set c := (IntermediateField.inclusion (le_K hE' hS)).toRingHom
  let g₀ : S := ⟨g, hg⟩
  set g' := eS hE' g₀
  obtain ⟨a, ha⟩ := phi_onto (k := E') g'
  have kk := key O hE' hS g₀ 0 hv a ha
  have hΦa : globalArtinMap E.K (1, (io c a).2) = 1 := by
    rw [← phi_fp (noReal E)] at kk; exact kk.symm
  set j := ActionModule.mk O.aJ (io c a).2
  have hj0 : O.Φ j = 0 := ActionModule.ext (by rw [O.hΦ]; exact hΦa)
  have := fi2 hE' hS
  set n := ((Gal E.K).subgroupOf (Gal E')).index
  have hn : 0 < n := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  obtain ⟨u, e, hu, he, hΦe, hj⟩ := decomp O hE' hn j hj0 (smul_finiteIdeleMap_inclusion_eq O hE' hS a)
  obtain ⟨v₀, hv₀⟩ := exists_eq_unitsMap_inclusion_of_fixed hE' hS u hu
  obtain ⟨b, b1, hb⟩ := desc O hE' hS e he
  have hpr : (io c (principalIdele₃ E' v₀)).2 = (principalIdele₃ E.K u.val).2 := by
    have := idele_ext₂ (a := ((1, (io c (principalIdele₃ E' v₀)).2) : IdeleGroup₂ E.K)) (b := (1, (principalIdele₃ E.K u.val).2)) rfl fun w => by
      change evI w (io c (principalIdele₃ E' v₀)) = evI w (principalIdele₃ E.K u.val)
      rw [ideleInclusion_principalIdele, hv₀]
    have h2 := congrArg (fun x : IdeleGroup₂ E.K => x.2) this
    exact h2
  have hjv : j.val = (principalIdele₃ E.K u.val).2 * e.val ^ n := by rw [hj, ActionModule.val_add, ActionModule.val_nsmul, O.hκ]
  have ha2 : a.2 = (principalIdele₃ E' v₀ * b ^ n).2 := finitePart_eq_of_finiteIdeleMap_eq c (by
    rw [map_mul, map_pow, Prod.snd_mul, Prod.pow_snd, hpr, hb]; exact hjv)
  have hsplit : a = ((a.1 * (principalIdele₃ E' v₀).1⁻¹, 1) : IdeleGroup₂ E') * principalIdele₃ E' v₀ * ((1, b.2) : IdeleGroup₂ E') ^ n :=
    Prod.ext (by simp) (by rw [ha2]; simp)
  obtain ⟨h', hh'⟩ := toAb_surj (globalArtinMap E' (1, b.2))
  have hΦe' : globalArtinMap E.K (1, e.val) = 1 := by rw [← O.hΦ, hΦe]; rfl
  have hk := kill hE' hS (1, b.2) (by rw [ProjectiveDimensionLeOneAt.finiteIdeleMap_finitePart, hb]; exact hΦe') h' hh'
  have hphi : toAb g' = globalArtinMap E' ((a.1 * (principalIdele₃ E' v₀).1⁻¹, 1)) := by
    rw [← ha]
    conv_lhs => rw [hsplit]
    rw [map_mul, map_mul, map_pow, (IdelicClassFields.classFieldTheoryStatements_holds.gr E').2.1, hh', hk, mul_one, mul_one]
  rw [phi_inf_gen] at hphi
  let CS : Subgroup (Gal E') := Subgroup.closure (Set.range cc)
  let tA : Gal E' →* Ab (Gal E') := QuotientGroup.mk' _
  obtain ⟨C, hCS, hCe⟩ : toAb g' ∈ CS.map tA := by
    rw [hphi]
    exact Subgroup.prod_mem _ fun w _ => ⟨cc w, Subgroup.subset_closure ⟨w, rfl⟩, rfl⟩
  have hC : toAb g' = toAb C := hCe.symm
  have hcl : C⁻¹ * g' ∈ (commutator (Gal E')).topologicalClosure := toAb_eq.1 hC.symm
  have cE : CompactSpace (Gal E') := isCompact_iff_compactSpace.1 (isClosed_Gal E').isCompact
  have cK : CompactSpace (Gal E.K) := isCompact_iff_compactSpace.1 (isClosed_Gal E.K).isCompact
  have := E.fd
  let N := (Gal E.K).subgroupOf (Gal E')
  have hNn : N.Normal := ⟨fun n hn g => nrm hE' g g.2 n hn⟩
  have hNo : IsOpen (N : Set (Gal E')) := (isOpen_Gal E.K).preimage continuous_subtype_val
  have hcl2 := GaloisLiftingCohomology.GaloisCohomology.closed (Gal E') N hNo hcl
  let ψ : Gal E' →* Gal E.F := Subgroup.inclusion (gal_intermediate_le_gal_baseField hE')
  have hψS : ∀ x : Gal E', ψ x ∈ S := fun x => (coe_mem_gal_iff_mem_subgroup hE' (ψ x)).1 x.2
  have i1 : commutator (Gal E') ≤ Z.comap ψ := Subgroup.commutator_le.2 fun a _ b _ => by
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact Subgroup.subset_closure (Or.inl (Or.inl ⟨ψ a, hψS a, ψ b, hψS b, commutatorElement_def _ _⟩))
  let ι : Gal E.K →* Gal E' := Subgroup.inclusion (gal_extensionField_le_gal_intermediate hE' hS)
  let M' := ((commutator (Gal E.K)).topologicalClosure).map ι
  have hM'c : IsClosed (M' : Set (Gal E')) := by
    rw [Subgroup.coe_map]
    exact (Continuous.isClosedMap (continuous_subtype_val.subtype_mk _)) _
      (Subgroup.isClosed_topologicalClosure _)
  have i2 : ⁅N, N⁆ ≤ M' := Subgroup.commutator_le.2 fun a ha b hb =>
    ⟨_, Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (⟨a, ha⟩ : Gal E.K)) (Subgroup.mem_top (⟨b, hb⟩ : Gal E.K))), by
        ext; simp [commutatorElement_def, ι]⟩
  have i3 : ⁅N, N⁆.topologicalClosure ≤ M' := Subgroup.topologicalClosure_minimal _ i2 hM'c
  have i4 : M' ≤ Z.comap ψ := by
    rintro _ ⟨k, hk, rfl⟩
    apply Subgroup.subset_closure
    refine Or.inl (Or.inr ⟨E.p_one.2 k.2, ?_⟩)
    rw [ProjectiveDimensionLeOneAt.r_of O (ψ (ι k)) k.2]
    show ActionModule.mk _ (toAb k) = 0
    have hk1 : toAb k = 1 := (QuotientGroup.eq_one_iff k).2 hk
    rw [hk1]; rfl
  have i5 : C ∈ Z.comap ψ := (Subgroup.closure_le _).2 (fun x hx => by
    obtain ⟨w, rfl⟩ := hx
    apply Subgroup.subset_closure
    refine Or.inr ⟨hψS _, ?_⟩
    obtain ⟨φ, -, hφ⟩ := cc_spec w
    obtain ⟨jj, hh, e⟩ := conj_form (E := E) φ hφ
    exact ⟨jj, hh, Subtype.ext e⟩) hCS
  have h1 : C⁻¹ * g' ∈ Z.comap ψ := (sup_le i1 (i3.trans i4)) hcl2
  have h2 := (Z.comap ψ).mul_mem i5 h1
  rw [mul_inv_cancel_left] at h2
  exact h2
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
namespace GaloisLiftingCohomology
namespace GaloisCohomology
theorem f_globalRecInjective {l} (E : Dat l) (O : Obj E) : ∀ S : Subgroup (Gal E.F), E.p.ker ≤ S → IsPGroup l (S.map E.p) →
    ∀ g ∈ S, IsTransferImage E.p O.r S g 0 → g ∈ Subgroup.closure (CommutatorSet₂ S ∪ {n | E.p n = 1 ∧ O.r n = 0} ∪
      {x | x ∈ S ∧ ∃ j h, x = h * E.c j * h⁻¹}) := IdelicGaloisModules.f_globalRecInjective O
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingRepresentationModule
variable {Γ : Type} [Group Γ]
section Ad
variable {M : Type} [AddCommGroup M]
def RepresentationModule (_ρ : Γ →* Module.End ℤ M) : Type := M
variable (ρ : Γ →* Module.End ℤ M)
local instance instAddCommGroupRepresentationModule : AddCommGroup (RepresentationModule ρ) := inferInstanceAs (AddCommGroup M)
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.GroupRingRepresentationModule.instAddCommGroupRepresentationModule
local instance instModuleRepresentationModule : Module (IntGroupRing Γ) (RepresentationModule ρ) :=
  Module.compHom M (MonoidAlgebra.lift ℤ (Module.End ℤ M) Γ ρ).toRingHom
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.GroupRingRepresentationModule.instModuleRepresentationModule
variable {ρ}
def RepresentationModule.val (x : RepresentationModule ρ) : M := x
def RepresentationModule.mk (ρ : Γ →* Module.End ℤ M) (m : M) : RepresentationModule ρ := m
theorem RepresentationModule.val_mk (m : M) : (RepresentationModule.mk ρ m).val = m := rfl
theorem RepresentationModule.ext {x y : RepresentationModule ρ} (h : x.val = y.val) : x = y := h
theorem RepresentationModule.val_add (x y : RepresentationModule ρ) : (x + y).val = x.val + y.val := rfl
theorem RepresentationModule.val_zsmul (n : ℤ) (x : RepresentationModule ρ) : (n • x).val = n • x.val := rfl
theorem RepresentationModule.val_sum {I : Type} (s : Finset I) (f : I → RepresentationModule ρ) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (AddMonoidHom.id M) _ _
theorem RepresentationModule.val_smul (g : Γ) (x : RepresentationModule ρ) : (o g • x).val = ρ g x.val := by
  change MonoidAlgebra.lift ℤ (Module.End ℤ M) Γ ρ (MonoidAlgebra.of ℤ Γ g) x = _
  rw [MonoidAlgebra.lift_of]; rfl
local instance instModuleFiniteIntRepresentationModule [Module.Finite ℤ M] : Module.Finite ℤ (RepresentationModule ρ) := inferInstanceAs (Module.Finite ℤ M)
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.GroupRingRepresentationModule.instModuleFiniteIntRepresentationModule
local instance instModuleFiniteGroupRingRepresentationModule [Module.Finite ℤ M] : Module.Finite (IntGroupRing Γ) (RepresentationModule ρ) :=
  Module.Finite.of_restrictScalars_finite ℤ (IntGroupRing Γ) (RepresentationModule ρ)
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.GroupRingRepresentationModule.instModuleFiniteGroupRingRepresentationModule
end Ad
section Fn
variable (Y : Type) [MulAction Γ Y]
def perm : Γ →* Module.End ℤ (Y → ℤ) where
  toFun g := { toFun := fun f u => f (g⁻¹ • u), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext f u; simp
  map_mul' g h := by ext f u; simp [mul_smul]
abbrev Fn : Type := RepresentationModule (perm (Γ := Γ) Y)
variable {Y}
theorem Fn.smul (g : Γ) (f : Fn (Γ := Γ) Y) (u : Y) : (o g • f).val u = f.val (g⁻¹ • u) := by
  rw [RepresentationModule.val_smul]; rfl
def dl (w : Y) : Fn (Γ := Γ) Y := RepresentationModule.mk _ (Pi.single w 1)
theorem delta_val₂ (w u : Y) : (dl (Γ := Γ) w).val u = if u = w then 1 else 0 := by
  simp [dl, RepresentationModule.val_mk, Pi.single_apply]
theorem of_smul_delta (g : Γ) (w : Y) : o g • dl (Γ := Γ) w = dl (g • w) := RepresentationModule.ext <| funext fun u => by
  rw [Fn.smul, delta_val₂, delta_val₂]
  exact if_congr ⟨fun h => by rw [← h, smul_inv_smul], fun h => by rw [h, inv_smul_smul]⟩ rfl rfl
theorem fn_eq [Fintype Y] (f : Fn (Γ := Γ) Y) : f = ∑ u, f.val u • dl u := RepresentationModule.ext <| funext fun u => by
  rw [RepresentationModule.val_sum, Finset.sum_apply, Finset.sum_eq_single u]
  · simp [RepresentationModule.val_zsmul, delta_val₂]
  · intro b _ hb; simp [RepresentationModule.val_zsmul, delta_val₂, Ne.symm hb]
  · simp
local instance instModuleFiniteIntFunctionModule [Finite Y] : Module.Finite ℤ (Fn (Γ := Γ) Y) := inferInstanceAs (Module.Finite ℤ (RepresentationModule _))
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.GroupRingRepresentationModule.instModuleFiniteIntFunctionModule
end Fn
section Add
variable [Fintype Γ] {h : ModuleCat.{0} (IntGroupRing Γ) → ℤ}
variable {X Y Z : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup Y] [Module (IntGroupRing Γ) Y]
  [AddCommGroup Z] [Module (IntGroupRing Γ) Z]
theorem add_fin (hh : Add h) [Finite X] : h (ModuleCat.of _ X) = 0 := hh.2 (ModuleCat.of _ X) ‹_›
theorem add_inj (hh : Add h) [Module.Finite (IntGroupRing Γ) Y] (f : X →ₗ[IntGroupRing Γ] Y) (hf : Function.Injective f)
    (hq : Finite (Y ⧸ LinearMap.range f)) : h (ModuleCat.of _ Y) = h (ModuleCat.of _ X) := by
  rw [hh.1 (ModuleCat.of _ X) (ModuleCat.of _ Y) (ModuleCat.of _ (Y ⧸ LinearMap.range f)) f
    (LinearMap.range f).mkQ inferInstance hf (LinearMap.exact_map_mkQ_range f)
    (Submodule.mkQ_surjective _), hh.2 (ModuleCat.of _ (Y ⧸ LinearMap.range f)) hq, add_zero]
theorem add_iso (hh : Add h) [Module.Finite (IntGroupRing Γ) Y] (e : X ≃ₗ[IntGroupRing Γ] Y) :
    h (ModuleCat.of _ X) = h (ModuleCat.of _ Y) := by
  refine (add_inj hh e.toLinearMap e.injective ?_).symm
  rw [LinearEquiv.range]
  exact Finite.of_subsingleton
theorem add_prod (hh : Add h) [Module.Finite (IntGroupRing Γ) X] [Module.Finite (IntGroupRing Γ) Y] :
    h (ModuleCat.of _ (X × Y)) = h (ModuleCat.of _ X) + h (ModuleCat.of _ Y) :=
  hh.1 (ModuleCat.of _ X) (ModuleCat.of _ (X × Y)) (ModuleCat.of _ Y) (LinearMap.inl _ _ _)
    (LinearMap.snd _ _ _) inferInstance LinearMap.inl_injective
    (fun y => ⟨fun hy => ⟨y.1, Prod.ext rfl hy.symm⟩, by rintro ⟨x, rfl⟩; rfl⟩)
    LinearMap.snd_surjective
theorem add_pi (hh : Add h) (I : Type) [Fintype I] : ∀ (M : I → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module (IntGroupRing Γ) (M i)] [∀ i, Module.Finite (IntGroupRing Γ) (M i)],
    h (ModuleCat.of _ (∀ i, M i)) = ∑ i, h (ModuleCat.of _ (M i)) := by
  refine Fintype.induction_empty_option (P := fun I _ => ∀ (M : I → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module (IntGroupRing Γ) (M i)] [∀ i, Module.Finite (IntGroupRing Γ) (M i)],
    h (ModuleCat.of _ (∀ i, M i)) = ∑ i, h (ModuleCat.of _ (M i))) ?_ ?_ ?_ I
  · intro α β _ e ih M _ _ _
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← add_iso hh (LinearEquiv.piCongrLeft (IntGroupRing Γ) M e), ih (fun a => M (e a))]
    exact Equiv.sum_comp e (fun b => h (ModuleCat.of _ (M b)))
  · intro M _ _ _
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact add_fin hh
  · intro α _ ih M _ _ _
    rw [add_iso hh (LinearEquiv.piOptionEquivProd (R := IntGroupRing Γ) (M := M)), add_prod hh,
      ih (fun a => M (some a)), Fintype.sum_option]
end Add
end GroupRingRepresentationModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingRepresentationModule
variable {Γ : Type} [Group Γ]
theorem permutationModule_mk_eq_of_mem {S : Subgroup Γ} {g g' : Γ} (h : g⁻¹ * g' ∈ S) :
    (Submodule.Quotient.mk (o g') : PermutationModule S) = Submodule.Quotient.mk (o g) := by
  rw [Submodule.Quotient.eq]
  have : o g' - o g = o g • (o (g⁻¹ * g') - 1) := by
    rw [smul_eq_mul, mul_sub, ← map_mul, mul_inv_cancel_left, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h, rfl⟩)
section perm
variable {Y I : Type} [MulAction Γ Y] (y : I → Y)
def permModuleToFun (i : I) : PermutationModule (MulAction.stabilizer Γ (y i)) →ₗ[IntGroupRing Γ] Fn (Γ := Γ) Y :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton (IntGroupRing Γ) _ (dl (y i))) (Submodule.span_le.2 (by
    rintro _ ⟨g, hg, rfl⟩
    show (LinearMap.toSpanSingleton (IntGroupRing Γ) _ (dl (y i))) (o g - 1) = 0
    rw [LinearMap.toSpanSingleton_apply, sub_smul, one_smul, of_smul_delta,
      MulAction.mem_stabilizer_iff.1 hg, sub_self]))
theorem permModuleToFun_mk (i : I) (x : IntGroupRing Γ) : permModuleToFun y i (Submodule.Quotient.mk x) = x • dl (y i) := rfl
variable [Fintype I]
def Ψ : (∀ i, PermutationModule (MulAction.stabilizer Γ (y i))) →ₗ[IntGroupRing Γ] Fn (Γ := Γ) Y :=
  ∑ i, (permModuleToFun y i).comp (LinearMap.proj i)
theorem Ψ_single (i : I) (z : PermutationModule (MulAction.stabilizer Γ (y i))) : Ψ (Γ := Γ) y (Pi.single i z) = permModuleToFun y i z := by
  rw [Ψ, LinearMap.sum_apply, Finset.sum_eq_single i (fun j _ hj => by
    rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hj, map_zero])
    (fun h => absurd (Finset.mem_univ i) h), LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
theorem Ψ_surj (htr : ∀ u, ∃ i, ∃ γ : Γ, γ • y i = u) [Fintype Y] : Function.Surjective (Ψ (Γ := Γ) y) := by
  have hd : ∀ u, dl u ∈ LinearMap.range (Ψ (Γ := Γ) y) := fun u => by
    obtain ⟨i, γ, rfl⟩ := htr u
    exact ⟨Pi.single i (Submodule.Quotient.mk (o γ)), by rw [Ψ_single, permModuleToFun_mk, of_smul_delta]⟩
  intro f
  rw [fn_eq f]
  exact LinearMap.mem_range.1 (Submodule.sum_mem _ fun u _ => zsmul_mem (hd u) _)
theorem single_zsmul {M : I → Type} [∀ i, AddCommGroup (M i)] (i : I) (n : ℤ) (z : M i) :
    Pi.single i (n • z) = n • Pi.single i z := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]
theorem Ψ_inj (hinj : ∀ i i' (γ : Γ), γ • y i = y i' → i = i') (htr : ∀ u, ∃ i, ∃ γ : Γ, γ • y i = u)
    [Fintype Y] : Function.Injective (Ψ (Γ := Γ) y) := by
  choose iOf γOf hγ using htr
  let Ξ : Fn (Γ := Γ) Y →+ ∀ i, PermutationModule (MulAction.stabilizer Γ (y i)) := AddMonoidHom.mk'
    (fun f => ∑ u, f.val u • Pi.single (iOf u) (Submodule.Quotient.mk (o (γOf u))))
    fun a b => by simp only [RepresentationModule.val_add, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
  have hΞ : ∀ u, Ξ (dl u) = Pi.single (iOf u) (Submodule.Quotient.mk (o (γOf u))) := fun u => by
    change ∑ v, (dl u).val v • _ = _
    rw [Finset.sum_eq_single u (fun v _ hv => by rw [delta_val₂, if_neg hv, zero_zsmul])
      (fun h => absurd (Finset.mem_univ u) h), delta_val₂, if_pos rfl, one_zsmul]
  have key : ∀ (i j : I) (g γ' : Γ), γ' • y j = g • y i →
      (Pi.single j (Submodule.Quotient.mk (o γ')) : ∀ i, PermutationModule (MulAction.stabilizer Γ (y i))) =
        Pi.single i (Submodule.Quotient.mk (o g)) := by
    intro i j g γ' h
    obtain rfl := hinj j i (g⁻¹ * γ') (by rw [mul_smul, h, inv_smul_smul])
    congr 1
    exact permutationModule_mk_eq_of_mem (MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, h, inv_smul_smul]))
  have hs : ∀ i (a : IntGroupRing Γ), Ξ (Ψ (Γ := Γ) y (Pi.single i (Submodule.Quotient.mk a))) =
      Pi.single i (Submodule.Quotient.mk a) := by
    intro i a
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [Ψ_single, permModuleToFun_mk]
      change Ξ (o g • dl (y i)) = _
      rw [of_smul_delta, hΞ]
      exact key i _ g _ (hγ _)
    | add a b ha hb =>
      rw [Submodule.Quotient.mk_add, Pi.single_add, map_add, map_add, ha, hb]
    | smul n a ha =>
      rw [Submodule.Quotient.mk_smul, single_zsmul, map_zsmul, map_zsmul, ha]
  have hx : ∀ x, Ξ (Ψ (Γ := Γ) y x) = x := fun x => by
    rw [← Finset.univ_sum_single x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (x i)
    rw [← ha]
    exact hs i a
  intro a b e
  rw [← hx a, e, hx b]
theorem Ψ_bij (hinj : ∀ i i' (γ : Γ), γ • y i = y i' → i = i') (htr : ∀ u, ∃ i, ∃ γ : Γ, γ • y i = u)
    [Fintype Y] : Function.Bijective (Ψ (Γ := Γ) y) := ⟨Ψ_inj y hinj htr, Ψ_surj y htr⟩
end perm
theorem top_bij : Function.Bijective fun n : ℤ => n • (Submodule.Quotient.mk 1 : PermutationModule (⊤ : Subgroup Γ)) := by
  refine ⟨fun a b e => ?_, fun x => ?_⟩
  · let ε : IntGroupRing Γ →+* ℤ := (MonoidAlgebra.lift ℤ ℤ Γ 1).toRingHom
    have hε : ∀ x ∈ Submodule.span (IntGroupRing Γ) {x : IntGroupRing Γ | ∃ γ ∈ (⊤ : Subgroup Γ), x = o γ - 1}, ε x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨γ, -, rfl⟩ := hx
        simp [ε, o]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul r x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
    have e' : (Submodule.span (IntGroupRing Γ) {x : IntGroupRing Γ | ∃ γ ∈ (⊤ : Subgroup Γ), x = o γ - 1}).mkQ (a • (1 : IntGroupRing Γ)) =
        (Submodule.span (IntGroupRing Γ) {x : IntGroupRing Γ | ∃ γ ∈ (⊤ : Subgroup Γ), x = o γ - 1}).mkQ (b • (1 : IntGroupRing Γ)) := by
      rw [map_zsmul, map_zsmul]; exact e
    have := hε _ ((Submodule.Quotient.eq _).1 e')
    simpa [ε, sub_eq_zero] using this
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      refine ⟨1, ?_⟩
      dsimp only
      rw [one_smul, Submodule.mkQ_apply, show (1 : IntGroupRing Γ) = o 1 from (map_one o).symm]
      exact (permutationModule_mk_eq_of_mem (Subgroup.mem_top _)).symm
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      exact ⟨m + n, by dsimp only at hm hn ⊢; rw [add_smul, hm, hn, map_add]⟩
    | smul n a ha =>
      obtain ⟨m, hm⟩ := ha
      exact ⟨n * m, by dsimp only at hm ⊢; rw [mul_smul, hm, map_zsmul]⟩
end GroupRingRepresentationModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
end ComplementsTheory
