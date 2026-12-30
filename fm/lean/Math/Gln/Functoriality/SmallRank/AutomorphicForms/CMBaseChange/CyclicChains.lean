import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.Existence
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
namespace CMBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL

theorem cyc_of {E E' : Fld} [NumberField E] [NumberField E'] (le : E ≤ E') {d : ℕ} (hd : d.Prime) (nm : GalOver E E')
    (idx : (Gal E').relIndex (Gal E) = d) : ∃ s σ η, CycExt E E' d s σ η := by
  haveI : Fact d.Prime := ⟨hd⟩
  let N : Subgroup (Gal E) := (Gal E').subgroupOf (Gal E)
  haveI : N.Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    exact nm.2 g g.2 a ha⟩
  have hc : Nat.card (Gal E ⧸ N) = d := idx
  have hc' : Nat.card (Multiplicative (ZMod d)) = d := by simp
  obtain ⟨x, hx, s, hs⟩ : ∃ x : Gal E →* Multiplicative (ZMod d), (∀ g : Gal E, x g = 1 ↔ (g : G) ∈ Gal E') ∧
      ∃ s, x s = Multiplicative.ofAdd 1 := by
    let e := mulEquivOfPrimeCardEq hc hc'
    refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' N), fun g => ?_, ?_⟩
    · show e (g : Gal E ⧸ N) = 1 ↔ _
      rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    · obtain ⟨q, hq⟩ := e.surjective (Multiplicative.ofAdd 1)
      obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective N q
      exact ⟨s, hq⟩
  let ξ : G → Multiplicative (ZMod d) := fun g => if hg : g ∈ Gal E then x ⟨g, hg⟩ else 1
  have ee : ∀ g (hg : g ∈ Gal E), ξ g = x ⟨g, hg⟩ := fun g hg => dif_pos hg
  obtain ⟨σ, η, C⟩ := cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity E E' d ξ s hd le (fun a ha b hb => by
      rw [ee _ ha, ee _ hb, ee _ (mul_mem ha hb)]
      exact map_mul x ⟨a, ha⟩ ⟨b, hb⟩) (fun g hg => by rw [ee _ hg, hx]) s.2
    (by rw [ee _ s.2]; exact hs)
  exact ⟨s, σ, η, C⟩

theorem gal_le_gal_iff {E K : Fld} : Gal K ≤ Gal E ↔ E ≤ K := by
  refine ⟨fun h x hx => ?_, Gal_anti⟩
  have e := InfiniteGalois.fixedField_fixingSubgroup K
  rw [← e]
  rintro ⟨g, hg⟩
  exact mem_Gal.1 (h hg) x hx

theorem eq_of_gal_eq {E K : Fld} (h : Gal E = Gal K) : E = K :=
  le_antisymm (gal_le_gal_iff.1 h.ge) (gal_le_gal_iff.1 h.le)

theorem exists_subfield_gal_eq {L : Fld} [FiniteDimensional ℚ L] (H : Subgroup G) (h : Gal L ≤ H) : ∃ E : Fld, E ≤ L ∧ Gal E = H := by
  have o : IsOpen (Gal L : Set G) := IntermediateField.fixingSubgroup_isOpen L
  have c : IsClosed (H : Set G) := Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono h o)
  have e : Gal (IntermediateField.fixedField H) = H :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H, c⟩ : ClosedSubgroup G)
  exact ⟨_, gal_le_gal_iff.1 (by rw [e]; exact h), e⟩

theorem exists_relIndex_prime_between {A H : Subgroup G} (hAH : A ≤ H) (hn : ∀ h ∈ H, ∀ a ∈ A, h * a * h⁻¹ ∈ A) (hf : A.relIndex H ≠ 0)
    (ne : A ≠ H) : ∃ B, A < B ∧ B ≤ H ∧ (A.relIndex B).Prime := by
  let A₀ : Subgroup H := A.subgroupOf H
  haveI : A₀.Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    exact hn g g.2 a ha⟩
  haveI : A₀.FiniteIndex := ⟨hf⟩
  have c1 : Nat.card (H ⧸ A₀) ≠ 1 := fun e => ne (le_antisymm hAH (Subgroup.relIndex_eq_one.1 e))
  obtain ⟨p, hp, dv⟩ := Nat.exists_prime_and_dvd c1
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p dv
  let f := QuotientGroup.mk' A₀
  let B₀ : Subgroup H := (Subgroup.zpowers x).comap f
  have rI : A.relIndex (B₀.map H.subtype) = p := by
    rw [← Subgroup.relIndex_comap]
    have e1 : A.comap H.subtype = (⊥ : Subgroup (H ⧸ A₀)).comap f := by
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']; rfl
    rw [e1, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective A₀),
      Subgroup.relIndex_bot_left, Nat.card_zpowers, hx]
  have le : A ≤ B₀.map H.subtype := fun a ha => ⟨⟨a, hAH ha⟩, show (⟨a, hAH ha⟩ : H) ∈ B₀ from Subgroup.mem_comap.2 (by
    rw [show f ⟨a, hAH ha⟩ = 1 from (QuotientGroup.eq_one_iff _).2 (show (⟨a, hAH ha⟩ : H) ∈ A₀ from ha)]
    exact one_mem _), rfl⟩
  refine ⟨_, lt_of_le_of_ne le fun e => ?_, Subgroup.map_subtype_le _, rI ▸ hp⟩
  rw [← e, Subgroup.relIndex_self] at rI
  exact hp.one_lt.ne rI

theorem chain_of_commutator_mem_gal {E L : Fld} [FiniteDimensional ℚ L] (hc : ∀ a ∈ Gal E, ∀ b ∈ Gal E, a * b * a⁻¹ * b⁻¹ ∈ Gal L) :
    ∀ E', E ≤ E' → E' ≤ L → Chain E E' := by
  intro E'
  induction hm : (Gal E').relIndex (Gal E) using Nat.strong_induction_on generalizing E' with | _ m ih => ?_
  intro h1 h2
  have fE' : FiniteDimensional ℚ E' := .of_injective (IntermediateField.inclusion h2).toLinearMap (RingHom.injective _)
  have := BaseChangeAndInduction.Q.fin_idx E'
  haveI := Subgroup.isFiniteRelIndex_of_finiteIndex (H := Gal E') (K := Gal E)
  have hf : (Gal E').relIndex (Gal E) ≠ 0 := Subgroup.relIndex_ne_zero
  by_cases e : Gal E' = Gal E
  · rw [eq_of_gal_eq e]; exact Chain.refl E
  have hN : ∀ K : Fld, E ≤ K → K ≤ L → ∀ h ∈ Gal E, ∀ a ∈ Gal K, h * a * h⁻¹ ∈ Gal K := fun K k1 k2 h hh a ha => by
    have := Gal_anti k2 (hc h hh a (Gal_anti k1 ha))
    simpa [mul_assoc] using mul_mem this ha
  obtain ⟨B, lt, le, hp⟩ := exists_relIndex_prime_between (Gal_anti h1) (hN E' h1 h2) hf e
  obtain ⟨E₁, e1, e2⟩ := exists_subfield_gal_eq B ((Gal_anti h2).trans lt.le)
  subst e2
  have l1 : E ≤ E₁ := gal_le_gal_iff.1 le
  have l2 : E₁ ≤ E' := gal_le_gal_iff.1 lt.le
  have fE₁ : FiniteDimensional ℚ E₁ := .of_injective (IntermediateField.inclusion e1).toLinearMap (RingHom.injective _)
  have := nf E₁
  have := nf E'
  obtain ⟨s, σ, η, C⟩ := cyc_of l2 hp ⟨l2, fun g hg h hh => hN E' h1 h2 g (Gal_anti l1 hg) h hh⟩ rfl
  have mul := Subgroup.relIndex_mul_relIndex _ _ _ lt.le le
  refine Chain.step E E₁ E' _ s σ η C (ih _ ?_ E₁ rfl l1 e1) hp
  have := hp.two_le
  rw [← hm, ← mul]
  have : (Gal E₁).relIndex (Gal E) ≠ 0 := fun e => hf (by rw [← mul, e, mul_zero])
  nlinarith [Nat.pos_of_ne_zero this]

end CMBaseChange
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
namespace CMBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La WeilDeligneTheory IntermediateField

theorem exists_ringHom_complex_extend_of_isAlgebraic {F₀ E₀ : Type} [Field F₀] [Field E₀] [Algebra F₀ E₀] [Algebra.IsAlgebraic F₀ E₀] (ψ : F₀ →+* ℂ) :
    ∃ ψ₁ : E₀ →+* ℂ, ∀ a, ψ₁ (algebraMap F₀ E₀ a) = ψ a := by
  letI : Algebra F₀ ℂ := ψ.toAlgebra
  exact ⟨(IsAlgClosed.lift : E₀ →ₐ[F₀] ℂ), fun a => (IsAlgClosed.lift : E₀ →ₐ[F₀] ℂ).commutes a⟩

def complexConjAgreeOn (c : G) (E : Fld) : Prop := ∀ c', IsCx c' → ∀ x ∈ E, c' x = c x

theorem isComplexConj_conj {c : G} (h : IsCx c) (t : G) : IsCx (t⁻¹ * c * t) := by
  obtain ⟨φ, e⟩ := h
  refine ⟨φ.comp (t.toAlgHom : Qb →+* Qb), fun z => ?_⟩
  show φ (t (t⁻¹ (c (t z)))) = (starRingEnd ℂ) (φ (t z))
  rw [show t (t⁻¹ (c (t z))) = c (t z) from t.apply_symm_apply _, e]

theorem complexConjAgreeOn_of_isCMField {K : Fld} [NumberField K] [IsCMField K] {c : G} (hc : IsCx c) : complexConjAgreeOn c K := fun _ h' x hx =>
  (cc_eq h' ⟨x, hx⟩).symm.trans (cc_eq hc ⟨x, hx⟩)

def complexConjAgreeField (c : G) : Fld where
  carrier := {x | ∀ c', IsCx c' → c' x = c x}
  mul_mem' := fun a b c' h => by rw [map_mul, map_mul, a c' h, b c' h]
  add_mem' := fun a b c' h => by rw [map_add, map_add, a c' h, b c' h]
  algebraMap_mem' := fun r c' _ => by simp
  inv_mem' := fun _ a c' h => by rw [map_inv₀, map_inv₀, a c' h]

theorem smul_mem_complexConjAgreeField {c : G} (hc : IsCx c) (t : G) {x : Qb} (hx : x ∈ complexConjAgreeField c) : t x ∈ complexConjAgreeField c := fun c' h' => by
  have a : t⁻¹ (c' (t x)) = c x := hx _ (isComplexConj_conj h' t)
  have b : t⁻¹ (c (t x)) = c x := hx _ (isComplexConj_conj hc t)
  exact (t⁻¹ : G).injective (a.trans b.symm)

theorem exists_normalClosure_rat (K : Fld) [FiniteDimensional ℚ K] : ∃ L : Fld, FiniteDimensional ℚ L ∧ K ≤ L ∧
    (∀ (t : G) x, x ∈ L → t x ∈ L) ∧ ∀ Z : Fld, K ≤ Z → (∀ (t : G) x, x ∈ Z → t x ∈ Z) → L ≤ Z := by
  have : Normal ℚ Qb := IsGalois.to_normal
  refine ⟨_, ?_, le_normalClosure K, fun t x hx => ?_, fun Z h1 h2 => ?_⟩
  · infer_instance
  · exact normal_iff_forall_map_le'.1 inferInstance t ⟨x, hx, rfl⟩
  · rw [normalClosure_def'']
    refine iSup_le fun f => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h2 f x (h1 hx)

theorem isCMField_of_complexConjAgreeOn {E : Fld} [NumberField E] [IsTotallyComplex E] {c : G} (hc : IsCx c) (H : complexConjAgreeOn c E) : IsCMField E := by
  have hmem : ∀ x ∈ E, c x ∈ E := fun x hx => by
    have e := InfiniteGalois.fixedField_fixingSubgroup E
    rw [← e]
    rintro ⟨g, hg⟩
    have h' : g⁻¹ x = x := mem_Gal.1 (inv_mem hg) x hx
    have a := H _ (isComplexConj_conj hc g⁻¹) x hx
    rw [inv_inv] at a
    have a' : g (c (g⁻¹ x)) = c x := a
    rw [h'] at a'
    exact a'
  have sq : ∀ z, c (c z) = z := fun z => congrArg (fun g : G => g z) (complexConjugation_sq hc)
  let f : E →ₐ[ℚ] E := ((c : Qb ≃ₐ[ℚ] Qb).toAlgHom.comp E.val).codRestrict E.toSubalgebra fun x => hmem x x.2
  have ff : f.comp f = AlgHom.id ℚ E := AlgHom.ext fun x => Subtype.ext (sq x)
  let τ : E ≃ₐ[ℚ] E := AlgEquiv.ofAlgHom f f ff ff
  have t2 : τ ^ 2 = 1 := AlgEquiv.ext fun x => Subtype.ext (sq x)
  have t1 : τ ≠ 1 := fun h => by
    obtain ⟨φ, e⟩ := id hc
    let ψ : E →+* ℂ := φ.comp (algebraMap E Qb)
    have r : ComplexEmbedding.IsReal ψ := by
      rw [ComplexEmbedding.isReal_iff]
      ext x
      have : c x = x := congrArg (fun y : E => (y : Qb)) (AlgEquiv.congr_fun h x)
      show (starRingEnd ℂ) (φ x) = φ x
      rw [← e, this]
    exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk ψ))
      (InfinitePlace.isReal_mk_iff.2 r)
  have ord : orderOf τ = 2 := orderOf_eq_prime t2 t1
  let F' : IntermediateField ℚ E := IntermediateField.fixedField (Subgroup.zpowers τ)
  have fix : ∀ a : F', c (a : E) = (a : E) := fun a =>
    congrArg (fun y : E => (y : Qb)) ((IntermediateField.mem_fixedField_iff _ _).1 a.2 τ (Subgroup.mem_zpowers τ))
  have : IsTotallyReal F' := ⟨fun v => by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    ext a
    obtain ⟨ψ₁, e₁⟩ := exists_ringHom_complex_extend_of_isAlgebraic (E₀ := E) v.embedding
    obtain ⟨φ₁, e⟩ := ext_emb (k := E) ψ₁
    obtain ⟨c₁, h₁⟩ := exists_conj φ₁
    have x1 : c₁ ((a : E) : Qb) = ((a : E) : Qb) := (H c₁ ⟨φ₁, h₁⟩ _ (a : E).2).trans (fix a)
    have x2 : φ₁ ((a : E) : Qb) = v.embedding a := (e (a : E)).trans (e₁ a)
    show (starRingEnd ℂ) (v.embedding a) = v.embedding a
    rw [← x2, ← h₁, x1]⟩
  have : Module.Free F' E := Module.Free.of_divisionRing _ _
  have : Algebra.IsQuadraticExtension F' E :=
    { finrank_eq_two' := by rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, ord] }
  exact IsCMField.ofCMExtension F' E

theorem isTotallyComplex_of_isCMField_le {k E : Fld} [NumberField k] [IsCMField k] [NumberField E] (h : k ≤ E) : IsTotallyComplex E := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  exact isTotallyComplex_of_algebra (F := ↥k) (K := ↥E)

theorem f0 : F0 := by
  intro k _ _ B K _ _ hkK
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  obtain ⟨F, hF⟩ := ex_plus (k := k) inferInstance (.inr inferInstance)
  obtain ⟨F₁, hF₁⟩ := ex_plus (k := K) inferInstance (.inr inferInstance)
  have hK : complexConjAgreeOn c K := complexConjAgreeOn_of_isCMField hc
  refine ⟨?_, fun E _ h1 h2 => ?_, ?_, fun K' _ _ h' => ?_⟩
  · obtain ⟨u, E₀, q, e, ⟨m, x, a1, a2, a3⟩, d, δ, rest⟩ := id B
    refine ⟨?_, E₀, q, e.trans hkK, ⟨m, x, a1, hkK a2, a3⟩, d, δ, rest⟩
    refine (BaseChangeAndInduction.Q.unramifiedCM_iff_inertia_le hF₁).2 fun P hP g hg => ?_
    obtain ⟨gI, gF⟩ := Subgroup.mem_inf.1 hg
    rw [← BaseChangeAndInduction.Q.inf_eq hF hF₁ inferInstance hc hkK]
    exact ⟨(BaseChangeAndInduction.Q.unramifiedCM_iff_inertia_le hF).1 B.1 P hP ⟨gI, Gal_anti (BaseChangeAndInduction.Q.le_plus hF hF₁ hkK) gF⟩, gF⟩
  · have := isTotallyComplex_of_isCMField_le h1
    exact isCMField_of_complexConjAgreeOn hc fun c' h' x hx => hK c' h' x (h2 hx)
  · obtain ⟨L, fd, le, st, mn⟩ := exists_normalClosure_rat K
    have nL := nf L
    have := isTotallyComplex_of_isCMField_le (k := k) (hkK.trans le)
    have hS : L ≤ complexConjAgreeField c := mn _ (fun x hx c' h' => hK c' h' x hx) fun t x hx => smul_mem_complexConjAgreeField hc t hx
    refine ⟨L, nL, isCMField_of_complexConjAgreeOn hc fun c' h' x hx => hS hx c' h', le, hkK.trans le, fun g _ h hh => ?_⟩
    refine mem_Gal.2 fun x hx => ?_
    have : h (g⁻¹ x) = g⁻¹ x := mem_Gal.1 hh _ (st _ _ hx)
    show g (h (g⁻¹ x)) = x
    rw [this]
    exact g.apply_symm_apply x
  · obtain ⟨F', hF'⟩ := ex_plus (k := K') inferInstance (.inr inferInstance)
    exact BaseChangeAndInduction.Q.comp_cm hF hF₁ hF' inferInstance hc hkK h'

end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace CMBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory AutomorphicTensorProduct

variable {k L : Fld} [NumberField k] [NumberField L]

theorem mem_gal_of_conj_mem_gal (g : GalOver k L) {s t : G} (hs : s ∈ Gal k) (h : s⁻¹ * t * s ∈ Gal L) : t ∈ Gal L := by
  have := g.2 s hs _ h
  simpa [mul_assoc] using this

theorem splitIn_iff_decomposition_inf_le (g : GalOver k L) (h : k ≤ L) (P : Ideal Zb) (hP : P.IsMaximal) (v : AutomorphicTensorProduct.Pl k)
    (hv : P.under (𝓞 k) = v.asIdeal) : SplitIn h v ↔ Dec P ⊓ Gal k ≤ Gal L := by
  haveI := hP
  rw [BaseChangeAndInduction.Q.splitIn_iff]
  refine ⟨fun H => H P hP hv, fun H P' _ e t ht => ?_⟩
  obtain ⟨s, hs, rfl⟩ := trans_primes k P P' (hv.trans e.symm)
  obtain ⟨tD, tk⟩ := Subgroup.mem_inf.1 ht
  exact mem_gal_of_conj_mem_gal g hs (H (Subgroup.mem_inf.2 ⟨mem_Dec_smul.1 tD, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hs) tk) hs⟩))

theorem unramifiedIn_iff_inertia_inf_le (g : GalOver k L) (h : k ≤ L) (P : Ideal Zb) (hP : P.IsMaximal) (v : AutomorphicTensorProduct.Pl k)
    (hv : P.under (𝓞 k) = v.asIdeal) : UnrIn h v ↔ Ine P ⊓ Gal k ≤ Gal L := by
  haveI := hP
  refine ⟨fun H => BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn h H hv, fun H => ?_⟩
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k L Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [BaseChangeAndInduction.Q.ramification_inertia_unramified_place]
  intro q hq
  obtain ⟨P', hP', rfl, e⟩ := BaseChangeAndInduction.Q.exists_max h hq
  haveI := hP'
  obtain ⟨s, hs, rfl⟩ := trans_primes k P P' (hv.trans e.symm)
  refine (CharactersWithLocalConditions.dict k L _).1.2 ?_
  rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
  intro t ht
  obtain ⟨tI, tk⟩ := Subgroup.mem_inf.1 ht
  exact mem_gal_of_conj_mem_gal g hs (H (Subgroup.mem_inf.2 ⟨mem_Ine_smul.1 tI, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hs) tk) hs⟩))

theorem eventually_unramifiedIn (h : k ≤ L) : ∀ᶠ v in cofinite, UnrIn h v := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have fin := Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 k) (B := 𝓞 L))
  rw [Filter.eventually_cofinite]
  refine (fin.image (und h)).subset fun v hv => ?_
  have hv : ¬ UnrIn h v := hv
  rw [BaseChangeAndInduction.Q.ramification_inertia_unramified_place] at hv
  push Not at hv
  obtain ⟨q, hq, hn⟩ := hv
  have := hq.1
  have w : q ≠ ⊥ := fun e => v.ne_bot (by
    rw [hq.2.over, e]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 L)))
  refine ⟨⟨q, hq.1, w⟩, ?_, (AutomorphicTensorProduct.placeBelow_eq_iff₃ _ _ _).2 hq.2.over.symm⟩
  exact dvd_differentIdeal_iff.2 fun u => hn (Ideal.ramificationIdx_eq_one_iff.2 u)

theorem und_eq_of_under_eq {E E' : Fld} [NumberField E] [NumberField E'] (h : E ≤ E') (P : Ideal Zb) (v : AutomorphicTensorProduct.Pl E) (w : AutomorphicTensorProduct.Pl E')
    (hv : P.under (𝓞 E) = v.asIdeal) (hw : P.under (𝓞 E') = w.asIdeal) : und h w = v :=
  HeightOneSpectrum.ext ((AutomorphicTensorProduct.under_eq_placeUnder_of_under hw).symm.trans hv)

theorem inertiaDeg_eq_one_of_decomposition_le {E E' : Fld} [NumberField E] [NumberField E'] (h : E ≤ E') (P : Ideal Zb) (hP : P.IsMaximal) (w : AutomorphicTensorProduct.Pl E')
    (hw : P.under (𝓞 E') = w.asIdeal) (H : Dec P ⊓ Gal E ≤ Gal E') : fd h w = 1 := by
  haveI := hP
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower E E' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [BaseChangeAndInduction.Q.fd_eq, ← hw]
  exact ((CharactersWithLocalConditions.dict E E' P).2.2 (by rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]; exact H)).2

theorem splitIn_intermediate_of_splitIn (g : k ≤ L) {E E' : Fld} [NumberField E] [NumberField E'] (h : E ≤ E') (P : Ideal Zb)
    (hP : P.IsMaximal) (v : AutomorphicTensorProduct.Pl k) (u : AutomorphicTensorProduct.Pl E) (hv : P.under (𝓞 k) = v.asIdeal) (hu : P.under (𝓞 E) = u.asIdeal)
    (h₁ : k ≤ E) (h₂ : E' ≤ L) (H : SplitIn g v) : SplitIn h u := by
  rw [BaseChangeAndInduction.Q.splitIn_iff] at H ⊢
  intro P' m e t ht
  haveI := hP
  haveI := m
  obtain ⟨s, hs, rfl⟩ := trans_primes E P P' (hu.trans e.symm)
  have e' : (s • P).under (𝓞 k) = v.asIdeal := (BaseChangeAndInduction.Q.under_smul (Gal_anti h₁ hs) P).trans hv
  obtain ⟨tD, tk⟩ := Subgroup.mem_inf.1 ht
  exact Gal_anti h₂ (H _ m e' ⟨tD, Gal_anti h₁ tk⟩)

theorem commutator_decomposition_mem_gal_of_unramified (g : GalOver k L) (P : Ideal Zb) (hP : P.IsMaximal) (H : Ine P ⊓ Gal k ≤ Gal L) :
    ∀ a ∈ (Dec P ⊓ Gal k) ⊔ Gal L, ∀ b ∈ (Dec P ⊓ Gal k) ⊔ Gal L, a * b * a⁻¹ * b⁻¹ ∈ Gal L := by
  haveI := hP
  let N : Subgroup (Gal k) := (Gal L).subgroupOf (Gal k)
  haveI : N.Normal := ⟨fun a ha x => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    exact g.2 x x.2 a ha⟩
  obtain ⟨φ, hφ⟩ := exists_frob k P
  let φ' : Gal k := ⟨φ, hφ.1⟩
  let π := QuotientGroup.mk' N
  have pe : ∀ x : Gal k, (x : G) ∈ Gal L → π x = 1 := fun x hx => (QuotientGroup.eq_one_iff _).2 hx
  let W : Subgroup (Gal k) := (Subgroup.zpowers (π φ')).comap π
  have HW : (Dec P ⊓ Gal k) ⊔ Gal L ≤ W.map (Gal k).subtype := by
    refine sup_le (fun x hx => ?_) fun x hx => ⟨⟨x, Gal_anti g.1 hx⟩, ?_, rfl⟩
    · obtain ⟨xD, xk⟩ := Subgroup.mem_inf.1 hx
      refine ⟨⟨x, xk⟩, ?_, rfl⟩
      obtain ⟨j, i, hi, n, hn, e⟩ := cyc L g.1 hφ xk xD
      have hik : i ∈ Gal k := (Subgroup.mem_inf.1 hi).2
      have hnk : n ∈ Gal k := Gal_anti g.1 hn
      have e' : (⟨x, xk⟩ : Gal k) = φ' ^ j * ⟨i, hik⟩ * ⟨n, hnk⟩ := Subtype.ext e
      refine Subgroup.mem_comap.2 ⟨(j : ℤ), ?_⟩
      rw [e', map_mul, map_mul, pe ⟨i, hik⟩ (H hi), pe ⟨n, hnk⟩ hn, mul_one, mul_one, map_pow]
      exact zpow_natCast _ _
    · exact Subgroup.mem_comap.2 (by rw [pe ⟨x, Gal_anti g.1 hx⟩ hx]; exact one_mem _)
  intro a ha b hb
  obtain ⟨a', ⟨i, ai⟩, rfl⟩ := HW ha
  obtain ⟨b', ⟨j, bj⟩, rfl⟩ := HW hb
  have : π (a' * b' * a'⁻¹ * b'⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    have e1 : π a' = π φ' ^ i := ai.symm
    have e2 : π b' = π φ' ^ j := bj.symm
    rw [e1, e2, ← zpow_add, ← zpow_neg, ← zpow_add, ← zpow_neg, ← zpow_add]
    simp
  have m : a' * b' * a'⁻¹ * b'⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).1 this
  exact Subgroup.mem_subgroupOf.1 m

theorem exists_decompositionField_chain (g : GalOver k L) (P : Ideal Zb) (hP : P.IsMaximal) :
    ∃ E, IsDec k L E P ∧ (Ine P ⊓ Gal k ≤ Gal L → ∀ E', E ≤ E' → E' ≤ L → Chain E E') := by
  obtain ⟨E, le, e⟩ := exists_subfield_gal_eq ((Dec P ⊓ Gal k) ⊔ Gal L) le_sup_right
  refine ⟨E, ⟨gal_le_gal_iff.1 (e ▸ sup_le inf_le_right (Gal_anti g.1)), le, e⟩, fun H => chain_of_commutator_mem_gal ?_⟩
  rw [e]
  exact commutator_decomposition_mem_gal_of_unramified g P hP H

theorem f1 : F1 := fun k L _ _ g => ⟨fun P hP => splitIn_iff_decomposition_inf_le g g.1 P hP _ rfl, fun P hP => unramifiedIn_iff_inertia_inf_le g g.1 P hP _ rfl, eventually_unramifiedIn g.1,
  fun E E' _ _ h P hP => ⟨und_eq_of_under_eq h P _ _ rfl rfl, inertiaDeg_eq_one_of_decomposition_le h P hP _ rfl, splitIn_intermediate_of_splitIn g.1 h P hP _ _ rfl rfl⟩,
  fun P hP P' hP' e => by
    haveI := hP
    haveI := hP'
    exact trans_primes k P P' (congrArg HeightOneSpectrum.asIdeal e),
  fun v => ⟨(ptV k v).P, (ptV k v).max, HeightOneSpectrum.ext (ptV k v).ov⟩,
  fun P hP => exists_decompositionField_chain g P hP⟩

end CMBaseChange
end
end
