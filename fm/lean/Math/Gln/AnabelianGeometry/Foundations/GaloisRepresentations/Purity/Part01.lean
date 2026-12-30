import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.GaloisSide
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part09
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TwistVanishing
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {r : ℕ}

theorem galoisRep_iso_symm {σ σ' : Gal K l r} (h : σ.Iso σ') : σ'.Iso σ := by
  obtain ⟨Q, h⟩ := h
  exact ⟨Q⁻¹, fun g => by rw [h]; group⟩

theorem galoisRep_unramified_of_iso {σ σ' : Gal K l r} (h : σ.Iso σ') {V : P ka K} (u : σ.Unr V) : σ'.Unr V := by
  obtain ⟨Q, h⟩ := h
  intro s hs g hg
  rw [h, u s hs g hg]; simp

theorem rt_of_iso {σ σ' : Gal K l r} (h : σ.Iso σ') {V : P ka K} {a} (u : σ.HasFrobeniusRootsAt V a) : σ'.HasFrobeniusRootsAt V a := by
  refine ⟨galoisRep_unramified_of_iso h u.1, fun s hs g hg => ?_⟩
  obtain ⟨Q, h⟩ := h
  rw [h, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  exact u.2 s hs g hg

theorem heckeEigen_congr_off_places {R : Type} [Field R] {sq : R} {S S' : ValuationSubringSet K} {φ : Fam ka K r → R} {A A' : Sat ka K R} (h : Eig sq S φ A)
    (e : ∀ V : P ka K, V.1 ∉ S' → V.1 ∉ S ∧ A V = A' V) : Eig sq S' φ A' := by
  obtain ⟨N, a, b, c⟩ := h
  exact ⟨N, a, b, fun V hV => (e V hV).2 ▸ c V (e V hV).1⟩

theorem cuspidal_mono_places {R : Type} [Field R] {sq : R} {S S' : ValuationSubringSet K} {A : Sat ka K R} (h : Cusp r sq S A)
    (e : ∀ V : P ka K, V.1 ∉ S' → V.1 ∉ S) : Cusp r sq S' A := by
  obtain ⟨a, φ, b⟩ := h
  exact ⟨a, φ, heckeEigen_congr_off_places b fun V hV => ⟨e V hV, rfl⟩⟩

theorem finite_setOf_place_mem {S : ValuationSubringSet K} (h : S.Finite) : {V : P ka K | V.1 ∈ S}.Finite :=
  h.preimage Subtype.val_injective.injOn

theorem mt_of_rt_outside_finite {S : ValuationSubringSet K} (h : S.Finite) {σ : Gal K l r} {A : Sat ka K (LadicAlgebraicClosure₂ l)} (e : ∀ V : P ka K, V.1 ∉ S → σ.HasFrobeniusRootsAt V (A V)) : MatchesAlmostEverywhere₃ σ A :=
  (finite_setOf_place_mem h).subset fun V hV => by_contra fun H => hV (e V H)

theorem not_mem_ramified_iff_unramified {σ : Gal K l r} {V : P ka K} : V.1 ∉ σ.Ram ka ↔ σ.Unr V :=
  ⟨fun h => by_contra fun H => h ⟨V, rfl, H⟩, fun u ⟨_, e, h⟩ => h ((Subtype.ext e : _ = V) ▸ u)⟩

theorem place_ne_top (V : P ka K) : V.1 ≠ ⊤ := V.2.2

theorem exists_genusZeroFrobeniusCriterion (wd : FunctionFieldLFunctionRoots.WeilDifferentialExists) [Finite ka] (hF : B.IsFunField ka K) (l : ℕ) [Fact l.Prime] : ∃ gen K0 om ψ, IsGlobalCharacterFrame ka K (LadicAlgebraicClosure₂ l) gen K0 om ψ := by
  obtain ⟨gen, K0, om, hW⟩ := wd ka K hF
  obtain ⟨ψ, hψ⟩ := ConstantExtensionBaseChange.exists_addChar_ne_one ka (PadicAlgCl l)
  exact ⟨gen, K0, om, ψ, ‹_›, hF, inferInstance, inferInstance, hW, hψ⟩

theorem exists_galois_rep_of_cuspidal (u0 : U0) (u1 : U1) [Finite ka] (hF : B.IsFunField ka K) (hl : (l : ka) ≠ 0) {sq : LadicAlgebraicClosure₂ l} (hsq : sq ^ 2 = Nat.card ka)
    (S : ValuationSubringSet K) (A : Sat ka K (LadicAlgebraicClosure₂ l)) (hS : S.Finite) (h : Cusp r sq S A) : ∃ σ : Gal K l r, σ.IsIrreducibleFiniteOrderDet ka ∧ ∀ V : P ka K, V.1 ∉ S → σ.HasFrobeniusRootsAt V (A V) := by
  have := FunctionFieldLFunctionRoots.infPl_holds ka K hF
  obtain ⟨y, y', hy⟩ := exists_pair_ne (P ka K)
  have k := fun y : P ka K => (u1 ka K l sq r hF hl hsq (insert y.1 S) (hS.insert _) ⟨_, Set.mem_insert _ _, place_ne_top y⟩ A).1.1
    (cuspidal_mono_places h fun V hV a => hV (Set.mem_insert_of_mem _ a))
  obtain ⟨σ, o, a⟩ := k y
  obtain ⟨σ', o', a'⟩ := k y'
  have i := ((u0 ka K l sq r hF hl hsq σ').2 σ A (mt_of_rt_outside_finite (hS.insert _) a') (mt_of_rt_outside_finite (hS.insert _) a)).2 o'
  refine ⟨σ, o, fun V hV => ?_⟩
  by_cases e : V = y
  · exact rt_of_iso i (a' V (by rintro (q | q); exacts [hy (e ▸ Subtype.ext q), hV q]))
  · exact a V (by rintro (q | q); exacts [e (Subtype.ext q), hV q])

theorem exists_cuspidal_of_galois_rep (wd : FunctionFieldLFunctionRoots.WeilDifferentialExists) (gu : CuspidalEigensystemTwoPlaces) (u0 : U0) (u1 : U1) [Finite ka] (hF : B.IsFunField ka K) (hl : (l : ka) ≠ 0) {sq : LadicAlgebraicClosure₂ l}
    (hsq : sq ^ 2 = Nat.card ka) (σ : Gal K l r) (o : σ.IsIrreducibleFiniteOrderDet ka) : ∃ A : Sat ka K (LadicAlgebraicClosure₂ l), Cusp r sq (σ.Ram ka) A ∧ ∀ V, σ.Unr V → σ.HasFrobeniusRootsAt V (A V) := by
  have := FunctionFieldLFunctionRoots.infPl_holds ka K hF
  obtain ⟨y, y', hy⟩ := exists_pair_ne (P ka K)
  obtain ⟨gen, K0, om, ψ, fr⟩ := exists_genusZeroFrobeniusCriterion wd hF l
  choose! A hA using fun V u => ((u0 ka K l sq r hF hl hsq σ).1 V u).exists
  let T := (finite_setOf_place_mem (ka := ka) o.2.1).toFinset
  have hT : ∀ V, V ∈ T ↔ V.1 ∈ σ.Ram ka := fun V => Set.Finite.mem_toFinset _
  have k := fun y : P ka K => (u1 ka K l sq r hF hl hsq (sS (insert y T)) ((insert y T).finite_toSet.image Subtype.val)
    ⟨_, val_mem_sS_iff_mem.2 (Finset.mem_insert_self _ _), place_ne_top y⟩ A).1.2
    ⟨σ, o, fun V hV => hA V (not_mem_ramified_iff_unramified.1 fun q => hV (val_mem_sS_iff_mem.2 (Finset.mem_insert_of_mem ((hT V).2 q))))⟩
  exact ⟨A, cuspidal_mono_places (gu ka K _ gen K0 om ψ r fr sq T A y y' hsq hy (k y) (k y')) fun V hV q => hV ((hT V).1 (val_mem_sS_iff_mem.1 q)), hA⟩

theorem exists_companion_galoisRep (wd : FunctionFieldLFunctionRoots.WeilDifferentialExists) (cj : WhittakerChangeOfValues) (gu : CuspidalEigensystemTwoPlaces) (u0 : U0) (u1 : U1) [Finite ka] (hF : B.IsFunField ka K) (hl : (l : ka) ≠ 0) {sq : LadicAlgebraicClosure₂ l}
    (hsq : sq ^ 2 = Nat.card ka) {l' : ℕ} [Fact l'.Prime] (hl' : (l' : ka) ≠ 0) (e : LadicAlgebraicClosure₂ l →+* LadicAlgebraicClosure₂ l') (σ : Gal K l r) (o : σ.IsIrreducibleFiniteOrderDet ka) :
    ∃ σ' : Gal K l' r, σ'.IsIrreducibleFiniteOrderDet ka ∧ ∀ (V : P ka K) a, σ.HasFrobeniusRootsAt V a → σ'.HasFrobeniusRootsAt V (a.map e) := by
  obtain ⟨gen, K0, om, ψ, fr⟩ := exists_genusZeroFrobeniusCriterion wd hF l
  obtain ⟨A, ⟨hr, φ, N, c, ⟨g, ag, ng⟩, d⟩, hA⟩ := exists_cuspidal_of_galois_rep wd gu u0 u1 hF hl hsq σ o
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨-, c1, -, -, c2⟩ := cj ka K _ gen K0 om ψ k fr _ e N φ φ
  obtain ⟨σ', o', h⟩ := exists_galois_rep_of_cuspidal u0 u1 hF hl' (sq := e sq) (by rw [← map_pow, hsq, map_natCast]) _ (fun V => (A V).map e) o.2.1
    ⟨hr, e ∘ φ, N, c1 c, ⟨g, ag, (map_ne_zero e).2 ng⟩, fun V hV => ⟨(d V hV).1, c2 _ _ _ (d V hV).2⟩⟩
  refine ⟨σ', o', fun V a ha => ?_⟩
  rw [((u0 ka K l sq _ hF hl hsq σ).1 V ha.1).unique ha (hA V ha.1)]
  exact h V (not_mem_ramified_iff_unramified.2 ha.1)

theorem heckeEigenAt_congr_adelic {R : Type} [Field R] {sq : R} {φ F : Fam ka K r → R} (h : ∀ g, IsAdelicFamily g → φ g = F g) {V : P ka K} {a} (e : EigAt sq F V a) :
    EigAt sq φ V a := by
  refine ⟨e.1, fun n t ht g hg => ?_⟩
  rw [h g hg, ← e.2 n t ht g hg]
  refine finsum_congr fun c => finsum_congr fun _ => h _ (adelic_mul hg ((Set.finite_singleton V).subset fun W hW => ?_))
  by_contra H
  exact hW (by rw [Pi.mulSingle_eq_of_ne H]; exact one_mem _)

theorem agreeAlmostEverywhere_of_eq_sum_translates (g0 : G0) (g1 : G1) (tw : CuspFormTwistsAndAdjoints) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ} (fr : IsGlobalCharacterFrame ka K (LadicAlgebraicClosure₂ l) gen K0 om ψ) {sq : LadicAlgebraicClosure₂ l}
    (hsq : sq ^ 2 = Nat.card ka) {S S' : ValuationSubringSet K} {φ φ' : Fam ka K r → LadicAlgebraicClosure₂ l} {A A' : Sat ka K (LadicAlgebraicClosure₂ l)} (hS : S.Finite) (hS' : S'.Finite)
    (E : Eig sq S φ A) (E' : Eig sq S' φ' A') (c : Fam ka K r →₀ LadicAlgebraicClosure₂ l) (hc : ∀ h ∈ c.support, IsAdelicFamily h)
    (hφ : ∀ g, IsAdelicFamily g → φ' g = c.sum fun h x => x * φ (g * h)) : AgreeAlmostEverywhere A A' := by
  obtain ⟨N, a, -, d⟩ := E
  obtain ⟨N', a', n', d'⟩ := E'
  have f := ((finite_setOf_place_mem (ka := ka) hS).union (finite_setOf_place_mem hS')).union (c.support.finite_toSet.biUnion hc)
  have hT : ∀ V, V ∉ f.toFinset → V.1 ∉ S ∧ V.1 ∉ S' ∧ ∀ h ∈ c.support, h V ∈ Kx r V := fun V hV => by
    rw [Set.Finite.mem_toFinset] at hV
    exact ⟨fun q => hV (.inl (.inl q)), fun q => hV (.inl (.inr q)), fun h p => by_contra fun q => hV (.inr (Set.mem_biUnion p q))⟩
  generalize f.toFinset = T at hT
  refine T.finite_toSet.subset fun V hV => by_contra fun H => hV ?_
  obtain ⟨v1, v2, -⟩ := hT V H
  cases r with
  | zero => rw [Multiset.card_eq_zero.1 (d V v1).2.1, Multiset.card_eq_zero.1 (d' V v2).2.1]
  | succ k =>
  have up : ∀ V : P ka K, ∃ t : Kˣ, B.IsUnif V (t : K) := fun V => by
    obtain ⟨t, ht⟩ := fr.2.2.2.2.1.2.2.1 V
    lift t to Kˣ using Ne.isUnit fun e => B.Voc_unif_ne_zero V ht (by rw [e, map_zero])
    exact ⟨t, ht⟩
  choose pi hpi using up
  let tr : Fam ka K (k + 1) → Fam ka K (k + 1) := fun u V => if V ∈ T then u V else 1
  have t1 : ∀ u, IsSupportedOnPlaces₂ T (tr u) := fun u V hV => if_neg hV
  have t2 : ∀ u ∈ c.support, ∀ g, IsAdelicFamily g → φ (g * tr u) = φ (g * u) := fun u hu g hg => by
    rw [← a.2.2.1 _ ((tr u)⁻¹ * u) (adelic_mul hg (ad_of_onS (t1 u))) fun V => by
      by_cases e : V ∈ T
      · simpa [tr, e] using cong_one₂ V _
      · simpa [tr, e, (d V (hT V e).1).1] using cong_zero_of_mem_Kx ((hT V e).2.2 u hu)]
    simp [mul_assoc]
  have mF : (∑ u ∈ c.support, c u • fun g => φ (g * tr u)) ∈ TranslateSpan T φ :=
    Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, t1 u, rfl⟩)
  obtain ⟨L, -, eL⟩ := isHeckeEigenOrZero_of_mem_translateSpan (S' := sS T) (sq := sq) (A := A) g0 g1 fr hpi (fun V => val_mem_sS_iff_mem.2)
    ⟨_, a, fun V hV => d V (hT V (mt val_mem_sS_iff_mem.2 hV)).1⟩ mF
  refine ((tw ka K _ gen K0 om ψ _ fr sq N' φ' φ' V _ hsq (au_top_of_isFiniteOrderCuspForm a') (d' V v2).1 (d' V v2).2).2.1 _ n'
    (heckeEigenAt_congr_adelic (fun g hg => ?_) (eL V (mt val_mem_sS_iff_mem.1 H)).2)).1
  rw [hφ g hg, Finset.sum_apply]
  exact Finset.sum_congr rfl fun u hu => congrArg (c u * ·) (t2 u hu g hg).symm

theorem langlands_correspondence_function_field_of_hypotheses : FunctionFieldLFunctionRoots.WeilDifferentialExists → OmC → CuspFormHypothesesConjunction → B2.CuspidalEigensystemTwoPlaces → U0 → U1 → U2 → U3 → LC := by
  rintro wd oc ⟨-, -, -, -, g0, g1, -, -, -, -, -, -, -, -, -, -, -, -, -, tw, -, -, -, -, -, -, -, cj, -⟩ gu u0 u1 u2 u3
    ka K _ _ _ _ l _ sq r hF hl hsq
  have w0 := u0 ka K l sq r hF hl hsq
  refine ⟨exists_galois_rep_of_cuspidal u0 u1 hF hl hsq, exists_cuspidal_of_galois_rep wd gu u0 u1 hF hl hsq, fun σ σ' A A' o m m' => ⟨fun i => ?_, fun e => ?_⟩,
    fun S S' φ φ' A A' hS hS' E E' => ⟨fun e => ?_, fun ⟨c, hc, h⟩ => ?_⟩, fun σ o => ⟨(w0 σ).1, ?_, fun l' _ j j' hl' => ?_⟩⟩
  · refine (Set.Finite.union m m').subset fun V hV => by_contra fun H => hV ?_
    have a : σ.HasFrobeniusRootsAt V (A V) := by_contra fun q => H (.inl q)
    have a' : σ'.HasFrobeniusRootsAt V (A' V) := by_contra fun q => H (.inr q)
    exact ((w0 σ').1 V a'.1).unique (rt_of_iso i a) a'
  · refine ((w0 σ).2 σ' A m ((Set.Finite.union e m').subset fun V hV => by_contra fun H => hV ?_)).2 o
    have a : A V = A' V := by_contra fun q => H (.inl q)
    rw [a]
    exact by_contra fun q => H (.inr q)
  · have f := ((finite_setOf_place_mem (ka := ka) hS).union (finite_setOf_place_mem hS')).union e
    have hT : ∀ V : P ka K, V.1 ∉ sS f.toFinset → V.1 ∉ S ∧ V.1 ∉ S' ∧ A V = A' V := fun V hV => by
      rw [val_mem_sS_iff_mem, Set.Finite.mem_toFinset] at hV
      exact ⟨fun q => hV (.inl (.inl q)), fun q => hV (.inl (.inr q)), by_contra fun q => hV (.inr q)⟩
    obtain ⟨c, hc, h⟩ := u2 ka K l sq r hF hl hsq _ φ φ' A' (heckeEigen_congr_off_places E fun V hV => ⟨(hT V hV).1, (hT V hV).2.2⟩)
      (heckeEigen_congr_off_places E' fun V hV => ⟨(hT V hV).2.1, rfl⟩)
    refine ⟨c, fun u hu => f.toFinset.finite_toSet.subset fun V hV => by_contra fun H => hV ?_, h⟩
    rw [hc u hu V H]; exact one_mem _
  · obtain ⟨gen, K0, om, ψ, fr⟩ := exists_genusZeroFrobeniusCriterion wd hF l
    exact agreeAlmostEverywhere_of_eq_sum_translates g0 g1 tw fr hsq hS hS' E E' c hc h
  · obtain ⟨A, cu, hA⟩ := exists_cuspidal_of_galois_rep wd gu u0 u1 hF hl hsq σ o
    obtain ⟨E, fE, h⟩ := u3 ka K l sq r hF hl hsq _ A cu
    refine ⟨E, fE, fun V a ha => ?_⟩
    obtain rfl := ((w0 σ).1 V ha.1).unique ha (hA V ha.1)
    have hV := not_mem_ramified_iff_unramified.2 ha.1
    have := FunctionFieldLFunctionRoots.infPl_holds ka K hF
    obtain ⟨y, hy⟩ := exists_ne V
    refine ⟨(h V hV).1, fun x hx => ⟨?_, (h V hV).2 x hx⟩⟩
    exact (u1 ka K l sq r hF hl hsq (insert y.1 (σ.Ram ka)) (o.2.1.insert _) ⟨_, Set.mem_insert _ _, place_ne_top y⟩ A).2
      (cuspidal_mono_places cu fun V hV a => hV (Set.mem_insert_of_mem _ a)) V (by rintro (q | q); exacts [hy (Subtype.ext q).symm, hV q]) x hx
  · have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
    let i : Qb →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom
    obtain ⟨e1, h1⟩ := oc l j i
    obtain ⟨e2, h2⟩ := oc l' j' i
    let e := e1.trans e2.symm
    have he : ∀ x, e (j x) = j' x := fun x => by simp [e, h1, ← h2]
    have hs' : e sq ^ 2 = Nat.card ka := by rw [← map_pow, hsq, map_natCast]
    obtain ⟨σ', o', h⟩ := exists_companion_galoisRep wd cj gu u0 u1 hF hl hsq hl' e.toRingHom σ o
    obtain ⟨τ, -, h'⟩ := exists_companion_galoisRep wd cj gu u0 u1 hF hl' hs' hl e.symm.toRingHom σ' o'
    obtain ⟨A, -, hA⟩ := exists_cuspidal_of_galois_rep wd gu u0 u1 hF hl hsq σ o
    have is := ((w0 σ).2 τ A (mt_of_rt_outside_finite o.2.1 fun V hV => hA V (not_mem_ramified_iff_unramified.1 hV))
      (mt_of_rt_outside_finite o.2.1 fun V hV => by simpa using h' V _ (h V _ (hA V (not_mem_ramified_iff_unramified.1 hV))))).2 o
    refine ⟨σ', o', fun V => ⟨⟨fun u => ?_, fun u => (h V _ (hA V u)).1⟩, fun a ha => by simpa [he] using h V _ ha⟩⟩
    obtain ⟨a, ha, -⟩ := (u0 ka K l' _ r hF hl' hs' σ').1 V u
    exact galoisRep_unramified_of_iso (galoisRep_iso_symm is) (h' V a ha).1
end PadicSections.G.PurityGeneralLinear
