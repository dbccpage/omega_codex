import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.GaloisSide
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.PowerSums
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SatakeAtPlace
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {C : CoordinateChart K} {S : ValuationSubringSet K}
theorem mem_constantExtensionSubgroup_one (h : FunctionFieldLanglands.IsAdmissibleCurveCoordinates C ka S) (g : GK K) : g ∈ ConstantExtensionFixingSubgroup C 1 := by
  have := h.2.2.1
  have := Fintype.ofFinite ka
  rw [ConstantExtensionFixingSubgroup, mem_fixingSubgroup_iff]
  intro x hx
  have hq : Fintype.card ka = C.p ^ (C.f * 1) := by rw [← Nat.card_eq_fintype_card, h.2.1, mul_one]
  have hne := FiniteField.X_pow_card_sub_X_ne_zero ka (Fintype.one_lt_card (α := ka))
  have hs : (Polynomial.X ^ Fintype.card ka - Polynomial.X : Polynomial ka).Splits := by
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq ka Fintype.one_lt_card]; rfl
  obtain ⟨c, rfl⟩ := hs.mem_range_of_isRoot hne (i := algebraMap ka (Cl K)) (x := x) (by
    simpa [Polynomial.IsRoot, hq, sub_eq_zero, Fx] using hx)
  exact g.commutes (algebraMap ka K c)
theorem isOfFinOrder_character_iff_finite_range {G F : Type} [Group G] [Field F] (f : G →* Fˣ) : IsOfFinOrder f ↔ (Set.range f).Finite := by
  rw [isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨n, hn, e⟩
    have : NeZero n := ⟨hn.ne'⟩
    refine (show (rootsOfUnity n F : Set Fˣ).Finite from (inferInstance : Finite (rootsOfUnity n F))).subset ?_
    rintro _ ⟨g, rfl⟩
    exact (mem_rootsOfUnity n _).2 (DFunLike.congr_fun e g)
  · intro h
    have : Finite f.range := h.to_subtype
    refine ⟨Nat.card f.range, Nat.card_pos, MonoidHom.ext fun g => ?_⟩
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨f g, g, rfl⟩ : f.range)))
theorem satake_eq_of_unique_frobenius_roots (R : Sys C l S) (m : ∀ g, g ∈ ConstantExtensionFixingSubgroup C R.c) (σ : Gal K l R.d) (e : ∀ g : ConstantExtensionFixingSubgroup C R.c, R.ρ g = σ.ρ g)
    (V : P ka K) (u : ∃! a, σ.HasFrobeniusRootsAt V a) {a} (ha : σ.HasFrobeniusRootsAt V a) : R.sat ka V = a := by
  have x : ∃ g : ConstantExtensionFixingSubgroup C R.c, ∃ s, below s = V.1 ∧ FrobAt (g : GK K) s := by
    by_contra n
    have q : ∀ b, σ.HasFrobeniusRootsAt V b := fun b => ⟨ha.1, fun s hs g hg => (n ⟨⟨g, m g⟩, s, hs, hg⟩).elim⟩
    simpa using u.unique (q 0) (q {0})
  obtain ⟨s, hs, hg⟩ := x.choose_spec
  rw [Sys.sat, dif_pos x, e]
  exact ha.2 s hs _ hg
theorem rank_one_correspondence_of_lang : HCh → HAv → LanglandsCorrespondenceForAll → U0 → U1 := by
  intro hc hav hL h0 ka K _ _ _ _ l _ sq r hK hl hsq S hS hV A
  obtain ⟨C, ok⟩ := hc ka K S hK hS hV
  have := Fact.mk ok.1
  have := Fintype.ofFinite ka
  have : CharP ka C.p := charP_of_card_eq_prime_pow (f := C.f) (by rw [← ok.2.1, Nat.card_eq_fintype_card])
  have lp : l ≠ C.p := fun e => hl (by rw [e]; exact CharP.cast_eq_zero _ _)
  have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  have j : Qb →+* LadicAlgebraicClosure₂ l := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := LadicAlgebraicClosure₂ l)).toRingHom
  have sq' : sq ^ 2 = ((C.p ^ C.f : ℕ) : LadicAlgebraicClosure₂ l) := ok.2.1 ▸ hsq
  have av : PointsAndPlaces l ka C S := hav l ka K C S j sq ok lp sq'
  obtain ⟨L1, L2⟩ := hL l ka K C S j sq ok lp sq'
  have u := fun σ => (h0 ka K l sq r hK hl hsq σ).1
  refine ⟨⟨fun cu => ?_, fun ⟨σ, o, rt⟩ => ?_⟩, fun cu V hV x hx io => ?_⟩
  · obtain ⟨R, c1, rfl, -, fd, sp, e⟩ := L1 r A cu
    have m : ∀ g, g ∈ ConstantExtensionFixingSubgroup C R.c := fun g => c1 ▸ mem_constantExtensionSubgroup_one ok g
    let σ : Gal K l R.d := ⟨R.ρ.comp ((MonoidHom.id _).codRestrict _ m),
      continuous_matrix fun i j => (R.cont i j).comp (continuous_id.subtype_mk m), R.fin.imp fun _ e => ⟨e.1, fun _ => e.2 _⟩⟩
    have un : ∀ V : P ka K, V.1 ∉ S → σ.Unr V := fun V hV s hs g hg =>
      R.unr s (fun t => V.2.2 (by rw [← hs, t]; rfl)) (hs ▸ hV) ⟨g, m g⟩ hg
    refine ⟨σ, ⟨cu.1, hS.subset ?_, ?_, (isOfFinOrder_character_iff_finite_range _).2 (fd.subset ?_)⟩, fun V hV => ?_⟩
    · rintro _ ⟨x, rfl, n⟩
      exact not_not.1 fun t => n (un x t)
    · refine eq_top_iff.2 (sp.ge.trans (Submodule.span_mono ?_))
      rintro _ ⟨g, rfl⟩
      exact ⟨g.1, rfl⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨⟨g, m g⟩, rfl⟩
    · obtain ⟨a, ha⟩ := (u σ V (un V hV)).exists
      rwa [← e V hV, satake_eq_of_unique_frobenius_roots R m σ (fun _ => rfl) V (u σ V (un V hV)) ha]
  · let R : Sys C l S := ⟨1, r, le_rfl, σ.ρ.comp (ConstantExtensionFixingSubgroup C 1).subtype,
      fun i j => (σ.cont.matrix_elem i j).comp continuous_subtype_val, σ.fin.imp fun _ e => ⟨e.1, fun _ => e.2 _⟩,
      fun s hs n g hg => by
        obtain ⟨V, hV⟩ := ConstantExtensionBaseChange.exists_place_below_eq ok hs
        exact (rt V (hV ▸ n)).1 s hV g hg⟩
    have m := mem_constantExtensionSubgroup_one ok
    obtain ⟨k, φ, N, a, b, c⟩ := L2 R rfl o.1 (eq_top_iff.2 (o.2.2.1.ge.trans (Submodule.span_mono (by
      rintro _ ⟨g, rfl⟩; exact ⟨⟨g, m g⟩, rfl⟩)))) (((isOfFinOrder_character_iff_finite_range _).1 o.2.2.2).subset (by
      rintro _ ⟨g, rfl⟩; exact ⟨g.1, rfl⟩))
    refine ⟨k, φ, N, a, b, fun V hV => ?_⟩
    rw [← satake_eq_of_unique_frobenius_roots R m σ (fun _ => rfl) V (u σ V (rt V hV).1) (rt V hV)]
    exact c V hV
  · obtain ⟨R, c1, -, pu, -, -, e⟩ := L1 r A cu
    obtain ⟨-, -, z, hz, t⟩ := CuspidalMatchingPowerSums.sat ok av R c1 V hV
    exact pu io _ z hz x (by rwa [← t R c1, e V hV])
end PadicSections.G.PurityGeneralLinear
