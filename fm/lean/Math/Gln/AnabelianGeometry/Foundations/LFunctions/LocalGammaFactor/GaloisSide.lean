import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.CosetSums
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.RootsAtPlace
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompactMatrixGroups.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main02
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR KroneckerEigenvalues ProductFormulaPart04 ProductFormulaPart05 CongruenceComparison RootsAtPlace RankOneTwistsMain FunctionFieldLFunctionRoots
variable {l r : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
theorem hm_top_galoisRep_val (σ : PurityGeneralLinear.Gal K l r) : IsMultiplicativeOn₄ ⊤ fun g => (σ.ρ g).val := ⟨by simp, fun a _ b _ => by simp⟩
theorem iv_unique {p f : ℕ} (hB : IsFunctionFieldCharPrimeToEll l p ka K) (σ : PurityGeneralLinear.Gal K l r) {x : P ka K} {s₀ : ClosureValuationSubring K} {Y Z} (h : IsInertiaInvariantRoots p ⊤ (fun g => (σ.ρ g).val) s₀ Y)
    (hb : ∀ s : ClosureValuationSubring K, below s = x.1 → (∃ g, act g s = s₀) ∧ dg p ⊤ s = f ∧ ∀ g, FrobAt g s ↔ Fr p g s f) (hZ : σ.HasInertiaInvariantRoots x Z) : Z = Y := by
  obtain ⟨s, g, hs, hg, k, b, M, h1, h2, h3, rfl⟩ := hZ
  obtain ⟨⟨c, rfl⟩, a2, a3⟩ := hb s hs
  have st : s ≠ ⊤ := nt (hs ▸ x.2.2)
  refine uq h (mv (H := ⊤) hB isOpen_univ (hm_top_galoisRep_val σ) st ⟨k, b, M, h1, fun v => (h2 v).trans (by simp), ?_, rfl⟩ trivial)
  have i := dif hB ((a3 g).1 hg) (a2 ▸ (lo (H := ⊤) hB isOpen_univ st).2)
  refine Eq.trans (Matrix.ext_iff_mulVec.2 fun v => ?_) h3
  have := (h2 _).1 ⟨v, rfl⟩ _ i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [← this, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel_left]
theorem galois_side_local_factor_eq_prod_mul (hT : LFunctionRationality) (hU : LFunctionDuality) (h4 : R1u) {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} (j₀ : Qb →+* PadicAlgClosure₃ l) {sq : PadicAlgClosure₃ l} (ok : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p)
    (hq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgClosure₃ l)) {T : Finset (P ka K)} (σ σ' : PurityGeneralLinear.Gal K l r) (hσ : ∀ g, (σ'.ρ g).val = (σ.ρ g⁻¹).val.transpose) {A : Sat ka K (PadicAlgClosure₃ l)}
    (hA : ∀ V ∉ T, σ.HasFrobeniusRootsAt V (A V)) {x₀ v : P ka K} (hx₀ : x₀ ∈ T) (hv : v.1 ∈ S) (dj : ∀ x ∈ T, x.1 ∉ S) : ∃ Y Y' : Sat ka K (PadicAlgClosure₃ l),
    (∀ x, 0 ∉ Y x ∧ 0 ∉ Y' x ∧ (Y' x).card ≤ r ∧ (∀ Z, σ.HasInertiaInvariantRoots x Z → Z = Y x) ∧ ∀ Z, σ'.HasInertiaInvariantRoots x Z → Z.map (sq ^ (2 * x.deg) / ·) = Y' x) ∧
    ∀ W : Sys C l S, W.c = 1 → ∃ m₀, ∀ m, m₀ ≤ m → ∀ ch D, IsArtinSchreierCharacter l ka C S m ch D → ∃ Bw Bd : Multiset (PadicAlgClosure₃ l),
      (A.mul ((ch.sat ka).mul (W.sat ka))).IsPartialLFunction₄ ({V | ∃ x ∈ T, x.1 = V} ∪ S) Bw 0 ∧ (A.mul ((ch.sat ka).mul (W.sat ka))).inv.IsPartialLFunction₄ ({V | ∃ x ∈ T, x.1 = V} ∪ S) Bd 0 ∧
      (Bw.map fun b => 1 - Polynomial.C b * X).prod * loc l ka T (Y'.mul ((ch.sat ka).mul (W.sat ka))) =
        (Bd.map fun b => 1 - Polynomial.C (sq ^ 2 / b) * X).prod * loc l ka T (Y.mul ((ch.sat ka).mul (W.sat ka))) := by
  have h3 := duality_three_holds
  have hF := f0_holds₂
  have h1 := p1 fundamentalIdentity_holds hF p0
  have h6 := p6
  have hB := bs ok hl
  have := ok.2.2.1
  have O : IsOpenGaloisSubgroup₂ (⊤ : Subgroup (GK K)) := isOpen_univ
  have r0 := r1 hB ok.2.1
  obtain ⟨m₀, h4⟩ := h4 l ka K C S j₀ sq ok hl hq
  choose N hN using int (Z := S) compactMatrixGroup_lemma_holds ok hl
  have hT' : ∀ x : P ka K, x ∈ T ↔ x.1 ∈ {V | ∃ x ∈ T, x.1 = V} := fun x => ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, e⟩ => Subtype.ext e ▸ h⟩
  have dj' : Disjoint {V | ∃ x ∈ T, x.1 = V} S := Set.disjoint_left.2 fun _ ⟨y, h, e⟩ => e ▸ dj y h
  have fR : {V | ∃ x ∈ T, x.1 = V}.Finite := T.finite_toSet.image _
  generalize {V | ∃ x ∈ T, x.1 = V} = R at *
  have f1 : IsEllAdicRepUnramifiedOff ⊤ R fun g => (σ.ρ g).val := ⟨hm_top_galoisRep_val σ, σ.cont.continuousOn, σ.fin.imp fun _ e => ⟨e.1, fun g _ => e.2 g⟩, fun g _ ⟨s, a, b⟩ => by
    obtain ⟨x, hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) a.1
    exact congrArg Units.val ((hA x fun e => a.2 (hx ▸ (hT' x).1 e)).1 s hx.symm g b)⟩
  have f2 : ∀ x : P ka K, x.1 ∉ R → A x = FrobeniusRootsAtPlace ka (fun g => (σ.ρ g).val) x := fun x hx => by
    obtain ⟨s, e, a⟩ := fx hB x
    exact ((hA x (mt (hT' x).1 hx)).2 s e _ a).symm
  have f3 : (fun g => (σ'.ρ g).val) = du fun g => (σ.ρ g).val := funext hσ
  obtain ⟨a, -, h4⟩ := h4 R fR dj' ⟨_, (hT' _).1 hx₀, x₀.2.2⟩
  obtain ⟨b, hb⟩ := p0 l _ ka K hB _ ok.2.1
  have hd := fun x => And.intro (hb x).1 ((hb x).2 _ (hb x).1).2.1
  have ro : ∀ {e} {g : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) e}, IsMultiplicativeOn₄ ⊤ g → ∀ x, IsUnramifiedAtPlace₃ g x → (g (fr C.p ⊤ (b x).1.out)⁻¹).charpoly.roots = FrobeniusRootsAtPlace ka g x := fun hg x hx =>
    congrArg roots (auxCountIdentity hB hg hx ⟨_, (hb x).1, (((hb x).2 _ (hb x).1).2.2 _).2 ((hd x).2 ▸ (lo hB O (b x).2).2)⟩ (fx hB x))
  choose Y Yv y1 y2 y3 y4 using fun x => h3 l _ ka K hB ⊤ _ _ _ O (b x).2 (isEllAdicRepUnramifiedOff_mono f1 (Set.subset_univ _))
  have y5 := fun x => h6 l _ ka K hB ⊤ _ _ _ _ O f1.1 (b x).2 (y1 x)
  have y6 := fun x => h6 l _ ka K hB ⊤ _ _ _ _ O (rcd f1).1 (b x).2 (y2 x)
  have p0 : (C.p : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 hB.1.ne_zero
  refine ⟨Y, fun x => (Yv x).map ((C.p : PadicAlgClosure₃ l) ^ dg C.p ⊤ (b x).1.out / ·), fun x => ⟨fun e => y4 x (by simp [e]), fun e => PowerSums₂.dv0 _ (fun y hy e => y4 x (by simp [← e, hy]))
    (pow_ne_zero _ p0) 0 e rfl, by simpa using (y6 x).2.1, fun Z => iv_unique hB σ (y1 x) (hb x).2, fun Z hZ => ?_⟩, fun W c2 => ⟨m₀ (N W), fun m hm ch D hD => ?_⟩⟩
  · beta_reduce; rw [iv_unique hB σ' (f3 ▸ y2 x) (hb x).2 hZ, pow_mul, hq, (hd x).2, pow_mul, Nat.cast_pow]
  generalize (fun g => (σ.ρ g).val) = f at *
  obtain ⟨w, w1, w2, -, -, w3⟩ := hN W c2
  obtain ⟨χ, x1, x2, -, x3, -⟩ := hN ch hD.1
  obtain ⟨c₀, D', d1, d2, z, -⟩ := h4 _ m hm ch D hD
  have ec : up (PadicAlgClosure₃ l) c₀ = fun g => (rd (PadicAlgClosure₃ l) χ g).det := funext fun g => (d1 ⟨g, _⟩).trans (x3 g).choose_spec.symm
  have fZ := fR.union z.fin.2.1
  have F1 := isEllAdicRepUnramifiedOff_mono f1 (Set.subset_union_left (t := S))
  have V1 := rcs x1 w1
  have V2 : ∀ x : P ka K, x.1 ∉ S → (ch.sat ka).mul (W.sat ka) x = FrobeniusRootsAtPlace ka _ x := fun x hx => by
    rw [(rs x1.1 w1.1 hD.2.1).2]; simp only [Sat.mul, x2 x (ui x1 hx), w2 x (ui w1 hx)]
  rw [← ec] at V1 V2
  have G1 := isEllAdicRepUnramifiedOff_tensor F1 (isEllAdicRepUnramifiedOff_mono V1 Set.subset_union_right)
  have G3 : ∀ x : P ka K, x.1 ∉ R ∪ S → A.mul ((ch.sat ka).mul (W.sat ka)) x = FrobeniusRootsAtPlace ka _ x := fun x hx => by
    rw [rt f1.1 V1.1, Sat.mul, V2 x fun e => hx (.inr e), f2 x fun e => hx (.inl e)]; rfl
  have wl : ∀ s : ClosureValuationSubring K, s ≠ ⊤ → below s ∈ S →
      (∃ g ∈ (⊤ : Subgroup (GK K)), ∃ c : PadicAlgClosure₃ l, InertAt g s ∧ c ≠ 1 ∧ tn f (sc (up _ c₀) (rd (PadicAlgClosure₃ l) w)) g = c • 1) ∧
      ∃ g ∈ (⊤ : Subgroup (GK K)), ∃ c : PadicAlgClosure₃ l, InertAt g s ∧ c ≠ 1 ∧ du (tn f (sc (up _ c₀) (rd (PadicAlgClosure₃ l) w))) g = c • 1 := fun s a1 a2 => by
    obtain ⟨g, g1, g2, g3⟩ := z.wi.2.2.2.2 s a1 a2
    have e1 := f1.2.2.2 g trivial ⟨s, ⟨a1, dj'.notMem_of_mem_right a2⟩, g2⟩
    have e2 : up (PadicAlgClosure₃ l) c₀ g ≠ 1 := fun e => g3 (Subtype.ext e)
    have e3 : tn f (sc (up _ c₀) (rd (PadicAlgClosure₃ l) w)) g = up (PadicAlgClosure₃ l) c₀ g • 1 := by
      simp [tn, sc, e1, w3 g g1, Matrix.kronecker_smul, Matrix.submatrix_smul]
    exact ⟨⟨g, trivial, _, g2, e2, e3⟩, g⁻¹, trivial, _, inertAt_inv₄ hB g2, e2, by simp [du, e3]⟩
  have sv : below (b v).1.out ∈ (R ∪ S) \ R := (hb v).1 ▸ ⟨.inr hv, dj'.notMem_of_mem_right hv⟩
  have wv := wl _ (b v).2 ((hb v).1 ▸ hv)
  obtain ⟨A₁, B₁, b1, b2, b3, b4, -⟩ := core hT h1 hB ok.2.1 fZ G1 (b v).2 Set.subset_union_left sv wv.1 G3
  obtain ⟨A₂, B₂, e1, e2, e3, e4, -⟩ := core (A := (A.mul ((ch.sat ka).mul (W.sat ka))).inv) hT h1 hB ok.2.1 fZ (rcd G1) (b v).2 Set.subset_union_left sv wv.2
    fun x hx => by rw [frobeniusRootsAtPlace_dual G1.1, Sat.inv, G3 x hx]; rfl
  choose! U Uv u1 u2 _ using fun s (hs : s ≠ ⊤) => h3 l _ ka K hB ⊤ s _ _ O hs (isEllAdicRepUnramifiedOff_mono G1 (Set.subset_univ _))
  have n1 : ∀ x ∈ T, U (b x).1.out = Sat.mul Y ((ch.sat ka).mul (W.sat ka)) x := fun x hx => by
    rw [uq ((y5 x).2.2.2.2 _ _ V1.1 fun g _ => ui V1 (dj x hx) _ (hb x).1 g) (u1 _ (b x).2), ro V1.1 x (ui V1 (dj x hx)), ← V2 x (dj x hx)]; rfl
  have n0 : ∀ x ∉ T, x.1 ∈ R ∪ S → U (b x).1.out = 0 ∧ Uv (b x).1.out = 0 := fun x hx h => by
    have := wl _ (b x).2 ((hb x).1 ▸ h.resolve_left (mt (hT' x).2 hx))
    exact ⟨(h6 l _ ka K hB ⊤ _ _ _ _ O G1.1 (b x).2 (u1 _ (b x).2)).2.2.2.1 this.1, (h6 l _ ka K hB ⊤ _ _ _ _ O (rcd G1).1 (b x).2 (u2 _ (b x).2)).2.2.2.1 this.2⟩
  refine ⟨B₁, B₂, b3, e3, expand_injective r0 ?_⟩
  have := hU l _ ka K hB ⊤ _ _ _ _ _ _ _ U Uv O fZ G1 b1 e1 fun s hs => ⟨u1 s hs, u2 s hs⟩
  rw [local_factor_eq_expand b hd T U _ (fun x hx => ⟨.inl ((hT' x).1 hx), n1 x hx⟩) fun x hx h => (n0 x hx h).1, ((hF l _ r0).2.2 _ _ e3.1 e2 e4).2.2.2, b4,
    local_factor_eq_expand b hd T _ (Sat.mul (fun x => (Yv x).map ((C.p : PadicAlgClosure₃ l) ^ dg C.p ⊤ (b x).1.out / ·)) ((ch.sat ka).mul (W.sat ka))) (fun x hx => ⟨.inl ((hT' x).1 hx), ?_⟩)
      fun x hx h => by simp only [(n0 x hx h).2, Multiset.map_zero]] at this
  · rw [map_mul, map_mul, hq, Nat.cast_pow]
    simpa only [pp, Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.map_map, Function.comp_def] using this
  have V3 := rcd V1
  rw [uq ((y6 x).2.2.2.2 _ _ V3.1 fun g _ => ui V3 (dj x hx) _ (hb x).1 g) (u2 _ (b x).2), ro V3.1 x (ui V3 (dj x hx)), frobeniusRootsAtPlace_dual V1.1, Sat.inv, ← V2 x (dj x hx)]
  generalize (ch.sat ka).mul (W.sat ka) = Q
  rw [Sat.mul, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun y _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun t _ => by simp [div_mul_eq_div_div]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
