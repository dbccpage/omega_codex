import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.RootsAtPlace
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.Part06
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR KroneckerEigenvalues ProductFormulaPart04 ProductFormulaPart05 CongruenceComparison RootsAtPlace RankOneTwistsMain FunctionFieldLFunctionRoots
theorem uniformProductFormulaImplication_holds : UniformProductFormulaImplication₂ := by
  intro _ hL hT hU h3 hF h0 h1 k3 h4 h6 l _ ka K _ _ _ C _ S j₀ sq ok hl hq
  have hB := bs ok hl
  have O : IsOpenGaloisSubgroup₂ (⊤ : Subgroup (GK K)) := isOpen_univ
  have r0 := r1 hB ok.2.1
  obtain ⟨m₀, h4⟩ := h4 l ka K C S j₀ sq ok hl hq
  choose N hN using int (Z := S) hL ok hl
  refine ⟨fun W => m₀ (N W), fun T σ ⟨x₀, hx₀⟩ ⟨v, hv⟩ dj c1 => ?_⟩
  have hT' : ∀ x : P ka K, x ∈ T ↔ x.1 ∈ {V | ∃ x ∈ T, x.1 = V} := fun x => ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, e⟩ => Subtype.ext e ▸ h⟩
  have dj' : Disjoint {V | ∃ x ∈ T, x.1 = V} S := Set.disjoint_left.2 fun _ ⟨y, h, e⟩ => e ▸ dj y h
  have fR : {V | ∃ x ∈ T, x.1 = V}.Finite := T.finite_toSet.image _
  rw [Set.union_comm S]
  generalize {V | ∃ x ∈ T, x.1 = V} = R at *
  obtain ⟨f, f1, f2, f3, -⟩ := (int hL ok hl σ).choose_spec c1
  obtain ⟨a, h4⟩ := h4 R _ f fR dj' ⟨_, (hT' _).1 hx₀, x₀.2.2⟩ f1
  obtain ⟨b, hb⟩ := h0 l _ ka K hB _ ok.2.1
  have hd := fun x => And.intro (hb x).1 ((hb x).2 _ (hb x).1).2.1
  have ro : ∀ {e} {g : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) e}, IsMultiplicativeOn₄ ⊤ g → ∀ x, IsUnramifiedAtPlace₃ g x → (g (fr C.p ⊤ (b x).1.out)⁻¹).charpoly.roots = FrobeniusRootsAtPlace ka g x := fun hg x hx =>
    congrArg roots (auxCountIdentity hB hg hx ⟨_, (hb x).1, (((hb x).2 _ (hb x).1).2.2 _).2 ((hd x).2 ▸ (lo hB O (b x).2).2)⟩ (fx hB x))
  choose Y Yv y1 y2 y3 y4 using fun x => h3 l _ ka K hB ⊤ _ _ _ O (b x).2 (isEllAdicRepUnramifiedOff_mono f1 (Set.subset_univ _))
  have y5 := fun x => h6 l _ ka K hB ⊤ _ _ _ _ O f1.1 (b x).2 (y1 x)
  have y6 := fun x => h6 l _ ka K hB ⊤ _ _ _ _ O (rcd f1).1 (b x).2 (y2 x)
  have p0 : (C.p : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 hB.1.ne_zero
  refine ⟨fun x => a x.1, Y, fun x => (Yv x).map ((C.p : PadicAlgClosure₃ l) ^ dg C.p ⊤ (b x).1.out / ·), fun x _ => ⟨(y5 x).2.1, by simpa using (y6 x).2.1, fun e => ?_⟩,
    fun W c2 m hm ch D hD => ?_⟩
  · have u : IsUnramifiedAtPlace₃ (rd (PadicAlgClosure₃ l) f) x := fun s hs i hi => by
      obtain ⟨g, rfl⟩ := InfinitelyManyPlacesLemmas.conj _ _ ((hb x).1.trans hs.symm)
      exact ((h6 l _ ka K hB ⊤ _ _ _ _ O f1.1 (LocalFrobenius.act_ne g (b x).2) (((y5 x).1 g trivial _).2 rfl)).2.2.1 e).2 i trivial hi
    exact ⟨by rw [f2 x u, ← ro f1.1 x u]; exact ((y5 x).2.2.1 e).1, fun s hs g hg => f3 g (u s hs g hg)⟩
  obtain ⟨w, w1, w2, -, -, w3⟩ := hN W c2
  obtain ⟨χ, x1, x2, -, x3, -⟩ := hN ch hD.1
  obtain ⟨c₀, D', d1, d2, z, hm⟩ := h4 _ m hm ch D hD
  have ec : up (PadicAlgClosure₃ l) c₀ = fun g => (rd (PadicAlgClosure₃ l) χ g).det := funext fun g => (d1 ⟨g, _⟩).trans (x3 g).choose_spec.symm
  have fZ := fR.union z.fin.2.1
  have F1 := isEllAdicRepUnramifiedOff_mono f1 (Set.subset_union_left (t := S))
  have W1 := isEllAdicRepUnramifiedOff_mono w1 (Set.subset_union_right (s := R))
  have G0 := rcs (isEllAdicRepUnramifiedOff_mono x1 (Set.subset_union_right (s := R))) F1
  have V1 := rcs x1 w1
  have V2 : ∀ x : P ka K, x.1 ∉ S → (ch.sat ka).mul (W.sat ka) x = FrobeniusRootsAtPlace ka _ x := fun x hx => by
    rw [(rs x1.1 w1.1 hD.2.1).2]; simp only [Sat.mul, x2 x (ui x1 hx), w2 x (ui w1 hx)]
  have G2 : ∀ x : P ka K, x.1 ∉ R ∪ S → (σ.sat ka).mul (ch.sat ka) x = FrobeniusRootsAtPlace ka _ x := fun x hx => by
    rw [(rs x1.1 f1.1 hD.2.1).1]; simp only [Sat.mul, x2 x (ui x1 fun e => hx (.inr e)), f2 x (ui F1 hx)]
  rw [← ec] at G0 V1 V2 G2
  have G1 := isEllAdicRepUnramifiedOff_tensor F1 (isEllAdicRepUnramifiedOff_mono V1 Set.subset_union_right)
  have G3 : ∀ x : P ka K, x.1 ∉ R ∪ S → (σ.sat ka).mul ((ch.sat ka).mul (W.sat ka)) x = FrobeniusRootsAtPlace ka _ x := fun x hx => by
    rw [rt f1.1 V1.1, Sat.mul, V2 x fun e => hx (.inr e), f2 x (ui F1 hx)]; rfl
  have et : tn (rd (PadicAlgClosure₃ l) f) (sc (up _ c₀) (rd (PadicAlgClosure₃ l) w)) = tn (rd (PadicAlgClosure₃ l) (sc c₀ f)) (rd (PadicAlgClosure₃ l) w) := by
    funext g; simp only [reduction_scalar_twist, tn, sc, Matrix.smul_kronecker, Matrix.kronecker_smul]
  have wl : ∀ s : ClosureValuationSubring K, s ≠ ⊤ → below s ∈ S → (∃ g ∈ (⊤ : Subgroup (GK K)), ∃ c : PadicAlgClosure₃ l, InertAt g s ∧ c ≠ 1 ∧ sc (up _ c₀) (rd (PadicAlgClosure₃ l) f) g = c • 1) ∧
      (∃ g ∈ (⊤ : Subgroup (GK K)), ∃ c : PadicAlgClosure₃ l, InertAt g s ∧ c ≠ 1 ∧ tn (rd (PadicAlgClosure₃ l) f) (sc (up _ c₀) (rd (PadicAlgClosure₃ l) w)) g = c • 1) ∧
      ∃ g ∈ (⊤ : Subgroup (GK K)), ∃ c : PadicAlgClosure₃ l, InertAt g s ∧ c ≠ 1 ∧ du (tn (rd (PadicAlgClosure₃ l) f) (sc (up _ c₀) (rd (PadicAlgClosure₃ l) w))) g = c • 1 := fun s a1 a2 => by
    obtain ⟨g, g1, g2, g3⟩ := z.wi.2.2.2.2 s a1 a2
    have e1 := f1.2.2.2 g trivial ⟨s, ⟨a1, dj'.notMem_of_mem_right a2⟩, g2⟩
    have e2 : up (PadicAlgClosure₃ l) c₀ g ≠ 1 := fun e => g3 (Subtype.ext e)
    have e3 : tn (rd (PadicAlgClosure₃ l) f) (sc (up _ c₀) (rd (PadicAlgClosure₃ l) w)) g = up (PadicAlgClosure₃ l) c₀ g • 1 := by
      simp [tn, sc, e1, w3 g g1, Matrix.kronecker_smul, Matrix.submatrix_smul]
    exact ⟨⟨g, trivial, _, g2, e2, by rw [sc, e1]⟩, ⟨g, trivial, _, g2, e2, e3⟩, g⁻¹, trivial, _, inertAt_inv₄ hB g2, e2, by simp [du, e3]⟩
  have sv : below (b v).1.out ∈ (R ∪ S) \ R := (hb v).1 ▸ ⟨.inr hv, dj'.notMem_of_mem_right hv⟩
  have wv := wl _ (b v).2 ((hb v).1 ▸ hv)
  obtain ⟨A₀, B₀, a1, a2, a3, a4, -⟩ := core hT h1 hB ok.2.1 fZ G0 (b v).2 Set.subset_union_left sv wv.1 G2
  obtain ⟨A₁, B₁, b1, b2, b3, b4, b5⟩ := core hT h1 hB ok.2.1 fZ G1 (b v).2 Set.subset_union_left sv wv.2.1 G3
  obtain ⟨A₂, B₂, e1, e2, e3, e4, -⟩ := core (A := ((σ.sat ka).mul ((ch.sat ka).mul (W.sat ka))).inv) hT h1 hB ok.2.1 fZ (rcd G1) (b v).2 Set.subset_union_left sv wv.2.2
    fun x hx => by rw [frobeniusRootsAtPlace_dual G1.1, Sat.inv, G3 x hx]; rfl
  obtain ⟨q1, q2⟩ := divisorCondition hB w1.1 (fun g => w1.2.2.2 g trivial) z.fin.2.2.2.2.2 d2 hT' dj' σ.d a _ rfl
  rw [← reduction_scalar_twist] at G0 a1
  obtain ⟨q3, q4⟩ := ((k3 l _ ka K hB).2 ⊤ _ _ _ O G0).2 _ w _ _ _ W1 q1 a1 (et ▸ b1) fun j => hm j _ _ ⟨(isOpenKernelRepresentation_mod_primePower O w1 j).1, (isOpenKernelRepresentation_mod_primePower O w1 j).2.1,
    fun g u h => h.elim ((isOpenKernelRepresentation_mod_primePower O w1 j).2.2 g u) fun h => by simp [rd, m1 (w3 g h)]⟩
  have q5 : B₁.card = W.d * B₀.card := Nat.eq_of_mul_eq_mul_left r0 (by
    rw [← ((hF l _ r0).2.2 _ _ b3.1 b2 b4).1, q3, ((hF l _ r0).2.2 _ _ a3.1 a2 a4).1, mul_left_comm])
  choose! U Uv u1 u2 _ using fun s (hs : s ≠ ⊤) => h3 l _ ka K hB ⊤ s _ _ O hs (isEllAdicRepUnramifiedOff_mono G1 (Set.subset_univ _))
  have n1 : ∀ x ∈ T, U (b x).1.out = Sat.mul Y ((ch.sat ka).mul (W.sat ka)) x := fun x hx => by
    rw [uq ((y5 x).2.2.2.2 _ _ V1.1 fun g _ => ui V1 (dj x hx) _ (hb x).1 g) (u1 _ (b x).2), ro V1.1 x (ui V1 (dj x hx)), ← V2 x (dj x hx)]; rfl
  have n0 : ∀ x ∉ T, x.1 ∈ R ∪ S → U (b x).1.out = 0 ∧ Uv (b x).1.out = 0 := fun x hx h => by
    have := wl _ (b x).2 ((hb x).1 ▸ h.resolve_left (mt (hT' x).2 hx))
    exact ⟨(h6 l _ ka K hB ⊤ _ _ _ _ O G1.1 (b x).2 (u1 _ (b x).2)).2.2.2.1 this.2.1, (h6 l _ ka K hB ⊤ _ _ _ _ O (rcd G1).1 (b x).2 (u2 _ (b x).2)).2.2.2.1 this.2.2⟩
  have ws : ∀ x : P ka K, x.1 ∉ S → (W.sat ka x).prod = (rd (PadicAlgClosure₃ l) w (frX x)⁻¹).det := fun x hx => by
    rw [w2 x (ui w1 hx), Matrix.det_eq_prod_roots_charpoly]; rfl
  refine ⟨B₀, B₁, B₂, a3, b3, e3, q5, dvd_of_expand_dvd_expand r0 ?_, fun x => ⟨fun e => y4 x (by simp [e]), fun e => PowerSums₂.dv0 _ (fun y hy e => y4 x (by simp [← e, hy]))
    (pow_ne_zero _ p0) 0 e rfl⟩, mul_left_cancel₀ (pow_ne_zero B₁.card (neg_ne_zero.2 one_ne_zero)) ?_, expand_injective r0 ?_⟩
  · rw [← local_factor_eq_expand (Z := R) b hd T U _ (fun x hx => ⟨(hT' x).1 hx, n1 x hx⟩) fun x hx h => (hx ((hT' x).2 h)).elim]
    exact (b5 U u1).trans (dvd_of_eq b4)
  · rw [sg r0 b3.1 b2 b4, q4, q3, q5, q2, pow_mul', pow_mul', mul_assoc (B₀.prod ^ _), ← mul_assoc, ← mul_assoc _ (B₀.prod ^ _), ← mul_pow, ← mul_pow, sg r0 a3.1 a2 a4]
    congr 2
    · refine Finsupp.prod_congr fun x hx => by rw [ws x fun h => (z.fin.2.2.2.2.2.2.2 _ (d2 x _ (hb x).1 ▸ Finsupp.mem_support_iff.1 hx)).2 ((hb x).1 ▸ h)]
    · exact Finset.prod_congr rfl fun x hx => by rw [ws x (dj x hx)]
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
theorem p0_holds₂ : P0 := p0
theorem p1Of_holds : ProductFormulaFirstImplication := p1
theorem p2_holds₂ : P2 := p2
theorem p3Of_holds : ProductFormulaInductionImplication := p3
theorem p4Of_holds : ProductFormulaTwistImplication := ProductFormulaPart06.p4
theorem p6_holds : P6 := p6
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
