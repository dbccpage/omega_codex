import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LiftingDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.AutomorphyCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.TypeAndCoefficientField
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing RankTwoModularityLifting
set_option linter.unusedSectionVars false

noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.c
variable {l a : ℕ} [Fact l.Prime] {K : Fld}

section aut
open RankTwoModularityLifting.DefiniteUnitaryAutomorphy
theorem exists_inertia_map_primitiveRoot_eq {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {z z' : Qb}
    (hz : IsPrimitiveRoot z l) (hz' : IsPrimitiveRoot z' l) : ∃ h ∈ Ine P, h z = z' := by
  obtain ⟨g, -, e⟩ := A2.conj_dec hP hl hz hz'
  obtain ⟨h, hh, eh⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP hl (EllipticTateModule.ez l g)
  refine ⟨h, hh, ?_⟩
  have hz1 : z ^ l ^ 1 = 1 := by rw [pow_one]; exact hz.pow_eq_one
  have e1 := cyclotomicCharacter.spec l (L := Qb) (n := 1) g.toRingEquiv z hz1
  have e2 := cyclotomicCharacter.spec l (L := Qb) (n := 1) h.toRingEquiv z hz1
  have eh' : cyclotomicCharacter Qb l h.toRingEquiv = cyclotomicCharacter Qb l g.toRingEquiv := eh
  rw [eh'] at e2
  exact (e2.trans e1.symm).trans e

theorem sub_one_le_relIndex_cyclotomic_of_unramified (hK : UnramIn l K) : l - 1 ≤ (Gal (cyc l)).relIndex (Gal K) := by
  have hp : l.Prime := Fact.out
  have lpos : 0 < l := hp.pos
  have : NeZero (l : Qb) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb)
    (Polynomial.degree_cyclotomic_pos l Qb lpos).ne.symm
  have hz' : IsPrimitiveRoot z l := (Polynomial.isRoot_cyclotomic_iff).1 hz
  obtain ⟨P, hP, hl⟩ := AutomorphyLiftingStatement.exists_over hp
  have hst : MulAction.stabilizer (Gal K) z = (Gal (cyc l)).subgroupOf (Gal K) := by
    ext g
    rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, mem_Gal_cyc]
    constructor
    · intro h y hy
      obtain ⟨i, -, rfl⟩ := hz'.eq_pow_of_pow_eq_one hy
      rw [map_pow]
      exact congrArg (· ^ i) h
    · intro h
      exact h z hz'.pow_eq_one
  have hfin : (MulAction.orbit (Gal K) z).Finite := by
    refine (Polynomial.nthRootsFinset l (1 : Qb)).finite_toSet.subset ?_
    rintro _ ⟨g, rfl⟩
    have : ((g : G) z) ^ l = 1 := by rw [← map_pow, hz'.pow_eq_one, map_one]
    exact (Polynomial.mem_nthRootsFinset lpos 1).2 this
  rw [Subgroup.relIndex, ← hst, MulAction.index_stabilizer]
  have hsub : (↑(primitiveRoots l Qb) : Set Qb) ⊆ MulAction.orbit (Gal K) z := by
    intro y hy
    have hy' : IsPrimitiveRoot y l := (mem_primitiveRoots lpos).1 hy
    obtain ⟨g, hg, e⟩ := exists_inertia_map_primitiveRoot_eq hP hl hz' hy'
    exact ⟨⟨g, hK P hP hl hg⟩, e⟩
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hz'.card_primitiveRoots, Nat.totient_prime hp] at this
  exact this

variable [NumberField K] (ι : Ql l ≃+* ℂ)

theorem small_level_of_unramified (𝒰 : DefiniteUnitaryDatum₂ a K) (E : Cf l) (hl : a + 2 < l) (hu : UnramIn l K) : _root_.TameTaylorWilesSystems.Small (OE E) 𝒰.Δ 𝒰.U := by
  refine ⟨𝒰.cls, fun x => ⟨UnitaryFormTowers.card_unit E fun hd => ?_, 𝒰.fin x⟩⟩
  have := 𝒰.fin x
  obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card' l hd
  obtain ⟨δ, hδ, e⟩ := Subgroup.mem_map.1 h.2.2
  have ho : orderOf δ = l := by
    have h1 : orderOf (h : 𝒰.Γ) = l := by rw [Subgroup.orderOf_coe, hh]
    rw [← e] at h1
    rwa [orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective δ] at h1
  have h1 := 𝒰.tors δ hδ l Fact.out ho
  have h2 := sub_one_le_relIndex_cyclotomic_of_unramified (l := l) (K := K) hu
  omega

def automorphicDatumPrimeToL (𝒰 : DefiniteUnitaryDatum₂ a K) (r : 𝒰.X → Rep a (Ol l)) (T₀ : Finset (Ideal Zb)) (E : Cf l) (h : IsGal 𝒰 ι r)
    (hl : a + 2 < l) (hu : UnramIn l K)
    (hT : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P → (l : Zb) ∉ P) :
    Aut (fac 𝒰.D T₀) 𝒰.Δ E fun _ => (1 : Matrix Unit Unit (OE E)) where
  X := {x // 𝒰.OccursAtTameParahoricLevel l x}
  V x := O ι (𝒰.V x.1)
  r x := r x.1
  rep := ⟨rfl, fun _ _ _ _ => (mul_one 1).symm⟩
  inv _ _ _ _ := rfl
  small := small_level_of_unramified 𝒰 E hl hu
  stab x w hw g f hf := 𝒰.stab x.1 w (gd T₀ hw) g _ hf
  span Q b χ hA := by
    rw [S_eq ι 𝒰.D T₀ hA _ fun _ => one_map E]
    refine ((O ι).monotone (𝒰.span Q b _ (adm_ι ι hA))).trans ?_
    rw [(O ι).map_iSup]
    refine iSup_le fun x => ?_
    by_cases hx : 𝒰.OccursAtLevel₃ Q b (fun w j y => ι (χ w j y)) x
    · refine le_trans ?_ (le_iSup _ (⟨x, occursAtTameParahoricLevel_of_occursAtLevel ι hT hA hx⟩ : {x // 𝒰.OccursAtTameParahoricLevel l x}))
      rw [(O ι).map_inf]
    · rw [show 𝒰.V x ⊓ _ = ⊥ from not_not.1 hx, map_bot]
      exact bot_le
  cont x := h.cont x.1 x.2
  pol x := h.pol x.1 x.2
  inert x P hP hO hs := h.inert x.1 P x.2 hP (hT P hP hO) hs
  sph x w P hw hP hne := by
    rw [iso_O ι, one_ι] at hne
    obtain ⟨hu, hs⟩ := h.sph x.1 w P x.2 (gd T₀ hw) hP (hT P hP.1 (hw P hP).1) ((O_ne ι).1 hne)
    refine ⟨hu, fun ϖ φ hϖ hφ f hf => ?_⟩
    have := (TameTaylorWilesSystems.finIdx _ w a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet ϖ (firstS a 1))).1
    rw [hecke_eigenvector_iff_map ι, one_ι]
    refine hs ϖ φ hϖ hφ (Ψ ι f) ⟨hf.1, ?_⟩
    have := (iso_iff ι 𝒰.D T₀ w _ 1 f).1 hf.2
    rwa [one_ι] at this
  ps x w P ϖ b hb χ u hw hP hϖ hm ht hd hne f hf hf0 hu := by
    rw [iso_O ι, map_blockCharacter] at hne
    have hf' := (iso_iff ι 𝒰.D T₀ w _ _ f).1 hf.2
    rw [map_blockCharacter] at hf'
    have := h.ps x.1 w P ϖ b hb (fun j y => ι (χ j y)) (fun j => ι (u j)) x.2 (gd T₀ hw) hP
      (hT P hP.1 (hw P hP).1) hϖ hm (fun j => tame_ι ι (ht j))
      (fun i j hij => by
        obtain ⟨y, hy, e⟩ := hd i j hij
        exact ⟨y, hy, fun e' => e (ι.injective e')⟩) ((O_ne ι).1 hne) (Ψ ι f) ⟨hf.1, hf'⟩
      (fun e => hf0 ((Ψ ι).injective (e.trans (map_zero _).symm)))
      (fun j hj => ⟨by simpa using (hu j hj).1, by
        have := (TameTaylorWilesSystems.finIdx _ w a (fun i => i.val) (fun i => i.val) (diagonalPowerOnSet ϖ (firstS a j))).1
        have := (hecke_eigenvector_iff_map ι 𝒰.D T₀ w _ _ _ _ _ f).1 (hu j hj).2
        rwa [map_blockCharacter] at this⟩)
    simpa [map_div₀] using this

theorem exists_automorphicDatum_of_unramified (𝒰 : DefiniteUnitaryDatum₂ a K) (r : 𝒰.X → Rep a (Ol l)) (T₀ : Finset (Ideal Zb)) (E : Cf l) (h : IsGal 𝒰 ι r)
    (hl : a + 2 < l) (hu : UnramIn l K)
    (hT : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P → (l : Zb) ∉ P) :
    ∃ (D₀ : Fac (PolarisedDeformation.kp K) K T₀ a 𝒰.Γ 𝒰.U) (𝒜 : Aut D₀ 𝒰.Δ E fun _ => (1 : Matrix Unit Unit (OE E)))
      (e : 𝒜.X → 𝒰.X), (∀ x, 𝒜.r x = r (e x)) ∧ ∀ Q b (χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → Ql l),
        Adm (PolarisedDeformation.kp K) T₀ Q b χ → (∀ x, 𝒜.OccursAtLevel₂ Q b χ x → 𝒰.OccursAtTameParahoricLevel l (e x)) ∧
          (∀ x, 𝒜.OccursAtLevel₂ Q b χ x ↔ 𝒰.OccursAtLevel₃ Q b (fun w j y => ι (χ w j y)) (e x)) ∧
          ∀ y, 𝒰.OccursAtLevel₃ Q b (fun w j y => ι (χ w j y)) y → ∃ x, e x = y :=
  ⟨fac 𝒰.D T₀, automorphicDatumPrimeToL ι 𝒰 r T₀ E h hl hu hT, Subtype.val, fun _ => rfl, fun Q b χ hA =>
    ⟨fun x _ => x.2, fun x => by
      change O ι _ ⊓ _ ≠ ⊥ ↔ _
      rw [S_eq ι 𝒰.D T₀ hA _ fun _ => one_map E]
      exact O_ne ι, fun y hy => ⟨⟨y, occursAtTameParahoricLevel_of_occursAtLevel ι hT hA hy⟩, rfl⟩⟩⟩

end aut

section set1
open RankTwoModularityLifting.PrimeTypeCoefficientField
theorem residueRange_mono {E E' : Cf l} (le : E ≤ E') {x : kl l} (h : x ∈ (rs E).range) : x ∈ (rs E').range := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨inc le y, rfl⟩

theorem fieldU {R : Rep a (Ol l)} {T : Finset (Ideal Zb)} (hCM : _root_.PolarisedDeformation.CM (_root_.PolarisedDeformation.kp K) K) (ha : 0 < a)
    (two : l ≠ 2) (hB : _root_.PolarisedDeformation.Big K (red R)) (rep : IsRep (Gal K) R)
    (pol : _root_.PolarisedDeformation.Pol (_root_.PolarisedDeformation.kp K) K (eps l) (gen R)) (hT : _root_.PolarisedDeformation.GreenbergWilesCohomology.Reps (_root_.PolarisedDeformation.kp K) T)
    (hne : T.Nonempty) (hell : ∀ P : Ideal Zb, P.IsMaximal → _root_.PolarisedDeformation.GreenbergWilesCohomology.Out (_root_.PolarisedDeformation.kp K) T P → (l : Zb) ∉ P)
    (hsp : ∀ P ∈ T, loc (_root_.PolarisedDeformation.kp K) P ≤ Gal K)
    (hu : _root_.PolarisedDeformation.UnrOut (_root_.PolarisedDeformation.kp K) K T (Fin.elim0 : Fin 0 → Ideal Zb) (red R))
    (E₀ : Cf l) (h₀ : FiniteDimensional ℚ_[l] E₀) :
    ∃ E₁ : Cf l, E₀ ≤ E₁ ∧ FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
      RankTwoModularityLifting.LI.Res (_root_.PolarisedDeformation.kp K) K T E (red R) ∧ _root_.PolarisedDeformation.IsAdequateWithEigenvalues K E (red R) ∧
      ∀ P ∈ T, (l : Zb) ∈ P → Large E K P := by
  have fK : FiniteDimensional ℚ K := hCM.fd
  have hom := rep.1.red
  have sm := _root_.PolarisedDeformation.th2.sm_red_of_isRep rep
  have img := _root_.PolarisedDeformation.th2.fin_img fK hom sm
  let s : Set (kl l) := ⋃ M ∈ red R '' (Gal K : Set G),
    (Set.range (fun p : Fin a × Fin a => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})
  have hs : s.Finite := img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)
  obtain ⟨E₁, le, fE₁, lar, sub⟩ := _root_.PolarisedDeformation.th2.exE E₀ h₀ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (K, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fK) s hs
  refine ⟨E₁, le, fE₁, fun E le₁ fE => ?_⟩
  have ent : ∀ g ∈ Gal K, ∀ i j, (red R g).val i j ∈ (rs E).range := fun g hg i j =>
    residueRange_mono le₁ (RingHom.mem_range.2 (sub (Set.mem_iUnion₂.2 ⟨red R g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩)))
  have eig : ∀ g ∈ Gal K, ∀ α, (red R g).val.charpoly.IsRoot α → α ∈ (rs E).range := fun g hg α hα =>
    residueRange_mono le₁ (RingHom.mem_range.2 (sub (Set.mem_iUnion₂.2 ⟨red R g, ⟨g, hg, rfl⟩, Or.inr hα⟩)))
  exact ⟨⟨hCM, ha, two, fE, hT, hne, hell, hsp, ⟨hom, sm, ent⟩, _root_.PolarisedDeformation.th2.pol_red E pol, hu, hB.1⟩,
    ⟨hB.2.1, eig, hB.2.2⟩, fun P hP hl j hj x hx =>
      le₁ (lar (K, P) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hP, hl⟩)) j hj x hx)⟩

theorem exists_coefficientField_residual_adequate [NumberField K] (Q : Finset (TameTaylorWilesSystems.Pl K)) (R : Rep a (Ol l)) (ha : 0 < a)
    (hCM : _root_.PolarisedDeformation.CM (_root_.PolarisedDeformation.kp K) K) (hL : Lru l K) (hal : a + 2 < l) (hB : _root_.PolarisedDeformation.Big K (red R))
    (hQ : Triv Q (red R)) (rep : IsRep (Gal K) R) (pol : _root_.PolarisedDeformation.Pol (_root_.PolarisedDeformation.kp K) K (eps l) (gen R))
    (unr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
      (∀ w ∈ Q, ∀ P', Ov w P' → ¬ Same (_root_.PolarisedDeformation.kp K) P' P) → Unram K P R) :
    ∃ (Y : _root_.PolarisedDeformation.TameTypeData l a) (T₀ T : Finset (Ideal Zb)), Y.Ok K ∅ (red R) ∧ RankTwoModularityLifting.T.HasIwahoriTypeOver Y Q ∧ _root_.PolarisedDeformation.Cov l K T₀ ∅ ∧
      _root_.PolarisedDeformation.Cov l K T (Y.U K) ∧ Y.T ⊆ T ∧ (∀ P ∈ T, P ∈ Y.U K ∨ (l : Zb) ∈ P) ∧
      _root_.PolarisedDeformation.GPt (_root_.PolarisedDeformation.kp K) K T (red R) (Fin.elim0 : Fin 0 → Ideal Zb) R ∧
      ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E : Cf l, E₀ ≤ E → FiniteDimensional ℚ_[l] E →
        RankTwoModularityLifting.LI.Res (_root_.PolarisedDeformation.kp K) K T E (red R) ∧ _root_.PolarisedDeformation.IsAdequateWithEigenvalues K E (red R) ∧
        (∀ P ∈ T, (l : Zb) ∈ P → Large E K P) ∧ ∀ P ∈ Y.T, ∀ j, Y.c P j ∈ E := by
  have fK : FiniteDimensional ℚ K := hCM.fd
  have hl : a < l := by omega
  have ok : (yt l a Q).Ok K ∅ (red R) := yt_ok_empty_of_triv hCM hQ hl
  have y : RankTwoModularityLifting.T.HasIwahoriTypeOver (yt l a Q) Q := ⟨fun _ _ _ => rfl, fun P hP => by
    obtain ⟨w, hw, rfl⟩ := exists_place_of_mem_yt hP; exact ⟨w, hw, ov_pv_self w⟩,
    fun w hw => ⟨pv w, Finset.mem_image_of_mem _ hw, ov_pv_self w⟩⟩
  obtain ⟨T₀, -, -, c₀, -⟩ := _root_.PolarisedDeformation.th2.exists_representatives_cover_ell (l := l) fK (D := ∅) ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
    ∅ (by simp) (by simp)
  obtain ⟨T₁, sub, reps, c, tm⟩ := _root_.PolarisedDeformation.th2.exists_representatives_cover_ell fK ok.dv (yt l a Q).T
    (fun P hP => ⟨ok.reps.1 P hP, .inl (_root_.PolarisedDeformation.th3.T_U hP)⟩) ok.reps.2
  have un : ∀ P : Ideal Zb, P.IsMaximal → _root_.PolarisedDeformation.GreenbergWilesCohomology.Out (_root_.PolarisedDeformation.kp K) T₁ P → Unram K P R := fun P hP ho =>
    unr P hP ((c P hP).1 ho).2 fun w hw P' ov s => ((c P hP).1 ho).1 (not_out.2 ⟨pv w,
      Finset.mem_image_of_mem _ hw, UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono hCM.le (UnitaryFormTowers.same_place_of_liesOver (ov_pv_self w) ov)) s⟩)
  obtain ⟨P₀, m₀, l₀⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨P₁, h₁, -⟩ := not_out.1 fun ho => ((c P₀ m₀).1 ho).2 l₀
  obtain ⟨E₂, -, f₂, h₂⟩ := _root_.PolarisedDeformation.th3.exists_finiteDimensional_ge_mem (⊥ : Cf l) inferInstance ((Finset.range a).image fun j => zt l ^ j)
  obtain ⟨E₃, le₃, f₃, hE⟩ := fieldU hCM ha (by omega) hB rep pol reps ⟨P₁, h₁⟩
    (fun P hP ho => ((c P hP).1 ho).2)
    (fun P hP => (tm P hP).2.elim (ok.dv.spl P) fun h => hL.2.2 P (tm P hP).1 h)
    (fun P hP ho _ g hg => by simp [red, un P hP ho g hg]) E₂ f₂
  refine ⟨yt l a Q, T₀, T₁, ok, y, c₀, c, sub, fun P hP => (tm P hP).2, ⟨⟨rep, fun g _ => rfl⟩, pol,
    fun P hP ho _ g hg => by simp [un P hP ho g hg]⟩, E₃, f₃, fun E le fE => ?_⟩
  obtain ⟨res, adequate₂, lar⟩ := hE E le fE
  exact ⟨res, adequate₂, lar, fun P _ j =>
    le (le₃ (h₂ _ (Finset.mem_image.2 ⟨j.val, Finset.mem_range.2 j.2, rfl⟩)))⟩

end set1

end TotallyRealModularity.FontaineLaffaille.c
