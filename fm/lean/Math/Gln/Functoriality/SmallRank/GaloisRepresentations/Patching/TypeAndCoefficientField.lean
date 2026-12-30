import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.TypeEquationsFromCongruences
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section
namespace RankTwoModularityLifting
namespace PrimeTypeCoefficientField
variable {l a : ℕ} [Fact l.Prime] {K : Fld}

def pv [NumberField K] (w : TameTaylorWilesSystems.Pl K) : Ideal Zb := (S1.exists_liesOver₂ w).choose
theorem ov_pv_self [NumberField K] (w : TameTaylorWilesSystems.Pl K) : Ov w (pv w) := (S1.exists_liesOver₂ w).choose_spec
def tg (l : ℕ) [Fact l.Prime] (K : Fld) (P : Ideal Zb) : G :=
  if h : ∃ τ, GeneratesProLInertia l K P τ then h.choose else 1
theorem lGen_tg_of_notMem {P : Ideal Zb} (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) :
    GeneratesProLInertia l K P (tg l K P) := by
  have h : ∃ τ, GeneratesProLInertia l K P τ := (TameTaylorWilesSystems.tameGal l 0 (⊥ : Cf l) K P ⟨hK, hP, hl⟩ inferInstance).1
  rw [tg, dif_pos h]; exact h.choose_spec
theorem ex_zeta (l : ℕ) [Fact l.Prime] : ∃ z : Ql l, IsPrimitiveRoot z l := by
  have : NeZero (l : Ql l) := ⟨by exact_mod_cast (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l (Ql l))
    (Polynomial.degree_cyclotomic_pos l (Ql l) (Fact.out : l.Prime).pos).ne.symm
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff).1 hz⟩
def zt (l : ℕ) [Fact l.Prime] : Ql l := (ex_zeta l).choose
theorem isPrimitiveRoot_zt : IsPrimitiveRoot (zt l) l := (ex_zeta l).choose_spec
def yt [NumberField K] (l a : ℕ) [Fact l.Prime] (Q : Finset (TameTaylorWilesSystems.Pl K)) : _root_.PolarisedDeformation.TameTypeData l a :=
  ⟨Q.image pv, fun _ => a, fun _ _ => 1, tg l K, fun _ j => zt l ^ j.val⟩

theorem not_out {F : Fld} {T : Finset (Ideal Zb)} {P : Ideal Zb} :
    ¬ _root_.PolarisedDeformation.GreenbergWilesCohomology.Out F T P ↔ ∃ P' ∈ T, Same F P' P := by simp [_root_.PolarisedDeformation.GreenbergWilesCohomology.Out]

theorem spl_same (hCM : _root_.PolarisedDeformation.CM (_root_.PolarisedDeformation.kp K) K) {P P' : Ideal Zb} (h : _root_.PolarisedDeformation.Spl K P)
    (s : Same (_root_.PolarisedDeformation.kp K) P P') : _root_.PolarisedDeformation.Spl K P' := by
  obtain ⟨g, hg, rfl⟩ := s
  intro x hx
  have hxk := (Subgroup.mem_inf.1 hx).2
  have h1 : g⁻¹ * x * g ∈ loc (_root_.PolarisedDeformation.kp K) P := by
    refine Subgroup.mem_inf.2 ⟨CharactersWithLocalConditions.mem_Dec.2 ?_, mul_mem (mul_mem (inv_mem hg) hxk) hg⟩
    rw [mul_smul, mul_smul, CharactersWithLocalConditions.mem_Dec.1 (Subgroup.mem_inf.1 hx).1, inv_smul_smul]
  have h2 := h h1
  by_contra hxK
  by_cases hgK : g ∈ Gal K
  · refine hxK ?_
    have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    rw [e]; exact mul_mem (mul_mem hgK h2) (inv_mem hgK)
  · have h3 := hCM.two _ (inv_mem hg) x hxk (fun e => hgK (by simpa using inv_mem e)) hxK
    exact hgK (by
      have e : g = (g⁻¹ * x)⁻¹ * (g⁻¹ * x * g) := by group
      rw [e]; exact mul_mem (inv_mem h3) h2)

theorem place_set_condition_of_split_away_from_l (hCM : _root_.PolarisedDeformation.CM (_root_.PolarisedDeformation.kp K) K) {T : Finset (Ideal Zb)} (hm : ∀ P ∈ T, P.IsMaximal)
    (hs : ∀ P ∈ T, _root_.PolarisedDeformation.Spl K P) (hn : ∀ P ∈ T, (l : Zb) ∉ P) :
    _root_.PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K {P | ¬ _root_.PolarisedDeformation.GreenbergWilesCohomology.Out (_root_.PolarisedDeformation.kp K) T P} := by
  have hp : ∀ P ∈ T, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := fun P hP => by
    haveI := hm P hP; exact CharactersWithLocalConditions.exists_prime_under P
  choose! f hf using hp
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, ⟨T.image f, fun P hP ho => ?_⟩, fun P hP g hg => ?_⟩
  · obtain ⟨P', h, g, -, rfl⟩ := not_out.1 hP
    haveI := hm P' h
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)
  · obtain ⟨P', h, s⟩ := not_out.1 hP
    exact spl_same hCM (hs P' h) s
  · obtain ⟨P', h, s⟩ := not_out.1 hP
    exact fun e => hn P' h ((UnitaryFormTowers.same_nat s l).2 e)
  · obtain ⟨P', h, s⟩ := not_out.1 hP
    exact ho (f P') (Finset.mem_image_of_mem _ h) (hf P' h).1 ((UnitaryFormTowers.same_nat s _).1 (hf P' h).2)
  · obtain ⟨P', h, s⟩ := not_out.1 hP
    exact not_out.2 ⟨P', h, UnitaryFormTowers.same_trans s ⟨g, hg, rfl⟩⟩

theorem exists_place_of_mem_yt [NumberField K] {Q : Finset (TameTaylorWilesSystems.Pl K)} {P : Ideal Zb} (h : P ∈ (yt l a Q).T) :
    ∃ w ∈ Q, pv w = P := Finset.mem_image.1 h

theorem gal_cyc : Gal (cyc (l ^ 2)) ≤ Gal (cyc l) := fun g hg =>
  mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 hg z (by rw [pow_two, pow_mul, hz, one_pow])

theorem yt_ok_empty_of_triv [NumberField K] {Q : Finset (TameTaylorWilesSystems.Pl K)} {ρb : Rep a (kl l)}
    (hCM : _root_.PolarisedDeformation.CM (_root_.PolarisedDeformation.kp K) K) (hQ : Triv Q ρb) (hl : a < l) : (yt l a Q).Ok K ∅ ρb := by
  have fK : FiniteDimensional ℚ K := hCM.fd
  have ov : ∀ P ∈ (yt l a Q).T, ∃ w ∈ Q, Ov w P := fun P hP => by
    obtain ⟨w, hw, rfl⟩ := exists_place_of_mem_yt hP; exact ⟨w, hw, ov_pv_self w⟩
  have nl : ∀ P ∈ (yt l a Q).T, (l : Zb) ∉ P := fun P hP => by
    obtain ⟨w, hw, h⟩ := ov P hP; exact hQ.ne w hw P h
  have qq : ∀ P ∈ (yt l a Q).T, loc K P ≤ Gal (cyc l) := fun P hP => by
    obtain ⟨w, hw, h⟩ := ov P hP; exact (hQ.q w hw P h).trans gal_cyc
  refine ⟨⟨fun P hP => ?_, fun P hP P' hP' s => ?_⟩, place_set_condition_of_split_away_from_l hCM ?_ ?_ nl, Set.empty_disjoint _, qq,
    fun P hP => ?_, fun P _ => by show ∑ _j : Fin a, 1 = a; simp, fun P _ j => Nat.one_pos, fun P hP => ?_,
    fun P _ i j h => Fin.ext (isPrimitiveRoot_zt.pow_inj (lt_trans (show i.val < a from i.2) hl) (lt_trans (show j.val < a from j.2) hl) h), fun P hP j => ?_⟩
  · obtain ⟨w, hw, h⟩ := ov P hP; exact h.1
  · obtain ⟨w, hw, rfl⟩ := exists_place_of_mem_yt hP
    obtain ⟨w', hw', rfl⟩ := exists_place_of_mem_yt hP'
    by_cases e : w = w'
    · rw [e]
    · exact (hQ.ap w hw w' hw' e _ _ (ov_pv_self w) (ov_pv_self w') s).elim
  · intro P hP; obtain ⟨w, hw, h⟩ := ov P hP; exact h.1
  · intro P hP; obtain ⟨w, hw, h⟩ := ov P hP; exact (hQ.gd w hw P h).2
  · obtain ⟨w, hw, h⟩ := ov P hP; exact hQ.triv w hw P h
  · obtain ⟨w, hw, h⟩ := ov P hP; exact lGen_tg_of_notMem fK h.1 (nl P hP)
  · obtain ⟨w, hw, h⟩ := ov P hP
    have hy : (zt l ^ j.val) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, isPrimitiveRoot_zt.pow_eq_one, one_pow]
    have hq : TameTaylorWilesSystems.residueFieldCard₃ K P % l = 1 % l := PolarisedDeformation.th3.q_mod fK h.1 (nl P hP) (qq P hP)
    refine ⟨?_, RootOfUnityCharacter₂.close_one (N := 1) (by rwa [pow_one])⟩
    show (zt l ^ j.val) ^ TameTaylorWilesSystems.residueFieldCard₃ K P = zt l ^ j.val
    rw [pow_eq_pow_mod _ hy, hq, ← pow_eq_pow_mod _ hy, pow_one]

theorem field {R : Rep a (Ol l)} {T : Finset (Ideal Zb)} (hCM : _root_.PolarisedDeformation.CM (_root_.PolarisedDeformation.kp K) K) (ha : 0 < a)
    (two : l ≠ 2) (hB : _root_.PolarisedDeformation.Big K (red R)) (rep : IsRep (Gal K) R)
    (pol : _root_.PolarisedDeformation.Pol (_root_.PolarisedDeformation.kp K) K (eps l) (gen R)) (hT : _root_.PolarisedDeformation.GreenbergWilesCohomology.Reps (_root_.PolarisedDeformation.kp K) T)
    (hne : T.Nonempty) (hell : ∀ P : Ideal Zb, P.IsMaximal → _root_.PolarisedDeformation.GreenbergWilesCohomology.Out (_root_.PolarisedDeformation.kp K) T P → (l : Zb) ∉ P)
    (hsp : ∀ P ∈ T, loc (_root_.PolarisedDeformation.kp K) P ≤ Gal K)
    (hu : _root_.PolarisedDeformation.UnrOut (_root_.PolarisedDeformation.kp K) K T (Fin.elim0 : Fin 0 → Ideal Zb) (red R))
    (E₀ : Cf l) (h₀ : FiniteDimensional ℚ_[l] E₀) :
    ∃ E : Cf l, E₀ ≤ E ∧ RankTwoModularityLifting.LI.Res (_root_.PolarisedDeformation.kp K) K T E (red R) ∧ _root_.PolarisedDeformation.IsAdequateWithEigenvalues K E (red R) ∧
      ∀ P ∈ T, (l : Zb) ∈ P → Large E K P := by
  have fK : FiniteDimensional ℚ K := hCM.fd
  have hom := rep.1.red
  have sm := _root_.PolarisedDeformation.th2.sm_red_of_isRep rep
  have img := _root_.PolarisedDeformation.th2.fin_img fK hom sm
  let s : Set (kl l) := ⋃ M ∈ red R '' (Gal K : Set G),
    (Set.range (fun p : Fin a × Fin a => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})
  have hs : s.Finite := img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)
  obtain ⟨E, le, fE, lar, sub⟩ := _root_.PolarisedDeformation.th2.exE E₀ h₀ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (K, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fK) s hs
  have ent : ∀ g ∈ Gal K, ∀ i j, (red R g).val i j ∈ (rs E).range := fun g hg i j =>
    RingHom.mem_range.2 (sub (Set.mem_iUnion₂.2 ⟨red R g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩))
  have eig : ∀ g ∈ Gal K, ∀ α, (red R g).val.charpoly.IsRoot α → α ∈ (rs E).range := fun g hg α hα =>
    RingHom.mem_range.2 (sub (Set.mem_iUnion₂.2 ⟨red R g, ⟨g, hg, rfl⟩, Or.inr hα⟩))
  exact ⟨E, le, ⟨hCM, ha, two, fE, hT, hne, hell, hsp, ⟨hom, sm, ent⟩, _root_.PolarisedDeformation.th2.pol_red E pol, hu, hB.1⟩,
    ⟨hB.2.1, eig, hB.2.2⟩, fun P hP hl => lar (K, P) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hP, hl⟩))⟩
end PrimeTypeCoefficientField
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
open PrimeTypeCoefficientField

theorem set1 : T.TypesPlacesCoefficientFieldExist := by
  intro l a _ K _ Q R ha hCM hL hB hQ hT
  have fK : FiniteDimensional ℚ K := hCM.fd
  have hl : a < l := by have := hL.1; omega
  have ok : (yt l a Q).Ok K ∅ (red R) := yt_ok_empty_of_triv hCM hQ hl
  have y : T.HasIwahoriTypeOver (yt l a Q) Q := ⟨fun _ _ _ => rfl, fun P hP => by
    obtain ⟨w, hw, rfl⟩ := exists_place_of_mem_yt hP; exact ⟨w, hw, ov_pv_self w⟩,
    fun w hw => ⟨pv w, Finset.mem_image_of_mem _ hw, ov_pv_self w⟩⟩
  obtain ⟨T₀, -, -, c₀, -⟩ := PolarisedDeformation.th2.exists_representatives_cover_ell (l := l) fK (D := ∅) ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
    ∅ (by simp) (by simp)
  obtain ⟨T₁, sub, reps, c, tm⟩ := PolarisedDeformation.th2.exists_representatives_cover_ell fK ok.dv (yt l a Q).T
    (fun P hP => ⟨ok.reps.1 P hP, .inl (PolarisedDeformation.th3.T_U hP)⟩) ok.reps.2
  have un : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₁ P → Unram K P R := fun P hP ho =>
    hT.unr P hP ((c P hP).1 ho).2 fun w hw P' ov s => ((c P hP).1 ho).1 (not_out.2 ⟨pv w,
      Finset.mem_image_of_mem _ hw, UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono hCM.le (UnitaryFormTowers.same_place_of_liesOver (ov_pv_self w) ov)) s⟩)
  obtain ⟨P₀, m₀, l₀⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨P₁, h₁, -⟩ := not_out.1 fun ho => ((c P₀ m₀).1 ho).2 l₀
  refine ⟨yt l a Q, T₀, T₁, ok, y, c₀, c, sub, fun P hP => (tm P hP).2, ⟨⟨hT.rep, fun g _ => rfl⟩, hT.pol,
    fun P hP ho _ g hg => by simp [un P hP ho g hg]⟩, fun E₁ f₁ => ?_⟩
  obtain ⟨E₂, le₁, f₂, h₂⟩ := PolarisedDeformation.th3.exists_finiteDimensional_ge_mem E₁ f₁ ((Finset.range a).image fun j => zt l ^ j)
  obtain ⟨E, le, res, adequate₂, lar⟩ := field hCM ha (by have := hL.1; omega) hB hT.rep hT.pol reps ⟨P₁, h₁⟩
    (fun P hP ho => ((c P hP).1 ho).2)
    (fun P hP => (tm P hP).2.elim (ok.dv.spl P) fun h => inf_le_left.trans (hL.2 P (tm P hP).1 h))
    (fun P hP ho _ g hg => by simp [red, un P hP ho g hg]) E₂ f₂
  exact ⟨E, le₁.trans le, res, adequate₂, lar, fun P _ j =>
    le (h₂ _ (Finset.mem_image.2 ⟨j.val, Finset.mem_range.2 j.2, rfl⟩))⟩

theorem lift_of (hC : T.Core) (hA : T.AutomorphicFormsComplexToAdic) (hS : T.PatchingSystemsWithoutDivisionPlace) (hR : T.Root) (hN : T.Nil) : IwahoriLevelLifting₂ := by
  intro a
  obtain ⟨C, hCo⟩ := hC a
  refine ⟨max C (a + 2), ?_⟩
  intro l _ K _ ι 𝒰 r Q R x₀ ha hCM hL hG hCr hB hQ hT hO hCg
  have L1 : PolarisedDeformation.Lrg C l K := ⟨lt_of_le_of_lt (le_max_left _ _) hL.1, hL.2⟩
  have L2 : PolarisedDeformation.Lrg (a + 2) l K := ⟨lt_of_le_of_lt (le_max_right _ _) hL.1, hL.2⟩
  obtain ⟨Y, T₀, T₁, ok, y, c₀, c, sub, tm, gp, hE⟩ := set1 l a K Q R ha hCM L2 hB hQ hT
  obtain ⟨D₀, 𝒜, e, he, hX⟩ := hA a l K ι 𝒰 r T₀ ⊥ hG L2 (fun P hP ho => ((c₀ P hP).1 ho).2)
  have adm : Adm (PolarisedDeformation.kp K) T₀ Q (iwahoriLevelType K a) (1 : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → Ql l) :=
    ⟨fun w hw => ⟨fun P ov => ⟨(c₀ P ov.1).2 ⟨by simp, hQ.ne w hw P ov⟩, (hQ.gd w hw P ov).2⟩,
      fun _ _ h => h, fun i => i.2, fun j => UnitaryFormTowers.isTameChar_one⟩, hQ.ap⟩
  have i1 : (fun w j y => ι ((1 : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → Ql l) w j y)) =
      (1 : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → ℂ) := by funext w j y; simp
  obtain ⟨-, hI, hU⟩ := hX Q (iwahoriLevelType K a) 1 adm
  rw [i1] at hI hU
  obtain ⟨x₁, rfl⟩ := hU x₀ hO
  obtain ⟨E₁, f₁, H⟩ := hS l a ⊥ K T₀ T₁ (red R) 𝒰.Γ 𝒰.U 𝒰.Δ D₀ Unit _ 𝒜 Q Y x₁ inferInstance
    (by have := L2.1; omega) c₀ c sub ok y hQ
    (fun x Q' b χ hA' hO' σ hσ hi P hP hlP => hCr (e x) ((hX Q' b χ hA').1 x hO') σ hσ
      (by rw [← he]; exact hi) P hP hlP) ((hI x₁).2 hO) (by rw [he]; exact hCg)
  obtain ⟨E, le, res, adequate₂, lar, cE⟩ := hE E₁ f₁
  obtain ⟨d, M₀, sys, hz⟩ := H E le res adequate₂
  have nl : ∀ P ∈ Y.T, ∃ w ∈ Q, Ov w P ∧ TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (fun _ => 1) (gen R (Y.τ P)).val ∧
      (((gen R (Y.τ P)).val - 1) ^ (a - 1) ≠ 0 → TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val) := fun P hY => by
    obtain ⟨w, hw, ov⟩ := y.qm P hY
    have hs := (hN l a (Y.s P) (Y.n P) (gen R (Y.τ P)).val (y.one P hY) (ok.sum P hY)).1
      ((hT.uni w hw P ov).1 _ (ok.gen P hY).1)
    exact ⟨w, hw, ov, hs.1, hs.2⟩
  obtain ⟨z, iz⟩ := hCo l K Y (red R) T₁ E d M₀ R L1 ok y.one sub tm res adequate₂ lar cE sys gp
    (fun P hP => ⟨fun h => hT.box P (res.reps.1 P hP) h, fun hY => by
      obtain ⟨w, -, -, h, -⟩ := nl P hY
      simpa using h⟩)
    (fun P hY => by
      obtain ⟨w, hw, ov, -, h⟩ := nl P hY
      rcases (hT.uni w hw P ov).2 with h2 | ⟨g, hg, hne⟩
      · exact .inl h2
      · exact .inr (h fun h0 => hne ((hR a l K P R ov.1 (hQ.ne w hw P ov) (hT.rep.mono inf_le_right)
          (hQ.triv w hw P ov)).2 (Y.τ P) (a - 1) (ok.gen P hY) h0 g hg)))
  obtain ⟨x, ox, ix⟩ := hz z
  exact ⟨e x, (hI x).1 ox, by rw [← he]; exact iz.trans ix⟩
end RankTwoModularityLifting
end
end
