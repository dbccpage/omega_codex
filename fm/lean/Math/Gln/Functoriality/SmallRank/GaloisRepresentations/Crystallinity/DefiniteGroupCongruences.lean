import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.CrystallineDefiniteCongruences
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem box_of {N b : ℕ} {P : Ideal Zb} {r : Rep N (Ol p)} (h : UnitarySimilitudeShimura.CrisBox b k P r) : TameTaylorWilesSystems.Box N b k P r := by
  obtain ⟨c, M, hM, hw⟩ := h
  exact ⟨c, M, hM, fun j _ => hw j⟩

theorem of_box {N b : ℕ} {P : Ideal Zb} {r : Rep N (Ol p)} (h : TameTaylorWilesSystems.Box N b k P r) : UnitarySimilitudeShimura.CrisBox b k P r := by
  obtain ⟨c, M, hM, hw⟩ := h
  refine ⟨c, fun j => if LocalLiftingRing.Induces j P then M j else 0, ⟨hM.1, fun j hj => ?_⟩, fun j a ha => ?_⟩
  · have : LocalLiftingRing.Induces j P := hj
    simp only [if_pos this]
    exact hM.2 j hj
  · by_cases e : LocalLiftingRing.Induces j P
    · simp only [if_pos e] at ha
      exact hw j e a ha
    · simp [if_neg e] at ha

theorem tr_ev {N : ℕ} (hN : 0 < N) {M : Matrix (Fin N) (Fin N) (Ql p)} {w : Pl k} {s : Multiset ℂ} (hs : s.card = N)
    (h : M.charpoly.map ι.toRingHom = NormalizedHeckePolynomial N w s) : ι M.trace = ev w N 1 s := by
  have e : NormalizedHeckePolynomial N w s = ((s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·)).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  have c : (s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·)).card = N := by simpa using hs
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have t := Matrix.trace_eq_neg_charpoly_coeff M
  simp only [Fintype.card_fin] at t
  have k1 := congrArg (fun f => f.coeff (N - 1)) h
  simp only [Polynomial.coeff_map] at k1
  rw [e, Multiset.prod_X_sub_C_coeff _ (by omega), c, show N - (N - 1) = 1 by omega, HeckePolynomialLimits.esymm_smul] at k1
  rw [t, map_neg]
  change -(ι.toRingHom _) = _
  rw [k1, ev, show 1 * (N - 1) = N - 1 by omega, Nat.cast_sub hN]
  simp

theorem lim {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base k E₀) {N : ℕ} (hN : 0 < N) (S₁ : Finset (Pl k)) {R₀ : Set (Pl k)} (fR : R₀.Finite)
    (hR : (S₁ : Set (Pl k)) ⊆ R₀) {lam₁ : Pl k → Multiset ℂ} {a : Ix N S₁ → Ol p} (hE : IsEv ι lam₁ a) {r : Rep N (Ol p)}
    (hr : IsRep (Gal k) r) (hI : Irr (Gal k) (red r))
    (hf : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N u (lam₁ u)))
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (hm : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (lam' : J → Pl k → Multiset ℂ) (b : J → Ix N S₁ → Ol p) (ρ : J → Rep N (Ol p)),
      (∀ j, IsEv ι (lam' j) (b j) ∧ IsRep (Gal k) (ρ j) ∧ TameTaylorWilesSystems.Box N (N - 1) k v.P (ρ j) ∧
        ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (ρ j) (NormalizedHeckePolynomial N u (lam' j u))) ∧
      ∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q) :
    TameTaylorWilesSystems.Box N (N - 1) k v.P r := by
  let Dg : Set G := {g | ∃ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u) (φ : G), (u ∉ R₀ ∧ UnitarySimilitudeShimura.SplitE E₀ u) ∧ IsFrob k v.P φ ∧ g = φ⁻¹}
  have hc : (Gal k : Set G) ⊆ closure Dg := HeckePolynomialLimits.dens hB fR
  have hD : Dg ⊆ Gal k := by
    rintro _ ⟨u, v, φ, -, h, rfl⟩
    exact inv_mem h.1
  have key : ∀ g : Dg, ∃ x : Ix N S₁, ∀ (lam : Pl k → Multiset ℂ) (c : Ix N S₁ → Ol p) (ρ : Rep N (Ol p)), IsEv ι lam c →
      (∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P ρ (NormalizedHeckePolynomial N u (lam u))) →
      (ρ g.1).val.trace = c x := by
    rintro ⟨_, u, v, φ, ⟨h1, h2⟩, h3, rfl⟩
    let x : Ix N S₁ := (⟨u, fun h => h1 (hR h), AttachedGaloisRepresentation.split_ne h2⟩, ⟨1, by omega⟩)
    refine ⟨x, fun lam c ρ hc hF => ?_⟩
    have t := tr_ev ι hN (hc x).1 ((hF u v h1 h2).2 φ h3)
    refine Subtype.ext (ι.injective ?_)
    rw [(hc x).2]
    refine Eq.trans ?_ t
    rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr]
  choose F hF using key
  refine HilbertGaloisRepresentation.A.crLim' PerfectRingCohomology.boxCrystallineQuotientExists_holds p N (N - 1) k v.P r v.max ((UnitarySimilitudeShimura.Cg.nat_over v _).1 hw) hr hI fun m => ?_
  obtain ⟨J, fJ, lam', b, ρ, h1, h2⟩ := hm m
  refine ⟨J, fJ, ρ, Dg, hD, hc, fun j => ⟨(h1 j).2.1, (h1 j).2.2.1⟩, fun Q hQ => ?_⟩
  have e : ∀ (lam : Pl k → Multiset ℂ) (c : Ix N S₁ → Ol p) (ρ : Rep N (Ol p)), IsEv ι lam c →
      (∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P ρ (NormalizedHeckePolynomial N u (lam u))) →
      MvPolynomial.eval (fun g : Dg => (ρ g).val.trace) Q = MvPolynomial.eval c (MvPolynomial.rename F Q) := fun lam c ρ a b => by
    rw [MvPolynomial.eval_rename]
    exact congrArg (fun f => MvPolynomial.eval f Q) (funext fun g => hF g lam c ρ a b)
  rw [e lam₁ a r hE hf]
  exact h2 _ fun j => by rw [← e (lam' j) (b j) (ρ j) (h1 j).1 (h1 j).2.2.2]; exact hQ j
end Crystallinity.CrystallineDefiniteCongruences
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
open CrystallineDefiniteCongruences in
theorem cRD : CrystallineReductionToSupercuspidal := by
  intro I hU hL hF hG k _ _ p _ ι E₀ n l D Y S S' lam r hB hBs la ev' n0 irr sph fS fS' off hat hI w v hw hwS hsp ⟨w₀, h0, h1, h2⟩
  have unr : UnitaryLift.Unr k := hBs.1.1
  have hcw : cP w ≠ w := AttachedGaloisRepresentation.split_ne hsp
  have cc : ∀ u : Pl k, cP (cP u) = u := fun u => AutomorphyLiftingStatement.cPl_cPl u
  have c0 : cP w₀ ≠ w₀ := fun e => by
    obtain ⟨a, b⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_one hB hsp (Fact.out : p.Prime) hw h0
    have e' : conjPlace k w₀ = w₀ := e
    rw [e'] at a b
    exact b ⟨a.elim id id, a.elim id id⟩
  let T : Set (Pl k) := (S ∪ cP '' S ∪ S' ∪ cP '' S' ∪ {w₀, cP w₀}) \ {w, cP w}
  have fT : T.Finite := ((((fS.union (fS.image _)).union fS').union (fS'.image _)).union (by simp)).subset Set.sdiff_subset
  let S₁ : Finset (Pl k) := fT.toFinset
  have mS : ∀ u, u ∈ S₁ ↔ u ∈ T := fun u => by simp only [S₁, Set.Finite.mem_toFinset]
  have mT : ∀ u, u ≠ w → u ≠ cP w → u ∈ S ∪ cP '' S ∪ S' ∪ cP '' S' ∪ {w₀, cP w₀} → u ∈ S₁ := fun u a b c =>
    (mS u).2 ⟨c, by simp [a, b]⟩
  let lam₁ : Pl k → Multiset ℂ := fun u => if u = cP w then (lam w).map (·⁻¹) else lam u
  have off₁ : D.Off Y S₁ lam₁ := fun u hu hc => by
    by_cases e : u = cP w
    · subst e
      obtain ⟨ρ, a, b, c⟩ := off w hwS hcw
      obtain ⟨ρ', a', -, b', c'⟩ := AttachedGaloisRepresentation.loc_conj hL D rfl hcw a
      exact ⟨ρ', a', b'.2 b, by simp only [lam₁, if_true]; rw [c' b, c]⟩
    · have : u ∉ S := fun h => by
        have ne : u ≠ w := fun x => hwS (x ▸ h)
        exact hu (Finset.mem_coe.2 (mT u ne e (by simp [h])))
      obtain ⟨ρ, a, b, c⟩ := off u this hc
      exact ⟨ρ, a, b, by simp only [lam₁, if_neg e]; exact c⟩
  have w₀S : w₀ ∈ S₁ := mT w₀ h1 h2 (by simp)
  have clS : ∀ u ∈ S₁, cP u ∈ S₁ := fun u hu => by
    obtain ⟨h3, h4⟩ := (mS u).1 hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h4
    refine mT _ (fun e => h4.2 (by rw [← e, cc])) (fun e => h4.1 (by simpa [cc] using congrArg cP e)) ?_
    rcases h3 with (((h3 | ⟨x, hx, rfl⟩) | h3) | ⟨x, hx, rfl⟩) | h3
    · exact .inl (.inl (.inl (.inr ⟨u, h3, rfl⟩)))
    · rw [cc]; exact .inl (.inl (.inl (.inl hx)))
    · exact .inl (.inr ⟨u, h3, rfl⟩)
    · rw [cc]; exact .inl (.inl (.inr hx))
    · rcases h3 with rfl | h3
      · simp
      · obtain rfl := Set.mem_singleton_iff.1 h3
        simp [cc]
  obtain ⟨a, ha, hm⟩ := hF k p ι n l D Y S₁ lam₁ w₀ la unr h0 c0 w₀S clS irr sph off₁
  let R₀ : Set (Pl k) := ↑S₁ ∪ {w, cP w} ∪ ovP k p
  have fR : R₀.Finite := (S₁.finite_toSet.union (by simp)).union AttachedGaloisRepresentation.finite_placesOver₄
  have out : ∀ u, u ∉ R₀ → u ∉ (S₁ : Set (Pl k)) ∧ u ≠ w ∧ u ≠ cP w ∧ u ∉ ovP k p := fun u hu => by
    simp only [R₀, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2⟩
  refine CrystallineDefiniteCongruences.of_box (CrystallineDefiniteCongruences.lim ι hB (Nat.succ_pos n) S₁ fR (fun x hx => .inl (.inl hx)) ha hat.1 hI (fun u v' hu hs => ?_) v hw fun m => ?_)
  · obtain ⟨o1, o2, o3, o4⟩ := out u hu
    have hS' : u ∉ S' := fun h => o1 (Finset.mem_coe.2 (mT u o2 o3 (by simp [h])))
    simp only [lam₁, if_neg o3]
    exact hat.2.2 u v' hS' hs
  obtain ⟨J, fJ, Y', lam', b, hj, hq⟩ := hm m
  have : ∀ j, ∃ ρ : Rep (n + 1) (Ol p), IsRep (Gal k) ρ ∧ TameTaylorWilesSystems.Box (n + 1) (n + 1 - 1) k v.P ρ ∧
      ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P ρ (NormalizedHeckePolynomial (n + 1) u (lam' j u)) := fun j => by
    obtain ⟨i1, i2, ⟨ρ₀, a₀, s₀⟩, o, e⟩ := hj j
    obtain ⟨Pi, hc, hs, hl⟩ := (hU k n hBs l D (Y' j) i1 i2).2 ⟨w₀, ρ₀, c0, a₀, s₀⟩
    rw [la] at hc
    have sc : AutomorphicRepresentationsGL.SC (Pi.loc w₀) := AutomorphicRepresentationsGL.ZelevinskyClassification.Supercuspidal₂.iso (x := WeilDeligneTheory.ptV k w₀) s₀ (AttachedGaloisRepresentation.uniq I D i1 c0 a₀ (hl w₀ c0))
    obtain ⟨ρ, h3, h4⟩ := hG k p ι E₀ n Pi w₀ hB unr ev' n0 hc hs c0 sc
    have sat : ∀ u, u ∉ (S₁ : Set (Pl k)) → cP u ≠ u → (Pi.loc u).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc u) = lam' j u := fun u hu hc' => by
      obtain ⟨ρ', a', b', e'⟩ := o u hu hc'
      obtain ⟨s', e''⟩ := AttachedGaloisRepresentation.sat_eq I a'.1 (AttachedGaloisRepresentation.uniq I D i1 hc' a' (hl u hc')) b'
      exact ⟨s', e''.trans e'⟩
    have wS : w ∉ (S₁ : Set (Pl k)) := fun x => ((mS w).1 (Finset.mem_coe.1 x)).2 (by simp)
    refine ⟨ρ, h3.1, CrystallineDefiniteCongruences.box_of (h4 w v hw hsp (sat w wS hcw).1), fun u v' hu hsu => ?_⟩
    obtain ⟨o1, o2, o3, o4⟩ := out u hu
    obtain ⟨t1, t2⟩ := sat u o1 (AttachedGaloisRepresentation.split_ne hsu)
    rw [← t2]
    exact h3.2.2 u v' (fun x => x.elim o4 fun y => y t1) hsu
  choose ρ q1 q2 q3 using this
  exact ⟨J, fJ, lam', b, ρ, fun j => ⟨(hj j).2.2.2.2, q1 j, q2 j, q3 j⟩, hq⟩
end Crystallinity
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.HeckePolynomialFrobenius
variable {K : Fld} [NumberField K] [IsCMField K]

lemma residueCard_eq_placeNorm {w : Pl K} (v : UnitarySimilitudeShimura.Over K w) : ((GaloisComparison.qq K v.P : ℕ) : ℝ) = SymplecticTransfer.qv w := by
  rw [UnitaryTraceFormula.ConjugateSelfDualSatake.qv_eq_absNorm, v.ov, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

lemma hp_HP {m : ℕ} (π : Cusp K (Fin (2 * m + 1))) {w : Pl K} (v : UnitarySimilitudeShimura.Over K w) :
    PolarisedDeformation.hp π (PolarisedDeformation.hf (2 * m + 1)) v.P v.max = UnitaryTraceFormula.NormalizedHeckePolynomial (2 * m + 1) w (AutomorphicTensorProduct.sat (π.loc w)) := by
  have e : (PolarisedDeformation.pt K v.P v.max).v = w := HeightOneSpectrum.ext v.ov.symm
  have c : (((GaloisComparison.qq K v.P : ℕ) : ℂ)) = ((SymplecticTransfer.qv w : ℝ) : ℂ) := by
    rw [← residueCard_eq_placeNorm v]; simp
  have hq : ((GaloisComparison.qq K v.P : ℕ) : ℂ) ^ (PolarisedDeformation.hf (2 * m + 1)) =
      ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ ((((2 * m + 1 : ℕ) : ℂ) - 1) / 2) := by
    have e1 : (2 * m + 1 - 1) / 2 = m := by omega
    have e2 : (((2 * m + 1 : ℕ) : ℂ) - 1) / 2 = (m : ℂ) := by push_cast; ring
    rw [c, e2, Complex.cpow_natCast, PolarisedDeformation.hf, e1, zpow_natCast]
  simp only [PolarisedDeformation.hp, UnitaryTraceFormula.NormalizedHeckePolynomial, hq]
  rw [e]

lemma ae_frob {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin (2 * m + 1))} {R : Rep (2 * m + 1) (Ol l)}
    (B : Finset ℕ) (hB : ∀ P hP, Off B P → PolarisedDeformation.Sph π P ∧ PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P R (PolarisedDeformation.hp π (PolarisedDeformation.hf (2 * m + 1)) P hP)) :
    ∀ᶠ w : Pl K in cofinite, ∀ v : UnitarySimilitudeShimura.Over K w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v.P R (UnitaryTraceFormula.NormalizedHeckePolynomial (2 * m + 1) w (AutomorphicTensorProduct.sat (π.loc w))) := by
  have fin : {w : Pl K | ∃ p ∈ B, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal}.Finite := by
    have : {w : Pl K | ∃ p ∈ B, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal} ⊆
        ⋃ p ∈ {p ∈ B | p.Prime}, {w : Pl K | (p : 𝓞 K) ∈ w.asIdeal} := by
      rintro w ⟨p, h1, h2, h3⟩
      simp only [Set.mem_iUnion]
      exact ⟨p, by simp [h1, h2], h3⟩
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_) this
    exact UnitarySimilitudeShimura.E.finite_over p (Finset.mem_filter.1 hp).2
  refine eventually_cofinite.2 (fin.subset fun w hw => ?_)
  by_contra hc
  refine hw fun v => ?_
  have off : Off B v.P := fun p h1 h2 h3 => hc ⟨p, h1, h2, (UnitarySimilitudeShimura.Cg.nat_over v p).2 h3⟩
  have := (hB v.P v.max off).2
  rw [hp_HP] at this
  exact this
end Crystallinity.HeckePolynomialFrobenius
namespace Crystallinity
theorem crystalline_weightZero_of_cm (h : Crystallinity.CrC) : AutomorphyLifting.CrystallineWeightZeroOddRank := by
  intro l n _ K _ ι π R rg wt bf att irr P hP hl hS
  obtain ⟨m, rfl⟩ := rg.odd
  obtain ⟨-, cm, hcj⟩ := rg.conjSelfDual₂
  obtain ⟨rep, B, hB⟩ := att
  have hm : 0 < m := by have := rg.one; omega
  let v : UnitarySimilitudeShimura.Over K (PolarisedDeformation.pt K P hP).v := ⟨P, hP, rfl⟩
  have hw : (PolarisedDeformation.pt K P hP).v ∈ UnitaryTraceFormula.ovP K l := (UnitarySimilitudeShimura.Cg.nat_over v l).2 hl
  obtain ⟨_, hs⟩ := hS
  have := h K l ι (2 * m) π R (even_two_mul m) (by omega) ⟨rg.ra, hcj⟩ wt rep irr
    (HeckePolynomialFrobenius.ae_frob ι B hB) _ v hw hs
  exact Crystallinity.CrystallineDefiniteCongruences.box_of this
end Crystallinity
end
end
