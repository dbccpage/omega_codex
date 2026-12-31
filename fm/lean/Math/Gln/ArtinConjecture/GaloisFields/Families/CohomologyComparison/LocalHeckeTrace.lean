import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import Gln.ArtinConjecture.GaloisFields.Families.HeckeActionOnComplexes.UnitOperator
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.GlobalRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.SimpleUnobstructed
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringValuesIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeTraceComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (lf)

section lift
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}
open ArtinGaloisProofs.DoubleCosetLeftReps (localComponent_loc_self localComponent_loc_of_ne)

def rest (w : RamanujanSelberg.Pl D.K) (g : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D := g * (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w g))⁻¹

lemma rest_self (w : RamanujanSelberg.Pl D.K) (g : FiniteAdelicGL₁₁ D) : atW D w (rest w g) = 1 := by
  unfold rest; rw [map_mul, map_inv, localComponent_loc_self, mul_inv_cancel]

lemma rest_ne {w w' : RamanujanSelberg.Pl D.K} (h : w' ≠ w) (g : FiniteAdelicGL₁₁ D) : atW D w' (rest w g) = atW D w' g := by
  unfold rest; rw [map_mul, map_inv, localComponent_loc_of_ne h, inv_one, mul_one]

lemma rest_mul (w : RamanujanSelberg.Pl D.K) (a b : FiniteAdelicGL₁₁ D) : rest w (a * b) = rest w a * rest w b :=
  ArtinGaloisProofs.DoubleCosetLeftReps.adelicGroup_ext_localComponent fun u => by
    by_cases h : u = w
    · subst h; rw [map_mul, rest_self, rest_self, rest_self, one_mul]
    · rw [map_mul, rest_ne h, rest_ne h, rest_ne h, map_mul]

lemma one_mem_localCongruenceSubgroup {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ Ucg (D := D) w := by
  have h := (((ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem : (1 : FiniteAdelicGL₁₁ D) ∈ LocalLevelProductSet D) w).1 hw
  rwa [map_one] at h

lemma cond_iff {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (g : FiniteAdelicGL₁₁ D) :
    (∀ w', w' ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w') ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g = 1)) ↔ rest w g ∈ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D := by
  constructor
  · intro h w'
    by_cases e : w' = w
    · subst e; rw [rest_self]; exact ⟨fun _ => one_mem_localCongruenceSubgroup hw, fun _ => rfl⟩
    · rw [rest_ne e]; exact h w' e
  · intro h w' e
    have := h w'
    rwa [rest_ne e] at this

lemma rest_mem_localLevelSubgroup_of_mem_tameLevelSet {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LocalLevelProductSet D) :
    rest w u ∈ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D := (cond_iff hw u).1 fun w' _ => hu w'

theorem exists_lift {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (hp : (B.p : 𝓞 D.K) ∉ w.asIdeal)
    {h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O} (h : IsLocalHeckeFunction D c w h0) : ∃ hh : RamifiedHeckeFunction D c W0, IsLift w h0 hh := by
  refine ⟨⟨fun g => if ∀ w', w' ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w') ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g = 1) then h0 (atW D w g) else 0, ?_, ?_, ?_, ?_⟩, fun g => rfl⟩
  · intro g hg w' hw'
    split_ifs at hg with hc
    · exact (hc w' fun e => hw' (e ▸ hw)).2 hw'
    · exact absurd rfl hg
  · obtain ⟨Rs, hRs⟩ := h.2
    refine ⟨Rs.image fun x => ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N x, fun g hg => ?_⟩
    split_ifs at hg with hc
    · obtain ⟨x, hx, u, hu, u', hu', he⟩ := hRs _ hg
      have hloc : ∀ k ∈ Ucg (D := D) w, ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N k ∈ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D := fun k hk w' => by
        by_cases e : w' = w
        · subst e; rw [localComponent_loc_self]; exact ⟨fun _ => hk, fun e' => absurd hw e'⟩
        · rw [localComponent_loc_of_ne e]; exact ⟨fun i => one_mem_localCongruenceSubgroup i, fun _ => rfl⟩
      refine ⟨_, Finset.mem_image_of_mem _ hx, rest w g * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N u,
        (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).mul_mem ((cond_iff hw g).1 hc) (hloc u hu), _, hloc u' hu',
        ArtinGaloisProofs.DoubleCosetLeftReps.adelicGroup_ext_localComponent fun v => ?_⟩
      by_cases e : v = w
      · subst e; simp only [map_mul, rest_self, localComponent_loc_self, one_mul]; exact he
      · simp only [map_mul, rest_ne e, localComponent_loc_of_ne e, mul_one]
    · exact absurd rfl hg
  · intro g u u' hu hu'
    refine if_congr ?_ ?_ rfl
    · rw [cond_iff hw, cond_iff hw, rest_mul, rest_mul,
        (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).mul_mem_cancel_right (rest_mem_localLevelSubgroup_of_mem_tameLevelSet hw hu'), (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).mul_mem_cancel_left (rest_mem_localLevelSubgroup_of_mem_tameLevelSet hw hu)]
    · rw [map_mul, map_mul]; exact h.1 _ _ _ ((hu w).1 hw) ((hu' w).1 hw)
  · intro g x hx
    split_ifs with hc
    · have hpp : pPart D g = pPart D (rest w g) :=
        funext fun v => (rest_ne (fun e : v.1 = w => hp (e ▸ v.2)) g).symm
      rw [hpp]
      exact Submodule.smul_mem (DescendedBasicLattice c W0) (h0 (atW D w g))
        (ArtinGaloisProofs.HeckeUnitHomotopy.VRep_pPart_mem_descendedBasicLattice levelSubgroupOpenCompactAllBases_holds ((cond_iff hw g).1 hc) x hx)
    · rw [ZeroMemClass.coe_zero, zero_smul, LinearMap.zero_apply]; exact Submodule.zero_mem _
end lift

section trace
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0))

theorem trOn_of {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) {X : Type} [AddCommGroup X] [Module (Ql B.p) X]
    (ι : (Fin (rankAtPoint (f.comp (prT D c n)) fun m => C.rk m D.β) → Ql B.p) →ₗ[Ql B.p] X) (F : Submodule (Ql B.p) X)
    (hin : ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β, ι x ∈ F)
    (hsur : ∀ z ∈ F, ∃ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β, ι x = z)
    (hker : ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β, ∀ z ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β,
      (ι x = ι z ↔ x - z ∈ C.Bc (f.comp (prT D c n)) D.β))
    (h : RamifiedHeckeFunction D c W0) (E : Module.End (Ql B.p) X) (hst : ∀ z ∈ F, E z ∈ F)
    (hop : ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β, ι (C.hY (f.comp (prT D c n)) h D.β *ᵥ x) = E (ι x))
    (hB : ∀ x ∈ C.Bc (f.comp (prT D c n)) D.β, x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β) :
    C.hdim (f.comp (prT D c n)) D.β = Module.finrank (Ql B.p) F ∧
      C.TrOn (f.comp (prT D c n)) h (LinearMap.trace (Ql B.p) F (E.restrict hst)) := by
  have hG := ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f (i := D.β)
  set G := ArtinGaloisProofs.f7_71.GEs C n f D.β with hGdef
  have hspan : Submodule.span (Ql B.p) (C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β) = G := by
    refine le_antisymm (Submodule.span_le.2 fun x hx => (hG x).2 hx) fun x hx => Submodule.subset_span ((hG x).1 hx)
  have hBle : C.Bc (f.comp (prT D c n)) D.β ≤ G := fun x hx => (hG x).2 (hB x hx)
  let g : G →ₗ[Ql B.p] F := (ι.domRestrict G).codRestrict F fun x => hin x.1 ((hG x.1).1 x.2)
  have hgs : Function.Surjective g := fun z => by
    obtain ⟨x, hx, e⟩ := hsur z.1 z.2
    exact ⟨⟨x, (hG x).2 hx⟩, Subtype.ext e⟩
  have h0G : (0 : Fin (rankAtPoint (f.comp (prT D c n)) fun m => C.rk m D.β) → Ql B.p) ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β :=
    (hG 0).1 G.zero_mem
  have hk : LinearMap.ker g = (C.Bc (f.comp (prT D c n)) D.β).comap G.subtype := by
    ext x
    have := hker x.1 ((hG x.1).1 x.2) 0 h0G
    rw [sub_zero, map_zero] at this
    rw [LinearMap.mem_ker, Submodule.mem_comap, ← Subtype.val_injective.eq_iff]
    exact this
  have hr : LinearMap.range g = ⊤ := LinearMap.range_eq_top.2 hgs
  have hfr := g.finrank_range_add_finrank_ker
  rw [hr, finrank_top, hk, (Submodule.comapSubtypeEquivOfLe hBle).finrank_eq] at hfr
  have hd : C.hdim (f.comp (prT D c n)) D.β = Module.finrank (Ql B.p) F := by
    show Module.finrank (Ql B.p) (Submodule.span (Ql B.p) (C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β)) -
      Module.finrank (Ql B.p) (C.Bc (f.comp (prT D c n)) D.β) = _
    rw [hspan]; omega
  refine ⟨hd, ?_⟩
  have : Module.Finite (Ql B.p) F := Module.Finite.of_surjective g hgs
  let b := Module.finBasisOfFinrankEq (Ql B.p) F hd.symm
  choose x hx using fun i => hgs (b i)
  have hxv : ∀ i, ι (x i).1 = (b i).1 := fun i => congrArg Subtype.val (hx i)
  refine ⟨fun i => (x i).1, LinearMap.toMatrix b b (E.restrict hst), fun i => (hG _).1 (x i).2, ?_, ?_,
    (LinearMap.trace_eq_matrix_trace (Ql B.p) b _).symm⟩
  · intro a ha
    have hs : (∑ i, a i • (x i : Fin (rankAtPoint (f.comp (prT D c n)) fun m => C.rk m D.β) → Ql B.p)) ∈ G := hBle ha
    have e := (hker _ ((hG _).1 hs) 0 h0G).2 (by rwa [sub_zero])
    rw [map_sum, map_zero] at e
    simp only [map_smul, hxv] at e
    have e2 : ∑ i, a i • b i = 0 := Subtype.ext (by simpa using e)
    exact funext fun i => Fintype.linearIndependent_iff.1 b.linearIndependent a e2 i
  · intro j
    have h1 : C.hY (f.comp (prT D c n)) h D.β *ᵥ (x j).1 ∈ G := ArtinGaloisProofs.f7_71.hY_mulVec_mem_GEs C n f h (x j).2
    have h2 : (∑ i, LinearMap.toMatrix b b (E.restrict hst) i j •
        (x i : Fin (rankAtPoint (f.comp (prT D c n)) fun m => C.rk m D.β) → Ql B.p)) ∈ G :=
      G.sum_mem fun i _ => G.smul_mem _ (x i).2
    refine (hker _ ((hG _).1 h1) _ ((hG _).1 h2)).1 ?_
    rw [hop _ ((hG _).1 (x j).2), map_sum]
    simp only [map_smul, hxv, LinearMap.toMatrix_apply]
    have e3 := congrArg Subtype.val (b.sum_repr (E.restrict hst (b j)))
    rw [AddSubmonoidClass.coe_finsetSum] at e3
    exact e3.symm

theorem mem_cycles_of_mem_boundaries {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (i : ℕ) :
    ∀ x ∈ C.Bc (f.comp (prT D c n)) i, x ∈ CyclesAtPoint₂ (f.comp (prT D c n)) C.rk C.d i := by
  intro x hx
  show matrixFamilyAtPoint (f.comp (prT D c n)) (fun m => C.d m i) *ᵥ x = 0
  cases i with
  | zero =>
    have h0 : x = 0 := (Submodule.mem_bot _).1 hx
    rw [h0, Matrix.mulVec_zero]
  | succ j =>
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hx
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ArtinGaloisProofs.F8E_7a.matrixAtPoint_comp_levelProj_padic, ArtinGaloisProofs.F8E_7a.matrixAtPoint_comp_levelProj_padic,
      Matrix.submatrix_mul_equiv, ← Matrix.map_mul, C.dd, Matrix.map_zero _ (map_zero _)]
    simp

end trace

theorem H9_tr_of : MuZero → CmpHIn → ArtinGalois.CuspidalCohomologyInputs.GenIn → FormPartLocalFixedVectors → LocTrIn → H9_tr := by
  intro hM hC hGen hL hT B D c W0 C hOK hS w hw hp hv ar ε r hIsL θ Φ m hθ hΦ hm
  obtain ⟨h0, κ, hh0, hκ, hloc⟩ := hT B D c hOK w hw hp hv ar ε r hIsL θ Φ m hθ hΦ hm
  obtain ⟨hh, hlift⟩ := exists_lift (W0 := W0) hw hp hh0
  refine ⟨hh, κ, hκ, fun n χ φ f hμ hform hev V U hpar hsum hU => ?_⟩
  obtain ⟨hN, hNe⟩ := hOK
  obtain ⟨σ, hσ, hiso⟩ := hpar
  have hsp : ArtinGalois.Aut.Sph φ := hσ.1
  have hmm := hM B D χ hμ
  obtain ⟨πU, hπ, c0, h1⟩ := hC B D c W0 C hNe hN hS n χ f φ hμ hmm hform.2.1 hform.1 hsp hev
  obtain ⟨c1, h2⟩ := hL B D c W0 hNe hN n χ f φ hμ hmm hform hsp hev πU hπ
  obtain ⟨o, ψ, hψ, ι, hin, hsur, hker, hop⟩ := h1 (c0 + c1) (by omega)
  obtain ⟨d, T, hTl, hdim, hst, htr⟩ := h2 (c0 + c1) (by omega) o ψ hψ w hw hp h0 hh0 hh hlift σ hσ
  obtain ⟨hd, hOn⟩ := trOn_of C f ι (UnitPartEigenspace o D.β) hin hsur hker hh (cohomologyEndomorphism D.β (cochainMapOfHom D (ψ hh))) hst (hop hh) (fun x hx => by
    refine ⟨?_, fun t => ⟨0, by rw [pow_zero, Matrix.one_mulVec]; exact hx⟩⟩
    exact ArtinGaloisProofs.HeckeTraceComparison.mem_cycles_of_mem_boundaries C f D.β x hx)
  rw [htr, hloc σ (hGen D.K D.N φ w σ hform.1 hσ) V U hiso hsum hU T hTl] at hOn
  convert hOn using 1
  rw [hd, hdim, Nat.cast_mul]
  ring

end ArtinGaloisProofs.HeckeTraceComparison
