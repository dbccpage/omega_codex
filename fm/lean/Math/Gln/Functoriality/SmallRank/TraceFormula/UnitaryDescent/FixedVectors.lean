import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.FixedVectorsAbstract
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LevelsAndSemigroups
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.FixedVectorTrace₂
open AdelicMatching InertHeckeOperators UnitaryDescentAscent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
theorem iS_eq {w : Pl E} (hw : cP w ≠ w) : iS Z hw = LocB.jG Z w hw := MonoidHom.ext fun a => Subtype.ext rfl
theorem placeFactor_splitPlace (L : FrameLevel₂ Z) {w : Pl E} (hw : cP w ≠ w) : IsLocalProductDecomposition L.U (L.Jw w) (LocB.jG Z w hw) (LocB.pG w) := by
  rw [← iS_eq]; exact placeFactor_splitUnitary L hw
theorem mem_J {L : FrameLevel₂ Z} {x : FiniteAdelicUnits₃ E 𝔅} : x ∈ L.J ↔ ∀ w, prW w x ∈ L.Jw w := by simp [FrameLevel₂.J, Subgroup.mem_iInf]
variable {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E}
section G
variable {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N)
include hM hN
theorem schur_of_localComponent_unitary (L : FrameLevel₂ Z) {w : Pl E} (hw : cP w ≠ w) {ρ} (h : IsSplitLocalComponent₂ M N w ρ) : IsSchurIrreducible ρ ∧ N ≤ up M (LocB.jG Z w hw) (⊤ : Submodule ℂ ρ.Y) :=
  have h' := (LocB.localComponent_unitary_iff_occurs Z M N hw ρ).1 h
  ⟨sch_of_occ (LocB.localSplitting_unitary_split Z hw) hM hN h', le_isotypic_top_of_occurs (placeFactor_splitPlace L hw) hN h'⟩
theorem sch_and_le_up_of_locI (L : FrameLevel₂ Z) {v : V E} (hv : ¬ Split v) {σ} (h : IsInertLocalComponent Z M N hv σ) : IsSchurIrreducible σ ∧ N ≤ up M (iG Z hv) (⊤ : Submodule ℂ σ.Y) :=
  have h' := (LocC.localComponent_inert_iff_occurs Z hv M N σ).1 h
  ⟨sch_of_occ (LocC.localSplitting_unitary_inert Z hv) hM hN h', le_isotypic_top_of_occurs (placeFactor_unitary hv L) hN h'⟩
theorem fixedVector_step_of_split {w : Pl E} (hw : cP w ≠ w) {ρ} (h : IsSplitLocalComponent₂ M N w ρ) (ne : fx ρ (L.Jw w) ≠ ⊥) :
    Step (fun (w : Pl E) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) => prW w g.1 = 1) M N L.U w := by
  obtain ⟨a, b⟩ := schur_of_localComponent_unitary hM hN L hw h
  refine step_of _ (placeFactor_splitPlace L hw) (prj Sf.locallyProfinite_finAdelicUnitary hM) hN.2.1 b a ne (fun c hc => hc) fun g q hq => ?_
  have p1 := (placeFactor_splitPlace L hw).p1 g
  by_cases e1 : q = w
  · subst e1; exact p1
  by_cases e2 : q = cP w
  · subst e2; exact LocB.localProj_conjPlace_eq_one Z _ p1
  · show prW q ((LocB.jG Z w hw (LocB.pG w g))⁻¹.1 * g.1) = 1
    rw [map_mul, InvMemClass.coe_inv, map_inv, LocB.localProj_splitEmbedding_of_ne Z hw _ q e1 e2, inv_one, one_mul, hq]
theorem fixedVector_step_of_inert {w : Pl E} (hw : cP w = w) {σ} (h : IsInertLocalComponent Z M N (orb_inert hw) σ)
    (ne : fx σ (UnitaryLevelPullback (L.Jv (orb w))) ≠ ⊥) : Step (fun (w : Pl E) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) => prW w g.1 = 1) M N L.U w := by
  have hv := orb_inert hw
  obtain ⟨a, b⟩ := sch_and_le_up_of_locI hM hN L hv h
  have t1 : ∀ c, InertHeckeOperators.pG Z hv c = 1 → prW w c.1 = 1 := fun c hc => by
    have : Z.prI hv c.1 = Z.prI hv 1 := by rw [map_one]; exact congrArg inG hc
    simpa using prW_eq_of_pr_eq Z _ this (mem_orb w)
  refine step_of _ (placeFactor_unitary hv L) (prj Sf.locallyProfinite_finAdelicUnitary hM) hN.2.1 b a ne t1 fun g q hq => ?_
  by_cases e : q ∈ (orb w).1
  · obtain rfl := inert_eq hv e (mem_orb w)
    exact t1 _ ((placeFactor_unitary hv L).p1 g)
  · show prW q ((iG Z hv (InertHeckeOperators.pG Z hv g))⁻¹.1 * g.1) = 1
    rw [map_mul, InvMemClass.coe_inv, map_inv, coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ e, inv_one, one_mul, hq]
theorem c1 (h1 : ∀ w ∈ W.W, ∃ ρ, IsSplitLocalComponent₂ M N w ρ ∧ fx ρ (L.Jw w) ≠ ⊥)
    (h2 : ∀ v (hv : ¬ Split v), ∃ σ, IsInertLocalComponent Z M N hv σ ∧ fx σ (UnitaryLevelPullback (L.Jv v)) ≠ ⊥) : N ⊓ fx M L.U ≠ ⊥ := by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hN.1
  have ho : {g : FiniteAdelicUnitaryGroup₃ E 𝔅 | M.π g y = y} ∈ 𝓝 (1 : FiniteAdelicUnitaryGroup₃ E 𝔅) := (hM.1 y).mem_nhds (by simp)
  obtain ⟨X, hX, hs⟩ := (mem_nhds_subtype _ _ _).1 ho
  obtain ⟨S, Y, hY, h⟩ := Z.nhd X (by simpa using hX)
  let r : Pl E → Pl E := fun w => if w ∈ W.W ∨ cP w = w then w else cP w
  have rr : ∀ w, r w ∈ W.W ∨ cP (r w) = r w := fun w => by
    by_cases c : w ∈ W.W ∨ cP w = w
    · simpa only [r, if_pos c] using c
    · simp only [r, if_neg c]
      push Not at c
      exact .inl (((W.spec w).1 c.2).resolve_left c.1)
  refine fix_of (fun (w : Pl E) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) => prW w g.1 = 1) (S.image r) (fun p hp => ?_) y hy y0 fun g hg t => ?_
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    rcases rr w with a | a
    · obtain ⟨ρ, l, ne⟩ := h1 _ a
      exact fixedVector_step_of_split hM hN (W_spl a) l ne
    · obtain ⟨σ, l, ne⟩ := h2 _ (orb_inert a)
      exact fixedVector_step_of_inert hM hN a l ne
  · refine hs (h g.1 (fun w hw => ?_) fun w => (L.op w).2 (mem_J.1 (Subgroup.mem_subgroupOf.1 hg) w))
    have e : prW w g.1 = 1 := by
      have := t (r w) (Finset.mem_image_of_mem r hw)
      have aux : ∀ p, p = w → prW p g.1 = 1 → prW w g.1 = 1 := by rintro _ rfl h; exact h
      by_cases c : w ∈ W.W ∨ cP w = w
      · exact aux _ (if_pos c) this
      · have aux2 : ∀ p, p = cP w → prW p g.1 = 1 → prW w g.1 = 1 := by
          rintro _ rfl h; exact aux _ (LocB.conjPlace_conjPlace_eq_self w) (LocB.localProj_conjPlace_eq_one Z g h)
        exact aux2 _ (if_neg c) this
    rw [e]; exact mem_of_mem_nhds (hY w)
theorem c2 (h : N ⊓ fx M L.U ≠ ⊥) : (∀ w ∈ W.W, ∀ ρ, IsSplitLocalComponent₂ M N w ρ → fx ρ (L.Jw w) ≠ ⊥) ∧
    ∀ v (hv : ¬ Split v) σ, IsInertLocalComponent Z M N hv σ → fx σ (UnitaryLevelPullback (L.Jv v)) ≠ ⊥ :=
  ⟨fun w hw ρ l => have a := schur_of_localComponent_unitary hM hN L (W_spl hw) l; fx_ne_bot_of_inf_fx_ne_bot (placeFactor_splitPlace L (W_spl hw)) a.1 a.2 h,
    fun v hv σ l => have a := sch_and_le_up_of_locI hM hN L hv l; fx_ne_bot_of_inf_fx_ne_bot (placeFactor_unitary hv L) a.1 a.2 h⟩
end G
section H
variable {M : Rp (FiniteAdelicUnits₃ E 𝔅)} {N : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N)
include hM hN
theorem schur_of_localComponent_units (L : FrameLevel₂ Z) (w : Pl E) {ρ} (h : IsUnitsLocalComponent M N w ρ) : IsSchurIrreducible ρ ∧ N ≤ up M (Z.inc w) (⊤ : Submodule ℂ ρ.Y) :=
  have h' := (LocB.localComponent_units_iff_occurs Z M N w ρ).1 h
  ⟨sch_of_occ (LocB.localSplitting_finiteAdelicUnits Z w) hM hN h', le_isotypic_top_of_occurs (placeFactor_localAlgebra L w) hN h'⟩
theorem c3 (h1 : ∀ w, ∃ ρ, IsUnitsLocalComponent M N w ρ ∧ fx ρ (L.Jw w) ≠ ⊥) : N ⊓ fx M L.J ≠ ⊥ := by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hN.1
  obtain ⟨S, Y, hY, h⟩ := Z.nhd _ ((hM.1 y).mem_nhds (by simp))
  refine fix_of (fun (w : Pl E) (g : FiniteAdelicUnits₃ E 𝔅) => prW w g = 1) S (fun p _ => ?_) y hy y0 fun g hg t =>
    h g (fun w hw => ?_) fun w => (L.op w).2 (mem_J.1 hg w)
  · obtain ⟨ρ, l, ne⟩ := h1 p
    obtain ⟨a, b⟩ := schur_of_localComponent_units hM hN L p l
    refine step_of _ (placeFactor_localAlgebra L p) (prj Sf.locallyProfinite_finAdelicUnits hM) hN.2.1 b a ne (fun c hc => hc) fun g q hq => ?_
    by_cases e : q = p
    · subst e; exact (placeFactor_localAlgebra L q).p1 g
    · rw [map_mul, map_inv, Z.inc_ne _ _ _ e, inv_one, one_mul, hq]
  · rw [t w hw]; exact mem_of_mem_nhds (hY w)
theorem c4 (h : N ⊓ fx M L.J ≠ ⊥) (w ρ) (l : IsUnitsLocalComponent M N w ρ) : fx ρ (L.Jw w) ≠ ⊥ :=
  have a := schur_of_localComponent_units hM hN L w l; fx_ne_bot_of_inf_fx_ne_bot (placeFactor_localAlgebra L w) a.1 a.2 h
end H
end UnitaryBaseChange.FixedVectorTrace₂
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.FixedVectorTrace₂
open AdelicMatching InertHeckeOperators UnitaryDescentAscent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
  {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E}
theorem θ_J {w u : Pl E} (hu : cP w = u) {a} (ha : a ∈ L.Jw w) : LocT.θ Z w u a ∈ L.Jw u := by
  subst hu
  have := L.st w (Z.inc w a) (by rwa [Z.inc_self])
  show prW (cP w) (star (Z.inc w a))⁻¹ ∈ _
  rw [map_inv]; exact inv_mem this
theorem finrank_rc {G G' : Type} [Group G] [Group G'] (ρ : Rp G) (f : G' →* G) (J' : Subgroup G') (J : Subgroup G)
    (h : ∀ y : ρ.Y, (∀ k ∈ J', ρ.π (f k) y = y) ↔ ∀ k ∈ J, ρ.π k y = y) :
    Module.finrank ℂ (fx (LocT.rc ρ f) J') = Module.finrank ℂ (fx ρ J) := by
  have e : Representation.invariants ((ρ.π.comp f).comp J'.subtype) = fx ρ J := Submodule.ext fun y =>
    ⟨fun a => mem_fx_iff₂.2 ((h y).1 fun k hk => a ⟨k, hk⟩), fun a k => (h y).2 (mem_fx_iff₂.1 a) k.1 k.2⟩
  show Module.finrank ℂ (Representation.invariants ((ρ.π.comp f).comp J'.subtype)) = _
  rw [e]
theorem c5 {M : Rp (FiniteAdelicUnits₃ E 𝔅)} {N : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) {k : Module.End ℂ M.Y} (hk : ThSt M N k)
    (hk0 : ∃ y ∈ N, k y ≠ 0) (w) (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) (ρ' : Rp (LocalisedAlgebra 𝔅 (cP w))ˣ) (l : IsUnitsLocalComponent M N w ρ) (l' : IsUnitsLocalComponent M N (cP w) ρ') :
    Module.finrank ℂ (fx ρ' (L.Jw (cP w))) = Module.finrank ℂ (fx ρ (L.Jw w)) := by
  have U : ∀ u (a b : Rp (LocalisedAlgebra 𝔅 u)ˣ), IsUnitsLocalComponent M N u a → IsUnitsLocalComponent M N u b → AutomorphicRepresentationsGL.IsIsomorphicRep a b := fun u a b x y =>
    (LocA.occ M N hN (LocB.localSplitting_finiteAdelicUnits Z u) hM).2 a b ((LocB.localComponent_units_iff_occurs Z M N u a).1 x) ((LocB.localComponent_units_iff_occurs Z M N u b).1 y)
  by_cases hw : cP w = w
  · have : ∀ u, u = w → ∀ ρ' : Rp (LocalisedAlgebra 𝔅 u)ˣ, IsUnitsLocalComponent M N u ρ' →
        Module.finrank ℂ (fx ρ' (L.Jw u)) = Module.finrank ℂ (fx ρ (L.Jw w)) := by
      rintro _ rfl ρ' l'
      exact finrank_fx_eq_of_iso (U _ _ _ l' l) _
    exact this _ hw ρ' l'
  · have l2 := LocT.localComponent_units_conjPlace Z M N hN k hk hk0 hw rfl ρ l
    rw [finrank_fx_eq_of_iso (U _ _ _ l' l2)]
    exact finrank_rc ρ _ _ _ fun y => ⟨fun h j hj => by
      have := h _ (θ_J rfl hj)
      rwa [LocT.θθ Z hw rfl] at this, fun h j hj => h _ (θ_J (LocB.conjPlace_conjPlace_eq_self w) hj)⟩
theorem c6 (hL : InertPointwiseMatching) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) {T : Finset (NonsplitPlace E)} (hT : LvT L T) (z : NonsplitPlace E → Fin n → ℂˣ)
    {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N)
    (g : ∀ y, y ∈ gen M L.U (ΛT Z T) nF (χT Z T z) → ∀ v ∈ T, y ∈ restrictedGenHeckeEigenspace M (iG Z v.2) (UnitaryLevelPullback (L.Jv v.1)) (ΛI n v.1) nG (chT (uEig (z v))))
    (h : N ⊓ gen M L.U (ΛT Z T) nF (χT Z T z) ≠ ⊥) (v) (hv : v ∈ T) (σ) (l : IsInertLocalComponent Z M N v.2 σ) :
    gen σ (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig (z v))) ≠ ⊥ := by
  have e : L.Jv v.1 = IwH n v.1 := by simpa [hv] using hT v
  have a := sch_and_le_up_of_locI hM hN L v.2 l
  obtain ⟨t, ht⟩ := kind_ex hT v.1 v.2
  rw [← e]
  exact gen_ne_of a.1 a.2 (finv hL hE hn v.2 ht).2 (fun y hy => g y hy v hv) h
theorem gl_iH {v : V E} (hv : ¬ Split v) (s : LocalInvolutionMatrixUnits n v) :
    Z.gl (Z.nS hv _ (chosenPlaceAbove₂ v).2) (prW (chosenPlaceAbove₂ v).1 (iH Z hv s)) = toH (chosenPlaceAbove₂ v) s := by
  have := gl_prW_eq_ev_pr Z (Z.nS hv) (chosenPlaceAbove₂ v) (iH Z hv s)
  rw [prI_iH_eq_self] at this
  exact this.trans (Units.ext rfl)
theorem gl_surj {w : Pl E} (hw : w ∉ Z.SB) : Function.Surjective (Z.gl hw) := fun g =>
  ⟨Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom g, Units.ext (by simp)⟩
theorem c7 (hMu : InertHeckeMultiplicativity) (hL : InertPointwiseMatching) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) {T : Finset (NonsplitPlace E)} (hT : LvT L T) (z : NonsplitPlace E → Fin n → ℂˣ)
    {M : Rp (FiniteAdelicUnits₃ E 𝔅)} {N : Submodule ℂ M.Y} (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N)
    (g : ∀ y, y ∈ gen M L.J (ΛT Z T) id (χT Z T z) → ∀ v ∈ T, y ∈ restrictedGenHeckeEigenspace M (iH Z v.2) (L.Jv v.1) (ΛI n v.1) id (chT (uEig (z v))))
    (h : N ⊓ gen M L.J (ΛT Z T) id (χT Z T z) ≠ ⊥) (v) (hv : v ∈ T) (π : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v.1).1))
    (l : IsUnitsLocalComponent M N (chosenPlaceAbove₂ v.1).1 (Z.pull (Z.nS v.2 _ (chosenPlaceAbove₂ v.1).2) π)) :
    gen π (AutomorphicRepresentationsGL.Iw _ _) (ΛI n v.1) (toH (chosenPlaceAbove₂ v.1)) (chT (uEig (z v))) ≠ ⊥ := by
  have e : L.Jv v.1 = IwH n v.1 := by simpa [hv] using hT v
  obtain ⟨-, bij, hI, -⟩ := hMu E n v.1 hE v.2 hn
  have a := schur_of_localComponent_units hM hN L _ l
  have s1 : IsSchurIrreducible π := (schur_restrict_iff_of_surjective (gl_surj _)).1 a.1
  have s2 : IsSchurIrreducible (rs π (toH (chosenPlaceAbove₂ v.1))) := (schur_restrict_iff_of_surjective bij.2).2 s1
  obtain ⟨-, -, j, j0, jN, jh⟩ := l
  have le : N ≤ up M (iH Z v.2) (⊤ : Submodule ℂ (rs π (toH (chosenPlaceAbove₂ v.1))).Y) :=
    le_up (placeFactor_units v.2 L) hN (j := j) (fun s u => by
      have := jh (iH Z v.2 s) (fun u hu => Z.inc_ne _ _ _ hu) u
      rw [← this]
      show j (π.π _ u) = j (π.π (Z.gl _ _) u)
      rw [gl_iH]) j0 jN
  obtain ⟨t, ht⟩ := kind_ex hT v.1 v.2
  have fv := (finv hL hE hn v.2 ht).1
  have n0 := gen_ne_of s2 le fv (s := id) (fun y hy => g y hy v hv) h
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 n0
  let f := MulEquiv.ofBijective (toH (chosenPlaceAbove₂ v.1)) bij
  have P : IsLocalProductDecomposition (AutomorphicRepresentationsGL.Iw _ _) (L.Jv v.1) (toH (chosenPlaceAbove₂ v.1)) f.symm.toMonoidHom :=
    { pi := fun s => f.symm_apply_apply s
      comm := fun s c hc => by
        obtain rfl : c = 1 := f.symm.injective (by simpa using hc)
        exact Commute.one_right _
      iJ := fun s hs => by rw [e, hI] at hs; exact hs
      pJ := fun g hg => by
        rw [e, hI, Subgroup.mem_comap]
        have : toH (chosenPlaceAbove₂ v.1) (f.symm.toMonoidHom g) = g := f.apply_symm_apply g
        rwa [this] }
  exact (Submodule.ne_bot_iff _).2 ⟨y, gen_iso P bij.2 fv hy, y0⟩
end UnitaryBaseChange.FixedVectorTrace₂
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators FixedVectorTrace₂
theorem fixedVectors_first_clauses : FX' := fun gi so hL hMu E _ _ n 𝔅 _ _ _ _ _ A Z W L T z hE hn hT => by
  have g := gi so hL hMu E n 𝔅 A Z W L T z hE hn hT
  refine ⟨fun M N hM hN => c1 hM hN, fun M N hM hN => c2 hM hN, fun M N hM hN => c3 hM hN, fun M N hM hN h w ρ => c4 hM hN h w ρ,
    fun M N k hM hN hk hk0 w ρ ρ' => c5 hM hN hk hk0 w ρ ρ', fun M N hM hN h v hv σ l => ?_, fun M N hM hN h v hv π l => ?_⟩
  · exact c6 hL hE hn hT z hM hN (fun y hy => ((g.2 M y).1 hy).2) h v hv σ l
  · exact c7 hMu hL hE hn hT z hM hN (fun y hy => ((g.1 M y).1 hy).2) h v hv π l
end UnitaryBaseChange.UnitaryDescentAscent
end
end
