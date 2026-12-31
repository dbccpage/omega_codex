import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.PolygonInvariance
section
open NumberField Matrix Module Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
variable {N : ℕ} {I : Finset ℕ}
section mat
variable {R S : Type} [CommRing R] [CommRing S]
def blockDiagonalMask (I : Finset ℕ) (x : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R := of fun a b => if bk I a = bk I b then x a b else 0
theorem blockDiagonalPart_mul₂ {x y : Matrix (Fin N) (Fin N) R} (hx : isBlockUpperTriangularFor I x) (hy : isBlockUpperTriangularFor I y) : blockDiagonalMask I (x * y) = blockDiagonalMask I x * blockDiagonalMask I y := by
  ext a b
  simp only [blockDiagonalMask, mul_apply, of_apply]
  by_cases e : bk I a = bk I b
  · simp only [e, if_true]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases e1 : bk I b = bk I c
    · simp [e1]
    · have e2 : ¬ bk I c = bk I b := fun h => e1 h.symm
      simp only [e1, e2, if_false, zero_mul, mul_zero]
      rcases lt_or_gt_of_ne e1 with h | h
      · simp [hy c b h]
      · have : bk I c < bk I a := by omega
        simp [hx a c this]
  · simp only [e, if_false]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    by_cases e1 : bk I a = bk I c
    · have : ¬ bk I c = bk I b := fun h => e (e1.trans h)
      simp [this]
    · simp [e1]
theorem leviMask_one : blockDiagonalMask I (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  ext a b
  by_cases e : a = b
  · subst e; simp [blockDiagonalMask]
  · simp [blockDiagonalMask, e]
theorem blockDiagonal_blockDiagonalPart (x : Matrix (Fin N) (Fin N) R) : isBlockDiagonalFor I (blockDiagonalMask I x) := fun a b e => by simp [blockDiagonalMask, e]
theorem leviMask_of_blockDiagonal {x : Matrix (Fin N) (Fin N) R} (h : isBlockDiagonalFor I x) : blockDiagonalMask I x = x := by
  ext a b
  by_cases e : bk I a = bk I b
  · simp [blockDiagonalMask, e]
  · simp [blockDiagonalMask, e, h a b e]
theorem blockDiagonalPart_map (f : R →+* S) (x : Matrix (Fin N) (Fin N) R) : (blockDiagonalMask I x).map f = blockDiagonalMask I (x.map f) := by
  ext a b
  by_cases e : bk I a = bk I b <;> simp [blockDiagonalMask, e]
def lev (g : GL (Fin N) R) (h : isBlockUpperTriangularFor I g.val) : GL (Fin N) R :=
  ⟨blockDiagonalMask I g.val, blockDiagonalMask I (g⁻¹).val, by rw [← blockDiagonalPart_mul₂ h (blockTriangular_inv h), Units.mul_inv, leviMask_one],
    by rw [← blockDiagonalPart_mul₂ (blockTriangular_inv h) h, Units.inv_mul, leviMask_one]⟩
theorem lev_val (g : GL (Fin N) R) (h : isBlockUpperTriangularFor I g.val) : (lev g h).val = blockDiagonalMask I g.val := rfl
theorem lev_inv_val (g : GL (Fin N) R) (h : isBlockUpperTriangularFor I g.val) : ((lev g h)⁻¹).val = blockDiagonalMask I (g⁻¹).val := rfl
theorem lev_mul {g g' : GL (Fin N) R} (h : isBlockUpperTriangularFor I g.val) (h' : isBlockUpperTriangularFor I g'.val) (h'' : isBlockUpperTriangularFor I (g * g').val) :
    lev (g * g') h'' = lev g h * lev g' h' := Units.ext (blockDiagonalPart_mul₂ h h')
theorem lev_of {g : GL (Fin N) R} (h : isBlockUpperTriangularFor I g.val) (h' : isBlockDiagonalFor I g.val) : lev g h = g := Units.ext (leviMask_of_blockDiagonal h')
theorem lev_map (f : R →+* S) {g : GL (Fin N) R} (h : isBlockUpperTriangularFor I g.val) (h' : isBlockUpperTriangularFor I (GeneralLinearGroup.map f g).val) :
    lev (GeneralLinearGroup.map f g) h' = GeneralLinearGroup.map f (lev g h) := Units.ext (blockDiagonalPart_map f g.val).symm
theorem continuous_blockDiagonalPart [TopologicalSpace R] : Continuous (blockDiagonalMask I : Matrix (Fin N) (Fin N) R → _) :=
  continuous_matrix fun a b => by
    by_cases e : bk I a = bk I b
    · simpa [blockDiagonalMask, e] using continuous_id.matrix_elem a b
    · simpa [blockDiagonalMask, e] using continuous_const
end mat
theorem closed_zero {X R : Type} [TopologicalSpace X] [TopologicalSpace R] [T1Space R] [Zero R] {f : X → Matrix (Fin N) (Fin N) R}
    (hf : Continuous f) (P : Fin N → Fin N → Prop) : IsClosed {x | ∀ a b, P a b → f x a b = 0} := by
  have : {x | ∀ a b, P a b → f x a b = 0} = ⋂ a, ⋂ b, ⋂ (_ : P a b), {x | f x a b = 0} := by
    ext x; simp
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (hf.matrix_elem a b)
variable {E : Type} [Field E] [NumberField E]
theorem continuous_realPlace_val (w : AutomorphicRepresentationsGL.RP E) : Continuous fun x : AdelicGeneralLinear E N => (x.1.1 w).val :=
  Units.continuous_val.comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
theorem continuous_complexPlace_val (w : AutomorphicRepresentationsGL.CP E) : Continuous fun x : AdelicGeneralLinear E N => (x.1.2 w).val :=
  Units.continuous_val.comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))
theorem c_F : Continuous fun x : AdelicGeneralLinear E N => x.2.val := Units.continuous_val.comp continuous_snd
theorem closed_A (P : Fin N → Fin N → Prop) : IsClosed {x : AdelicGeneralLinear E N | (∀ w, ∀ a b, P a b → (x.1.1 w).val a b = 0) ∧
    (∀ w, ∀ a b, P a b → (x.1.2 w).val a b = 0) ∧ ∀ a b, P a b → x.2.val a b = 0} := by
  have e : {x : AdelicGeneralLinear E N | (∀ w, ∀ a b, P a b → (x.1.1 w).val a b = 0) ∧
    (∀ w, ∀ a b, P a b → (x.1.2 w).val a b = 0) ∧ ∀ a b, P a b → x.2.val a b = 0} =
      (⋂ w, {x : AdelicGeneralLinear E N | ∀ a b, P a b → (x.1.1 w).val a b = 0}) ∩
      ((⋂ w, {x : AdelicGeneralLinear E N | ∀ a b, P a b → (x.1.2 w).val a b = 0}) ∩ {x : AdelicGeneralLinear E N | ∀ a b, P a b → x.2.val a b = 0}) := by
    ext x; simp
  rw [e]
  exact (isClosed_iInter fun w => closed_zero (continuous_realPlace_val w) P).inter
    ((isClosed_iInter fun w => closed_zero (continuous_complexPlace_val w) P).inter (closed_zero c_F P))
theorem isClosed_adelicLevi : IsClosed (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)) := by
  convert closed_A (E := E) (N := N) (fun a b => bk I a ≠ bk I b) using 1
  ext x; exact mem_adelicLevi
theorem isClosed_adelicParabolic₂ : IsClosed (AdelicParabolic₃ E (N := N) I : Set (AdelicGeneralLinear E N)) := by
  convert closed_A (E := E) (N := N) (fun a b => bk I b < bk I a) using 1
  ext x; exact mem_adelicParabolic
def piA (x : ↥(AdelicParabolic₃ E (N := N) I)) : AdelicGeneralLinear E N :=
  ((fun w => lev (x.1.1.1 w) ((mem_adelicParabolic.1 x.2).1 w), fun w => lev (x.1.1.2 w) ((mem_adelicParabolic.1 x.2).2.1 w)), lev x.1.2 (mem_adelicParabolic.1 x.2).2.2)
theorem lev_cont {X R : Type} [TopologicalSpace X] [CommRing R] [TopologicalSpace R] {f : X → GL (Fin N) R} (hf : Continuous f)
    (h : ∀ x, isBlockUpperTriangularFor I (f x).val) : Continuous fun x => lev (f x) (h x) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_blockDiagonalPart.comp (Units.continuous_val.comp hf)
  · exact continuous_blockDiagonalPart.comp (Units.continuous_coe_inv.comp hf)
theorem continuous_adelicLeviProjection : Continuous (piA : ↥(AdelicParabolic₃ E (N := N) I) → AdelicGeneralLinear E N) := by
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)) ?_
  · exact lev_cont ((continuous_apply w).comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))) _
  · exact lev_cont ((continuous_apply w).comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))) _
  · exact lev_cont (continuous_snd.comp continuous_subtype_val) _
theorem adelicLeviProjection_mem (x : ↥(AdelicParabolic₃ E (N := N) I)) : piA x ∈ AdelicLevi₂ E (N := N) I :=
  mem_adelicLevi.2 ⟨fun w => blockDiagonal_blockDiagonalPart _, fun w => blockDiagonal_blockDiagonalPart _, blockDiagonal_blockDiagonalPart _⟩
theorem adelicLevi_le : AdelicLevi₂ E (N := N) I ≤ AdelicParabolic₃ E I := fun x h => by
  have h' := mem_adelicLevi.1 h
  have c : ∀ {R : Type} [CommRing R] {x : Matrix (Fin N) (Fin N) R}, isBlockDiagonalFor I x → isBlockUpperTriangularFor I x := fun hx a b e => hx a b (ne_of_gt e)
  exact mem_adelicParabolic.2 ⟨fun w => c (h'.1 w), fun w => c (h'.2.1 w), c h'.2.2⟩
theorem adelicLeviProjection_rational_mul {η : GL (Fin N) E} (hη : isBlockUpperTriangularFor I η.val) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E I)
    (h : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * m ∈ AdelicParabolic₃ E I) : piA ⟨_, h⟩ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (lev η hη) * m := by
  have hm' := mem_adelicLevi.1 hm
  have c : ∀ {R : Type} [CommRing R] {x : Matrix (Fin N) (Fin N) R}, isBlockDiagonalFor I x → isBlockUpperTriangularFor I x := fun hx a b e => hx a b (ne_of_gt e)
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · have := lev_mul (I := I) (g := GeneralLinearGroup.map (AutomorphicRepresentationsGL.reE w) η) (g' := m.1.1 w) (blockTriangular_map _ hη) (c (hm'.1 w)) ((mem_adelicParabolic.1 h).1 w)
    rw [lev_of _ (hm'.1 w)] at this
    exact this.trans (congrArg (· * m.1.1 w) (lev_map (AutomorphicRepresentationsGL.reE w) hη (blockTriangular_map _ hη)))
  · have := lev_mul (I := I) (g := GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE w) η) (g' := m.1.2 w) (blockTriangular_map _ hη) (c (hm'.2.1 w)) ((mem_adelicParabolic.1 h).2.1 w)
    rw [lev_of _ (hm'.2.1 w)] at this
    exact this.trans (congrArg (· * m.1.2 w) (lev_map (AutomorphicRepresentationsGL.coE w) hη (blockTriangular_map _ hη)))
  · have := lev_mul (I := I) (g := GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) η) (g' := m.2) (blockTriangular_map _ hη) (c hm'.2.2) (mem_adelicParabolic.1 h).2.2
    rw [lev_of _ hm'.2.2] at this
    exact this.trans (congrArg (· * m.2) (lev_map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) hη (blockTriangular_map _ hη)))
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
theorem standardIndicator_eq_one_iff {h2 : DegreeSupermodularNorthcott} {J : Finset ℕ} {m : AdelicGeneralLinear E N} : standardFlagPolygonIndicator h2 J m = 1 ↔ ∀ j ∈ J, deg m (standardFlagSubspace E N j) = (adelicDegreeFunction h2 m).p j := by
  classical
  unfold standardFlagPolygonIndicator
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by norm_num), fun e => absurd e h⟩
def lipschitzBallIndicator (R : ℝ) (z : AdelicGeneralLinear E N) : ℂ := open Classical in if lip z ≤ R ∧ lip z⁻¹ ≤ R then 1 else 0
theorem lipschitzBallIndicator_support (R : ℝ) : SupportedInLipBall (lipschitzBallIndicator (E := E) (N := N) R) R := fun z h => by
  classical
  unfold lipschitzBallIndicator at h
  by_contra c
  exact h (if_neg c)
theorem pol_bd (h1 : DegreeInvariance) {h2 : DegreeSupermodularNorthcott} (hd : DegreeDuality) (hf : PolygonSymmetryOfKernelSupport) {A R : ℝ} (hR : 0 ≤ R) {m : AdelicGeneralLinear E N} {γ : GL (Fin N) E} {z : ℤ}
    (hl : lip ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E z * m) ≤ R ∧ lip ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E z * m)⁻¹ ≤ R)
    (hq : ∀ i, |halfPolygonVector h2 m i| ≤ A) {k : ℕ} (k1 : 1 ≤ k) (kN : k < N) : pol h2 m k ≤ A + 4 * R * N := by
  classical
  have ne : lipschitzBallIndicator (E := E) (N := N) R ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E z * m) ≠ 0 := by
    unfold lipschitzBallIndicator; rw [if_pos hl]; exact one_ne_zero
  have sym := (hf h1 hd E N h2 _ R m γ z hR (lipschitzBallIndicator_support R) ne).1
  have hN : (0 : ℝ) ≤ N := by positivity
  have base : ∀ k, 1 ≤ k → 2 * k ≤ N → k < N → pol h2 m k ≤ A + 2 * R * N := fun k k1 hk kN => by
    have b := abs_le.1 (sym k k1 kN)
    have q0 := abs_le.1 (hq ⟨k - 1, by omega⟩)
    have A0 : 0 ≤ A := (abs_nonneg _).trans (hq ⟨k - 1, by omega⟩)
    have e : k - 1 + 1 = k := by omega
    simp only [halfPolygonVector, e] at q0
    have c : (k : ℝ) ≤ N := by exact_mod_cast kN.le
    have : R * k ≤ R * N := mul_le_mul_of_nonneg_left c hR
    nlinarith
  by_cases hk : 2 * k ≤ N
  · have := base k k1 hk kN
    nlinarith [mul_nonneg hR hN]
  · have a := base (N - k) (by omega) (by omega) (by omega)
    have b := abs_le.1 (sym (N - k) (by omega) (by omega))
    have e : N - (N - k) = k := by omega
    rw [e] at b
    have c : ((N - k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N k
    have : R * ((N - k : ℕ) : ℝ) ≤ R * N := mul_le_mul_of_nonneg_left c hR
    nlinarith
theorem exists_shift (hN : 1 ≤ N) (x : ℝ) : ∃ z : ℤ, 0 ≤ x + N * (z * AntidiagonalForm.dK E) ∧ x + N * (z * AntidiagonalForm.dK E) ≤ N * AntidiagonalForm.dK E := by
  have hd := scalarDegreeShift_pos (E := E)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : 0 < N * AntidiagonalForm.dK E := by positivity
  refine ⟨⌈-x / (N * AntidiagonalForm.dK E)⌉, ?_, ?_⟩
  · have := Int.le_ceil (-x / (N * AntidiagonalForm.dK E))
    rw [div_le_iff₀ hp] at this
    nlinarith
  · have := Int.ceil_lt_add_one (-x / (N * AntidiagonalForm.dK E))
    have h2 : ((⌈-x / (N * AntidiagonalForm.dK E)⌉ : ℤ) : ℝ) - 1 < -x / (N * AntidiagonalForm.dK E) := by linarith
    rw [lt_div_iff₀ hp] at h2
    nlinarith
theorem rk_map (γ : GL (Fin N) E) (W : Submodule E (Fin N → E)) : finrank E (W.map (Matrix.toLin' γ.val)) = finrank E W :=
  LinearEquiv.finrank_map_eq (AntidiagonalForm.glE γ) W
theorem cpt_M (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) (hf : PolygonSymmetryOfKernelSupport) (hc : MahlerCompactness) (hI : IsThetaStableBreakSet N I) (hN : 1 ≤ N) (A R : ℝ) (hR : 0 ≤ R) :
    ∃ C : Set (AdelicGeneralLinear E N), IsCompact C ∧ ∀ m ∈ AdelicLevi₂ E (N := N) I, ∀ (γ : GL (Fin N) E) (z : ℤ),
      (lip ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E z * m) ≤ R ∧ lip ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E z * m)⁻¹ ≤ R) →
      (∀ i, |halfPolygonVector h2 m i| ≤ A) → standardFlagPolygonIndicator h2 I m = 1 → ∃ g ∈ RationalLeviTwoPowerGroup E (N := N) I, g * m ∈ C := by
  classical
  set C1 := max (A + 4 * R * N) (N * AntidiagonalForm.dK E)
  obtain ⟨Ω, hΩ, hΩ'⟩ := hc E N h2 C1 hN
  obtain ⟨B, hB0, hB⟩ := Ch.lip_cpt h1 hΩ
  obtain ⟨B', hB0', hB'⟩ := Ch.lip_cpt h1 hΩ.inv
  have hj : ∀ j ∈ I, j ≤ N := fun j h => (hI.1 j h).2.le
  let cj : ℕ → ℝ := fun j => deg (1 : AdelicGeneralLinear E N) (standardFlagSubspace E N j) - j * B - j * B'
  let Aj : ↥I → Set (Submodule E (Fin N → E)) := fun j => {W | finrank E W = j.1 ∧ cj j.1 ≤ deg (1 : AdelicGeneralLinear E N) W}
  have fAj : ∀ j, (Aj j).Finite := fun j => (h2 E N (1 : AdelicGeneralLinear E N)).2.2 j.1 _
  have fF : {f : ↥I → Submodule E (Fin N → E) | ∀ i, f i ∈ Aj i}.Finite := Set.Finite.pi' fun j => fAj j
  let rl : (↥I → Submodule E (Fin N → E)) → Prop := fun f => ∃ γ : GL (Fin N) E, ∀ j : ↥I, (standardFlagSubspace E N j.1).map (Matrix.toLin' γ.val) = f j
  let τ : (↥I → Submodule E (Fin N → E)) → GL (Fin N) E := fun f => if h : rl f then h.choose else 1
  let Ω' : Set (AdelicGeneralLinear E N) := ⋃ f ∈ {f : ↥I → Submodule E (Fin N → E) | ∀ i, f i ∈ Aj i}, (fun x => AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (τ f)⁻¹ * x) '' Ω
  have cΩ' : IsCompact Ω' := fF.isCompact_biUnion fun f _ => hΩ.image (continuous_const.mul continuous_id)
  let C : Set (AdelicGeneralLinear E N) := piA '' (Subtype.val ⁻¹' Ω' : Set ↥(AdelicParabolic₃ E (N := N) I))
  have cC : IsCompact C := ((isClosed_adelicParabolic₂ (E := E) (N := N) (I := I)).isClosedEmbedding_subtypeVal.isCompact_preimage cΩ').image continuous_adelicLeviProjection
  refine ⟨C, cC, fun m hm γ z hl hq hs => ?_⟩
  obtain ⟨s, s0, s1⟩ := exists_shift (E := E) hN (deg m ⊤)
  have hm' : sc2 E s * m ∈ AdelicLevi₂ E (N := N) I := mul_mem (twoPowScalar_mem s) hm
  have dtop : deg (sc2 E s * m) ⊤ = deg m ⊤ + N * (s * AntidiagonalForm.dK E) := by rw [AntidiagonalForm.deg_sc, finrank_top, finrank_fin_fun]
  obtain ⟨g, hg⟩ := hΩ' (sc2 E s * m) (fun k k1 kN => by
      rw [pol_sc s m kN.le]
      exact (pol_bd h1 hd hf hR hl hq k1 kN).trans (le_max_left _ _))
    (by rw [dtop]; exact s0) (by rw [dtop]; exact s1.trans (le_max_right _ _))
  have hs' := standardIndicator_eq_one_iff.1 ((standardIndicator_twoPowScalar_mul s hj m).trans hs)
  let f : ↥I → Submodule E (Fin N → E) := fun j => (standardFlagSubspace E N j.1).map (Matrix.toLin' g.val)
  have hfF : ∀ i, f i ∈ Aj i := fun j => by
    have rk : finrank E (f j) = j.1 := (rk_map g _).trans (Ch.rk_std (hj _ j.2))
    refine ⟨rk, ?_⟩
    have e1 := (h1 E N (sc2 E s * m)).2.1 g (standardFlagSubspace E N j.1)
    have e2 := hs' j.1 j.2
    have e3 := p_rat h1 (h2 := h2) g (sc2 E s * m) (hj _ j.2)
    have e4 := MaximalDegreePolygon.deg_le_p (adelicDegreeFunction h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g * (sc2 E s * m))) (standardFlagSubspace E N j.1)
    rw [Ch.rk_std (hj _ j.2)] at e4
    have e5 := hB _ hg 1 (standardFlagSubspace E N j.1)
    rw [one_mul, Ch.rk_std (hj _ j.2)] at e5
    have e6 := hB' _ (Set.inv_mem_inv.2 hg) (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g * (sc2 E s * m)) (f j)
    rw [mul_inv_cancel, rk] at e6
    have e4' : deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g * (sc2 E s * m)) (standardFlagSubspace E N j.1) ≤ (adelicDegreeFunction h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g * (sc2 E s * m))).p j.1 := e4
    have e1' : deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g * (sc2 E s * m)) (f j) = deg (sc2 E s * m) (standardFlagSubspace E N j.1) := e1
    show deg (1 : AdelicGeneralLinear E N) (standardFlagSubspace E N j.1) - j.1 * B - j.1 * B' ≤ deg (1 : AdelicGeneralLinear E N) (f j)
    linarith
  have hr : rl f := ⟨g, fun j => rfl⟩
  have hτ : ∀ j : ↥I, (standardFlagSubspace E N j.1).map (Matrix.toLin' (τ f).val) = f j := fun j => by
    simp only [τ, dif_pos hr]
    exact hr.choose_spec j
  have hη : isBlockUpperTriangularFor I ((τ f)⁻¹ * g).val := blockTriangular_of_stabilises_standard fun j hj' v hv => by
    have a : Matrix.toLin' g.val v ∈ f ⟨j, hj'⟩ := ⟨v, hv, rfl⟩
    rw [← hτ ⟨j, hj'⟩] at a
    obtain ⟨u, hu, e⟩ := a
    have : Matrix.toLin' ((τ f)⁻¹ * g).val v = u := by
      rw [Units.val_mul, Matrix.toLin'_mul, LinearMap.comp_apply, ← e, ← LinearMap.comp_apply, ← Matrix.toLin'_mul]
      simp
    rw [this]; exact hu
  have hu : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ ((τ f)⁻¹ * g) * (sc2 E s * m) ∈ AdelicParabolic₃ E (N := N) I :=
    mul_mem (rational_mem_adelicParabolic (mem_rationalParabolic.2 hη)) (adelicLevi_le hm')
  have e := adelicLeviProjection_rational_mul hη hm' hu
  refine ⟨AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (lev _ hη) * sc2 E s, mul_mem (Subgroup.subset_closure (Or.inl ⟨_, mem_rationalLevi.2 (blockDiagonal_blockDiagonalPart _), rfl⟩))
    (Subgroup.subset_closure (Or.inr ⟨s, rfl⟩)), ⟨_, hu⟩, ?_, ?_⟩
  · refine Set.mem_biUnion (x := f) hfF ⟨_, hg, ?_⟩
    show AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (τ f)⁻¹ * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g * (sc2 E s * m)) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ ((τ f)⁻¹ * g) * (sc2 E s * m)
    rw [map_mul, mul_assoc]
  · rw [e, mul_assoc]
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
