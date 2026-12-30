import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TestFunctionBase
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TestFunctionLocal
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding

theorem spectralSupport_third_of_premises : ScC → E0 → ClosureApproximationDescent → WeightLiftsMatch → TwoPlaceOperatorRelation → MapsToCuspFormsBothSides := by
  rintro sc h hB - hE ka K Om _ _ _ _ gen K0 om ψ k fr pi T un hK X m D N' v ω r l Φ φ hX hD rfl hP ⟨hv, hω, -, n2, c0, hi, hw, -⟩ hl ⟨W', hW, tn⟩ hφ
  have H := localExtensionProperties_of_isUnif h hX (un v)
  have := finite_residueField_place₂ hX v
  have := Fintype.ofFinite (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)
  have := fr.1
  have := fr.2.2.1
  have := fr.2.2.2.1
  obtain ⟨Ψ, ne, -⟩ := exists_residue_addChar_ne_one fr (hK v hv) (un v)
  obtain ⟨V, hV⟩ := H.ex
  obtain ⟨τ, ht⟩ := exists_linearMap_eq_constantExtensionTrace hX
  obtain ⟨β, b1, b2⟩ := exists_surjective_residueClass_trace_map hX ht hV
  obtain ⟨b, hb, -⟩ := exists_place_map_ov_iff_finite_fibers h hX
  have eI : D.i v = IwahoriRadical v id := NonUnitalSubalgebra.ext hi
  have eJ : D.J v = D.i v := NonUnitalSubalgebra.toSubmodule_injective (by rw [(hD.2.2.2.2 v hv).2.2.1, c0]; exact sup_eq_right.2 (bot_le (a := D.i v)))
  let π : X.Lˣ := Units.map (algebraMap K X.L : K →* X.L) (pi v)
  have up : ∀ W, liesOverPlace₄ X v W → B.IsUnif W (π : X.L) := H.up
  have jj : ∀ {u}, u ∈ OnePlusExtendedSubalgebra X (D.J v) ↔ ∀ W, liesOverPlace₄ X v W → MemProUnipotentIwahori W π u := fun {u} => by
    rw [eJ, eI]; exact jj_of_nl_iwahoriRadical H (eI ▸ (hD.2.2.2.2 v hv).1)
  let w := fun (a : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ) (δ : G X (k + 1)) => (Ψ (∑ j, a j * ResidueClassAtPlace v (τ (AffineSimpleCoord π δ j))))⁻¹
  let co := fun a : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ => gaussSum ω Ψ ^ (k + 1) * ω⁻¹ (∏ i, a i : (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ)
  have wm : ∀ a, ∀ p ∈ OnePlusExtendedSubalgebra X (D.J v), ∀ q ∈ OnePlusExtendedSubalgebra X (D.J v), w a (p * q) = w a p * w a q := fun a p hp q hq => by
    have := fun j => residueClass_constantExtensionTrace_add hX ht (fun W e => affineSimpleCoord_mem (jj.1 (mul_mem hp hq) W e) j) (fun W e => affineSimpleCoord_mem (jj.1 hp W e) j) (fun W e => affineSimpleCoord_mem (jj.1 hq W e) j)
      fun W e => residueClass_affineSimpleCoord_mul (up W e) (jj.1 hp W e) (jj.1 hq W e) j
    simp only [w, this, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul, mul_inv]
  have w1 : ∀ a, ∀ p ∈ Kb X v (D.N v), p ∈ OnePlusExtendedSubalgebra X (D.J v) ∧ w a p = 1 := fun a p hp => by
    have c : ∀ W, liesOverPlace₄ X v W → Cong W 2 p := n2 ▸ mem_kb_iff_cong.1 hp
    have i := fun W e => mem_proIwahori_of_congruent_two (up W e) (c W e)
    have := fun j => residueClass_trace_eq_zero_of_valuation_lt_one hX ht fun W e => (residueClass_eq_zero_iff (affineSimpleCoord_mem (i W e) j)).1 (residueClass_affineSimpleCoord_eq_zero (up W e) (c W e) j)
    exact ⟨jj.2 i, by simp [w, this]⟩
  have ws : ∀ η ∈ OnePlusExtendedSubalgebra X (D.J v), W' v η = ∑ a, co a * w a η := fun η hη => by
    rw [eJ] at hη
    obtain ⟨γ, e5⟩ := exists_io_sub_one_eq_sum_iterate_tg H (hD.2.2.2.2 v hv).1 hη
    have e4 := hW v hv 1 (one_mem _) η hη 1 γ (by simp [TwistedNorm₃, nm]) e5
    have e3 : γ.val - 1 ∈ (D.i v).toSubmodule := mem_of_matrixBaseChangeHom_mem_constantExtensionSpan hX (by
      rw [← io_val_sub_one, e5]
      exact sum_mem fun j _ => sub_one_mem_constantExtensionSpan_of_mem_JJ H (hD.2.2.2.2 v hv).1 (nm_tg_mem_jj hX hη j).2)
    have e : ∀ j, τ (AffineSimpleCoord π η j) = AffineSimpleCoord (pi v) γ j := fun j => (algebraMap K X.L).injective (by
      have it : ∀ n p q, (((tg X)^[n] η).val - 1) p q = (X.θ ^ n) ((η.val - 1) p q) := fun n p q => by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterate_succ_apply', tg_val_sub_one, pow_succ', AlgEquiv.mul_apply, ← ih]; rfl
      have := congrFun₂ e5 j (j + 1)
      rw [io_val_sub_one, Matrix.sum_apply] at this
      have s : ((AffineRootScale π j : X.Lˣ) : X.L) = algebraMap K X.L (AffineRootScale (pi v) j : Kˣ) := by unfold AffineRootScale; split_ifs <;> simp [π]
      simp only [ht, constantExtensionTrace_eq_sum, AffineSimpleCoord, map_div₀, s, AlgEquiv.commutes, ← Finset.sum_div, ← it, ← this]
      rfl)
    have i : ∀ j, AffineSimpleCoord (pi v) γ j ∈ v.1 := fun j => e j ▸ constantExtensionTrace_mem_valuationSubring hX ht fun W q => affineSimpleCoord_mem (jj.1 (eJ ▸ hη) W q) j
    rw [one_mul, one_mul] at e4
    rw [e4, hw γ (mem_onePlusExtendedSubalgebra_one_of_sub_one_mem e3) ⟨∏ j, AffineSimpleCoord (pi v) γ j, prod_mem fun j _ => i j⟩ (by simp only [Fin.prod_univ_castSucc, affineSimpleCoord_castSucc, affineSimpleCoord_last]), ← residueClass_coe, (residueClass_sum_and_prod i).2,
      pow_mul, ← Nat.cast_pow, ← ((FunctionFieldLFunctionRoots.base_holds ka K fr.2.1).2.2.2.2.2.2.1 v).2, Nat.card_eq_fintype_card, card_pow_mul_char_prod_eq_sum_gaussSum hω ne]
    simp only [w, co, e]
  have be : ∀ (Y : P ka K → G X (k + 1) → Om) δ, bx X D r Y v δ = wt X v (D.N v) (D.J v) (Y v) (io X (ConstantExtensionBaseChange.sc _ (CentralShiftAtPlace D r v)) * δ) := fun Y δ => by
    rw [bx, CentralShiftAtPlace]; split_ifs; exacts [rfl, by rw [inclusion_scalar_one, one_mul]]
  have bo : ∀ a x, x ≠ v → bx X D r (update W' v (w a)) x = bx X D r W' x := fun a x e => funext fun δ => by rw [bx, bx, update_of_ne e]
  choose Θ hΘ using fun a => exists_tn_of_local_functions hB hX (by omega) tn.1 tn.2.1 (Φx := bx X D r (update W' v (w a))) fun x hx => by
    by_cases e : x = v
    · subst e
      rw [funext (be _), update_self]
      exact isBiinvariantCompactSupport_wt_central_mul (fun δ p c q => by rw [wm a _ p _ (w1 a c q).1, (w1 a c q).2, mul_one]) (fun c q => ⟨(w1 a c q).1, fun δ p => by rw [wm a _ (w1 a c q).1 _ p, (w1 a c q).2, one_mul]⟩)
        (exists_lifted_weight_invariant H hD hx).choose_spec.2.2.2 (hB ka K X ℚ _ hX (by omega) x _ (tn.1 x)).2.2.2 _ (io_scalar_mul_comm _)
    · rw [bo a x e]; exact tn.2.2.1 x hx
  have N0 := pullbackLevel_nonneg_and_eq_zero_iff h hX hD hP
  choose d hd using fun u x => (hB ka K X ℚ (k + 1) hX (by omega) x (D.N x) (tn.1 x)).2.1 u
  refine isC0_Rop_kr_of_proUnipotentIwahori_equivariant sc h hE hX hP N0.1 (up V hV) ((hP v V hV).trans n2) co (fun a j => (Ψ.mulShift (a j)).compAddMonoidHom β) (fun a j e => ?_) hφ l (fun a p => (N0.2 _).2 (hl.2 a p).2)
    (Ψ := Θ) ⟨fun u hu => ?_, fun a => ?_⟩
  · refine AddChar.IsPrimitive.of_ne_one ne (a j).ne_zero (AddChar.ext _ _ fun y => ?_)
    obtain ⟨y, rfl⟩ := b1 y
    exact DFunLike.congr_fun e y
  · simp only [tn.2.2.2 u _ hu (hd u), fun a => (hΘ a).2.2.2 u _ hu (hd u)]
    split_ifs
    · simp only [← Finset.mul_prod_erase _ _ hv, be, update_self, wt, ← mul_assoc]
      rw [Finset.sum_congr rfl fun a _ => by rw [Finset.prod_congr rfl fun x e => congrFun (bo a x (Finset.mem_erase.1 e).1) _], ← Finset.sum_mul]
      congr 1
      split_ifs with e
      · simp only [ws _ e, Finset.sum_div, mul_div_assoc]
      · simp
    · simp
  obtain ⟨bi, fi, -⟩ := biinvariant_finiteSupport_of_isProductOfLocalFunctions h hB hX (by omega) hD hP (hΘ a)
  refine ⟨bi, ⟨_, fi⟩, fun u hu c hc => ?_⟩
  obtain ⟨y, hy⟩ := (hB ka K X ℚ (k + 1) hX (by omega) v 2 (by omega)).2.1 (Pi.mulSingle V c)
  have ci : ∀ {W} {p q : G X (k + 1)}, liesOverPlace₄ X v W → MemProUnipotentIwahori W π p → MemProUnipotentIwahori W π q → MemProUnipotentIwahori W π (p * q) := fun {W p q} e s t => by
    have cv : ∀ p : G X (k + 1), MemProUnipotentIwahori W π p ↔ p.val - 1 ∈ IwahoriRadical W id := fun p => forall₂_congr fun a b => by
      rw [← W.1.valuation_le_one_iff]
      split_ifs with hb
      · exact ⟨fun h => ⟨(h.trans_lt (up W e).1).le, fun _ => h.trans_lt (up W e).1⟩, fun h => (up W e).2 _ (h.2 hb)⟩
      · simp [hb]
    rw [cv] at s t ⊢
    rw [mul_sub_one_eq_add_add_mul]; exact add_mem (add_mem s t) (mul_mem s t)
  have y1 : ∀ W, liesOverPlace₄ X v W → MemProUnipotentIwahori W π y ∧ ∀ j, ResidueClassAtPlace W (AffineSimpleCoord π y j) = ResidueClassAtPlace W (AffineSimpleCoord π ((Pi.mulSingle V c : ExtendedMatrixFamily X _) W) j) := fun W e => by
    have s : Cong W 2 (y⁻¹ * (Pi.mulSingle V c : ExtendedMatrixFamily X _) W)⁻¹ := inv_mem (cong_iff_mem_localCongruenceSubgroup.1 (hy W e))
    have t : MemProUnipotentIwahori W π ((Pi.mulSingle V c : ExtendedMatrixFamily X _) W) := by
      by_cases z : W = V
      · subst z; simpa using hc
      · simpa [z] using mem_proIwahori_of_congruent_two (up W e) (HeckeRootBoundMain.cong_one W 2)
    have s' := mem_proIwahori_of_congruent_two (up W e) s
    exact ⟨by simpa using ci e t s', fun j => by simpa [residueClass_affineSimpleCoord_eq_zero (up W e) s, -_root_.mul_inv_rev, show ∀ p : G X (k + 1), p * (y⁻¹ * p)⁻¹ = y by simp] using residueClass_affineSimpleCoord_mul (up W e) t s' j⟩
  have y2 := jj.2 fun W e => (y1 W e).1
  have y3 : ∀ j, β (ResidueClassAtPlace V (AffineSimpleCoord π c j)) = ResidueClassAtPlace v (τ (AffineSimpleCoord π y j)) := fun j => by
    rw [← b2 _ fun W e => ⟨affineSimpleCoord_mem (y1 W e).1 j, fun z => by
      rw [(y1 W e).2, Pi.mulSingle_eq_of_ne z]; exact residueClass_affineSimpleCoord_eq_zero (up W e) (HeckeRootBoundMain.cong_one W 2) j⟩, (y1 V hV).2, Pi.mulSingle_eq_same]
  let Y : ExtendedMatrixFamily X (k + 1) := fun W => if b W = v then y else 1
  have kn : IsInPrincipalCongruenceLevel N' (Y⁻¹ * Pi.mulSingle V c) := fun W => by
    by_cases z : b W = v
    · simpa [Y, z, (hP v W ((hb _ _).2 z)).trans n2] using hy W ((hb _ _).2 z)
    · have : W ≠ V := fun e => z (e ▸ (hb _ _).1 hV)
      simpa [Y, z, this] using HeckeRootBoundMain.cong_one W _
  have ad := ad_mul (isAdelicFamily_of_mem_level kn) (isAdelicFamily_mulSingle_inv_mul hu V c)
  rw [← (bi _ _ (isAdelicFamily_mulSingle_inv_mul hu V c) kn).1]
  rw [mul_assoc, mul_inv_cancel_left] at ad ⊢
  rw [(hΘ a).2.2.2 u _ hu (hd u), (hΘ a).2.2.2 _ (update (d u) v (y⁻¹ * d u v)) ad fun x W e => ?_]
  · rw [mul_ite, mul_zero]
    refine if_congr (forall₂_congr fun x e => by rw [update_of_ne fun z : x = v => e (z ▸ hv)]) ?_ rfl
    rw [← Finset.mul_prod_erase _ _ hv, ← Finset.mul_prod_erase _ _ hv, ← mul_assoc, Finset.prod_congr rfl fun x e => by rw [update_of_ne (f := d u) (Finset.mem_erase.1 e).1]]
    congr 1
    rw [be, be, update_self, update_self, ← mul_assoc, io_scalar_mul_comm, mul_assoc, wt, wt, mul_ite, mul_zero]
    refine if_ctx_congr (Subgroup.mul_mem_cancel_left _ (inv_mem y2)) (fun e => ?_) fun _ => rfl
    have s : ∀ y : Fin (k + 1) → FunctionFieldLFunctionRoots.PlaceResidueField ka K v, Ψ (∑ i, y i) = ∏ i, Ψ (y i) := fun y => map_prod Ψ.toMonoidHom (fun i => Multiplicative.ofAdd (y i)) _
    have := wm a _ (inv_mem y2) _ y2
    rw [inv_mul_cancel, (w1 a 1 (one_mem _)).2] at this
    rw [wm a _ (inv_mem y2) _ e, eq_inv_of_mul_eq_one_left this.symm, mul_div_assoc]
    simp only [w, inv_inv, s, ← y3]
    rfl
  · have := hd u x W e
    obtain rfl := (hb _ _).1 e
    by_cases z : b W = v
    · simpa [Y, z, mul_assoc] using this
    · simpa [Y, z] using this
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
