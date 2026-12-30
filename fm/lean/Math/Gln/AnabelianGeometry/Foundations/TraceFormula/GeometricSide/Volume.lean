import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Part04
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part05
noncomputable section
open Classical Polynomial Matrix MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {Om : Type} [Field Om]

def CentralizerVolume (Om : Type) [Field Om] {γ : GL (Fin k) K} (a : AlmostEverywhereUnitFamilies ka γ) : Om :=
  let U := (Subgroup.pi Set.univ fun x => TwistedCentralizerUnits (one ka K) x γ).subgroupOf (AlmostEverywhereUnitFamilies ka γ)
  let Γ := (Pi.constMonoidHom (P ka K) (TwistedCentralizer₂ (one ka K) γ)).range.subgroupOf (AlmostEverywhereUnitFamilies ka γ)
  ((U ⊔ Γ ⊔ Subgroup.zpowers a).index : Om) / (Nat.card ↥(U ⊓ Γ) : Om)

theorem key_sum_kernel_eq_volume_mul_orbital_prod [CharZero Om] (h0 : E0) (hB : ClosureApproximationDescent) (hN : TwistedClassNorms) (hV : OrbitVolumeFormula) (hR : RestrictedProductOrbitSum) (h1 : E1) (hO : OrbitalSumFiniteness) (gB : CentralizerIdeleProperty) (gC : LevelQuotientProductEquiv) (z : P ka K) {γ : GL (Fin k) K} {N N' T}
    {Φ : ExtendedMatrixFamily X k → Om} {Φx δ} (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hb' : IsPullbackDivisor X N N') (H : IsProductOfLocalFunctions X N T Φ Φx) (hP : IsEllipticNormPair X γ δ) : ∃ T₀, ∀ T', T ∪ T₀ ⊆ T' →
    ∀ (a : AlmostEverywhereUnitFamilies ka γ) (m : ℤ), IsDeg (fun x => (a.1 x).1 : Fam ka K k) m → 1 ≤ m →
    (∀ d, IsInvariantFiniteStabilizers ((TwistedCentralizer₂ X δ).map (Pi.constMonoidHom (P X.kb X.L) (G X k))) fun c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N' => TwistedKernelSummand Φ d c.out δ) ∧
    ∑ d ∈ Finset.Ico 0 m, gs ((TwistedCentralizer₂ X δ).map (Pi.constMonoidHom (P X.kb X.L) (G X k))) (fun c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N' => TwistedKernelSummand Φ d c.out δ) =
      CentralizerVolume Om a * ∏ x ∈ T', LocalOrbitalSum X x (N x) δ (if x ∈ T then Φx x else un X x) := by
  obtain ⟨o1, T₀, o2⟩ := hO ka K X Om k hX hk γ δ hP
  refine ⟨T₀, fun T' hT a m hm hm1 => ?_⟩
  obtain ⟨φ, hφ, φv, φU⟩ := exists_bijective_to_twistedCentralizer h0 hN hX hk hP
  obtain ⟨b, hb, -⟩ := exists_place_map_ov_iff_finite_fibers h0 hX
  obtain ⟨e, he⟩ := gC ka K X Om k hX hk N N' H.1 hb'
  obtain ⟨b1, b2, dg, b3, b4, b5⟩ := gB ka K X Om k hX hk γ (AlmostEverywhereUnitFamilies ka γ) hP.1 fun _ => Iff.rfl
  obtain rfl := isDeg_unique hX.2.1 (b3 a) hm
  have hL := hX.2.2.1
  let _ : ∀ x, MulAction (TwistedCentralizer₂ (one ka K) γ) (G X k ⧸ Kb X x (N x)) := fun x => MulAction.compHom _ φ
  let f : ∀ x, G X k ⧸ Kb X x (N x) → Om := fun x => lo X x (N x) δ (if x ∈ T then Φx x else un X x)
  have tr := fun x => orbit_eq_and_os_eq_of_hom φ hφ.2 (fun _ _ => rfl) _ _ (φU x) (f x)
  have f1 : ∀ x, HasFiniteOrbitSupport (TwistedCentralizerUnits X x δ) (f x) := fun x => o1 x _ _ (H.1 x) (by
    split_ifs with h
    exacts [H.2.2.1 x h, H.2.1 x h ▸ bi_un_zero x])
  have f2 : ∀ x ∉ T', (∀ c ∈ TwistedCentralizerUnits X x δ, c.1 ∈ Kb X x (N x)) ∧ f x = (orbit (TwistedCentralizer₂ X δ) ((1 : G X k) : G X k ⧸ Kb X x (N x))).indicator 1 := fun x hx => by
    have h : x ∉ T := fun h => hx (hT (Finset.mem_union_left _ h))
    simp only [f, if_neg h]
    rw [H.2.1 x h]
    exact o2 x fun h => hx (hT (Finset.mem_union_right _ h))
  let g : (∀ x, G X k ⧸ Kb X x (N x)) → ExtendedMatrixFamily X k := fun y V => (y (b V)).out
  have eg : ∀ y, e (g y) = y := fun y => funext fun x => by
    rw [← (y x).out_eq']
    refine ((he _).1 x _).2 fun V hV => ?_
    obtain rfl := (hb _ _).1 hV
    rw [inv_mul_cancel]; exact one_mem (LocalCongruenceSubgroup k V _)
  have gm : ∀ (c : P ka K → TwistedCentralizer₂ (one ka K) γ) y, ∃ h, IsInPrincipalCongruenceLevel N' h ∧ g (c • y) = (fun V => io X (c (b V)).1 : ExtendedMatrixFamily X k) * g y * h := fun c y => by
    refine ⟨_, fun V => ?_, (mul_inv_cancel_left _ _).symm⟩
    rw [hb' _ V ((hb _ _).2 rfl)]
    refine mem_kb_iff_cong.1 (QuotientGroup.eq.1 (?_ : ((io X (c (b V)).1 * (y (b V)).out : G X k) : G X k ⧸ Kb X (b V) (N (b V))) = (c (b V) • y (b V)).out)) V ((hb _ _).2 rfl)
    rw [QuotientGroup.out_eq', ← φv]
    conv_rhs => rw [← (y (b V)).out_eq']
    rfl
  let dX : (∀ x, G X k ⧸ Kb X x (N x)) → ℤ := fun y => epsilon (IsDeg (g y))
  have dx : ∀ y d, IsDeg (g y) d → dX y = d := fun y d h => isDeg_unique hL (epsilon_spec ⟨d, h⟩) h
  have ad : ∀ y, IsAdelicFamily (g y) ↔ {x | y x ≠ (1 : G X k)}.Finite := fun y => by rw [(he _).2, eg]
  obtain ⟨v1, v2⟩ := orbitSum_indicator_eq_index_div_card_mul_prod hV hR (fun c c' => hφ.1 (by rw [map_mul, map_mul, zc_mul_comm hN hX hP])) (fun x => TwistedCentralizerUnits (one ka K) x γ) (fun x => ((1 : G X k) : G X k ⧸ Kb X x (N x))) f T' _
    (fun x => (tr x).2.2 (f1 x)) (fun x hx => ⟨fun c hc => (QuotientGroup.eq.2 (by simpa using (f2 x hx).1 _ ((φU x c).2 hc)) : (((φ c).1 * 1 : G X k) : G X k ⧸ Kb X x (N x)) = (1 : G X k)),
      (tr x).1 _ ▸ (f2 x hx).2⟩) (fun _ => Iff.rfl) _ rfl _ _ rfl dg dX a (fun c y hy => by
        obtain ⟨d, hd⟩ := exists_isDeg hL ((ad y).2 (Set.mem_of_indicator_ne_zero hy :))
        obtain ⟨h, hh, e2⟩ := gm c.1 y
        refine dx (c.1 • y) _ ?_
        rw [e2, dx y d hd, add_comm, ← add_zero (_ + d)]
        exact isDeg_mul (isDeg_mul (isDeg_baseChange_family h0 h1 hX (fun V => (hb _ _).2 rfl) (b3 c)) hd) (ad_and_isDeg_zero_of_kn hh).2)
    hm1 b4 b2 (b5 a fun h => by simp [h] at hm1)
  have Fo : ∀ d (u : ExtendedMatrixFamily X k) (c : TwistedCentralizer₂ X δ), TwistedKernelSummand Φ d (QuotientGroup.mk (cst c.1 * u) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N').out δ = TwistedKernelSummand Φ d u δ := fun d u c => by
    obtain ⟨h, e2⟩ := QuotientGroup.mk_out_eq_mul (LevelSubgroup₇ X k N') (cst c.1 * u)
    rw [e2, ← twistedKernelSummand_invariant h0 hB hX hk hb' H (mem_jn_iff_kn.1 h.2) d c.1 u δ, mul_eq_mul_twist_of_mem_twistedCentralizer c.2, mul_inv_cancel_right]
  have cmp : ∀ d, (fun c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N' => TwistedKernelSummand Φ d c.out δ) ∘ (fun y => (g y : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N')) =
      {y | dX y = d}.indicator ({y : ∀ x, G X k ⧸ Kb X x (N x) | {x | y x ≠ (1 : G X k)}.Finite}.indicator fun y => ∏ᶠ x, f x (y x)) ∘ id := fun d => funext fun y => by
    refine ((congrArg (fun u : ExtendedMatrixFamily X k => TwistedKernelSummand Φ d (u : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N').out δ) (one_mul _).symm).trans (Fo d (g y) 1)).trans ?_
    rw [Set.indicator_indicator, Function.comp_id, Set.indicator_apply]
    refine if_ctx_congr ⟨fun h => ⟨dx _ _ h.2, (ad y).1 h.1⟩, fun h => ⟨(ad y).2 h.2, ?_⟩⟩ (fun h => ?_) fun _ => rfl
    · obtain ⟨d', hd⟩ := exists_isDeg hL ((ad y).2 h.2)
      exact (dx y d' hd).symm.trans h.1 ▸ hd
    · refine product_twistedConj_eq_finprod_local h0 hX hb H δ (fun x => (y x).out) ((ad y).2 h.2) ((T'.finite_toSet.union h.2).subset fun x hx => by_contra fun e2 => hx ?_)
      obtain ⟨e3, e4⟩ := not_or.1 e2
      show f x (y x) = 1
      rw [(f2 x e3).2, not_not.1 e4, Set.indicator_of_mem (mem_orbit_self _)]; rfl
  have t1 := fun d => orbital_sum_transfer (((Pi.constMonoidHom (P ka K) (TwistedCentralizer₂ (one ka K) γ)).codRestrict (AlmostEverywhereUnitFamilies ka γ) fun c => b1 ⟨c, rfl⟩).codRestrict
    ((Pi.constMonoidHom (P ka K) (TwistedCentralizer₂ (one ka K) γ)).range.subgroupOf (AlmostEverywhereUnitFamilies ka γ)) fun c => ⟨c, rfl⟩) (fun _ _ h => congrArg (fun c => c.1.1 z) h)
    id Function.injective_id (fun _ _ => rfl) (fun ⟨_, c, h⟩ _ _ _ => ⟨c, Subtype.ext (Subtype.ext h)⟩) _ (v1 d).1.1 fun y _ => ⟨1, y, (one_smul _ _).symm⟩
  have t2 := fun d => orbital_sum_transfer (((Pi.constMonoidHom (P X.kb X.L) (G X k)).subgroupMap (TwistedCentralizer₂ X δ)).comp φ)
    (fun a b h => hφ.1 (Subtype.ext (constMonoidHom_injective hX (congrArg Subtype.val h)))) (fun y => (g y : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N')) (fun y y' h => by rw [← eg y, ← eg y']; exact congrArg e h)
    (fun c y => by
      obtain ⟨h, hh, e2⟩ := gm (fun _ => c) y
      rw [show g (c • y) = _ from e2, QuotientGroup.mk_mul_of_mem _ (mem_jn_iff_kn.2 hh), ← φv]; rfl)
    (fun c _ _ _ => (MonoidHom.subgroupMap_surjective _ _).comp hφ.2 c) (fun c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N' => TwistedKernelSummand Φ d c.out δ) (by
      rintro ⟨_, c, hc, rfl⟩ y
      conv_lhs => rw [← y.out_eq']
      exact Fo d _ ⟨c, hc⟩) fun y _ => ⟨1, e y, (e.injective (eg _)).symm.trans (one_smul _ _).symm⟩
  refine ⟨fun d => (t2 d).2.1 (cmp d ▸ (t1 d).2.2 (v1 d)), (Finset.sum_congr rfl fun d _ => ?_).trans (v2.trans ?_)⟩
  · rw [← (t2 d).1, cmp, (t1 d).1]
  · exact congrArg _ (Finset.prod_congr rfl fun x _ => (tr x).2.1)

theorem classSumVolumeFactorization_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → OrbitVolumeFormula → RestrictedProductOrbitSum → E1 → OrbitalSumFiniteness → ClassSumOverCentralizer → CentralizerIdeleProperty → LevelQuotientProductEquiv → ClassSumVolumeFactorization := by
  intro h0 hB hN hV hR h1 hO gA gB gC ka K _ _ _ Om _ _ k M z γ
  choose a ha using exists_centralizer_family_isDeg γ z
  refine ⟨if M = 0 then 0 else CentralizerVolume Om (a M), fun X N N' T Φ Φx δ hX hb H hP => ?_⟩
  have hk := one_le_of_irreducible_charpoly hP.1
  have := finite_constantField_of_extension hX
  have hz := ((FunctionFieldLFunctionRoots.base_holds ka K hX.2.1).2.2.2.2.2.2.1 z).1
  obtain ⟨T₀, h⟩ := key_sum_kernel_eq_volume_mul_orbital_prod h0 hB hN hV hR h1 hO gB gC z hX hk hb H hP
  have pos : ∀ M, M ≠ 0 → (1 : ℤ) ≤ (k * M * z.deg : ℕ) := fun M hM => by exact_mod_cast Nat.mul_pos (Nat.mul_pos hk (Nat.pos_of_ne_zero hM)) hz
  have hA := fun d => gA ka K X Om k hX hk N N' T Φ Φx δ d hb H ((h _ le_rfl _ _ (ha 1 hX.2.1) (pos 1 one_ne_zero)).1 d)
  refine ⟨fun d => (hA d).1, T₀, fun T' hT => ?_⟩
  by_cases hM : M = 0
  · simp [hM]
  rw [if_neg hM, ← (h T' hT _ _ (ha M hX.2.1) (pos M hM)).2]
  exact Finset.sum_nbij' Nat.cast Int.toNat (fun i hi => by simp only [Finset.mem_range, Finset.mem_Ico] at *; omega)
    (fun i hi => by simp only [Finset.mem_range, Finset.mem_Ico] at *; omega) (fun _ _ => rfl)
    (fun i hi => Int.toNat_of_nonneg (Finset.mem_Ico.1 hi).1) fun i _ => (hA i).2
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
