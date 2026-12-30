import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.CharacterExtensionCore

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
theorem isClosed_wildInertia_inf_proPResidual {p : ℕ} [Fact p.Prime] (l1 : L1) (bu : BU) {G D : Subgroup (G0 p)} (h : IsOpen (D : Set (G0 p))) : IsClosed ((WildInertia₂ p ⊓ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p)).subgroupOf G : Set G) :=
  (((l1 p).2.2.2.2 (WildInertia₂ p) (by simp)).2.inter (bu p _ (D ⊓ RootsOfUnityFixer p p) ((D.isClosed_of_isOpen h).inter ((l1 p).2.2.2.2 _ (.inr ⟨p, rfl⟩)).2)).2.1).preimage continuous_subtype_val
theorem compatibleSystem_add_pow_eq {p : ℕ} [Fact p.Prime] {E S : Type} [Group E] [TopologicalSpace E] [Fintype S] {Γ : Subgroup E} {κ : S → ℕ → E → (Qb p)ˣ} (ba : Ba Γ κ) (a n m) {u} (h : u ∈ Γ) : κ a (n + m) u ^ p ^ m = κ a n u := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, (((ba _).1 a).2 u h).2.1, ih]
theorem compatibleSystem_pow_eq_one {p : ℕ} [Fact p.Prime] {E S : Type} [Group E] [TopologicalSpace E] [Fintype S] {Γ : Subgroup E} {κ : S → ℕ → E → (Qb p)ˣ} (ba : Ba Γ κ) (a n) {u} (h : u ∈ Γ) : κ a n u ^ p ^ n = 1 := by
  have := compatibleSystem_add_pow_eq ba a 0 n h
  rwa [zero_add, (((ba 0).1 a).2 u h).1] at this
theorem o3_of (l1 : L1) (l4 : L4) (bu : BU) (_ : TM) (o1 : O1) (o2 : O2) : O3 := by
  intro p hp G hG D hD hW E S _ _ _ _ Γ π κ c hΓ ba eq σ T f c' hσ hT hf
  subst hΓ
  obtain ⟨nN, kN, -⟩ := o2 p G hG D hD hW
  have cN := isClosed_wildInertia_inf_proPResidual (G := G) l1 bu (Subgroup.isOpen_mono hD hG)
  have hN : ∀ n ∈ (WildInertia₂ p ⊓ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p)).subgroupOf G, n.1 ∈ WildInertia₂ p ∧ n.1 ∈ CyclotomicCharacterKernel p := fun n h => ⟨h.1, kN h⟩
  generalize (WildInertia₂ p ⊓ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p)).subgroupOf G = N at *
  obtain ⟨nT, -, -, s1, H⟩ := o3_core l1 l4 bu o1 hG cN hN π c σ c' hσ T hT
  obtain ⟨n, t1, t2, hτ⟩ := H f hf
  generalize eτ : (fun r => f (r ^ p) ^ p) = τ at hτ
  have eτ : ∀ r, f (r ^ p) ^ p = τ r := congrFun eτ
  simp only [eτ] at t1 t2
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hG).isCompact
  have : CompactSpace (N.map π) := isCompact_iff_compactSpace.1 (cN.isCompact.image c)
  have fx : ∀ u, ∀ t ∈ N ⊓ π.ker, σ u • τ t = τ t := fun u t h => smul_eq_of_mem_cyclotomicCharacterKernel (hN _ (hσ u).1).2 (t2 t h)
  have D0 := o3_D0 π σ hσ
  let η : G → N.map π →* (Qb p)ˣ := fun g => MonoidHom.mk' (fun u => g⁻¹ • τ (o3_D π σ g u)) fun u v => by rw [o3_mul π σ hτ fx (D0 _ _) (D0 _ _), smul_mul']
  have hη : ∀ g u, η g u = g⁻¹ • τ (o3_D π σ g u) := fun _ _ => rfl
  have cη : IsLocallyConstant fun z : G × N.map π => η z.1 z.2 := isLocallyConstant_smul₂ (a := fun z : G × N.map π => (z.1⁻¹ : G).1) (by fun_prop) (o3_lc hτ (continuous_sectionDefect_uncurry π σ c c') fun z => D0 _ _)
  choose i hi ui using fun g => (ba n).2 (η g) (cη.comp_continuous (f := fun u => (g, u)) (by fun_prop)) fun u => by
    rw [hη, ← smul_pow', t2 _ (D0 _ _), smul_one]
  have add : ∀ g h, i (g * h) = i g + i h := fun g h => (ui (g * h) _ fun u => by
    have : η (g * h) u = η h u * h⁻¹ • η g (conjOnImage π h u) := by
      rw [hη, hη, hη, o3_D2, (hτ.2 _ (Subgroup.Normal.conj_mem inferInstance _ (D0 _ _) _)).1 _ (D0 _ _), (hτ.2 _ (D0 _ _)).2, mul_inv_rev, mul_smul, smul_mul', smul_mul', inv_smul_smul]
    rw [this, hi, hi, Finset.smul_prod', ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [smul_pow', show κ a n (conjOnImage π h u) = h • κ a n u from eq a n h u u.2, inv_smul_smul, ← pow_add, Pi.add_apply, ZMod.val_add, ← pow_eq_pow_mod _ (compatibleSystem_pow_eq_one ba a n u.2), add_comm]).symm
  have ci : IsLocallyConstant i := (IsLocallyConstant.iff_eventually_eq _).2 fun g => ((isLocallyConstant_of_uncurry_of_compactSpace (F := fun g u => η g u) cη).eventually_eq g).mono fun h e => ui g _ fun u => (congrFun e u).symm.trans (hi h u)
  refine ⟨n, fun a => MonoidHom.mk' (fun g => .ofAdd (i g a)) fun g h => by rw [add]; rfl, fun a => ⟨ci.comp fun x => Multiplicative.ofAdd (x a), fun g h => ?_⟩, fun g u v hu hv => ?_⟩
  · have : 0 = i g := ui g 0 fun u => by rw [hη, o3_in π σ hσ hτ fx h]; simp
    change Multiplicative.ofAdd (i g a) = 1
    rw [← this]; rfl
  obtain rfl : v = conjOnImage π g u := Subtype.ext hv
  let j := Subgroup.inclusion (f3_le p (N.map π))
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  let φ : CharacterKernelMod p (N.map π) →* (Qb p)ˣ := MonoidHom.mk' (fun w => f (o3_D π σ g (j w)) / ∏ a, (g • κ a (n + 2) w) ^ (i g a).val) fun w w' => by
    rw [map_mul, o3_mul π σ hf (fun u t h => smul_eq_of_mem_cyclotomicCharacterKernel (hN _ (hσ u).1).2 (t1 t h).1) ((s1 _ w.2).2 g) ((s1 _ w'.2).2 g), div_mul_div_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun a _ => by rw [Subgroup.coe_mul, (((ba _).1 a).2 w.1 (j w).2).2.2 w'.1 (j w').2, smul_mul', mul_pow]
  have cφ : IsLocallyConstant φ := (o3_lc hf ((continuous_sectionDefect_uncurry π σ c c').comp (f := fun w => (g, j w)) (by fun_prop)) fun w => (s1 _ w.2).2 g).div
    ((IsLocallyConstant.iff_eventually_eq _).2 fun w => (Filter.eventually_all.2 fun a => ((((ba (n + 2)).1 a).1.comp_continuous cj).eventually_eq w)).mono fun w' e =>
      Finset.prod_congr rfl fun a _ => congrArg (fun z => (g • z) ^ (i g a).val) (e a))
  refine div_eq_one.1 (character_eq_one_of_mem_characterKernelMod (pow_ne_zero 2 hp.out.ne_zero) φ cφ (fun w => ?_) ⟨u.1, f3_le _ _ hu⟩ hu)
  rw [MonoidHom.mk'_apply, div_pow, div_eq_one, ← (t1 _ ((s1 _ w.2).2 g)).2, inv_smul_eq_iff.1 ((hη _ _).symm.trans (hi g (j w))), Finset.smul_prod', ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun a _ => by rw [← pow_mul, mul_comm, pow_mul, ← smul_pow', compatibleSystem_add_pow_eq ba a n 2 (u := w.1) (j w).2, smul_pow']; rfl
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
