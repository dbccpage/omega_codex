import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.NormObstruction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.Averaging

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {Γ : Subgroup E}
theorem exists_character_prime_pow_root [Pf E] (bu : BU) (c : IsClosed (Γ : Set E)) (o : ProPResidual₃ p Γ = ⊥) (pj : ProjectiveWithCharacterBasis Γ p) (ψ : Γ →* (Qb p)ˣ) (l : IsLocallyConstant ψ) (n m : ℕ) (t : ψ ^ p ^ n = 1) :
    ∃ χ : Γ →* (Qb p)ˣ, IsLocallyConstant χ ∧ χ ^ p ^ m = ψ := by
  have : NeZero (p ^ (m + n)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let A := rootsOfUnity (p ^ (m + n)) (Qb p)
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : IsTopologicalGroup A := {}
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 c.isCompact
  let M : Subgroup (Γ × A) := (ψ.comp (.fst _ _)).eqLocus ((A.subtype ^ p ^ m).comp (.snd _ _))
  have l2 : IsLocallyConstant (Prod.snd : Γ × A → A) := (IsLocallyConstant.iff_continuous _).2 continuous_snd
  have : CompactSpace M := isCompact_iff_compactSpace.1 (isOpen_compl_iff.1 (((l.comp_continuous continuous_fst).prodMk l2) {z | z.1 = z.2.1 ^ p ^ m}ᶜ)).isCompact
  let r : M →* E := Γ.subtype.comp ((MonoidHom.fst _ _).comp M.subtype)
  have cr : Continuous r := show Continuous fun x : M => x.1.1.1 by fun_prop
  have rr : r.range = Γ := le_antisymm (by rintro _ ⟨x, rfl⟩; exact x.1.1.2) fun u h => by
    obtain ⟨z, e⟩ := exists_units_pow_eq (p ^ m) (pow_ne_zero _ hp.out.ne_zero) (ψ ⟨u, h⟩)
    exact ⟨⟨(⟨u, h⟩, ⟨z, by rw [mem_rootsOfUnity, pow_add, pow_mul, e]; exact DFunLike.congr_fun t _⟩), e.symm⟩, rfl⟩
  obtain ⟨σ, a, b⟩ := pj M r (eq_bot_iff.2 fun x h => by
    have h1 := Subgroup.mem_map_of_mem r h
    rw [((bu p M ⊤ isClosed_univ).2.2.2.2.2.2 _ r cr).1, ← MonoidHom.range_eq_map, rr, o] at h1
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (o2_kill isCompact_univ ((MonoidHom.snd _ _).comp (M.subtype.comp (⊤ : Subgroup M).subtype))
      (l2.comp_continuous (f := fun x : (⊤ : Subgroup M) => x.1.1) (by fun_prop)) (fun x => ⟨m + n, Subtype.ext x.1.1.2.2⟩) ⟨x, trivial⟩ h))) cr rr
  refine ⟨A.subtype.comp ((MonoidHom.snd _ _).comp (M.subtype.comp σ)), (l2.comp_continuous (continuous_subtype_val.comp a)).comp Subtype.val, MonoidHom.ext fun u => ?_⟩
  exact (σ u).2.symm.trans (congrArg ψ (Subtype.ext (b u)))
theorem invariant_character_eq_one_of_pow_eq_one {R : Γ → Γ → Prop} (h : ∀ f : Γ →* Multiplicative (ZMod p), IsLocallyConstant f → (∀ u v, R u v → f v = f u) → f = 1) (n : ℕ) :
    ∀ χ : Γ →* (Qb p)ˣ, IsLocallyConstant χ → (∀ u v, R u v → χ v = χ u) → χ ^ p ^ n = 1 → χ = 1 := by
  induction n with
  | zero => exact fun χ _ _ e => by simpa using e
  | succ n ih =>
    intro χ l i e
    have e := DFunLike.congr_fun (ih (χ ^ p) (l.comp (· ^ p)) (fun u v r => congrArg (· ^ p) (i u v r)) (by rw [← pow_mul, ← pow_succ', e]))
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
    let j : Multiplicative (ZMod p) ≃* rootsOfUnity p (Qb p) := mulEquivOfCyclicCardEq (by rw [hζ.card_rootsOfUnity]; simp)
    let g : Γ →* rootsOfUnity p (Qb p) := χ.codRestrict _ e
    have cg : IsLocallyConstant g := IsLocallyConstant.desc _ Subtype.val l Subtype.val_injective
    have := h (j.symm.toMonoidHom.comp g) (cg.comp j.symm) fun u v r => congrArg j.symm (Subtype.ext (i u v r))
    exact MonoidHom.ext fun u => congrArg Subtype.val ((map_eq_one_iff j.symm j.symm.injective).1 (DFunLike.congr_fun this u))
theorem unobstructedLifting_of (l1 : L1) (l4 : L4) (bu : BU) (tm : TM) (o1 : O1) (_ : OpenSubgroupGeneration) (_ : PrimeToPCocycles) (lf : LF) : UnobstructedLifting := by
  intro p hp G hG E _ _ _ W Γ π π' hW c c₁ hΓ gf pj inv h1
  subst hΓ
  have oU : IsOpen ((G ⊓ RootsOfUnityFixer p p : Subgroup _) : Set (G0 p)) := hG.inter (isOpen_rootsOfUnityFixer p hp.out.ne_zero)
  have cU := Subgroup.isClosed_of_isOpen _ oU
  obtain ⟨-, cO, nO, -⟩ := bu p _ _ cU
  have nM := ((l1 p).2.2.2.2 _ (.inr ⟨p, rfl⟩)).1
  obtain ⟨nI, cI⟩ := (l1 p).2.2.2.2 (WildInertia₂ p) (by simp)
  have nW : W.Normal := hW ▸ ⟨fun x h g => (Subgroup.mem_normalizer_iff.1 (nO (Subgroup.inf_normalizer_le_normalizer_inf ⟨Subgroup.le_normalizer g.2, by simp [Subgroup.normalizer_eq_top]⟩)) _).1 h⟩
  have kW : ∀ w ∈ W, w.1 ∈ CyclotomicCharacterKernel p := fun w h => proPResidual_le_cyclotomicCharacterKernel bu cU inf_le_right (hW ▸ h :)
  have cN : IsClosed ((W ⊓ (WildInertia₂ p).subgroupOf G : Subgroup G) : Set G) := hW ▸ (cO.inter cI).preimage continuous_subtype_val
  have hN : ∀ n ∈ W ⊓ (WildInertia₂ p).subgroupOf G, n.1 ∈ WildInertia₂ p ∧ n.1 ∈ CyclotomicCharacterKernel p := fun n h => ⟨h.2, kW n h.1⟩
  have mN : ∀ n ∈ W, n.1 ∈ WildInertia₂ p → n ∈ W ⊓ (WildInertia₂ p).subgroupOf G := fun n a b => ⟨a, b⟩
  have nN : (W ⊓ (WildInertia₂ p).subgroupOf G).Normal := inferInstance
  generalize W ⊓ (WildInertia₂ p).subgroupOf G = N at *
  obtain ⟨σ, c', hσ⟩ := exists_continuous_section_of_projective l1 l4 bu hG cN (fun n h => (hN n h).1) π c pj
  let d : G → N.map π := fun g => ⟨_, f3_le _ _ (f3_le _ _ (h1 g))⟩
  refine (exists_aut_of_defect_coboundary l1 l4 bu lf hG cN hN π π' c c₁ σ c' hσ _ rfl d (fun g => ⟨rfl, f3_le _ _ (h1 g)⟩) fun f hf => ?_).imp fun β h g => (h g).1
  obtain ⟨nT, -, -, s1, H⟩ := o3_core l1 l4 bu o1 hG cN hN π c σ c' hσ _ rfl
  obtain ⟨n, t1, t2, hτ⟩ := H f hf
  generalize eτ : (fun r => f (r ^ p) ^ p) = τ at hτ
  have eτ : ∀ r, f (r ^ p) ^ p = τ r := congrFun eτ
  simp only [eτ] at t1 t2
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hG).isCompact
  have kΓ := cN.isCompact.image c
  have : CompactSpace (N.map π) := isCompact_iff_compactSpace.1 kΓ
  have : CompactSpace (ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p)) := isCompact_iff_compactSpace.1 cO.isCompact
  have fx : ∀ u, ∀ t ∈ N ⊓ π.ker, σ u • τ t = τ t := fun u t h => smul_eq_of_mem_cyclotomicCharacterKernel (hN _ (hσ u).1).2 (t2 t h)
  have D0 := o3_D0 π σ hσ
  let η : G → N.map π →* (Qb p)ˣ := fun g => MonoidHom.mk' (fun u => g⁻¹ • τ (o3_D π σ g u)) fun u v => by rw [o3_mul π σ hτ fx (D0 _ _) (D0 _ _), smul_mul']
  have hη : ∀ g u, η g u = g⁻¹ • τ (o3_D π σ g u) := fun _ _ => rfl
  have cη : IsLocallyConstant fun z : G × N.map π => η z.1 z.2 := isLocallyConstant_smul₂ (a := fun z : G × N.map π => (z.1⁻¹ : G).1) (by fun_prop) (o3_lc hτ (continuous_sectionDefect_uncurry π σ c c') fun z => D0 _ _)
  let ac : G → (N.map π →* (Qb p)ˣ) →* (N.map π →* (Qb p)ˣ) := fun g => MonoidHom.mk' (fun χ => (MulDistribMulAction.toMonoidHom _ g⁻¹).comp (χ.comp (conjOnImage π g))) fun a b => MonoidHom.ext fun u => smul_mul' _ _ _
  have hac : ∀ g χ u, ac g χ u = g⁻¹ • χ (conjOnImage π g u) := fun _ _ _ => rfl
  have ccj : ∀ g, Continuous (conjOnImage (N := N) π g) := fun g => Continuous.subtype_mk (by fun_prop) _
  have co : ∀ g h, η (g * h) = η h * ac h (η g) := fun g h => MonoidHom.ext fun u => by
    rw [MonoidHom.mul_apply, hac, hη, hη, hη, o3_D2, (hτ.2 _ (Subgroup.Normal.conj_mem inferInstance _ (D0 _ _) _)).1 _ (D0 _ _), (hτ.2 _ (D0 _ _)).2, mul_inv_rev, mul_smul, smul_mul', smul_mul', inv_smul_smul]
  have tη : ∀ g, η g ^ p ^ n = 1 := fun g => MonoidHom.ext fun u => by rw [MonoidHom.pow_apply, hη, ← smul_pow', t2 _ (D0 _ _), smul_one]; rfl
  have lη : ∀ g, IsLocallyConstant (η g) := fun g => cη.comp_continuous (f := fun u => (g, u)) (by fun_prop)
  let j := Subgroup.inclusion ((o2_le (p := p) (G ⊓ RootsOfUnityFixer p p)).trans inf_le_left)
  obtain ⟨ψ, m, hψ⟩ := o2_avg ((WildInertia₂ p).subgroupOf (ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p))) (fun C _ => o2_idx tm oU le_rfl cO C) (ac ∘ j) (η ∘ j)
    ((IsLocallyConstant.desc η DFunLike.coe (isLocallyConstant_of_uncurry_of_compactSpace (F := fun g u => η g u) cη) DFunLike.coe_injective).comp_continuous (continuous_subtype_val.subtype_mk _)) (fun g h => co (j g) (j h))
    (fun g h => MonoidHom.ext fun u => by rw [Function.comp, hη, o3_in π σ hσ hτ fx (mN (j g) (hW ▸ g.2) h), smul_one]; rfl) n fun g => tη _
  obtain ⟨lψ, tψ⟩ : IsLocallyConstant ψ ∧ ψ ^ p ^ n = 1 := Subgroup.closure_induction (k := Set.range (η ∘ j)) (p := fun (ψ : N.map π →* (Qb p)ˣ) _ => IsLocallyConstant ψ ∧ ψ ^ p ^ n = 1) (by rintro _ ⟨g, rfl⟩; exact ⟨lη _, tη _⟩) ⟨.const 1, one_pow _⟩
    (fun a b _ _ u v => ⟨u.1.mul v.1, by rw [mul_pow, u.2, v.2, mul_one]⟩) (fun a _ u => ⟨u.1.inv, by rw [inv_pow, u.2, inv_one]⟩) m
  have co' : ∀ g h, η (g * h) * ac (g * h) ψ = η h * ac h (η g * ac g ψ) := fun g h => by
    rw [co, map_mul, mul_assoc]; congr 2
    exact MonoidHom.ext fun u => by rw [hac, hac, hac, mul_inv_rev, mul_smul]; congr 3; exact Subtype.ext (by simp [conjOnImage, mul_assoc])
  have hψ : ∀ w ∈ W, η w * ac w ψ = ψ := fun w h => hψ ⟨w.1, (hW ▸ h :)⟩
  have all : ∀ g, η g * ac g ψ = ψ := fun g => by
    have t : (η g * ac g ψ / ψ) ^ p ^ n = 1 := by rw [div_pow, mul_pow, ← map_pow, tψ, tη]; simp
    refine div_eq_one.1 (invariant_character_eq_one_of_pow_eq_one (R := fun u v : N.map π => ∃ w ∈ W, v.1 = π w * u * (π w)⁻¹) (fun f l h => inv f l fun w m u v e => h u v ⟨w, m, e⟩) n _
      (((lη g).mul ((lψ.comp_continuous (ccj g)).comp (g⁻¹ • ·))).div lψ) ?_ t)
    rintro u v ⟨w, m, e⟩
    obtain rfl : v = conjOnImage π w u := Subtype.ext e
    have : ac w (η g * ac g ψ / ψ) = η g * ac g ψ / ψ := by
      have a := co' (g * w * g⁻¹) g
      rw [inv_mul_cancel_right, co', hψ _ (nW.conj_mem w m g)] at a
      rw [map_div, ← mul_div_mul_left_eq_div _ _ (η w), a, hψ w m]
    exact (smul_eq_of_mem_cyclotomicCharacterKernel (kW _ (W.inv_mem m)) (DFunLike.congr_fun t _)).symm.trans (DFunLike.congr_fun this u)
  obtain ⟨χ, lχ, hχ⟩ := exists_character_prime_pow_root bu kΓ.isClosed gf.1 pj ψ lψ n 2 tψ
  refine ⟨fun g => (χ (d g))⁻¹, (lχ.comp_continuous (Continuous.subtype_mk (by fun_prop) _)).inv, fun g y => ?_⟩
  let i := Subgroup.inclusion (f3_le p (N.map π))
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  let φ : CharacterKernelMod p (N.map π) →* (Qb p)ˣ := MonoidHom.mk' (fun w => g⁻¹ • f (o3_D π σ g (i w))) (fun w w' => by
    rw [map_mul, o3_mul π σ hf (fun u t h => smul_eq_of_mem_cyclotomicCharacterKernel (hN _ (hσ u).1).2 (t1 t h).1) ((s1 _ w.2).2 g) ((s1 _ w'.2).2 g), smul_mul']) * (ac g χ / χ).comp i
  have cφ : IsLocallyConstant φ := ((o3_lc hf ((continuous_sectionDefect_uncurry π σ c c').comp (f := fun w => (g, i w)) (by fun_prop)) fun w => (s1 _ w.2).2 g).comp (g⁻¹ • ·)).mul
    ((((lχ.comp_continuous (ccj g)).comp (g⁻¹ • ·)).div lχ).comp_continuous ci)
  have : g⁻¹ • f (o3_D π σ g (d y)) * (g⁻¹ • χ (conjOnImage π g (d y)) / χ (d y)) = 1 := character_eq_one_of_mem_characterKernelMod (pow_ne_zero 2 hp.out.ne_zero) φ cφ (fun w => by
    rw [MonoidHom.mul_apply, mul_pow, MonoidHom.mk'_apply, ← smul_pow', ← (t1 _ ((s1 _ w.2).2 g)).2, MonoidHom.comp_apply, ← MonoidHom.pow_apply, div_pow, ← map_pow, hχ, ← hη, ← MonoidHom.mul_apply, ← mul_div_assoc, all, div_self']
    rfl) ⟨_, f3_le _ _ (h1 y)⟩ (h1 y)
  rw [← mul_div_assoc, div_eq_one, ← smul_mul', inv_smul_eq_iff] at this
  have e : d (g * y) = d g * conjOnImage π g (d y) := Subtype.ext (by simp [d, conjOnImage, mul_assoc])
  simp only [e, map_mul, smul_inv', ← this, mul_inv]
  rw [mul_assoc, inv_mul_cancel_comm]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
