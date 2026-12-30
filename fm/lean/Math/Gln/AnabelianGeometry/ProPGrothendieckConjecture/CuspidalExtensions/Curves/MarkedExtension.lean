import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.GenericPoint

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)

theorem GE_of : PlaceValuationRingLemma → TwoSurfaceGroupsLemma → HyperbolicSurfaceCuspLemma → GenericPointCusp := by
  classical
  intro _ hE hCU p _ g n B F E _ _ _ _ _ _ _ _ _ χ M C i S b ε π C' κ b₁ b₂ b₀ β η O hn ⟨ic, hg, hχ, hε, hπ, hb, hi⟩
    ⟨c1, c2, c0, s0, gg, k1, k2, k3, k4, hη, hO, dg, i1, i2, nu, tr⟩
  replace hi : ∀ δ, i (geometricGaloisInclusion₃ C δ) = M.j (π δ) := hi
  replace k2 : ∀ δ, b₂ (geometricGaloisInclusion₃ C' δ) = geometricGaloisInclusion₃ C (b₀ δ) := k2
  have st : ∀ γ V V', carriesPlace₅ γ V V' → V ∈ S → V' ∈ S := fun γ V V' h hV => by
    by_contra hV'
    obtain ⟨a, rfl⟩ := (hb.2.1 _).1 hV
    obtain ⟨ν, ⟨O', h1⟩, h2⟩ := hb.2.2 a
    obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion γ
    obtain ⟨O'', h3⟩ := exists_inertia_conj_of_carriesPlace h1.1 h (hc ν)
    have h4 := hi (c ν)
    rw [(hπ.2.2 _).2 fun N _ _ _ hU => hU _ _ _ hV' h3, hc, map_mul, map_mul, map_inv, hi, map_one, conj_eq_one_iff, map_eq_one_iff _ M.inj] at h4
    rw [h4, isConj_one_right] at h2
    exact one_ne_zero (α := ℤ_[p]) (((hCU p g n F M.S hn).2.2 a).1 (a₁ := ofAdd 1) (a₂ := 1) (h2.trans (map_one _).symm))
  let b' : Fin (n + 1) → Place C'.k C'.M := Fin.snoc (α := fun _ => _) (β ∘ b) η
  have e1 : ∀ a, b' (Fin.castSucc a) = β (b a) := fun a => Fin.snoc_castSucc ..
  have e2 : b' (Fin.last n) = η := Fin.snoc_last ..
  have bi : Function.Injective b' := Fin.snoc_injective_of_injective (β.injective.comp hb.1) fun ⟨a, h⟩ => hη ⟨_, h⟩
  let S' := Finset.univ.image b'
  have mS : ∀ V, V ∈ S' ↔ ∃ a, b' a = V := fun V => by simp [S']
  have mβ : ∀ V ∈ S, β V ∈ S' := fun V hV => by
    obtain ⟨a, rfl⟩ := (hb.2.1 _).1 hV
    exact (mS _).2 ⟨_, e1 a⟩
  have tη : ∀ γ : C'.G, carriesPlace₅ γ η η := fun γ z z' e => by
    obtain ⟨γ0, h1, -, h2⟩ := dg (b₁ γ)
    obtain ⟨δ, hδ⟩ := (k1 (γ0⁻¹ * γ)).1 (by simp [h1])
    rw [← hO]
    show _ ∈ O ↔ _ ∈ O
    rw [← e, ← mul_inv_cancel_left γ0 γ, ← hδ, h2]
    exact Iff.of_eq (congrArg (γ0 · ∈ O) (δ.commutes z).symm)
  have st' : ∀ γ V V', carriesPlace₅ γ V V' → V ∈ S' → V' ∈ S' := fun γ V V' h hV => by
    obtain ⟨a, rfl⟩ := (mS _).1 hV
    induction a using Fin.lastCases with
    | last => rw [e2] at h hV; exact puncturedCurve_Tr_unique (tη γ) h ▸ hV
    | cast a =>
      rw [e1] at h
      obtain ⟨W, hW⟩ := exists_carriesPlace₂ (b₂ γ) (b a)
      exact puncturedCurve_Tr_unique (tr γ _ _ hW) h ▸ mβ _ (st _ _ _ hW ((hb.2.1 _).2 ⟨a, rfl⟩))
  obtain ⟨-, ⟨P, _, _, _, _, _, _, π', hπ'⟩, gx⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C'.k C'.M C'.Ω S'
  have : Pf P := {}
  replace gx := (gx P π' hπ').2
  obtain ⟨φ0, f1, f2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π' (π.comp b₀) hπ'.1 hπ'.2.1 (hπ.1.comp c0) fun δ hδ => by
    refine (hπ.2.2 _).2 fun N hN hNo hi hU => ?_
    refine (hπ'.2.2 _).1 hδ (N.comap b₀) (hN.comap _) (hNo.preimage c0)
      (by rwa [Subgroup.index_comap_of_surjective _ s0]) fun V O δ hV hδ => ?_
    by_cases h : V ∈ Set.range β
    · obtain ⟨V, rfl⟩ := h
      obtain ⟨O', h⟩ := i2 _ _ _ hδ
      exact hU V O' _ (fun h => hV (mβ _ h)) h
    · rw [Subgroup.mem_comap, i1 _ _ _ h hδ]; exact N.one_mem
  let φ : P →ₜ* F := ⟨φ0, f1⟩
  replace f2 : ∀ δ, φ (π' δ) = π (b₀ δ) := f2
  have φs : Function.Surjective φ := hπ.2.1.forall.2 (s0.forall.2 fun δ => ⟨_, f2 δ⟩)
  have sys : ∀ ε', Eps p ε' → ∃ T : ProPSurfaceGroup p g (n + 1) P, (IsCuspGeneratorFamily p ε' S' π' b' fun a => T.c a (ofAdd 1)) ∧
      (∃ ν, NuO p ε' η O ν ∧ T.c (Fin.last n) (ofAdd 1) = π' ν) ∧ φ (T.c (Fin.last n) (ofAdd 1)) = 1 ∧
      (φ.toMonoidHom.ker : Set P) = closure (Subgroup.normalClosure {T.c (Fin.last n) (ofAdd 1)} : Set P) := fun ε' h => by
    have : ∀ a, ∃ ν, AbsoluteGrothendieck.CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε' (b' a) ν ∧ (a = Fin.last n → NuO p ε' η O ν) := fun a => by
      induction a using Fin.lastCases with
      | last =>
        obtain ⟨ν, hν⟩ := gx ε' h η O hO
        exact ⟨ν, ⟨O, e2 ▸ hν⟩, fun _ => hν⟩
      | cast a =>
        obtain ⟨O', h'⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C'.k C'.M C'.Ω ε' (b' a.castSucc) h).1
        obtain ⟨ν, hν⟩ := gx ε' h _ O' h'
        exact ⟨ν, ⟨O', hν⟩, fun e => absurd e (Fin.castSucc_ne_last a)⟩
    choose ν n1 n2 using this
    obtain ⟨g', T, t1, t2, t3⟩ := exists_system_cusps_isConj_and_eq (x := fun a => π' (ν a)) h hπ' ⟨bi, mS, fun a => ⟨_, n1 a, .refl _⟩⟩ (Fin.last n)
    have t4 : φ (T.c (Fin.last n) (ofAdd 1)) = 1 := by rw [t3, f2, i1 _ _ _ hη (n2 _ rfl).1, map_one]
    obtain ⟨rfl, t5⟩ := hopf_genus_eq_and_ker_eq_closure_last_cusp T M.S φ φs (by rwa [gg, hg] at t1) t4
    exact ⟨T, ⟨bi, mS, fun a => ⟨_, n1 a, t2 a⟩⟩, ⟨_, n2 _ rfl, t3⟩, t4, t5⟩
  have hκ0 : ∀ {ε}, Eps p ε → Eps p (κ ∘ ε) := fun hε e => ⟨(hε e).1.map_of_injective κ.injective, (map_pow κ _ _).symm.trans (congrArg κ (hε e).2)⟩
  have hκ := hκ0 hε
  obtain ⟨ε₀, T, ⟨hε₀, en⟩, t1, ⟨ν, hν, t2⟩, t3, old, ori⟩ : ∃ (ε₀ : ℕ → C.k) (T : ProPSurfaceGroup p g (n + 1) P), (Eps p ε₀ ∧ (0 < n → ε₀ = ε)) ∧ (IsCuspGeneratorFamily p (κ ∘ ε₀) S' π' b' fun a => T.c a (ofAdd 1)) ∧
      (∃ ν, NuO p (κ ∘ ε₀) η O ν ∧ T.c (Fin.last n) (ofAdd 1) = π' ν) ∧
      (φ.toMonoidHom.ker : Set P) = closure (Subgroup.normalClosure {T.c (Fin.last n) (ofAdd 1)} : Set P) ∧
      (∀ a, IsConj (M.S.c a (ofAdd 1)) (φ (T.c a.castSucc (ofAdd 1)))) ∧
      ∀ l m : F →ₜ* Multiplicative ℤ_[p], (∀ i t, l (M.S.c i t) = 1) → (∀ i t, m (M.S.c i t) = 1) → T.om (l ∘ φ) (m ∘ φ) = M.S.om l m := by
    obtain ⟨T, t1, ⟨ν, hν, t2⟩, t3, t4⟩ := sys _ hκ
    have old : ∀ a, IsConj (M.S.c a (ofAdd 1)) (φ (T.c a.castSucc (ofAdd 1))) := fun a => by
      obtain ⟨μ, h1, h2⟩ := t1.2.2 a.castSucc
      obtain ⟨μ', h3, h4⟩ := hb.2.2 a
      have := isConj_cyclotomic_map_conj_inertia_generator (γ := 1) (δ := b₀ μ) M.S.pro hπ.1 hε (nu _ _ _ (e1 a ▸ h1)) h3
        (fun z z' e => by rw [(algebraMap C.M C.Ω).injective e]) (by simp) _ h4
      rw [map_one, ← f2] at this
      exact this.trans (φ.toMonoidHom.map_isConj h2)
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · exact ⟨_, T, ⟨hε, fun _ => rfl⟩, t1, ⟨ν, hν, t2⟩, t4, old, fun _ _ _ _ => by simp [ProPSurfaceGroup.om]⟩
    obtain ⟨u, hu⟩ := hE p g n (n + 1) P F T M.S φ
    obtain ⟨u1, u2, u3⟩ := hu fun a => by
      induction a using Fin.lastCases with
      | last => rw [t3]; exact subset_closure (one_mem _)
      | cast a => exact mem_closure_normalClosure_of_isConj_cusp _ (old a)
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · obtain ⟨w, rfl⟩ := u2 φs g0
      obtain ⟨T', r1, ⟨ν', hν', r2⟩, r3, r4⟩ := sys _ (hκ0 (rootSystem_pow_padic_unit hε w⁻¹))
      refine ⟨_, T', ⟨rootSystem_pow_padic_unit hε w⁻¹, fun h => absurd h (lt_irrefl 0)⟩, r1, ⟨ν', hν', r2⟩, r4, fun a => a.elim0, fun l m hl hm => ?_⟩
      have k : ∀ a, T.c a (ofAdd (w⁻¹ : ℤ_[p]ˣ)) = T'.c a (ofAdd 1) := fun a => by
        rw [Subsingleton.elim (α := Fin 1) a (Fin.last 0), r2]
        exact (puncturedCurve_key T.pro hπ'.1 hκ hν hν'.1 (fun t e r h1 h2 => by rw [hν'.2 t e r h1 h2]; simp only [Function.comp, map_pow]) _ t2).symm
      have k2 : ∀ a, IsConj (T.c a (ofAdd (w⁻¹ : ℤ_[p]ˣ))) (T'.c a (ofAdd 1)) := fun a => by rw [k]
      obtain ⟨v, hv⟩ := hE p g 1 1 P P T' T (.id P)
      obtain ⟨v1, -, v3⟩ := hv fun a => mem_closure_normalClosure_of_isConj_cusp T (k2 a)
      have k' : ∀ (l : F →ₜ* Multiplicative ℤ_[p]) a t, (l.comp φ) (T.c a t) = 1 := fun l a t => by
        rw [Subsingleton.elim (α := Fin 1) a (Fin.last 0)]
        exact DFunLike.congr_fun (continuous_hom_padicInt_ext_one ((l.comp φ).comp (T.c _)).toMonoidHom 1 ((l.comp φ).comp (T.c _)).continuous_toFun continuous_const
          ((congrArg l t3).trans (map_one l))) t
      refine (v1 _ _ (k' l) (k' m)).trans ?_
      rw [v3 _ (Function.Embedding.refl _) one_pos g0 k2 fun a h => absurd ⟨a, rfl⟩ h]
      exact (congrArg _ (u1 l m hl hm)).trans (Units.inv_mul_cancel_left ..)
    · refine ⟨_, T, ⟨hε, fun _ => rfl⟩, t1, ⟨ν, hν, t2⟩, t4, old, fun l m hl hm => ?_⟩
      rw [u1 l m hl hm, u3 1 Fin.castSuccEmb n0 g0 old fun a h => ?_, one_mul]
      induction a using Fin.lastCases with
      | last => exact t3
      | cast a => exact absurd ⟨a, rfl⟩ h
  have hε' := hκ0 hε₀
  obtain ⟨E', _, _, _, N, i', rfl, is, n1, n2, di⟩ := exists_markedExtension_puncturedCurve (.inr ⟨n.succ_pos, hE⟩) (χ.comp (M.π.toMonoidHom.comp i)) b₁ c1
    (fun x => (dg x).imp fun _ h => h.1) k1 (fun γ => (hχ _).trans (k4 γ)) (gg.trans hg) S' b' _ π' T hε' hπ' t1 st'
  replace n2 : ∀ δ, i' (geometricGaloisInclusion₃ C' δ) = N.j (π' δ) := n2
  obtain ⟨f, g1, g2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift i' (i.comp b₂) di.1 is (ic.comp c2) fun γ h => by
    obtain ⟨δ, rfl⟩ := (k1 γ).1 (by rw [← n1, h, map_one])
    have := N.inj (((n2 δ).symm.trans h).trans (map_one _).symm)
    refine (congrArg i (k2 δ)).trans ?_
    rw [hi, ← f2, this, map_one, map_one]
  replace g2 : ∀ γ, f (i' γ) = i (b₂ γ) := g2
  refine ⟨P, E', _, _, ‹_›, _, _, ‹_›, ⟨N, ⟨f, g1⟩, φ, hπ'.2.1.forall.2 fun δ => ?_, is.forall.2 fun γ => ?_, φs, t3, old, ori, fun x => ?_⟩,
    i', S', ε₀, π', is, hε₀, en, ⟨di.1, di.2.1, di.2.2.1, hε', hπ', t1, n2⟩, n1, g2, f2, ν, hν, t2.symm⟩
  · change f _ = _
    rw [← n2, g2, k2, hi, f2]
  · change M.π (f _) = _
    let δ : C.H := AlgEquiv.ofRingEquiv (f := ((b₁ γ)⁻¹ * b₂ γ).toRingEquiv) fun z =>
      (congrArg (b₁ γ).symm (k3 γ z).symm).trans ((b₁ γ).symm_apply_apply _)
    rw [g2, n1, ← mul_inv_cancel_left (b₁ γ) (b₂ γ), show (b₁ γ)⁻¹ * b₂ γ = geometricGaloisInclusion₃ C δ from AlgEquiv.ext fun _ => rfl, map_mul, map_mul, hi,
      (M.ex _).2 ⟨_, rfl⟩, mul_one]
  · obtain ⟨γ, h1, h2, h3⟩ := dg x
    obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion γ
    refine ⟨i' γ, (n1 γ).trans h1, (g2 γ).trans (congrArg i h2), ?_⟩
    rw [t2, ← n2, ← map_inv, ← map_mul, ← map_mul, ← hc, n2, hχ, ← h1, k4]
    exact congrArg _ (puncturedCurve_key N.S.pro hπ'.1 hε' hν (inertia_conj_of_carriesPlace O h3 hν.1 (tη γ) (hc ν)) (actsOnUniformiserRoots_cyclotomic_of_conj hε' hν (tη γ) (hc ν)) _ t2)
theorem markedExtension_GD_of_GP_NC_EO_CU : ExistsConstantFieldExtension → PlaceValuationRingLemma → TwoSurfaceGroupsLemma → HyperbolicSurfaceCuspLemma → FunctionFieldExtensionLemma := fun hP hN hE hC => genericPoint_GD_of_GP_GE hP (GE_of hN hE hC)
end ProPGrothendieck.CuspidalExtension
