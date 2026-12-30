import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.StabilizingElement

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)

theorem cuspidalInertia_SG_of_GQ_GE_FE_GZ_NC_K1_K2_XV_CU : GenericPointSpecialisations → GenericPointCusp → FillingLastCuspLemma → CurveKernelActsTrivially → PlaceValuationRingLemma → K1 → K2 → PullbackSectionLemma2 → HyperbolicSurfaceCuspLemma → ExtensionSectionLemma := by
  intro hQ hE hF hZ hN hK1 hK2 hX hCU p _ g n B F E _ _ _ _ _ _ _ _ _ χ M P E' _ _ _ _ _ _ r A P' E'' _ _ _ _ _ _ U J hn hχc hr ⟨x0, x0J, x0f⟩
    ⟨C, i, ⟨ic, hg, hχ, S, b, ε, π, hε, hπ, hb, hi⟩, ir⟩
  have D : IsProPCurveGroupWithData A.N C i S b ε π := ⟨ic, hg, hχ, hε, hπ, hb, hi⟩
  obtain ⟨S₀, D0⟩ := hF p g n B F E χ M P E' r A C i S b ε π hn hr D
  obtain ⟨C', κ, b₁, b₂, b₀, β, η, O, G, Z⟩ := hQ p C
  obtain ⟨P0, E0, _, _, _, _, _, _, A0, i', S', ε₀, π', -, hε₀, en, ⟨-, -, -, hε', hπ', hb', hi'⟩, n1, n2, n3, ν', hν', hc'⟩ :=
    hE p g n B F E χ M C _ S₀ _ ε _ C' κ b₁ b₂ b₀ β η O hn D0 G
  obtain ⟨-, -, -, -, -, -, -, -, -, hη, -, -, -, -, nu, -⟩ := G
  obtain ⟨d1, d2, d3, -, d5, d6, d7⟩ := D0
  replace hi : ∀ δ, i (geometricGaloisInclusion₃ C δ) = A.N.j (π δ) := hi
  replace hi' : ∀ δ, i' (geometricGaloisInclusion₃ C' δ) = A0.N.j (π' δ) := hi'
  replace n2 : ∀ γ, A0.f (i' γ) = A.f (i (b₂ γ)) := n2
  replace n3 : ∀ δ, A0.φ (π' δ) = A.φ (π (b₀ δ)) := n3
  have d3' : ∀ γ, χ (M.π (A.f (i γ))) = cy p C.L C.Ω γ := d3
  have gx := ((AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S).2.2 P π hπ).2
  obtain ⟨X, ν, hν, hc⟩ : ∃ X ν, NuO p ε (b (Fin.last n)) X ν ∧ π ν = A.N.S.c (Fin.last n) (ofAdd 1) := by
    obtain ⟨μ, ⟨X, h1⟩, h2⟩ := hb.2.2 (Fin.last n)
    obtain ⟨q, h3⟩ := isConj_iff.1 h2
    obtain ⟨q, rfl⟩ := hπ.2.1 q
    obtain ⟨X', h4⟩ := exists_inertia_generator_conj h1 q
    exact ⟨X', _, h4, by rw [map_mul, map_mul, map_inv]; exact h3⟩
  have up : ∀ x ∈ J, ∃ y : C.G, (∀ z, z ∈ X ↔ y z ∈ X) ∧ A.N.π (i y) = x ∧ A.f (i y) = r x := fun x hx => by
    obtain ⟨e, h1, rfl⟩ := exists_mem_subgroupD_proj_eq A x
    obtain ⟨y, rfl⟩ : e ∈ i.range := ir.ge hx
    obtain ⟨y', h2, h3, h4⟩ := exists_stabilising_element_same_image A hCU hn D hν hc y h1
    exact ⟨y', h2, h3, h4.trans h1.1⟩
  obtain ⟨y0, y1, -, y3⟩ := up x0 x0J
  replace y3 : M.π (A.f (i y0)) = x0 := by rw [y3, hr]
  have nf : ∃ γ, ¬ IsOfFinOrder (χ (M.π (A.f.toMonoidHom.comp i γ))) := ⟨y0, fun h => x0f (y3 ▸ h)⟩
  obtain ⟨α0, a1, a2, ⟨k0, a3, a4⟩, a5⟩ := hX p g n B F E χ M C.G P0 E0 P' E'' _ A0 U hn hχc d1 (d5.2.1.forall.2 fun δ => ⟨_, d7 δ⟩) nf
    (hZ p g n B F E χ M C _ P0 E0 A0 hn hχc nf ⟨d1, d2, d3, S₀, _, ε, _, hε, d5, d6, d7⟩)
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := Z _ X hν.1.1
  let θ := π'.comp s
  have θc : Continuous θ := hπ'.1.comp s1
  have θφ : ∀ δ, A0.φ (θ δ) = A.φ (π δ) := fun δ => (n3 _).trans (by rw [s2])
  have key : ∀ (x : C.G) (d : C.H), (∀ z, z ∈ X ↔ x z ∈ X) → ∃ e, A0.N.π e = x ∧ A0.f e = A.f (i (x * geometricGaloisInclusion₃ C d)) ∧
      ∀ δ δ', geometricGaloisInclusion₃ C δ' = x * geometricGaloisInclusion₃ C d * geometricGaloisInclusion₃ C δ * (x * geometricGaloisInclusion₃ C d)⁻¹ → θ δ' = KernelConj A0.N e (θ δ) := fun x d h => by
    obtain ⟨γ, h1, h2, h3⟩ := s3 x (x * geometricGaloisInclusion₃ C d) (fun z => congrArg x (d.commutes z).symm) h
    refine ⟨i' γ, (n1 γ).trans h1, (n2 γ).trans (by rw [h2]), fun δ δ' e => A0.N.inj ?_⟩
    rw [j_kernelConj]
    refine (hi' _).symm.trans ((congrArg i' (h3 δ δ' e)).trans ?_)
    rw [map_mul, map_mul, map_inv]
    exact congrArg (_ * · * _) (hi' _)
  let T : FilledCuspSurfaceGroup p g n P0 F := ⟨A0.N.S, A0.φ, hn, A0.onto, A0.ker⟩
  have sc : ∀ {ε' V O₀ μ}, Eps p ε' → NuO p ε' V O₀ μ → ∃ (a : MulAut P0 × MulAut F × ℤ_[p]ˣ) (q : P0) (z : Multiplicative ℤ_[p] →ₜ* P0), T.IsLastCuspAutomorphism a ∧ ¬ IsOfFinOrder a.2.2 ∧
      q * a.1 (z (ofAdd 1)) * q⁻¹ = z (ofAdd (a.2.2 : ℤ_[p])) ∧ θ μ = z (ofAdd 1) := fun {ε' V O₀ μ} h1 h2 => by
    obtain ⟨m, d, m0, h3⟩ := (hN p C V O₀ h2.1.1).1 y0
    obtain ⟨e, e1, -, e3⟩ := key (y0 ^ m) d (mem_iff_pow_apply_mem_valuationSubring y1 m)
    obtain ⟨a, q, b1, b2, b3⟩ := exists_Bl_conj_eq_kernelConj A0 hCU hn e
    obtain ⟨z, hz⟩ := ((padicPowersInProPGroups_holds p).2.2 P0 A0.N.S.pro (θ μ)).exists
    obtain ⟨c, -, c1⟩ := exists_conj_geometricGaloisInclusion (y0 ^ m * geometricGaloisInclusion₃ C d)
    replace b2 : a.2.2 = χ x0 ^ m := by rw [b2, e1, map_pow, map_pow, map_pow, ← y3]; rfl
    refine ⟨a, q, z, b1, fun h => x0f (((b2 ▸ h : IsOfFinOrder (χ x0 ^ m))).of_pow m0.ne'), ?_, hz.symm⟩
    rw [b3, hz, ← e3 _ _ (c1 μ), map_conj_inertia_generator_eq_cyclotomic (γ := y0 ^ m * geometricGaloisInclusion₃ C d) A0.N.S.pro θc h1 h2 h3 (c1 μ) z hz, ← d3', b2, map_mul, map_mul, map_mul, hi, A.fj, Mx_proj_comp_j, mul_one,
      map_pow, map_pow, map_pow, map_pow, y3]
  have off : ∀ V O' δ, Ine V O' δ → V ≠ η → (∀ a, β (b (Fin.castSucc a)) ≠ V) → π' δ = 1 := fun V O' δ h h1 h2 =>
    (hπ'.2.2 _).2 fun N _ _ _ hU => hU _ _ _ (fun o => by
      obtain ⟨a, rfl⟩ := (hb'.2.1 _).1 o
      induction a using Fin.lastCases with
      | last => exact h1 (Fin.snoc_last ..)
      | cast a => exact h2 a (by rw [Fin.snoc_castSucc]; rfl)) h
  have ea : ∀ (W : Subgroup F) (k : ℕ) (l : W.comap A0.φ.toMonoidHom →* Multiplicative (ZMod (p ^ k))), IsOpen (W : Set F) → W.Normal → IsLocallyConstant l →
      (∀ V O' δ h h', V ≠ b (Fin.last n) → Ine (β V) O' δ → l ⟨θ (b₀ δ), h'⟩ = l ⟨π' δ, h⟩) ∧
      ∀ μ h h', NuO p ε₀ (b (Fin.last n)) X μ → l ⟨θ μ, h'⟩ = l ⟨π' ν', h⟩ := fun W k l w1 w2 w3 => by
    have mem : ∀ δ, δ ∈ (W.comap (A.φ.toMonoidHom.comp π)).comap b₀ ↔ π' δ ∈ W.comap A0.φ.toMonoidHom := fun δ => Iff.of_eq (congrArg (· ∈ W) (n3 δ).symm)
    let t : (W.comap (A.φ.toMonoidHom.comp π)).comap b₀ →* W.comap A0.φ.toMonoidHom := (π'.comp (Subgroup.subtype _)).codRestrict _ fun δ => (mem _).1 δ.2
    have t1 : ∀ δ, π' δ.1 = 1 → l.comp t δ = 1 := fun δ h => (congrArg l (Subtype.ext h : t δ = 1)).trans (map_one l)
    obtain ⟨z1, z2⟩ := s5 _ k (l.comp t) (w1.preimage d5.1) (w2.comap _)
      (w3.comp_continuous ((hπ'.1.comp continuous_subtype_val).subtype_mk _)) fun V O' δ h1 h2 h3 => t1 _ (off _ _ _ h3 h2 fun a o => h1 ⟨_, o⟩)
    refine ⟨fun V O' δ h h' h1 h2 => z1 V O' ⟨δ, (mem _).2 h⟩ ⟨s (b₀ δ), (mem _).2 h'⟩ h1 h2 rfl, fun μ h h' h1 =>
      z2 (fun O' δ h2 => ?_) ε₀ μ ⟨ν', (mem _).2 h⟩ ⟨s μ, (mem _).2 h'⟩ hε₀ h1 hν' rfl⟩
    have := off _ _ _ h2 (fun o => hη ⟨_, o⟩) fun a o => Fin.castSucc_ne_last a (hb.1 (β.injective o))
    exact ⟨(mem _).2 (this ▸ one_mem _), t1 _ this⟩
  have ea1 : ∀ V O' δ, V ≠ b (Fin.last n) → Ine (β V) O' δ → PowersAgreeOnCharacters p A0.φ.toMonoidHom (θ (b₀ δ)) (π' δ) := fun V O' δ h1 h2 W k l m h h' w1 w2 w3 => by
    have := (ea W k l w1 w2 w3).1 V O' (δ ^ m) (by rwa [map_pow]) (by rwa [map_pow, map_pow]) h1 (Ine_pow h2 m)
    simpa only [map_pow] using this
  obtain ⟨θ0, t1, t2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π θ hπ.1 hπ.2.1 θc fun u o => map_eq_one_of_unramified_outside A0.N.S.pro θc (fun V O₀ δ h1 h2 => by
    obtain ⟨μ, h3⟩ := gx ε hε V O₀ h2.1
    obtain ⟨a, q, z, b1, b2, b3, b4⟩ := sc hε h3
    obtain ⟨O', δ', h4, rfl⟩ := s4 V O₀ μ h3.1
    have h5 := off _ _ _ h4 (fun o => hη ⟨_, o⟩) fun a o => h1 ((hb.2.1 _).2 ⟨_, β.injective o⟩)
    have h6 := ea1 V O' δ' (fun o => h1 ((hb.2.1 _).2 ⟨_, o.symm⟩)) h4
    rw [h5, b4] at h6
    have h7 := hK1 p g n P0 F T a q z b1 b2 b3 (by rw [← b4]; exact (θφ _).trans (by rw [← n3, h5, map_one])) h6
    refine eq_of_forall_openNormal_quotient_eq fun N => ?_
    obtain ⟨m, hm⟩ := exists_quotient_inertia_eq_generator_pow A0.N.S.pro θc hε h3 h2 N
    rw [hm, b4, h7, map_one, one_pow]) ((hπ.2.2 _).1 o)
  replace t2 : ∀ δ, θ0 (π δ) = θ δ := t2
  have la : ∀ μ, NuO p ε₀ (b (Fin.last n)) X μ → ∃ f, A0.φ f = 1 ∧ θ μ = f * A0.N.S.c (Fin.last n) (ofAdd 1) * f⁻¹ := fun μ h => by
    obtain ⟨a, q, z, b1, b2, b3, b4⟩ := sc hε₀ h
    have h1 : A0.φ (θ μ) = 1 := (θφ _).trans ((d5.2.2 _).2 fun N _ _ _ hU => hU _ _ _ (fun o => by
      obtain ⟨a, o⟩ := (d6.2.1 _).1 o
      exact Fin.castSucc_ne_last a (hb.1 o)) h.1)
    have h2 : A0.φ (π' ν') = 1 := by rw [hc']; exact phi_last_cusp_generator_eq_one A0 1
    have h3 : 1 * T.T.c (Fin.last n) (ofAdd 1) * 1⁻¹ = π' ν' := by rw [hc', inv_one, mul_one, one_mul]
    have := hK2 p g n P0 F T (Fin.last n) 1 a q z b1 b2 b3
    rw [h3, ← b4] at this
    rw [← hc']
    refine this (h1.trans h2.symm) fun W k l m o o' w1 w2 w3 => ?_
    have h4 := congrArg (· ^ m) ((ea W k l w1 w2 w3).2 μ (show A0.φ _ ∈ W from h2 ▸ one_mem _) (show A0.φ _ ∈ W from h1 ▸ one_mem _) h)
    exact ((map_pow l _ m).trans h4).trans (map_pow l _ m).symm
  obtain ⟨ν₀, hν₀, ne⟩ : ∃ ν₀, NuO p ε₀ (b (Fin.last n)) X ν₀ ∧ (0 < n → ν₀ = ν) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · obtain ⟨μ, h1⟩ := gx ε₀ hε₀ _ X hν.1.1
      exact ⟨μ, h1, fun o => absurd h o.ne'⟩
    · exact ⟨ν, en h ▸ hν, fun _ => rfl⟩
  obtain ⟨f, f1, f2⟩ := la ν₀ hν₀
  have t3 : ∀ q, A0.φ (θ0 q) = A.φ q := hπ.2.1.forall.2 fun δ => by rw [t2, θφ]
  obtain ⟨α, hα⟩ := exists_continuousMulEquiv_of_isConj_last_cusp A A0 ⟨θ0, t1⟩ t3 (π ν₀) (isConj_iff.2 ⟨f, f2.symm.trans (t2 _).symm⟩)
  replace t3 : ∀ q, A0.φ (α q) = A.φ q := fun q => by rw [hα]; exact t3 q
  replace hα : ∀ δ, α (π δ) = θ δ := fun δ => (hα _).trans (t2 δ)
  have f3 : α (A.N.S.c (Fin.last n) (ofAdd 1)) = f * A0.N.S.c (Fin.last n) (ofAdd 1) * f⁻¹ := by
    rw [← f2, ← hα]
    congr 1
    rcases Nat.eq_zero_or_pos n with h | h
    · obtain ⟨t, ht⟩ := ((hCU p g _ P A.N.S (by omega)).2.2 (Fin.last n)).2.1 (π ν₀) (eq_of_forall_openNormal_quotient_eq fun N => by
        obtain ⟨m, hm⟩ := exists_quotient_inertia_eq_generator_pow A.N.S.pro hπ.1 hε hν hν₀.1 N
        rw [map_mul, map_mul, hm, hc, pow_mul_comm'])
      rw [ht, ← eq_one_of_isConj_lastCusp A A0 hn h α t3 (toAdd t) (isConj_iff.2 ⟨f, f2.symm.trans ((hα _).symm.trans (congrArg α ht))⟩)]
      rfl
    · rw [ne h, hc]
  have cu : ∀ k, IsConj (A0.N.S.c k (ofAdd 1)) (α (A.N.S.c k (ofAdd 1))) := fun k => by
    induction k using Fin.lastCases with
    | last => exact isConj_iff.2 ⟨f, f3.symm⟩
    | cast k =>
      obtain rfl := en k.pos
      obtain ⟨δ, ⟨O', h1⟩, h2⟩ := hb'.2.2 k.castSucc
      rw [Fin.snoc_castSucc] at h1
      obtain ⟨μ, h3, h4⟩ := hb.2.2 k.castSucc
      obtain ⟨O₀, h5⟩ := nu _ _ _ ⟨O', h1⟩
      have h6 := isConj_cyclotomic_map_conj_inertia_generator (γ := 1) (δ := b₀ δ) A.N.S.pro hπ.1 hε ⟨O₀, h5⟩ h3 (fun z z' e => by rw [(algebraMap C.M C.Ω).injective e]; rfl) (by simp) _ h4
      rw [map_one] at h6
      obtain ⟨a, q, z, b1, b2, b3, b4⟩ := sc hε h5
      obtain ⟨y, hy⟩ := isConj_iff.1 h2.symm
      have := hK2 p g n P0 F T k.castSucc y a q z b1 b2 b3
      rw [show y * T.T.c _ _ * y⁻¹ = π' δ from hy, ← b4] at this
      obtain ⟨w, -, hw⟩ := this ((θφ _).trans (n3 _).symm) (ea1 _ O' δ (fun o => Fin.castSucc_ne_last k (hb.1 o)) h1.1)
      exact (h2.symm.trans (isConj_iff.2 ⟨w, hw.symm.trans (hα _).symm⟩)).trans (α.toMulEquiv.toMonoidHom.map_isConj h6).symm
  refine ⟨α.trans α0, fun q => (a1 _).trans (t3 q), fun k => (a2 k).trans (α0.toMulEquiv.toMonoidHom.map_isConj (cu k)),
    ⟨α0 f * k0, by rw [map_mul, a1, f1, a3, one_mul], ?_⟩, fun e he => ?_⟩
  · change α0 (α _) = _
    rw [f3, map_mul, map_mul, map_inv, a4]
    group
  · obtain ⟨y, u1, u2, u3⟩ := up _ he
    obtain ⟨q, hq⟩ := (A.N.ex ((i y)⁻¹ * e)).1 (by simp [u2])
    obtain ⟨d, rfl⟩ := hπ.2.1 q
    have ee : i (y * geometricGaloisInclusion₃ C d) = e := by rw [map_mul, hi, hq, mul_inv_cancel_left]
    obtain ⟨e0, e1, e2, e3⟩ := key y d u1
    obtain ⟨e', g1, g2, g3⟩ := a5 e0 trivial
    obtain ⟨c, -, c1⟩ := exists_conj_geometricGaloisInclusion (y * geometricGaloisInclusion₃ C d)
    refine ⟨e', by rw [g1, e1, ← u3]; rfl, by rw [g2, e2, ee], hπ.2.1.forall.2 fun δ w h => g3 _ _ ?_⟩
    obtain rfl : π (c δ) = w := A.N.inj (by rw [← h, ← hi, ← hi, c1, map_mul, map_mul, map_inv, ee])
    change e0 * A0.N.j (α _) * e0⁻¹ = A0.N.j (α _)
    rw [hα, hα, e3 _ _ (c1 δ), j_kernelConj]
end ProPGrothendieck.CuspidalExtension
