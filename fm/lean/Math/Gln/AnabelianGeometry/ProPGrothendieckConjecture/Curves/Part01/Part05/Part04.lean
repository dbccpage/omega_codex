import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Module
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.M (ciF ci_core hasConjugateTails_map exists_hilbert90_resolvent HasConjugateTails)
variable {p : ℕ} [Fact p.Prime] {K κ Ω E Q : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group E] [TopologicalSpace E] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [TotallyDisconnectedSpace Q] [IsAlgClosed Ω] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [IsAlgClosure K κ] {B : Finset Ω} {h : Ge (adjoin (Qb p) (B : Set Ω)) →* Q} {C₀ 𝓘}
  {ι : κ →+* Qb p} {j : Q →* E} {π : E →* (κ ≃ₐ[K] κ)} (lc : CurveTowers.M.LC) (hp : p ≠ 2) (gh : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 _ C₀ h)
  (ka : ∀ (γ : RingAut Ω) (g : RingAut (Qb p)), (∀ z ∈ B, γ z = z) → (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ∃ α : MulAut Q, Continuous α ∧ ActsByRelation h γ (α · = ·) ∧ ∀ y, α y ∈ ⋃₀ 𝓘 ↔ y ∈ ⋃₀ 𝓘)
  (jc : Continuous j) (ji : Function.Injective j) (pc : Continuous π) (pk : π.ker = j.range) (z₀ : ∀ c : Q, (∀ s, s * c = c * s) → c = 1) (eJ : ∀ e, ∀ y ∈ ⋃₀ 𝓘, ∃ z ∈ ⋃₀ 𝓘, j z = e * j y * e⁻¹)
  (lo : ∀ γ : RingAut Ω, (∀ z ∈ B, γ z = z) → (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) → ∃ e, actsAsExtensionElement ι h j π γ e) (mt : CompletedCyclicLayersMotivic p 𝓘 j π)
include lc hp gh ka jc ji pc pk z₀ eJ lo mt in
theorem cocycle_eq_of_conj_of_character_eq_one (O : OpenSubgroup Q) (ψ : O.toSubgroup →* ℂ_[p]) (o : IsOpen (ψ.ker : Set O.toSubgroup)) (u₀ : Ge _) (d₀ : O.toSubgroup) (hu : h u₀ = d₀) {m : ℕ} (pr : IsPrimitiveRoot (ψ d₀) (p ^ (m + 1)))
    (pq : ∀ x, ψ x ^ p ^ (m + 1) = 1) (C : IntermediateField (Qb p) Ω) (hC : ∀ z, z ∈ C ↔ ∀ u, h u ∈ ψ.ker.map O.toSubgroup.subtype → u.1 z = z) {n : ℕ} (n0 : n ≠ 0)
    (rk : ∀ H : Submodule ℂ_[p] (ψ.ker → ℂ_[p]), (∀ l ∈ H, l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ 𝓘} ∧ ∀ d x, l (MulAut.conjNormal d x) = ψ d * l x) → finrank ℂ_[p] H ≤ n)
    (Z : Subgroup E) (zc : IsClosed (Z : Set E)) (zn : ∀ x ∈ O.toSubgroup, ∀ e ∈ Z, j x * e * (j x)⁻¹ ∈ Z) (zk : ∀ x, j x ∈ Z → x ∈ ψ.ker.map O.toSubgroup.subtype)
    {Γ : Set (RingAut Ω)} {d' : RingAut Ω} (ud : ∀ z, u₀.1 z = d' z) (tc : HasConjugateTails Γ C d' m n) (g0 : ∀ γ ∈ Γ, (∀ z ∈ B, γ z = z) ∧ (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) ∧
      (∀ c : Qb p, c ^ p ^ (m + 1) = 1 → γ (algebraMap _ Ω c) = algebraMap _ Ω c) ∧ ∃ e ∈ Z, actsAsExtensionElement ι h j π γ e) : ∃ (S : Finset Ω) (U : OpenSubgroup E), ∀ γ : RingAut Ω, ∀ e ∈ U, (∀ z ∈ S, γ z = z) → ExtendsImageOnConstants ι π γ e →
      ActsByRelation h γ fun a b => ∀ c : O.toSubgroup → ℂ_[p], (c ∘ Subtype.val ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ 𝓘} ∧ ∀ d (x : ψ.ker), c (MulAut.conjNormal d x).1 = ψ d * c x) →
        ∀ y z z' : O.toSubgroup, a = y → b = z → j z' = e * j y * e⁻¹ → ψ y = 1 → c z = c z' := by
  classical
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have al := gh.1.2.2.2.1
  have hs := gh.2.2.1
  have : TotallySeparatedSpace (κ ≃ₐ[K] κ) := ⟨krullTopology_isTotallySeparated⟩
  have := totallyDisconnectedSpace_of_extension₂ jc ji pc pk
  have : j.range.Normal := pk ▸ inferInstance
  have o' : IsOpen (ψ.ker.map O.toSubgroup.subtype : Set Q) := O.isOpen.isOpenMap_subtype_val _ o
  have l₀ : IsLocallyConstant ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
    ((o.preimage (continuous_const_mul t⁻¹)).eventually_mem (by simp)).mono fun s => ψ.eq_iff.2
  have q1 : 1 < p ^ (m + 1) := Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt
  have t1 : (ψ d₀)⁻¹ * ψ d₀ = 1 := inv_mul_cancel₀ (pr.ne_zero (NeZero.ne _))
  have hn : ∀ d, ∃ n : ℕ, ψ d = (ψ d₀)⁻¹ ^ n := fun d => let ⟨n, _, e⟩ := pr.inv.eq_pow_of_pow_eq_one (pq d); ⟨n, e.symm⟩
  obtain ⟨cv, Δ, H, η, τ, Φ, hΔ, hH, hη, inj, eq, rg, sy⟩ := exists_Sy_of_character_part gh O ψ o C hC _ d₀ t1 hn
  obtain ⟨k, kc, ke⟩ := e1_kap jc ji
  have kj : ∀ e y z, j z = e * j y * e⁻¹ ↔ z = k e y := fun e y z => by rw [← ke, ji.eq_iff]
  have kd : ∀ e, Continuous (k e) ∧ ∀ y, k e y ∈ ⋃₀ 𝓘 ↔ y ∈ ⋃₀ 𝓘 := fun e => by
    have : ∀ e, ∀ y ∈ ⋃₀ 𝓘, k e y ∈ ⋃₀ 𝓘 := fun e y n => let ⟨z, a, b⟩ := eJ e y n; (kj _ _ _).1 b ▸ a
    exact ⟨kc.comp (Continuous.prodMk_right e), fun y => ⟨fun n => by simpa using this e⁻¹ _ n, this e y⟩⟩
  obtain ⟨W, χ, w1, w2, w3, w4, w5⟩ := exists_character_extension jc _ ψ o' Z zc zn zk
  have wΔ : ∀ e ∈ W, e ∈ Δ.comap k := fun e n => (hΔ _).2 ⟨kd e, fun x => by
    have a : e * j x * e⁻¹ ∈ W := mul_mem (mul_mem n ((w2 x).2 x.2)) (inv_mem n)
    refine ⟨⟨k e x, (w2 _).1 (ke e x ▸ a)⟩, rfl, ?_⟩
    rw [← w3 x ⟨_, (w2 x).2 x.2⟩ rfl, ← w3 _ (⟨e, n⟩ * ⟨_, (w2 x).2 x.2⟩ * ⟨e, n⟩⁻¹) (ke e x).symm, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]⟩
  obtain ⟨_, _, bs⟩ := e1_top Ω
  have lk : ∀ z, IsLocallyConstant fun γ : RingAut Ω => γ z := fun z => e1_loc z (bs.eventually_iff.2 ⟨{z}, trivial, fun γ o => o z (by simp)⟩)
  let A : Subgroup (RingAut Ω × E) :=
    { carrier := {x | x.2 ∈ Δ.comap k ∧ (∀ z ∈ B, x.1 z = z) ∧ ExtendsImageOnConstants ι π x.1 x.2}
      one_mem' := ⟨one_mem _, fun _ _ => rfl, 1, fun _ => rfl, fun y => by simp⟩
      mul_mem' := fun {x y} ⟨n, a, g, c, d⟩ ⟨n', a', g', c', d'⟩ => ⟨mul_mem n n', fun z o => (congrArg x.1 (a' z o)).trans (a z o), g * g', fun z => (congrArg x.1 (c' z)).trans (c _),
        fun z => by rw [Prod.snd_mul, map_mul, AlgEquiv.mul_apply, d, d']; rfl⟩
      inv_mem' := fun {x} ⟨n, a, g, c, d⟩ => ⟨inv_mem n, fun z o => x.1.symm_apply_eq.2 (a z o).symm, g⁻¹, fun z => x.1.symm_apply_eq.2 (by rw [c]; exact congrArg _ (g.apply_symm_apply z).symm),
        fun z => g.eq_symm_apply.2 (by rw [← d, ← AlgEquiv.mul_apply, ← map_mul]; simp)⟩ }
  have c1 : Continuous fun x : A => x.1.1 := continuous_subtype_val.fst
  obtain ⟨g, ρ, g1, g2, rc, re, rj⟩ := exists_continuous_action_preserving_sUnion gh ka ((MonoidHom.fst _ _).comp A.subtype) (fun x => x.2.2.1) (fun x => x.2.2.2.imp fun _ o => o.1) fun z => (lk z).comp_continuous c1
  replace re : ∀ (a : A) c, ActsByRelation h a.1.1 c ↔ ∀ y, c y (ρ a y) := re
  have pg : ∀ {γ e} {g : RingAut (Qb p)}, ExtendsImageOnConstants ι π γ e → (∀ c, γ (algebraMap _ Ω c) = algebraMap _ Ω (g c)) → ∀ z, ι (π e z) = g (ι z) := fun a b z =>
    (algebraMap _ Ω).injective ((((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 a).2 z).trans (b _))
  suffices ∀ᶠ x : A in 𝓝 1, ∀ r, AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => C) (g x) 1 (fun _ => x.1.1) r → ∀ l l', Φ l' = r (Φ l) → l' = η ⟨_, x.2.1⟩ l by
    have ev : ∀ᶠ x : A in 𝓝 1, ∀ y ∈ Set.univ, ρ x y * y⁻¹ ∈ ψ.ker.map O.toSubgroup.subtype := isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      (o'.preimage (rc.mul continuous_snd.inv)).mem_nhds (by simp)
    obtain ⟨V, w, s⟩ := (mem_nhds_induced _ _ _).1 (this.and ev)
    obtain ⟨W₁, w₁, W₂, w₂, s'⟩ := mem_nhds_prod_iff.1 w
    obtain ⟨S, -, s₁⟩ := bs.mem_iff.1 w₁
    obtain ⟨W', s₂, v, i⟩ := mem_nhds_iff.1 w₂
    obtain ⟨U, s₃⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one v i
    refine ⟨S ∪ B, U.toOpenSubgroup ⊓ W, fun γ e eu f pa => ?_⟩
    let x : A := ⟨(γ, e), wΔ e eu.2, fun z o => f z (Finset.mem_union_right _ o), pa⟩
    obtain ⟨a, b⟩ := s (a := x) (s' ⟨s₁ fun z o => f z (Finset.mem_union_left _ o), s₂ (s₃ eu.1)⟩)
    have n : ρ x ∈ Δ := (hΔ _).2 ⟨⟨rc.comp (Continuous.prodMk_right x), rj x⟩, fun y => by
      obtain ⟨z, z1, z2⟩ := b y trivial
      exact ⟨z * y, eq_mul_inv_iff_mul_eq.1 z2, by rw [map_mul, show ψ z = 1 from z1, one_mul]⟩⟩
    refine (re x _).2 fun y c hc y' z z' e1 e2 e3 e4 => ?_
    subst e1
    have kk : ∀ (α : Δ) (z : O.toSubgroup), z.1 = α.1 y' → z ∈ ψ.ker := fun α z e => by
      obtain ⟨w, w1, w2⟩ := ((hΔ _).1 α.2).2 y'
      exact Subtype.ext (w1.trans e.symm) ▸ w2.trans e4
    obtain ⟨l, hl⟩ : ∃ l, η ⟨_, x.2.1⟩ l = ⟨_, (hH _).2 hc⟩ := ⟨η ⟨_, x.2.1⟩⁻¹ _, by rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one η, End.one_apply]⟩
    have i1 := hη ⟨_, n⟩ l ⟨y', e4⟩ ⟨z, kk ⟨_, n⟩ z e2.symm⟩ e2.symm
    have i2 := hη ⟨_, x.2.1⟩ l ⟨y', e4⟩ ⟨z', kk ⟨_, x.2.1⟩ z' ((kj _ _ _).1 e3)⟩ ((kj _ _ _).1 e3)
    rw [a _ (sy ⟨_, n⟩ _ _ (g1 x) ((re x _).2 fun _ => rfl) ((re x⁻¹ _).2 fun _ => by rw [map_inv])) l _ (eq _ l), hl] at i1
    rw [hl] at i2
    exact i1.trans i2.symm
  by_cases H0 : H = ⊥
  · exact .of_forall fun _ _ _ _ _ _ => by subst H0; exact Subsingleton.elim _ _
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p (Qb p)
  replace hζ := (hζ (m + 1)).1
  obtain ⟨L, B₀, hL, zL, bL, _, iL⟩ := fixing_field_iff_exists_mem_actsAsExtensionElement gh ka jc ji pc pk z₀ lo W (algebraMap _ Ω (ζ (m + 1)))
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois L Ω := {}
  have gl := fun γ : Ω ≃ₐ[L] Ω => (iL γ.toRingEquiv).1 fun z n => γ.commutes ⟨z, n⟩
  obtain ⟨f, fc, hf⟩ := exists_continuous_hom_actsAsExtensionElement gh ka jc ji pc pk z₀ L fun γ => ⟨(gl γ).1, (gl γ).2.2.2.imp fun _ o => o.2⟩
  have fW : ∀ γ, f γ ∈ W.toSubgroup := fun γ => let ⟨e, a, b⟩ := (gl γ).2.2.2; actsAsExtensionElement_unique ji pk z₀ hs b (hf γ) ▸ a
  obtain ⟨π', -, p1, p2, -⟩ := exists_continuous_action_preserving_sUnion gh ka (ciF L Ω) (fun γ => (gl γ).1) (fun γ => (hf γ).1.imp fun _ o => o.1) e1_gal
  have uc : ∀ (u : Ge (adjoin (Qb p) (B : Set Ω))) (c : Qb p), u.1 (algebraMap _ Ω c) = algebraMap _ Ω c := fun u c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap c)
  have ug : ∀ u : Ge (adjoin (Qb p) (B : Set Ω)), (∀ z ∈ L, u.1 z = z) → ∃ γ : Ω ≃ₐ[L] Ω, γ.toRingEquiv = u.1.toRingEquiv ∧ f γ = j (h u) := fun u n =>
    ⟨.ofRingEquiv (f := u.1.toRingEquiv) fun z => n z z.2, rfl, actsAsExtensionElement_unique ji pk z₀ hs (hf _) (actsAsExtensionElement_galois pk u)⟩
  have uo : ∀ u, h u ∈ O.toSubgroup → ∀ z ∈ L, u.1 z = z := fun u n =>
    (iL u.1.toRingEquiv).2 ⟨fun z o => u.1.commutes ⟨z, subset_adjoin _ _ o⟩, fun c => uc u _, uc u _, _, (w2 _).2 n, actsAsExtensionElement_galois pk u⟩
  obtain ⟨d, d1, d2⟩ := ug u₀ (uo _ (hu ▸ d₀.2))
  rw [hu] at d2
  have z1 : IsPrimitiveRoot (⟨_, zL⟩ : L) (p ^ (m + 1)) := .of_map_of_injective (f := L.subtype) (hζ.map_of_injective (algebraMap _ Ω).injective) L.subtype.injective
  obtain ⟨y, y0, dy, ⟨y', yq⟩, ky⟩ := exists_hilbert90_resolvent (χ.comp (f.codRestrict _ fW)) (w1.preimage (fc.subtype_mk fW)) (d := d) ((w3 d₀ ⟨_, fW d⟩ d2).symm ▸ pr :)
    (fun γ => let ⟨x, e⟩ := w5 ⟨_, fW γ⟩; (congrArg (· ^ _) e).trans (pq x)) z1
  have hY : C = adjoin (Qb p) (insert y L) := by
    refine le_antisymm (fun z n => ?_) (adjoin_le_iff.2 fun z n => (hC z).2 fun u ⟨x, a, b⟩ => n.elim (fun e => ?_) (uo u (b ▸ x.2) z))
    · have le : adjoin (Qb p) (B : Set Ω) ≤ adjoin (Qb p) (insert y L) := adjoin.mono _ _ _ fun z n => .inr (bL z n)
      have : Algebra.IsAlgebraic (adjoin (Qb p) (insert y (L : Set Ω))) Ω := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le (A := (adjoin (Qb p) (B : Set Ω)).toSubalgebra) (B := (adjoin (Qb p) (insert y (L : Set Ω))).toSubalgebra) le⟩
      have := isGalois_of_isAlgClosed_of_charZero (adjoin (Qb p) (insert y (L : Set Ω)))
      obtain ⟨w, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := adjoin (Qb p) (insert y (L : Set Ω))) z).2 fun s => by
        obtain ⟨u, e⟩ := AbsoluteGenusZero.exists_geometric_restriction_of_le le ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩
        have fx : ∀ z ∈ insert y (L : Set Ω), u.1 z = z := fun z n => (e z).symm.trans (s.commutes ⟨z, subset_adjoin _ _ n⟩)
        obtain ⟨γ, a, b⟩ := ug u fun z n => fx z (.inr n)
        exact (e z).trans ((hC z).1 n u ⟨⟨h u, (w2 _).1 (b ▸ fW γ)⟩, (w3 _ ⟨_, fW γ⟩ b).symm.trans ((ky γ).1 ((DFunLike.congr_fun a y).trans (fx y (.inl rfl)))), rfl⟩)
      exact w.2
    · obtain ⟨γ, c, e'⟩ := ug u (uo u (b ▸ x.2))
      exact e ▸ (DFunLike.congr_fun c y).symm.trans ((ky γ).2 ((w3 x ⟨_, fW γ⟩ (e'.trans (congrArg j b).symm)).trans a))
  have fΔ := fun γ => wΔ _ (fW γ)
  have xr : ∀ γ : Ω ≃ₐ[L] Ω, ActsByRelation h γ.toRingEquiv fun y z => z = k (f γ) y := fun γ => by simpa only [kj] using (hf γ).2
  have r1 := rg ⟨_, fΔ d⟩ fun q => ji (by rw [ke, d2, map_mul, map_mul, map_inv])
  have cl : Subfield.closure (Set.range ψ) = Subfield.closure {(ψ d₀)⁻¹} := le_antisymm
    (Subfield.closure_le.2 (by rintro _ ⟨q, rfl⟩; obtain ⟨n, e⟩ := hn q; rw [e]; exact pow_mem (Subfield.subset_closure (Set.mem_singleton _)) _))
    (Subfield.closure_le.2 (by rintro _ rfl; exact inv_mem (Subfield.subset_closure ⟨_, rfl⟩)))
  refine ci_core hp (fun e : Δ.comap k => π e) (η.comp (k.subgroupComap Δ)) ι (fun i => cl ▸ mt O ψ (Δ.comap k) H _ l₀
      (fun e => (hΔ _).trans (by simp only [kj]; exact and_iff_right (kd e))) hH (fun v l q q' n => hη _ l q q' ((kj _ _ _).1 n)) H0 i)
    (f.codRestrict _ fΔ) π' (fun γ => τ ⟨_, fΔ γ⟩) Φ (fc.subtype_mk _) p2 (fun γ => pg (hf γ).1 (p1 γ)) inj r1 (fun γ => eq _)
    (fun η' e => lc p Ω L B₀ (fun _ => C) y ⟨_, zL⟩ d m _ _ (fun γ => π' γ) (fun γ => τ ⟨_, fΔ γ⟩) η' hp hL hY cv y0 (yq ▸ y'.2) z1 pr.inv
      (funext fun c => (algebraMap _ Ω).injective ((p1 d c).symm.trans ((DFunLike.congr_fun d1 _).trans (uc u₀ c)))) dy
      (fun γ => ⟨sy ⟨_, fΔ γ⟩ _ _ (p1 γ) (xr γ) (by have := xr γ⁻¹; rw [map_inv, map_inv] at this; exact this), e γ⟩) n0 ?_ (hasConjugateTails_map (.id _ _) (fun γ n => ⟨γ, ?_, fun _ => rfl⟩) (by simp) (fun z => (DFunLike.congr_fun d1 z).trans (ud z)) tc))
    (((MonoidHom.snd _ _).comp A.subtype).codRestrict _ fun x => x.2.1) g _ (continuous_subtype_val.snd.subtype_mk _) g2 (fun x => pg x.2.2.2 (g1 x))
    fun z => ((lk z).comp_continuous c1).eventually_eq 1
  · rw [← r1, LinearMap.finrank_range_of_inj inj]
    exact rk H fun l => (hH l).1
  · obtain ⟨a, b, c, e, n, r⟩ := g0 γ n
    exact ⟨.ofRingEquiv (f := γ) fun z => (iL γ).2 ⟨a, b, c _ hζ.pow_eq_one, e, w4 e n, r⟩ z z.2, rfl⟩
end ProPGrothendieck.CurveTowers.A
