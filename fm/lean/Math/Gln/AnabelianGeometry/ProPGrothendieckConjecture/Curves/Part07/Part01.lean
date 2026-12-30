import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.FiniteOrderCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.CurveTowers.G Module
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K κ Ω E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group E] [TopologicalSpace E] {Y : ClosedProPSurfaceGroup p}
theorem ci_core (p2 : p ≠ 2) [IsAlgClosed κ] {G A H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [AddCommGroup H] [Module ℂ_[p] H]
    {C : Fin 1 → IntermediateField (Qb p) Ω} {V : Submodule ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)} {Z} (π : E → κ → κ) (η : E →* End ℂ_[p] H) (ι : κ →+* Qb p) (mot : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ → AbsoluteGenusZero.IsCutOutOfCurves π η Z)
    (f : G →* E) (π' : G →* RingAut (Qb p)) (τ : G → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)) (Φ : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C) (cf : Continuous f) (op : ∀ z, IsOpen {γ | π' γ z = z}) (pa : ∀ γ z, ι (π (f γ) z) = π' γ (ι z))
    (inj : Function.Injective Φ) (rg : Φ.range = V) (eq : ∀ γ l, Φ (η (f γ) l) = τ γ (Φ l)) (T : ∀ η' : G →* End ℂ_[p] V, (∀ γ l, (η' γ l).1 = τ γ l) → Algebra.adjoin ℂ_[p] (Set.range η') = ⊤ ∧
      ∀ (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (r : ℕ) (D : Fin r → IntermediateField (Qb p) F) ε B, AbsoluteGenusZero.IsCurveMotiveRealization D (fun γ => π' γ) η' Z ε B → ∃ A ∈ Submodule.span ℂ_[p] B, A ≠ 0 ∧
        ∃ (J : Finset Ω) (J' : Finset F), ∀ g s ρ s' ρ', AbsoluteGenusZero.IsCurvePermutingAction C g 1 s ρ → AbsoluteGenusZero.IsCurvePermutingAction D g 1 s' ρ' → (∀ z ∈ J, s 0 z = z) → (∀ i, ∀ z ∈ J', z ∈ D i → s' i z = z) → ∀ l l', l'.1 = ρ l.1 → A l' = ρ' (A l))
    (a : A →* E) (g : A →* RingAut (Qb p)) (φ : A → RingAut Ω) (ca : Continuous a) (og : ∀ z, IsOpen {γ | g γ z = z}) (pg : ∀ γ z, ι (π (a γ) z) = g γ (ι z)) (oφ : ∀ z, ∀ᶠ x in 𝓝 1, φ x z = z) :
    ∀ᶠ x in 𝓝 1, ∀ ρ, AbsoluteGenusZero.IsCurvePermutingAction C (g x) 1 (fun _ => φ x) ρ → ∀ l l', Φ l' = ρ (Φ l) → l' = η (a x) l := by
  obtain ⟨β, hβ⟩ := AbsoluteGenusZero.exists_linearEquiv_of_injective_range_eq inj rg
  obtain ⟨η', h', h₂, a'⟩ := AbsoluteGenusZero.conj_action_intertwines_and_adjoin_eq_top β η f
  obtain ⟨t, b⟩ := T (η'.comp f) fun γ => β.surjective.forall.2 fun l => (congrArg Subtype.val (h₂ (f γ) l)).trans ((hβ _).trans ((eq γ l).trans (congrArg (τ γ) (hβ l).symm)))
  obtain ⟨F, _, _, _, r, D, ε, B, W⟩ := AbsoluteGenusZero.of_bv (AbsoluteGenusZero.homsConstantFieldExtension_of AbsoluteGenusZero.completeCurveMapsFreeValues_holds) p κ E H _ π η _ ι β.symm p2 (mot (a' t))
  have m := W _ f π' (η'.comp f) cf op pa fun t l => h' (f t) l
  obtain ⟨X, x1, x2, J, J', x3⟩ := b F r D ε B m
  obtain ⟨_, _, ρ₁, -, m, -⟩ := m
  have i := ci_inj t (fun γ => ci_span (m γ).2.2 x1) x2
  obtain ⟨σ, s, ρ', w₀, w, -⟩ := W A a g (η'.comp a) ca og pg fun t l => h' (a t) l
  have ev : ∀ i, ∀ z ∈ D i, ∀ᶠ x in 𝓝 (1 : A), σ x i = i ∧ s x i z = z := fun i z n => ((w₀ i).2 z n).1.mem_nhds ⟨by rw [map_one]; rfl, by
    have := ((w₀ i).2 z n).2 1 1
    rw [mul_one, map_one, Equiv.Perm.one_apply] at this
    exact (s 1 i).injective this.symm⟩
  filter_upwards [eventually_all.2 fun i => ev i 0 (zero_mem _), eventually_all.2 fun i => (eventually_all_finset J').2 fun z _ => eventually_imp_distrib_left.2 (ev i z),
    (eventually_all_finset J).2 fun z _ => oφ z] with x e1 e2 e3 ρ sy l l' e
  have y := (w x).1
  rw [show σ x = 1 from Equiv.ext fun i => (e1 i).1] at y
  refine β.injective ((i ((x3 _ _ _ _ _ sy y e3 (fun i z n k => (e2 i z n k).2) (β l) (β l') (by rw [hβ, hβ, e])).trans (LinearMap.congr_fun (ci_span (w x).2.2 x1) _).symm)).trans (h₂ _ _))
theorem ci_res {O : Type} [Group O] [TopologicalSpace O] {ψ : O →* ℂ_[p]} {H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])} (hH : ∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ d x, l (MulAut.conjNormal d x) = ψ d * l x)
    {c} (m : c ∈ IR.ContinuousTwistedCocycles ψ) : c ∘ Subtype.val ∈ H := (Submodule.span_le (p := H.comap (LinearMap.funLeft _ _ Subtype.val))).2 (fun c m => (hH _).2
  ⟨⟨m.1.comp continuous_subtype_val, fun x y => (m.2 x y).trans (by rw [show ψ x = 1 from x.2, one_mul]; rfl), by simp⟩, fun d x => by
    have := m.2 (MulAut.conjNormal d x).1 d
    rw [show ψ _ = 1 from (MulAut.conjNormal d x).2, one_mul, show (MulAut.conjNormal d x).1 * d = d * x by simp, m.2, add_comm] at this
    exact (add_right_cancel this).symm⟩) m
theorem rigid_character_of_hasConjugateTails (lc : LC) [IsAlgClosed Ω] {B : Finset Ω} {h : Ge (adjoin (Qb p) (B : Set Ω)) →* Y.Q} (gh : HyperbolicCurves.IsProPCurveGroup p ∅ h) [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [IsAlgClosure K κ]
    {ι : κ →+* Qb p} {j : Y.Q →* E} {π : E →* (κ ≃ₐ[K] κ)} (jc : Continuous j) (ji : Function.Injective j) (pc : Continuous π) (pk : π.ker = j.range)
    (lo : ∀ γ : RingAut Ω, (∀ z ∈ B, γ z = z) → (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) → ∃ e, ringAutActsAs ι h j π γ e) (mt : CyclicLayersMotivic j π)
    (O : OpenSubgroup Y.Q) (ψ : O.toSubgroup →* ℂ_[p]) (o : IsOpen (ψ.ker : Set O.toSubgroup)) (u₀ : Ge _) (d₀ : O.toSubgroup) (hu : h u₀ = d₀) {m : ℕ} (pr : IsPrimitiveRoot (ψ d₀) (p ^ (m + 1)))
    (pq : ∀ x, ψ x ^ p ^ (m + 1) = 1) (C : IntermediateField (Qb p) Ω) (hC : ∀ z, z ∈ C ↔ ∀ u, h u ∈ ψ.ker.map O.toSubgroup.subtype → u.1 z = z)
    (tc : ∀ Γ : Set (RingAut Ω), (∀ γ : RingAut Ω, (∀ z ∈ B, γ z = z) → (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) →
      (∀ c : Qb p, c ^ p ^ (m + 1) = 1 → γ (algebraMap _ Ω c) = algebraMap _ Ω c) → ActsByRelation h γ Eq → γ ∈ Γ) → HasConjugateTails Γ C u₀.1.toRingEquiv m (O.toSubgroup.index * (2 * Y.g - 2))) : ActAlikeOnCohomology ι h j π O.toSubgroup ψ := by
  classical
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have al := gh.1.2.2.2.1
  have hs := gh.2.2.1
  have : TotallySeparatedSpace (κ ≃ₐ[K] κ) := ⟨krullTopology_isTotallySeparated⟩
  have := totallyDisconnectedSpace_of_extension₂ jc ji pc pk
  have : j.range.Normal := pk ▸ inferInstance
  have o' : IsOpen (ψ.ker.map O.toSubgroup.subtype : Set Y.Q) := O.isOpen.isOpenMap_subtype_val _ o
  have l₀ : IsLocallyConstant ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
    ((o.preimage (continuous_const_mul t⁻¹)).eventually_mem (by simp)).mono fun s => ψ.eq_iff.2
  have q1 : 1 < p ^ (m + 1) := Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt
  have t1 : (ψ d₀)⁻¹ * ψ d₀ = 1 := inv_mul_cancel₀ (pr.ne_zero (NeZero.ne _))
  have hn : ∀ d, ∃ n : ℕ, ψ d = (ψ d₀)⁻¹ ^ n := fun d => let ⟨n, _, e⟩ := pr.inv.eq_pow_of_pow_eq_one (pq d); ⟨n, e.symm⟩
  obtain ⟨cv, Δ, H, η, τ, Φ, hΔ, hH, hη, inj, eq, rg, sy⟩ := character_part_on_group_and_curve gh O ψ o C hC _ d₀ t1 hn
  obtain ⟨k, kc, ke⟩ := e1_kap jc ji
  have kj : ∀ e y z, j z = e * j y * e⁻¹ ↔ z = k e y := fun e y z => by rw [← ke, ji.eq_iff]
  obtain ⟨W, χ, w1, w2, w3, w4, w5⟩ := ci_grp jc ji (fun c => AbsoluteGrothendieck.NodalSurfaceGroup.as_center (fun N o _ => Y.pro ⟨N, o⟩) (isProPSurfaceGroup_surfaceSystem_top Y.sf)) _ ψ o'
  have wΔ : ∀ e ∈ W, e ∈ Δ.comap k := fun e n => (hΔ _).2 ⟨kc.comp (Continuous.prodMk_right e), fun x => by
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
  obtain ⟨g, ρ, g1, g2, rc, re⟩ := ci_act gh ((MonoidHom.fst _ _).comp A.subtype) (fun x => x.2.2.1) (fun x => x.2.2.2.imp fun _ o => o.1) fun z => (lk z).comp_continuous c1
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
    have n : ρ x ∈ Δ := (hΔ _).2 ⟨rc.comp (Continuous.prodMk_right x), fun y => by
      obtain ⟨z, z1, z2⟩ := b y trivial
      exact ⟨z * y, eq_mul_inv_iff_mul_eq.1 z2, by rw [map_mul, show ψ z = 1 from z1, one_mul]⟩⟩
    refine (re x _).2 fun y c hc y' z z' e1 e2 e3 e4 => ?_
    subst e1
    have kk : ∀ (α : Δ) (z : O.toSubgroup), z.1 = α.1 y' → z ∈ ψ.ker := fun α z e => by
      obtain ⟨w, w1, w2⟩ := ((hΔ _).1 α.2).2 y'
      exact Subtype.ext (w1.trans e.symm) ▸ w2.trans e4
    obtain ⟨l, hl⟩ : ∃ l, η ⟨_, x.2.1⟩ l = ⟨_, ci_res hH hc⟩ := ⟨η ⟨_, x.2.1⟩⁻¹ _, by rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one η, End.one_apply]⟩
    have i1 := hη ⟨_, n⟩ l ⟨y', e4⟩ ⟨z, kk ⟨_, n⟩ z e2.symm⟩ e2.symm
    have i2 := hη ⟨_, x.2.1⟩ l ⟨y', e4⟩ ⟨z', kk ⟨_, x.2.1⟩ z' ((kj _ _ _).1 e3)⟩ ((kj _ _ _).1 e3)
    rw [a _ (sy ⟨_, n⟩ _ _ (g1 x) ((re x _).2 fun _ => rfl) ((re x⁻¹ _).2 fun _ => by rw [map_inv])) l _ (eq _ l), hl] at i1
    rw [hl] at i2
    exact i1.trans i2.symm
  by_cases H0 : H = ⊥
  · exact .of_forall fun _ _ _ _ _ _ => by subst H0; exact Subsingleton.elim _ _
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p (Qb p)
  replace hζ := (hζ (m + 1)).1
  obtain ⟨L, B₀, hL, zL, bL, _, iL⟩ := ci_fld gh jc ji pc pk lo W (algebraMap _ Ω (ζ (m + 1)))
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois L Ω := {}
  have gl := fun γ : Ω ≃ₐ[L] Ω => (iL γ.toRingEquiv).1 fun z n => γ.commutes ⟨z, n⟩
  obtain ⟨f, fc, hf⟩ := ci_loc gh jc ji pc pk L fun γ => ⟨(gl γ).1, (gl γ).2.2.2.imp fun _ o => o.2⟩
  have fW : ∀ γ, f γ ∈ W.toSubgroup := fun γ => let ⟨e, a, b⟩ := (gl γ).2.2.2; ringAutActsAs_unique ji pk hs b (hf γ) ▸ a
  obtain ⟨π', -, p1, p2, -⟩ := ci_act gh (ciF L Ω) (fun γ => (gl γ).1) (fun γ => (hf γ).1.imp fun _ o => o.1) e1_gal
  have uc : ∀ (u : Ge (adjoin (Qb p) (B : Set Ω))) (c : Qb p), u.1 (algebraMap _ Ω c) = algebraMap _ Ω c := fun u c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap c)
  have ug : ∀ u : Ge (adjoin (Qb p) (B : Set Ω)), (∀ z ∈ L, u.1 z = z) → ∃ γ : Ω ≃ₐ[L] Ω, γ.toRingEquiv = u.1.toRingEquiv ∧ f γ = j (h u) := fun u n =>
    ⟨.ofRingEquiv (f := u.1.toRingEquiv) fun z => n z z.2, rfl, ringAutActsAs_unique ji pk hs (hf _) (ci_ge pk u)⟩
  have uo : ∀ u, h u ∈ O.toSubgroup → ∀ z ∈ L, u.1 z = z := fun u n =>
    (iL u.1.toRingEquiv).2 ⟨fun z o => u.1.commutes ⟨z, subset_adjoin _ _ o⟩, fun c => uc u _, uc u _, _, (w2 _).2 n, ci_ge pk u⟩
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
  refine ci_core Y.odd (fun e : Δ.comap k => π e) (η.comp (k.subgroupComap Δ)) ι (fun i => cl ▸ mt O ψ (Δ.comap k) H _ l₀
      (fun e => (hΔ _).trans (by simp only [kj]; exact and_iff_right (kc.comp (Continuous.prodMk_right e)))) hH (fun v l q q' n => hη _ l q q' ((kj _ _ _).1 n)) H0 i)
    (f.codRestrict _ fΔ) π' (fun γ => τ ⟨_, fΔ γ⟩) Φ (fc.subtype_mk _) p2 (fun γ => pg (hf γ).1 (p1 γ)) inj r1 (fun γ => eq _)
    (fun η' e => lc p Ω L B₀ (fun _ => C) y ⟨_, zL⟩ d m _ _ (fun γ => π' γ) (fun γ => τ ⟨_, fΔ γ⟩) η' Y.odd hL hY cv y0 (yq ▸ y'.2) z1 pr.inv
      (funext fun c => (algebraMap _ Ω).injective ((p1 d c).symm.trans ((DFunLike.congr_fun d1 _).trans (uc u₀ c)))) dy
      (fun γ => ⟨sy ⟨_, fΔ γ⟩ _ _ (p1 γ) (xr γ) (by have := xr γ⁻¹; rw [map_inv, map_inv] at this; exact this), e γ⟩) ?_ ?_ (d1 ▸ tc _ fun γ a b c x => ?_))
    (((MonoidHom.snd _ _).comp A.subtype).codRestrict _ fun x => x.2.1) g _ (continuous_subtype_val.snd.subtype_mk _) g2 (fun x => pg x.2.2.2 (g1 x))
    fun z => ((lk z).comp_continuous c1).eventually_eq 1
  · have := Y.sf.1
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite (by omega)
  · rw [← r1, LinearMap.finrank_range_of_inj inj]
    exact ci_rk Y O ψ l₀.continuous d₀ (pr.ne_one q1) H hH
  · obtain ⟨e, r⟩ := lo γ a b
    refine ⟨.ofRingEquiv (f := γ) fun z => (iL γ).2 ⟨a, b, c _ hζ.pow_eq_one, e, w4 e (hs.forall.2 fun u => ?_), r⟩ z z.2, rfl⟩
    obtain ⟨v, v1, v2⟩ := x u
    obtain ⟨w, w1, w2⟩ := r.2 u
    obtain rfl : v = w := Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => (v1 z).trans (w1 z).symm))
    exact (congrArg j v2).trans w2
theorem ci_of (en : CurveOfCurveAtOnePlace) (fr : TowerFrameLemma) (ob : OneOrbitDistinctCharacters) (lc : LC) : TailsGiveRigidCharacters := by
  intro p _ Y T v D x a1 a2 a3 a4 a5 K κ E _ _ _ _ _ _ _ _ _ _ N ι j π jc ji pc ps pk md ln oy ch mt
  classical
  obtain ⟨Ω, _, _, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra T.KK Ω) (_ : Algebra (Qb p) Ω), IsScalarTower (Qb p) T.KK Ω ∧ IsAlgClosed Ω ∧ Algebra.IsAlgebraic T.KK Ω :=
    ⟨AlgebraicClosure T.KK, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : IsAlgClosure T.KK Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨⟨B, hB⟩, hN, nm⟩ := id md
  let ε := IsScalarTower.toAlgHom (Qb p) T.KK Ω
  have bN : ∀ z ∈ B, z ∈ N := fun z o => hB.ge (Subfield.subset_closure (.inl o))
  have cN : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N := fun c => hB.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  have e : adjoin (Qb p) (B : Set T.KK) = fx _ T.af ⊤ := hN ▸ le_antisymm (adjoin.mono _ _ _ bN) (adjoin_le_iff.2 (hB.le.trans ((Subfield.closure_le (t := (adjoin (Qb p) (B : Set T.KK)).toSubfield)).2
    (Set.union_subset (subset_adjoin _ _) (by rintro _ ⟨c, rfl⟩; exact IntermediateField.algebraMap_mem _ _))) :))
  have hM : ∀ y, y ∈ adjoin (Qb p) (B.image ε : Set Ω) ↔ ∃ z, ε z = y ∧ ∀ q, T.af q z = z := fun y => by
    rw [Finset.coe_image, ← adjoin_map, e, IntermediateField.mem_map]
    exact exists_congr fun z => and_comm.trans (and_congr_right fun _ => tower_mem_fixedField_top_iff T z)
  obtain ⟨h, gh, he, hf⟩ := ci_tw Y T a1 Ω _ hM
  replace he : ∀ s z, ε (T.af (h s) z) = s.1 (ε z) := he
  have xr : ∀ (γ : RingAut Ω) (τ : RingAut T.KK) (R : Y.Q → Y.Q → Prop), (∀ z, γ (ε z) = ε (τ z)) → (∀ d, ∃ d', R d d' ∧ ∀ z, τ (T.af d z) = T.af d' (τ z)) → ActsByRelation h γ R := fun γ τ R a b u => by
    obtain ⟨d, r, b⟩ := b (h u)
    let s : RingAut Ω := γ * u.1.toRingEquiv * γ⁻¹
    have s1 : ∀ z, s (γ z) = γ (u.1 z) := fun z => congrArg (fun x => γ (u.1 x)) (γ.symm_apply_apply z)
    have s2 : ∀ z, s (ε z) = ε (T.af d z) := τ.surjective.forall.2 fun z => by rw [← a, s1, ← he, a, b]
    let w : Ge (adjoin (Qb p) (B.image ε : Set Ω)) := ⟨.ofRingEquiv (f := s) fun z => by
      obtain ⟨y, y1, y2⟩ := (hM z).1 z.2
      exact (congrArg s y1).symm.trans ((s2 y).trans ((congrArg ε (y2 d)).trans y1)), AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩
    exact ⟨w, s1, T.inj (RingEquiv.ext fun z => ε.injective ((s2 z).symm.trans (he w z).symm)) ▸ r⟩
  have lo : ∀ γ : RingAut Ω, (∀ z ∈ B.image ε, γ z = z) → (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) → ∃ e, ringAutActsAs ι h j π γ e := fun γ a b => by
    let s : Ω ≃ₐ[N] Ω := .ofRingEquiv (f := γ) fun z => (hB.le.trans ((Subfield.closure_le (t := RingHom.eqLocusField ((γ : Ω →+* Ω).comp ε.toRingHom) ε.toRingHom)).2
      (Set.union_subset (fun z o => a _ (Finset.mem_image_of_mem _ o)) (by rintro _ ⟨c, rfl⟩; exact (congrArg γ (ε.commutes _)).trans ((b c).trans (ε.commutes _).symm))))) z.2
    have r : ∀ z, γ (ε z) = ε (s.restrictNormal T.KK z) := fun z => (s.restrictNormal_commutes T.KK z).symm
    obtain ⟨e, e1, e2⟩ := ln (s.restrictNormal T.KK)
    obtain ⟨g, hg⟩ := ci_cst γ b
    refine ⟨e, ⟨g, hg, fun y => (algebraMap _ Ω).injective (by rw [← hg, ← ε.commutes, ← ε.commutes, r, e1])⟩, xr γ (s.restrictNormal T.KK).toRingEquiv _ r fun d => ?_⟩
    obtain ⟨d', o⟩ := pk.le (π.normal_ker.conj_mem _ (pk.ge ⟨d, rfl⟩) e)
    exact ⟨d', o, e2 d d' o⟩
  obtain ⟨t, rt, tk, -⟩ := (fr p Y T v D x a1 a2 a3 a4 a5 oy).2.2 ⊤ fun q => ⟨q, trivial, fun a _ => by simp⟩
  refine en p Y.g K κ Ω Y.Q E _ ι h j π Y.a Y.b Y.odd Y.sf gh jc ji pc ps pk ⟨_, lo⟩ t rt fun S o => ?_
  obtain ⟨O, le, l₀, n, c, bl⟩ := ob p Y T v D x a1 a2 a3 a4 a5 N md oy ch S fun q => let ⟨s, a, b⟩ := o.ge ⟨q, rfl⟩; ⟨s, a, tk.le (t.eq_iff.1 b.symm)⟩
  refine ⟨O, le, l₀, n, c, fun l hl d => (bl l hl d).mono fun m ⟨θ, ψ, t1, t2, d, m', pr, pq, tc⟩ => ⟨θ, ψ, t1, t2, ?_⟩⟩
  obtain ⟨u, hu⟩ := gh.2.2.1 d
  refine rigid_character_of_hasConjugateTails lc gh jc ji pc pk lo mt O ψ (isOpen_ker_of_eq_primitiveRoot_pow_appr hl t1 t2) u d hu pr (DFunLike.congr_fun pq) ((fx _ T.af (ψ.ker.map O.toSubgroup.subtype)).map ε) (fun z => ⟨?_, fun a => ?_⟩)
    fun Γ a => hasConjugateTails_map ε (fun τ b => ?_) (fun _ => IntermediateField.mem_map _) (fun z => hu ▸ (he u z).symm) tc
  · rintro ⟨z, a, rfl⟩ s b
    exact (he s z).symm.trans (congrArg ε ((tower_mem_fixedField_iff T _ z).1 a _ b))
  · obtain ⟨z, rfl⟩ := hf z fun s b => a s (b ▸ one_mem _)
    exact ⟨z, (tower_mem_fixedField_iff T _ z).2 (gh.2.2.1.forall.2 fun s b => ε.injective ((he s z).trans (a s b))), rfl⟩
  · obtain ⟨b, c⟩ := b
    have r : ∀ z, IsAlgClosure.equivOfEquiv Ω Ω τ (ε z) = ε (τ z) := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω τ
    refine ⟨_, a _ (Finset.forall_mem_image.2 fun z o => by rw [r, b z (bN z o)]) (fun c => by rw [← ε.commutes, r, b _ (cN c)])
      (fun z o => by rw [← ε.commutes, r, ci_mu Y T a1 τ (fun c => b _ (cN c)) c o]) (xr _ τ _ r fun d => ⟨d, rfl, DFunLike.congr_fun (c d).eq⟩), r⟩
end ProPGrothendieck.CurveTowers.M
