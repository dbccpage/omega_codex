import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.E
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Module
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.M (ciF ci_core ci_res ci_cst)
open ProPGrothendieck.CurveTowers.A (actsAsExtensionElement actsAsExtensionElement_galois actsAsExtensionElement_unique)
theorem ci_rad {Ω : Type} [Field Ω] {L : Subfield Ω} {y : Ω} {ζ : L} {q : ℕ} [NeZero q] (y0 : y ≠ 0) (yq : y ^ q ∈ L) (z : IsPrimitiveRoot ζ q) (γ : RingAut Ω) (a : ∀ z ∈ L, γ z = z) :
    ∃ n : ℕ, γ y = ζ ^ n * y := by
  obtain ⟨n, -, e⟩ := (z.map_of_injective (f := L.subtype) L.subtype.injective).eq_pow_of_pow_eq_one (ξ := γ y / y) (by rw [div_pow, ← map_pow, a _ yq, div_self (pow_ne_zero _ y0)])
  exact ⟨n, (div_eq_iff y0).1 e.symm⟩
theorem ci_of (sq : CenterlessWithSurfaceGroupLayers) (pcc : ProPQuotientCocyclesPass) (lc : CurveTowers.M.LC) : TailsGiveRigidCharacters₂ := by
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h hp gn gh K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji pc _ pk lo mt
  obtain ⟨zc, sf⟩ := sq p g Ω P M h hp gn gh
  replace zc : ∀ c : P, (∀ s, s * c = c * s) → c = 1 := fun c a => zc.le (Subgroup.mem_center_iff.2 a)
  obtain ⟨B, rfl, lo⟩ := ci_lo gh.1 pk lo
  refine ⟨B, rfl, fun O ψ ⟨L, B₀, y, ζ, u₀, o₀, m, bB, hL, uo, y0, yq, z1, dy, pr, ky, tc⟩ => ?_⟩
  classical
  obtain ⟨a₀, b₀, sf⟩ := sf O p Fact.out
  generalize hd : (⟨_, o₀⟩ : O.toSubgroup) = d₀ at pr
  have hu : h u₀ = d₀ := congrArg Subtype.val hd
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have al := gh.1.2.2.2.1
  have hs := gh.2.2.1
  have := compactSpace_Ge (adjoin (Qb p) (B : Set Ω))
  have : TotallySeparatedSpace (κ ≃ₐ[K] κ) := ⟨krullTopology_isTotallySeparated⟩
  have := totallyDisconnectedSpace_of_extension₂ jc ji pc pk
  have : j.range.Normal := pk ▸ inferInstance
  have bL : ∀ z ∈ B, z ∈ L := fun z n => hL.ge (Subfield.subset_closure (.inl (bB n)))
  have cL : ∀ c : ℚ_[p], algebraMap (Qb p) Ω (algebraMap _ _ c) ∈ L := fun c => hL.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  have uc : ∀ (u : Ge (adjoin (Qb p) (B : Set Ω))) (c : Qb p), u.1 (algebraMap _ Ω c) = algebraMap _ Ω c := fun u c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap c)
  have k0 : ∀ u, h u ∈ ψ.ker.map O.toSubgroup.subtype ↔ h u ∈ O.toSubgroup ∧ u.1 y = y := fun u =>
    ⟨fun ⟨⟨x, n⟩, a, b⟩ => by subst b; exact ⟨n, (ky u n).1 a⟩, fun ⟨n, a⟩ => ⟨⟨_, n⟩, (ky u n).2 a, rfl⟩⟩
  have k1 : ∀ u v (a : h u ∈ O.toSubgroup) (b : h v ∈ O.toSubgroup), u.1 y = v.1 y → ψ ⟨_, a⟩ = ψ ⟨_, b⟩ := fun u v a b e => ψ.eq_iff.2 (by
    have n : h (v⁻¹ * u) ∈ O.toSubgroup := by rw [map_mul, map_inv]; exact mul_mem (inv_mem b) a
    exact (congrArg ψ (Subtype.ext (by simp))).trans ((ky _ n).2 (v.1.symm_apply_eq.2 e)))
  have hy : ∀ u, h u ∈ ψ.ker.map O.toSubgroup.subtype ↔ ∀ z ∈ adjoin (Qb p) (insert y (L : Set Ω)), u.1 z = z := fun u => (k0 u).trans
    ⟨fun ⟨a, b⟩ => (adjoin_le_iff (T := (RingHom.eqLocusField u.1.toRingEquiv.toRingHom (RingHom.id Ω)).toIntermediateField (uc u))).2 (Set.insert_subset b ((uo u).1 a)),
      fun a => ⟨(uo u).2 fun z n => a z (subset_adjoin _ _ (.inr n)), a y (subset_adjoin _ _ (.inl rfl))⟩⟩
  generalize hY : adjoin (Qb p) (insert y (L : Set Ω)) = C at hy tc
  have o' : IsOpen (ψ.ker.map O.toSubgroup.subtype : Set P) := (gh.2.1.isClosedMap.isQuotientMap gh.2.1 hs).isOpen_preimage.1 (by
    convert (O.isOpen.preimage gh.2.1).inter ((isOpen_stabilizer_algEquiv _ y).preimage continuous_subtype_val) using 1
    exact Set.ext k0)
  have o : IsOpen (ψ.ker : Set O.toSubgroup) := by
    convert o'.preimage (continuous_subtype_val (p := (· ∈ O.toSubgroup))) using 1
    exact Set.ext fun x => (Subgroup.mem_map_iff_mem O.toSubgroup.subtype_injective).symm
  have l₀ : IsLocallyConstant ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
    ((o.preimage (continuous_const_mul t⁻¹)).eventually_mem (by simp)).mono fun s => ψ.eq_iff.2
  have dn : ∀ n : ℕ, (u₀ ^ n).1 y = ζ ^ n * y := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ', Subgroup.coe_mul, AlgEquiv.mul_apply, i, map_mul, dy, map_pow, (uo _).1 o₀ _ ζ.2, pow_succ, mul_assoc]
  have pq : ∀ x, ψ x ^ p ^ (m + 1) = 1 := fun ⟨x, n⟩ => by
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨r, e⟩ := ci_rad y0 yq z1 u.1.toRingEquiv ((uo u).1 n)
    rw [k1 u (u₀ ^ r) n (map_pow h _ _ ▸ pow_mem o₀ r) (e.trans (dn r).symm), show (⟨h (u₀ ^ r), _⟩ : O.toSubgroup) = d₀ ^ r from Subtype.ext (by simp [hu]), map_pow, pow_right_comm, pr.pow_eq_one, one_pow]
  have q1 : 1 < p ^ (m + 1) := Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt
  have t1 : (ψ d₀)⁻¹ * ψ d₀ = 1 := inv_mul_cancel₀ (pr.ne_zero (NeZero.ne _))
  have hn : ∀ d, ∃ n : ℕ, ψ d = (ψ d₀)⁻¹ ^ n := fun d => let ⟨n, _, e⟩ := pr.inv.eq_pow_of_pow_eq_one (pq d); ⟨n, e.symm⟩
  obtain ⟨cv, Δ, H, η, τ, Φ, hΔ, hH, hη, inj, eq, rg, sy⟩ := part_cut_out_by_character_on_group_and_curve gh O ψ o C (hY ▸ adjoin.mono _ _ _ fun z n => .inr (bL z n)) hy _ d₀ t1 hn
  obtain ⟨k, kc, ke⟩ := e1_kap jc ji
  have kj : ∀ e y z, j z = e * j y * e⁻¹ ↔ z = k e y := fun e y z => by rw [← ke, ji.eq_iff]
  have nr : ∀ {A : Type} [Group A] [TopologicalSpace A] (ρ : A →* MulAut P), (Continuous fun z : A × P => ρ z.1 z.2) → ∀ᶠ x in 𝓝 1, ρ x ∈ Δ := fun ρ rc =>
    (isCompact_univ.eventually_forall_of_forall_eventually (P := fun x y => ρ x y * y⁻¹ ∈ ψ.ker.map O.toSubgroup.subtype) fun y _ =>
      (o'.preimage (rc.mul continuous_snd.inv)).mem_nhds (by simp)).mono fun x b => (hΔ _).2 ⟨rc.comp (Continuous.prodMk_right x), fun y => by
      obtain ⟨z, z1, z2⟩ := b y trivial
      exact ⟨z * y, eq_mul_inv_iff_mul_eq.1 z2, by rw [map_mul, show ψ z = 1 from z1, one_mul]⟩⟩
  let W : OpenSubgroup E := ⟨Δ.comap k, Subgroup.isOpen_of_mem_nhds _ (nr k kc)⟩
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
  obtain ⟨t, ρ, g1, g2, rc, re⟩ := ci_act gh ((MonoidHom.fst _ _).comp A.subtype) (fun x => x.2.2.1) (fun x => x.2.2.2.imp fun _ o => o.1) fun z => (lk z).comp_continuous c1
  replace re : ∀ (a : A) c, ActsByRelation h a.1.1 c ↔ ∀ y, c y (ρ a y) := re
  have pg : ∀ {γ e} {g : RingAut (Qb p)}, ExtendsImageOnConstants ι π γ e → (∀ c, γ (algebraMap _ Ω c) = algebraMap _ Ω (g c)) → ∀ z, ι (π e z) = g (ι z) := fun a b z =>
    (algebraMap _ Ω).injective ((((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 a).2 z).trans (b _))
  suffices ∀ᶠ x : A in 𝓝 1, ∀ r, AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => C) (t x) 1 (fun _ => x.1.1) r → ∀ l l', Φ l' = r (Φ l) → l' = η ⟨_, x.2.1⟩ l by
    obtain ⟨V, w, s⟩ := (mem_nhds_induced _ _ _).1 (this.and (nr ρ rc))
    obtain ⟨W₁, w₁, W₂, w₂, s'⟩ := mem_nhds_prod_iff.1 w
    obtain ⟨S, -, s₁⟩ := bs.mem_iff.1 w₁
    obtain ⟨W', s₂, v, i⟩ := mem_nhds_iff.1 w₂
    obtain ⟨U, s₃⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one v i
    refine ⟨S ∪ B, U.toOpenSubgroup ⊓ W, fun γ e eu f pa => ?_⟩
    let x : A := ⟨(γ, e), eu.2, fun z o => f z (Finset.mem_union_right _ o), pa⟩
    obtain ⟨a, n⟩ := s (a := x) (s' ⟨s₁ fun z o => f z (Finset.mem_union_left _ o), s₂ (s₃ eu.1)⟩)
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
  have := ci_alg L bL cL
  have gl : ∀ γ : Ω ≃ₐ[L] Ω, ∀ z ∈ L, γ z = z := fun γ z n => γ.commutes ⟨z, n⟩
  have gb := fun γ z n => gl γ z (bL z n)
  obtain ⟨f, fc, hf⟩ := ci_loc gh jc ji pc pk zc L fun γ => ⟨gb γ, lo γ.toRingEquiv (gb γ) fun c => gl γ _ (cL c)⟩
  obtain ⟨π', -, p1, p2, -⟩ := ci_act gh (ciF L Ω) gb (fun γ => (hf γ).1.imp fun _ o => o.1) e1_gal
  obtain ⟨d, d1, d2⟩ : ∃ γ : Ω ≃ₐ[L] Ω, γ.toRingEquiv = u₀.1.toRingEquiv ∧ f γ = j (h u₀) :=
    ⟨.ofRingEquiv (f := u₀.1.toRingEquiv) fun z => (uo _).1 o₀ z z.2, rfl, actsAsExtensionElement_unique ji pk zc hs (hf _) (actsAsExtensionElement_galois pk u₀)⟩
  rw [hu] at d2
  have xr : ∀ γ : Ω ≃ₐ[L] Ω, ActsByRelation h γ.toRingEquiv fun y z => z = k (f γ) y := fun γ => by simpa only [kj] using (hf γ).2
  have fΔ : ∀ γ, f γ ∈ Δ.comap k := fun γ => (hΔ _).2 ⟨kc.comp (Continuous.prodMk_right _), fun ⟨x, n⟩ => by
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨v, v1, v2⟩ := xr γ u
    replace v1 : ∀ z, v.1 (γ z) = γ (u.1 z) := v1
    have vl : ∀ z ∈ L, v.1 z = z := fun z a => by have := v1 z; rwa [(uo u).1 n z a, gl γ z a] at this
    obtain ⟨r, e⟩ := ci_rad y0 yq z1 u.1.toRingEquiv ((uo u).1 n)
    obtain ⟨s, e'⟩ := ci_rad y0 yq z1 γ.toRingEquiv (gl γ)
    replace e : u.1 y = ζ ^ r * y := e
    replace e' : γ y = ζ ^ s * y := e'
    have := v1 y
    rw [e, map_mul, e', map_mul, vl _ (pow_mem ζ.2 _), gl γ _ (pow_mem ζ.2 _), mul_left_comm, ← e] at this
    exact ⟨⟨_, (uo v).2 vl⟩, v2, k1 _ _ _ _ (mul_left_cancel₀ (pow_ne_zero _ fun a => z1.ne_zero (NeZero.ne _) (Subtype.ext a)) this)⟩⟩
  have r1 := rg ⟨_, fΔ d⟩ fun q => ji (by rw [ke, d2, map_mul, map_mul, map_inv])
  have cl : Subfield.closure (Set.range ψ) = Subfield.closure {(ψ d₀)⁻¹} := le_antisymm
    (Subfield.closure_le.2 (by rintro _ ⟨q, rfl⟩; obtain ⟨n, e⟩ := hn q; rw [e]; exact pow_mem (Subfield.subset_closure (Set.mem_singleton _)) _))
    (Subfield.closure_le.2 (by rintro _ rfl; exact inv_mem (Subfield.subset_closure ⟨_, rfl⟩)))
  have nn : O.toSubgroup.index * (2 * g - 2) = 2 * (O.toSubgroup.index * (g - 1) + 1) - 2 := by
    rw [show 2 * g - 2 = 2 * (g - 1) by omega, Nat.mul_left_comm]
    omega
  rw [← d1, show {γ : RingAut Ω | ∀ z ∈ L, γ z = z} = Set.range fun γ : Ω ≃ₐ[L] Ω => γ.toRingEquiv from
    Set.ext fun γ => ⟨fun a => ⟨.ofRingEquiv (f := γ) fun z => a z z.2, rfl⟩, fun ⟨s, e⟩ => e ▸ gl s⟩, nn] at tc
  refine ci_core hp (fun e : Δ.comap k => π e) (η.comp (k.subgroupComap Δ)) ι (fun i => cl ▸ mt O ψ (Δ.comap k) H _ l₀ ⟨_, MonoidHom.ext pq⟩
      (fun e => (hΔ _).trans (by simp only [kj]; exact and_iff_right (kc.comp (Continuous.prodMk_right e)))) hH (fun v l q q' n => hη _ l q q' ((kj _ _ _).1 n)) H0 i)
    (f.codRestrict _ fΔ) π' (fun γ => τ ⟨_, fΔ γ⟩) Φ (fc.subtype_mk _) p2 (fun γ => pg (hf γ).1 (p1 γ)) inj r1 (fun γ => eq _)
    (fun η' e => lc p Ω L B₀ (fun _ => C) y ζ d m _ _ (fun γ => π' γ) (fun γ => τ ⟨_, fΔ γ⟩) η' hp hL hY.symm cv y0 yq z1 pr.inv
      (funext fun c => (algebraMap _ Ω).injective ((p1 d c).symm.trans ((DFunLike.congr_fun d1 _).trans (uc u₀ c)))) ((DFunLike.congr_fun d1 y).trans dy)
      (fun γ => ⟨sy ⟨_, fΔ γ⟩ _ _ (p1 γ) (xr γ) (by have := xr γ⁻¹; rw [map_inv, map_inv] at this; exact this), e γ⟩) ?_ ?_ tc)
    (((MonoidHom.snd _ _).comp A.subtype).codRestrict _ fun x => x.2.1) t _ (continuous_subtype_val.snd.subtype_mk _) g2 (fun x => pg x.2.2.2 (g1 x))
    fun z => ((lk z).comp_continuous c1).eventually_eq 1
  · have := sf.1
    omega
  · have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
    rw [← r1, LinearMap.finrank_range_of_inj inj]
    exact ci_rank pcc hp sf ψ o pq d₀ (pr.ne_one q1) H hH
end ProPGrothendieck.MotivicMarkedExtensions.T1.E
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
theorem tailsGiveRigidCharacters_of : CenterlessWithSurfaceGroupLayers → ProPQuotientCocyclesPass → CurveTowers.M.LC → TailsGiveRigidCharacters₂ := E.ci_of
end ProPGrothendieck.MotivicMarkedExtensions.T1
