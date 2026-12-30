import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part04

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
theorem level_Nr_cocycle_eq (l : LayerWithFilledCusps h) (O : OpenSubgroup l.P) (ψ : O.toSubgroup →* ℂ_[p]) (o : IsOpen (ψ.ker : Set O.toSubgroup)) (ta : l.NontrivialAtCuspsWithTails B O.toSubgroup ψ) :
    l.ActionsRelatedNearOne ι j π fun f f' => ∀ c ∈ IR.ContinuousTwistedCocycles ψ, ∀ w (y z z' : O.toSubgroup), y = l.q w → z = l.q (f w) → z' = l.q (f' w) → ψ y = 1 → c z = c z' := by
  obtain ⟨iv, d, dO, m, s, y, C, pr, pq, fy, hC, tc⟩ := ta
  obtain ⟨-, ⟨C', 𝓙, mc⟩, -⟩ := l.fe
  obtain ⟨qc, on⟩ := (central_rootsOfUnity_inertia_properties gh hp).2.2.2 l
  obtain ⟨k1, k2, k3, -⟩ := central_rootsOfUnity_inertia_properties mc hp
  have hs := gh.2.2.1
  have ex : ∀ {u v : Ge (adjoin (Qb p) (B : Set Ω))}, (∀ z, u.1 z = v.1 z) → u = v := fun e => Subtype.ext (AlgEquiv.ext e)
  have up : ∀ u (n : h u ∈ l.O), ∃ v : Ge l.L, (∀ z, u.1 z = v.1 z) ∧ l.q ⟨h u, n⟩ = l.k v := fun u n =>
    ⟨⟨.ofRingEquiv (f := u.1.toRingEquiv) fun z => (l.lk.1 z).1 z.2 u n, AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩, fun _ => rfl, l.lk.2 _ _ _ fun _ => rfl⟩
  have dn : ∀ v : Ge l.L, ∃ (u : _) (n : h u ∈ l.O), (∀ z, u.1 z = v.1 z) ∧ l.q ⟨h u, n⟩ = l.k v := fun v => let ⟨u, a, b⟩ := on v; ⟨u, a, b, l.lk.2 _ _ _ b⟩
  obtain ⟨O', hO⟩ : ∃ O' : OpenSubgroup Q, ∀ x, x ∈ O'.toSubgroup ↔ ∃ n : x ∈ l.O.toSubgroup, l.q ⟨x, n⟩ ∈ O.toSubgroup :=
    ⟨⟨(O.toSubgroup.comap l.q).map l.O.toSubgroup.subtype, l.O.isOpen.isOpenMap_subtype_val _ (O.isOpen.preimage qc)⟩, fun x => ⟨by rintro ⟨w, a, rfl⟩; exact ⟨w.2, a⟩, fun ⟨n, a⟩ => ⟨⟨x, n⟩, a, rfl⟩⟩⟩
  have le : O'.toSubgroup ≤ l.O.toSubgroup := fun x n => ((hO x).1 n).1
  obtain ⟨q, cq, hq⟩ : ∃ q : O'.toSubgroup →* O.toSubgroup, Continuous q ∧ ∀ x n, (q x).1 = l.q ⟨x.1, n⟩ :=
    ⟨(l.q.comp (Subgroup.inclusion le)).codRestrict _ fun x => ((hO _).1 x.2).2, (qc.comp (continuous_inclusion le)).subtype_mk _, fun _ _ => rfl⟩
  have lf : ∀ (w : l.O.toSubgroup) (x : O.toSubgroup), x.1 = l.q w → ∃ a : O'.toSubgroup, a.1 = w ∧ q a = x := fun w x e => ⟨⟨w, (hO _).2 ⟨w.2, e ▸ x.2⟩⟩, rfl, Subtype.ext ((hq _ w.2).trans e.symm)⟩
  have qs : Function.Surjective q := fun x => by
    obtain ⟨v, e⟩ := mc.2.2.1 x.1
    obtain ⟨u, n, -, a⟩ := dn v
    exact (lf _ x (a.trans e).symm).imp fun _ => And.right
  have kk : ∀ x n, x ∈ (ψ.comp q).ker.map O'.toSubgroup.subtype ↔ l.q ⟨x, n⟩ ∈ ψ.ker.map O.toSubgroup.subtype := fun x n =>
    ⟨by rintro ⟨w, a, rfl⟩; exact ⟨q w, a, hq w n⟩, fun ⟨w, a, b⟩ => let ⟨c, e, f⟩ := lf _ w b; ⟨c, (congrArg ψ f).trans a, e⟩⟩
  have hC' : ∀ z, z ∈ C ↔ ∀ u, h u ∈ (ψ.comp q).ker.map O'.toSubgroup.subtype → u.1 z = z := fun z => (hC z).trans
    ⟨fun a u n => let ⟨v, b, c⟩ := up u (le (Subgroup.map_subtype_le _ n)); (b z).trans (a v (c ▸ (kk _ _).1 n)), fun a v n => let ⟨u, _, b, c⟩ := dn v; (b z).symm.trans (a u ((kk _ _).2 (c ▸ n)))⟩
  have o' : IsOpen ((ψ.comp q).ker : Set O'.toSubgroup) := o.preimage cq
  have : j.range.Normal := pk ▸ inferInstance
  obtain ⟨k, kc, ke⟩ := e1_kap jc ji
  obtain ⟨Δ, -, hΔ, -⟩ := exists_action_openSubgroup_preserving_character ∅ l.O l.q
  have hZ : ∀ e, e ∈ Δ.comap k ↔ ∀ x : l.O.toSubgroup, ∃ y : l.O.toSubgroup, y.1 = k e x ∧ l.q y = l.q x := fun e => (hΔ _).trans (and_iff_right ⟨kc.comp (Continuous.prodMk_right e), fun _ => .rfl⟩)
  have zx : ∀ {γ e}, actsAsExtensionElement ι h j π γ e → (e ∈ Δ.comap k ↔ ActsByRelation l.k γ Eq) := fun {γ e} r => (hZ e).trans ⟨fun a v => by
      obtain ⟨u, n, u1, u2⟩ := dn v
      obtain ⟨w, w1, w2⟩ := r.2 u
      obtain ⟨⟨_, n'⟩, rfl, b⟩ := a ⟨_, n⟩
      have e' : h w = k e (h u) := ji (w2.trans (ke _ _).symm)
      obtain ⟨t, t1, t2⟩ := up w (e' ▸ n')
      exact ⟨t, fun z => by rw [← t1, w1, u1], u2.symm.trans (b.symm.trans ((congrArg l.q (Subtype.ext e'.symm)).trans t2))⟩, fun a ⟨x, n⟩ => by
      obtain ⟨u, rfl⟩ := hs x
      obtain ⟨v, v1, v2⟩ := up u n
      obtain ⟨t, t1, t2⟩ := a v
      obtain ⟨w, n', w1, w2⟩ := dn t
      obtain ⟨w', a1, a2⟩ := r.2 u
      obtain rfl : w = w' := ex (γ.surjective.forall.2 fun z => by rw [w1, t1, a1, v1])
      exact ⟨⟨_, n'⟩, ji (a2.trans (ke _ _).symm), w2.trans (t2.symm.trans v2.symm)⟩⟩
  obtain ⟨u₀, n₀, ud, e₀⟩ := dn d
  obtain ⟨d₀, d1, d2⟩ := lf _ ⟨_, dO⟩ e₀.symm
  rw [← d2] at pr
  have l₀ : IsLocallyConstant (ψ.comp q) := (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
    ((o'.preimage (continuous_const_mul t⁻¹)).eventually_mem (by simp)).mono fun s => (ψ.comp q).eq_iff.2
  obtain ⟨S, U, al⟩ := cocycle_eq_of_conj_of_character_eq_one lc hp gh ka jc ji pc pk z₀ eJ lo mt O' (ψ.comp q) o' u₀ d₀ d1.symm pr (fun x => DFunLike.congr_fun pq (q x)) C hC' s.succ_ne_zero (fun H hH => by
      choose y' hy using fun i => qs (y i)
      have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
      have : CompactSpace O'.toSubgroup := isCompact_iff_compactSpace.1 O'.isClosed.isCompact
      obtain ⟨-, f, fs, hf, bj⟩ := exists_hom_bijOn_comp_Hc gh O' _ o' C hC'
      obtain ⟨-, f', -, hf', bj'⟩ := exists_hom_bijOn_comp_Hc mc O ψ o C hC
      refine finrank_eigenspace_le_succ _ l₀.continuous d₀ (pr.ne_one (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt)) y' {x | q x.1 = 1} (fun D c a b x => ?_) H
        fun c n => ⟨⟨(hH c n).1.1, (hH c n).1.2.1, fs.forall.2 fun t (e : q (f t).1 = 1) => ?_⟩, (hH c n).2⟩
      · obtain ⟨w, w1, w2⟩ := mem_closed_subgroup_of_free_generators_mem fy (D.map q) (cq.isClosedMap _ c) (fun i => ⟨_, a i, hy i⟩) (q x)
        have e : q (w⁻¹ * x) = 1 := by simp [w2]
        exact (mul_mem_cancel_left (inv_mem w1)).1 (b ⟨_, (congrArg ψ e).trans ψ.map_one⟩ e)
      · obtain ⟨c', c1, c2⟩ := bj'.2.2 (bj.1 (hH c n).1)
        obtain ⟨v, v1⟩ := AbsoluteGenusZero.exists_geometric_restriction_of_le (show l.L ≤ C from fun z n => (hC z).2 fun u _ => u.1.commutes ⟨z, n⟩) t
        obtain ⟨u, n', u1, u2⟩ := dn v
        have e' : f' t = 1 := Subtype.ext (Subtype.ext ((hf' t v v1).trans (u2.symm.trans ((congrArg l.q (Subtype.ext (hf t u fun z => (v1 z).trans (u1 z).symm).symm)).trans
          ((hq _ (le (f t).1.2)).symm.trans (congrArg Subtype.val e))))))
        refine (congrFun c2 t).symm.trans ((congrArg c' e').trans ?_)
        simpa using c1.2.1 1 1) (Δ.comap k) (by
      rw [show (Δ.comap k : Set E) = ⋂ x : l.O.toSubgroup, (k · x.1) ⁻¹' (Subtype.val '' {y | l.q y = l.q x}) from Set.ext fun e => (hZ e).trans (by
        rw [Set.mem_iInter]; exact forall_congr' fun x => exists_congr fun y => and_comm)]
      exact isClosed_iInter fun x => (l.O.isClosed.isClosedMap_subtype_val _ (isClosed_eq qc continuous_const)).preimage (kc.comp (Continuous.prodMk_left x.1)))
    (fun x n e a => (hZ _).2 fun w => by
      obtain ⟨t, t1, t2⟩ := (hZ e).1 a (⟨x, le n⟩⁻¹ * w * ⟨x, le n⟩)
      refine ⟨⟨x, le n⟩ * t * ⟨x, le n⟩⁻¹, ji ?_, by simp [t2, mul_assoc]⟩
      rw [ke, Subgroup.coe_mul, Subgroup.coe_mul, t1, map_mul, map_mul, ke]
      simp [mul_assoc]) (hs.forall.2 fun u a => by
      obtain ⟨v, v1, v2⟩ := k1 (u.1.restrictScalars _) ((zx (actsAsExtensionElement_galois pk u)).1 a)
      obtain ⟨w, n, w1, w2⟩ := dn v
      obtain rfl : w = u := ex fun z => (w1 z).trans (v1 z)
      exact (kk _ n).2 (w2 ▸ v2 ▸ one_mem _)) ud tc fun γ ⟨a, b, c⟩ => by
      obtain ⟨e, r⟩ := lo γ a b
      obtain ⟨e', r'⟩ := lo γ⁻¹ (fun z n => γ.symm_apply_eq.2 (a z n).symm) fun z => γ.symm_apply_eq.2 (b z).symm
      have i := actsAsExtensionElement_mul r r'
      rw [mul_inv_cancel] at i
      have i := actsAsExtensionElement_unique ji pk z₀ hs i (actsAsExtensionElement_galois pk 1)
      rw [map_one, map_one] at i
      obtain ⟨g, hg, -⟩ := r.1
      exact ⟨a, b, k2 γ g hg c ((zx r').1 (eq_inv_of_mul_eq_one_right i ▸ inv_mem ((zx r).2 c))) _, e, (zx r).2 c, r⟩
  refine ⟨S, U, fun γ e eu fx pa f f' xf hf c hc w y z z' e1 e2 e3 e4 => ?_⟩
  replace hc : Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := Submodule.span_induction (fun _ => id) ⟨continuous_const, by simp⟩
    (fun _ _ _ _ a b => ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩) (fun r _ _ a => ⟨a.1.const_smul r, fun u v => by simp only [Pi.smul_apply, a.2, smul_eq_mul]; ring⟩) hc
  have cj : ∀ a x x', ψ x' = 1 → x' * a = a * x → c x' = ψ a * c x := fun a x x' n e => by
    have := hc.2 x' a
    rw [n, e, hc.2] at this
    linear_combination -this
  obtain ⟨a, a1, rfl⟩ := lf _ _ e1
  obtain ⟨b, b1, rfl⟩ := lf _ _ e2
  obtain ⟨b', b2, rfl⟩ := lf _ _ e3
  obtain ⟨u, hu⟩ := hs w
  obtain ⟨v, v1, v2⟩ := al γ e eu fx pa u
  obtain ⟨v', w1, w2⟩ := xf u
  obtain rfl : v = v' := ex (γ.surjective.forall.2 fun z => (v1 z).trans (w1 z).symm)
  refine v2 (c ∘ q) ⟨⟨hc.1.comp (cq.comp continuous_subtype_val), fun x x' => (congrArg c (map_mul q _ _)).trans ((hc.2 _ _).trans (by rw [show ψ (q x) = 1 from x.2, one_mul]; rfl)), ?_⟩,
    fun a x => cj _ _ _ (MulAut.conjNormal a x).2 (by rw [← map_mul, ← map_mul]; simp)⟩ a b b' (hu.trans a1.symm) ((w2 w hu).trans b1.symm) (by rw [b2, a1, hf]) e4
  rintro x ⟨_, n, i⟩
  obtain ⟨V, pl, rfl⟩ := gh.2.2.2.2.2.le n
  obtain ⟨t, t1, t2⟩ := i
  obtain ⟨r, r1, r2⟩ := up t (t2 ▸ le x.1.2)
  have i : (q x).1 ∈ AbsoluteGenusZero.InertiaImage l.k V := ⟨r, fun z n => r1 z ▸ t1 z n, r2.symm.trans ((congrArg l.q (Subtype.ext t2)).trans (hq _ (le x.1.2)).symm)⟩
  change c (q x) = 0
  obtain i' | ⟨g, g1, g2⟩ := iv V pl
  · rw [show q x = 1 from Subtype.ext (i'.le i)]
    simpa using hc.2 1 1
  · exact mul_left_cancel₀ (sub_ne_zero.2 g2) (by linear_combination -cj g _ _ x.2 (Subtype.ext (k3 V pl _ i _ g1)))
theorem ci_of (lc : CurveTowers.M.LC) : OrdinaryTailsGiveRigidCharacters := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C₀ r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji pc _ pk eJ lo mt
  obtain ⟨T, hT, ka⟩ := fieldMapsAct_holds p Ω Q M C₀ r x h 𝓘 hp fe mc
  obtain ⟨B, tB, rfl, lo⟩ := exists_actsAsExtensionElement_of_fixes mc pk lo T hT
  have z₀ : ∀ c : Q, (∀ s, s * c = c * s) → c = 1 := mc.2.2.1.forall.2 fun u a => by
    obtain ⟨v, v1, v2⟩ := (central_rootsOfUnity_inertia_properties mc hp).1 (u.1.restrictScalars _) fun v => ⟨u * v * u⁻¹, fun z => congrArg (fun w => u.1 (v.1 w)) (u.1.symm_apply_apply z), by
      rw [map_mul, map_mul, ← a, map_inv, mul_inv_cancel_right]⟩
    rwa [← show v = u from Subtype.ext (AlgEquiv.ext v1)]
  refine ⟨B, fun z n => subset_adjoin _ _ n, fun l ob S rd => ?_⟩
  obtain ⟨O, le, l₀, n, c, bl⟩ := ob S rd
  exact ⟨O, le, l₀, n, c, fun a ha d => (bl a ha d).mono fun m ⟨θ, ψ, t1, t2, ta⟩ => ⟨θ, ψ, t1, t2,
    level_Nr_cocycle_eq lc hp mc (fun γ g a => ka γ g fun z n => a z (tB n)) jc ji pc pk z₀ eJ lo mt l O ψ (isOpen_ker_of_eq_primitiveRoot_pow_appr ha t1 t2) ta⟩⟩
end ProPGrothendieck.CurveTowers.A
