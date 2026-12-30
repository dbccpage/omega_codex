import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.SurfaceHomUniqueness
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fr_prod_pgroup {P Q : Type} [Group P] [Group Q] [Finite P] [Finite Q] (hP : IsPGroup p P)
    (hQ : IsPGroup p Q) : IsPGroup p (P × Q) := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hP
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hQ
  exact IsPGroup.of_card (n := m + n) (by rw [Nat.card_prod, hm, hn, pow_add])

theorem fr_zmod_pgroup : IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := 1) (by rw [card_multiplicative_zmod p, pow_one])

theorem fr_prod_ofFn {M N : Type} [Monoid M] [Monoid N] (n : ℕ) : ∀ f : Fin n → M × N,
    (List.ofFn f).prod = ((List.ofFn fun i => (f i).1).prod, (List.ofFn fun i => (f i).2).prod) := by
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.ofFn_succ, List.prod_cons,
      List.prod_cons]
    rfl

theorem exists_central_lift_on_proper_subgroup {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] {g : ℕ} {a b : Fin g → (⊤ : Subgroup X)}
    (hP : ProP p X) (hS : SurfSys p ⊤ g a b)
    (G : Subgroup X) (hG : IsClosed (G : Set X)) {y : X} (hy : y ∉ G)
    {P : Type} [Group P] [Finite P] (hPp : IsPGroup p P) (z : P) (hz : ∀ q : P, q * z = z * q)
    (hzp : z ^ p = 1) [(Subgroup.zpowers z).Normal]
    (ub : X →* P ⧸ Subgroup.zpowers z) (hub : IsLocallyConstant ub) :
    ∃ φ : X → P, (∀ x ∈ G, ∀ w ∈ G, φ (x * w) = φ x * φ w) ∧
      IsLocallyConstant (fun x : G => φ x) ∧
      ∀ x : X, ((φ x : P) : P ⧸ Subgroup.zpowers z) = ub x := by
  classical
  obtain ⟨l, hl, l', hl', h1⟩ := exists_pair_intersectionFormModP_eq_one p hS
  obtain ⟨f, hf, hfG⟩ := exists_cup_coboundary_on_proper_closed_subgroup p hP hS l l' hl hl' h1 G hG hy
  let α : Fin g → P := fun i => Quotient.out (ub (a i))
  let β : Fin g → P := fun i => Quotient.out (ub (b i))
  have hα : ∀ i, ((α i : P) : P ⧸ Subgroup.zpowers z) = ub (a i) := fun i => QuotientGroup.out_eq' _
  have hβ : ∀ i, ((β i : P) : P ⧸ Subgroup.zpowers z) = ub (b i) := fun i => QuotientGroup.out_eq' _
  let z0 : P := (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod
  have hz0 : z0 ∈ Subgroup.zpowers z := by
    rw [← QuotientGroup.eq_one_iff]
    have e := congrArg (ub.comp (⊤ : Subgroup X).subtype) hS.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at e
    have e2 : ((z0 : P) : P ⧸ Subgroup.zpowers z) =
        ((List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).map
          (QuotientGroup.mk' (Subgroup.zpowers z))).prod := by
      exact map_list_prod (QuotientGroup.mk' (Subgroup.zpowers z)) _
    rw [e2, List.map_ofFn, ← e]
    congr 2
    funext i
    simp only [Function.comp_apply, map_mul, map_inv, MonoidHom.coe_comp, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, hα, hβ, Subgroup.coe_mul, Subgroup.coe_inv]
  obtain ⟨k0, hk0⟩ := Subgroup.mem_zpowers_iff.1 hz0
  have hz0c : ∀ q : P, q * z0 = z0 * q := fun q => by
    rw [← hk0]; exact (Commute.zpow_right (hz q) k0).eq
  have hz0p : z0 ^ p = 1 := by
    rw [← hk0, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hzp, one_zpow]
  let ζ : fr_H p := ⟨0, 0, 1⟩
  let d : P × fr_H p := (z0, ζ)
  have hdc : ∀ q : P × fr_H p, q * d = d * q := by
    intro q
    refine Prod.ext (hz0c q.1) ?_
    show q.2 * ζ = ζ * q.2
    ext <;> simp [ζ] <;> ring
  have : (Subgroup.zpowers d).Normal := zpowers_normal_of_central d hdc
  let Q := (P × fr_H p) ⧸ Subgroup.zpowers d
  have hQ : IsPGroup p Q := (fr_prod_pgroup p hPp (fr_H_pgroup p)).to_quotient _
  let τ : X → fr_H p := fun x => ⟨l x, l' x, 0⟩
  let A : Fin g → Q := fun i => ((α i, τ (a i)) : P × fr_H p)
  let B : Fin g → Q := fun i => ((β i, τ (b i)) : P × fr_H p)
  have hrel : (List.ofFn fun i => A i * B i * (A i)⁻¹ * (B i)⁻¹).prod = 1 := by
    have e1 : (List.ofFn fun i => A i * B i * (A i)⁻¹ * (B i)⁻¹) =
        (List.ofFn fun i => ((α i, τ (a i)) * (β i, τ (b i)) * (α i, τ (a i))⁻¹ *
          (β i, τ (b i))⁻¹ : P × fr_H p)).map (QuotientGroup.mk' (Subgroup.zpowers d)) := by
      rw [List.map_ofFn]; rfl
    have e2 : (List.ofFn fun i => ((α i, τ (a i)) * (β i, τ (b i)) * (α i, τ (a i))⁻¹ *
        (β i, τ (b i))⁻¹ : P × fr_H p)).prod = d := by
      rw [fr_prod_ofFn]
      refine Prod.ext ?_ ?_
      · rfl
      · show (List.ofFn fun i => τ (a i) * τ (b i) * (τ (a i))⁻¹ * (τ (b i))⁻¹).prod = ζ
        simp only [fr_H_comm]
        rw [fr_H_prod]
        ext
        · rfl
        · rfl
        · exact h1
    rw [e1, ← map_list_prod, e2]
    exact (QuotientGroup.eq_one_iff d).2 (Subgroup.mem_zpowers d)
  obtain ⟨ut, ⟨hutlc, huta, hutb⟩, -⟩ := hS.2.2 Q hQ A B hrel
  let κP : Q →* P ⧸ Subgroup.zpowers z := QuotientGroup.lift (Subgroup.zpowers d)
    ((QuotientGroup.mk' (Subgroup.zpowers z)).comp (MonoidHom.fst P (fr_H p))) (by
      intro x hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_fst, Prod.pow_fst,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.zpow_mem _ hz0 n)
  let κu : Q →* Multiplicative (ZMod p) := QuotientGroup.lift (Subgroup.zpowers d)
    ((uCoordinateHom p).comp (MonoidHom.snd P (fr_H p))) (by
      intro x hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_snd, Prod.pow_snd]
      show Multiplicative.ofAdd (ζ ^ n).u = 1
      rw [fr_Hc_zpow]; rfl)
  let κv : Q →* Multiplicative (ZMod p) := QuotientGroup.lift (Subgroup.zpowers d)
    ((vCoordinateHom p).comp (MonoidHom.snd P (fr_H p))) (by
      intro x hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_snd, Prod.pow_snd]
      show Multiplicative.ofAdd (ζ ^ n).v = 1
      rw [fr_Hc_zpow]; rfl)
  have htop : Continuous (fun x : (⊤ : Subgroup X) => (x : X)) := continuous_subtype_val
  have hF1 : κP.comp ut = ub.comp (⊤ : Subgroup X).subtype :=
    fr_surf_uniq p hS (hPp.to_quotient _) _ _ (hutlc.comp κP) (hub.comp_continuous htop)
      (fun i => by rw [MonoidHom.comp_apply, huta]; exact hα i)
      (fun i => by rw [MonoidHom.comp_apply, hutb]; exact hβ i)
  have hl1 : l 1 = 0 := contHomZMod_map_one p ⟨l, hl⟩
  have hl1' : l' 1 = 0 := contHomZMod_map_one p ⟨l', hl'⟩
  let Lm : (⊤ : Subgroup X) →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (l x)
      map_one' := by simp [hl1]
      map_mul' := fun x w => by simp only [Subgroup.coe_mul, hl.2 x w, ofAdd_add] }
  let Lm' : (⊤ : Subgroup X) →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (l' x)
      map_one' := by simp [hl1']
      map_mul' := fun x w => by simp only [Subgroup.coe_mul, hl'.2 x w, ofAdd_add] }
  have hF2u : κu.comp ut = Lm :=
    fr_surf_uniq p hS (fr_zmod_pgroup p) _ _ (hutlc.comp κu)
      (show IsLocallyConstant (fun x : (⊤ : Subgroup X) => Multiplicative.ofAdd (l x)) from
        (hl.1.comp_continuous htop).comp _)
      (fun i => by rw [MonoidHom.comp_apply, huta]; rfl)
      (fun i => by rw [MonoidHom.comp_apply, hutb]; rfl)
  have hF2v : κv.comp ut = Lm' :=
    fr_surf_uniq p hS (fr_zmod_pgroup p) _ _ (hutlc.comp κv)
      (show IsLocallyConstant (fun x : (⊤ : Subgroup X) => Multiplicative.ofAdd (l' x)) from
        (hl'.1.comp_continuous htop).comp _)
      (fun i => by rw [MonoidHom.comp_apply, huta]; rfl)
      (fun i => by rw [MonoidHom.comp_apply, hutb]; rfl)
  have huniq : ∀ (r r' : P) (h : fr_H p), (QuotientGroup.mk (r, h) : Q) = QuotientGroup.mk (r', h) →
      r = r' := by
    intro r r' h e
    rw [QuotientGroup.eq] at e
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 e
    have h2 : (d ^ n).2 = 1 := by rw [hn]; simp
    have h3 : (d ^ n).1 = r⁻¹ * r' := by rw [hn]; simp
    rw [Prod.pow_snd] at h2
    have hc : (n : ZMod p) = 0 := by
      have := congrArg fr_H.c h2
      rw [show d.2 = ζ from rfl, fr_Hc_zpow] at this
      exact this
    obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 hc
    rw [Prod.pow_fst, show d.1 = z0 from rfl, zpow_mul, zpow_natCast, hz0p, one_zpow] at h3
    exact inv_mul_eq_one.1 h3.symm
  have hex : ∀ (x : X) (cv : ZMod p), ∃ r : P,
      (QuotientGroup.mk (r, (⟨l x, l' x, cv⟩ : fr_H p)) : Q) = ut ⟨x, trivial⟩ := by
    intro x cv
    obtain ⟨⟨r0, h0⟩, hq⟩ := QuotientGroup.mk_surjective (ut ⟨x, trivial⟩)
    have hu : h0.u = l x := by
      have e := DFunLike.congr_fun hF2u ⟨x, trivial⟩
      rw [MonoidHom.comp_apply, ← hq] at e
      exact e
    have hv : h0.v = l' x := by
      have e := DFunLike.congr_fun hF2v ⟨x, trivial⟩
      rw [MonoidHom.comp_apply, ← hq] at e
      exact e
    let m : ZMod p := cv - h0.c
    refine ⟨r0 * z0 ^ m.val, ?_⟩
    have e : ((r0 * z0 ^ m.val, (⟨l x, l' x, cv⟩ : fr_H p)) : P × fr_H p) = (r0, h0) * d ^ m.val := by
      refine Prod.ext rfl ?_
      show (⟨l x, l' x, cv⟩ : fr_H p) = h0 * ζ ^ m.val
      rw [fr_Hc_npow, ZMod.natCast_zmod_val]
      ext
      · simp [hu]
      · simp [hv]
      · simp [m]
    rw [e, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers d) _), mul_one]
    exact hq
  let ψ : X → fr_H p := fun x => ⟨l x, l' x, f x⟩
  let Φ : Q → fr_H p → P := fun q h =>
    if hq : ∃ r : P, (QuotientGroup.mk (r, h) : Q) = q then hq.choose else 1
  let φ : X → P := fun x => Φ (ut ⟨x, trivial⟩) (ψ x)
  have hφ : ∀ x, (QuotientGroup.mk (φ x, ψ x) : Q) = ut ⟨x, trivial⟩ := by
    intro x
    show (QuotientGroup.mk (Φ (ut ⟨x, trivial⟩) (ψ x), ψ x) : Q) = _
    have hq : ∃ r : P, (QuotientGroup.mk (r, ψ x) : Q) = ut ⟨x, trivial⟩ := hex x (f x)
    simp only [Φ]
    rw [dif_pos hq]
    exact hq.choose_spec
  refine ⟨φ, fun x hx w hw => ?_, ?_, fun x => ?_⟩
  · have hψ : ψ (x * w) = ψ x * ψ w := by
      ext
      · exact hl.2 x w
      · exact hl'.2 x w
      · exact hfG x hx w
    apply huniq _ _ (ψ (x * w))
    rw [hφ (x * w), hψ]
    have e : (⟨x * w, trivial⟩ : (⊤ : Subgroup X)) = ⟨x, trivial⟩ * ⟨w, trivial⟩ := rfl
    rw [e, map_mul, ← hφ x, ← hφ w, ← QuotientGroup.mk_mul]
    rfl
  · have hψlc : IsLocallyConstant ψ :=
      (hl.1.prodMk (hl'.1.prodMk hf)).comp (fun t => (⟨t.1, t.2.1, t.2.2⟩ : fr_H p))
    have hutlc' : IsLocallyConstant (fun x : X => ut ⟨x, trivial⟩) :=
      hutlc.comp_continuous (continuous_id.subtype_mk _)
    exact ((hutlc'.prodMk hψlc).comp_continuous continuous_subtype_val).comp
      (fun t : Q × fr_H p => Φ t.1 t.2)
  · have e1 := congrArg κP (hφ x)
    have e2 := DFunLike.congr_fun hF1 ⟨x, trivial⟩
    rw [MonoidHom.comp_apply] at e2
    rw [e2] at e1
    exact e1
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
