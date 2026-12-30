import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BoundaryPointsComparison.Tori
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BoundaryPointsComparison.ContinuousPoints
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori

noncomputable section

namespace ArtinSoluble.Z

open Filter Topology ArtinSoluble.D ZetaCocycleBoundary
open PadicHodge (Qp)
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝒞 : Coeffs B} {F : Flip B} {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer}
  {T : Set (Place p)}

variable (𝒞 F Y) in
structure ImportsD where
  fits : F.Fits D
  k : GQ → Finset ℤ
  k_le : ∀ t g, ∀ i ∈ k g, |i| ≤ Y.vert.k t
  A : D.TotallyRealLayer → Type
  [ring : ∀ L, CommRing (A L)]
  X : ∀ L : D.TotallyRealLayer, Family B L.K (A L)
  level : ∀ L, (X L).S₀ = pPlaces p ∪ D.R
  Θ : ∀ L, Flipped (X L) 𝒞 F k
  β : ∀ L, (Θ L).Boundary
  j : ∀ L, A L →+* Y.𝕋W
  step : ∀ L L' : D.TotallyRealLayer, L.Abelian L' → ∃ i, j L' = (j L).comp i ∧ (X L).OnOpen (X L') i Form.IsBC
  e : D.TotallyRealLayer → ℕ → Y.𝕋
  j_e : ∀ L i, j L ((Θ L).e i) = algebraMap _ _ (e L i)
  e_null : ∀ L (n : ℕ), ∀ᶠ i in atTop, e L i ∈ IsLocalRing.maximalIdeal Y.𝕋 ^ n
  z : D.TotallyRealLayer → ℕ → Y.𝕋ˣ
  j_z : ∀ L n, j L ((β L).z n) = algebraMap Y.𝕋 _ (z L n)
  H : D.TotallyRealLayer → Place p → Polynomial Y.𝕋
  j_H : ∀ L, ∀ w ∉ (X L).S₀, ((X L).H w).map (j L) = (H L w).map (algebraMap _ _)
  consts : ∀ L b c, (X L).IsConst 𝒞 b c →
    c ∈ Subring.closure (Set.range 𝒞.bd.j ∪ Set.range fun a : Y.O => algebraMap (Qp p) 𝒞.C (algebraMap _ _ a))
  lin : ∀ y : Y.𝕋 →ₗ[Y.O] Qp p, Cont y →
    ∃ y' : Y.𝕋W → 𝒞.C, (∀ a, y' (algebraMap _ _ a) = algebraMap _ _ (y a)) ∧ ∀ L, (X L).IsLin 𝒞 fun a => y' (j L a)
  hom : ∀ (R : Type) [NormedCommRing R] [NormedAlgebra 𝒞.C R] [Module.Finite 𝒞.C R] (x : Y.𝕋 →+* R), Cont x →
    (∀ a : Y.O, x (algebraMap _ _ a) = algebraMap 𝒞.C R (algebraMap (Qp p) _ (algebraMap _ _ a))) →
    ∃ y : Y.𝕋W →+* R, x = y.comp (algebraMap _ _) ∧ ∀ L, (X L).IsLin 𝒞 (y.comp (j L))

attribute [instance] ImportsD.ring

namespace ZetaCocycleBoundary

theorem isFrob_frob (K : LimitField p) (w : Place p) : w.IsFrob K (frob K w).1 :=
  Classical.epsilon_spec (p := fun φ : K.toSubgroup => w.IsFrob K φ.1) ((w.exists_isFrob K).elim fun φ h => ⟨⟨φ, h.1⟩, h⟩)

theorem conj_mem (h : L.Abelian L') {a} (ha : a ∈ L.K) : ∀ g ∈ L'.K, a * g * a⁻¹ ∈ L'.K := fun g hg => by
  simpa using mul_mem (h.comm a ha g (L.K_mono h.1 hg)) hg

theorem odd_relIndex (h : L.Abelian L') : Odd (L'.K.toSubgroup.relIndex L.K) := by
  have : (L'.K.toSubgroup.subgroupOf L.K).Normal := ⟨fun g hg a => conj_mem h a.2 g hg⟩
  have : IsPGroup p (_ ⧸ L'.K.toSubgroup.subgroupOf L.K) := fun c => QuotientGroup.induction_on c fun g =>
    (pow_mem_F L' (D.K_le_F g.2.1)).imp fun n h => (QuotientGroup.eq_one_iff _).2 ⟨(g ^ p ^ n).2.1, h⟩
  obtain ⟨n, e⟩ := this.exists_card_eq
  exact (congrArg Odd e).mpr D.p_odd.pow

theorem of_isStep (h : IsStep L.F L'.F) (T : Set (Place p)) : UnramOutside L.K L'.K T ∨ (L'.K.toSubgroup.relIndex L.K).Prime := by
  have : (L'.F.toSubgroup.subgroupOf L.F).Normal := ⟨fun g hg a => h.galois.conj_mem a a.2 g hg⟩
  have d := (Subgroup.relIndex_dvd_index_of_normal (L'.F.toSubgroup.subgroupOf L.F) (L.K.toSubgroup.subgroupOf L.F)).trans h.degree.dvd
  rw [Subgroup.relIndex_subgroupOf (show L.K.toSubgroup ≤ L.F from fun _ h => h.2),
    show L'.F.toSubgroup.relIndex L.K = L'.K.toSubgroup.relIndex L.K from
    congrArg Subgroup.index (Subgroup.ext fun g => (and_iff_right g.2.1).symm)] at d
  exact ((Nat.dvd_prime Fact.out).1 d).imp (fun e _ _ _ k => Subgroup.relIndex_eq_one.1 e k.2) fun e => by rw [e]; exact Fact.out

theorem onTame_res (h : L'.F ≤ L.F) {f : L.G → Qp p} (k : L.OnTame T f) : L'.OnTame T (f ∘ Subgroup.inclusion (L.K_mono h)) :=
  ⟨k.1.comp (continuous_inclusion (L.K_mono h)), fun _ _ e => k.2 _ _ fun l hl => e (l ∘ Subgroup.inclusion (L.K_mono h))
    ⟨⟨by simp [hl.1.1], hl.1.2.1.comp (continuous_inclusion (L.K_mono h)), fun w hw _ hg => hl.1.2.2 w hw _ hg⟩,
      fun w hw _ hg => hl.2 w hw _ hg⟩⟩

end ZetaCocycleBoundary

namespace ImportsD

variable (I : ImportsD 𝒞 F Y) (e₀ : ℕ)

@[reducible] def zeta : Zeta Y 𝒞.C where
  bd := 𝒞.bd
  τ₀ := 0
  e := I.e
  e_null := I.e_null
  H := I.H
  θ L t S i := (I.Θ L).θ i (F.tau t.val) S
  θB L l S i := (I.β L).θ i (ell l) S
  z := I.z
  b L := (I.β L).b
  const L χ := (I.β L).const (Classical.epsilon fun ψ : Twist L.K => ∀ w ∈ pPlaces p, ∀ g : L.G, ↑g ∈ w.D → ψ g = χ g)
  e₀ := e₀

theorem const_eq {χ : L.G →* (Qp p)ˣ} {ψ : Twist L.K} (e : ∀ g, ψ g = χ g) : (I.zeta e₀).const L χ = (I.β L).const ψ :=
  ((I.β L).const_eq _ _ fun w hw g hg => (Classical.epsilon_spec
    (p := fun ψ : Twist L.K => ∀ w ∈ pPlaces p, ∀ g : L.G, ↑g ∈ w.D → ψ g = χ g) ⟨ψ, fun _ _ g _ => e g⟩ w (F.mix_subset hw) g
    (w.I_le_D hg)).trans (e g).symm).1

variable (𝒯 : Torus Y L) {t : ZMod D.f}

theorem level_le (h : 𝒯.S ⊆ T) : (I.X L).S₀ ⊆ T :=
  I.level L ▸ (Set.union_subset 𝒯.modulus.level.pPlaces_subset 𝒯.modulus.R_subset).trans h

theorem inX {ξ η} (hξ : ξ ∈ 𝒯.X t) (hη : L.IsReal η) (h : 𝒯.S ∪ L.ram η ⊆ T) : F.MemTwistComponent I.k (F.tau t.val) T (tw (𝒯.twist ξ * η)) :=
  ⟨_, I.fits.inComp 𝒯 (I.k_le t) hξ hη h⟩

theorem val_eq {y : Y.𝕋 → Qp p} {χ : L.G →* (Qp p)ˣ} {f : L.G → Qp p} {a}
    (h : HasSum (fun i => (I.Θ L).θ i (F.tau t.val) T (fun g => χ g * f g) * algebraMap _ _ (y (I.e L i))) a) :
    (I.zeta e₀).val L t y χ T f = a := by
  simp only [← Algebra.commutes, ← Algebra.smul_def] at h
  exact (lsum_eq h.summable).trans h.tsum_eq

theorem formal (z1 : OneFormMeasureTheorem B) (z : FlippedJetIdentities 𝒞 F) {R : Type} [NormedCommRing R] [NormedAlgebra 𝒞.C R] [Algebra (Qp p) R]
    [IsScalarTower (Qp p) 𝒞.C R] {x : Y.𝕋 →+* R} (hx : ∃ y : Y.𝕋W →+* R, x = y.comp (algebraMap _ _) ∧ ∀ L, (I.X L).IsLin 𝒞 (y.comp (I.j L)))
    (θ : ∀ L : D.TotallyRealLayer, (L.G →* (Qp p)ˣ) → Sys L.K R)
    (hH : ∀ L χ w, (θ L χ).H w = ((I.H L w).map x).comp (.C (algebraMap (Qp p) R (χ (frob L.K w))) * .X))
    (hm : ∀ L (χ : Fields.TotallyRealLayer.G L →* (Qp p)ˣ) T (f : L.G → Qp p) a,
      HasSum (fun i => (I.Θ L).θ i (F.tau t.val) T (fun g => χ g * f g) • x (I.e L i)) a → (θ L χ).m T f = a) : Formal Y t θ := by
  obtain ⟨y, rfl, hy⟩ := hx
  have val : ∀ {L : D.TotallyRealLayer} {χ : L.G →* (Qp p)ˣ} {ψ : Twist L.K} {T f}, IsLevel L.K T → (I.X L).S₀ ⊆ T → F.MemTwistComponent I.k (F.tau t.val) T ψ →
      (∀ g, ψ g = χ g) → OnCl (T \ F.mix) f → (θ L χ).m T f = (I.Θ L).val (y.comp (I.j L)) (F.tau t.val) T ψ f :=
    fun {L _ _ _ _} a b c e d => hm _ _ _ _ _ (by simpa only [e, RingHom.comp_apply, I.j_e] using (I.Θ L).hasSum (hy L) a b c d)
  have one : ∀ {L} (𝒯 : Torus Y L) {ξ T}, ξ ∈ 𝒯.X t → 𝒯.S ⊆ T → F.MemTwistComponent I.k (F.tau t.val) T (tw (𝒯.twist ξ)) :=
    fun 𝒯 _ T a b => mul_one (𝒯.twist _) ▸ I.inX 𝒯 a Fields.TotallyRealLayer.isReal_one (by simpa)
  have lev : ∀ {L} (𝒯 : Torus Y L) L' {T}, 𝒯.S ⊆ T → (I.X L').S₀ ⊆ T := fun 𝒯 _ _ h => by simpa only [I.level] using I.level_le 𝒯 h
  refine ⟨fun L 𝒯 ξ hξ η hη => ?_, fun L 𝒯 ξ hξ L' h c T hT le l hl => ?_, fun L 𝒯 ξ hξ L' h T hT le a ha c hc f hf => ?_⟩
  · have eH : ∀ w ∉ 𝒯.S ∪ L.ram η, ∀ φ : L.G, w.IsFrob L.K φ → (θ L (𝒯.twist ξ * η)).H w =
        (((I.X L).H w).map (y.comp (I.j L))).comp (.C (algebraMap (Qp p) R (tw (𝒯.twist ξ * η) φ)) * .X) := fun w hw φ hφ => by
      rw [hH, ← tw_twist 𝒯 ξ hη, (I.inX 𝒯 hξ hη le_rfl).choose_spec.unr.frob_eq hw (isFrob_frob _ _) hφ, ← Polynomial.map_map,
        ← I.j_H L w fun k => hw (.inl (I.level_le 𝒯 le_rfl k)), Polynomial.map_map]
    have hS := 𝒯.modulus.level.union hη.ram.1
    refine ⟨hS, fun w hw g hg => ?_, fun T hT le w hw φ hφ f hf => ?_⟩
    · rw [eH w hw _ (isFrob_frob _ _), eH (g • w) (by rwa [hS.stable.smul_mem_iff hg]) (⟨g, hg⟩ * frob _ w * ⟨g, hg⟩⁻¹)
        ((isFrob_frob _ w).smul hg), (I.X L).H_smul w g hg, map_mul (tw _), map_mul (tw _), map_inv (tw _), mul_inv_cancel_comm]
    have h0 := I.level_le 𝒯 (Set.subset_union_left.trans le)
    have hχ := I.inX 𝒯 hξ hη le
    have u : T ⊆ T ∪ w.prime L.K := Set.subset_union_left
    have o := onCl F (onTame_of_fn hf) le_rfl
    have o' := onCl F (onTame_of_fn hf) u
    rw [val (hT.union (w.isPrimeSet_prime _)) (h0.trans u) (hχ.mono u) (tw_twist 𝒯 ξ hη) o',
      z.norm_jet (hy L) _ hT h0 hχ o hw o' hφ, eH w (mt (@le w) hw) φ hφ, Polynomial.sum_over_range' _ (by simp) ((I.X L).N + 1)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [val hT h0 hχ (tw_twist 𝒯 ξ hη) (o.shift _), Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, Algebra.smul_def, map_pow,
        ← IsScalarTower.algebraMap_apply]
      ring
    · refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_)
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt ((Family.natDegree_H z1 (mt (@h0 w) hw)).trans_lt hi)]
  · obtain ⟨i, e, hi⟩ := I.step L L' h
    have k : L'.K ≤ L.K := L.K_mono h.1
    let _ := h.finite.fintype
    have card : Fintype.card (L.chars L') = L'.K.toSubgroup.relIndex L.K := Fintype.card_eq_nat_card.trans h.ncard
    have eα := fun η : L.chars L' => tw_apply (cont_real (h.isReal η.2))
    obtain ⟨u, -, hu, main⟩ := z.artin _ _ (incl k) (fun _ => rfl) _ _ _ _ _ (I.Θ L) (I.Θ L') i hi (L.chars L') (tw ·.1) card
      (fun η g => (eα η _).trans (η.2 _ g.2)) fun a b e => Subtype.ext (MonoidHom.ext fun g => by rw [← eα, ← eα]; exact congr($e g))
    let γ : Coords L.K Unit := ⟨.mk' (fun g => .ofAdd fun _ => l g) fun a b => funext fun _ => hl.1.1 a b,
      continuous_ofAdd.comp (continuous_pi fun _ => hl.1.2.1)⟩
    have := main _ T _ hT (lev 𝒯 L le) (lev 𝒯 L' le)
      (card ▸ c.elim (of_isStep · T) fun u => .inl fun w hw => u w fun m => hw (hT.pPlaces_subset m)) (one 𝒯 hξ le) Unit γ
      (fun w hw g hg => funext fun _ => by
        by_cases m : w ∈ F.mix
        exacts [hl.2 w (F.mix_subset m) g (w.I_le_D hg), hl.1.2.2 w (fun k => hw ⟨k, m⟩) g hg]) R _ (hy L)
    rw [hu (card ▸ odd_relIndex h), one_smul, RingHom.comp_assoc, ← e] at this
    have eb : ∀ n, ArtinSoluble.D.up (fun g => Ring.choose (l g) (n ())) = binom γ n := fun n => funext fun g => by
      rw [binom, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_unique]; rfl
    have ob : ∀ n, L.OnTame T (ArtinSoluble.D.up fun g => Ring.choose (l g) n) := fun n =>
      ⟨continuous_auxiliaryMap.comp ((PadicInt.continuous_choose n).comp hl.1.2.1), fun a b e => by simp [e l hl]⟩
    rw [← finprod_set_coe_eq_finprod_mem, finprod_eq_prod_of_fintype]
    refine Eq.trans (funext fun n => ?_) (this.trans (Finset.prod_congr rfl fun η _ => funext fun n => Eq.symm ?_))
    · refine (val (χ := (𝒯.twist ξ).comp (Subgroup.inclusion (L.K_mono h.1))) (hT.mono k) (lev 𝒯 L' le) ((one 𝒯 hξ le).res k)
        (fun g => tw_apply (cont_twist 𝒯 ξ) _) (onCl F (onTame_res h.1 (ob (n ()))) le_rfl)).trans ?_
      rw [eb]; rfl
    · have r := h.isReal η.2
      refine (val (hT.union r.ram.1) (lev 𝒯 L (le.trans Set.subset_union_left)) (I.inX 𝒯 hξ r (Set.union_subset_union_left _ le))
        (tw_twist 𝒯 ξ r) (onCl F (ob (n ())) Set.subset_union_left)).trans ?_
      rw [eb, show tw (𝒯.twist ξ * η.1) = tw (𝒯.twist ξ) * tw η.1 from DFunLike.ext _ _ fun g =>
        (tw_twist 𝒯 ξ r g).trans (congrArg₂ (· * ·) (tw_apply (cont_twist 𝒯 ξ) g) (eα η g)).symm]
      simp only [eα]; rfl
  · obtain ⟨i, e, hi⟩ := I.step L L' h
    have k : L'.K ≤ L.K := L.K_mono h.1
    obtain rfl : c = conjHom a (conj_mem h ha) := funext fun g => Subtype.ext (hc g)
    obtain ⟨f, cf, rfl⟩ := onCl F (onTame_of_fn hf) le_rfl
    have v := fun f => val (f := f) (χ := (𝒯.twist ξ).comp (Subgroup.inclusion (L.K_mono h.1))) (hT.mono k) (lev 𝒯 L' le)
      ((one 𝒯 hξ le).res k) fun g => tw_apply (cont_twist 𝒯 ξ) _
    have o : OnCl (T \ F.mix) ((f ∘ toCl _ _) ∘ conjHom a (conj_mem h ha)) := onCl F (S := T)
      ⟨by fun_prop, fun _ _ e => (onTame_of_fn hf).2 _ _ fun l hl => e (l ∘ conjHom a (conj_mem h ha))
        ⟨⟨by simp [hl.1.1], hl.1.2.1.comp (map_continuous _),
          fun w hw _ hg => hl.1.2.2 (a • w) (by rwa [hT.stable.smul_mem_iff ha]) _ (Place.conj_mem_I_smul.2 hg)⟩,
          fun w hw _ hg => hl.2 (a • w) (by simpa) _ (Place.conj_mem_D_smul.2 hg)⟩⟩ le_rfl
    rw [v _ ⟨f, cf, rfl⟩, v _ o]
    refine Module.eval_apply_injective 𝒞.C (LinearMap.ext fun l => ?_)
    have v := fun f o => (I.Θ L').val_comp (f := f) (hy L') (hT.mono k) (lev 𝒯 L' le) ((one 𝒯 hξ le).res k) o l
    change l _ = l _
    rw [← v _ o, ← v _ ⟨f, cf, rfl⟩, e]
    have eχ : ((tw (𝒯.twist ξ)).comp (incl k)).comp (conjHom a (conj_mem h ha)) = (tw (𝒯.twist ξ)).comp (incl k) :=
      DFunLike.ext _ _ fun g => by
        change tw (𝒯.twist ξ) (⟨a, ha⟩ * incl k g * ⟨a, ha⟩⁻¹) = tw (𝒯.twist ξ) (incl k g)
        rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    conv_lhs => rw [← eχ]
    exact z.invariant _ _ a (conjHom a (conj_mem h ha)) ((I.Θ L).flippable.le_k a ha) (fun _ => rfl) _ _ _ _ _ (I.Θ L') i
      (I.Θ L).flippable (hi.isConj (I.Θ L).flippable.fixed (I.Θ L').flippable.fixed ha (conj_mem_iff (conj_mem h ha))) _ T _
      (hT.mono k) (lev 𝒯 L' le) (fun _ => hT.stable.smul_mem_iff ha) ((one 𝒯 hξ le).res k) f cf _ ((hy L).comp l)

theorem point (z1 : OneFormMeasureTheorem B) (z : FlippedJetIdentities 𝒞 F) (t) (x : Y.Pt) : Formal Y t fun L => (I.zeta e₀).sys L t x :=
  I.formal z1 z (I.hom 𝒞.C ((algebraMap (Qp p) _).comp x.toRingHom) (by simpa [ZetaCocycleBoundary.Cont] using cont_pt x) (by simp)) _
    (fun _ _ _ => rfl) fun _ _ _ _ _ => I.val_eq e₀ (y := x)

theorem jet (z1 : OneFormMeasureTheorem B) (z : FlippedJetIdentities 𝒞 F) (t) (J : Y.Jet) : Formal Y t fun L => (I.zeta e₀).jet L t J := by
  let R := J.A ⊗[Qp p] 𝒞.C
  let _ : Algebra 𝒞.C R := Algebra.TensorProduct.rightAlgebra
  let b := Module.finBasis (Qp p) J.A
  let c : Module.Basis _ 𝒞.C R := (b.baseChange 𝒞.C).map (Algebra.TensorProduct.commRight (Qp p) 𝒞.C J.A).toLinearEquiv
  have ec : ∀ a i, c.repr (a ⊗ₜ 1) i = algebraMap _ _ (b.repr a i) := fun a i =>
    (b.baseChange_repr_tmul 𝒞.C 1 a i).trans (Algebra.algebraMap_eq_smul_one _).symm
  have es : ∀ (r : 𝒞.C) i, r • c i = b i ⊗ₜ r := fun r i => by
    rw [Module.Basis.map_apply, ← map_smul, b.baseChange_apply 𝒞.C, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
  have : Module.Finite 𝒞.C R := .of_basis c
  have : IsScalarTower (Qp p) 𝒞.C R := Algebra.TensorProduct.right_isScalarTower
  let x : Y.𝕋 →+* R := Algebra.TensorProduct.includeLeftRingHom.comp J.x
  have hO : ∀ a : Y.O, x (algebraMap _ _ a) = algebraMap 𝒞.C R (algebraMap (Qp p) _ (algebraMap _ _ a)) := fun a => by
    rw [← IsScalarTower.algebraMap_apply (Qp p) 𝒞.C R, RingHom.comp_apply, J.x_O]; rfl
  let _ := basisNorm c
  let _ := basisNormAlg c
  have hx := I.hom R x (cont_jet J _ hO) hO
  refine I.formal z1 z hx _ (fun _ _ _ => rfl) fun L χ T f a h => ?_
  rw [← c.sum_repr a]
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [es]
  refine congrArg (b i ⊗ₜ[Qp p] ·) (I.val_eq e₀ (y := fun a => b.repr (J.x a) i) ?_)
  exact (h.map (c.coord i) ((hx.choose_spec.2 L).continuous _)).congr_fun fun n => by
    rw [Function.comp, map_smul, ← ec]; rfl

def toD (z1 : OneFormMeasureTheorem B) (z : FlippedJetIdentities 𝒞 F) := ArtinSoluble.D.Imports.mk (Z := I.zeta e₀) (point := I.point e₀ z1 z) (jet := I.jet e₀ z1 z)
  (hol := fun L 𝒯 t η hη T hT le r r0 r1 => by
    have e : ∀ ξ : P.Chars p (Fin 𝒯.k), tw (𝒯.twist 1 * η) * ξ.comp 𝒯.π = tw (𝒯.twist ξ * η) := fun ξ => DFunLike.ext _ _ fun g => by
      change tw (𝒯.twist 1 * η) g * ξ (𝒯.π g) = _
      rw [tw_twist 𝒯 _ hη, tw_twist 𝒯 _ hη]
      change L.half zq g * 1 * η g * _ = L.half zq g * ξ (𝒯.π g) * η g
      rw [mul_one, mul_right_comm]
    refine ((I.Θ L).hol (F.tau t.val) T hT (I.level_le 𝒯 (Set.subset_union_left.trans le)) _ 𝒯.π (tw (𝒯.twist 1 * η))
      (F.wtD (F.tau t.val) (Y.vert.k t)) (fun w hw g hg => funext fun i => (𝒯.coord i).hom.2.2 w (fun m => hw (le (.inl m))) g hg)
      r r0 r1).imp fun M h i f hf b => ?_
    obtain ⟨f, c, rfl⟩ := onCl F hf le_rfl
    simp only [e, tw_twist 𝒯 _ hη] at h
    exact (h i f c ((toCl_surjective _ _).forall.2 b)).imp fun a h =>
      ⟨h.1, h.2.1, fun ξ hξ => h.2.2 ξ (I.fits.inComp 𝒯 (I.k_le t) hξ hη le)⟩)
  (bound := fun L 𝒯 T hT le i f c e => by
    refine ((I.β L).bound T _ hT (I.level_le 𝒯 le) (I.fits.isEll 𝒯 le) i f (onTorus c e)).imp_right ?_
    rintro h ⟨f, rfl⟩
    refine Subring.closure_le.2 ?_ (h fun g => ⟨f g, rfl⟩)
    rintro a (k | ⟨c, ⟨b, k⟩, rfl⟩)
    · exact Subring.subset_closure (.inl k)
    refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (I.consts L b c k))
    rintro a (⟨a, rfl⟩ | k)
    exacts [Subring.subset_closure (.inl ⟨_, 𝒞.bd.witt_map_eq_algebraMap a⟩), Subring.subset_closure (.inr ⟨a, k, rfl⟩)])
  (value := fun L 𝒯 t ξ hξ η hη => ⟨(I.β L).start (tw (𝒯.twist ξ * η)), fun T hT le => by
    have r := hη.toIsReal
    have le' : 𝒯.S ∪ L.ram η ⊆ T := Set.union_subset le fun w ⟨g, a, b⟩ =>
      hT.pPlaces_subset (of_not_not fun n => b (hη.cyc g (Place.eps_eq_one_of_mem_I n a)))
    have h0 := I.level_le 𝒯 le
    refine ⟨?_, fun n hn ht f hf y hy χ eχ => ?_⟩
    · obtain ⟨c, M, a, b⟩ := (I.β L).bounded_overconvergent T _ hT h0 (I.fits.isEll 𝒯 le) _ _ (I.inX 𝒯 hξ r le') (onTorus_twist 𝒯 ξ hη le)
      exact ⟨c, M, a, fun _ ⟨i, f, hf, e⟩ => b ⟨i, _, isCoeff F hf, by simpa only [tw_twist 𝒯 _ r] using e⟩⟩
    subst eχ
    obtain ⟨y', ey, hy⟩ := I.lin y hy
    have v := (I.β L).value T _ hT h0 (I.fits.isEll 𝒯 le) _ _ (I.inX 𝒯 hξ r le') (onTorus_twist 𝒯 ξ hη le) n hn
      (((zero_add _).symm.trans ht) ▸ I.fits.ofType n) _ (isCoeff F hf) _ (hy L)
    rw [theta_mul 𝒯 ξ 𝒞 r] at v
    have s := (I.Θ L).hasSum ((hy L).mul ((I.β L).z n)) hT h0 (I.inX 𝒯 (theta_mem 𝒯 ξ hξ 𝒞.bd.toRoots n) r le')
      ((onCl F (f := fun g => zq (f g)) ⟨continuous_auxiliaryMap.comp hf.1, fun a b e => congrArg zq (hf.2 a b e)⟩ le_rfl).shift ((I.β L).b n))
    generalize (I.Θ L).val (J := 𝒞.C) _ _ _ _ _ = a at s v
    simp only [tw_twist 𝒯 _ r, map_mul (I.j L), I.j_e, I.j_z, ← map_mul (algebraMap Y.𝕋 Y.𝕋W), ey] at s v
    rw [I.const_eq e₀ (tw_twist 𝒯 ξ r), I.val_eq e₀ (y := fun a => y (I.z L n * a)) s]
    exact (tsum_congr fun i => (Algebra.smul_def _ _).trans (mul_comm _ _)).trans v⟩)
  (const_eq := fun L χ χ' e => congrArg (fun P => (I.β L).const (Classical.epsilon P)) <| funext fun ψ => propext <|
    forall₄_congr fun w hw g hg => by rw [e w hw g hg])

end ImportsD

end ArtinSoluble.Z
