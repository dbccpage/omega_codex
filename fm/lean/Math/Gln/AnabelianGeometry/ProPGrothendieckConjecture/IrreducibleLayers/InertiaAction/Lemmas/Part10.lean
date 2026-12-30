import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [Group T] [TopologicalSpace T] (n : ℕ)
theorem existsUnique_zmod_character_cusp_values (S : CuspidalExtension.ProPSurfaceGroup p 0 3 T) (a b : ZMod (p ^ n)) : ∃! t : T →* Multiplicative (ZMod (p ^ n)), IsLocallyConstant t ∧ ∀ i, t (S.c i (ofAdd 1)) = ofAdd (![a, b, -a - b] i) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  simpa using S.univ (Multiplicative (ZMod (p ^ n))) (.of_card (n := n) (by simp)) Fin.elim0 Fin.elim0 (fun i => ofAdd (![a, b, -a - b] i)) (by
    simp only [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, one_mul, ← ofAdd_add]
    simp)
theorem zmod_character_ofAdd_eq_toZModPow_mul (c : Multiplicative ℤ_[p] →ₜ* T) (t : T →* Multiplicative (ZMod (p ^ n))) (h : IsLocallyConstant t) (s : ℤ_[p]) : (t (c (ofAdd s))).toAdd = PadicInt.toZModPow n s * (t (c (ofAdd 1))).toAdd := by
  refine PadicInt.denseRange_natCast.induction_on s (isClosed_eq (continuous_toAdd.comp (h.continuous.comp (c.continuous.comp continuous_ofAdd))) ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ n).comp (· * _)).continuous) fun m => ?_
  rw [show ofAdd (m : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ m by rw [← ofAdd_nsmul]; simp, map_pow, map_pow, toAdd_pow, map_natCast, nsmul_eq_mul]
theorem exists_faithful_addChar_inertia_equivariant : ∃ χ : AddChar (ZMod (p ^ n)) ℂ_[p], (∀ a, χ a = 1 ↔ a = 0) ∧ ∀ (σ : padicInertiaSubgroup p) a, σ • χ a = χ (PadicInt.toZModPow n (inertiaCyclotomicChar p σ : ℤ_[p]) * a) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨θ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  refine ⟨_, (AddChar.zmodChar_primitive_of_primitive_root _ h).zmod_char_eq_one_iff _, fun σ a => ?_⟩
  rw [inertiaCyclotomicChar_cyc n _ (by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
end
theorem tripodInertiaStatement_of (_ : ProPGrothendieck.IR.J2.TripodTreeStatement) (dz : ProPGrothendieck.IR.J2.SenTangentVectorExists) (iz : ProPGrothendieck.IR.J2.IZ) (mo : ProPGrothendieck.IR.J2.MomentDistributionExists₂) (eq : ProPGrothendieck.IR.J2.MomentIntegralInertiaEquivariant) (sp : ProPGrothendieck.IR.J2.MomentDistributionSupport) (zl : ProPGrothendieck.IR.J2.StableLinesOverCusps) (tf : ProPGrothendieck.IR.J2.TripodThreeFunctions) (fe : ProPGrothendieck.IR.J2.TripodFinalStatement) (wt : ProPGrothendieck.IR.J2.MomentsOnCharacters) : ProPGrothendieck.IR.J2.TripodInertiaStatement := by
  intro p hp H T _ _ _ S τ η p2 op c1 c2 ex ⟨e₀, n₀⟩ hz
  let Y : InertiaTripod p := { H := H, T := T, S := S, τ := τ, η := η, odd := p2, op := op, ct := ⟨c1, c2⟩, ex := ex }
  obtain ⟨δ, d, d0⟩ := dz p Y
  have i := iz p Y δ d hz
  choose Q hQ using mo p Y δ d
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen op).isCompact
  choose φ φ0 hφ using fun k => tf p Y (Q k) fun f hf => by
    obtain ⟨U, u1, u2, u3⟩ := mem_nhds_iff.1 (sp p Y δ d k (Q k) i (hQ k))
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := H) u2 u3
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := N.toSubgroup) Subgroup.index_ne_zero_of_finite e₀
    exact u1 (hN hm) f fun y o => let ⟨i, s, h⟩ := zl p Y (e₀ ^ m) (fun a => n₀ (((map_pow η e₀ m) ▸ a : IsOfFinOrder (η e₀ ^ m)).of_pow m0.ne')) y o; hf y i s h
  obtain ⟨w, w1, w2⟩ := wt p Y δ d
  refine .of_forall fun e => Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨χ, χ1, χ2⟩ := exists_faithful_addChar_inertia_equivariant (p := p) n
  choose t ht tu using existsUnique_zmod_character_cusp_values n S
  let ψ := fun a b => χ.toMonoidHom.comp (t a b)
  have ψc : ∀ a b, IsLocallyConstant (ψ a b) := fun a b => (ht a b).1.comp χ.toMonoidHom
  let Ψ : _ → _ → LocallyConstant T ℂ_[p] := fun a b => ⟨ψ a b, ψc a b⟩
  have ch : ∀ a b, AbsoluteGrothendieck.ScaledProcyclicMoments.IsChr p ⊤ (Ψ a b) := fun a b => ⟨fun _ m => (m trivial).elim, map_one (ψ a b), fun x _ y _ => map_mul (ψ a b) x y⟩
  have v : ∀ a b i, ψ a b (S.c i (ofAdd 1)) = χ (![a, b, -a - b] i) := fun a b i => congrArg χ.toMonoidHom ((ht a b).2 i)
  have n1 : ∀ a b, a ≠ 0 ∨ b ≠ 0 → ∃ y, ψ a b y ≠ 1 := fun a b o => o.elim (fun o => ⟨_, fun z => o ((χ1 _).1 ((v a b 0).symm.trans z))⟩) fun o => ⟨_, fun z => o ((χ1 _).1 ((v a b 1).symm.trans z))⟩
  have n2 : ∀ a b, a ≠ 0 ∨ b ≠ 0 → Ψ a b ≠ 1 := fun a b o z => let ⟨y, h⟩ := n1 a b o; h (DFunLike.congr_fun z y)
  let r := PadicInt.toZModPow (p := p) n
  let c := r (SurfaceGroupOuterActions.cH e : ℤ_[p]) * r (η e⁻¹ : ℤ_[p])
  have cu : IsUnit c := ((Units.isUnit _).map r).mul ((Units.isUnit _).map r)
  have key := fe (ZMod (p ^ n)) ℂ_[p] (fun a b => w (ψ a b)) (-δ Y.e) (fun k i a => φ k i (χ a)) (AddMonoidHom.mulLeft c) (neg_ne_zero.2 (d0 ⟨e₀, n₀⟩)) (fun a => isOfFinAddOrder_of_finite a)
    (fun k i => by rw [AddChar.map_zero_eq_one, φ0]) (fun a b o => ?_) cu.mul_right_injective 1
  · replace key : c * 1 = 1 := key
    have k2 : r (η e⁻¹ : ℤ_[p]) * r (η e : ℤ_[p]) = 1 := by rw [← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
    change r _ = r _
    linear_combination r (SurfaceGroupOuterActions.cH e : ℤ_[p]) * k2 - r (η e : ℤ_[p]) * key
  obtain ⟨x1, x2⟩ := w2 (ψ a b) (ψ (-a) (-b)) (ψc a b) (fun z => let ⟨y, h⟩ := n1 a b o; h (DFunLike.congr_fun z y)) (MonoidHom.ext fun y => by
    have := tu (-a) (-b) (t a b)⁻¹ ⟨(ht a b).1.comp (·⁻¹), fun i => by
      rw [MonoidHom.inv_apply, (ht a b).2, ← ofAdd_neg]
      fin_cases i <;> simp [add_comm]⟩
    change χ.toMonoidHom (t a b y) * χ.toMonoidHom (t (-a) (-b) y) = 1
    rw [← this, ← map_mul, MonoidHom.inv_apply, mul_inv_cancel, map_one])
  refine ⟨fun k m => ?_, fun z => x1 ?_, fun a0 b0 s0 => x2 fun i z => ?_, ?_⟩
  · have h1 := (w1 k _ (hQ k)).2 (Ψ a b) (ch a b) (n2 a b o) (by rintro rfl; simp at m)
    have h2 := hφ k (Ψ a b) (ch a b)
    rw [(w1 k _ (hQ k)).1, h1, Fin.sum_univ_three, ← add_assoc, ← add_assoc] at h2
    refine h2.trans ?_
    congr 1
    · congr 1
      · exact congrArg (_ + φ k 0 ·) (v a b 0)
      · exact congrArg (φ k 1) (v a b 1)
    · exact congrArg (φ k 2) (v a b 2)
  · obtain z | z | z := z
    exacts [⟨0, (v a b 0).trans ((χ1 _).2 z)⟩, ⟨1, (v a b 1).trans ((χ1 _).2 z)⟩, ⟨2, (v a b 2).trans ((χ1 _).2 (show -a - b = 0 by linear_combination -z))⟩]
  · have := (χ1 _).1 ((v a b i).symm.trans z)
    fin_cases i
    exacts [a0 this, b0 this, s0 (by have q : -a - b = 0 := this; linear_combination -q)]
  · have := tu (c * a) (c * b) ((AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (r (SurfaceGroupOuterActions.cH e : ℤ_[p])))).comp ((t a b).comp (τ e⁻¹).toMonoidHom))
      ⟨((ht a b).1.comp_continuous (c1.comp (Continuous.prodMk_right e⁻¹))).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (r (SurfaceGroupOuterActions.cH e : ℤ_[p])))), fun i => by
        change ofAdd (r _ * (t a b (τ e⁻¹ (S.c i (ofAdd 1)))).toAdd) = _
        rw [← isConj_iff_eq.1 ((t a b).map_isConj (ex e⁻¹ i)), zmod_character_ofAdd_eq_toZModPow_mul n _ _ (ht a b).1, (ht a b).2, ← mul_assoc]
        fin_cases i <;> simp [c, r, mul_sub]⟩
    have h1 := (eq p Y δ d 1 _ ⊤ (Ψ a b) i (hQ 1) isOpen_univ (ch a b)).2 e (Ψ (c * a) (c * b)) (fun _ => Iff.rfl) fun y => by
      change χ.toMonoidHom (t (c * a) (c * b) y) = _
      rw [← this]
      exact (χ2 _ _).symm
    rw [(w1 1 _ (hQ 1)).2 _ (ch a b) (n2 a b o) one_ne_zero, (w1 1 _ (hQ 1)).2 _ (ch _ _) (n2 _ _ (o.imp (mt cu.mul_right_eq_zero.1) (mt cu.mul_right_eq_zero.1))) one_ne_zero, pow_one, pow_one] at h1
    exact h1
end ProPGrothendieck.IR.J2
