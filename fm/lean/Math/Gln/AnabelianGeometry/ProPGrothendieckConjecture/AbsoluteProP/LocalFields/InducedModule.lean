import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.LiftingTheorem

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative
@[reducible] def inducedModuleTorsionAction (Γ C M : Type) [Group Γ] [CommGroup M] [MulAction Γ C] [MulDistribMulAction Γ M] (q : ℕ) : MulDistribMulAction Γ (powMonoidHom (α := C → M) q).ker where
  smul g a := ⟨fun c => g • a.1 (g⁻¹ • c), funext fun c => (smul_pow' ..).symm.trans ((congrArg (g • ·) (congrFun a.2 _)).trans (smul_one g))⟩
  one_smul a := Subtype.ext (funext fun c => show (1 : Γ) • a.1 ((1 : Γ)⁻¹ • c) = _ by simp)
  mul_smul g g' a := Subtype.ext (funext fun c => show (g * g') • a.1 ((g * g')⁻¹ • c) = g • g' • a.1 (g'⁻¹ • g⁻¹ • c) by simp [mul_smul])
  smul_mul g _ _ := Subtype.ext (funext fun _ => smul_mul' g _ _)
  smul_one g := Subtype.ext (funext fun _ => smul_one g)
theorem rc_ac {M : Type} [CommGroup M] (a b c d e : M) : a * b * (c / d) * (d * e) = a * c * (b * e) := by rw [mul_assoc, ← mul_assoc (c / d), div_mul_cancel, mul_mul_mul_comm]
set_option maxHeartbeats 600000 in
theorem rc_of (xt : CocycleGroupExtension) (du : ComplementOfCharacterExtension) : NormOneSymbolStatement := by
  intro p hp G o D h n θ α lθ fx nm1
  classical
  have oD := isOpen_mono h o
  have := profinite_of_isClosed₂ (D.isClosed_of_isOpen oD)
  have oG : IsOpen (G.subgroupOf D : Set D) := o.preimage continuous_subtype_val
  have := quotient_finite_of_isOpen _ oG
  have := Fintype.ofFinite (D ⧸ G.subgroupOf D)
  have la : ∀ z : (Qb p)ˣ, IsLocallyConstant fun x : D => x • z := fun z => isLocallyConstant_of_mul_mem_invariant (M := (MulAction.stabilizer _ z.1).subgroupOf D)
    ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) z.1).preimage continuous_subtype_val) fun x m u => (mul_smul ..).trans (congrArg _ (Units.ext u))
  obtain ⟨ρ, ρ1, ρ2⟩ : ∃ ρ : D ⧸ G.subgroupOf D → D, ρ (1 : D) = 1 ∧ ∀ c, ρ c = c := ⟨fun c => if c = (1 : D) then 1 else c.out, by simp, fun c => by by_cases e : c = (1 : D) <;> simp [e]⟩
  have zz : ∀ x y : D, (x : D ⧸ G.subgroupOf D) = y → (y • α) ^ p ^ n = (x • α) ^ p ^ n := fun x y e => by
    rw [← smul_pow', ← smul_pow', ← mul_inv_cancel_left x y, mul_smul, show (x⁻¹ * y) • α ^ p ^ n = α ^ p ^ n from Units.ext (fx _ (QuotientGroup.eq.1 e :))]
  let A := (powMonoidHom (α := D ⧸ G.subgroupOf D → (Qb p)ˣ) (p ^ n)).ker
  have mA : ∀ (a : A) c, a.1 c ^ p ^ n = 1 := fun a => congrFun a.2
  let _ : MulDistribMulAction D A := inducedModuleTorsionAction D _ _ _
  have sm : ∀ (g : D) (a : A) c, (g • a).1 c = g • a.1 (g⁻¹ • c) := fun _ _ _ => rfl
  have : Finite A := .of_injective (fun a c => (⟨a.1 c, mA a c⟩ : rootsOfUnity (p ^ n) (Qb p))) fun a b e => Subtype.ext (funext fun c => congrArg Subtype.val (congrFun e c))
  let κ (g : D) : A := ⟨fun c => (g * ρ (g⁻¹ • c)) • α / ρ c • α, funext fun c => (div_pow ..).trans (div_eq_one.2 (zz _ _ (by
    rw [ρ2, ← smul_eq_mul, ← MulAction.Quotient.smul_coe, ρ2, smul_inv_smul])))⟩
  have kk : ∀ x y, κ (x * y) = κ x * x • κ y := fun x y => Subtype.ext (funext fun c => by simp [κ, sm, mul_smul, smul_div'])
  have pw : ∀ {M : Type} [Monoid M] (a : M) x y, a ^ p ^ n = 1 → a ^ (θ (x * y)).toAdd.val = a ^ (θ x).toAdd.val * a ^ (θ y).toAdd.val := fun a x y e => by
    rw [map_mul, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ e, pow_add]
  have a1 : ∀ a : A, a ^ p ^ n = 1 := fun a => Subtype.ext a.2
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ n)
  lift ζ to (Qb p)ˣ using hζ.isUnit (NeZero.ne _)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((oG.inter ((la ζ).isOpen_fiber ζ)).inter ((la α).isOpen_fiber α)) ⟨⟨one_mem (G.subgroupOf D), one_smul _ _⟩, one_smul _ _⟩
  have nU := U.isNormal'
  have u1 : ∀ g ∈ U.toSubgroup, g.1 ∈ RootsOfUnityFixer p (p ^ n) := fun g m z => (hζ.eq_pow_of_pow_eq_one z.2).elim fun i e => e.2 ▸ (smul_pow' ..).trans (congrArg (·.1 ^ i) (hU m).1.2)
  have u2 : ∀ g ∈ U.toSubgroup, ∀ c : D ⧸ G.subgroupOf D, g⁻¹ • c = c := fun g m => QuotientGroup.mk_surjective.forall.2 fun x => QuotientGroup.eq.2 (by simpa using (hU (nU.conj_mem' g m x)).1.1)
  have u3 : ∀ g ∈ U.toSubgroup, ∀ a : A, g • a = a := fun g m a => Subtype.ext (funext fun c => by rw [sm, u2 g m]; exact Units.ext (u1 g m ⟨_, congrArg Units.val (mA a c)⟩))
  have u4 : ∀ g ∈ U.toSubgroup, κ g = 1 := fun g m => Subtype.ext (funext fun c => div_eq_one.2 (by
    rw [u2 g m, ← mul_inv_cancel_left (ρ c) (g * _), mul_smul, ← mul_assoc, (hU (nU.conj_mem' g m _)).2]))
  obtain ⟨E, _, _, _, q, i, r, cq, cr, ii, ke, rq, H⟩ := xt p D oD A n _ a1 nU U.isOpen (fun g m => ⟨u1 g m, u3 g m⟩) (fun x y => (x • κ y) ^ (θ x).toAdd.val)
    ((isLocallyConstant_of_mul_mem_invariant (M := U.toSubgroup.prod U.toSubgroup) (b := fun z : D × D => z.1 • κ z.2) (U.isOpen.prod U.isOpen) fun x m v => by simp [kk, mul_smul, u3 _ v.1, u4 _ v.2]).comp₂
      (lθ.comp_continuous continuous_fst) fun a t => a ^ t.toAdd.val) fun x y z => by
      rw [pw _ _ _ (a1 _), kk, smul_mul', mul_pow, smul_pow', mul_smul, mul_left_comm (_ ^ (θ y).toAdd.val), mul_comm (_ ^ (θ y).toAdd.val)]
  have ik : ∀ a, i a ∈ q.ker := fun a => ke.ge ⟨a, rfl⟩
  let q' (e : E) : D := ⟨q e, rq.le ⟨e, rfl⟩⟩
  have qk : ∀ e, e * (r (q' e))⁻¹ ∈ q.ker := fun e => by simp [(H _).1, q']
  have qq : ∀ a x, q' (i a * r x) = x := fun a x => Subtype.ext (by simp [q', show q (i a) = 1 from ik a, (H x).1])
  have de : ∀ e, ∃ a x, i a * r x = e := fun e => (ke.le (qk e)).imp fun a v => ⟨_, (eq_mul_inv_iff_mul_eq.1 v)⟩
  have mm : ∀ a x a' y, i a * r x * (i a' * r y) = i (a * x • a' * (x • κ y) ^ (θ x).toAdd.val) * r (x * y) := fun a x a' y => by
    rw [mul_assoc, ← mul_assoc (r x), (H x).2.1, mul_assoc, (H x).2.2, map_mul, map_mul]; simp only [mul_assoc]
  have : Finite q.ker := ke ▸ (Set.finite_range i).to_subtype
  obtain ⟨S, s1, s2, s3⟩ := du p E q cq ⟨this, fun t => ⟨n, Subtype.ext ((ke.le t.2).elim fun a e => show t.1 ^ _ = 1 by rw [← e, ← map_pow, a1, map_one])⟩, inferInstance, by
      rw [ke]; rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; rw [← map_mul, mul_comm, map_mul]⟩ (rq ▸ oD) fun f lf ef => by
    let F := f.comp (i.codRestrict _ ik)
    have eF : ∀ (x : D) a, F (x • a) = x • F a := fun x a => (ef (r x) _ _ (eq_mul_inv_iff_mul_eq.2 ((H x).2.1 a).symm)).trans (by rw [(H x).1]; rfl)
    let σ (c) (z : (Qb p)ˣ) (u : z ^ p ^ n = 1) : A := ⟨Pi.mulSingle c z, (Pi.mulSingle_pow ..).symm.trans (by rw [u]; simp)⟩
    have ζ1 : ζ ^ p ^ n = 1 := Units.ext hζ.pow_eq_one
    have gz : ∀ z : (Qb p)ˣ, z ^ p ^ n = 1 → ∃ j, ζ ^ j = z := fun z u => (hζ.eq_pow_of_pow_eq_one (congrArg Units.val u)).imp fun j e => Units.ext e.2
    obtain ⟨j, hj⟩ := gz (F (σ (1 : D) ζ ζ1)) (by rw [← map_pow, a1, map_one])
    have Fa : ∀ a, F a = (∏ c, a.1 c) ^ j := fun a => by
      rw [← Finset.prod_pow, ← congrArg F (Subtype.ext ((SubmonoidClass.coe_finsetProd ..).trans (Finset.univ_prod_mulSingle a.1)) : ∏ c, σ c _ (mA a c) = a), map_prod]
      refine Finset.prod_congr rfl fun c _ => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨l, e⟩ := gz (x⁻¹ • a.1 x) (by rw [← smul_pow', mA, smul_one])
      rw [show σ x _ (mA a x) = x • σ (1 : D) ζ ζ1 ^ l from Subtype.ext (funext fun c => by
        simp [σ, sm, Pi.mulSingle_apply, inv_smul_eq_iff, e, -smul_pow']), eF, map_pow, ← hj, pow_right_comm, e, smul_pow', smul_inv_smul]
    obtain ⟨ξ, x1, x2⟩ : ∃ ξ : (Qb p)ˣ, ξ ^ p ^ n = 1 ∧ ∀ y, F (κ y) = ξ / y • ξ := ⟨((∏ c, ρ c • α) ^ j)⁻¹, by
      rw [inv_pow, pow_right_comm, ← Finset.prod_pow, Finset.prod_congr rfl fun c _ => zz c.out _ (by simp [ρ2]), show ∏ c : D ⧸ G.subgroupOf D, (c.out • α) ^ p ^ n = 1 from Units.ext (by
        rw [Units.coe_prod, Units.val_one, ← nm1, nm, finprod_eq_prod_of_fintype]; exact Finset.prod_congr rfl fun c _ => (map_pow c.out.1 _ _).symm)]; simp, fun y => by
      rw [Fa, Finset.prod_div_distrib, smul_inv', inv_div_inv, smul_pow', div_pow, Finset.smul_prod', ← Equiv.prod_comp (MulAction.toPerm y)]; simp [mul_smul]⟩
    have cq' : Continuous q' := cq.subtype_mk _
    let b (e : E) := f ⟨_, qk e⟩ * (q' e • ξ) ^ (θ (q' e)).toAdd.val
    have hb : ∀ a x, b (i a * r x) = F a * (x • ξ) ^ (θ x).toAdd.val := fun a x => by simp only [b, qq, mul_inv_cancel_right]; rfl
    refine ⟨b, ⟨(lf.comp_continuous ((continuous_id.mul (cr.comp cq').inv).subtype_mk qk)).mul (((la ξ).comp₂ lθ fun a t => a ^ t.toAdd.val).comp_continuous cq'), fun e e' => ?_⟩, fun t => ?_⟩
    · obtain ⟨a, x, rfl⟩ := de e
      obtain ⟨a', y, rfl⟩ := de e'
      rw [mm, hb, hb, hb, show q (i a * r x) = x from congrArg Subtype.val (qq a x), ← Subgroup.smul_def, pw _ _ _ (by rw [← smul_pow', x1, smul_one])]
      rw [map_mul, map_mul, map_pow, eF, eF, x2, smul_div', smul_mul', smul_pow', ← mul_smul, div_pow]
      exact rc_ac ..
    · obtain ⟨a, e⟩ := ke.le t.2
      have : r 1 = 1 := by simpa using (H 1).2.2 1
      rw [← e, ← mul_one (i a), ← this, hb, map_one]; simpa [F] using congrArg f (Subtype.ext e)
  have oS := isOpen_of_sup_eq_top_of_relIndex_ne_zero s1 (by rw [s2, relIndex_bot_left]; exact Nat.card_pos.ne') s3
  choose u v1 v2 using fun x => show ∃! a, i a * r x ∈ S by
    obtain ⟨_, m, s, l, e⟩ := mem_sup_of_normal_left.1 (((sup_comm _ S).trans s3).ge (mem_top (r x)))
    obtain ⟨a, rfl⟩ := ke.le m
    refine ⟨a⁻¹, by simpa [← e] using l, fun a' w => ii (eq_inv_of_mul_eq_one_left (s2.le ⟨by simpa [← e, mul_assoc] using mul_mem w (inv_mem l), mul_mem (ik a') (ik a)⟩) |>.trans (map_inv i a).symm)⟩
  refine ⟨fun x => (u (inclusion h x)).1 (1 : D), ((((IsLocallyConstant.iff_exists_open u).2 fun x => ⟨_, oS.preimage (cr.const_mul (i (u x))), v1 x, fun y w => (v2 y _ w).symm⟩).comp_continuous
    (continuous_inclusion h)).comp fun a : A => a.1 (1 : D)), fun x y => ?_⟩
  have g1 : ∀ x : G, (inclusion h x)⁻¹ • ((1 : D) : D ⧸ G.subgroupOf D) = (1 : D) := fun x => QuotientGroup.eq.2 (by simp [mem_subgroupOf])
  simp only [map_mul, ← v2 _ _ (mm .. ▸ mul_mem (v1 (inclusion h x)) (v1 (inclusion h y))), coe_mul, coe_pow, Pi.mul_apply, Pi.pow_apply, sm, g1, κ, ρ1, mul_one, one_smul]
  rfl
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
