import Gln.ArtinConjecture.AllFields.CharacterSpaces.Limit.Basic
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Ends.Sheet
import Gln.ArtinConjecture.AllFields.CharacterSpaces.TerminalLink
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
noncomputable section
namespace ArtinAllFields.AdicCompletionLimits
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O B R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing B] [CommRing R] [CommRing R']

open TensorProduct in
theorem flat_descent [Algebra R R'] [Module.FaithfullyFlat R R'] {f : B →+* R} (k : ((algebraMap R R').comp f).Flat) : f.Flat := by
  let _ := f.toAlgebra
  let _ := ((algebraMap R R').comp f).toAlgebra
  have : IsScalarTower B R R' := .of_algebraMap_eq' rfl
  have : Module.Flat B R' := k
  refine Module.Flat.iff_lTensor_injective'.2 fun I => ?_
  refine (Module.FaithfullyFlat.lTensor_injective_iff_injective R R' (AlgebraTensorModule.lTensor R R I.subtype)).1 ?_
  have i := (Module.Flat.lTensor_preserves_injective_linearMap (M := R') I.subtype I.injective_subtype).comp
    (AlgebraTensorModule.cancelBaseChange B R R R' I).injective
  exact .of_comp (f := AlgebraTensorModule.cancelBaseChange B R R R' B)
    (congr(Function.Injective ⇑$(AlgebraTensorModule.lTensor_comp_cancelBaseChange B R R (M := R') I.subtype)).mp i)

section
variable {G : Type} [CommGroup G] (K : Subgroup G)
def FlatOn (χ : G → R) (J : Ideal R) : Prop :=
  ∃ f : MonoidAlgebra ℤ (G ⧸ K) →+* R ⧸ J, f.Flat ∧ ∀ t : G, f (.single (QuotientGroup.mk t) 1) = Ideal.Quotient.mk _ (χ t)
variable {K} {J : Ideal R} {g : R →+* R'}

theorem FlatOn.map {χ : G → R} (h : FlatOn K χ J) (fl : g.Flat) : FlatOn K (fun t => g (χ t)) (J.map g) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨_, hf.comp (Stalk.flat_quotient fl J), fun t => by rw [RingHom.comp_apply, e]; rfl⟩

theorem FlatOn.of_map [IsLocalRing R] [IsLocalRing R'] [l : IsLocalHom g] (χ : G →* R) (fl : g.Flat) (h : FlatOn K (fun t => g (χ t)) (J.map g)) :
    FlatOn K χ J := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra R R', g = algebraMap R R' := ⟨g.toAlgebra, rfl⟩
  obtain ⟨f, hf, e⟩ := h
  have := RingHom.flat_algebraMap_iff.1 fl
  have : Module.FaithfullyFlat R R' := .of_flat_of_isLocalHom
  have : Module.FaithfullyFlat (R ⧸ J) (R' ⧸ J.map (algebraMap R R')) :=
    .of_linearEquiv _ _ (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R' J).toLinearEquiv
  have le : K ≤ ((Ideal.Quotient.mk J).toMonoidHom.comp χ).ker := fun t ht => FaithfulSMul.algebraMap_injective _ (R' ⧸ J.map (algebraMap R R'))
    ((e t).symm.trans (by rw [(QuotientGroup.eq_one_iff t).2 ht, ← MonoidAlgebra.one_def, map_one, map_one]))
  obtain ⟨f', e'⟩ : ∃ f' : MonoidAlgebra ℤ (G ⧸ K) →+* R ⧸ J, ∀ t : G, f' (.single (QuotientGroup.mk t) 1) = Ideal.Quotient.mk _ (χ t) :=
    ⟨(MonoidAlgebra.lift ℤ _ _ (QuotientGroup.lift K _ le)).toRingHom, fun t => by simp⟩
  refine ⟨f', flat_descent (R' := R' ⧸ J.map (algebraMap R R')) ?_, e'⟩
  convert hf
  refine MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext (QuotientGroup.mk_surjective.forall.2 fun t => ?_))
  exact (congrArg (algebraMap _ (R' ⧸ J.map (algebraMap R R'))) (e' t)).trans (e t).symm
end

variable [IsLocalRing B] [IsLocalRing R] [IsLocalRing R'] {D : Ends E O}

theorem near_stalk {x : Pt O (S.Tor N) R} (h : S.IsStalkPt x) : S.Near x :=
  have := h.stalk.cnl.isAdicComplete
  .of_complete h.seed

theorem IsUniv.exists_stalk {u : Pt O (S.Tor N) B} (h : IsUniv u) : ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsNoetherianRing C)
    (g : B →+* C), IsLocalHom g ∧ g.Flat ∧ Function.Injective (Ideal.map g) ∧ S.IsStalkPt (u.map g) := by
  have := Sheet.isFFinite_coef O
  have : CharP (ResidueField B) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
    (by rw [← map_natCast (residue B), residue_eq_zero_iff]; exact Common.p_mem h.seed)
  obtain ⟨C, _, x, r, s, e⟩ := exists_isStalk p ((u.map (residue B)).map (algebraMap _ (AlgebraicClosure (ResidueField B))))
  have := s.cnl
  have := IsLocalHom.of_surjective r s.surj
  have c : Pt.centre x = u.centre := by rw [← Pt.centre_map x r, Pt.map, e, Pt.centre_map, Pt.centre_map]
  have hx : S.IsStalkPt x := ⟨c ▸ h.seed, ⟨s.cnl, residue_surjective, s.etale, s.flat⟩,
    IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective (ResidueField.lift r) ⟨RingHom.injective _, .of_comp (g := residue C) s.surj⟩).symm⟩
  obtain ⟨g, rfl⟩ := h.lift (over_of_near (near_stalk hx) c.le)
  have l := h.isLocalHom c.ge
  have fl := h.flat (near_stalk hx) s.flat
  refine ⟨C, _, inferInstance, inferInstance, g, l, fl, ?_, hx⟩
  algebraize [g]
  have : IsLocalHom (algebraMap B C) := l
  have : Module.FaithfullyFlat B C := .of_flat_of_isLocalHom
  exact Function.LeftInverse.injective (Ideal.comap_map_eq_self_of_faithfullyFlat (B := C))

theorem T_flat (h : D.AtLevel S N) {x : Pt O (S.Tor N) R} [IsNoetherianRing R] (hx : S.Near x) (fl : x.Flat) :
    FlatOn ((S.U.map (Pi.constMonoidHom (Fin N) S.H)).subgroupOf (CommGroup.torsion (S.Tor N))) (fun t => (x.chr t : R)) (D.theory.T x) := by
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := exists_fac hx
  obtain ⟨C, _, _, _, k, _, fk, -, s⟩ := hu.exists_stalk
  rw [T_map h hu.near hx]
  refine FlatOn.map (.of_map ((Units.coeHom B).comp (u.chr.comp (Subgroup.subtype _))) fk ?_) (hu.flat hx fl)
  rw [← T_map h hu.near (near_stalk s), T_eq_hat h (near_stalk s)]
  exact h.T_flat _ s

theorem T_sup_step (h : D.AtLevel S N) (h' : D.AtLevel S (N + 1)) {x : Pt O (S.Tor (N + 1)) R} (hx : S.Near x) :
    D.theory.T x ⊔ (S.eis O _).map x =
      D.theory.T (x.pull (S.trunc N)) ⊔ (S.eis O _).map x ⊔ Ideal.span {∏ i : Fin N, Sheet.rat x i.castSucc (Fin.last N) S.zeta} := by
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := exists_fac hx
  obtain ⟨C, _, _, _, k, _, -, inj, s⟩ := hu.exists_stalk
  have nat {R : Type} [CommRing R] (g : B →+* R) : Ideal.span {∏ i : Fin N, Sheet.rat (u.map g) i.castSucc (Fin.last N) S.zeta} =
      (Ideal.span {∏ i : Fin N, Sheet.rat u i.castSucc (Fin.last N) S.zeta}).map g := by rw [Ideal.map_span, Set.image_singleton, map_prod]; rfl
  have ns := near_stalk s
  simp only [nat, T_map h' hu.near hx, Pt.map_pull, T_map h hu.near.trunc (g := g) hx.trunc, ideal_map, ← Ideal.map_sup]
  refine congrArg _ (inj ?_)
  simp only [← nat, ← T_map h' hu.near ns, ← Pt.map_pull, ← T_map h hu.near.trunc (g := k) ns.trunc, ← ideal_map, Ideal.map_sup]
  generalize u.map k = y at s ns
  obtain ⟨μ, hμ⟩ := h.step D.e₀ y s
  replace hμ := hμ (D.e₀ N)
  rw [Function.update_eq_self] at hμ
  rw [T_eq_hat h' ns, T_eq_hat h ns.trunc]
  refine eq_of_forall_ge_iff fun K => ?_
  by_cases le : (S.eis O _).map y ≤ K
  swap; simp only [sup_le_iff, le, and_false, false_and]
  have cut := congrArg (· ≤ K) hμ.cut
  simp only [sup_le_iff, le, (Ideal.map_mono (IU_le_eis_ideal _)).trans le, and_true, Ideal.span_singleton_le_iff_mem] at cut ⊢
  obtain ⟨c, hc⟩ := hμ.reduce
  have := ns.pComplete
  have a := Sheet.aug_congr (Ideal.map_mono le hc)
  have q0 : (F.q : C ⧸ K) = 0 := by
    obtain ⟨m, hm, e⟩ := F.q_spec
    have := Ideal.Quotient.eq_zero_iff_mem.2 (le (Ideal.mem_map_of_mem y p_mem_eis))
    rw [map_natCast, map_natCast] at this
    rw [e, Nat.cast_pow, this, zero_pow hm.ne']
  have e : Ideal.Quotient.mk K (S.endLValue (D.e₀ N) μ) = Ideal.Quotient.mk K (aug C _ μ) := by unfold endLValue; split <;> simp [q0]
  rw [cut, ← Ideal.Quotient.eq_zero_iff_mem, e, a, Ideal.Quotient.eq_zero_iff_mem, map_mul, Ideal.unit_mul_mem_iff_mem _ (c.isUnit.map _)]
  simp only [map_prod, Pt.aug_taylor, Sheet.rat]

variable (P : D.PartI) (hS : S.Large)
include P hS

theorem T_le_iff (one : ∀ x : Pt O (S.Tor 1) R, S.Near x → D.theory.T x = (S.GlobalCharacterIdeal O 0).map x) {x : Pt O (S.Tor (n + 1)) R} (hx : S.Near x)
    {K : Ideal R} (le : (S.eis O _).map x ≤ K) :
    D.theory.T x ≤ K ↔ ∀ j i, i < j → Sheet.rat x i j S.zeta ∈ maximalIdeal R → Sheet.rat x i j S.zeta ∈ K := by
  induction n with
  | zero => exact iff_of_true ((one x hx).trans_le ((Ideal.map_mono (IU_le_eis_ideal _)).trans le)) fun j i h => by omega
  | succ n ih =>
    have e := congrArg (· ≤ K) (T_sup_step (P.atLevel hS n) (P.atLevel hS _) hx)
    simp only [sup_le_iff, le, and_true, Ideal.span_singleton_le_iff_mem] at e
    rw [e, ih hx.trunc (Ideal.map_le_iff_le_comap.2 fun a ha => le (Ideal.mem_map_of_mem x (eis_succ.ge (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)))))]
    simp only [Fin.forall_fin_succ' (n := n + 1), Sheet.rat_trunc, Fin.castSucc_lt_castSucc_iff, (Fin.le_last _).not_gt, false_imp_iff, and_true,
      Fin.castSucc_lt_last, true_imp_iff]
    obtain ⟨i, hi, l, un⟩ := hx.seed.seed (Fin.last _) n.succ_pos
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi.ne
    have m (j : Fin (n + 1)) : Sheet.rat x j.castSucc (Fin.last _) S.zeta ∈ maximalIdeal R ↔ j = i := Sheet.mem_ratios.symm.trans
      ⟨fun h => Fin.castSucc_inj.1 (un _ j.castSucc_lt_last h), fun h => h ▸ l.zeta_mem⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      Ideal.unit_mul_mem_iff_mem _ (IsUnit.prod_iff.2 fun j hj => not_not.1 (mt (m j).1 (Finset.ne_of_mem_erase hj)))]
    simp only [m, forall_eq]

theorem sheet_sup_globalCharacterIdeal_of_near {x : Pt O (S.Tor (n + 1 + 1)) R} (hx : S.Near x) {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (hθ : D.IsKatz θ)
    (le : (x.pull (S.trunc _)).centre ≤ 𝔰) : D.theory.sheet x ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map x =
      D.theory.sheet (x.pull (S.trunc _)) ⊔ (S.GlobalCharacterIdeal O (Fin.last _) ⊔ tors O _).map x ⊔ Ideal.span {aug R _ (θ.L x), S.int (θ.L x) F.dε} := by
  have h := P.atLevel hS n
  have h' := P.atLevel hS (n + 1)
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := exists_fac hx
  obtain ⟨C, _, _, _, k, _, -, inj, s⟩ := hu.exists_stalk
  rw [Pt.map_pull, Pt.centre_map] at le
  have nat {R : Type} [CommRing R] [IsLocalRing R] {g : B →+* R} (hg : S.Near (u.map g)) :
      Ideal.span {aug R _ (θ.L (u.map g)), S.int (θ.L (u.map g)) F.dε} = (Ideal.span {aug B _ (θ.L u), S.int (θ.L u) F.dε}).map g := by
    have := hu.near.pComplete
    have := hg.pComplete
    rw [Ideal.map_span, Set.image_pair, Sheet.L_map hu.near le hg, aug_mapCoeff, map_int _ isFn_dε]
  have ns := near_stalk s
  obtain ⟨A, _, _, y, j, sy, -, e, H⟩ := P.saturation_sup_globalCharacterIdeal hS s
  have := sy.stalk.cnl.isNoetherianRing
  replace H := H _ _ (mem_sheet h' ns s.stalk.flat) (mem_sheet h (near_stalk sy) sy.stalk.flat) 𝔰 θ hθ (by rwa [Pt.map_pull, Pt.centre_map])
  rw [← sheet_map h (near_stalk sy) (e ▸ ns.trunc), ← e] at H
  simp only [nat ns, sheet_map h' hu.near ns, Pt.map_pull, sheet_map h hu.near.trunc (g := k) ns.trunc, ideal_map, ← Ideal.map_sup] at H
  simp only [nat hx, sheet_map h' hu.near hx, Pt.map_pull, sheet_map h hu.near.trunc (g := g) hx.trunc, ideal_map, ← Ideal.map_sup]
  exact congrArg _ (inj H)

theorem sheet_trunc_le {x : Pt O (S.Tor (n + 1 + 1)) R} (hx : D.theory.IsPointOfSheet x) : D.theory.sheet (x.pull (S.trunc _)) ≤ (S.GlobalCharacterIdeal O (Fin.last _)).map x := by
  obtain ⟨θ, hθ⟩ := (P.atLevel hS n).exists_katz _ hx.1.trunc.seed
  have e := sheet_sup_globalCharacterIdeal_of_near P hS hx.1 hθ le_rfl
  rw [hx.2, bot_sup_eq] at e
  exact (le_sup_left.trans le_sup_left).trans e.ge

end ArtinAllFields.AdicCompletionLimits
