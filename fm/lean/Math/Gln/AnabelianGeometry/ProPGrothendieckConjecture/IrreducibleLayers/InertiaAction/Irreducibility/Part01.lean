import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Lemmas.ClosedSurfaceCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.InnerGroupReducible
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismExtensionTrace

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Multiplicative ProPGrothendieck.IR.J2
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.MeasureValuedCocycles (Pf continuous_hom_ext_of_topological_generators continuous_hom_padicInt_ext_one)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {p h k : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [Pf F]
theorem exists_padicInt_hom_with_generator_values (S : CuspidalExtension.ProPSurfaceGroup p h k F) (u v : Fin h → ℤ_[p]) (w : Fin k → ℤ_[p]) (e : ∑ i, w i = 0) :
    ∃ l : F →ₜ* Multiplicative ℤ_[p], (∀ i, l (S.a i) = ofAdd (u i)) ∧ (∀ i, l (S.b i) = ofAdd (v i)) ∧ ∀ i, l (S.c i (ofAdd 1)) = ofAdd (w i) :=
  have := (CuspidalExtension.padicPowersInProPGroups_holds p).1
  (CuspidalExtension.surfaceUniversalProperty_holds p _ _ F S (Multiplicative ℤ_[p]) (CuspidalExtension.padicPowersInProPGroups_holds p).2.1 (fun i => ofAdd (u i)) (fun i => ofAdd (v i)) (fun i => ofAdd (w i)) (by simp [CuspidalExtension.rel, List.prod_ofFn, ← ofAdd_sum, e])).exists
theorem exists_family_padicInt_hom_any_values (S : CuspidalExtension.ProPSurfaceGroup p h k F) : ∃ (r : ℕ) (z : Fin h ⊕ Fin h ⊕ Fin r → F), k ≤ r + 1 ∧ ∀ w : _ → ℤ_[p], ∃ l : F →ₜ* Multiplicative ℤ_[p], ∀ i, l (z i) = ofAdd (w i) := by
  rcases k with _ | k
  · refine ⟨0, Sum.elim S.a (Sum.elim S.b Fin.elim0), by omega, fun w => (exists_padicInt_hom_with_generator_values S (w <| .inl ·) (w <| .inr <| .inl ·) 0 (by simp)).imp fun l o => ?_⟩
    rintro (i | i | i)
    exacts [o.1 i, o.2.1 i, i.elim0]
  · refine ⟨k, Sum.elim S.a (Sum.elim S.b fun i => S.c i.succ (ofAdd 1)), le_rfl, fun w => (exists_padicInt_hom_with_generator_values S (w <| .inl ·) (w <| .inr <| .inl ·)
      (Fin.cons (-∑ i, w (.inr (.inr i))) fun i => w (.inr (.inr i))) (by simp [Fin.sum_univ_succ])).imp fun l o => ?_⟩
    rintro (i | i | i)
    exacts [o.1 i, o.2.1 i, o.2.2 _]
theorem card_le_two_mul_genus_add_of_dual_family (S : CuspidalExtension.ProPSurfaceGroup p h k F) {J : Type} [Fintype J] [DecidableEq J] (z : J → F) (T : J → F →* Multiplicative ℤ_[p]) (c : ∀ j, Continuous (T j)) {m : ℤ_[p]} (m0 : m ≠ 0)
    (e : ∀ j i, (T j (z i)).toAdd = if j = i then m else 0) : Fintype.card J ≤ 2 * h + k := by
  have : LinearIndependent ℤ_[p] fun j (i : Fin h ⊕ Fin h ⊕ Fin k) => (T j (Sum.elim S.a (Sum.elim S.b fun i => S.c i (ofAdd 1)) i)).toAdd := Fintype.linearIndependent_iff.2 fun a o j => by
    let Λ : F →* Multiplicative ℤ_[p] :=
      { toFun := fun u => ofAdd (∑ j, a j * (T j u).toAdd)
        map_one' := by simp
        map_mul' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
    have hΛ : ∀ u, Λ u = 1 ↔ ∑ j, a j * (T j u).toAdd = 0 := fun u => Iff.rfl
    have E := continuous_hom_ext_of_topological_generators S.dense Λ 1 (continuous_ofAdd.comp (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_toAdd.comp (c j)))) continuous_const (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact (hΛ _).2 (by simpa using congrFun o (.inl i))
      · exact (hΛ _).2 (by simpa using congrFun o (.inr (.inl i)))
      · exact (hΛ _).2 (by simpa using congrFun o (.inr (.inr i))))
    simpa [e, m0] using (hΛ _).1 (DFunLike.congr_fun E (z j))
  simpa [two_mul, add_assoc] using this.fintype_card_le_finrank
theorem Sn_of_padicInt_hom_ne_one {O : Subgroup F} (o : IsOpen (O : Set F)) (l : O →* Multiplicative ℤ_[p]) (c : Continuous l) (y : O) (e : l y ≠ 1) : HasInfiniteOrderInHomology p O y :=
  ⟨_, SurfaceGroupOuterActions.C.isZeroExtendedHom_dite o (h := fun u => (l u).toAdd) (continuous_toAdd.comp c) fun u v => by simp, by simpa using e⟩
theorem profinite_of_isOpen_subgroup {O : Subgroup F} (o : IsOpen (O : Set F)) : Pf O :=
  have : CompactSpace O := isCompact_iff_compactSpace.mp (O.isClosed_of_isOpen o).isCompact
  {}
end
theorem mem_of_conjNormal_fixes_padic_characters {p g n : ℕ} [Fact p.Prime] (X : HyperbolicMarkedExtension p g n) (p2 : p ≠ 2) (g2 : 2 ≤ g) {O : Subgroup X.F} [O.Normal] (o : IsOpen (O : Set X.F)) (q : X.F)
    (h : ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (MulAut.conjNormal q y) = l y) : q ∈ O := by
  classical
  let U : Subgroup X.F :=
    { carrier := {u | ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (MulAut.conjNormal u y) = l y}
      mul_mem' := fun a b l c y => by rw [map_mul, MulAut.mul_apply, a l c, b l c]
      one_mem' := fun l c y => by simp
      inv_mem' := fun a l c y => by rw [← a l c]; simp }
  have le : O ≤ U := fun u m l c y => by
    rw [show MulAut.conjNormal u y = ⟨u, m⟩ * y * ⟨u, m⟩⁻¹ from Subtype.ext (by simp)]
    simp
  have := O.quotient_finite_of_isOpen o
  have := O.finiteIndex_of_finite_quotient
  have sf : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ h k, Nonempty (CuspidalExtension.ProPSurfaceGroup p h k V) ∧ (k = 0 ↔ n = 0) ∧ 2 * h + k = V.index * (2 * g + n - 2) + 2 := fun V v => openSubgroupIsSurfaceGroup_holds₃ p g n X ⟨V, v⟩ p2
  have o' := Subgroup.isOpen_mono le o
  have := profinite_of_isOpen_subgroup o
  have := profinite_of_isOpen_subgroup o'
  obtain ⟨a, b, ⟨S⟩, -, a1⟩ := sf O o
  obtain ⟨a', b', ⟨S'⟩, -, a2⟩ := sf U o'
  obtain ⟨r, z, r1, s⟩ := exists_family_padicInt_hom_any_values S
  choose l hl using fun i => s fun k => if i = k then 1 else 0
  choose T cT hT using fun i => i2_tr o le (l i).toMonoidHom (l i).continuous fun u m => m _ (l i).continuous
  have r := card_le_two_mul_genus_add_of_dual_family S' (Subgroup.inclusion le ∘ z) T cT (m := O.relIndex U) (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero) fun j i => by simp [hT, hl]
  simp only [Fintype.card_sum, Fintype.card_fin] at r
  by_contra m
  have := Nat.mul_le_mul_right (2 * g + n - 2) (Nat.succ_le_of_lt (Subgroup.index_strictAnti (lt_of_le_not_ge le fun b => m (b h))))
  rw [Nat.succ_mul] at this
  omega
theorem layerFreeFaithfulOnHomology_holds : LayerFreeFaithfulOnHomology := by
  classical
  intro p _ g n X D O p2 g2 _ ⟨o, sb⟩
  have : O.Normal := ⟨fun y m q => by simpa [CuspidalExtension.kernelConj_j_eq_conj] using sb (X.M.j q) y m⟩
  refine ⟨fun n0 => ?_, fun q m => ?_, fun f _ f1 fc le c => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0.bot_lt
    have := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.alpha_free p _ _ _ ⟨n0.bot_lt, X.hy, X.M.S.one, X.M.S.univ⟩
    obtain ⟨h, e, h2⟩ : ∃ h, 2 * g + n = h + 1 ∧ 2 ≤ h := ⟨2 * g + n - 1, by omega⟩
    rw [e] at this
    obtain ⟨x, hx⟩ := this
    refine ⟨h, fun i => x i, h2, fun P _ _ hP α => ?_⟩
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := hx P hP α
    refine ⟨t.comp (Subgroup.topEquiv (G := X.F)).symm.toMonoidHom, ⟨t1.comp_continuous (continuous_id.subtype_mk _), funext fun i => by exact t2 i⟩, fun s ⟨s1, s2⟩ => ?_⟩
    rw [← t3 (s.comp (Subgroup.subtype _)) ⟨s1.comp_continuous continuous_subtype_val, congrFun s2⟩]
    rfl
  · by_contra! u
    refine m (mem_of_conjNormal_fixes_padic_characters X p2 g2 o q fun l c y => by_contra fun e => u y y.2 ?_)
    simpa using Sn_of_padicInt_hom_ne_one o l c (MulAut.conjNormal q y * y⁻¹) (by rwa [map_mul, map_inv, ne_eq, mul_inv_eq_one])
  obtain ⟨⟨k, i, q, e, cs⟩, H⟩ := OrbifoldSurfaceGroup.wt_SH p g n X.F X.M.S O X.hy c.pos o
  obtain ⟨⟨h, T, -, hT⟩, -⟩ := H k i q e cs
  have := profinite_of_isOpen_subgroup o
  obtain ⟨y, y1⟩ : ∃ y, f y ≠ 1 := by simpa [MonoidHom.ext_iff] using f1
  obtain ⟨b', -, v', m', t', e'⟩ := (cs.2 c y).exists
  obtain ⟨b, rfl, v, m, t, e1⟩ := (cs.2 c 1).exists
  have ne : b ≠ b' := by
    rintro rfl
    have := congrArg f e1
    rw [e'] at y1
    simp only [map_mul, map_one, fc, show f v = 1 from le m, show f v' = 1 from le m'] at this y1
    exact y1 this.symm
  obtain ⟨l, -, -, hl⟩ := exists_padicInt_hom_with_generator_values T 0 0 (Pi.single b 1 - Pi.single b' 1) (by simp)
  have l1 : l.comp (T.c b) = .id _ := have := (CuspidalExtension.padicPowersInProPGroups_holds p).1; ((CuspidalExtension.padicPowersInProPGroups_holds p).2.2 _ (CuspidalExtension.padicPowersInProPGroups_holds p).2.1 (ofAdd 1)).unique ((hl b).trans (by simp [ne])) rfl
  obtain ⟨u, w, hw⟩ := hT b
  have := O.quotient_finite_of_isOpen o
  refine Sn_of_padicInt_hom_ne_one o l.toMonoidHom l.continuous ⟨_, O.pow_index_mem _⟩ fun z => ?_
  have E : (⟨v, m⟩ * (w * T.c b (ofAdd (u : ℤ_[p])) * w⁻¹) * ⟨v, m⟩⁻¹ : O) ^ O.index = ⟨_, O.pow_index_mem (X.M.S.c (i b) (ofAdd 1))⟩ ^ p ^ e b := Subtype.ext (by
    have cm : X.M.S.c (i b) (ofAdd (p ^ e b)) * X.M.S.c (i b) t = X.M.S.c (i b) t * X.M.S.c (i b) (ofAdd (p ^ e b)) := by rw [← map_mul, mul_comm, map_mul]
    rw [Subgroup.coe_pow, Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_mul, hw, ← pow_mul, mul_comm O.index, pow_mul, ← OrbifoldSurfaceGroup.sh_nat, Nat.cast_pow]
    congr 1
    rw [show (v * (q b * X.M.S.c (i b) (ofAdd (p ^ e b)) * (q b)⁻¹) * ((⟨v, m⟩ : O)⁻¹ :) : X.F) = (v * q b) * X.M.S.c (i b) (ofAdd (p ^ e b)) * (v * q b)⁻¹ by simp [mul_assoc],
      eq_inv_of_mul_eq_one_left e1.symm, inv_inv, mul_assoc, cm, inv_mul_cancel_left])
  have E := congrArg l.toMonoidHom E
  rw [map_pow, map_pow, z, one_pow] at E
  simp only [map_mul, map_inv, mul_inv_cancel_comm] at E
  rw [show l.toMonoidHom (T.c b _) = _ from DFunLike.congr_fun l1 _] at E
  simpa [Subgroup.index_ne_zero_of_finite] using congrArg toAdd E
end ProPGrothendieck.IR.LogKillsPowerClasses
