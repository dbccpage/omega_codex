import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ModuleMeasures
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open IsLocalRing Gal Function ArtinSoluble.CA
open MC (𝔸 co measureRingMap glob)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool} {κ : 𝔷.Kind}
  {k B B' ι ι' : Type} [CommRing k] [CommRing B] [IsCNL B] [CommRing B'] [IsCNL B'] [Fintype ι] [Fintype ι']
open ZetaOperatorFamily (IsMeas)
namespace CancellationLemmas₂

theorem exists_sub (dp : S.IsDeep) {U g j} (h : 𝔷.Ok r S (κ, ⟨T, U, g, j⟩)) :
    ∃ N ∈ [⊥, CommGroup.torsion T.LevelClassGroup], (r → 𝔷.Reg S κ T N) ∧ ∀ U g j, 𝔷.Ok r S (κ, ⟨T, U, g, j⟩) ↔ N ≤ U.toSubgroup := by
  suffices ∃ N ∈ [⊥, CommGroup.torsion T.LevelClassGroup], (r → 𝔷.Reg S κ T N) ∧ ∀ U g j, 𝔷.Ok r S (κ, ⟨T, U, g, j⟩) → N ≤ U.toSubgroup by
    obtain ⟨N, m, a, b⟩ := this
    exact ⟨N, m, a, fun U g j => ⟨b U g j, fun l => ⟨h.le, fun t => ⟨N, m, l, a t⟩, fun _ => ZetaOperatorFamily.isLetter dp (by exact h.le)⟩⟩⟩
  by_cases c : r → 𝔷.Reg S κ T ⊥
  · exact ⟨⊥, by simp, c, fun _ _ _ _ => bot_le⟩
  rw [Classical.not_imp] at c
  have k (U g j) (h : 𝔷.Ok r S (κ, ⟨T, U, g, j⟩)) : CommGroup.torsion T.LevelClassGroup ≤ U.toSubgroup ∧ 𝔷.Reg S κ T (CommGroup.torsion T.LevelClassGroup) := by
    obtain ⟨N, m, a⟩ := h.reg c.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    obtain rfl | rfl := m
    exacts [(c.2 a.2).elim, a]
  exact ⟨CommGroup.torsion T.LevelClassGroup, by simp, fun _ => (k _ _ _ h).2, fun _ _ _ h => (k _ _ _ h).1⟩

theorem exists_image [Nontrivial k] (φ : B →+* k) : ∃ (B' : Type) (_ : CommRing B') (_ : IsCNL B') (π : B →+* B') (_ : IsLocalHom π) (ψ : B' →+* k),
    Surjective π ∧ Injective ψ ∧ ψ.comp π = φ :=
  ⟨φ.range, inferInstance, isCNL_of_surjective_of_nontrivial _ φ.rangeRestrict_surjective, _, φ.rangeRestrict_surjective.isLocalHom, φ.range.subtype, φ.rangeRestrict_surjective,
    Subtype.val_injective, rfl⟩

theorem noDiv (e : n = 0) {N} (h : 𝔷.Reg S κ T N) {g : 𝕋 (OO W) D.K n →+* B} [IsLocalHom g] (ker : hecke (Cond.all (OO W) n {} S) ≤ RingHom.ker g) {val}
    (has : (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) g val) {θ : 𝔸 B T.LevelClassGroup} (eq : ∀ U a k, co θ U a k = val (𝔷.op n S (κ, ⟨T, U, a, k⟩))) (𝔭 : Ideal B) [𝔭.IsPrime]
    (ch : (p : B) ∉ 𝔭) : NoDiv N 𝔭 θ := by
  subst e
  obtain ⟨A, _, _, π, su, rfl⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (π : B →+* A), Surjective π ∧ RingHom.ker π = 𝔭 :=
    ⟨B ⧸ 𝔭, inferInstance, inferInstance, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have := isCNL_of_surjective_of_nontrivial π su
  have := su.isLocalHom
  rw [RingHom.mem_ker, map_natCast] at ch
  have m : (p : 𝕋 (OO W) D.K 0) ∈ maximalIdeal _ := Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem)
  have nu := map_nonunit (π.comp g) _ m
  rw [map_natCast] at nu
  have : CharZero A := (CharP.exists' A).resolve_right fun ⟨q, h, _⟩ => nu ((CharP.isUnit_natCast_iff h.1).2 ((CharP.cast_eq_zero_iff A q p).not.1 ch))
  intro ν
  have := h A (π.comp g) _ (measureRingMap π θ) (measureRingMap π ν) inferInstance (fun x m => (congrArg π (ker m)).trans π.map_zero) (has.map π) fun U a k => by
    rw [coeff_measureMap, eq, comp_apply]
  simp only [← map_mul, coeff_measureMap] at this
  exact this

variable {φ : B →+* k} {a a' c c' : (𝔷.zetaAlphabet r S).L → k} {x : ι → k} {x' : ι' → k} {μ : ι → 𝔸 B T.LevelClassGroup} {μ' : ι' → 𝔸 B T.LevelClassGroup} {f : 𝔸 B T.LevelClassGroup}

theorem isMeas_mul (dp : S.IsDeep) (h : IsMeas φ κ T a x μ) (h' : IsMeas φ κ T a x' μ') {U g j} (ok : 𝔷.Ok r S (κ, ⟨T, U, g, j⟩)) (f : 𝔸 B T.LevelClassGroup) :
    ∑ i, x i * φ (co (f * μ i) U g j) = ∑ i, x' i * φ (co (f * μ' i) U g j) := by
  let := φ.toAlgebra
  obtain ⟨N, -, -, e⟩ := exists_sub dp ok
  have s (y : k) (b : B) : b • y = y * φ b := mul_comm (φ b) y
  have := comb_mul (p := p) (U := U) (μ := μ) (x := x) (μ' := μ') (v := x')
  simp only [comb, s] at this
  exact this (fun g' j' => (h U g' j' ((e U g' j').2 ((e U g j).1 ok))).symm.trans (h' U g' j' _)) f g j

variable (φ κ f a a' c) in
def TimesAt : Prop := ∃ (m : ℕ) (x x' : Fin m → k) (μ μ' : _), IsMeas φ κ T a x μ ∧ IsMeas φ κ T a' x' μ' ∧
  IsMeas φ κ T c (fun i : Fin m × Fin m => x i.1 * x' i.2) fun i => f * μ i.1 * μ' i.2

theorem TimesAt.map {π : B →+* B'} [IsLocalHom π] {ψ : B' →+* k} (h : TimesAt κ (ψ.comp π) a a' c f) : TimesAt κ ψ a a' c (measureRingMap π f) := by
  obtain ⟨m, x, x', μ, μ', h⟩ := h
  refine ⟨m, x, x', fun i => measureRingMap π (μ i), fun i => measureRingMap π (μ' i), ?_⟩
  simp only [IsMeas, ← map_mul, coeff_measureMap]
  exact h

theorem TimesAt.isMeas (dp : S.IsDeep) (t : TimesAt κ φ a a' c f) (h : IsMeas φ κ T a x μ) (h' : IsMeas φ κ T a' x' μ') :
    IsMeas φ κ T c (fun i : ι × ι' => x i.1 * x' i.2) fun i => f * μ i.1 * μ' i.2 := fun U g j ok => by
  obtain ⟨m, y, y', ν, ν', s, s', t⟩ := t
  refine (t U g j ok).trans (.trans (b := ∑ i : Fin m × ι', y i.1 * x' i.2 * φ (co (f * ν i.1 * μ' i.2) U g j)) ?_ ?_)
  · simp only [Fintype.sum_prod_type, mul_assoc (y _), ← Finset.mul_sum, isMeas_mul dp s' h' ok]
  · simp only [Fintype.sum_prod_type_right, mul_right_comm _ (x' _), ← Finset.sum_mul, mul_right_comm f _ (μ' _), isMeas_mul dp s h ok]

theorem TimesAt.of {θ : 𝔸 B T.LevelClassGroup} (h : IsMeas φ κ T a x μ) (h' : ∀ U g j ok, a' ⟨(κ, ⟨T, U, g, j⟩), ok⟩ = φ (co θ U g j))
    (t : IsMeas φ κ T c x fun i => f * θ * μ i) : TimesAt κ φ a a' c f := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨m + 1, Matrix.vecCons 0 fun i => x (e.symm i), Matrix.vecCons 1 fun _ => 0, Matrix.vecCons 0 fun i => μ (e.symm i), fun _ => θ, ?_⟩
  simp only [IsMeas, Fintype.sum_prod_type, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add, one_mul, mul_one, mul_right_comm f _ θ]
  exact ⟨fun U g j ok => (h U g j ok).trans (e.symm.sum_comp _).symm, h', fun U g j ok => (t U g j ok).trans (e.symm.sum_comp _).symm⟩

instance local_ser {O σ τ : Type} [CommRing O] [IsCNL O] (f : Ser O σ →ₐ[O] Ser O τ) : IsLocalHom f.toRingHom := ⟨fun _ => IsUnit.of_map f _⟩

instance local_ι (𝔣 : Frame W n S) : IsLocalHom 𝔣.ι := ⟨fun a u => by
  obtain ⟨e, h⟩ := 𝔣.exists_equiv
  rw [h] at u
  exact IsUnit.of_map e _ (IsUnit.of_map _ _ u)⟩

variable (g : C.𝕋₃ (OO W) D.K →+* B) [IsLocalHom g]

variable (u κ T) in
def unit : 𝔸 B T.LevelClassGroup := glob (wildLev D.K) T (measureRingMap (g.comp ((C.in₀ (OO W) D.K).toRingHom.comp (𝔱.fr n S).ι)) (u κ).1)

theorem isUnit_unit : IsUnit (unit T u κ g) := ((u κ).isUnit.map _).map _

theorem measureMap_unit (π : B →+* B') [IsLocalHom π] : measureRingMap π (unit T u κ g) = unit T u κ (π.comp g) :=
  (ArtinSoluble.Iwasawa.push_mapCoeff ..).symm.trans (congrArg (glob (wildLev D.K) T) (measureMap_comp _ π _))

variable {g}

theorem times_of [Nontrivial k] (su : Surjective g) (h : ∀ κ T, TimesAt κ φ a a' c (unit T u κ g)) : ZetaOperatorFamily.Times u (φ.comp g) a a' c := by
  obtain ⟨B', _, _, π, _, ψ, s, i, rfl⟩ := exists_image φ
  refine ⟨B', inferInstance, inferInstance, π.comp g, ψ, (π.comp g).comp ((C.in₀ (OO W) D.K).toRingHom.comp (𝔱.fr n S).ι), inferInstance, s.comp su, i, rfl, fun _ => rfl, fun κ T => ?_⟩
  have := (h κ T).map
  rwa [measureMap_unit] at this

theorem of_times {s} (h : ZetaOperatorFamily.Times u s a a' c) : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (g : C.𝕋₃ (OO W) D.K →+* B) (_ : IsLocalHom g) (φ : B →+* k),
    Surjective g ∧ Injective φ ∧ φ.comp g = s ∧ ∀ κ T, TimesAt κ φ a a' c (unit T u κ g) := by
  obtain ⟨B, _, _, g, φ, f, _, su, i, e, hf, h⟩ := h
  obtain rfl : f = g.comp ((C.in₀ (OO W) D.K).toRingHom.comp (𝔱.fr n S).ι) := RingHom.ext hf
  exact ⟨B, inferInstance, inferInstance, g, su.isLocalHom, φ, su, i, e, h⟩

theorem timesAt (inj : Injective φ) (h : ZetaOperatorFamily.Times u (φ.comp g) a a' c) (κ T) : TimesAt κ φ a a' c (unit T u κ g) := by
  obtain ⟨A, _, _, q, _, ψ, su, i, e, h⟩ := of_times h
  have le : RingHom.ker q ≤ RingHom.ker g := by rw [← RingHom.ker_comp_of_injective q i, e, RingHom.ker_comp_of_injective g inj]
  obtain ⟨π, rfl⟩ : ∃ π : A →+* B, π.comp q = g := ⟨_, q.liftOfRightInverse_comp _ (rightInverse_surjInv su) ⟨g, le⟩⟩
  have : IsLocalHom π := ⟨su.forall.2 fun x u => (IsUnit.of_map (π.comp q) x u).map q⟩
  obtain rfl : ψ = φ.comp π := (RingHom.cancel_right su).1 e
  rw [← measureMap_unit]; exact (h κ T).map

theorem times_unique {s : C.𝕋₃ (OO W) D.K →+* k} (dp : S.IsDeep) (h : ZetaOperatorFamily.Times u s a a' c) (h' : ZetaOperatorFamily.Times u s a a' c') : c = c' := by
  obtain ⟨A, _, _, q, _, ψ, -, i, rfl, H⟩ := of_times h
  funext ⟨⟨κ, T, U, g, j⟩, ok⟩
  obtain ⟨m, y, y', ν, ν', s, s', t⟩ := H κ T
  exact (t U g j ok).trans ((timesAt i h' κ T).isMeas dp s s' U g j ok).symm

end CancellationLemmas₂
end ArtinAllFields.EF.RankInduction₂.Purity₃
