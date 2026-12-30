import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.Correspondence
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
import Gln.ArtinConjecture.AllFields.Chains.Pullback
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N g : ℕ} [Fact p.Prime] {K R 𝒟 V W W' M M' : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup 𝒟] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [AddCommGroup M] [AddCommGroup M'] {X : Side p K} {S 𝔲 : Set (Pl K)} {U : Subgroup (GA K N)}
  {ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟} {𝒮₂ : Submodule R (GA K N → V)} {𝒮₁ : Submodule R (GA K N → W)} {A : Set (Pos K)} {c : Ker N N K 𝒟}
  {t : Test N K 𝒟 V W} {f : GA K N → V} {s : List (SubspaceFlagVertex K N)} {r r' : List (FibreVertex₂ K N × SubspaceFlagVertex K N)} {x : Pt N N K → 𝒟 →+ W}

theorem valid_base (st : ∀ γ, ∀ f ∈ 𝒮₁, (fun a => f ((X.emb γ)⁻¹ * a)) ∈ 𝒮₁) : (X.sys 𝒮₁ A).Valid :=
  have v := BorelIwasawa.valid_sys (S := ∅) (U := ⊥) (π := 𝒮₁) (A := A) X
  ⟨v.1, v.2, v.3, v.4, v.5, v.6, fun _ _ _ _ => le_rfl, v.8, fun γ _ => st γ, v.10⟩

theorem map_pairUp (γ : GeneralLinearOver K N × GeneralLinearOver K N) : (r.map (Prod.map (γ.1 • ·) (γ.2 • ·))).map pairUp = (r.map pairUp).map (Tr.movePairVertex γ) := by
  simp only [List.map_map]; exact List.map_congr_left fun v _ => Tr.pairUp_act γ v.1 v.2

theorem IsNegligibleSimplex.anti (h : IsNegligibleSimplex A r) (le : r' ⊆ r) : IsNegligibleSimplex A r' :=
  h.imp (.imp_right fun ⟨F, a, b, k⟩ => ⟨F, a, b, fun v m => k v (List.map_subset _ le m)⟩) fun ⟨F, k, n⟩ => ⟨F, fun v m => k v (List.map_subset _ le m), n⟩

theorem IsNegligibleSimplex.act (h : IsNegligibleSimplex A r) (γ : GeneralLinearOver K N × GeneralLinearOver K N) : IsNegligibleSimplex A (r.map (Prod.map (γ.1 • ·) (γ.2 • ·))) := by
  refine h.imp (.imp_right fun ⟨F, a, b, k⟩ => ⟨Tr.moveIso γ.1 F, by simpa, by simpa, ?_⟩) fun ⟨F, k, n⟩ => ⟨(Tr.moveIso γ.1 F.1, Tr.moveIso γ.2 F.2), ?_, ?_⟩
  · refine List.forall_mem_map.2 (List.forall_mem_map.2 fun v m => ?_)
    rw [Prod.map, Tr.forget_act γ.1 v.1 v.2]
    exact ⟨F, k _ (List.mem_map_of_mem m), rfl⟩
  · rw [map_pairUp]; exact List.forall_mem_map.2 fun v m => ⟨F, k v m, rfl⟩
  · rwa [Tr.finrank_move, Tr.finrank_move]

theorem dead_of_finrank_ne {F G : CoordSubspace K N} (sh : Shares (r.map Prod.fst) (F, finrank K G)) (h : G = ⊥ ∨ G = ⊤ ∨ ∀ v ∈ r, G ∈ v.2.fl) (n : finrank K F ≠ finrank K G) :
    IsNegligibleSimplex A r := .inr ⟨(F, G), List.forall_mem_map.2 fun v m => ⟨sh _ (List.mem_map_of_mem m), h.imp_right (.imp_right (· v m))⟩, n⟩

theorem dead_of_fib_bd (h : (fib K N N).bd (r.map Prod.fst)) : IsNegligibleSimplex A r := by
  obtain ⟨F, ⟨n, sh⟩ | ⟨n, sh⟩⟩ := h
  · exact dead_of_finrank_ne (F := F) (G := ⊥) (by simpa) (.inl rfl) fun e => n ((Tr.ends_iff e.symm).1 rfl)
  · exact dead_of_finrank_ne (F := F) (G := ⊤) (by simpa) (.inr (.inl rfl)) fun e => n ((Tr.ends_iff e.symm).2 rfl)

theorem dead_of_not_mem_alive (hA : A = ∅ ∨ A = .univ) (ok : (fib K N N).ok (r.map Prod.fst)) (le : r.map Prod.snd ⊆ s) {a} (n : a ∉ X.alive A s) : IsNegligibleSimplex A r := by
  simp only [Side.alive, Side.Allows, Set.mem_setOf_eq, not_forall, not_or] at n
  obtain ⟨G, sh, b, t, n⟩ := n
  obtain ⟨F, hF⟩ := ok (finrank K G) (Submodule.one_le_finrank_iff.2 b) (by simpa using Submodule.finrank_lt t)
  by_cases e : finrank K F = finrank K G
  · exact .inl ⟨hA.resolve_right fun e => n (by simp [e]), F, mt (Tr.ends_iff e).1 b, mt (Tr.ends_iff e).2 t,
      List.forall_mem_map.2 fun _ m => ⟨_, hF _ (List.mem_map_of_mem m), rfl⟩⟩
  · exact dead_of_finrank_ne hF (.inr (.inr fun v m => sh _ (le (List.mem_map_of_mem m)))) e

theorem isSchwartz_comp_move {H : Mat K N N → M} (h : IsSch (invOn N S) H) (T γ) : IsSch (invOn N S) fun y => H (move T γ y) :=
  (h.precomp (moveHomeo T γ).isClosedEmbedding).mono fun _ => (move_invOn γ).1

theorem isSch_apply_of_mem_sch (m : x ∈ homValuedSchwartz 𝒟 S 𝒮₁) (a) : IsSch (invOn N S) fun y => x (a, y) := m.1.comp (· a) rfl

theorem valid_sys (st : ∀ g, ∀ f ∈ 𝒮₁, (fun a => f (g * a)) ∈ 𝒮₁) : (sys X S 𝔲 ρ 𝒮₁ A).Valid where
  act_one _ := Prod.ext (one_smul _ _) (one_smul _ _)
  act_mul _ _ _ := Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)
  free _ _ h := Prod.ext (mul_eq_right.1 (congrArg (·.1.g) h)) (mul_eq_right.1 (congrArg (·.2.g) h))
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one _ := by ext; simp [sys, mv_one]
  ρ_mul _ _ _ := by ext; simp [sys, mv_mul]
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ le _ h z n := h z fun k => n (k.anti le)
  sub_act γ _ x m := ⟨((isSchwartz_comp_move m.1 𝔲ᶜ γ⁻¹).comp (fun v a => (v (X.emb γ⁻¹.1 * a)).comp (ρ γ⁻¹).toAddMonoidHom) rfl :),
    fun y D => st (X.emb γ⁻¹.1) _ (m.2 (move 𝔲ᶜ γ⁻¹ y) (ρ γ⁻¹ D))⟩
  null_act γ _ _ h := mem_vanish.2 fun z n => by
    simp only [sys]
    rw [mem_vanish.1 h _ fun k => n (k.act γ)]; rfl

namespace IsKer
variable (hc : IsKer S 𝔲 c ρ)
include hc

theorem push_mem (m : x ∈ homValuedSchwartz 𝒟 S 𝒮₁) (r) : pairedIntegralPush c r x ∈ 𝒮₁ := by
  rw [show pairedIntegralPush c r x = _ from funext fun a => vint_comp_eq_sum_fiber (hc.dist _) m.1 (· a) rfl, ← Finset.sum_fn]
  refine sum_mem fun v k => ?_
  obtain ⟨y, rfl⟩ := m.1.finite.mem_toFinset.1 k
  exact m.2 y _

theorem push_map (m : x ∈ homValuedSchwartz 𝒟 S 𝒮₁) (L : W →+ W') (r) : (pairedIntegralPush c r fun z => L.comp (x z)) = L ∘ pairedIntegralPush c r x :=
  funext fun a => vint_addMonoidHom_comp (hc.dist _) (isSch_apply_of_mem_sch m a) L

theorem cob_push (m : x ∈ homValuedSchwartz 𝒟 S 𝒮₁) (a) : cob (pairedIntegralPush c · x) r a = vectorValuedIntegral₂ (fun Y => cob (c · Y) (r.map pairUp)) fun y => x (a, y) := by
  rw [vint_cob_comm hc.dist (isSch_apply_of_mem_sch m a), ArtinSoluble.Z.K.cob_map]
  exact ArtinSoluble.Z.K.map_cob (Pi.evalAddMonoidHom (fun _ => W) a) (pairedIntegralPush c · x) r

theorem isCap : (sys X S 𝔲 ρ 𝒮₁ A).IsCap (X.sys 𝒮₁ A) Prod.fst forget g (pairedIntegralPush c) where
  act γ v := Tr.forget_act γ.1 v.1 _ _
  lin r _ := ⟨fun x m y k => funext fun a => vint_add_right (hc.dist _) (isSch_apply_of_mem_sch m a) (isSch_apply_of_mem_sch k a), fun u x m => hc.push_map m (smulAddHom R W u) r⟩
  eqv γ r _ x m := funext fun a => by
    have s := isSch_apply_of_mem_sch m ((X.emb γ.1)⁻¹ * a)
    simp only [pairedIntegralPush, sys, Side.sys_ρ, map_pairUp, mv]
    rw [← vint_image_of_surjective (e := move 𝔲ᶜ γ) (moveHomeo 𝔲ᶜ γ).surjective]
    simp only [← move_mul, inv_mul_cancel, move_one, Prod.fst_inv, map_inv X.emb]
    rw [vectorValuedIntegral_congr₂ (s.comp (·.comp (ρ γ⁻¹).toAddMonoidHom) rfl) (hc.sym γ _)]
    exact (vint_comp_eq_vint_map_measure ((hc.dist _).map (ρ γ).toAddMonoidHom) s _).trans (by simp)
  sub _ r _ _ x m := hc.push_mem m r
  null r r' le _ x m z := mem_vanish.2 fun a al => by
    by_cases k : IsNegligibleSimplex A r
    · obtain ⟨rfl, F, b, t, sh⟩ | ⟨F, sh, n⟩ := k
      · exact (((al F sh).resolve_left b).resolve_left t).elim
      · exact vint_eq_zero_of_measure_zero (isSch_apply_of_mem_sch m a) fun Y => hc.supp _ F Y (fun v m => sh v (List.map_subset _ le m)) n
    · obtain rfl : x = 0 := funext fun y => z y k
      exact vint_const_zero (hc.dist _).empty

end IsKer

theorem IsCoc.isCocycle (hc : IsCoc S 𝔲 c ρ) : (sys X S 𝔲 ρ 𝒮₁ A).IsCocycle (X.sys 𝒮₁ A) Prod.fst forget g (pairedIntegralPush c) :=
  ⟨hc.isCap, fun _ _ _ _ _ m => mem_vanish.2 fun a _ => (hc.cob_push m a).trans (vint_eq_zero_of_measure_zero (isSch_apply_of_mem_sch m a) (hc.closed _))⟩

theorem cut_cases {T j} {𝒯 : Submodule R (Pt N N K → 𝒟 →+ W)} (h : ∀ b : GA K N, {z | lat X T U j z = b • (U : Set (GA K N))}.indicator x ∈ 𝒯) (l) :
    {z | lat X T U j z = l}.indicator x ∈ 𝒯 := by
  obtain e | ⟨z, rfl⟩ := {z | lat X T U j z = l}.eq_empty_or_nonempty
  · rw [e, Set.indicator_empty']; exact zero_mem _
  · exact h _

theorem IsLvl.cut_mem (h : IsLvl X S 𝔲 U) (cut : ∀ b, ∀ f ∈ 𝒮₁, cutAt (S \ 𝔲) U b f ∈ 𝒮₁) (m : x ∈ homValuedSchwartz 𝒟 S 𝒮₁) (j) :
    ∀ l, {z | lat X (S \ 𝔲) U j z = l}.indicator x ∈ homValuedSchwartz 𝒟 S 𝒮₁ := cut_cases fun b => by
  have e (y) : (fun a => {z | lat X (S \ 𝔲) U j z = b • (U : Set (GA K N))}.indicator x (a, y)) =
      if gOf (S \ 𝔲) y ∈ back X (S \ 𝔲) U b j then cutAt (S \ 𝔲) U b fun a => x (a, y) else 0 := by
    ext1 a; simp only [Set.indicator_apply, Set.mem_setOf_eq, h.lat_eq, ite_and, ite_apply, cutAt, Pi.zero_apply]
  refine ⟨?_, fun y D => ?_⟩
  · rw [funext e]
    refine isSch_apply_of_locally_constant m.1 (fun y v => if gOf (S \ 𝔲) y ∈ back X (S \ 𝔲) U b j then cutAt (S \ 𝔲) U b v else 0) (by simp [funext_iff, cutAt]) fun y k => ?_
    have c := continuousAt_gOf (T := S \ 𝔲) h.lev.finite Set.diff_subset k
    have o := clopen_back (T := S \ 𝔲) X h.isOpen b j
    by_cases q : gOf (S \ 𝔲) y ∈ back X (S \ 𝔲) U b j
    · filter_upwards [c.eventually_mem (o.2.mem_nhds q)] with z k; simp only [k, q]
    · filter_upwards [c.eventually_mem (o.1.compl_mem_nhds q)] with z (k : _ ∉ back X (S \ 𝔲) U b j); simp only [k, q]
  · simp only [funext_iff.1 (e y)]
    split_ifs
    · convert cut b _ (m.2 y D) using 2; unfold cutAt; split_ifs <;> rfl
    · exact 𝒮₁.zero_mem

namespace IsTest
variable (h : IsTest X S 𝔲 U t ρ 𝒮₂ 𝒮₁)
include h

theorem isFn (m : f ∈ 𝒮₂) : IsFn p S 𝔲 (t · f) :=
  ⟨h.lev, h.le, h.smooth.comp (· f), fun x u k => congrFun (h.unram x u k) f, h.left f m, h.right f m, h.supp f m⟩

theorem valid₂ : (X.sys 𝒮₂ A).Valid := valid_base h.source
theorem valid₁ : (X.sys 𝒮₁ A).Valid := valid_base fun _ => h.target _

theorem cut_one (m : f ∈ 𝒮₂) (j) : ∀ l, {z | lat X (S \ 𝔲) U j z = l}.indicator (corr X S 𝔲 (t · f)) ∈ homValuedSchwartz 𝒟 S 𝒮₁ := cut_cases fun b => by
  refine ⟨(h.isFn m).isSch_indicator_corr h.1 b j, fun y D => ?_⟩
  obtain n | k := em' (y ∈ invOn N S)
  · convert 𝒮₁.zero_mem using 2 with a
    rw [Set.indicator_apply_eq_zero.2 fun _ => corr_eq_zero_of_not_mem_invOn X n]; rfl
  obtain ⟨g, r⟩ := exists_rel h.lev.finite k
  obtain ⟨Q, c⟩ := (h.isFn m).car
  have (x : GA K N) : (fun a => carried X S 𝔲 U (t · f) b x a D) ∈ 𝒮₁ := by
    convert h.target (x * b⁻¹) _ (h.maps f m (X.cls b / X.cls x) D x) using 2
    unfold carried cutAt; split_ifs <;> rfl
  simp only [funext_iff.1 ((h.isFn m).cut_eq h.1 c r b j), piece]
  split_ifs
  · simp only [Finset.sum_apply, AddMonoidHom.finset_sum_apply]
    rw [← Finset.sum_fn]
    exact sum_mem fun q _ => zsmul_mem (this _) _
  · exact 𝒮₁.zero_mem

theorem isPull (hA : A = ∅ ∨ A = .univ) :
    (fib K N N).IsPull X.latAct X.good (X.sys 𝒮₂ A) (sys X S 𝔲 ρ 𝒮₁ A) (mv X 𝔲) (fun f => corr X S 𝔲 (t · f)) (lat X (S \ 𝔲) U) where
  base := h.valid₂
  valid := valid_sys h.target
  act _ := rfl
  mv_one := mv_one X
  mv_mul := mv_mul X
  ρ γ z := ⟨⟨⟨⟨(·.comp (ρ γ⁻¹).toAddMonoidHom), fun _ _ => rfl⟩, fun _ _ => rfl⟩, (·.comp (ρ γ).toAddMonoidHom), fun _ => by ext; simp, fun _ => by ext; simp⟩,
    fun _ => by simp only [sys, ← mv_mul, inv_mul_cancel, mv_one]; rfl⟩
  lin _ _ := ⟨fun f m f' m' => funext fun z => by simp only [(h.lin _).add f m f' m']; exact (h.isFn m).corr_add_of_isFn X (h.isFn m') z,
    fun u f m => funext fun z => by simp only [(h.lin _).smul u f m]; exact (h.isFn m).testCorrespondence_map X (smulAddHom R _ u) z⟩
  eqv γ _ f m := funext fun z => by
    have := (h.isFn (h.source γ.2 f m)).corr_mv_eq_corr (F' := fun x a => (ρ γ⁻¹).toAddMonoidHom.compHom' (t x f a)) X γ
      (fun x a => AddMonoidHom.ext fun D => .trans (by rw [ρ.self_inv_apply]) (h.eqv f m γ x a (ρ γ⁻¹ D))) (mv X 𝔲 γ⁻¹ z)
    rw [(h.isFn m).testCorrespondence_map, ← mv_mul, mul_inv_cancel, mv_one] at this
    exact this.symm
  lat j _ _ z n := ⟨h.good _, fun γ => lat_mv X h.lev.finite subset_rfl (mem_invOn_of_corr_ne_zero n) γ j⟩
  fin s _ _ _ := (lat_fin X _ h.isOpen s).imp fun _ k z _ => k z
  sub s f m l r n _ le := by
    replace n : s ≠ [] := by rintro rfl; simp [n] at le
    replace m : f ∈ 𝒮₂ := m
    clear le
    induction s generalizing l with
    | nil => exact (n rfl).elim
    | cons j s ih =>
      rcases l with _ | ⟨a, l⟩; simp [-Set.indicator_empty, Set.indicator_empty']
      simp only [List.map_cons, List.cons.injEq]
      obtain rfl | n := eq_or_ne s []
      · cases l
        · simp only [List.map_nil, and_true]; exact h.cut_one m j a
        · simp [-Set.indicator_empty, Set.indicator_empty']
      have := h.cut_mem h.cut (ih l n) j a
      rwa [Set.indicator_indicator] at this
  null s f _ l r _ ok le z := mem_vanish.2 fun y n => by
    obtain rfl : f = 0 := funext fun a => (z.resolve_left (n ∘ dead_of_fib_bd)) a (not_not.1 (n ∘ dead_of_not_mem_alive hA ok le))
    simp [corr, term, (h.lin _).zero]

end ArtinAllFields.EF.Op.TestVectors₂.IsTest
