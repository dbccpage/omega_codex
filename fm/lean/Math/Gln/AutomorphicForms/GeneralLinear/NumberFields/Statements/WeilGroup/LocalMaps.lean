import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.RankOneLifts

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin pos)
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open QuaternionForms (WeilGroup)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel.WeilGroup₄
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top
open GeneralLinearForms.WeilForms (IC inc heckeCharacterSystem Pre s_ideles exists_gal)
open GeneralLinearForms.WeilForms.Pre hiding pos
open Function hiding extend

structure Tied (M : Model) (F : Pre) (θ : M.Z →ₜ* F.W) : Prop where
  onto : Function.Surjective θ
  gal : ∀ z, F.gal (θ z) = M.gal z
  pos : ∀ z, F.pos (θ z) = M.Z.pos z
  char : ∀ (E : Type) [Field E] [NumberField E] (χ : IC E →ₜ* Circle) ξ, M.Tr ξ (heckeCharacterSystem χ) → ∀ u : M.H E, (χ (F.a (M.ε E) (θ u)) : ℂ) = ξ u

section
variable {E : Type} [Field E] [NumberField E] {M : Model} {F : Pre} {θ : M.Z →ₜ* F.W}
theorem Tied.mem (T : Tied M F θ) {z : M.Z} : θ z ∈ F.H (M.ε E) ↔ z ∈ M.H E := by rw [Pre.mem_H, M.mem, T.gal]
theorem ok (χ : IC E →ₜ* Circle) : GoodFieldModel.IsGoodFieldOrRankOne (heckeCharacterSystem χ) := .inr (.of_forall fun _ => rfl)
theorem tr_eq {P} (x : MainStatements₂.GoodField₂.Extra M P) {φ ψ} {γ : Sys E} (a : M.Tr φ γ) (b : M.Tr ψ γ) : φ = ψ := by
  obtain ⟨⟨d, hd⟩, a, -⟩ := a
  obtain ⟨⟨d', hd'⟩, b, -⟩ := b
  exact DFunLike.coe_injective (x.dense E _ _ _ _ hd hd' ((a.and b).mono fun v h u f => by simpa using (h.1 u f 1).trans (h.2 u f 1).symm))
theorem exists_heckeCharacter_trace (h : GoodFieldModelHypotheses M) {φ : C(M.H E, ℂ)} (c : IsChar 1 φ) : ∃ χ, M.Tr φ (heckeCharacterSystem χ) := by
  obtain ⟨γ, t⟩ := M.sys E φ 1 c (.inr rfl)
  obtain ⟨Y, hY, -⟩ := (h.rules E).1.full γ ((M.aut E γ).2 ⟨φ, t⟩).1
  choose ξ hξ using fun i => WeilForms.Hecke.central (Y.f i)
  have ap : ∀ c, (∏ i, ξ i) c = ∏ i, ξ i c := fun c => map_prod (⟨⟨fun ψ : IC E →ₜ* Circle => ψ c, rfl⟩, fun _ _ => rfl⟩ : _ →* Circle) _ _
  refine ⟨∏ i, ξ i, ((h.rules E).2.2.1.congr _ _ _ t).2 ?_⟩
  filter_upwards [hY.2, t.2.1, M.ex E] with w ⟨b, hb, e⟩ a ⟨u, f⟩
  have c1 := a u f 0
  rw [pow_zero, c.map_one] at c1
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (show (γ w).card = 1 by simpa [FunctorialLifts₂.ps] using c1.symm)
  have := congrArg Multiset.prod e
  simp only [hY.1 _, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id', Multiset.prod_sum, fun i => (hξ i w _ (hb i)).2, hz, Multiset.prod_singleton] at this
  rw [hz, this, heckeCharacterSystem, ch, ap]
  exact congrArg _ (map_prod Circle.coeHom _ _).symm

namespace WeilGroupSeparation
theorem isProperMap_pos_subgroup : IsProperMap fun u : M.H E => M.Z.pos u := M.Z.isProperMap_pos.comp (Subgroup.isClosed_of_isOpen _ (M.isOpen E)).isProperMap_subtypeVal
theorem mem_of_forall_character_eq_one {B : Subgroup (M.H E)} (hB : IsClosed (B : Set (M.H E))) (hc : commutator _ ≤ B) {u : M.H E}
    (h : ∀ χ : M.H E →ₜ* Circle, (∀ b ∈ B, χ b = 1) → χ u = 1) : u ∈ B := by
  by_contra n
  obtain ⟨χ, a, b⟩ := WeilForms.s_hecke.1 (M.H E) (M.Z.posHom.comp (M.H E).subtype) B isProperMap_pos_subgroup (fun t => ⟨⟨_, Automorphic.Curve.real_mem (M.isOpen E) t⟩, M.Z.pos_real t⟩) hB hc u n
  exact a (h χ b)

theorem wa (f : GoodFieldModelHypotheses M) (χ : IC E →ₜ* Circle) : IsWeaklyAutomorphic (heckeCharacterSystem χ) :=
  have ⟨Y, h, _⟩ := ((WeilForms.s_hecke.2 E).2 χ).2.1
  ((f.rules E).1.sat Y _ h).1
theorem tr (f : GoodFieldModelHypotheses M) (χ : IC E →ₜ* Circle) : ∃ ξ, M.Tr ξ (heckeCharacterSystem χ) := (M.aut E _).1 ⟨wa f χ, ok χ⟩
theorem exists_y (M : Model) (i : E →+* Qbar) : ∃ y : M.Z, ∀ a, M.gal y (M.ε E a) = i a :=
  have ⟨σ, e⟩ := exists_gal (M.ε E) i
  have ⟨y, e'⟩ := M.onto σ
  ⟨y, fun a => by rw [e', e]⟩

variable (T : Tied M F θ) {i : E →+* Qbar} {y : M.Z} (hy : ∀ a, M.gal y (M.ε E a) = i a)
include T hy
theorem act_eq : F.act (θ y) (M.ε E) = i := RingHom.ext fun a => by rw [Pre.act_apply, T.gal, hy]
theorem mem_H {z : M.Z} : θ z ∈ F.H i ↔ y⁻¹ * z * y ∈ M.H E := by
  rw [← T.mem, ← Pre.conj_mem_H (i := M.ε E) (θ y), act_eq T hy]
  simp [mul_assoc]
theorem char (B : F.Basic) {χ : IC E →ₜ* Circle} {ξ} (t : M.Tr ξ (heckeCharacterSystem χ)) (u : M.H E) : (χ (F.a i (θ (y * u * y⁻¹))) : ℂ) = ξ u := by
  rw [← T.char E χ ξ t, ← (B.2 E _).conj (θ y) _ (T.mem.2 u.2), act_eq T hy, map_mul, map_mul, map_inv]
theorem char_extend (B : F.Basic) {χ : IC E →ₜ* Circle} {ξ} (t : M.Tr ξ (heckeCharacterSystem χ)) {z : M.Z} (h : θ z ∈ F.H i) : (χ (F.a i (θ z)) : ℂ) = extend ξ (y⁻¹ * z * y) := by
  rw [extend, dite_eq_left ((mem_H T hy).1 h), ← char T hy B t]
  simp [mul_assoc]
end WeilGroupSeparation
end

namespace WeilGroupArtinMap
variable {E : Type} [Field E] [NumberField E] {M : Model} {P : RealPlace M}

theorem closed {S : Set (M.H E × IC E)} (h : IsClosed S) : IsClosed {u : M.H E | ∃ c, pos c = M.Z.pos u ∧ (u, c) ∈ S} := by
  convert ((isProperMap_id.prodMap WeilForms.CharacterSeparation₂.proper_pos).isClosedMap S h).preimage (continuous_id.prodMk WeilGroupSeparation.isProperMap_pos_subgroup.continuous)
  ext u
  exact ⟨fun ⟨c, a, b⟩ => ⟨_, b, Prod.ext rfl a⟩, fun ⟨⟨u', c⟩, b, a⟩ => ⟨c, congrArg Prod.snd a, (show u' = u from congrArg Prod.fst a) ▸ b⟩⟩

theorem isChar (η : M.H E →ₜ* Circle) : IsChar 1 fun u => (η u : ℂ) := Automorphic.isChar_one_iff.2 ⟨by fun_prop, by simp, by simp⟩

structure IsArtinMap₂ (a : M.H E →ₜ* IC E) : Prop where
  pos : ∀ u, pos (a u) = M.Z.pos u
  char : ∀ (χ : IC E →ₜ* Circle) ξ, M.Tr ξ (heckeCharacterSystem χ) → ∀ u, (χ (a u) : ℂ) = ξ u
  onto : Function.Surjective a
  ker : a.toMonoidHom.ker = (commutator _).topologicalClosure

theorem core (fd : GoodFieldModelHypotheses M) (x : MainStatements₂.GoodField₂.Extra M P) : ∃ a : M.H E →ₜ* IC E, IsArtinMap₂ a := by
  have T := (fd.rules E).2.2.1
  choose ξ t using WeilGroupSeparation.tr (E := E) fd
  have ch (χ) : IsChar 1 (ξ χ) := T.rank _ _ (t χ) (.of_forall fun _ => rfl)
  have one (χ) : ξ χ 1 = 1 := by simpa using (ch χ).map_one
  have cl (Ξ : Set (IC E →ₜ* Circle)) : IsClosed {z : M.H E × IC E | ∀ χ ∈ Ξ, (χ z.2 : ℂ) = ξ χ z.1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun χ _ => isClosed_eq (by fun_prop) (by fun_prop)
  have fin (Ξ : Finset (IC E →ₜ* Circle)) (u : M.H E) : ∃ c, pos c = M.Z.pos u ∧ ∀ χ ∈ Ξ, (χ c : ℂ) = ξ χ u := by
    let B : Subgroup (M.H E) :=
      { carrier := {u | ∃ c, pos c = M.Z.pos u ∧ ∀ χ ∈ Ξ, (χ c : ℂ) = ξ χ u}
        one_mem' := ⟨1, by simp [GaussianFoundations.Ideles.pos_one, M.Z.pos_one], by simp [one]⟩
        mul_mem' := fun ⟨c, a, b⟩ ⟨c', a', b'⟩ => ⟨c * c', by simp [GaussianFoundations.Ideles.pos_mul, M.Z.pos_mul, a, a'], fun χ h => by simp [(ch χ).map_mul, b χ h, b' χ h]⟩
        inv_mem' := fun {u} ⟨c, a, b⟩ => ⟨c⁻¹, by simp [GaussianFoundations.Ideles.pos_inv, M.Z.pos_inv, a], fun χ h => by
          rw [map_inv, Circle.coe_inv, b χ h]
          exact inv_eq_of_mul_eq_one_right (by rw [← (ch χ).map_mul, mul_inv_cancel, one])⟩ }
    refine WeilGroupSeparation.mem_of_forall_character_eq_one (B := B) (closed (cl Ξ)) (Subgroup.commutator_le.2 fun a _ b _ => ⟨1, by simp [commutatorElement_def, GaussianFoundations.Ideles.pos_one, M.Z.pos_mul, M.Z.pos_inv], fun χ _ => ?_⟩) fun η h => ?_
    · rw [commutatorElement_def, (ch χ).map_mul, (ch χ).map_conj, ← (ch χ).map_mul, mul_inv_cancel, one]
      simp
    · refine Circle.ext (congrFun (x.dense E _ _ _ _ (isChar η) Automorphic.isChar_one ?_) u)
      filter_upwards [x.pos E, (eventually_all_finset Ξ).2 fun χ _ => (t χ).2.1] with v a b w f
      rw [h w ⟨primeClass v, (GaussianFoundations.Ideles.pos_primeClass v).trans (a w f).symm, fun χ m => by simpa [FunctorialLifts₂.ps, SatakeSystemBackground.ch, heckeCharacterSystem] using (b χ m w f 1).symm⟩]
      rfl
  have ex (u : M.H E) : ∃ c, pos c = M.Z.pos u ∧ ∀ χ : IC E →ₜ* Circle, (χ c : ℂ) = ξ χ u := by
    simpa [Set.Nonempty] using (WeilForms.CharacterSeparation₂.proper_pos.isCompact_preimage (isCompact_singleton (x := M.Z.pos u))).inter_iInter_nonempty (fun χ : IC E →ₜ* Circle => {c | (χ c : ℂ) = ξ χ u})
      (fun χ => isClosed_eq (by fun_prop) continuous_const) fun Ξ => by simpa [Set.Nonempty] using fin Ξ u
  choose a ps ha using ex
  have ct : Continuous a := continuous_iff_isClosed.2 fun S hS => by
    convert closed ((cl .univ).inter (hS.preimage continuous_snd))
    ext u
    exact ⟨fun h => ⟨_, ps u, fun χ _ => ha u χ, h⟩, fun ⟨c, _, h, h'⟩ => Set.mem_of_eq_of_mem (s := S) (WeilForms.CharacterSeparation₂.ext' WeilForms.s_hecke fun χ => (ha u χ).trans (h χ trivial).symm : a u = c) h'⟩
  let A : M.H E →ₜ* IC E := ⟨MonoidHom.mk' a fun u w => WeilForms.CharacterSeparation₂.ext' WeilForms.s_hecke fun χ => by simp [ha, (ch χ).map_mul], ct⟩
  have ca (χ : IC E →ₜ* Circle) (φ) (h : M.Tr φ (heckeCharacterSystem χ)) (u) : (χ (a u) : ℂ) = φ u := by rw [ha, tr_eq x h (t χ)]
  refine ⟨A, ps, ca, fun c => WeilForms.CharacterSeparation₂.mem WeilForms.s_hecke (B := A.toMonoidHom.range) ?_ fun χ h => ?_, le_antisymm (fun u hu => ?_) ?_⟩
  · exact (isProperMap_of_comp_of_t2 ct GaussianFoundations.Ideles.continuous_pos ((funext ps : pos ∘ a = _) ▸ WeilGroupSeparation.isProperMap_pos_subgroup)).isClosedMap.isClosed_range
  · rw [((WeilForms.s_hecke.2 E).2 χ).1 1 ((T.congr _ _ _ (t χ)).1 ((ContinuousMap.ext fun u => by rw [← ha, ← ha, h (a u) ⟨u, rfl⟩]; rfl : ξ χ = ξ 1) ▸ t 1))]
    rfl
  · refine WeilGroupSeparation.mem_of_forall_character_eq_one (Subgroup.isClosed_topologicalClosure _) (Subgroup.le_topologicalClosure _) fun η _ => ?_
    obtain ⟨χ, h⟩ := exists_heckeCharacter_trace fd (φ := ⟨_, (isChar η).continuous⟩) (isChar η)
    exact Circle.ext ((ca χ _ h u).symm.trans (by rw [show a u = 1 from hu, map_one]))
  · exact Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _) (isClosed_singleton.preimage ct)

variable (a : ∀ (E : Type) [Field E] [NumberField E], M.H E →ₜ* IC E)
abbrev pre : Pre where
  W := M.Z
  gal := M.gal
  a i w := if h : (WeilGroupSeparation.exists_y M i).choose⁻¹ * w * (WeilGroupSeparation.exists_y M i).choose ∈ M.H _ then a _ ⟨_, h⟩ else 1

variable {a} {i : E →+* Qbar} {y : M.Z} (hy : ∀ c, M.gal y (M.ε E c) = i c)
include hy
theorem mem {w : M.Z} : w ∈ (pre a).H i ↔ y⁻¹ * w * y ∈ M.H E := by
  rw [Pre.mem_H, M.mem]
  exact forall_congr' fun c => by rw [← (M.gal y).injective.eq_iff (b := M.ε E c)]; simp [hy]
theorem val {w : M.Z} (h : w ∈ (pre a).H i) : (pre a).a i w = a E ⟨_, (mem hy).1 h⟩ := by
  have s := (WeilGroupSeparation.exists_y M i).choose_spec
  have k : (WeilGroupSeparation.exists_y M i).choose⁻¹ * y ∈ M.H E := (M.mem ..).2 fun c => by simp [hy, ← s c]
  refine (dite_eq_left ((mem s).1 h)).trans ((congrArg _ (Subtype.ext ?_ : _ = ⟨_, k⟩ * ⟨_, (mem hy).1 h⟩ * (⟨_, k⟩ : M.H E)⁻¹)).trans (by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]))
  simp [mul_assoc]

theorem ab (h : IsArtinMap₂ (a E)) : (pre a).Ab i := by
  let κ : M.H E →* M.Z := (MulAut.conj y).toMonoidHom.comp (M.H E).subtype
  have m (u) : κ u ∈ (pre a).H i := (mem hy).2 (by simp [κ, mul_assoc])
  have v (u) : (pre a).a i (κ u) = a E u := (val hy (m u)).trans (congrArg _ (Subtype.ext (by simp [κ, mul_assoc])))
  have r {w} (h : w ∈ (pre a).H i) : ∃ u, κ u = w := ⟨⟨_, (mem hy).1 h⟩, by simp [κ, mul_assoc]⟩
  have e : IsClosedEmbedding κ := ((Homeomorph.mulLeft y).trans (.mulRight y⁻¹)).isClosedEmbedding.comp (Subgroup.isClosed_of_isOpen _ (M.isOpen E)).isClosedEmbedding_subtypeVal
  refine ⟨fun w hw w' hw' => ?_, ?_, fun c => ?_, fun w => ?_, fun z w hw => ?_⟩
  · obtain ⟨u, rfl⟩ := r hw
    obtain ⟨u', rfl⟩ := r hw'
    rw [← map_mul, v, v, v, map_mul]
  · rw [funext fun w : (pre a).H i => val hy w.2]
    refine isProperMap_of_comp_of_t2 (by fun_prop) GaussianFoundations.Ideles.continuous_pos ?_
    convert M.Z.isProperMap_pos.comp (Pre.isClosed_H (F := pre a) (i := i)).isProperMap_subtypeVal using 1
    ext w
    simp [h.pos, M.Z.pos_mul, M.Z.pos_inv]
  · obtain ⟨u, rfl⟩ := h.onto c
    exact ⟨_, m u, v u⟩
  · have : (pre a).H i = Subgroup.map κ ⊤ := le_antisymm (fun w h => (r h).imp fun _ e => ⟨trivial, e⟩) fun _ ⟨u, _, e⟩ => e ▸ m u
    rw [this, ← Subgroup.map_commutator, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe, Subgroup.coe_map, e.closure_image_eq, ← Subgroup.topologicalClosure_coe, ← commutator_def, ← h.ker]
    exact ⟨fun ⟨b, c⟩ => have ⟨u, e⟩ := r b; ⟨u, (v u).symm.trans (e ▸ c), e⟩, fun ⟨u, b, e⟩ => e ▸ ⟨m u, (v u).trans b⟩⟩
  · rw [val hy hw, val (y := z * y) (fun c => by simp [hy]) ((Pre.conj_mem_H z).2 hw)]
    exact congrArg _ (Subtype.ext (by simp [mul_assoc]))
end WeilGroupArtinMap

theorem artin {M : Model} {P} (fd : GoodFieldModelHypotheses M) (x : MainStatements₂.GoodField₂.Extra M P) : ∃ a, Tied M (WeilGroupArtinMap.pre a) (.id _) ∧ (WeilGroupArtinMap.pre a).Basic := by
  choose a h using fun (E : Type) [Field E] [NumberField E] => WeilGroupArtinMap.core (E := E) fd x
  have v (E : Type) [Field E] [NumberField E] (u : M.H E) : (WeilGroupArtinMap.pre a).a (M.ε E) u = a E u :=
    (WeilGroupArtinMap.val (y := 1) (by simp) ((WeilGroupArtinMap.mem (y := 1) (by simp)).2 (by simp))).trans (congrArg _ (Subtype.ext (by simp)))
  refine ⟨a, ⟨Function.surjective_id, fun _ => rfl, fun z => ?_, fun E _ _ χ ξ t u => ?_⟩, M.onto, fun E _ _ i => WeilGroupArtinMap.ab (WeilGroupSeparation.exists_y M i).choose_spec (h E)⟩
  · rw [Pre.pos, Subsingleton.elim (algebraMap ℚ Qbar) (M.ε ℚ)]
    exact (congrArg pos (v ℚ ⟨z, (M.mem ..).2 fun c => by simp⟩)).trans ((h ℚ).pos _)
  · exact (congrArg (fun c => (χ c : ℂ)) (v E u)).trans ((h E).char χ ξ t u)

section
open WeilForms.Loc (O isClosed_O units dg)
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes} {t : E →+* PadicAlgCl p} {v : Pl E}
theorem image {M : Model} (f : GoodFieldModelHypotheses M) (h : PlaceOf t v) (b : CompletionLanglandsSubgroup t →ₜ* IC E) (hb : ∀ (χ : IC E →ₜ* Circle) g, (χ (b g) : ℂ) = M.fam t (heckeCharacterSystem χ) g) (d : ℕ) (c : IC E) :
    (∃ g : CompletionLanglandsSubgroup t, WeilGroup.deg g.1.1 = d ∧ b g = c) ↔ ∃ k, d = primeDegreeK v * k ∧ c / primeClass v ^ k ∈ O v := by
  obtain ⟨dv, g₁, m₁, d₁⟩ := (((f.named E).2 p t).2 v h).1
  lift g₁ to CompletionLanglandsSubgroup t using m₁
  have pw (k : ℕ) : WeilGroup.deg (g₁ ^ k).1.1 = primeDegreeK v * k := by
    rw [← d₁, mul_comm]
    exact (congrArg Multiplicative.toAdd (map_pow (dg t) g₁ k)).trans (by rw [toAdd_pow, nsmul_eq_mul]; rfl)
  have A (g : CompletionLanglandsSubgroup t) (k : ℕ) (hg : WeilGroup.deg g.1.1 = primeDegreeK v * k) : b g / primeClass v ^ k ∈ O v := WeilForms.CharacterSeparation₂.mem WeilForms.s_hecke isClosed_O fun χ a => by
    obtain ⟨Y, hY, s⟩ := ((WeilForms.s_hecke.2 E).2 χ).2.1
    have := f.good E Y _ hY (ok χ) p t v _ h (s v fun x hx => a _ ⟨x, hx, rfl⟩) g g.2 k hg
    rw [map_div, div_eq_one, map_pow]
    exact Circle.ext (by rw [hb, this]; simp [FunctorialLifts₂.ps, heckeCharacterSystem, ch])
  have cB : IsCompact ((dg t).ker : Set (CompletionLanglandsSubgroup t)) :=
    (Subgroup.isClosed_of_isOpen _ (((f.rules E).2.2.2 p).1.isOpen t).1).isClosedEmbedding_subtypeVal.isCompact_preimage (QuaternionForms.Local.Fields.isCompact_inertia.prod isCompact_univ) |> cast
      (congrArg _ (Set.ext fun g => and_iff_left trivial))
  have B : O v ≤ (dg t).ker.map b.toMonoidHom := by
    rintro _ ⟨x, hx, rfl⟩
    refine WeilForms.CharacterSeparation₂.mem WeilForms.s_hecke (cB.image b.continuous).isClosed fun χ a => ?_
    obtain ⟨Y, hY, s⟩ := sph f (WeilGroupSeparation.wa f χ) (ok χ)
    refine ((WeilForms.s_hecke.2 E).2 χ).2.2 Y v {(χ (b g₁) : ℂ)} hY ((s p t v h _).2 fun g hg j e => ?_) x hx
    lift g to CompletionLanglandsSubgroup t using hg
    have := a _ ⟨g / g₁ ^ j, (MonoidHom.div_mem_ker_iff _).2 (Multiplicative.toAdd.injective (e.trans (pw j).symm)), rfl⟩
    refine (hb χ g).symm.trans ?_
    simp only [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_coe, map_div, map_pow, div_eq_one] at this
    simp [this, FunctorialLifts₂.ps]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨k, rfl⟩ : primeDegreeK v ∣ d := Int.natCast_dvd_natCast.1 (hg ▸ dv g g.2)
    exact ⟨k, rfl, A g k (by rw [hg, Nat.cast_mul])⟩
  · rintro ⟨k, rfl, hc⟩
    obtain ⟨g, hg, e⟩ := B (div_mem hc (A _ k (pw k)))
    refine ⟨g * g₁ ^ k, ?_, by rw [map_mul, ← eq_div_iff_mul_eq']; exact e.trans (div_div_div_cancel_right ..)⟩
    rw [Nat.cast_mul, ← pw]
    exact congrArg Multiplicative.toAdd ((map_mul (dg t) _ _).trans (by rw [MonoidHom.mem_ker.1 hg, one_mul]; rfl))

theorem loc {M : Model} (f : GoodFieldModelHypotheses M) {F θ} (T : Tied M F θ) (B : F.Basic) (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) (x : M.Z) (hx : ∀ a, M.e p (M.gal x a) = e a) :
  (∀ g, F.Matches M.fam e g (θ (x⁻¹ * M.j p g * x))) ∧ ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) v (d : ℕ) c, PlaceOf (e.comp i) v →
    ((∃ g ∈ CompletionLanglandsSubgroup (e.comp i), QuaternionForms.WeilGroup.deg g.1 = d ∧ F.a i (θ (x⁻¹ * M.j p g * x)) = c) ↔ ∃ u : (v.adicCompletion E)ˣ, c = (atFin v u : IC E) ∧ ‖u.val‖ = (((p : ℕ) : ℝ) ^ d)⁻¹) := by
  have at_ {E : Type} [Field E] [NumberField E] {i : E →+* Qbar} {y : M.Z} (hy : ∀ a, M.gal y (M.ε E a) = i a) : M.GivesPadicEmbedding (x * y) (e.comp i) := fun a => by simp [hy, hx]
  have as (y z : M.Z) : y⁻¹ * (x⁻¹ * z * x) * y = (x * y)⁻¹ * z * (x * y) := by simp [mul_assoc]
  have m (g) : F.Matches M.fam e g (θ (x⁻¹ * M.j p g * x)) := ⟨fun a => by simp [T.gal, ← hx, M.usual], fun E _ _ i χ h => by
    obtain ⟨y, hy⟩ := WeilGroupSeparation.exists_y M i
    obtain ⟨ξ, t⟩ := WeilGroupSeparation.tr f χ
    beta_reduce
    rw [WeilGroupSeparation.char_extend T hy B t h, f.well E ξ _ t, ((f.rules E).2.2.2 p).1.eq _ _ _ _ (at_ hy) t.1.choose_spec.map_conj, as]⟩
  refine ⟨m, fun E _ _ i v d c h => ?_⟩
  obtain ⟨y, hy⟩ := WeilGroupSeparation.exists_y M i
  have mem (g : CompletionLanglandsSubgroup (e.comp i)) : θ (x⁻¹ * M.j p g * x) ∈ F.H i := by
    rw [WeilGroupSeparation.mem_H T hy, as]
    exact (((f.rules E).2.2.2 p).1.mem _ _ _ (at_ hy)).2 g.2
  let l : CompletionLanglandsSubgroup (e.comp i) →ₜ* F.H i := ⟨MonoidHom.mk' (fun g => ⟨_, mem g⟩) fun a b => Subtype.ext (by simp [mul_assoc]), by fun_prop⟩
  rw [units h, ← image f h ((B.2 E i).hom.comp l) fun χ g => (m g).2 E i χ (mem g), Subtype.exists]
  exact exists_congr fun g => ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
end

section
open scoped GeneralLinearForms.Twisted.AsaiTensorInduction
open WeilForms.ArtinTransfer (J_le ver k k_mul k_fixed cycles X)
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] {M : Model} {F : Pre} {θ : M.Z →ₜ* F.W} {p : Nat.Primes}
def emb (p : Nat.Primes) (x : M.Z) : Qbar →+* PadicAlgCl p := (M.e p).comp (M.gal x : Qbar →+* Qbar)

theorem emb_comp {i : K →+* Qbar} {y x : M.Z} (hy : ∀ a, M.gal y (M.ε K a) = i a) {t : K →+* PadicAlgCl p} (h : M.GivesPadicEmbedding x t) : (emb p (x * y⁻¹)).comp i = t :=
  RingHom.ext fun a => by simp [emb, ← hy, h a]

theorem law (h : GoodFieldModelHypotheses M) (T : Tied M F θ) (B : F.Basic) [IsGalois K N] (i : N →+* Qbar) (c : ∀ σ τ : Gal(N/K), σ * τ = τ * σ) (Q : Pl N) (w) (σ : Gal(N/K))
    (o : F.Over i w σ) (ϖ) (n : ‖ϖ.val‖ = (q (Q.under (𝓞 K)))⁻¹) (e : F.a (i.comp (algebraMap K N)) w = atFin (Q.under (𝓞 K)) ϖ) : IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K))) σ := by
  obtain ⟨p, t, pl⟩ := (h.named N).1 Q
  obtain ⟨x, hx⟩ := ((h.rules N).2.2.2 p).1.ex t
  obtain ⟨y, hy⟩ := WeilGroupSeparation.exists_y M i
  obtain rfl := emb_comp hy hx
  obtain ⟨m, l⟩ := loc h T B p (emb p (x * y⁻¹)) _ fun _ => rfl
  obtain ⟨pl', nm, fr⟩ := Twisted.s_dec K N p _ Q pl
  obtain ⟨g, hg, d, e'⟩ := (l K (i.comp (algebraMap K N)) _ (primeDegreeK (Q.under (𝓞 K))) _ pl').2
    ⟨ϖ, rfl, n.trans (congrArg _ (by rw [q]; exact_mod_cast nm))⟩
  simp only [CompletionLanglandsSubgroup, Subgroup.mem_comap, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff] at hg
  have := o.mul (over_one.2 (J_le i c (((B.2 K _).eq_iff o.mem (mem_H.2 fun a => (emb p _).injective (((m g).1 _).trans (hg a)))).1 (e.trans e'.symm))))
  rw [mul_inv_cancel_left, mul_one] at this
  rw [nm]
  exact (fr σ _).2 ⟨g, d, fun a => (congrArg (emb p _) (this a)).trans ((m g).1 _)⟩

theorem restrict (h : GoodFieldModelHypotheses M) (χ : IC N →ₜ* Circle) (p : Nat.Primes) (t : K →+* PadicAlgCl p) (g) (hg : g ∈ CompletionLanglandsSubgroup t) (T)
    (hT : Reps (weilActionOnEmbeddings g) {t' | t'.comp (algebraMap K N) = t} T) : M.fam t (heckeCharacterSystem (χ.comp (inc (algebraMap K N)))) g = ∏ t' ∈ T, M.fam t' (heckeCharacterSystem χ) (g ^ minimalPeriod (weilActionOnEmbeddings g) t') := by
  obtain ⟨Y, hY, -⟩ := ((WeilForms.s_hecke.2 N).2 χ).2.1
  obtain ⟨ξ, tξ⟩ := WeilGroupSeparation.tr h χ
  have rk : Y.rank = 1 := by exact_mod_cast ((h.rules N).2.2.1.dim _ _ _ tξ hY).2.symm.trans ((h.rules N).2.2.1.rank _ _ tξ (.of_forall fun _ => rfl)).map_one
  obtain ⟨N', _, _, _, _, -, ex, cy⟩ := s_cyc K N
  obtain ⟨r, cr, h1, hr⟩ := tensorPower_ten_holds wreathRulesAndCycleRepresentatives_holds Gal(N'/K) (N →ₐ[K] N') Y.rank
  obtain ⟨γ, wa, o, ee⟩ := par h K N' (AsaiTensorInduction.dat K N' hY) (fun _ => ok χ) _ r cr (.inr (by rw [rk, one_pow]))
  obtain ⟨Y', hγ, sl⟩ := sat h K N' (AsaiTensorInduction.dat K N' hY) (fun _ => ok χ) _ r γ wa o ee
  have s := AsaiTensorInduction.sat hY wreathRulesAndCycleRepresentatives_holds hr h1 cy (cls h K N' (AsaiTensorInduction.dat K N' hY) fun _ => ok χ) sl
  have l := AsaiTensorInduction.loc hY hr ex ee
  obtain ⟨-, u⟩ := (h.rules K).1.sat _ _ hγ
  obtain ⟨φ, tr⟩ := (M.aut K γ).1 ⟨wa, o⟩
  refine Eq.trans ?_ (l p t g hg T hT)
  change _ = M.fam t γ g
  rw [h.well K φ γ tr, h.well K φ _ (((h.rules K).2.2.1.congr _ _ _ tr).2 ?_)]
  have hu : ∀ᶠ w : Pl N in cofinite, w.asIdeal.ramificationIdx (𝓞 K) = 1 := GeneralLinearForms.Proofs₂.SelbergMembership_all.unr places_over_level_properties
  filter_upwards [hγ.2, (s_ideles K N).2.2.2.2 χ, ((eventually_cofinite.1 (hu.and hY.2)).image fun w => w.under (𝓞 K)).eventually_cofinite_notMem] with v a b c
  obtain ⟨z, sz, e⟩ := s v (heckeCharacterSystem χ) fun w hw => not_not.1 fun e => c ⟨w, e, hw⟩
  obtain ⟨S, hS, -⟩ := s_GodementJacquet_St_fib K N v
  change _ = ∏ᶠ w ∈ {w : Pl N | w.under (𝓞 K) = v}, _ at b
  rw [show {w : Pl N | w.under (𝓞 K) = v} = ↑S from Set.ext fun w => (hS w).symm] at e b
  rw [← u v _ a, u v _ sz]
  refine Mod.ps_inj fun j => ?_
  rw [e]
  simp only [finprod_mem_coe_finset, heckeCharacterSystem, ch, FunctorialLifts₂.ps, Multiset.map_singleton, Multiset.sum_singleton, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left ..), Finset.prod_pow] at b ⊢
  rw [ContinuousMonoidHom.comp_toFun, b]
  exact congrArg (· ^ j) (map_prod Circle.coeHom ..).symm

theorem isOk (h : GoodFieldModelHypotheses M) (T : Tied M F θ) (B : F.Basic) : F.Ok := by
  refine ⟨B, fun K N _ _ _ _ _ _ i c => .of_forall fun Q w σ o e => ?_, fun E N _ _ _ _ f i y hy w hw => ?_⟩
  · obtain ⟨ϖ, u, k⟩ := WeilForms.Hecke.prime_eq (Q.under (𝓞 K))
    exact law h T B i c Q w σ o ϖ (by simpa using (((adelic_analysis_basis_statement K).nrm _ ϖ.val).2.1 1).1 u) (e.trans k)
  let := f.toAlgebra
  rw [Finset.prod_subtype (p := fun j => j.comp f = i.comp f) (F := inferInstance) _ (by simp)]
  change _ = ver B hy ⟨w, hw⟩
  refine WeilForms.CharacterSeparation₂.ext' WeilForms.s_hecke fun χ => ?_
  obtain ⟨y₁, hy₁⟩ := WeilGroupSeparation.exists_y M (i.comp f)
  let c : M.H E →ₜ* F.H (i.comp f) := ⟨.mk' (fun u => ⟨θ (y₁ * u * y₁⁻¹), (WeilGroupSeparation.mem_H T hy₁).2 (by simp [mul_assoc])⟩) fun a b => Subtype.ext (by simp [mul_assoc]),
    Continuous.subtype_mk (by fun_prop) _⟩
  have ic := WeilForms.ArtinTransfer.isChar ((χ.comp (ver B hy)).comp c)
  obtain ⟨γ, tγ⟩ := M.sys E ⟨_, ic.continuous⟩ 1 ic (.inr rfl)
  have tr := ((h.rules E).2.2.1.congr _ _ _ tγ).2 <| ae_of_fam M h ((M.aut E γ).2 ⟨_, tγ⟩).1 (WeilGroupSeparation.wa h (χ.comp (inc f))) tγ.2.2 (ok _) fun p t g hg => ?_
  · obtain ⟨z, rfl⟩ := T.onto w
    have := WeilGroupSeparation.char T hy₁ B tr ⟨_, (WeilGroupSeparation.mem_H T hy₁).1 hw⟩
    have e : y₁ * (y₁⁻¹ * z * y₁) * y₁⁻¹ = z := by group
    exact (congrArg (fun z => (χ (inc f (F.a _ (θ z))) : ℂ)) e).symm.trans (this.trans (congrArg (fun z => (χ (ver B hy z) : ℂ)) (Subtype.ext (congrArg θ e))))
  have L := ((h.rules E).2.2.2 p).1
  obtain ⟨x, hx⟩ := L.ex t
  have m := (loc h T B p (emb p (x * y₁⁻¹)) _ fun _ => rfl).1
  let u : M.H E := ⟨_, (L.mem x t g hx).2 hg⟩
  have e (n : ℕ) : θ ((x * y₁⁻¹)⁻¹ * M.j p (g ^ n) * (x * y₁⁻¹)) = (c u ^ n).1 := by
    rw [← map_pow c]
    refine congrArg θ ?_
    have := conj_pow (a := x⁻¹) (b := M.j p g) (i := n)
    rw [inv_inv] at this
    simp only [u, SubmonoidClass.mk_pow, this, map_pow]
    group
  have inj : Injective fun j : X f i => (emb p (x * y₁⁻¹)).comp j.1 := fun a b e => Subtype.ext (RingHom.ext fun z => (emb p _).injective (RingHom.congr_fun e z))
  obtain ⟨S, r, pr, fx⟩ := cycles (k y) (k_mul B hy) (c u) (weilActionOnEmbeddings g) _ inj fun j => RingHom.ext fun a => by
    have := (m (g ^ 1)).1 (j.1 a)
    rwa [e, pow_one, pow_one] at this
  rw [h.well E _ _ tγ, L.eq x t _ g hx ic.map_conj, Automorphic.Curve.extend, dite_eq_left u.2]
  refine Eq.trans ?_ (restrict h χ p t g hg _ (by
    convert r
    refine Set.ext fun t' => ⟨fun (a : t'.comp f = t) => ?_, ?_⟩
    · obtain ⟨x', hx'⟩ := ((h.rules N).2.2.2 p).1.ex t'
      have b : (emb p (x * y₁⁻¹)).comp ((M.gal ((x * y₁⁻¹)⁻¹ * x') : Qbar →+* Qbar).comp (M.ε N)) = t' := RingHom.ext fun z => by simp [WeilGroup₄.emb, hx' z]
      exact ⟨⟨_, RingHom.ext fun z => (emb p (x * y₁⁻¹)).injective ((RingHom.congr_fun b _).trans (RingHom.congr_fun (a.trans (emb_comp hy₁ hx).symm) z))⟩, b⟩
    · rintro ⟨j, rfl⟩
      exact (congrArg _ j.2).trans (emb_comp hy₁ hx))).symm
  change (χ (∏ j, k y j (c u)) : ℂ) = _
  rw [pr, Finset.prod_image inj.injOn, map_prod]
  refine (map_prod Circle.coeHom ..).trans (Finset.prod_congr rfl fun j _ => ?_)
  obtain ⟨a, b⟩ := k_fixed B hy (fx j)
  rw [b, ← e]
  exact (m _).2 N j.1 χ (e _ ▸ a)
end

end GeneralLinearForms.GoodFieldModel.WeilGroup₄
