import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Twists
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceBoundaryTwist
open Aux
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {σ : Type} [Fintype σ] [DecidableEq σ] {S S' T Q : Set (Place p)}

variable (D) in
abbrev ContinuousHomToZp : Type := D.GK →ₜ* Multiplicative ℤ_[p]

def Anti (F : ContinuousHomToZp D) : Prop := ∀ x, F (D.cK x) = (F x)⁻¹
def Unr (F : ContinuousHomToZp D) (S : Set (Place p)) : Prop := ∀ w ∉ S, ∀ x : D.GK, ↑x ∈ w.I → F x = 1
def moves (F : ContinuousHomToZp D) : Set (Place p) := {w | ∃ x : D.GK, ↑x ∈ w.D ∧ F x ≠ 1}
def minus (F : ContinuousHomToZp D) : ContinuousHomToZp D := F * (F.comp D.cK)⁻¹

variable {F : ContinuousHomToZp D}

theorem minus_apply (x) : minus F x = F x * (F (D.cK x))⁻¹ := rfl

theorem anti_minus : Anti (minus F) := fun x => by
  let n : D.GK := ⟨_, D.N_le_K D.c_sq⟩
  have e : D.cK (D.cK x) = n * x * n⁻¹ := by ext1; simp [n, mul_assoc]
  simp [minus_apply, e]

theorem Unr.mono (h : Unr F S) (le : S ⊆ S') : Unr F S' := fun w hw => h w (hw <| le ·)

theorem Unr.minus (h : Unr F S) (s : IsStable D.Kc S) : Unr (minus F) S := fun w hw x hx => by
  simp [minus_apply, h w hw x hx, h _ (mt (s.smul_mem_iff D.conjugation_mem_conjugationFixedField).1 hw) (D.cK x) (Place.conj_mem_I_smul.2 hx)]

theorem Anti.stable (h : Anti F) : IsStable D.Kc (moves F) :=
  R.Setting.CStable.isStable (fun _ ⟨x, hx, e⟩ => ⟨D.cK x, Place.conj_mem_D_smul.2 hx, by rwa [h, inv_ne_one]⟩)
    fun g hg _ ⟨x, hx, e⟩ => ⟨⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹, Place.conj_mem_D_smul.2 hx, by rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩

theorem Anti.descend (h : Anti F) (u : Unr F S) : ∃ a : D.T S →ₜ* Multiplicative ℤ_[p], ∀ x, a (D.toT S x) = F x :=
  BaseAux.descend (D.toT S) toTor_surjective F fun _ e => toTor_eq_one.1 e (fun x => (F x).toAdd)
    ⟨F.continuous, map_mul F, u, fun x y e => by rw [show y = D.cK x from Subtype.ext e]; exact h x⟩

theorem exists_level (h : (Place.char '' S).Finite) : ∃ T, (∀ K : Subgroup (𝔾 p), IsLevel K T) ∧ S ⊆ T :=
  ⟨_, fun _ => ((isLevel_pPlaces ⊤).union (isPrimeSet_primesOf ⊤ h)).mono le_top, fun w hw => .inr ⟨w, hw, 1, trivial, one_smul _ _⟩⟩

theorem glue (o : Onto D.K ℤ_[p] T Q) (hT : IsPrimeSet D.Kc T) (hQ : IsStable D.Kc Q) (W : Place p → ContinuousHomToZp D → Prop)
    (st : ∀ b, Anti b → IsStable D.Kc {w | W w b}) (ex : ∀ w, ∃ b, Anti b ∧ W w b) :
    ∃ A : ContinuousHomToZp D, Anti A ∧ Unr A (T ∪ Q) ∧ ∀ w ∈ T, ∃ b, W w b ∧ ∀ x : D.GK, ↑x ∈ w.D → A x = b x ^ 2 := by
  obtain ⟨B, hB, inv⟩ : ∃ B : Place p → ContinuousHomToZp D, (∀ w, Anti (B w) ∧ W w (B w)) ∧ ∀ g ∈ D.Kc, ∀ w, B (g • w) = B w :=
    ⟨fun w => Classical.epsilon fun b => Anti b ∧ W w b, fun w => Classical.epsilon_spec (ex w), fun g hg w =>
      congrArg Classical.epsilon (funext fun b => propext (and_congr_right fun a => (st b a).smul_mem_iff hg))⟩
  obtain ⟨n, v, hv⟩ := (hT.mono (L := D.K.toSubgroup) D.setting_le_conjugationFixedField).exists_reps
  obtain ⟨F, a, -, c⟩ := o v hv.mem hv.inj fun i => (B (v i)).comp ⟨Subgroup.inclusion inf_le_right, continuous_inclusion inf_le_right⟩
  have key : ∀ w ∈ T, ∀ x : D.GK, ↑x ∈ w.D → F x = B w x := fun w hw x hx => by
    obtain ⟨i, g, hg, rfl⟩ := hv.surj w hw
    lift g to D.GK using hg
    have : F _ = B (v i) (g⁻¹ * x * g) := a i (g⁻¹ * x * g) (Place.mem_D_smul.1 hx)
    rw [inv g (D.setting_le_conjugationFixedField g.2)]; simpa using this
  refine ⟨minus F, anti_minus, Unr.minus c fun g hg w => Or.imp (hT.stable g hg w) (hQ g hg w), fun w hw => ⟨_, (hB w).2, fun x hx => ?_⟩⟩
  rw [minus_apply, key w hw x hx, key _ (hT.stable _ D.conjugation_mem_conjugationFixedField w hw) (D.cK x) (Place.conj_mem_D_smul.2 hx), inv _ D.conjugation_mem_conjugationFixedField,
    (hB w).1, inv_inv, sq]

theorem exists_sym (h : IsPrimeSet D.K Q) (g : ∀ w ∈ Q, D.Good w ∧ w.IsDeep D.K) (av : ∀ w ∈ Q, ∀ g : 𝔾 p, g • w ∉ T) :
    ∃ U, IsPrimeSet D.Kc U ∧ Q ⊆ U ∧ ∀ w ∈ U, (D.Good w ∧ w.IsDeep D.K) ∧ w ∉ T := by
  refine ⟨primesOf D.Kc.toSubgroup Q, isPrimeSet_primesOf _ h.finite, fun w hw => ⟨w, hw, 1, one_mem _, one_smul _ _⟩, ?_⟩
  rintro _ ⟨w, hw, k, hk, rfl⟩
  have f := D.basicData_Kc_le_F hk
  exact ⟨⟨(D.good_smul f).2 (g w hw).1, (g w hw).2.conj fun x =>
    ⟨fun m => by simpa [mul_assoc] using D.conj_mem_K (inv_mem f) m, D.conj_mem_K f⟩⟩, av w hw k⟩

variable (D) in
theorem exists_ell : ∃ l : ContinuousHomToZp D, Anti l ∧ ∀ x, l x = 1 ↔ D.B.ell x = 0 := by
  obtain ⟨l, hl⟩ := BaseAux.exists_scale (D.B.ellRestrict D.K)
  have n : D.c ∉ D.B.LimitFieldOfE := by rw [← D.E_eq]; exact D.c_notMem_E
  refine ⟨l, fun x => ?_, hl⟩
  rw [eq_inv_iff_mul_eq_one, ← map_mul, hl, map_mul]
  change D.B.ell (D.c * x * D.c⁻¹) + D.B.ell x = 0
  simp [D.B.ell_conj, Base.sign, n]

theorem exists_hom (T : SliceModulus D) {T₁} (h₁ : ∀ K : Subgroup (𝔾 p), IsLevel K T₁) (le : T.S ⊆ T₁) {l : ContinuousHomToZp D} (al : Anti l)
    (hl : ∀ x, l x = 1 ↔ D.B.ell x = 0) : ∃ (A : ContinuousHomToZp D) (U : _), Anti A ∧ IsPrimeSet D.Kc U ∧ (∀ w ∈ U, (D.Good w ∧ w.IsDeep D.K) ∧ w ∉ T₁) ∧
    Unr A (pPlaces p ∪ U) ∧ T.S ⊆ moves A ∧ (∀ w ∈ pPlaces p, ∀ x : D.GK, ↑x ∈ w.D → A x = l x ^ 2) ∧
    (∀ w ∈ T₁, w ∉ T.S → ∀ x : D.GK, ↑x ∈ w.D → A x = 1) ∧ ∃ q ∉ T₁, ∃ τ : D.GK, ↑τ ∈ q.I ∧ eps p τ = 1 ∧ A τ ≠ 1 := by
  obtain ⟨g, g1, g2⟩ := R.Nine.exists_good D.toR
  obtain ⟨q, τ, φ, hq, qg, qT, -⟩ := R.Nine.exists_prime (D := D.toR) (h₁ _) g1 g2
  have τI : ↑τ ∈ q.I := hq.isTau.1.1
  have τD := q.I_le_D τI
  obtain ⟨T₂, h₂, le₂⟩ := exists_level ((h₁ D.K).union (q.isPrimeSet_prime _)).finite
  have q₂ : q ∈ T₂ := le₂ (.inr (q.mem_prime_self _))
  replace le₂ : T₁ ⊆ T₂ := fun _ h => le₂ (.inl h)
  obtain ⟨Q₀, a, b, c, o⟩ := R.Nine.exists_good_aux (D := D.toR) (h₂ _)
  obtain ⟨Q, hQ, s, gQ⟩ := exists_sym a b c
  replace o := o.mono s
  obtain ⟨U, hU, qU, gU⟩ := exists_sym (D := D) (T := T₁) (q.isPrimeSet_prime _) (R.Nine.good_prime qg hq.deep) (by
    rintro _ ⟨k, -, rfl⟩ g
    rwa [(h₁ ⊤).stable.smul_mem_iff trivial, (h₁ ⊤).stable.smul_mem_iff trivial])
  obtain ⟨A, aA, uA, hA⟩ := glue o (h₂ _).1 hQ.stable
    (fun w b => Unr b (pPlaces p) ∧ (w ∈ pPlaces p → b = l) ∧ (w ∈ T.S → w ∈ moves b) ∧ (w ∉ T.S → b = 1))
    (fun b a g hg w h => by
      simpa only [Set.mem_setOf_eq, Place.smul_mem_pPlaces, a.stable.smul_mem_iff hg, (T.cStable.isStable T.lv.level.stable).smul_mem_iff hg] using h)
    fun w => by
      by_cases m : w ∈ T.S
      swap; exact ⟨1, fun _ => inv_one.symm, fun _ _ _ _ => rfl, fun h => (m (T.lv.level.2 h)).elim, fun h => (m h).elim, fun _ => rfl⟩
      by_cases k : w ∈ pPlaces p
      · obtain ⟨x, a, b, c⟩ := D.B.exists_ell_ne D.K k
        exact ⟨l, al, fun v h x hx => (hl x).2 (D.B.ell_unr h hx), fun _ => rfl, fun _ => ⟨⟨x, b⟩, w.I_le_D a, mt (hl _).1 c⟩, fun h => (h m).elim⟩
      obtain ⟨-, x, a, b, c⟩ := T.good w m k
      obtain ⟨f, hf, n⟩ := not_forall₂.1 (mt toTor_eq_one.2 c)
      exact ⟨⟨.mk' (fun g => .ofAdd (f g)) hf.map_mul, hf.continuous⟩, fun x => hf.conj x _ rfl, hf.unram, fun h => (k h).elim,
        fun _ => ⟨⟨x, b⟩, a, n⟩, fun h => (h m).elim⟩
  obtain ⟨f, hf⟩ := AuxiliaryPrimeExistence₃.exists_tau_char hq
  obtain ⟨F, F1, F2, F3⟩ := o.exists_char (fun _ : Unit => q) (fun _ => q₂) (fun _ _ _ _ _ => rfl) fun _ => f
  have mul (x) : (A * minus F) x = A x * minus F x := rfl
  have e : ∀ w ∈ T₁, ∀ x : D.GK, ↑x ∈ w.D → (A * minus F) x = A x := fun w hw x hx => by
    have k (w) (h : w ∈ T₁) := F2 w (le₂ h) fun _ => Set.disjoint_left.1 (System.disjoint_prime (h₁ D.K).stable qT) h
    simp [mul, minus_apply, k w hw x hx, k _ ((h₁ ⊤).stable D.c trivial w hw) (D.cK x) (Place.conj_mem_D_smul.2 hx)]
  have un : Unr A (pPlaces p ∪ Q) := fun w hw x hx => by
    by_cases m : w ∈ T₂
    · obtain ⟨b, h, k⟩ := hA w m
      rw [k x (w.I_le_D hx), h.1 w (hw <| .inl ·) x hx, one_pow]
    · exact uA w (not_or_intro m (hw <| .inr ·)) x hx
  have uF : Unr F (Q ∪ U) := fun w hw => F3 w (hw <| .inl ·) fun _ h => hw (.inr (qU h))
  refine ⟨A * minus F, Q ∪ U, fun x => by rw [mul, mul, aA, anti_minus, mul_inv], hQ.union hU,
    fun w h => h.elim (fun h => (gQ w h).imp_right (mt (le₂ ·))) (gU w), fun w hw x hx => ?_, fun w hw => ?_, fun w hw x hx => ?_,
    fun w hw n x hx => ?_, q, qT, τ, τI, hq.deep.2 ⟨τD, τ.2⟩, ?_⟩
  · rw [mul, un w (fun h => hw (h.imp_right .inl)) x hx, uF.minus (hQ.union hU).stable w (hw <| .inr ·) x hx, one_mul]
  · obtain ⟨b, h, k⟩ := hA w (le₂ (le hw))
    obtain ⟨x, hx, n⟩ := h.2.2.1 hw
    exact ⟨x, hx, by rw [e w (le hw) x hx, k x hx]; simpa using n⟩
  · have m := (h₁ ⊤).2 hw
    obtain ⟨b, h, k⟩ := hA w (le₂ m)
    rw [e w m x hx, k x hx, h.2.1 hw]
  · obtain ⟨b, h, k⟩ := hA w (le₂ hw)
    rw [e w hw x hx, k x hx, h.2.2.2 n]; exact one_pow 2
  · rw [mul, un q (not_or_intro qg.1 fun h => (gQ q h).2 q₂) τ τI, minus_apply, F1 () τ τD,
      F2 _ ((h₂ ⊤).stable D.c trivial q q₂) (fun _ => qg.c_notMem_prime) (D.cK τ) (Place.conj_mem_D_smul.2 τD), one_mul, inv_one, mul_one]
    exact (hf _).trans_ne (one_ne_zero (α := ℤ_[p]))

theorem exists_char {T : SliceModulus D} {z : σ → Marked p} (h : IsPairs T z) : ∃ (S : LagrangianBundles.Lev D) (a : D.T S.S →ₜ* Multiplicative ℤ_[p]),
    (∀ i, (z i).w ∉ S.S ∧ a (D.toT S.S ⟨_, (h.deep i).isFrob.1⟩) = 1) ∧ IsFreeFamily p (fun i => D.toT S.S ⟨_, (h.deep i).isFrob.1⟩) ∧
    (∀ d ∈ S.edge.D, a d = 1 ↔ S.edge.ℓ d = 1) ∧ (∀ w ∈ T.S ∪ S.S, ∃ g : D.GK, ↑g ∈ w.D ∧ a (D.toT S.S g) ≠ 1) ∧
    ∃ w ∉ T.S, ∃ g : D.GK, ↑g ∈ w.I ∧ a (D.toT S.S g) ≠ 1 := by
  obtain ⟨T₁, h₁, le⟩ := exists_level (S := T.S ∪ .range fun i => (pairs D z i).w)
    (by rw [Set.image_union]; exact T.lv.level.finite.union ((Set.finite_range _).image _))
  have zT (i) : (pairs D z i).w ∈ T₁ := le (.inr ⟨i, rfl⟩)
  obtain ⟨l, al, hl⟩ := exists_ell D
  obtain ⟨A, U, aA, hU, gU, uA, mv, atp, triv, q, qT, τ, τI, ετ, Aτ⟩ := exists_hom T h₁ (fun _ h => le (.inl h)) al hl
  obtain ⟨a₀, ha₀⟩ := exists_cl A uA
  replace ha₀ (x : D.GK) : a₀ (toCl _ _ x) = A x := by simpa using ha₀ x x.2
  obtain ⟨Q, hQ, gQ, av, o, mQ⟩ := R.Nine.exists_aux (D := D.toR) a₀.toMonoidHom ετ ((ha₀ τ).trans_ne Aτ)
    ((h₁ _).union (hU.mono D.setting_le_conjugationFixedField)) (Set.union_subset_union_left _ (h₁ ⊤).2)
  obtain ⟨V, hV, QV, gV⟩ := exists_sym (T := T₁) hQ gQ fun w hw g k => av w hw g (.inl k)
  have gd (w) (h : w ∈ U ∪ V) := h.elim (gU w) (gV w)
  have lev : IsLevel D.Kc (pPlaces p ∪ (U ∪ V) ∩ moves A) := (isLevel_pPlaces _).union
    ⟨fun g hg w => And.imp ((hU.union hV).stable g hg w) (aA.stable g hg w), (hU.union hV).finite.subset (Set.image_mono Set.inter_subset_left)⟩
  let S : LagrangianBundles.Lev D := ⟨_, lev.mono D.setting_le_conjugationFixedField, lev.stable _ D.conjugation_mem_conjugationFixedField, fun w h n => (gd w (h.resolve_left n).1).1⟩
  have QS : Q ⊆ S.S := fun w hw => by
    obtain ⟨x, hx⟩ := w.exists_isFrob D.K
    exact .inr ⟨.inr (QV hw), ⟨x, hx.1⟩, hx.mem_D, (ha₀ _).symm.trans_ne (mQ w hw ⟨x, hx.1⟩ hx)⟩
  obtain ⟨a, ha⟩ := aA.descend (S := S.S) fun w hw x hx => by_contra fun n =>
    n (uA w (fun h => hw (h.imp_right fun h => ⟨.inl h, x, w.I_le_D hx, n⟩)) x hx)
  refine ⟨S, a, fun i => ⟨not_or_intro (h.good i).1 fun k => (gd _ k.1).2 (zT (.inl i)),
    (ha _).trans (triv _ (zT (.inl i)) (h.notMem i) _ (h.deep i).isFrob.mem_D)⟩, fun i => ?_, fun d hd => ?_, fun w hw => ?_,
    q, fun h => qT (le (.inl h)), τ, τI, (ha τ).trans_ne Aτ⟩
  · obtain ⟨u, u1, u2⟩ := (z i).w.exists_unramChar D.K
    obtain ⟨F, F1, F2, F3⟩ := o.exists_char (fun _ : Unit => (z i).w) (fun _ => .inl (zT (.inl i))) (fun _ _ _ _ _ => rfl) fun _ => u
    have uF : Unr F S.S := fun w hw => by
      by_cases m : w ∈ (z i).w.prime D.K
      exacts [unram_of_mem_prime F m fun x hx => (F1 () x (Place.I_le_D _ hx)).trans (u1 _ hx), F3 w (hw <| QS ·) fun _ => m]
    obtain ⟨e, he⟩ := anti_minus.descend (uF.minus lev.stable)
    have k (j) (n : .inl i ≠ j) := F2 _ (.inl (zT j)) fun _ m => n (h.distinct (.inl i) j m)
    have key (j) : e (D.toT S.S ⟨_, (h.deep j).isFrob.1⟩) = F ⟨_, (h.deep j).isFrob.1⟩ := by
      rw [he, minus_apply, k (.inr j) nofun (D.cK _) (Place.conj_mem_D_smul.2 (h.deep j).isFrob.mem_D), inv_one, mul_one]
    exact ⟨e, (key i).trans ((F1 () _ (h.deep i).isFrob.mem_D).trans (u2 _ (h.deep i).isFrob)),
      fun j n => (key j).trans (k (.inl j) (by simpa using n.symm) _ (h.deep j).isFrob.mem_D)⟩
  · obtain ⟨x, hx, rfl⟩ : ∃ x : D.GK, A x = l x ^ (2 : ℕ) ∧ D.toT S.S x = d := Subgroup.mem_map.1 <|
      (iSup₂_le fun w hw => Subgroup.map_mono fun x hx => atp w hw x (w.I_le_D hx) :
        S.edge.D ≤ (A.toMonoidHom.eqLocus (l.toMonoidHom ^ 2)).map (D.toT S.S).toMonoidHom) hd
    rw [ha, hx, Base.edge_ℓ, S.hasEll.ellOn_apply]
    simp [hl]
  · simp only [ha]
    rcases hw with k | k | k
    exacts [mv k, mv (T.lv.level.2 k), k.2]

end ArtinSoluble.L.SliceTheory.SliceBoundaryTwist
