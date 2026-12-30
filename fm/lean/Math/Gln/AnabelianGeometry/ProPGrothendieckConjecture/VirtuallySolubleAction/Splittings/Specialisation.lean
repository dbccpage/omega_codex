import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.LayerRank

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical commutatorElement
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O U V U₀ : Subgroup Q}
def specialisesTo₂ (h : IsOpenAbelianQuotient O U) (I : Fa p O) (M : Fa p U) : Prop :=
  HoldsOffThinSet fun ψ => ∀ ω, ω = ψ.comp (Subgroup.inclusion h.2.1) → TwistedCoboundaries ω ⊔ up h.2.1 M ψ = I ω ∧ HoldsOffThinSet fun χ => finrank ℂ_[p] (I χ) = finrank ℂ_[p] (I ω)

theorem i4_ci (h : O ≤ U) : Continuous (Subgroup.inclusion h) := continuous_subtype_val.subtype_mk _

variable {I : Fa p O} {M M' : Fa p U}
theorem specialisesTo_self_of_saturated (l : i4L p U) (h : IsOpenAbelianQuotient U U) (s : sat M = M) : specialisesTo₂ h M M := by
  obtain ⟨r, g⟩ := i4_gr l s
  refine holdsOffThinSubset_mono g fun ψ _ _ e ω o => ?_
  obtain rfl : ω = ψ := o
  refine ⟨le_antisymm (sup_le (i4_b s _) (iSup₂_le fun ζ z => ?_)) (le_sup_of_le_right (le_iSup₂_of_le 1 rfl fun v m => ⟨v, by rwa [mul_one], rfl⟩)), e ▸ g⟩
  obtain rfl : ζ = 1 := z
  rintro _ ⟨v, m, rfl⟩
  rwa [mul_one] at m

variable [IsTopologicalGroup Q] [CompactSpace Q]
theorem i4_key (l : i4L p U) (l' : i4L p O) {h : IsOpenAbelianQuotient O U} (s : sat M = M) (R : specialisesTo₂ h I M) {r r' : ℕ} (g : HoldsOffThinSet fun χ => finrank ℂ_[p] (M χ) = r) (g' : HoldsOffThinSet fun χ => finrank ℂ_[p] (I χ) = r') :
    HoldsOffThinSet fun ψ => (∀ v, v ∈ M ψ ↔ v ∈ ContinuousTwistedCocycles ψ ∧ v ∘ Subgroup.inclusion h.2.1 ∈ I (ψ.comp (Subgroup.inclusion h.2.1))) ∧ finrank ℂ_[p] (I (ψ.comp (Subgroup.inclusion h.2.1))) = r' ∧
      r' + O.relIndex U = O.relIndex U * r + 1 := by
  have := l.dom
  have := l'.dom
  have cd := (card_characters_eq_relIndex_and_separate (p := p) h).1
  have : Finite (charactersTrivialOnSubgroup p h.2.1) := Nat.finite_of_card_ne_zero (cd ▸ relIndex_ne_zero_of_isOpen₃ h.1)
  let _ := Fintype.ofFinite (charactersTrivialOnSubgroup p h.2.1)
  have lc : ∀ ζ : charactersTrivialOnSubgroup p h.2.1, ζ.1 ∈ FiniteOrderCharacters₂ p U := fun ζ => (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    Filter.mem_of_superset ((h.1.preimage (f := fun y : U => x.1⁻¹ * y.1) (by fun_prop)).mem_nhds (by simp)) fun y o => by
      have : ζ.1 (x⁻¹ * y) = 1 := DFunLike.congr_fun ζ.2 ⟨_, o⟩
      change ζ.1 y = ζ.1 x
      rw [← mul_inv_cancel_left x y, map_mul, this, mul_one]
  refine holdsOffThinSubset_mono (Th_and_of_isDomain R (holdsOffThinSet_forall_finite Set.finite_univ fun ζ _ => i4_tr l (lc ζ) (Th_and_of_isDomain l.ne g))) fun ψ _ c ⟨o, k⟩ => ?_
  obtain ⟨o1, o2⟩ := o _ rfl
  obtain ⟨_, -, -, a1, a2⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain o2 g')
  have nm : ∀ (g : U) (y : O), ∃ z, Subgroup.inclusion h.2.1 z = g * Subgroup.inclusion h.2.1 y * g⁻¹ := fun g y =>
    ⟨⟨g * y * g⁻¹, by simpa [commutatorElement_def] using mul_mem (h.2.2 (Subgroup.commutator_mem_commutator g.2 (h.2.1 y.2))) y.2⟩, rfl⟩
  have i : Function.Injective fun ζ : charactersTrivialOnSubgroup p h.2.1 => ψ * ζ.1 := fun a b e => Subtype.ext (MonoidHom.ext fun y => mul_left_cancel₀ (i4_n0 ψ y) (DFunLike.congr_fun e y))
  have e : ∀ ζ : charactersTrivialOnSubgroup p h.2.1, (ψ * ζ.1).comp (Subgroup.inclusion h.2.1) = ψ.comp (Subgroup.inclusion h.2.1) := fun ζ => by rw [MonoidHom.mul_comp, ζ.2, mul_one]
  have n : ψ.comp (Subgroup.inclusion h.2.1) ≠ 1 := fun o => (k ⟨inverseCharacter ψ, MonoidHom.ext fun y => (inverseCharacter_apply_eq_inv ψ _).trans (inv_eq_one.2 (DFunLike.congr_fun o y))⟩ trivial).1
    (MonoidHom.ext fun y => by simp [inverseCharacter_apply_eq_inv, i4_n0])
  have cc : ∀ ζ : charactersTrivialOnSubgroup p h.2.1, Continuous (ψ * ζ.1 : Pt p U) := fun ζ => c.mul (lc ζ).continuous
  have := fun ζ => i4_fd l s (cc ζ)
  rw [up, iSup_subtype'] at o1
  have rk := i4_rk nm i e n (S := fun ζ => M (ψ * ζ.1)) (fun _ => i4_b s _) fun ζ => i4_z s (cc ζ)
  rw [o1, Finset.sum_congr rfl fun ζ _ => (k ζ trivial).2, ← a1, a2, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, cd] at rk
  refine ⟨fun v => ⟨fun m => ⟨i4_z s c m, o1.le (mem_sup_right (mem_iSup_of_mem ⟨1, rfl⟩ ⟨v, by rwa [mul_one], rfl⟩))⟩, fun m => ?_⟩, a1.symm.trans a2, rk⟩
  have := mem_of_comp_mem_coboundaries_sup_iSup_map nm i e n (S := fun ζ => M (ψ * ζ.1)) (fun _ => i4_b s _) (fun ζ => i4_z s (cc ζ)) (a := ⟨1, rfl⟩) (by simpa using m.1) (o1.ge m.2)
  simpa using this

theorem le_of_specialisesTo_of_specialisesTo (l : i4L p U) (l' : i4L p O) {h : IsOpenAbelianQuotient O U} (t : sat I = I) (s : sat M = M) (s' : sat M' = M') (R : specialisesTo₂ h I M) (R' : specialisesTo₂ h I M') : M ≤ M' := by
  have := l.dom
  obtain ⟨_, g⟩ := i4_gr l' t
  rw [← s, ← s']
  exact sat_le_sat_of_th_le (holdsOffThinSubset_mono (Th_and_of_isDomain (i4_key l l' s R (i4_gr l s).choose_spec g) (i4_key l l' s' R' (i4_gr l s').choose_spec g)) fun ψ _ _ o v m => (o.2.1 v).2 ((o.1.1 v).1 m))

theorem i4_two (l : i4L p U) (l₁ : i4L p V) (l' : i4L p O) {h : IsOpenAbelianQuotient O U} {h₁ : IsOpenAbelianQuotient O V} {h₂ : IsOpenAbelianQuotient V U} {N : Fa p V} (t : sat I = I) (u : sat N = N) (s : sat M = M) (s' : sat M' = M')
    (R : specialisesTo₂ h I M) (R₁ : specialisesTo₂ h₁ I N) (R₂ : specialisesTo₂ h₂ N M') : M' = M := by
  have := l.dom
  obtain ⟨a, ga⟩ := i4_gr l' t
  obtain ⟨b, gb⟩ := i4_gr l₁ u
  obtain ⟨r, g⟩ := i4_gr l s
  obtain ⟨r', g'⟩ := i4_gr l s'
  have k := i4_key l l' s R g ga
  have k₁ := i4_key l₁ l' u R₁ gb ga
  have k₂ := i4_key l l₁ s' R₂ g' gb
  obtain rfl : r = r' := by
    obtain ⟨-, -, -, -, -, e⟩ := exists_point_of_holdsOffThinSubset k
    obtain ⟨-, -, -, -, -, e₁⟩ := exists_point_of_holdsOffThinSubset k₁
    obtain ⟨-, -, -, -, -, e₂⟩ := exists_point_of_holdsOffThinSubset k₂
    apply mul_left_cancel₀ (relIndex_ne_zero_of_isOpen₃ (U := U) h.1)
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ h₁.2.1 h₂.2.1] at e ⊢
    zify at *
    linear_combination e₁ - e + (O.relIndex V : ℤ) * e₂
  have : HoldsOffThinSet fun ψ => M' ψ = M ψ := holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain k k₂) (Th_and_of_isDomain g g')) fun ψ _ c ⟨⟨o, o₂⟩, q, q'⟩ => by
    have := i4_fd l s c
    refine eq_of_le_of_finrank_eq (fun v m => (o.1 v).2 ⟨i4_z s' c m, ?_⟩) (q'.trans q.symm)
    exact i4_cl l₁ l' (i4_ci h₁.2.1) u t (holdsOffThinSubset_mono k₁ fun χ _ _ o => ⟨fun v m => ((o.1 v).1 m).2, o.2.1⟩) (ψ := ψ.comp (Subgroup.inclusion h₂.2.1)) (c.comp (i4_ci _)) o.2.1 _ ((o₂.1 v).1 m).2
  rw [← s, ← s']
  exact le_antisymm (sat_le_sat_of_th_le (holdsOffThinSubset_mono this fun _ _ _ o => o.le)) (sat_le_sat_of_th_le (holdsOffThinSubset_mono this fun _ _ _ o => o.ge))

theorem i4_up (hQ : ProP p Q) (o : IsOpen (O : Set Q)) (l : O ≤ U) (P : Subgroup Q → Prop) (h : P O) (s : ∀ V ≤ U, ∀ V', IsOpenAbelianQuotient V' V → O ≤ V' → P V' → P V) : P U :=
  open_subgroup_induction_abelian_steps hQ o l (fun V => O ≤ V → P V → P U) (fun _ => id) (fun V a V' b c d e => c (d.trans b.2.1) (s V a V' b d e)) le_rfl h

theorem i4_dn (hQ : ProP p Q) (o : IsOpen (O : Set Q)) (l : O < U) : ∃ V < U, O ≤ V ∧ IsOpenAbelianQuotient V U :=
  (open_subgroup_induction_abelian_steps hQ o l.le (fun V => V = U ∨ ∃ W < U, V ≤ W ∧ IsOpenAbelianQuotient W U) (.inl rfl) (by
    rintro V - W b (rfl | ⟨X, x1, x2, x3⟩)
    exacts [b.2.1.eq_or_lt.imp_right fun c => ⟨W, c, le_rfl, b⟩, .inr ⟨X, x1, b.2.1.trans x2, x3⟩])).resolve_left l.ne

omit [CompactSpace Q] in
theorem i4_k (g : Q) (h : ∀ y ∈ U, g * y * g⁻¹ ∈ V) : ∃ k : U →* V, Continuous k ∧ ∀ y, (k y : Q) = g * y * g⁻¹ :=
  ⟨((MulAut.conj g).toMonoidHom.comp U.subtype).codRestrict V fun y => h y y.2, (show Continuous fun y : U => g * y.1 * g⁻¹ by fun_prop).subtype_mk _, fun _ => rfl⟩

theorem comp_conj_mem_tower (hQ : ProP p Q) (L : ∀ U : Subgroup Q, IsOpen (U : Set Q) → i4L p U) (o : IsOpen (O : Set Q)) [O.Normal] [O.FiniteIndex] {M : ∀ U : Subgroup Q, Fa p U} {D : Subgroup Q → Prop}
    (dn : ∀ U V, D U → O ≤ V → V ≤ U → D V) (H : ∀ U, D U → O ≤ U ∧ sat (M U) = M U ∧ ∀ V (h : IsOpenAbelianQuotient V U), O ≤ V → specialisesTo₂ h (M V) (M U))
    (st : ∀ k : O →* O, ⇑k ∈ rs (U₀.map MulAut.conj) O → ∀ ψ : Pt p O, Continuous ψ → ∀ c ∈ M O ψ, c ∘ k ∈ M O (ψ.comp k)) (d : D U) :
    ∀ k : U →* U, ⇑k ∈ rs (U₀.map MulAut.conj) U → ∀ ψ : Pt p U, Continuous ψ → ∀ c ∈ M U ψ, c ∘ k ∈ M U (ψ.comp k) := by
  rintro k ⟨_, ⟨g, g0, rfl⟩, hk⟩
  refine i4_up hQ o (H U d).1 (fun V => ∀ (W : Subgroup Q) (k : V →* W), D W → (∀ y, g * y * g⁻¹ ∈ W → y ∈ V) → (∀ y, (k y : Q) = g * y * g⁻¹) →
    ∀ ψ : Pt p W, Continuous ψ → ∀ c ∈ M W ψ, c ∘ k ∈ M V (ψ.comp k)) (fun W k w a b => ?_) (fun V v V' h o' ih W k w a b ψ _ => ?_) U k d (fun y m => ?_) hk
  · obtain rfl : O = W := (H W w).1.antisymm fun z m => by
      simpa [mul_assoc] using ‹O.Normal›.conj_mem _ (a (g⁻¹ * z * g) (by simpa [mul_assoc])) g
    exact st k ⟨_, ⟨g, g0, rfl⟩, b⟩
  · let W' := V'.comap (MulAut.conj g⁻¹).toMonoidHom
    have a' : ∀ z ∈ W, g⁻¹ * z * g⁻¹⁻¹ ∈ V := fun z m => a _ (by simpa [mul_assoc])
    have h' : IsOpenAbelianQuotient W' W := ⟨h.1.preimage (f := fun z => g⁻¹ * z * g⁻¹⁻¹) (by fun_prop), fun z m => by simpa [b, mul_assoc] using (k ⟨_, h.2.1 m⟩).2,
      Subgroup.commutator_le.2 fun x x1 y y1 => Subgroup.mem_comap.2 (by rw [map_commutatorElement]; exact h.2.2 (Subgroup.commutator_mem_commutator (a' x x1) (a' y y1)))⟩
    have oW : O ≤ W' := fun z m => o' (‹O.Normal›.conj_mem _ m g⁻¹)
    obtain ⟨k', -, b'⟩ := i4_k (U := V') (V := W') g fun y m => by simpa [W', mul_assoc]
    obtain ⟨κ, cκ, bκ⟩ := i4_k g⁻¹ a'
    have ck : Continuous k := continuous_induced_rng.2 ((show Continuous fun y : V => g * y.1 * g⁻¹ by fun_prop).congr fun y => (b y).symm)
    have e1 : κ.comp k = .id _ := MonoidHom.ext fun y => Subtype.ext (by simp [bκ, b, mul_assoc])
    have e2 : k.comp κ = .id _ := MonoidHom.ext fun y => Subtype.ext (by simp [bκ, b, mul_assoc])
    have dV := dn U V d (o'.trans h.2.1) v
    have dW := dn W W' w oW h'.2.1
    have lo := fun X (x : D X) => L X (Subgroup.isOpen_mono (H X x).1 o)
    have ky := fun X Y (x : D X) (h : IsOpenAbelianQuotient Y X) (y : O ≤ Y) => i4_key (lo X x) (L Y h.1) (H X x).2.1 ((H X x).2.2 Y h y) (i4_gr (lo X x) (H X x).2.1).choose_spec
      (i4_gr (L Y h.1) (H Y (dn X Y x y h.2.1)).2.1).choose_spec
    have := (lo W w).dom
    refine i4_ex (lo W w) (lo V dV) ck cκ e2 e1 (H W w).2.1 (H V dV).2.1 (holdsOffThinSubset_mono (Th_and_of_isDomain (ky W W' w h' oW) (i4_iso (lo V dV) (lo W w) cκ ck e1 (ky V V' dV h o')))
      fun χ _ c q v m => (q.2.1 _).2 ⟨cocycle_comp_mem_cocycles_pullback ck ((q.1.1 v).1 m).1, ?_⟩) ψ
    have := ih W' k' dW (fun y m => by simpa [W', mul_assoc] using m) b' _ (c.comp (i4_ci h'.2.1)) _ ((q.1.1 v).1 m).2
    have e : (Subgroup.inclusion h'.2.1).comp k' = k.comp (Subgroup.inclusion h.2.1) := MonoidHom.ext fun y => Subtype.ext ((b' y).trans (b (Subgroup.inclusion h.2.1 y)).symm)
    rw [MonoidHom.comp_assoc, e, Function.comp_assoc, ← MonoidHom.coe_comp, e] at this
    exact this
  · have : ∀ n : ℕ, g ^ (n + 1) * y * (g ^ (n + 1))⁻¹ ∈ U := fun n => by
      induction n with
      | zero => simpa
      | succ n ih =>
        have := (k ⟨_, ih⟩).2
        rw [hk, MulAut.conj_apply] at this
        convert this using 1
        group
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := O))
    have q : g ^ (n + 1) ∈ U := (H U d).1 (by simpa [e] using O.pow_index_mem g)
    simpa [mul_mem_cancel_left q, mul_mem_cancel_right (inv_mem q)] using this n
end

theorem i4_of (i2 : I2) : I4 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 h10 O le cr
  replace i2 := i2 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 h10
  have L := i4L_of_isOpen p Q g a b G₀ h1 h2 h3 h4 h5
  have lo := fun U (h : O ≤ U) => L U (Subgroup.isOpen_mono h cr.1)
  generalize κ.range = G at *
  have : O.Normal := ⟨fun u m s => cr.2 (MulAut.conj s) (show Continuous fun x => s * x * s⁻¹ by fun_prop) u m⟩
  have := O.quotient_finite_of_isOpen cr.1
  have := Subgroup.finiteIndex_of_finite_quotient (H := O)
  refine ⟨fun I id st => ?_, fun M M' t => ⟨fun t' e U u o => i4_up h2 cr.1 o (fun V => M V = M' V) e fun V v V' h o' ih => ?_, ?_⟩⟩
  · let D : ℕ → Subgroup Q → Prop := fun n U => O ≤ U ∧ U ≤ U₀ ∧ O.index ≤ U.index + n
    have dn : ∀ n U V, D n U → O ≤ V → V ≤ U → D n V := fun n U V d o v => by
      have := Subgroup.finiteIndex_of_le o
      exact ⟨o, v.trans d.2.1, d.2.2.trans (Nat.add_le_add_right (Subgroup.index_antitone v) n)⟩
    have cj := fun n (M : ∀ U : Subgroup Q, Fa p U) (e : M O = I) (H : ∀ U, D n U → IsIdealFamily G (M U) ∧ ∀ V (h : IsOpenAbelianQuotient V U), O ≤ V → specialisesTo₂ h (M V) (M U)) U (d : D n U) =>
      comp_conj_mem_tower h2 L cr.1 (dn n) (fun U d => ⟨d.1, (H U d).1.1.1, (H U d).2⟩) (U₀ := U₀) (e ▸ st) d
    have : ∀ n, ∃ M : ∀ U : Subgroup Q, Fa p U, M O = I ∧ ∀ U, D n U → IsIdealFamily G (M U) ∧ ∀ V (h : IsOpenAbelianQuotient V U), O ≤ V → specialisesTo₂ h (M V) (M U) := fun n => by
      induction n with
      | zero =>
        refine ⟨Function.update (fun _ => ⊥) O I, Function.update_self .., fun U d => ?_⟩
        obtain rfl : O = U := d.1.eq_or_lt.resolve_right fun l => (Subgroup.index_strictAnti l).not_ge d.2.2
        rw [Function.update_self]
        refine ⟨id, fun V h o => ?_⟩
        obtain rfl : O = V := o.antisymm h.2.1
        rw [Function.update_self]
        exact specialisesTo_self_of_saturated (L O cr.1) h id.1.1
      | succ n ih =>
        obtain ⟨M, e, H⟩ := ih
        have lt : ∀ U V, D (n + 1) U → O ≤ V → V < U → D n V := fun U V d o v => by
          have := Subgroup.finiteIndex_of_le o
          have := Subgroup.index_strictAnti v
          exact ⟨o, v.le.trans d.2.1, by have := d.2.2; omega⟩
        have : ∀ U : Subgroup Q, ∃ N : Fa p U, (D n U → N = M U) ∧ (D (n + 1) U → IsIdealFamily G N ∧ ∀ V (h : IsOpenAbelianQuotient V U), O ≤ V → V < U → specialisesTo₂ h (M V) N) := fun U => by
          by_cases d : D n U
          · exact ⟨M U, fun _ => rfl, fun _ => ⟨(H U d).1, fun V h o _ => (H U d).2 V h o⟩⟩
          by_cases d' : D (n + 1) U
          swap
          · exact ⟨⊥, fun o => absurd o d, fun o => absurd o d'⟩
          have ex : ∀ V (h : IsOpenAbelianQuotient V U), O ≤ V → V < U → ∃ N, IsIdealFamily G N ∧ specialisesTo₂ h (M V) N := fun V h o v => i2 U d'.2.1 V h _ (H V (lt U V d' o v)).1
            fun k ⟨k', a, b⟩ => cj n M e H V (lt U V d' o v) k ⟨k', Subgroup.map_mono d'.2.1 a, b⟩
          obtain ⟨W, w, o, h⟩ := i4_dn h2 cr.1 (d'.1.lt_of_ne (by rintro rfl; exact d ⟨le_rfl, le, Nat.le_add_right _ _⟩))
          obtain ⟨N, n1, n2⟩ := ex W h o w
          refine ⟨N, fun o => absurd o d, fun _ => ⟨n1, fun V h' o' v => ?_⟩⟩
          obtain ⟨N', m1, m2⟩ := ex V h' o' v
          have hi : IsOpenAbelianQuotient (W ⊓ V) U := ⟨h.1.inter h'.1, inf_le_left.trans h.2.1, le_inf h.2.2 h'.2.2⟩
          have oi := le_inf o o'
          obtain ⟨K, k1, k2⟩ := ex _ hi oi (inf_le_left.trans_lt w)
          have tw : ∀ X (x : IsOpenAbelianQuotient X U) (Y : Fa p U), W ⊓ V ≤ X → X < U → IsIdealFamily G Y → specialisesTo₂ x (M X) Y → Y = K := fun X x Y i l y r =>
            have dX := lt U X d' (oi.trans i) l
            i4_two (lo U d'.1) (L X x.1) (L _ hi.1) (H _ (dn n X _ dX oi i)).1.1.1 (H X dX).1.1.1 k1.1.1 y.1.1 k2
              ((H X dX).2 _ ⟨hi.1, i, (Subgroup.commutator_mono l.le l.le).trans hi.2.2⟩ oi) r
          rwa [tw W h N inf_le_left w n1 n2, ← tw V h' N' inf_le_right v m1 m2]
        choose N n1 n2 using this
        refine ⟨N, (n1 O ⟨le_rfl, le, Nat.le_add_right _ _⟩).trans e, fun U d => ⟨(n2 U d).1, fun V h o => ?_⟩⟩
        obtain rfl | v := h.2.1.eq_or_lt
        · exact specialisesTo_self_of_saturated (L V h.1) h (n2 V d).1.1.1
        · rw [n1 V (lt U V d o v)]
          exact (n2 U d).2 V h o v
    obtain ⟨M, e, H⟩ := this O.index
    exact ⟨M, e, fun U u o => have d : D O.index U := ⟨o, u, Nat.le_add_left _ _⟩; ⟨(H U d).1, cj _ M e H U d, (H U d).2⟩⟩
  · have oV := o'.trans h.2.1
    obtain ⟨a1, -, a2⟩ := t V (v.trans u) oV
    obtain ⟨b1, -, b2⟩ := t' V (v.trans u) oV
    have s := (t V' (h.2.1.trans (v.trans u)) o').1.1.1
    have r : specialisesTo₂ h (M V') (M' V) := ih ▸ b2 V' h o'
    exact (le_of_specialisesTo_of_specialisesTo (lo V oV) (L V' h.1) (h := h) s a1.1.1 b1.1.1 (a2 V' h o') r).antisymm (le_of_specialisesTo_of_specialisesTo (lo V oV) (L V' h.1) s b1.1.1 a1.1.1 r (a2 V' h o'))
  · have s := fun U u o => (t U u o).1.1.1
    have l := lo U₀ le
    have := l.dom
    obtain ⟨r, g⟩ := i4_gr l (s U₀ le_rfl le)
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero (by
      rintro rfl
      obtain ⟨ψ, -, c, e, n⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain g l.ne)
      have := i4_fd l (s U₀ le_rfl le) c
      exact n (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun ((finrank_eq_zero.1 e).le (i4_b (s U₀ le_rfl le) ψ (subset_span rfl))) y)))
    refine ⟨m, fun U u o => open_subgroup_induction_abelian_steps h2 (Subgroup.isOpen_mono o cr.1) u (fun V => O ≤ V → HoldsOffThinSet fun ψ => finrank ℂ_[p] (M V ψ) = m * V.relIndex U₀ + 1) (fun _ => by simpa using g) (fun V v W h ih o => ?_) o⟩
    have oV := o.trans h.2.1
    obtain ⟨r, g'⟩ := i4_gr (L W h.1) (s W (h.2.1.trans v) o)
    obtain ⟨-, -, -, -, -, e⟩ := exists_point_of_holdsOffThinSubset (i4_key (lo V oV) (L W h.1) (h := h) (s V v oV) ((t V v oV).2.2 W h o) (ih oV) g')
    have : r = m * W.relIndex U₀ + 1 := by
      rw [← Subgroup.relIndex_mul_relIndex _ _ _ h.2.1 v]
      zify at e ⊢
      linear_combination e
    exact this ▸ g'
end ProPGrothendieck.VirtuallySolubleAction
