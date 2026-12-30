import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part02

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetTheory.FiniteVariables Function Classical
variable {L τ : Type} [Fintype L] [Fintype τ] {N : ℕ} [NeZero N] {Z : NameSampleSpace → L → ZMod N}
local notation "Unif" => JetTheory.Unif
theorem unif_inst' {R : Type} {i i' : Fintype R} {E : NameSampleSpace → R} (h : @JetTheory.Unif R i E) : @JetTheory.Unif R i' E := by convert h
theorem indep_of_inj {Γ Γ₁ Γ₂ : Type} [Fintype Γ] [Fintype Γ₁] [Fintype Γ₂] {Y : NameSampleSpace → Γ} (u : Unif Y) (f : Γ → Γ₁) (g : Γ → Γ₂)
    (i : ∀ x y, f x = f y → g x = g y → x = y) (c : card Γ = card Γ₁ * card Γ₂) : Indep (fun ω => f (Y ω)) fun ω => g (Y ω) :=
  (JetTheory.unif_pair_iff.1 (unif_equiv u (.ofBijective (fun x => (f x, g x)) ((bijective_iff_injective_and_card _).2
    ⟨fun x y e => i x y (congrArg Prod.fst e) (congrArg Prod.snd e), c.trans (card_prod _ _).symm⟩)))).2.2
theorem unif_cast {N' : ℕ} [NeZero N'] (h : N' ∣ N) (u : Unif Z) : Unif fun ω x => ZMod.castHom h (ZMod N') (Z ω x) :=
  u.comp (JetTheory.balanced_hom ((ZMod.castHom h (ZMod N')).toAddMonoidHom.compLeft L) (ZMod.castHom_surjective h).comp_left)
theorem val_cast {N' : ℕ} [NeZero N'] (h : N' ∣ N) (z : ZMod N) : (ZMod.castHom h (ZMod N') z).val = z.val % N' := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
theorem unif_sub (u : Unif Z) {ρ : τ → L} (i : Injective ρ) : Unif fun ω t => Z ω (ρ t) :=
  u.comp (JetTheory.balanced_hom (LinearMap.funLeft ℤ (ZMod N) ρ).toAddMonoidHom (LinearMap.funLeft_surjective_of_injective ℤ _ _ i))
abbrev Out (ρ : τ → L) := {x // x ∉ Set.range ρ}
theorem card_out {ρ : τ → L} (i : Injective ρ) : card L = card τ + card (Out ρ) := by
  have := card_subtype_compl (· ∈ Set.range ρ)
  have a := card_subtype_le (· ∈ Set.range ρ)
  have b := Set.card_range_of_injective i
  have e : card {x // x ∈ Set.range ρ} = card τ := by convert b
  have f : card (Out ρ) = card L - card {x // x ∈ Set.range ρ} := by convert this
  omega
theorem ext_out {ρ : τ → L} {R : Type} {z z' : L → R} (a : ∀ t, z (ρ t) = z' (ρ t)) (b : (fun x : Out ρ => z x) = fun x : Out ρ => z' x) : z = z' :=
  funext fun x => if h : x ∈ Set.range ρ then let ⟨t, e⟩ := h; e ▸ a t else congrFun b ⟨x, h⟩
theorem H_cell (u : Unif Z) {ρ : τ → L} (i : Injective ρ) {M : τ → ℕ} (h : ∀ t, M t ∣ N) :
    JetTheory.H (fun ω t => (Z ω (ρ t)).val / M t) = ∑ t, Real.log (N / M t) := by
  have a := (JetTheory.unif_pair_iff.1 (unif_cell (unif_inst' (unif_sub u i)) h)).1
  rw [← H_congr (Y' := fun ω t => (Z ω (ρ t)).val / M t) a.1 (fun _ _ e => funext fun t => Fin.ext (congrFun e t)) (fun _ _ e => funext fun t => congrArg Fin.val (congrFun e t)), a.H]
  simp only [card_pi, Fintype.card_fin, Nat.cast_prod]
  have p := fun t => Nat.pos_of_dvd_of_pos (h t) (NeZero.pos N)
  rw [Real.log_prod fun t _ => Nat.cast_ne_zero.2 (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (h t)) (p t)).ne']
  exact Finset.sum_congr rfl fun t _ => by rw [Nat.cast_div (h t) (Nat.cast_ne_zero.2 (p t).ne')]
theorem indep_out (u : Unif Z) {ρ : τ → L} (i : Injective ρ) : Indep (fun ω t => Z ω (ρ t)) fun ω (x : Out ρ) => Z ω x :=
  indep_of_inj u (fun z t => z (ρ t)) (fun z (x : Out ρ) => z x) (fun _ _ a => ext_out (congrFun a)) (by
    simp only [card_pi, Finset.prod_const, Finset.card_univ, ZMod.card]; rw [card_out i, pow_add])
theorem mod_iff {M : ℕ} (h : M ∣ N) {z z' : ZMod N} : z.val % M = z'.val % M ↔ ∃ k : ZMod N, z' = z + M * k := by
  haveI : NeZero M := ⟨(Nat.pos_of_dvd_of_pos h (NeZero.pos N)).ne'⟩
  refine ⟨fun e => ⟨(z'.val / M : ℕ) - (z.val / M : ℕ), ?_⟩, fun ⟨k, e⟩ => by rw [← val_cast h, ← val_cast h, e, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]⟩
  have a := congrArg (Nat.cast : ℕ → ZMod N) (Nat.div_add_mod z.val M)
  have b := congrArg (Nat.cast : ℕ → ZMod N) (Nat.div_add_mod z'.val M)
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at a b
  rw [e] at a
  linear_combination a - b
theorem cancel {m M : ℕ} (h : m * M ∣ N) {z z' k : ZMod N} (e : m * z' = m * z + (m * M : ℕ) * k) : z.val % M = z'.val % M := by
  have p : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.2 fun o => NeZero.ne N (by simpa [o] using h)
  have : ((m * (z'.val - z.val - M * k.val) : ℤ) : ZMod N) = 0 := by push_cast at e ⊢; simp only [ZMod.natCast_zmod_val]; linear_combination e
  have d := ((Int.natCast_dvd_natCast.2 h).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this))
  rw [Nat.cast_mul, mul_dvd_mul_iff_left p] at d
  exact Nat.modEq_iff_dvd.2 (by simpa using dvd_add d (dvd_mul_right (M : ℤ) k.val))
theorem indep_down (u : Unif Z) {ρ : τ → L} (i : Injective ρ) {m M : ℕ} (h : N = m * M) (a a' : τ → Out ρ) :
    Indep (fun ω t => ((Z ω (a t) + m * Z ω (ρ t)).val / m, (Z ω (a' t) + Z ω (ρ t)).val / M)) fun ω (x : Out ρ) => Z ω x := by
  have h₁ : m ∣ N := ⟨_, h⟩
  have h₂ : M ∣ N := ⟨m, h.trans (mul_comm _ _)⟩
  have p₁ := Nat.pos_of_dvd_of_pos h₁ (NeZero.pos N)
  have p₂ := Nat.pos_of_dvd_of_pos h₂ (NeZero.pos N)
  refine (indep_of_inj u (fun z t => (hi h₁ (z (a t) + m * z (ρ t)), hi h₂ (z (a' t) + z (ρ t)))) (fun z (x : Out ρ) => z x)
    (fun z z' e o => ext_out (fun t => ?_) o) ?_).mono (fun _ _ e => funext fun t => congrArg (fun p => ((p.1 : ℕ), (p.2 : ℕ))) (congrFun e t)) (funOf_refl _)
  · have e := congrFun e t
    rw [show z (a t) = z' (a t) from congrFun o _, show z (a' t) = z' (a' t) from congrFun o _] at e
    have b := add_left_cancel (eq_of_hi_lo (congrArg (fun p => (p.1 : ℕ)) e) ((mod_iff h₁).2 ⟨z' (ρ t) - z (ρ t), by ring⟩))
    obtain ⟨k, q⟩ := (mod_iff h₂).1 (cancel h.symm.dvd (z := z (ρ t)) (z' := z' (ρ t)) (k := 0) (by rw [b]; simp))
    exact add_left_cancel (eq_of_hi_lo (congrArg (fun p => (p.2 : ℕ)) e) ((mod_iff h₂).2 ⟨k, by rw [q]; ring⟩))
  · have : N / m * (N / M) = N := by rw [h, Nat.mul_div_cancel_left _ p₁, Nat.mul_div_cancel _ p₂, mul_comm]
    simp only [card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, card_prod, Fintype.card_fin]; rw [card_out i, pow_add, this]
theorem indep_up (u : Unif Z) {ρ : τ × Bool → L} (i : Injective ρ) {m M : ℕ} (h : m * M ∣ N) (a : τ → Out ρ) :
    Indep (fun ω t => (Z ω (a t) + m * Z ω (ρ (t, true)) + Z ω (ρ (t, false))).val % (m * M))
      fun ω => (fun x : Out ρ => Z ω x, fun t => ((Z ω (ρ (t, true))).val / M, (Z ω (ρ (t, false))).val / m)) := by
  have h₁ : m ∣ N := (dvd_mul_right _ _).trans h
  have h₂ : M ∣ N := (dvd_mul_left _ _).trans h
  refine (indep_of_inj u (fun z t => lo h (z (a t) + m * z (ρ (t, true)) + z (ρ (t, false))))
    (fun z => (fun x : Out ρ => z x, fun t => (hi h₂ (z (ρ (t, true))), hi h₁ (z (ρ (t, false)))))) (fun z z' e o => ext_out ?_ (congrArg Prod.fst o :)) ?_).mono
    (fun _ _ e => funext fun t => congrArg Fin.val (congrFun e t)) fun _ _ e => Prod.ext (congrArg Prod.fst e :)
      (funext fun t => congrArg (fun p => ((p.1 : ℕ), (p.2 : ℕ))) (congrFun (congrArg Prod.snd e) t))
  · rintro ⟨t, b⟩
    obtain ⟨k, q⟩ := (mod_iff h).1 (congrArg Fin.val (congrFun e t))
    have o' := congrFun (congrArg Prod.snd o) t
    rw [show z (a t) = z' (a t) from congrFun (congrArg Prod.fst o) _] at q
    have f := eq_of_hi_lo (congrArg (fun p => (p.2 : ℕ)) o') ((mod_iff h₁).2 ⟨z (ρ (t, true)) - z' (ρ (t, true)) + M * k, by
      push_cast at q; linear_combination q⟩)
    cases b
    exacts [f, eq_of_hi_lo (congrArg (fun p => (p.1 : ℕ)) o') (cancel h (k := k) (by linear_combination q + f))]
  · have : m * M * (N / M * (N / m)) = N * N := by
      rw [show m * M * (N / M * (N / m)) = M * (N / M) * (m * (N / m)) by ring, Nat.mul_div_cancel' h₁, Nat.mul_div_cancel' h₂]
    simp only [card_pi, Finset.prod_const, ZMod.card, card_prod, Fintype.card_fin, Finset.card_univ]
    rw [card_out i, card_prod, card_bool, mul_left_comm, ← mul_pow, this]; ring
theorem indep_dig (u : Unif Z) {ρ : τ → L} (i : Injective ρ) {M : ℕ} (h : M ∣ N) : Indep (fun ω t => (Z ω (ρ t)).val % M) fun ω t => (Z ω (ρ t)).val / M :=
  (JetTheory.unif_pair_iff.1 (unif_cell (unif_inst' (unif_sub u i)) fun _ => h)).2.2.symm.mono
    (fun _ _ e => funext fun t => congrArg Fin.val (congrFun e t)) fun _ _ e => funext fun t => congrArg Fin.val (congrFun e t)

end TranscendenceDegreeOne.E.Ca
