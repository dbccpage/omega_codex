import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.MarkingLimit

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F]

def mk_hom {m : ℕ} (l : F → ZMod m) (h : IsLocallyConstantCharacter m ⊤ l) : F →* Multiplicative (ZMod m) :=
  MonoidHom.mk' (fun v => Multiplicative.ofAdd (l v)) fun v w =>
    congrArg Multiplicative.ofAdd (h.2 v (Subgroup.mem_top v) w (Subgroup.mem_top w))

theorem mk_hom_lc {m : ℕ} (l : F → ZMod m) (h : IsLocallyConstantCharacter m ⊤ l) : IsLocallyConstant (mk_hom l h) :=
  (show IsLocallyConstant (fun y : F => l ((⟨y, Subgroup.mem_top y⟩ : (⊤ : Subgroup F)) : F)) from
    h.1.comp_continuous (continuous_id.subtype_mk _)).comp Multiplicative.ofAdd

theorem isLocallyConstantCharacter_toAdd {m : ℕ} (χ : F →* Multiplicative (ZMod m)) (h : IsLocallyConstant χ) :
    IsLocallyConstantCharacter m ⊤ fun v => Multiplicative.toAdd (χ v) :=
  ⟨(h.comp_continuous continuous_subtype_val).comp Multiplicative.toAdd, fun u _ v _ => by
    beta_reduce; rw [map_mul, toAdd_mul]⟩

variable (p) in
def mk_Sur {n d : ℕ} (x : Fin n → F) (y : Fin d → F) : Prop :=
  ∀ (a : Fin n → Multiplicative (ZMod p)) (b : Fin d → Multiplicative (ZMod p)),
    ∃ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ ∧ (∀ c, χ (x c) = a c) ∧ ∀ j, χ (y j) = b j

theorem surjective_castSucc_elim0_of_values {n : ℕ} (x : Fin (n + 1) → F) (h : Vals p x) :
    mk_Sur p (fun c : Fin n => x c.castSucc) (Fin.elim0 : Fin 0 → F) := by
  intro a _
  let E : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  let a' : Fin n → ZMod (p ^ 1) := fun c => E.symm (Multiplicative.toAdd (a c))
  obtain ⟨l, hl, hx⟩ := (h 1 (Fin.snoc (α := fun _ => ZMod (p ^ 1)) a' (-∑ c, a' c))).2 (by
    rw [Fin.sum_univ_castSucc]
    simp)
  have hc : IsLocallyConstantCharacter p ⊤ fun v => E (l v) := ⟨hl.1.comp E, fun u hu v hv => by beta_reduce; rw [hl.2 u hu v hv, map_add]⟩
  refine ⟨mk_hom _ hc, mk_hom_lc _ hc, fun c => ?_, fun j => j.elim0⟩
  show Multiplicative.ofAdd (E (l (x c.castSucc))) = a c
  rw [hx, Fin.snoc_castSucc]
  simp [a']

theorem frattini_basis_cons {n d : ℕ} {x : Fin n → F} {y : Fin d → F} (h : mk_Sur p x y)
    (χ : F →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ) (h1 : ∀ c, χ (x c) = 1) (h2 : ∀ j, χ (y j) = 1)
    (w : F) (hw : χ w ≠ 1) : mk_Sur p x (Fin.cons w y : Fin (d + 1) → F) := by
  intro a b
  obtain ⟨ψ, hψ, h3, h4⟩ := h a (fun j => b j.succ)
  have hw' : Multiplicative.toAdd (χ w) ≠ 0 := hw
  let t : ZMod p := (Multiplicative.toAdd (b 0) - Multiplicative.toAdd (ψ w)) / Multiplicative.toAdd (χ w)
  refine ⟨ψ * χ ^ t.val, (show IsLocallyConstant fun v => ψ v * χ v ^ t.val from
    hψ.mul (hχ.comp fun u => u ^ t.val)), fun c => ?_, fun j => ?_⟩
  · show ψ (x c) * χ (x c) ^ t.val = a c
    rw [h1, one_pow, mul_one, h3]
  · refine Fin.cases ?_ (fun j => ?_) j
    · show ψ w * χ w ^ t.val = b 0
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hw']
      ring
    · show ψ (y j) * χ (y j) ^ t.val = b j.succ
      rw [h2, one_pow, mul_one, h4]

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem mk_comp {m n : ℕ} {e : Fin m → (⊤ : Subgroup F)} (he : FreeSys p ⊤ m e) (x : Fin n → F)
    (h0 : mk_Sur p x (Fin.elim0 : Fin 0 → F)) : ∃ (d : ℕ) (y : Fin d → F), n + d = m ∧ mk_Sur p x y ∧
      ∀ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ → (∀ c, χ (x c) = 1) → (∀ j, χ (y j) = 1) → χ = 1 := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨E⟩ := nonempty_locallyConstant_hom_equiv_of_freeSys he (Multiplicative (ZMod p)) (PuncturedLineInertia.ProPGroups.isPGroup_multiplicative_zmod₇ p)
  have : Finite {t : F →* Multiplicative (ZMod p) // IsLocallyConstant t} := Finite.of_equiv _ E.symm
  have hc : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)), Nat.card_zmod]
  have hX : Nat.card {t : F →* Multiplicative (ZMod p) // IsLocallyConstant t} = p ^ m := by
    rw [Nat.card_congr E, Nat.card_fun, hc, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hY : ∀ d : ℕ, Nat.card ((Fin n → Multiplicative (ZMod p)) × (Fin d → Multiplicative (ZMod p))) =
      p ^ (n + d) := fun d => by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, hc, pow_add]
    simp
  let R : ∀ {d : ℕ}, (Fin d → F) → {t : F →* Multiplicative (ZMod p) // IsLocallyConstant t} →
      (Fin n → Multiplicative (ZMod p)) × (Fin d → Multiplicative (ZMod p)) :=
    fun y t => (fun c => t.1 (x c), fun j => t.1 (y j))
  have hs : ∀ {d : ℕ} (y : Fin d → F), mk_Sur p x y → Function.Surjective (R y) := fun y h z => by
    obtain ⟨χ, h1, h2, h3⟩ := h z.1 z.2
    exact ⟨⟨χ, h1⟩, Prod.ext (funext h2) (funext h3)⟩
  have hle : ∀ {d : ℕ} (y : Fin d → F), mk_Sur p x y → n + d ≤ m := fun {d} y h => by
    have := Nat.card_le_card_of_surjective _ (hs y h)
    rw [hX, hY] at this
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 this
  let Q : ℕ → Prop := fun d => ∃ y : Fin d → F, mk_Sur p x y
  obtain ⟨y, hy⟩ : Q (Nat.findGreatest Q m) := Nat.findGreatest_spec (Nat.zero_le m) ⟨_, h0⟩
  have hG : ∀ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ → (∀ c, χ (x c) = 1) → (∀ j, χ (y j) = 1) →
      χ = 1 := fun χ h1 h2 h3 => MonoidHom.ext fun w => by
    by_contra hw
    have h4 := frattini_basis_cons hy χ h1 h2 h3 w hw
    have h5 := hle _ h4
    exact Nat.findGreatest_is_greatest (P := Q) (Nat.lt_succ_self _) (by omega) ⟨_, h4⟩
  refine ⟨_, y, le_antisymm (hle y hy) ?_, hy, hG⟩
  have hi : Function.Injective (R y) := fun t t' h => by
    have h1 := congrFun (congrArg Prod.fst h)
    have h2 := congrFun (congrArg Prod.snd h)
    have h3 := hG (t.1 * t'.1⁻¹) (show IsLocallyConstant fun v => t.1 v * (t'.1 v)⁻¹ from t.2.mul t'.2.inv)
      (fun c => mul_inv_eq_one.2 (h1 c)) (fun j => mul_inv_eq_one.2 (h2 j))
    exact Subtype.ext (mul_inv_eq_one.1 h3)
  have := Nat.card_le_card_of_injective _ hi
  rw [hX, hY] at this
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 this

end AbsoluteGrothendieck.CurveSurfaceGroup
