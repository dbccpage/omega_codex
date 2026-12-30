import Gln.AnabelianGeometry.CoveringTowers.Action.Independent
import Gln.AnabelianGeometry.CoveringTowers.Action.Invariant
import Gln.AnabelianGeometry.CoveringTowers.Action.Limit

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem exists_hom_apply_eq_one (h : Standing ρ X) {i : ℕ} (hi : i < k) (x : derived X.kernel i) :
    ∃ (φ : derived X.kernel i →ₜ* Multiplicative ℤ_[p]) (y : derived X.kernel i), φ x = 1 ∧ φ y ≠ 1 := by
  obtain ⟨f, hf⟩ := exists_surjection_derived h hi
  obtain ⟨c, j, hc, hj⟩ : ∃ (c : Fin 4 → ℤ_[p]) (j : Fin 4), c ⬝ᵥ (f x).toAdd = 0 ∧ c j ≠ 0 := by
    by_cases h0 : (f x).toAdd 0 = 0
    · exact ⟨Pi.single 0 1, 0, by simpa, by simp⟩
    · exact ⟨Pi.single 1 ((f x).toAdd 0) - Pi.single 0 ((f x).toAdd 1), 1, by simp [mul_comm], by simpa⟩
  obtain ⟨y, hy⟩ := hf (.ofAdd (Pi.single j 1))
  refine ⟨⟨.mk' (fun z => .ofAdd (c ⬝ᵥ (f z).toAdd)) (by simp),
    continuous_ofAdd.comp (continuous_const.dotProduct (continuous_toAdd.comp f.continuous))⟩, y, hc, ?_⟩
  change c ⬝ᵥ (f y).toAdd ≠ 0
  simpa [hy]

theorem exists_acts_freely (h : Standing ρ X) {i : ℕ} (hi : i < k - 1) (U : Cover X) {x : X.group}
    (hxU : x ∈ U.subgroup) (hx : x ∈ derived X.kernel i) :
    ∃ (W : Subgroup X.group) (y : Subgroup.normalizer (W : Set X.group)), IsClosed (W : Set X.group) ∧
      lastTerm X ≤ W ∧ W ≤ U.subgroup ∧ x ∈ W ∧ y.1 ∈ derived X.kernel i ∧
      ∀ n ≠ 0, ∀ v, Layer.act W (y ^ (n : ℕ)) v = v → v = 1 := by
  have hD := derived_le X.isClosed_kernel i
  obtain ⟨φ, y, hφx, hφy, hyU⟩ : ∃ (φ : derived X.kernel i →ₜ* Multiplicative ℤ_[p])
      (y : derived X.kernel i), φ ⟨x, hx⟩ = 1 ∧ φ y ≠ 1 ∧ y.1 ∈ U.subgroup := by
    obtain ⟨φ, y, hφx, hφy⟩ := exists_hom_apply_eq_one h (by omega) ⟨x, hx⟩
    obtain ⟨n, hn⟩ := IsProP.exists_pow_mem p U.isOpenIn.isOpen ⟨y, hD y.2⟩
    exact ⟨φ, y ^ p ^ n, hφx, by simp [hφy, NeZero.ne p], hn⟩
  obtain ⟨H, hH, hHX, hindex, hderived, hxH, hyH⟩ :=
    X.exists_relIndex_eq_zero h.genus h.depth (hD hx) (hD y.2)
  let W := U.subgroup ⊓ H ⊓ φ.toMonoidHom.ker.map (derived X.kernel i).subtype
  have hW : IsClosed (W : Set X.group) := (U.isClosed.inter hH).inter
    ((isClosed_derived X.isClosed_kernel i).isClosedMap_subtype_val _ (Profinite.isClosed_ker φ))
  have hnext : U.subgroup ⊓ derived X.kernel (i + 1) ≤ W := fun z hz =>
    ⟨⟨hz.1, hderived (derived_antitone X.isClosed_kernel i.succ_pos hz.2)⟩,
      ⟨z, derived_antitone X.isClosed_kernel i.le_succ hz.2⟩, Layer.apply_eq_one φ hz.2, rfl⟩
  have hlast : lastTerm X ≤ W := (le_inf U.derived_le (derived_antitone X.isClosed_kernel hi)).trans hnext
  have hconj (e) (he : e ∈ U.subgroup ⊓ derived X.kernel i) (z) (hz : z ∈ W) : e * z * e⁻¹ ∈ W :=
    (mul_mem_cancel_right (inv_mem hz)).1 (hnext ⟨derived_le U.isClosed 1
      (commutator_mem_derived he.1 hz.1.1), commutator_mem_derived he.2 (Subgroup.map_subtype_le _ hz.2)⟩)
  have hy : y.1 ∈ Subgroup.normalizer (W : Set X.group) := Subgroup.le_normalizer_iff.2 hconj ⟨hyU, y.2⟩
  refine ⟨W, ⟨y, hy⟩, hW, hlast, fun _ hz => hz.1.1, ⟨⟨hxU, hxH⟩, ⟨x, hx⟩, hφx, rfl⟩, y.2, fun n hn =>
    (Layer.mk_surjective W).forall.2 fun z hz => Layer.mk_eq_one_iff.2 ?_⟩
  refine X.mem_derived_of_commutator_mem h.genus hW hlast hH hHX hindex (fun _ hz => hz.1.2)
    (pow_mem hyH n) (pow_mem hy n) (fun m hm => ?_) z.2 (Layer.mk_eq_mk_iff.1 hz)
  have : φ ((y ^ n) ^ m) = 1 :=
    (Subgroup.mem_map_iff_mem (x := (y ^ n) ^ m) (Subgroup.subtype_injective _)).1 hm.2
  simpa [hφy, hn] using this

theorem existsUnique_of_covers {W : Subgroup X.group} (hW : IsClosed (W : Set X.group))
    (hlast : lastTerm X ≤ W) (hWX : W ≤ X.kernel) (a : ∀ U : Cover X, Iwasawa p (Layer U.subgroup))
    (ha : ∀ U U₀ : Cover X, W ≤ U.subgroup → U.subgroup ≤ U₀.subgroup →
      push p U.subgroup U₀.subgroup 1 (a U) = a U₀) :
    ∃! b, ∀ U : Cover X, W ≤ U.subgroup → push p W U.subgroup 1 b = a U := by
  let ι := {U : Cover X // W ≤ U.subgroup}
  have : Nonempty ι := ⟨.top X, hWX⟩
  have hd : Directed (· ≥ ·) fun U : ι => U.1.subgroup := fun U U' =>
    ⟨⟨U.1.inf U'.1, le_inf U.2 U'.2⟩, inf_le_left, inf_le_right⟩
  have hinf : ⨅ U : ι, U.1.subgroup = W := by
    refine le_antisymm (fun x hx => Profinite.mem_of_forall_mem_sup hW fun N => ?_) (le_iInf fun U => U.2)
    have hle : W ≤ (W ⊔ N.toSubgroup) ⊓ X.kernel := le_inf le_sup_left hWX
    exact (Subgroup.mem_iInf.1 hx
      ⟨⟨_, .of_isOpen (Subgroup.isOpen_mono le_sup_right N.isOpen) _, hlast.trans hle⟩, hle⟩).1
  obtain ⟨b, hb⟩ := exists_of_iInf (fun U : ι => U.1.isClosed) hd hinf (fun U => a U.1)
    fun U U₀ => ha U.1 U₀.1 U.2
  exact ⟨b, fun U hU => hb ⟨U, hU⟩, fun b' hb' =>
    ext_of_iInf (fun U : ι => U.1.isClosed) hd hinf fun U => (hb' U.1 U.2).trans (hb U).symm⟩

theorem character_eq_one (h : Standing ρ X) (w : ∀ U : Cover X, X.group → Iwasawa p (Layer U.subgroup))
    (hmass : ∀ U : Cover X, ∀ x ∈ U.subgroup, Iwasawa.augmentation p _ (w U x) = 1)
    (hmul : ∀ U : Cover X, ∀ x ∈ U.subgroup, ∀ y ∈ U.subgroup, w U (x * y) = w U x * w U y)
    (hpush : ∀ (U U₀ : Cover X) (e : X.group), Carries e U.subgroup U₀.subgroup → ∀ x ∈ U.subgroup,
      push p U.subgroup U₀.subgroup e (w U x) = w U₀ (e * x * e⁻¹))
    (hlast : ∀ U : Cover X, ∀ x ∈ lastTerm X, w U x = 1) (U : Cover X) : ∀ x ∈ U.subgroup, w U x = 1 := by
  suffices ∀ i ≤ k - 1, ∀ U : Cover X, ∀ x ∈ U.subgroup, x ∈ derived X.kernel i → w U x = 1 from
    fun x hx => this 0 (Nat.zero_le _) U x hx (U.le_kernel hx)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact fun U x _ => hlast U x
  | of_succ i hi ih =>
    intro U x hxU hx
    obtain ⟨W, y, hW, hVW, hWU, hxW, hy, hfree⟩ := exists_acts_freely h hi U hxU hx
    have := Profinite.compactSpace_of_isClosed hW
    obtain ⟨a, ha, huniq⟩ := existsUnique_of_covers hW hVW (hWU.trans U.le_kernel) (w · x)
      fun U U₀ hU hle => by simpa using hpush U U₀ 1 (.of_le hle) x (hU hxW)
    have hyW : Carries y.1 W W := .of_normalizer y.2
    have hinv : push p W W y a = a := huniq _ fun U₀ hU₀ => by
      have hmem {z} : z ∈ (U₀.conj y.1⁻¹).subgroup ↔ y.1 * z * y.1⁻¹ ∈ U₀.subgroup := by
        rw [Cover.mem_conj, inv_inv]
      have hle : W ≤ (U₀.conj y.1⁻¹).subgroup := fun z hz => hmem.2 (hU₀ (hyW z hz))
      have hcarries : Carries y.1 (U₀.conj y.1⁻¹).subgroup U₀.subgroup := fun _ => hmem.1
      have hcomm : y.1 * x * y.1⁻¹ * x⁻¹ ∈ U₀.subgroup := hU₀ (mul_mem (hyW x hxW) (inv_mem hxW))
      calc push p W U₀.subgroup 1 (push p W W y a)
        _ = w U₀ (y.1 * x * y.1⁻¹) := by
          rw [← hpush _ _ _ hcarries x (hle hxW), ← ha _ hle, push_push (.of_le hU₀) hyW,
            push_push hcarries (.of_le hle), one_mul, mul_one]
        _ = w U₀ x := by
          simpa [ih U₀ _ hcomm (commutator_mem_derived hy hx)] using hmul U₀ _ hcomm x (hU₀ hxW)
    have hone := hmass U x hxU
    rw [← ha U hWU, augmentation_push] at hone
    rw [← ha U hWU, eq_algebraMap_of_invariant (derived_le X.isClosed_kernel i hy)
      (fun n => hfree _ (NeZero.ne _)) hinv, hone, map_one, map_one]

end MainClauses.AnabelianReciprocity.Tower.Action
