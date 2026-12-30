import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Profinite

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  (U : Subgroup E) {N : Subgroup E} [N.Normal]

theorem derived_sup_normal_le (hN : IsClosed (N : Set E)) (n : ℕ) :
    derived (U ⊔ N) n ≤ derived U n ⊔ N := by
  refine (Subgroup.map_le_map_iff.1 ?_).trans (sup_le_sup_left (ker_quotientMap N).le _)
  rw [map_derived, map_derived, Subgroup.map_sup, N.map_eq_bot_iff.2 (ker_quotientMap N).ge, sup_bot_eq]

theorem proPFrattini_sup_normal_le (hN : IsClosed (N : Set E)) (p : ℕ) :
    proPFrattini p (U ⊔ N) ≤ proPFrattini p U ⊔ N := by
  refine (Subgroup.map_le_map_iff.1 ?_).trans (sup_le_sup_left (ker_quotientMap N).le _)
  rw [map_proPFrattini, map_proPFrattini, Subgroup.map_sup, N.map_eq_bot_iff.2 (ker_quotientMap N).ge,
    sup_bot_eq]

end Profinite

open Tower.Profinite

variable {p g j k : ℕ} {G : ProfiniteGrp.{0}} {X : Level p g k G} {Y : Level p g j G}

namespace Cover

@[ext]
theorem ext {U U' : Cover X} (h : U.subgroup = U'.subgroup) : U = U' := by
  cases U
  cases U'
  congr

variable (U : Cover X)

theorem le_kernel : U.subgroup ≤ X.kernel := U.isOpenIn.le

theorem isClosed : IsClosed (U.subgroup : Set X.group) := U.isOpenIn.isClosed X.isClosed_kernel

instance compactSpace : CompactSpace U.subgroup := compactSpace_of_isClosed U.isClosed

instance isProP : IsProP p U.subgroup := .of_le p U.le_kernel

instance isTopologicallyFG : IsTopologicallyFG U.subgroup :=
  U.isOpenIn.isTopologicallyFG X.isClosed_kernel

theorem isOpenIn_of_le {U U₀ : Cover X} (h : U.subgroup ≤ U₀.subgroup) :
    IsOpenIn U.subgroup U₀.subgroup :=
  U.isOpenIn.of_le h U₀.le_kernel

theorem relIndex_ne_zero : U.subgroup.relIndex X.kernel ≠ 0 :=
  U.isOpenIn.relIndex_ne_zero X.isClosed_kernel

theorem isOpen_normalizer : IsOpen (U.normalizer : Set X.group) := U.isOpenIn.isOpen_normalizer

instance compactSpace_normalizer : CompactSpace U.normalizer :=
  compactSpace_of_isClosed (Subgroup.isClosed_of_isOpen _ U.isOpen_normalizer)

theorem mem_normalizer [U.subgroup.Normal] (e : X.group) : e ∈ U.normalizer :=
  U.subgroup.normalizer_eq_top.ge trivial

variable (X) in
@[reducible]
def top : Cover X := ⟨X.kernel, .refl _, Tower.derived_le X.isClosed_kernel _⟩

theorem eq_top (hk : k ≤ 1) : U = top X :=
  ext (U.le_kernel.antisymm
    ((derived_antitone X.isClosed_kernel (by omega : k - 1 ≤ 0)).trans U.derived_le))

@[simps]
def ofLE (W : Subgroup X.group) (h : U.subgroup ≤ W) (hW : W ≤ X.kernel) : Cover X :=
  ⟨W, U.isOpenIn.mono h hW, U.derived_le.trans h⟩

@[simps]
def inf (U' : Cover X) : Cover X :=
  ⟨U.subgroup ⊓ U'.subgroup, U.isOpenIn.inf U'.isOpenIn, le_inf U.derived_le U'.derived_le⟩

@[simps]
def core : Cover X :=
  ⟨U.subgroup.normalCore, U.isOpenIn.normalCore, Subgroup.normal_le_normalCore.2 U.derived_le⟩

instance core_normal : U.core.subgroup.Normal := U.subgroup.normalCore_normal

theorem core_le : U.core.subgroup ≤ U.subgroup := U.subgroup.normalCore_le

theorem core_le_map_conj (e : X.group) : U.core.subgroup ≤ U.subgroup.map (MulAut.conj e).toMonoidHom :=
  fun x hx => Subgroup.mem_map_equiv.2 (U.core_le (U.core_normal.conj_mem' x hx e))

def conj (e : X.group) : Cover X where
  subgroup := U.subgroup.map (MulAut.conj e).toMonoidHom
  isOpenIn := U.core.isOpenIn.mono (U.core_le_map_conj e) <| Subgroup.map_le_iff_le_comap.2
    fun x hx => Subgroup.Normal.conj_mem (H := X.kernel) inferInstance x (U.le_kernel hx) e
  derived_le := U.core.derived_le.trans (U.core_le_map_conj e)

theorem mem_conj {e x : X.group} : x ∈ (U.conj e).subgroup ↔ e⁻¹ * x * e ∈ U.subgroup :=
  Subgroup.mem_map_equiv

theorem conj_mem_conj (e : X.group) : ∀ x ∈ U.subgroup, e * x * e⁻¹ ∈ (U.conj e).subgroup :=
  fun x hx => ⟨x, hx, rfl⟩

theorem relIndex_conj (e : X.group) :
    (U.conj e).subgroup.relIndex X.kernel = U.subgroup.relIndex X.kernel := by
  rw [← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj e).toMonoidHom) U.subgroup X.kernel
    (MulAut.conj e).injective]
  exact congrArg _ (Subgroup.Normal.conj_smul_eq_self e X.kernel).symm

theorem derived_kernel_le_comap (f : Y.Surjection X) :
    derived Y.kernel (k - 1) ≤ U.subgroup.comap f.hom.toMonoidHom :=
  Subgroup.map_le_iff_le_comap.1 ((f.map_derived_kernel _).le.trans U.derived_le)

@[simps]
def comap (f : Y.Surjection X) (h : k ≤ j) : Cover Y :=
  ⟨U.subgroup.comap f.hom.toMonoidHom, f.isOpenIn_comap U.isOpenIn,
    (derived_antitone Y.isClosed_kernel (Nat.sub_le_sub_right h 1)).trans (U.derived_kernel_le_comap f)⟩

variable [Fact p.Prime]

theorem exists_relIndex_eq (U₀ : Cover X) : ∃ n, U.subgroup.relIndex U₀.subgroup = p ^ n := by
  rw [← Subgroup.inf_relIndex_right]
  exact (isOpenIn_of_le (U := U.inf U₀) inf_le_right).exists_relIndex_eq p U₀.isClosed

theorem le_normalizer_of_relIndex_eq {U U₀ : Cover X} (h : U.subgroup ≤ U₀.subgroup)
    (hp : U.subgroup.relIndex U₀.subgroup = p) : U₀.subgroup ≤ U.normalizer :=
  (isOpenIn_of_le h).le_normalizer_of_relIndex_eq p U₀.isClosed hp

theorem derived_le_of_relIndex_eq {U U₀ : Cover X} (h : U.subgroup ≤ U₀.subgroup)
    (hp : U.subgroup.relIndex U₀.subgroup = p) : derived U₀.subgroup 1 ≤ U.subgroup :=
  (derived_one_le_proPFrattini _).trans
    ((isOpenIn_of_le h).proPFrattini_le_of_relIndex_eq p U₀.isClosed hp)

theorem exists_relIndex_eq_prime {U U₀ : Cover X} (h : U.subgroup < U₀.subgroup) :
    ∃ U₁ : Cover X, U.subgroup ≤ U₁.subgroup ∧ U₁.subgroup ≤ U₀.subgroup ∧
      U.subgroup.relIndex U₁.subgroup = p :=
  have ⟨W, hW⟩ := (isOpenIn_of_le h.le).exists_relIndex_eq_prime p U₀.isClosed h.ne
  ⟨U.ofLE W hW.1 (hW.2.1.trans U₀.le_kernel), hW⟩

theorem induction_le (U₀ : Cover X) {P : ∀ U : Cover X, U.subgroup ≤ U₀.subgroup → Prop}
    (base : P U₀ le_rfl)
    (step : ∀ (U U₁ : Cover X) (h : U.subgroup ≤ U₁.subgroup) (h₁ : U₁.subgroup ≤ U₀.subgroup),
      U.subgroup.relIndex U₁.subgroup = p → P U₁ h₁ → P U (h.trans h₁))
    (U : Cover X) (h : U.subgroup ≤ U₀.subgroup) : P U h := by
  induction hn : U.subgroup.relIndex X.kernel using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    obtain he | hlt := h.eq_or_lt
    · obtain rfl := ext he
      exact base
    obtain ⟨U₁, h₁, h₂, hp⟩ := exists_relIndex_eq_prime hlt
    refine step U U₁ h₁ h₂ hp (ih _ ?_ U₁ h₂ rfl)
    rw [← hn, ← Subgroup.relIndex_mul_relIndex _ _ _ h₁ U₁.le_kernel, hp]
    exact lt_mul_left U₁.relIndex_ne_zero.bot_lt (Fact.out : p.Prime).one_lt

@[elab_as_elim]
theorem induction {P : Cover X → Prop} (base : P (top X))
    (step : ∀ U U₀ : Cover X, U.subgroup ≤ U₀.subgroup → U.subgroup.relIndex U₀.subgroup = p →
      P U₀ → P U) (U : Cover X) : P U :=
  induction_le (top X) (P := fun U _ => P U) base (fun U U₀ h _ => step U U₀ h) U U.le_kernel

variable (X) in
def frattini (n : ℕ) : Cover X where
  subgroup := (proPFrattini p)^[n] X.kernel ⊔ derived X.kernel (k - 1)
  isOpenIn :=
    have h := isOpenIn_iterate_proPFrattini p X.isClosed_kernel n
    h.mono le_sup_left (sup_le h.le (top X).derived_le)
  derived_le := le_sup_right

instance frattini_normal (n : ℕ) : (frattini X n).subgroup.Normal := Subgroup.sup_normal _ _

theorem frattini_zero : frattini X 0 = top X := ext (sup_eq_left.2 (top X).derived_le)

theorem frattini_antitone {m n : ℕ} (h : m ≤ n) : (frattini X n).subgroup ≤ (frattini X m).subgroup :=
  sup_le_sup_right (iterate_proPFrattini_antitone X.isClosed_kernel h) _

theorem proPFrattini_frattini_le (n : ℕ) :
    proPFrattini p (frattini X n).subgroup ≤ (frattini X (n + 1)).subgroup :=
  (proPFrattini_sup_normal_le _ (isClosed_derived X.isClosed_kernel _) p).trans
    (sup_le_sup_right (Function.iterate_succ_apply' ..).ge _)

theorem derived_frattini_le (n : ℕ) :
    derived (frattini X n).subgroup 1 ≤ (frattini X (n + 1)).subgroup :=
  (derived_one_le_proPFrattini _).trans (proPFrattini_frattini_le n)

theorem pow_mem_frattini_succ {n : ℕ} {x : X.group} (hx : x ∈ (frattini X n).subgroup) :
    x ^ p ∈ (frattini X (n + 1)).subgroup :=
  proPFrattini_frattini_le n (pow_mem_proPFrattini hx)

theorem exists_frattini_le_sup {N : Subgroup X.group} (h : IsOpenIn N X.kernel) :
    ∃ n, (frattini X n).subgroup ≤ N ⊔ derived X.kernel (k - 1) :=
  (h.exists_iterate_proPFrattini_le p X.isClosed_kernel).imp fun _ hn => sup_le_sup_right hn _

theorem exists_frattini_le : ∃ n, (frattini X n).subgroup ≤ U.subgroup :=
  sup_eq_left.2 U.derived_le ▸ exists_frattini_le_sup U.isOpenIn

theorem iInf_frattini : ⨅ n, (frattini X n).subgroup = derived X.kernel (k - 1) := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun n => (frattini X n).derived_le)
  refine mem_of_forall_mem_sup (isClosed_derived X.isClosed_kernel _) fun N => ?_
  obtain ⟨n, hn⟩ := exists_frattini_le_sup (.of_isOpen (V := N.toSubgroup) N.isOpen X.kernel)
  rw [sup_comm]
  exact hn.trans (sup_le_sup_right inf_le_left _) (Subgroup.mem_iInf.1 hx n)

theorem exists_derived_comap_frattini_subset (f : Y.Surjection X) {m : ℕ} (hm : j ≤ k - 1 + m)
    {s : Set Y.group} (hs : s ∈ nhds 1) :
    ∃ n, (derived ((frattini X n).subgroup.comap f.hom.toMonoidHom) m : Set Y.group) ⊆ s := by
  obtain ⟨N, hN⟩ := exists_openNormal_subset hs
  obtain ⟨n, hn⟩ :=
    exists_frattini_le_sup (f.isOpenIn_map (.of_isOpen (V := N.toSubgroup) N.isOpen Y.kernel))
  have h : (frattini X n).subgroup.comap f.hom.toMonoidHom ≤ derived Y.kernel (k - 1) ⊔ N.toSubgroup := by
    refine (Subgroup.comap_mono hn).trans ?_
    rw [← f.map_derived_kernel, ← Subgroup.map_sup,
      Subgroup.comap_map_eq_self ((f.ker_le_derived (k.sub_le 1)).trans le_sup_right), sup_comm]
    exact sup_le_sup_left inf_le_left _
  have h' := (derived_mono h m).trans (derived_sup_normal_le _ N.isClosed m)
  rw [derived_derived, le_bot_iff.1 ((derived_antitone Y.isClosed_kernel hm).trans
    Y.derived_kernel_eq_bot.le), bot_sup_eq] at h'
  exact ⟨n, fun x hx => hN (h' hx)⟩

theorem exists_derived_frattini_subset {s : Set X.group} (hs : s ∈ nhds 1) :
    ∃ n, (derived (frattini X n).subgroup 1 : Set X.group) ⊆ s :=
  exists_derived_comap_frattini_subset (X := X) ⟨.id _, Function.surjective_id, fun _ => rfl⟩
    (by omega) hs

end Cover

namespace Extension.Surjection

variable (f : Y.Surjection X) (hk : 1 ≤ k) (U : Cover X)

include hk in
theorem ker_le_derived_comap :
    f.hom.toMonoidHom.ker ≤ derived (U.subgroup.comap f.hom.toMonoidHom) 1 := by
  refine le_trans ?_ (derived_mono (U.derived_kernel_le_comap f) 1)
  rw [derived_derived, Nat.sub_add_cancel hk, f.ker_eq_derived]

include hk in
theorem comap_derived_one :
    (derived U.subgroup 1).comap f.hom.toMonoidHom = derived (U.subgroup.comap f.hom.toMonoidHom) 1 :=
  (comap_derived f.hom (fun x _ => f.surjective x) 1).trans (sup_eq_left.2 (f.ker_le_derived_comap hk U))

theorem mem_normalizer_comap {y : Y.group} :
    y ∈ Subgroup.normalizer (U.subgroup.comap f.hom.toMonoidHom : Set Y.group) ↔
      f.hom y ∈ U.normalizer :=
  SetLike.ext_iff.1
    (U.subgroup.comap_normalizer_eq_of_surjective (f := f.hom.toMonoidHom) f.surjective).symm y

end Extension.Surjection

namespace Lift

variable (L : Lift X)

theorem exists_derived_frattini_subset [Fact p.Prime] (hk : 1 ≤ k) {s : Set L.level.group}
    (hs : s ∈ nhds 1) :
    ∃ n, (derived ((Cover.frattini X n).subgroup.comap L.down.hom.toMonoidHom) 2 :
      Set L.level.group) ⊆ s :=
  Cover.exists_derived_comap_frattini_subset L.down (by omega) hs

end Lift

end MainClauses.AnabelianReciprocity.Tower
