import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Levels
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ComparisonSide
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}
  {X : Forms B W L A} {X₁ : Forms B W L₁ A₁} (j : A₁ →+* A) [IsLocalHom j]

namespace FamilyComparison
open scoped Pointwise
variable {π π₁ : ℕ → Form} {S₀ S₁ : Set (Place p)} {C C₁ : Coef p} {t : Bool} {per : ℤ → ℂ_[p]} {v v' : Ultra ℂ_[p]}

theorem prod_lValue_eq_of_baseChange (l : IsLim B W L π S₀ C) (l₁ : IsLim B W L₁ π₁ S₁ C₁) (cr : IsCrit B W t ν) (le : L₁ ≤ L) (bc : ∀ᶠ m in NatHyperfilter, (π m).IsBC (π₁ m))
    {I : Type} [Fintype I] {μ : I → Ch L} (inj : Function.Injective μ) (card : Fintype.card I = L₁.toSubgroup.relIndex L)
    (fin : ∀ i, IsOfFinOrder (μ i)) (hμ : ∀ i, Ch.res (μ i) le = 1 ∧ Z.UnrOut S (μ i)) {w : I → Ultra ℂ_[p]}
    (a : ∀ i, HasL B π per S (ν * μ i) (w i)) (b : HasL B π₁ per S (Ch.res ν le) v) : ∏ i, w i = v := by
  obtain ⟨χ, k, hχ, cr⟩ := cr
  choose α hα using fun i => exists_isLift B (fin i)
  have lv : IsLevel L.toSubgroup S := Fact.out
  obtain ⟨S', hS⟩ := l.field.exists_setSeq lv.1
  have a' (i) := a i _ _ _ (by rw [mul_comm]; exact (hα i).mul hχ : IsLift B _ (α i * χ) (0 + k)) hS
  refine ((HasLim.prod _ fun i _ => a' i).congr ?_).unique (b _ _ _ (hχ.res le) hS)
  have ne (i i') (n : i ≠ i') : ∀ᶠ m in NatHyperfilter, ∃ g ∈ (π m).G, α i m g ≠ α i' m g := by
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 (inj.ne n)
    obtain ⟨s, hs⟩ := L₁.exists_ofSeq g
    have ms : ofSeq p s ∈ L.toSubgroup := by simpa using L.toSubgroup.mul_mem g.2 (le hs)
    have e (i) : μ i g = μ i ⟨_, ms⟩ := by rw [← inv_mul_eq_one, ← map_inv, ← map_mul]; exact DFunLike.congr_fun (hμ i).1 ⟨_, hs⟩
    filter_upwards [(l.field s).1 ms, (hα i).eventually_eq (fin i) s ms, (hα i').eventually_eq (fin i') s ms] with m a b c
    exact ⟨_, a, by rw [b, c, ← e, ← e]; exact mt Units.ext hg⟩
  have one (i) : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π₁ m).G, α i m g = 1 := Z.los_eventually_forall fun s hs =>
    ((hα i).eventually_eq (fin i) s (le ((l₁.field s).2 hs))).mono fun m e =>
      e.trans (congrArg Units.val (DFunLike.congr_fun (hμ i).1 ⟨_, (l₁.field s).2 hs⟩))
  filter_upwards [l.basic, hχ.alg _ l.field, isLev_seq lv l.field hS, bc, l.field.relIndex l₁.field,
    eventually_all.2 fun i => ((hα i).isChar l.field hS lv.2 (hμ i).2).and (one i),
    eventually_all.2 fun i => eventually_all.2 fun i' => eventually_all.2 (ne i i')] with m ba al lv bc ix ch ne
  exact (normalizedLValue_twist_eq_prod ba al cr lv bc (α · m) (card.trans ix.symm) ch ne).symm

theorem lValue_eq_of_conj [Fact (IsLevel L₁.toSubgroup T)] (l₁ : IsLim B W L₁ π₁ S₁ C₁) (cr : IsCrit B W t ν) {a : 𝔾 p}
    (hL : ∀ g, a * g * a⁻¹ ∈ L.toSubgroup ↔ g ∈ L₁.toSubgroup) (hS : ∀ w, a • w ∈ S ↔ w ∈ T) {a' : ℕ → GQ} (e : a⁻¹ * ofSeq p a' ∈ L₁)
    (ty : ∀ g, g * (toAbsoluteGalois p a)⁻¹ ∈ type B t ↔ g ∈ type B t) (r : ∀ᶠ m in NatHyperfilter, (π₁ m).IsConj (a' m) (π m))
    (b : HasL B π per S ν v) (b₁ : HasL B π₁ per T (Ch.conj ν a fun g => (hL g).2) v') : v = v' := by
  obtain ⟨χ, k, hχ, cr⟩ := cr
  have hχ₁ := hχ.conj a (fun g => (hL g).2) a' e
  have lv : IsLevel L₁.toSubgroup T := Fact.out
  obtain ⟨T', hT⟩ := l₁.field.exists_setSeq lv.1
  have hS' : IsSetSeq S fun m => a' m • T' m := fun v => by
    simp only [Set.mem_smul_set_iff_inv_smul_mem]
    rw [← hT, ← lv.stable.smul_mem_iff e, ← hS, smul_smul, mul_inv_cancel_left, Place.ofSeq_smul]; simp
  refine ((b _ _ _ hχ hS').congr ?_).unique (b₁ _ _ _ hχ₁ hT)
  filter_upwards [l₁.basic, hχ₁.alg _ l₁.field, isLev_seq lv l₁.field hT, r] with m ba al lv r
  exact normalizedLValue_conj (t := t) ba al ⟨fun g m => cr.1 _ ((ty g).2 m), fun g m => cr.2 _ (mt (ty g).1 m)⟩ lv r fun _ _ => rfl

theorem lValue_eq_of_induced {W₁} (l : IsLim B W L π S₀ C) (hπ : IsLim B W₁ L₁ π₁ S₁ C₁) (cr : IsCrit B W t ν) (le : L₁ ≤ L) {ξ : Ch L₁} {ξ' κ}
    (hξ : IsLift B ξ ξ' κ) (r : ∀ᶠ m in NatHyperfilter, (π m).IsInd (twist B (π₁ m) (ξ' m)))
    (b₁ : HasL B π₁ per S (ξ * Ch.res ν le) v) (b : HasL B π per S ν v') : v = v' := by
  obtain ⟨χ, k, hχ, cr⟩ := cr
  have lv : IsLevel L.toSubgroup S := Fact.out
  obtain ⟨S', hS⟩ := l.field.exists_setSeq lv.1
  refine ((b₁ _ _ _ (hξ.mul (hχ.res le)) hS).congr ?_).unique (b _ _ _ hχ hS)
  filter_upwards [l.basic, hχ.alg _ l.field, isLev_seq lv l.field hS, l.field.le hπ.field le, hξ.alg _ hπ.field, r] with m ba al lv le al₁ r
  exact normalizedLValue_ind ba al cr lv le al₁ r

end FamilyComparison

variable [Fact (IsLevel L.toSubgroup T)] (hST : S ⊆ T)
include hST

theorem Values.IsNormalisedByLocalModel.artin_two (hV : V.IsNormalisedByLocalModel) [Fact (IsLevel L₁.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup T)] (le : L₁ ≤ L)
    (bc : X.Rel X₁ j fun _ => Form.IsBC) {I : Type} [Fintype I] {μ : I → Ch L} (inj : Function.Injective μ)
    (card : Fintype.card I = L₁.toSubgroup.relIndex L) (hμ : ∀ i, Ch.res (μ i) le = 1 ∧ Z.UnrOut S (μ i))
    {Θ : I → Bool → (edge B L S).𝔸 A} {Θ₁} (h : ∀ i, V.IsΘ X (ν * μ i) S (Θ i)) (h₁ : V.IsΘ X₁ (Ch.res ν le) S Θ₁)
    {F : I → Bool → (edge B L T).𝔸 A} {F₁} (k : ∀ i, V.IsΘ X (ν * μ i) T (F i)) (k₁ : V.IsΘ X₁ (Ch.res ν le) T F₁)
    (prim : (∀ i t, (F i t).Primitive) ∨ ∀ t, (down B le (subset_refl T) j (F₁ t)).Primitive) :
    Sim _ (fun t => ∏ i, Θ i t) (fun t => down B le (subset_refl S) j (Θ₁ t)) ∧ ∀ t, ∃ u, (∏ i, F i t) * u = down B le (subset_refl T) j (F₁ t) ∧
      (∏ i, Θ i t) * down B le_rfl hST (.id A) u = down B le (subset_refl S) j (Θ₁ t) := by
  have := L₁.toSubgroup.quotient_finite_of_isOpen L₁.isOpen
  have := L₁.toSubgroup.finiteIndex_of_finite_quotient
  have : Nonempty I := Fintype.card_pos_iff.1 (card ▸ Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := L₁.toSubgroup.subgroupOf L)))
  have fin (i) : IsOfFinOrder (μ i) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, L₁.toSubgroup.index.factorial_pos, ContinuousMonoidHom.ext fun g => by
    rw [ContinuousMonoidHom.pow_apply, ← map_pow]
    exact DFunLike.congr_fun (hμ i).1 ⟨_, Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.index_ne_zero_of_finite g.1 fun _ => Nat.dvd_factorial⟩⟩
  have fν : IsOfFinOrder ν := this.elim fun i => by simpa using (h i).fix.fin.mul (fin i).inv
  refine FamilyComparison.two V hST (prim.imp_left fun h t => Finset.prod_induction _ Bdry.Primitive (fun _ _ a b => (edge B L T).primitive_mul.2 ⟨a, b⟩)
    ((edge B L T).primitive_of_isUnit isUnit_one) fun i _ => h i t) (Dense.mono bc fun x ⟨hx, hx₁, bc⟩ => ?_)
  obtain ⟨_, -, l₁⟩ := X₁.lim _ hx₁
  obtain ⟨y, rfl, l⟩ := X.lim _ hx
  have s {U} [Fact (IsLevel L.toSubgroup U)] [Fact (IsLevel L₁.toSubgroup U)] (sub : S ⊆ U) {Θ : I → _} {Θ₁}
      (h : ∀ i, V.IsΘ X (ν * μ i) U (Θ i)) (h₁ : V.IsΘ X₁ (Ch.res ν le) U Θ₁) :=
    FamilyComparison.same (.prod fun i => FamilyComparison.side hV (h i) hx) ((FamilyComparison.side hV h₁ hx₁).down j y le) fun _ _ χ _ _ cr ⟨w, a, e⟩ b => e.trans
      (FamilyComparison.prod_lValue_eq_of_baseChange l l₁ (FamilyComparison.crit_fin cr fν) le bc inj card fin (fun i => ⟨(hμ i).1, fun w n => (hμ i).2 w fun m => n (sub m)⟩)
        (fun i => by rw [mul_right_comm]; exact a i) b)
  exact ⟨_, _, s subset_rfl h h₁, s hST k k₁⟩

theorem Values.IsNormalisedByLocalModel.artin (hV : V.IsNormalisedByLocalModel) [Fact (IsLevel L₁.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup T)] (le : L₁ ≤ L)
    (bc : X.Rel X₁ j fun _ => Form.IsBC) {I : Type} [Fintype I] {μ : I → Ch L} (inj : Function.Injective μ)
    (card : Fintype.card I = L₁.toSubgroup.relIndex L) (hμ : ∀ i, Ch.res (μ i) le = 1 ∧ Z.UnrOut S (μ i))
    {Θ : I → Bool → (edge B L S).𝔸 A} {Θ₁} (h : ∀ i, V.IsΘ X (ν * μ i) S (Θ i)) (h₁ : V.IsΘ X₁ (Ch.res ν le) S Θ₁)
    {F : I → Bool → (edge B L T).𝔸 A} {F₁} (k : ∀ i, V.IsΘ X (ν * μ i) T (F i)) (k₁ : V.IsΘ X₁ (Ch.res ν le) T F₁)
    (prim : (∀ i t, (F i t).Primitive) ∨ ∀ t, (down B le (subset_refl T) j (F₁ t)).Primitive) :
    Sim _ (fun t => ∏ i, Θ i t) fun t => down B le (subset_refl S) j (Θ₁ t) := (hV.artin_two j hST le bc inj card hμ h h₁ k k₁ prim).1

theorem Values.IsNormalisedByLocalModel.conj (hV : V.IsNormalisedByLocalModel) {S₁ T₁ : Set (Place p)} [Fact (IsLevel L₁.toSubgroup S₁)] [Fact (IsLevel L₁.toSubgroup T₁)]
    {a : 𝔾 p} (hE : a ∈ B.LimitFieldOfE) (h₀ : a ∈ B.E₀) (hL : ∀ g, a * g * a⁻¹ ∈ L.toSubgroup ↔ g ∈ L₁.toSubgroup)
    (hS : ∀ w, a • w ∈ S ↔ w ∈ S₁) (hT : ∀ w, a • w ∈ T ↔ w ∈ T₁) {a' : ℕ → GQ} (e : a⁻¹ * ofSeq p a' ∈ L₁)
    (r : X.Rel X₁ j fun m π π₁ => π₁.IsConj (a' m) π) {Θ Θ₁} (h : V.IsΘ X ν S Θ) (h₁ : V.IsΘ X₁ (Ch.conj ν a fun g => (hL g).2) S₁ Θ₁)
    {F F₁} (k : V.IsΘ X ν T F) (k₁ : V.IsΘ X₁ (Ch.conj ν a fun g => (hL g).2) T₁ F₁) (prim : ∀ t, (F t).Primitive) :
    Sim _ Θ fun t => Edge.map (isHom_conj B a (fun g => (hL g).2) fun w => (hS w).1) j (Θ₁ t) := by
  have ty (t g) : g * (toAbsoluteGalois p a)⁻¹ ∈ type B t ↔ g ∈ type B t := by
    have : ofAbsGaloisRat p (toAbsoluteGalois p a) ∈ B.E₀ := by simpa [B.mem_E₀] using h₀
    cases t <;> simp [type, Base.side, mul_mem_cancel_right (inv_mem this)]
  have kp : FamilyComparison.Keeps B W W fun χ : Ch L => Ch.conj χ a fun g => (hL g).2 := .of 0 _ ty (by simp)
    (fun g => ⟨1, ⟨_, (hL g).2 g.2⟩, fun _ => (one_mul _).symm⟩) fun _ _ _ l => by rw [zero_add]; exact ⟨_, l.conj a _ a' e⟩
  refine (FamilyComparison.two V hST (F' := fun t => Edge.map (isHom_conj B a (fun g => (hL g).2) fun w => (hT w).1) j (F₁ t)) (.inl prim)
    (Dense.mono r fun x ⟨hx, hx₁, r⟩ => ?_)).1
  obtain ⟨_, -, l₁⟩ := X₁.lim _ hx₁
  obtain ⟨y, rfl, l⟩ := X.lim _ hx
  have s {S S₁} [Fact (IsLevel L.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup S₁)] (hS : ∀ w, a • w ∈ S ↔ w ∈ S₁) {Θ Θ₁} (h : V.IsΘ X ν S Θ)
      (h₁ : V.IsΘ X₁ (Ch.conj ν a fun g => (hL g).2) S₁ Θ₁) :=
    FamilyComparison.same (FamilyComparison.side hV h hx) ((FamilyComparison.side hV h₁ hx₁).map j y (isHom_conj B a (fun g => (hL g).2) fun w => (hS w).1)
      (fun g => Multiplicative.toAdd.injective ((ell_conj B a _ _ g).trans (by rw [Base.sign, if_pos hE, one_smul]))) kp fun _ => rfl)
      fun _ t _ _ _ cr b b₁ => FamilyComparison.lValue_eq_of_conj l₁ (FamilyComparison.crit_fin cr h.fix.fin) hL hS e (ty t) r b b₁
  exact ⟨_, _, s hS h h₁, s hT k k₁⟩

theorem Values.IsNormalisedByLocalModel.ind (hV : V.IsNormalisedByLocalModel) {V₁ : Values B .one} (hV₁ : V₁.IsNormalisedByLocalModel) (per : V₁.per = V.per) (z : V₁.z = V.z)
    [Fact (IsLevel L₁.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup T)] (le : L₁ ≤ L) {X₁ : Forms B .one L₁ A₁}
    (ψ : Cl L₁.toSubgroup (pPlaces p) →* Aˣ) (hψ)
    (r : Dense fun x => x ∈ X.pts ∧ x.comp j ∈ X₁.pts ∧ ∃ (χ : Chars (Cl L₁.toSubgroup (pPlaces p)) ℂ_[p]) (χ' k : _),
      (∀ g, x (ψ g) = algebraMap ℂ_[p] _ (χ g)) ∧ IsLift B (tw 1 χ) χ' k ∧ (∀ g, |k g| ≤ W.top) ∧
        ∀ᶠ m in NatHyperfilter, (X.π x m).IsInd (twist B (X₁.π (x.comp j) m) (χ' m)))
    {Θ Θ₁} (h : V.IsΘ X ν S Θ) (h₁ : V₁.IsΘ X₁ (Ch.res ν le) S Θ₁) {F F₁} (k : V.IsΘ X ν T F) (k₁ : V₁.IsΘ X₁ (Ch.res ν le) T F₁)
    (prim : ∀ t, (induce B j le ψ hψ (F₁ t)).Primitive) : Sim _ (fun t => induce B j le ψ hψ (Θ₁ t)) Θ := by
  simp only [induce, RingHom.comp_apply] at prim ⊢
  refine (FamilyComparison.two V hST (F' := F) (.inl prim) (Dense.mono r fun x ⟨hx, hx₁, ξ, ξ', κ, e, hξ, bd, r⟩ => ?_)).1
  obtain ⟨_, -, l₁⟩ := X₁.lim _ hx₁
  obtain ⟨y, rfl, l⟩ := X.lim _ hx
  have kp : FamilyComparison.Keeps B W .one (tw 1 ξ * ·) := .of κ id (fun _ _ => .rfl) (fun g => (bd g).trans (sub_zero _).ge)
    (fun g => ⟨tw 1 ξ g, g, fun _ => rfl⟩) fun _ _ _ l => ⟨_, hξ.mul l⟩
  have s₁ {S} [Fact (IsLevel L₁.toSubgroup S)] {Θ₁} (h₁ : V₁.IsΘ X₁ (Ch.res ν le) S Θ₁) :=
    (FamilyComparison.side hV₁ h₁ hx₁).map j y (edge B L₁ S).isHom_id (fun _ => rfl) (r := fun χ => χ) ⟨fun _ _ => id, fun _ _ => id⟩ fun _ => rfl
  have s₂ {S} [k : Fact (IsLevel L₁.toSubgroup S)] {Θ₁} (h₁ : V₁.IsΘ X₁ (Ch.res ν le) S Θ₁) :=
    (s₁ h₁).twist per z (ψ.comp (Cl.map le_rfl k.1.pPlaces_subset).toMonoidHom) (fun _ => hψ _) (ξ.comp (Cl.map le_rfl k.1.pPlaces_subset))
      (fun g => e (Cl.map le_rfl k.1.pPlaces_subset g)) (FamilyComparison.tw_up _ ξ) kp
  have eq (S) [Fact (IsLevel L.toSubgroup S)] (per t) (χ : Ch L) (v v') (cr : IsCrit B W t χ)
      (b₁ : HasL B (X₁.π (y.x.comp j)) per S (Ch.res ν le * (tw 1 ξ * Ch.res χ le)) v) (b : HasL B (X.π y.x) per S (ν * χ) v') : v = v' := by
    rw [mul_left_comm, show Ch.res ν le * Ch.res χ le = Ch.res (ν * χ) le from rfl] at b₁
    exact FamilyComparison.lValue_eq_of_induced l l₁ (FamilyComparison.crit_fin cr h.fix.fin) le hξ r b₁ b
  have a := FamilyComparison.same (FamilyComparison.Side.down (.id A) y le (s₂ h₁)) (FamilyComparison.side hV h hx) (eq S)
  have b := FamilyComparison.same (FamilyComparison.Side.down (.id A) y le (s₂ k₁)) (FamilyComparison.side hV k hx) (eq T)
  exact ⟨_, _, a, b⟩

end ArtinSoluble.L.Fam
