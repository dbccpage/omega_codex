import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Devissage
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
noncomputable section
namespace ArtinSoluble.LocEuler
open Filter Topology Function PoitouTate₃
variable {K M A X : Type} [Group K] [TopologicalSpace K] [AddCommGroup M] [AddCommGroup A] {p : ℕ} [hp : Fact p.Prime]
  {H : Subgroup GQ} {j : K →* GQ}

def gm : Act GQ (Additive Qbˣ) := .units GQ Qb

@[simp] theorem gm_apply (g x) : ((gm g x).toMul : Qb) = g x.toMul := rfl

theorem units_ext {L : Type} [Field L] {u v : Additive Lˣ} : u = v ↔ (u.toMul : L) = v.toMul := Units.ext_iff

theorem exists_roots [Finite A] [IsAddCyclic A] (t : IsTorsionKilledByPow p A) : ∃ κ : A →+ Additive Qbˣ, Injective κ ∧
    (∀ g a, κ (tw (ratCyclotomicCharacter p) A g a) = gm g (κ a)) ∧ ∀ x, Nat.card A • x = 0 → ∃ a, κ a = x := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  let e : A ≃+ Additive (rootsOfUnity (Nat.card A) Qb) :=
    addEquivOfAddCyclicCardEq (HasEnoughRootsOfUnity.natCard_rootsOfUnity Qb _).symm
  obtain ⟨κ, k1, k2⟩ : ∃ κ : A →+ Additive Qbˣ, Injective κ ∧ ∀ x, Nat.card A • x = 0 → ∃ a, κ a = x :=
    ⟨(Subgroup.subtype _).toAdditive.comp e.toAddMonoidHom, fun a b h => e.injective (Subtype.ext h), fun x h =>
      (e.surjective (.ofMul ⟨x.toMul, h⟩)).imp fun a h => congrArg Subtype.val h⟩
  obtain ⟨n, hn⟩ := t
  refine ⟨κ, k1, fun g a => ?_, k2⟩
  rw [tw, pmul_eq hn, map_nsmul, units_ext]
  exact (cyclotomicCharacter.spec p (n := n) (MulSemiringAction.toRingAut GQ Qb g) _
    (units_ext.1 (show p ^ n • κ a = 0 by rw [← map_nsmul, hn, map_zero]))).symm

theorem card_eqv_tw [Finite A] [IsAddCyclic A] (t : IsTorsionKilledByPow p A) (h : ∀ m : M, Nat.card A • m = 0) (ρ : X → M →+ M) (j : X → GQ) :
    Nat.card (eqv ρ fun x => tw (ratCyclotomicCharacter p) A (j x)) = Nat.card (eqv ρ fun x => gm (j x)) :=
  let ⟨κ, a, b, c⟩ := exists_roots t
  card_eqv_congr ρ κ a (fun _ => b _) fun f m => c _ (by rw [← map_nsmul, h, map_zero])

def twAct (t : IsTorsionKilledByPow p A) : Act GQ A := ⟨tw (ratCyclotomicCharacter p) A, by simp [tw, pmul_one t], by simp [tw, pmul_mul t]⟩

theorem sm_twAct_of_isAddCyclic [Finite A] [IsAddCyclic A] (t : IsTorsionKilledByPow p A) : (twAct t).IsSmoothAction := by
  obtain ⟨κ, a, b, -⟩ := exists_roots t
  exact eventually_all.2 fun x => ((GQ.isLocallyConstant_apply (κ x).toMul).eventually_eq 1).mono fun g h =>
    a ((b g x).trans (units_ext.2 h))

structure Onto (j : K →* GQ) (H : Subgroup GQ) : Prop where
  ind : IsInducing j
  all : ∀ {P : GQ → Prop}, (∀ g ∈ H, P g) ↔ ∀ k, P (j k)

theorem onto_subtype (H : Subgroup GQ) : Onto H.subtype H := ⟨.subtypeVal, Subtype.forall'⟩

namespace Onto
variable (o : Onto j H)
include o

theorem mem (k) : j k ∈ H := (o.all (P := (· ∈ H))).1 (fun _ => id) k

theorem extend {f : K → X} (h : ∀ᶠ n in 𝓝 1, ∀ a, f (a * n) = f a) : ∃ F, IsContinuousCochain1 F ∧ ∀ k, F (j k) = f k := by
  rw [o.ind.nhds_eq_comap, map_one, eventually_comap] at h
  obtain ⟨N, hN⟩ := exists_normal h
  have : f.FactorsThrough fun k => (j k : GQ ⧸ N.toSubgroup) := fun a b e => by
    simpa using (hN _ (QuotientGroup.eq.1 e) (a⁻¹ * b) (by simp) a).symm
  exact ⟨fun g => Function.extend (fun k => (j k : GQ ⧸ N.toSubgroup)) f (fun _ => f 1) g,
    ⟨N, rightInvariantOneCochain_of_quotient fun a b e => by rw [e]⟩, this.extend_apply _⟩

theorem ev {F : GQ → X} (h : IsContinuousCochain1 F) : ∀ᶠ n in 𝓝 1, F (j n) = F (j 1) :=
  (h.isLocallyConstant.comp_continuous o.ind.continuous).eventually_eq 1

variable {τ : Act K M} {ρ : GQ → M →+ M}

omit hp in
theorem exists_mod (h : τ.Ok p) : ∃ ρ, IsMod ρ H p ∧ ∀ k, ρ (j k) = τ k := by
  obtain ⟨ρ, s, e⟩ := o.extend (f := τ.ρ) (h.sm.mono fun n k a => by ext; simp [k])
  exact ⟨ρ, ⟨h.finite, h.tors, s, fun m => by rw [← j.map_one, e, τ.one],
    o.all.2 fun a => o.all.2 fun b m => by rw [← map_mul, e, e, e, τ.mul]⟩, e⟩

theorem mem_Z (e : ∀ k, ρ (j k) = τ k) {h} (z : Z1 ρ H h) : (fun k => h (j k)) ∈ Z τ := by
  have (a b : K) : h (j (a * b)) = h (j a) + τ a (h (j b)) := by rw [map_mul, z.cyc _ (o.mem a) _ (o.mem b), e]
  exact ⟨this, (o.ev z.sm).mono fun n k => k.trans (by simpa using this 1 1)⟩

theorem exists_z1 (e : ∀ k, ρ (j k) = τ k) (c : Z τ) : ∃ h, Z1 ρ H h ∧ ∀ k, h (j k) = c.1 k := by
  obtain ⟨h, s, k⟩ := o.extend (f := c.1) (c.2.2.mono fun n k a => by simp [Z.mul, k])
  exact ⟨h, ⟨s, o.all.2 fun a => o.all.2 fun b => by rw [← map_mul, k, k, k, e, Z.mul]⟩, k⟩
end Onto

def zTwo (ρ : GQ → M →+ M) (H : Subgroup GQ) : AddSubgroup (GQ → GQ → M) :=
  { carrier := {c | Z2 ρ H c}, zero_mem' := Z2.zero, add_mem' := Z2.add, neg_mem' := Z2.neg }

variable {inv : InvMap GQ} (l : LocalDuality (ratCyclotomicCharacter p) H inv)
include l

theorem exists_pairing {τ : Act H M} (ok : τ.Ok p) {ρ} (m : IsMod ρ H p) (e : ∀ k : H, ρ k = τ k) {n : ℕ}
    (hn : ∀ x : M, p ^ n • x = 0) : ∃ β : zTwo ρ H →+ (eqv τ fun h : H => tw (ratCyclotomicCharacter p) (ZMod (p ^ n)) h) →+ ZMod (p ^ n),
    (∀ c y, β c y = inv _ fun a b => y.1 (c.1 a b)) ∧ Surjective β ∧ ∀ c, β c = 0 ↔ IsContinuousCoboundary2 ρ H c.1 := by
  have t := IsTorsionKilledByPow.zmod (p := p) n
  have := ok.finite
  have := DFunLike.finite (M →+ ZMod (p ^ n))
  obtain ⟨ρ', m', e' : ∀ k : H, ρ' k = _⟩ := (onto_subtype H).exists_mod (p := p) (τ := τ.hom ((twAct t).res H))
    ⟨this, t.imp fun _ h f => AddMonoidHom.ext fun x => h (f x), by
      filter_upwards [ok.sm, (continuous_subtype_val.tendsto (1 : H)).eventually (sm_twAct_of_isAddCyclic t)] with g a b f
      ext x; rw [Act.hom_apply, Act.res_apply, b, ← a (τ g⁻¹ x), τ.apply_inv]⟩
  have d : IsDual (ratCyclotomicCharacter p) H ρ ρ' AddMonoidHom.eval := ⟨m, m', t, inferInstance,
    Subtype.forall'.2 fun g x y => by simp [e, e', twAct], eq_zero_of_hom hn, fun y h => AddMonoidHom.ext h⟩
  have h0 (y) : y ∈ H0 ρ' H ↔ y ∈ eqv τ fun h : H => tw (ratCyclotomicCharacter p) (ZMod (p ^ n)) h :=
    ⟨fun h g x => e g ▸ d.equiv_inv h g g.2 x, fun h => Subtype.forall'.2 fun g => by
      ext x; rw [e']; exact (h g (τ g⁻¹ x)).symm.trans (by simp)⟩
  have z (c : zTwo ρ H) {y} (hy) : Z2 (tw (ratCyclotomicCharacter p) _) H fun a b => (y : M →+ ZMod (p ^ n)) (c.1 a b) := d.z2 ((h0 y).2 hy) c.2
  refine ⟨.mk' (fun c => .mk' (fun y => inv _ fun a b => y.1 (c.1 a b)) fun y y' => l.add t (z c y.2) (z c y'.2))
    fun c c' => AddMonoidHom.ext fun y => Eq.trans (congrArg (inv _) (by ext; simp)) (l.add t (z c y.2) (z c' y.2)),
    fun _ _ => rfl, surjective_of_sep _ fun y h => Subtype.ext (l.zero d y ((h0 _).2 y.2) fun c hc => h ⟨c, hc⟩),
    fun c => ⟨fun h => l.two d c.2 fun y hy => DFunLike.congr_fun h ⟨y, (h0 y).1 hy⟩, fun h => AddMonoidHom.ext fun y =>
      (l.eq_zero t (z c y.2)).2 (h.map _ (d.equiv_inv ((h0 _).2 y.2)))⟩⟩

theorem isMult : IsMult p (gm.res H) := by
  intro M₁ M₂ M₃ _ _ _ τ₁ τ₂ τ₃ o₁ o₂ o₃ i hi π hπ inj surj ex
  have o := onto_subtype H
  have := o₁.finite
  have πi (x) : π (i x) = 0 := (ex _).2 ⟨x, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : M₂ → M₁, ∀ x, π x = 0 → i (r x) = x := ⟨invFun i, fun x h => invFun_eq ((ex x).1 h)⟩
  obtain ⟨n, k₂⟩ := o₂.tors
  have k₁ (x : M₁) : p ^ n • x = 0 := inj (by simp [k₂])
  have k₃ : ∀ x : M₃, p ^ n • x = 0 := surj.forall.2 fun x => by rw [← map_nsmul, k₂, map_zero]
  let α (h : H) := tw (ratCyclotomicCharacter p) (ZMod (p ^ n)) h
  let P : Z τ₂ →+ Z τ₃ := .mk' (fun c => ⟨fun g => π (c.1 g), by simp [Z.mul, hπ _ _, -Subtype.forall],
    c.2.2.mono fun g h => by simp [h]⟩) fun _ _ => by ext; simp
  let Q : eqv τ₂ α →+ eqv τ₁ α := .mk' (fun y => ⟨y.1.comp i, fun g m => by simp [hi g m, y.2 _ _]⟩) fun _ _ => rfl
  have c1 : Nat.card (Z τ₂) = Nat.card (Z τ₁) * Nat.card P.range := by
    refine card_exact (X := Z τ₂) (fun c : Z τ₁ => ⟨fun g => i (c.1 g), by simp [Z.mul, hi _ _, -Subtype.forall],
      c.2.2.mono fun g h => by simp [h]⟩) P (fun c c' e => Subtype.ext (funext fun g => inj congr($e.1 g)))
      fun c => ⟨fun e => ?_, fun ⟨c, e⟩ => e ▸ Subtype.ext (funext fun g => πi _)⟩
    have (g : H) := hr (c.1 g) congr($e.1 g)
    exact ⟨⟨fun g => r (c.1 g), fun a b => inj (by rw [map_add, hi, this, this, this, Z.mul]),
      c.2.2.mono fun g h => inj (by rw [this, h, map_zero])⟩, Subtype.ext (funext this)⟩
  have c2 : Nat.card (eqv τ₂ α) = Nat.card (eqv τ₃ α) * Nat.card Q.range := by
    refine card_exact (X := eqv τ₂ α) (fun y : eqv τ₃ α => ⟨y.1.comp π, fun g m => by simp [hπ g m, y.2 _ _]⟩) Q
      (fun y y' e => Subtype.ext ((AddMonoidHom.cancel_right surj).1 congr($e.1)))
      fun y => ⟨fun e => ?_, by rintro ⟨c, rfl⟩; ext; simp [Q, πi]⟩
    obtain ⟨f, hf⟩ : ∃ f : M₃ →+ ZMod (p ^ n), ∀ x, f (π x) = y.1 x :=
      ⟨π.liftOfSurjective surj ⟨y.1, fun x h => hr x h ▸ congr($e.1 (r x))⟩, AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩
    exact ⟨⟨f, fun g => surj.forall.2 fun x => by rw [← hπ, hf, hf, y.2]⟩, Subtype.ext (AddMonoidHom.ext hf)⟩
  have := DFunLike.finite (M₁ →+ ZMod (p ^ n))
  suffices c3 : P.range.index = Q.range.index by
    have t {M : Type} [AddCommGroup M] (τ : Act H M) (k : ∀ x : M, p ^ n • x = 0) :
        Nat.card (eqv τ (gm.res H)) = Nat.card (eqv τ α) :=
      (card_eqv_tw (IsTorsionKilledByPow.zmod n) (by rwa [Nat.card_zmod]) τ Subtype.val).symm
    have : (Q.range.index : ℚ) ≠ 0 := mod_cast AddSubgroup.index_ne_zero_of_finite
    rw [psi, psi, psi, t _ k₁, t _ k₂, t _ k₃, c1, c2, card_exact i π inj ex, AddMonoidHom.range_eq_top.2 surj,
      AddSubgroup.card_top, ← P.range.card_mul_index, ← Q.range.card_mul_index, c3]
    push_cast; field_simp
  obtain ⟨ρ₁, m₁, e₁ : ∀ k : H, ρ₁ k = _⟩ := o.exists_mod o₁
  obtain ⟨ρ₂, m₂, e₂ : ∀ k : H, ρ₂ k = _⟩ := o.exists_mod o₂
  obtain ⟨ρ₃, -, e₃ : ∀ k : H, ρ₃ k = _⟩ := o.exists_mod o₃
  have hi' : ∀ g ∈ H, ∀ m, i (ρ₁ g m) = ρ₂ g (i m) := Subtype.forall'.2 fun g m => by rw [e₁, e₂, hi]
  have hπ' : ∀ g ∈ H, ∀ m, π (ρ₂ g m) = ρ₃ g (π m) := Subtype.forall'.2 fun g m => by rw [e₃, e₂, hπ]
  obtain ⟨β₁, b₁, s₁, z₁⟩ := exists_pairing l o₁ m₁ e₁ k₁
  obtain ⟨β₂, b₂, -, z₂⟩ := exists_pairing l o₂ m₂ e₂ k₂
  have cyc {M : Type} [AddCommGroup M] (ρ : GQ → M →+ M) (u a b) : u (a * b) = u a + ρ a (u b) ↔ d1 ρ u a b = 0 := by
    rw [d1, sub_add_eq_add_sub, sub_eq_zero, add_comm, eq_comm]
  let E : AddSubgroup (zTwo ρ₁ H × (GQ → M₂)) :=
    { carrier := {x | IsContinuousCochain1 x.2 ∧ ∀ a ∈ H, ∀ b ∈ H, i (x.1.1 a b) = d1 ρ₂ x.2 a b}
      zero_mem' := ⟨.const 0, by simp [d1]⟩
      add_mem' := fun x y => ⟨x.1.comp₂ y.1 (· + ·), fun a h b k => by simp [x.2 a h b k, y.2 a h b k, d1]; abel⟩
      neg_mem' := fun x => ⟨x.1.comp (- ·), fun a h b k => by simp [x.2 a h b k, d1]; abel⟩ }
  let f : E →+ Z τ₃ := .mk' (fun x => ⟨_, o.mem_Z e₃ ⟨x.2.1.comp π, fun a h b k => (cyc ρ₃ (fun a => π (x.1.2 a)) a b).2 (by
    simpa [d1, πi, hπ' a h] using congrArg π (x.2.2 a h b k).symm)⟩⟩) fun _ _ => Subtype.ext (funext fun _ => π.map_add _ _)
  let δ := (β₁.comp (.fst _ _)).comp E.subtype
  have hf : Surjective f := fun c => by
    obtain ⟨h, z, e⟩ := o.exists_z1 e₃ c
    choose s hs using surj
    have zz := z2_d1 m₂.sm m₂.act (z.sm.comp s)
    have k (a) (ha : a ∈ H) (b) (hb : b ∈ H) := hr (d1 ρ₂ (fun a => s (h a)) a b) (by simp [d1, hπ' a ha, hs, z.cyc a ha b hb])
    refine ⟨⟨(⟨_, zz.sm.comp r, fun a ha b hb c hc => inj ?_⟩, _), z.sm.comp s, k⟩, Subtype.ext (funext fun g => (hs _).trans (e g))⟩
    rw [map_zero, ← zz.cyc a ha b hb c hc]
    simp only [d2, map_add, map_sub, hi' a ha, k a ha b hb, k b hb c hc, k _ (mul_mem ha hb) c hc, k a ha _ (mul_mem hb hc)]
  have hk : P.range.comap f = δ.ker := by
    refine AddSubgroup.ext fun x => Iff.trans ⟨?_, ?_⟩ (z₁ x.1.1).symm
    · rintro ⟨c, hc⟩
      obtain ⟨h, z, e⟩ := o.exists_z1 e₂ c
      have k (a) (ha : a ∈ H) := hr (x.1.2 a - h a) (by
        rw [map_sub, sub_eq_zero]; exact ((congrArg π (e ⟨a, ha⟩)).trans congr($hc.1 ⟨a, ha⟩)).symm)
      refine ⟨_, x.2.1.comp₂ z.sm fun a b => r (a - b), fun a ha b hb => inj ?_⟩
      simp only [x.2.2 a ha b hb, d1, map_add, map_sub, hi' a ha, k a ha, k b hb, k _ (mul_mem ha hb)]
      rw [z.cyc a ha b hb]; abel
    · rintro ⟨u, s, hu⟩
      refine ⟨⟨_, o.mem_Z e₂ ⟨x.2.1.comp₂ s fun a b => a - i b, fun a ha b hb => (cyc ρ₂ (fun a => x.1.2 a - i (u a)) a b).2 ?_⟩⟩,
        Subtype.ext (funext fun g => (π.map_sub _ _).trans (by rw [πi, sub_zero]; rfl))⟩
      rw [← sub_eq_zero.2 (x.2.2 a ha b hb).symm, hu a ha b hb]
      simp only [d1, map_add, map_sub, hi' a ha]; abel
  have hb (c : zTwo ρ₁ H) : (∀ y, β₁ c (Q y) = 0) ↔ IsContinuousCoboundary2 ρ₂ H fun a b => i (c.1 a b) := by
    refine Iff.trans ?_ (z₂ ⟨_, Z2.map c.2 i hi'⟩)
    rw [AddMonoidHom.ext_iff]
    exact forall_congr' fun y => by rw [b₁, b₂]; rfl
  rw [← P.range.index_comap_of_surjective hf, hk, AddSubgroup.index_ker, AddSubgroup.index,
    ← card_hom_zmod (M := _ ⧸ Q.range) (n := p ^ n) (QuotientAddGroup.mk_surjective.forall.2 fun y =>
      congrArg QuotientAddGroup.mk (show p ^ n • y = 0 from Subtype.ext (AddMonoidHom.ext fun x => ZModModule.char_nsmul_eq_zero _ (y.1 x))))]
  refine (Nat.card_eq_of_bijective (fun y : _ ⧸ Q.range →+ ZMod (p ^ n) => (⟨y.comp (QuotientAddGroup.mk' _), ?_⟩ : δ.range))
    ⟨fun y y' e => QuotientAddGroup.addMonoidHom_ext _ (congrArg Subtype.val e), ?_⟩).symm
  · obtain ⟨c, hc⟩ := s₁ (y.comp (QuotientAddGroup.mk' _))
    obtain ⟨u, hu⟩ := (hb c).1 fun z => by
      rw [hc]; exact (congrArg y ((QuotientAddGroup.eq_zero_iff _).2 ⟨z, rfl⟩)).trans y.map_zero
    exact ⟨⟨(c, u), hu⟩, hc⟩
  · rintro ⟨_, x, rfl⟩
    exact ⟨QuotientAddGroup.lift _ (δ x) (by rintro _ ⟨z, rfl⟩; exact (hb x.1.1).2 ⟨_, x.2⟩ z), rfl⟩

end ArtinSoluble.LocEuler
