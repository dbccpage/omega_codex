import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.DecompositionGroups
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Herbrand
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.Cochain
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.RelaxedConditions
noncomputable section
namespace ArtinSoluble.LocEuler
open Filter Topology Function PoitouTate₃
variable {p : ℕ} [hp : Fact p.Prime] (v : QPlace) {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]

theorem exists_kummer {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G} [N.Normal]
    {α : Act G A} (div : ∀ x : A, ∃ y, p • y = x) (sm : ∀ x, ∀ᶠ n : N in 𝓝 1, α n x = x)
    (h90 : ∀ c : Z (α.res N), ∃ x, ∀ n, c.1 n = α n x - x) (mu : ∀ n ∈ N, ∀ x, p • x = 0 → α n x = x)
    {β : Act G M} (hβ : ∀ n ∈ N, ∀ b, β n b = b) {j} (j0 : j ∈ eqv β α) (j1 : Injective j)
    (j2 : ∀ x, (∀ n ∈ N, α n x = x) → ∃ b, j b = x) : ∃ κ : M →+ chars p N A,
    (∀ g b, κ (β g b) = charAct α g (κ b)) ∧ Surjective κ ∧ ∀ b, κ b = 0 ↔ ∃ z, p • z = b := by
  have fix (n : N) (b) : α n (j b) = j b := by rw [← j0, hβ n n.2]
  choose r hr using fun b => div (j b)
  have t (b) (n : N) : p • (α n (r b) - r b) = 0 := by rw [smul_sub, ← map_nsmul, hr, fix, sub_self]
  obtain ⟨κ, hκ⟩ : ∃ κ : M → chars p N A, ∀ {b} x, p • x = j b → ∀ n, (κ b).1 n = α n x - x := by
    refine ⟨fun b => ⟨fun n => α n (r b) - r b, ⟨fun m n => ?_, (sm _).mono fun n => sub_eq_zero.2⟩, funext (t b)⟩, fun {b} x h n => ?_⟩
    · beta_reduce; rw [← mu m m.2 _ (t b n)]; simp
    · exact sub_eq_sub_iff_sub_eq_sub.1 (by rw [← map_sub, mu n n.2 _ (by rw [smul_sub, hr, h, sub_self])])
  have k (b) := hκ _ (hr b)
  refine ⟨.mk' κ fun a b => Subtype.ext (funext fun n => (hκ (r a + r b) (by simp [hr]) n).trans (by simp [k, add_sub_add_comm])),
    fun g b => Subtype.ext (funext fun n => (hκ (α g (r b)) (by rw [← map_nsmul, hr, j0]) n).trans ?_), fun c => ?_,
    fun b => ⟨fun (e : κ b = 0) => ?_, fun ⟨z, e⟩ => Subtype.ext (funext fun n => (hκ (j z) (by rw [← map_nsmul, e]) n).trans (by simp [fix]))⟩⟩
  · change _ = α g ((κ b).1 _); simp [k]
  · have c0 (n) : p • c.1 n = 0 := congrFun (show p • c.1 = 0 from c.2.2) n
    obtain ⟨x, hx : ∀ n, c.1 n = _⟩ := h90 ⟨c.1, fun a b => by rw [c.2.1.1, Act.res_apply, mu a a.2 _ (c0 b)]; rfl, c.2.1.2⟩
    obtain ⟨b, hb⟩ := j2 (p • x) fun n hn => by simpa [hx, smul_sub, sub_eq_zero] using c0 ⟨n, hn⟩
    exact ⟨b, Subtype.ext (funext fun n => (hκ x hb.symm n).trans (hx n).symm)⟩
  · obtain ⟨z, hz⟩ := j2 (r b) fun n hn => sub_eq_zero.1 ((k b ⟨n, hn⟩).symm.trans (by simp [e]))
    exact ⟨z, j1 (by rw [map_nsmul, hz, hr])⟩

theorem h90 {H : Subgroup GQ} {u : GQ → Additive Qbˣ} (s : IsContinuousCochain1 u) (h : ∀ a ∈ H, ∀ b ∈ H, u (a * b) = gm a (u b) + u a) :
    ∃ x, ∀ g ∈ H, u g = gm g x - x := by
  obtain ⟨e, he⟩ : ∃ e : Additive Qbˣ ≃+ Brauer.Gm, ∀ g x, e (gm g x) = g • e x := ⟨.refl _, fun _ _ => Brauer.Gm.ext rfl⟩
  obtain ⟨x, hx⟩ := Brauer.hilbert90 (H := H) (s.comp e) fun a ha b hb => by rw [h a ha b hb, map_add, he]
  exact ⟨e.symm x, fun g hg => e.injective (by simp [hx g hg, he])⟩

theorem base : Base p (if v.char = p then 1 else 0) (gm.res v.D) := by
  intro N S le hN mu M _ _ ρ hM hρ
  have := finiteIndex (Subgroup.isOpen_mono le N.isOpen)
  obtain ⟨B, _, β, U, ϖ, lg, u, hβ, j, j0, j1, j2⟩ := exists_units (p := p) v N
  obtain ⟨ζ, z1, -, z2⟩ := exists_roots (p := p) (A := ZMod p) ⟨1, by simp⟩
  rw [Nat.card_zmod] at z2
  let i := v.D.subtype.comp N.toSubgroup.subtype
  have o : Onto i i.range := ⟨IsInducing.subtypeVal.comp .subtypeVal, Set.forall_mem_range⟩
  obtain ⟨κ, k0, k1, k2⟩ := exists_kummer (α := gm.res v.D) (N := N.toSubgroup) (Brauer.Gm.exists_div hp.1.pos)
    (fun x => (((GQ.isLocallyConstant_apply x.toMul).comp_continuous o.ind.continuous).eventually_eq 1).mono
      fun n h => units_ext.2 h) (fun c => by
      obtain ⟨F, s, e⟩ := o.extend (f := c.1) (c.2.2.mono fun n k a => by simp [Z.mul, k])
      obtain ⟨x, hx⟩ := h90 (H := i.range) s (o.all.2 fun a => o.all.2 fun b => by
        rw [← i.map_mul, e, e, e, Z.mul, add_comm]; rfl)
      exact ⟨x, fun n => (e n).symm.trans (hx _ (o.mem n))⟩) mu hβ j0 j1 j2
  rw [psi_base N.isOpen le hN _ ζ z1 z2 hβ j0 j1 (fun x h => j2 x fun n hn => mu n hn x h) (fun x => by
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 (by split_ifs with h <;> simp [h]), zero_mul]) u κ k0 k1 k2 ρ hM hρ]
  congr 1
  by_cases h : v.char = p
  · rw [card_hom_zmod (by simpa [h]), if_pos h, pow_one]
  · rw [if_neg h, pow_zero, pow_zero]
    have : Subsingleton (M →+ ZMod 1) := DFunLike.coe_injective.subsingleton
    simp [Nat.card_unique]

variable {v} {inv : InvMap GQ} (l : LocalDuality (ratCyclotomicCharacter p) v.D inv)
include l

theorem psi_place {ρ : Act v.D M} (o : ρ.Ok p) : psi (gm.res v.D) ρ = Nat.card M ^ (if v.char = p then 1 else 0) := by
  obtain ⟨τ, φ, r⟩ := exists_ram v
  have t := IsTorsionKilledByPow.zmod (p := p) 1
  obtain ⟨ζ, -, z1, z2⟩ := exists_roots t
  let μ := (twAct t).res v.D
  refine psi_eq r (isMult l) (base v) ⟨⟨μ.ker, Subgroup.isOpen_of_mem_nhds _
    (((continuous_subtype_val.tendsto (1 : v.D)).eventually (sm_twAct_of_isAddCyclic t)).mono fun _ => μ.mem_ker.2)⟩, inferInstanceAs μ.ker.Normal⟩
    (fun n hn x hx => ?_) (fun g => μ.mem_ker.2 fun m => ?_) (fun ne n hn x hx => units_ext.2 ?_) o
  · obtain ⟨a, rfl⟩ := z2 x (by rwa [Nat.card_zmod, pow_one])
    exact (z1 n a).symm.trans (congrArg ζ (μ.mem_ker.1 hn a))
  · have := congrArg Units.val (ZMod.pow_totient (Units.map (PadicInt.toZModPow 1).toMonoidHom (ratCyclotomicCharacter p g)))
    rw [show (p ^ 1).totient = p - 1 by simp [Nat.totient_prime hp.1]] at this
    simp [μ, twAct, tw, pmul_zmod, show PadicInt.toZModPow 1 (ratCyclotomicCharacter p g : ℤ_[p]) ^ (p - 1) = 1 from this]
  · exact QPlace.apply_root_of_mem_I hn ((Nat.coprime_primes hp.1 v.char_prime).2 ne.symm) (units_ext.1 hx)

theorem localEuler {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A} {U : Subgroup GQ} (hU : IsOpen (U : Set GQ))
    (h : IsDual (ratCyclotomicCharacter p) (v.D ⊓ U) ρ ρ' B) : numClasses ρ (v.D ⊓ U) {h | Z1 ρ (v.D ⊓ U) h} =
      Nat.card (H0 ρ (v.D ⊓ U)) * Nat.card (H0 ρ' (v.D ⊓ U)) * Nat.card M ^ (if v.char = p then U.relIndex v.D else 0) := by
  let H := U.subgroupOf v.D
  let j := v.D.subtype.comp H.subtype
  have o : Onto j (v.D ⊓ U) := ⟨IsInducing.subtypeVal.comp .subtypeVal,
    ⟨fun h k => h _ ⟨k.1.2, k.2⟩, fun h g k => h ⟨⟨g, k.1⟩, k.2⟩⟩⟩
  have hH : IsOpen (H : Set v.D) := hU.preimage continuous_subtype_val
  have := finiteIndex hH
  have m := h.left
  have := m.finite; have := h.right.finite; have := h.finiteA; have := h.cyclic
  let τ : Act H M := ⟨fun k => ρ (j k), m.act.one, fun a b => m.act.mul _ (o.mem a) _ (o.mem b)⟩
  have ok : τ.Ok p := ⟨m.finite, m.tors, (o.ev m.sm).mono fun g e x => congr($e x).trans (m.act.one x)⟩
  have e1 : Nat.card (H0 ρ' (v.D ⊓ U)) = Nat.card (eqv τ ((gm.res v.D).res H)) := by
    have bi : Bijective B.flip := ⟨(injective_iff_map_eq_zero _).2 fun y e => h.sepRight y fun x => congr($e x),
      surjective_of_sep _ h.sepLeft⟩
    refine Eq.trans (Nat.card_congr ((Equiv.ofBijective _ bi).subtypeEquiv fun y =>
      ⟨fun k g => h.equiv_inv k _ (o.mem g), fun k => o.all.2 fun g => bi.1 (AddMonoidHom.ext fun x => ?_)⟩))
      (card_eqv_tw h.tors (fun x => h.sepLeft _ (by simp)) τ j)
    rw [← τ.apply_inv g x]
    exact (h.equiv _ (o.mem g) _ _).trans (k g _).symm
  have e2 : Nat.card (resSet (v.D ⊓ U) {h | Z1 ρ (v.D ⊓ U) h}) = Nat.card (Z τ) := by
    refine Nat.card_congr ⟨fun f => ⟨fun k => f.1 ⟨_, o.mem k⟩, ?_⟩, fun c => ⟨fun g => c.1 ⟨⟨g, g.2.1⟩, g.2.2⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨_, f, z, rfl⟩ := f
      exact o.mem_Z (τ := τ) (fun _ => rfl) z
    · obtain ⟨f, z, e⟩ := o.exists_z1 (ρ := ρ) (τ := τ) (fun _ => rfl) c
      exact ⟨f, z, funext fun g => e ⟨⟨g, g.2.1⟩, g.2.2⟩⟩
  have e3 := numClasses_selmer_mul_card (J := ∅) m (by simp [Triv]) (fun _ : Unit => ⊥) ∅
  rw [show SelmerCocycles₃ ρ (v.D ⊓ U) ∅ (fun _ : Unit => ⊥) ∅ = {h | Z1 ρ (v.D ⊓ U) h} by simp [SelmerCocycles₃], e2] at e3
  have e4 := psi_place l (ok.ind hH)
  have : Nonempty (H0 ρ' (v.D ⊓ U)) := ⟨0, fun _ _ => map_zero _⟩
  rw [psi_ind ok.sm hH, card_coind, psi, ← e1, div_div, div_eq_iff (mod_cast mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'),
    ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at e4
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := M)) ?_
  rw [e3, e4, show H.index = U.relIndex v.D from rfl]
  split_ifs <;> ring

end ArtinSoluble.LocEuler
