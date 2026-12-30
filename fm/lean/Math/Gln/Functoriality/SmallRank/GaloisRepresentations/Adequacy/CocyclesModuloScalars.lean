import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Adequacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ResidualImage
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems.Ad
variable {n l : ℕ} [Fact l.Prime] {Δ : Type} [Group Δ]

def Coc (ψ : Δ →* GL (Fin n) (kl l)) (Γ : Subgroup Δ) (c : Δ → Mat n (kl l)) : Prop :=
  ∀ g ∈ Γ, ∀ h ∈ Γ, ∃ a : kl l, c (g * h) = c g + (ψ g).val * c h * (ψ g)⁻¹.val + a • 1
def Cob (ψ : Δ →* GL (Fin n) (kl l)) (Γ : Subgroup Δ) (c : Δ → Mat n (kl l)) : Prop :=
  ∃ X, ∀ g ∈ Γ, ∃ a : kl l, c g = (ψ g).val * X * (ψ g)⁻¹.val - X + a • 1

theorem index_subgroupOf_cast_ne_zero {K Γ : Subgroup Δ} (h : ¬ l ∣ K.relIndex Γ) : ((K.subgroupOf Γ).index : kl l) ≠ 0 :=
  fun e => h ((CharP.cast_eq_zero_iff _ l _).1 e)

theorem cob_res {ψ : Δ →* GL (Fin n) (kl l)} {K Γ : Subgroup Δ} [Finite Γ]
    (h : ¬ l ∣ K.relIndex Γ) {c : Δ → Mat n (kl l)} (hc : Coc ψ Γ c) (hK : Cob ψ K c) :
    Cob ψ Γ c := by
  let ρ : Representation (kl l) Γ _ := (adModScalars (Γ.map ψ)).comp (ψ.subgroupMap Γ)
  have hρ : ∀ (x : Γ) Y, ρ x (Submodule.Quotient.mk Y) =
      Submodule.Quotient.mk ((ψ x.1).val * Y * (ψ x.1)⁻¹.val) := fun x Y => adModScalars_mk _ _ Y
  obtain ⟨v, hv⟩ := res_inj ρ _ (index_subgroupOf_cast_ne_zero h) (fun x : Γ => Submodule.Quotient.mk (c x.1))
    (fun x y => by
      obtain ⟨a, ha⟩ := hc _ x.2 _ y.2
      rw [hρ, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
      refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
      rw [Subgroup.coe_mul, ha]; abel) (by
      obtain ⟨X, hX⟩ := hK
      refine ⟨Submodule.Quotient.mk X, fun g hg => ?_⟩
      obtain ⟨a, ha⟩ := hX g hg
      rw [hρ, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
      exact Submodule.mem_span_singleton.2 ⟨a, by rw [ha]; simp⟩)
  induction v using Submodule.Quotient.induction_on with
  | H X =>
    refine ⟨X, fun x hx => ?_⟩
    have := hv ⟨x, hx⟩
    rw [hρ, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq] at this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨a, by rw [ha]; abel⟩

theorem hom_res {K Γ : Subgroup Δ} [Finite Γ] (h : ¬ l ∣ K.relIndex Γ) {c : Δ → kl l}
    (hc : ∀ g ∈ Γ, ∀ h ∈ Γ, c (g * h) = c g + c h) (hK : ∀ g ∈ K, c g = 0) : ∀ g ∈ Γ, c g = 0 := by
  obtain ⟨v, hv⟩ := exists_coboundary_of_cocycle_vanishing_on_subgroup (Representation.trivial (kl l) Γ (kl l)) _ (index_subgroupOf_cast_ne_zero h)
    (fun x : Γ => c x.1) (fun x y => by simpa [add_comm] using hc _ x.2 _ y.2) fun g hg => hK _ hg
  exact fun g hg => by simpa using hv ⟨g, hg⟩

theorem Coc.sub {ψ : Δ →* GL (Fin n) (kl l)} {Γ : Subgroup Δ} {c : Δ → Mat n (kl l)}
    (hc : Coc ψ Γ c) (X : Mat n (kl l)) :
    Coc ψ Γ fun g => c g - ((ψ g).val * X * (ψ g)⁻¹.val - X) := fun g hg h hh => by
  obtain ⟨a, ha⟩ := hc g hg h hh
  refine ⟨a, ?_⟩
  simp only [ha, map_mul, _root_.mul_inv_rev, Units.val_mul, mul_sub, sub_mul, mul_assoc]
  abel

theorem Cob.of_sub {ψ : Δ →* GL (Fin n) (kl l)} {Γ : Subgroup Δ} {c : Δ → Mat n (kl l)}
    {X : Mat n (kl l)} (h : Cob ψ Γ fun g => c g - ((ψ g).val * X * (ψ g)⁻¹.val - X)) :
    Cob ψ Γ c := by
  obtain ⟨Y, hY⟩ := h
  refine ⟨X + Y, fun g hg => (hY g hg).imp fun a ha => ?_⟩
  rw [sub_eq_iff_eq_add.1 ha, mul_add, add_mul]; abel

theorem Coc.one {ψ : Δ →* GL (Fin n) (kl l)} {Γ : Subgroup Δ} {c : Δ → Mat n (kl l)}
    (hc : Coc ψ Γ c) : ∃ a : kl l, c 1 = a • 1 := by
  obtain ⟨a, ha⟩ := hc 1 Γ.one_mem 1 Γ.one_mem
  refine ⟨-a, ?_⟩
  simp only [mul_one, map_one, inv_one, Units.val_one, one_mul, add_assoc, left_eq_add] at ha
  rw [neg_smul, eq_neg_iff_add_eq_zero, ha]

theorem idx_of_pow {K Γ : Subgroup Δ} [Finite Γ] (hn : ∀ g ∈ Γ, ∀ h ∈ Γ, h ∈ K → g * h * g⁻¹ ∈ K)
    (h : ∀ g ∈ Γ, ∃ N, ¬ l ∣ N ∧ g ^ N ∈ K) : ¬ l ∣ K.relIndex Γ := fun hd => by
  have : (K.subgroupOf Γ).Normal := ⟨fun x hx g => hn g g.2 x x.2 hx⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Γ ⧸ K.subgroupOf Γ) l hd
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨N, h1, h2⟩ := h g g.2
  refine h1 (hx ▸ orderOf_dvd_of_pow_eq_one ?_)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact h2

theorem ord_ne {H : Subgroup Δ} [Finite H] {g : Δ} (hg : g ∈ H) : orderOf g ≠ 0 := by
  rw [show orderOf g = orderOf (⟨g, hg⟩ : H) from Subgroup.orderOf_coe (⟨g, hg⟩ : H)]
  exact (orderOf_pos _).ne'

theorem goodSpan {H : Subgroup (GL (Fin n) (kl l))}
    (h : Submodule.span (kl l) {x | ∃ g ∈ (H : Set (GL (Fin n) (kl l))), g.val = x ∧
      ¬ l ∣ orderOf g} = ⊤) : GoodSpan H :=
  eq_top_mono (Submodule.span_mono (by
    rintro _ ⟨g, hg, rfl, h⟩
    exact ⟨g, hg, rfl, TensorProductLifting.good_of_pow h (pow_orderOf_eq_one g)⟩)) h

theorem as_of (H : Subgroup (GL (Fin n) (kl l))) [Finite H]
    (h1 : ∀ c : GL (Fin n) (kl l) → kl l, (∀ g ∈ H, ∀ h ∈ H, c (g * h) = c g + c h) →
      ∀ g ∈ H, c g = 0)
    (h2 : ∀ c, Coc (MonoidHom.id _) H c → Cob (MonoidHom.id _) H c)
    (h3 : Submodule.span (kl l) {x | ∃ g ∈ (H : Set (GL (Fin n) (kl l))), g.val = x ∧
      ¬ l ∣ orderOf g} = ⊤) : IsAdequateSpanning (H : Set (GL (Fin n) (kl l))) :=
  ⟨H, rfl, inferInstance, ⟨h1, h2, TensorProductLifting.third_of H (goodSpan h3).traceCond⟩, h3⟩

theorem cob_bot {ψ : Δ →* GL (Fin n) (kl l)} {Γ : Subgroup Δ} {c : Δ → Mat n (kl l)}
    (hc : Coc ψ Γ c) : Cob ψ ⊥ c := ⟨0, fun g hg => by
  rw [Subgroup.mem_bot.1 hg]; simpa using hc.one⟩

theorem irr_of_as {H₀ : Subgroup G} {r : Rep n (kl l)} (h : IsAdequateSpanning (r '' H₀)) : Irr H₀ r := by
  obtain ⟨H, hH, -, -, sp⟩ := h
  rw [← hH] at sp
  refine fun V hV => GaloisComparison.irr_of_span H (goodSpan sp).semisimpleSpan V fun g hg v hv => ?_
  have : g ∈ (H : Set _) := hg
  rw [hH] at this
  obtain ⟨x, hx, rfl⟩ := this
  exact hV x hx v hv

end TameTaylorWilesSystems.Ad

namespace TameTaylorWilesSystems
open Ad
theorem adPrime : T.AdPrime := by
  intro n l _ H₀ r U hn hr hI hU hc
  have : Finite U := Nat.finite_of_card_ne_zero fun e => hc (e ▸ dvd_zero _)
  have ix : ¬ l ∣ (⊥ : Subgroup _).relIndex U := by rwa [Subgroup.relIndex_bot_left]
  rw [← hU]
  refine as_of U (fun c h => hom_res ix h fun g hg => ?_) (fun c h => cob_res ix h (cob_bot h)) ?_
  · have := h 1 U.one_mem 1 U.one_mem
    rw [Subgroup.mem_bot.1 hg]; simpa using this
  · refine eq_top_mono (Submodule.span_mono ?_) (burnside hn hr hI)
    rintro _ ⟨g, hg, rfl⟩
    have m : r g ∈ (U : Set _) := hU ▸ ⟨g, hg, rfl⟩
    exact ⟨r g, m, rfl, fun d => hc (d.trans (Subgroup.orderOf_dvd_natCard U m))⟩
end TameTaylorWilesSystems
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage
open scoped commutatorElement

namespace TameTaylorWilesSystems.Ad
variable {m l : ℕ} [Fact l.Prime]

theorem semisimpleSpan_fixed_inf_ker_det (hm : 3 ≤ m) {f : ℕ} {F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)}
    {N₀ : Subgroup (GL (Fin m) (kl l))} (hq : 23 ≤ l ^ f) (hF : LarsenPink.Kind (l ^ f) F')
    (hN : N₀ = LarsenPink.fix F' ⊓ Matrix.GeneralLinearGroup.det.ker) : SemisimpleSpan N₀ := by
  have hN' : N₀ = ResidualImage.FixedSpecialLinearGroup m (iterateFrobenius (kl l) l f) ∨
      N₀ = ResidualImage.TwistedSpecialUnitaryGroup (iterateFrobenius (kl l) l f) 1 := by
    have d : ∀ g : GL (Fin m) (kl l), g ∈ Matrix.GeneralLinearGroup.det.ker ↔ g.val.det = 1 :=
      fun g => by rw [MonoidHom.mem_ker, Units.ext_iff]; rfl
    refine hF.imp (fun e => ?_) fun e => ?_ <;> ext g <;> rw [hN, Subgroup.mem_inf, d, and_comm] <;>
      refine and_congr_right fun _ => (Units.ext_iff (u := F' g) (v := g)).trans ?_ <;> rw [e]
    · rfl
    · have i : (g⁻¹.val.map (iterateFrobenius (kl l) l f))ᵀ *
          (g.val.map (iterateFrobenius (kl l) l f))ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul]; simp
      change (g⁻¹.val.map (iterateFrobenius (kl l) l f))ᵀ = _ ↔ _
      rw [mul_one]
      exact ⟨fun x => mul_eq_one_comm.1 (x ▸ i), fun x => by
        rw [← mul_one (g⁻¹.val.map _)ᵀ, ← x, ← mul_assoc, i, one_mul]⟩
  have S : ResidualImage.Setting l f m (kl l) := by
    let _ : Algebra (ZMod l) (kl l) := ZMod.algebra _ _
    exact ⟨hm, hq, ⟨(IsAlgClosed.lift : GaloisField l (2 * f) →ₐ[ZMod l] kl l).toRingHom⟩⟩
  have n1 : N₀.map (MulAut.conj (1 : GL (Fin m) (kl l))).toMonoidHom = N₀ := by ext; simp
  have fN : Finite N₀ := by
    rcases hN' with rfl | rfl
    · exact S.finite false
    · obtain ⟨Q, hQ⟩ := S.twistedSpecialUnitaryGroup_one_eq_map_conj
      have : Finite (ResidualImage.TwistedSpecialUnitaryGroup (iterateFrobenius (kl l) l f) (ResidualImage.antidiagonalOnes m (kl l))) := S.finite true
      rw [hQ]
      exact Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  exact (ResidualImage.lemma82 l f m (kl l) S N₀ (hN'.imp_right .inl) 1 N₀ fN n1.le (by
    rw [n1, Subgroup.relIndex_self]; exact (Fact.out : l.Prime).one_lt.ne' ∘ Nat.dvd_one.1)).2

theorem mem_center_of_semisimpleSpan_of_commute {N : Subgroup (GL (Fin m) (kl l))} (h : SemisimpleSpan N) {d : GL (Fin m) (kl l)}
    (hd : ∀ g ∈ N, g * d = d * g) : d ∈ Subgroup.center _ := by
  have : ∀ x : Mat m (kl l), x * d.val = d.val * x := fun x => by
    have hx := h.ge (Submodule.mem_top (x := x))
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨g, hg, rfl, -⟩ := hx; exact congrArg Units.val (hd g hg)
    | zero => simp
    | add x y _ _ a b => rw [add_mul, mul_add, a, b]
    | smul a x _ b => rw [smul_mul_assoc, mul_smul_comm, b]
  exact Subgroup.mem_center_iff.2 fun g => Units.ext (this g.val)

theorem comm_sup {A : Type} [Group A] {F N H : Subgroup A} (h : H ≤ F ⊔ Subgroup.center A)
    (h2 : ⁅F, F⁆ ≤ N) : ⁅H, H⁆ ≤ N := Subgroup.commutator_le.2 fun a ha b hb => by
  have a1 := h ha
  have b1 := h hb
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at a1 b1
  obtain ⟨g, hg, z, hz, rfl⟩ := a1
  obtain ⟨g', hg', z', hz', rfl⟩ := b1
  have e : ⁅g * z, g' * z'⁆ = ⁅g, g'⁆ := by
    have c := Subgroup.mem_center_iff.1 hz
    have c' := Subgroup.mem_center_iff.1 hz'
    rw [commutatorElement_def, commutatorElement_def]
    calc _ = g * (z * (g' * z') * z⁻¹) * g⁻¹ * z'⁻¹ * g'⁻¹ := by group
      _ = g * g' * (z' * g⁻¹ * z'⁻¹) * g'⁻¹ := by rw [← c]; group
      _ = _ := by rw [← c']; group
  exact e ▸ h2 (Subgroup.commutator_mem_commutator hg hg')

theorem comm_fix (F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)) :
    ⁅LarsenPink.fix F', LarsenPink.fix F'⁆ ≤ LarsenPink.fix F' ⊓ Matrix.GeneralLinearGroup.det.ker :=
  le_inf (Subgroup.commutator_le_self _) (Subgroup.commutator_le.2 fun a _ b _ => by
    rw [MonoidHom.mem_ker, map_commutatorElement]; exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _))

theorem le_of_normal {A : Type} [Group A] {N H M : Subgroup A} (per : ⁅N, N⁆ = N) (h1 : N ≤ H)
    (h2 : ⁅H, H⁆ ≤ N) (sim : IsSimpleGroup (N ⧸ Subgroup.center N))
    (cen : ∀ d, (∀ g ∈ N, g * d = d * g) → d ∈ Subgroup.center A) (h3 : M ≤ H)
    (hn : ∀ g ∈ H, ∀ h ∈ M, g * h * g⁻¹ ∈ M) (ns : ¬ M ≤ Subgroup.center A) : N ≤ M := by
  have nM : (M.subgroupOf N).Normal := ⟨fun x hx g => hn g (h1 g.2) x hx⟩
  have cm : ∀ a ∈ H, ∀ b ∈ M, ⁅a, b⁆ ∈ M := fun a ha b hb => M.mul_mem (hn a ha b hb) (M.inv_mem hb)
  rcases sim.eq_bot_or_eq_top_of_normal _ (nM.map (QuotientGroup.mk' (Subgroup.center N))
    (QuotientGroup.mk'_surjective _)) with e | e
  · refine absurd (fun d hd => cen d fun g hg => ?_) ns
    have k : ⁅⁅N, M⁆, N⁆ = ⊥ := Subgroup.commutator_eq_bot_iff_le_centralizer.2 (
      Subgroup.commutator_le.2 fun a ha b hb => Subgroup.mem_centralizer_iff.2 fun y hy => by
        have n1 : ⁅a, b⁆ ∈ N := h2 (Subgroup.commutator_mem_commutator (h1 ha) (h3 hb))
        have : (⟨_, n1⟩ : N) ∈ Subgroup.center N := (QuotientGroup.eq_one_iff _).1
          (e.le ⟨⟨_, n1⟩, cm a (h1 ha) b hb, rfl⟩)
        exact congrArg Subtype.val (Subgroup.mem_center_iff.1 this ⟨y, hy⟩))
    have := Subgroup.commutator_commutator_eq_bot_of_rotate k (by rwa [Subgroup.commutator_comm M N])
    rw [per, Subgroup.commutator_eq_bot_iff_le_centralizer] at this
    exact (Subgroup.mem_centralizer_iff.1 (this hg) d hd).symm
  · have k : ⁅(⊤ : Subgroup N), ⊤⁆ ≤ M.subgroupOf N := comm_sup (fun x _ => by
      obtain ⟨y, hy, e2⟩ := e.ge (Subgroup.mem_top (QuotientGroup.mk x : N ⧸ Subgroup.center N))
      have := QuotientGroup.eq.1 e2
      simpa using Subgroup.mul_mem_sup hy this) (Subgroup.commutator_le_self _)
    rw [← per]
    exact Subgroup.commutator_le.2 fun a ha b hb => k (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (⟨a, ha⟩ : N)) (Subgroup.mem_top (⟨b, hb⟩ : N)))

theorem conj_center {A : Type} [Group A] (X : A) {g : A} (h : X * g * X⁻¹ ∈ Subgroup.center A) :
    g ∈ Subgroup.center A := by
  have := Subgroup.mem_center_iff.1 h X⁻¹
  have e : g = X * g * X⁻¹ := by
    calc g = X⁻¹ * (X * g * X⁻¹) * X := by group
      _ = _ := by rw [this]; group
  rwa [e]

theorem BigS.big {S : Set (GL (Fin m) (kl l))} (h : IsBigSimpleModCentre S) : TensorProductLifting.Big S := by
  obtain ⟨f, F', N₀, H, H₁, X, a, b, c, d, e, g, h, i, j, k, -⟩ := h
  exact ⟨f, F', N₀, H, H₁, X, a, b, c, d, e, g, h, i, j, k⟩

end TameTaylorWilesSystems.Ad

namespace TameTaylorWilesSystems
open Ad
theorem adNormal : T.AdNormal := by
  intro m l _ Γ hm
  refine ⟨fun t fin ⟨f, F', N₀, X, hq, hF, hN, a1, a2, per, der, sim, _⟩ => ?_, ?_⟩
  · obtain ⟨r1, r2⟩ := GaloisComparison.step8kl F' N₀ (Γ.map (MulAut.conj X).toMonoidHom) _
      (Nat.pos_of_ne_zero (by rintro rfl; simp at hq)) (by omega) hF hN per der
      (GaloisComparison.irr_of_span N₀ (semisimpleSpan_fixed_inf_ker_det hm hq hF hN))
      (Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)) le_rfl
      (fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)) a1 a2
    exact ⟨f, F', N₀, Γ, _, X, hq, hF, hN, rfl, rfl, fin, r1 ▸ Subgroup.commutator_le_self _, a2,
      (Nat.Prime.coprime_iff_not_dvd Fact.out).1 r2.symm, per, sim⟩
  rintro Γ' Γ'' ⟨f, F', N₀, H, H₁, X, hq, hF, hN, hH, rfl, fin, a1, a2, ix, per, sim⟩ l1 l2 hn ns
  obtain rfl : H = Γ := SetLike.coe_injective hH
  have c1 := comm_sup a2 (hN ▸ comm_fix F' : _ ≤ N₀)
  have k : N₀ ≤ Γ'.map (MulAut.conj X).toMonoidHom := le_of_normal per a1 c1 sim
    (fun d hd => mem_center_of_semisimpleSpan_of_commute (semisimpleSpan_fixed_inf_ker_det hm hq hF hN) hd) (Subgroup.map_mono (l1.trans l2)) (by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
      exact ⟨_, hn g hg h hh, by simp only [map_mul, map_inv]⟩)
    fun e => ns fun g hg => conj_center X (e ⟨g, hg, rfl⟩)
  have k2 := k.trans (Subgroup.map_mono l1)
  refine ⟨?_, f, F', N₀, Γ'', _, X, hq, hF, hN, rfl, rfl,
    Finite.of_injective _ (Subgroup.inclusion_injective l2), k2,
    (Subgroup.map_mono l2).trans a2, fun d => ix ?_, per, sim⟩
  · have := c1.trans k
    rwa [← Subgroup.map_commutator, Subgroup.map_le_map_iff_of_injective (MulAut.conj X).injective] at this
  · rw [← Subgroup.relIndex_mul_relIndex _ _ _ k2 (Subgroup.map_mono l2)]
    exact d.mul_right _
end TameTaylorWilesSystems
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage
open scoped Kronecker

namespace TameTaylorWilesSystems.Ad
variable {k : Type} [Field k] {m c : ℕ}

noncomputable def kroneckerProdHom : GL (Fin m) k × GL (Fin c) k →* GL (Fin (m * c)) k where
  toFun x := kroneckerGLUnequalRank x.1 x.2
  map_one' := by ext1; simp [kroneckerGLUnequalRank, GeneralLinearGroup.kronecker]
  map_mul' x y := by
    simp only [kroneckerGLUnequalRank]
    rw [← map_mul]; congr 1; ext1
    simp [GeneralLinearGroup.kronecker, mul_kronecker_mul]

noncomputable def kM2 (A : Mat m k) (B : Mat c k) : Mat (m * c) k :=
  reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

theorem kroneckerProdHom_val (x : GL (Fin m) k × GL (Fin c) k) : (kroneckerProdHom x).val = kM2 x.1.val x.2.val := rfl

theorem kroneckerMat_mul (A A' : Mat m k) (B B' : Mat c k) : kM2 A B * kM2 A' B' = kM2 (A * A') (B * B') := by
  simp [kM2, mul_kronecker_mul]
theorem kroneckerMat_mul_left_one (A A' : Mat m k) : kM2 (A * A') (1 : Mat c k) = kM2 A 1 * kM2 A' 1 := by
  rw [kroneckerMat_mul, mul_one]
theorem kroneckerMat_mul_inv_left (g : GL (Fin m) k) : kM2 g.val (1 : Mat c k) * kM2 g⁻¹.val 1 = 1 := by
  rw [← kroneckerMat_mul_left_one, Units.mul_inv]; simp [kM2]
theorem kroneckerMat_one : kM2 (1 : Mat m k) (1 : Mat c k) = 1 := by simp [kM2]

def kroneckerBlock (i j : Fin c) (Y : Mat (m * c) k) : Mat m k :=
  of fun a b => Y (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j))

theorem kroneckerBlock_kroneckerMat_mul_mul (i j : Fin c) (A B : Mat m k) (Y : Mat (m * c) k) :
    kroneckerBlock i j (kM2 A 1 * Y * kM2 B 1) = A * kroneckerBlock i j Y * B := by
  ext a b
  simp only [kroneckerBlock, kM2, of_apply, mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply, one_apply]
  simp

omit [Field k] in
theorem kroneckerBlock_ext {Y Y' : Mat (m * c) k} (h : ∀ i j, kroneckerBlock i j Y = kroneckerBlock i j Y') : Y = Y' := by
  ext p q
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective q
  exact congrFun (congrFun (h i j) a) b

theorem kroneckerBlock_one (i j : Fin c) : kroneckerBlock i j (1 : Mat (m * c) k) = if i = j then 1 else 0 := by
  ext a b
  by_cases h : i = j <;> simp [kroneckerBlock, one_apply, h]

theorem kroneckerBlock_kroneckerMat_one_left (i j : Fin c) (W : Mat c k) : kroneckerBlock i j (kM2 (1 : Mat m k) W) = W i j • 1 := by
  ext a b
  simp [kroneckerBlock, kM2, one_apply]

theorem kroneckerBlock_add (i j : Fin c) (Y Y' : Mat (m * c) k) : kroneckerBlock i j (Y + Y') = kroneckerBlock i j Y + kroneckerBlock i j Y' := rfl
theorem kroneckerBlock_sub (i j : Fin c) (Y Y' : Mat (m * c) k) : kroneckerBlock i j (Y - Y') = kroneckerBlock i j Y - kroneckerBlock i j Y' := rfl
theorem kroneckerBlock_smul (i j : Fin c) (a : k) (Y : Mat (m * c) k) : kroneckerBlock i j (a • Y) = a • kroneckerBlock i j Y := rfl

theorem cocycle_kronecker_one_isCoboundary_mod_scalars (hm : 0 < c) (hm' : 0 < m) (N : Subgroup (GL (Fin m) k))
    (h1 : ∀ c : GL (Fin m) k → k, (∀ g ∈ N, ∀ h ∈ N, c (g * h) = c g + c h) → ∀ g ∈ N, c g = 0)
    (h2 : ∀ c : GL (Fin m) k → Mat m k,
      (∀ g ∈ N, ∀ h ∈ N, ∃ a : k, c (g * h) = c g + g.val * c h * g⁻¹.val + a • 1) →
      ∃ X, ∀ g ∈ N, ∃ a : k, c g = g.val * X * g⁻¹.val - X + a • 1)
    (c' : GL (Fin m) k → Mat (m * c) k)
    (hc : ∀ g ∈ N, ∀ h ∈ N, ∃ a : k, c' (g * h) = c' g + kM2 g.val 1 * c' h * kM2 g⁻¹.val 1 + a • 1) :
    ∃ X, ∀ g ∈ N, ∃ a : k, c' g = kM2 g.val 1 * X * kM2 g⁻¹.val 1 - X + a • 1 := by
  classical
  have hb : ∀ g ∈ N, ∀ h ∈ N, ∃ a : k, ∀ i j, kroneckerBlock i j (c' (g * h)) =
      kroneckerBlock i j (c' g) + g.val * kroneckerBlock i j (c' h) * g⁻¹.val + (if i = j then a else 0) • 1 := by
    intro g hg h hh
    obtain ⟨a, ha⟩ := hc g hg h hh
    refine ⟨a, fun i j => ?_⟩
    rw [ha, kroneckerBlock_add, kroneckerBlock_add, kroneckerBlock_kroneckerMat_mul_mul, kroneckerBlock_smul, kroneckerBlock_one]
    split_ifs <;> simp
  choose X hX using fun i j => h2 (fun g => kroneckerBlock i j (c' g)) fun g hg h hh => by
    obtain ⟨a, ha⟩ := hb g hg h hh
    exact ⟨_, ha i j⟩
  choose! A hA using hX
  let o : Fin c := ⟨0, hm⟩
  have hs : ∀ g ∈ N, ∀ h ∈ N, ∃ a : k, ∀ i j, A i j (g * h) =
      A i j g + A i j h + if i = j then a else 0 := by
    intro g hg h hh
    obtain ⟨a, ha⟩ := hb g hg h hh
    refine ⟨a, fun i j => ?_⟩
    have e := ha i j
    rw [hA i j _ (N.mul_mem hg hh), hA i j _ hg, hA i j _ hh] at e
    have e2 : A i j (g * h) • (1 : Mat m k) = (A i j g + A i j h + if i = j then a else 0) • 1 := by
      simp only [_root_.mul_inv_rev, Units.val_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
        mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv] at e
      rw [add_smul, add_smul]
      rw [← sub_eq_zero] at e ⊢
      rw [← e]; abel
    simpa using congrFun (congrFun e2 ⟨0, hm'⟩) ⟨0, hm'⟩
  have z1 : ∀ i j, i ≠ j → ∀ g ∈ N, A i j g • (1 : Mat m k) = 0 := fun i j hij g hg => by
    rw [h1 (A i j) (fun g hg h hh => by
      obtain ⟨a, ha⟩ := hs g hg h hh
      simpa [hij] using ha i j) g hg, zero_smul]
  have z2 : ∀ i, ∀ g ∈ N, A i i g - A o o g = 0 := fun i =>
    h1 (fun g => A i i g - A o o g) fun g hg h hh => by
      obtain ⟨a, ha⟩ := hs g hg h hh
      simp only [ha, if_true]; ring
  let Y : Mat (m * c) k := of fun p q => X (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
    (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
  have hY : ∀ i j, kroneckerBlock i j Y = X i j := fun i j => by
    ext a b; simp only [kroneckerBlock, Y, of_apply, Equiv.symm_apply_apply]
  refine ⟨Y, fun g hg => ⟨A o o g, kroneckerBlock_ext fun i j => ?_⟩⟩
  rw [kroneckerBlock_add, kroneckerBlock_sub, kroneckerBlock_kroneckerMat_mul_mul, kroneckerBlock_smul, kroneckerBlock_one, hY, hA i j g hg]
  split_ifs with e
  · subst e; rw [sub_eq_zero.1 (z2 i g hg)]
  · rw [z1 i j e g hg]; simp

theorem span_kroneckerMat_eq_top (T : Set (Mat m k × Mat c k)) (U : Set (Mat c k)) (hU : Submodule.span k U = ⊤)
    (hT : ∀ u ∈ U, Submodule.span k {x | (x, u) ∈ T} = ⊤) :
    Submodule.span k ((fun x => kM2 x.1 x.2) '' T) = ⊤ := by
  set V := Submodule.span k ((fun x : Mat m k × Mat c k => kM2 x.1 x.2) '' T)
  have h1 : ∀ u ∈ U, ∀ x, kM2 x u ∈ V := fun u hu x => by
    have hx : x ∈ Submodule.span k {x | (x, u) ∈ T} := by rw [hT u hu]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨_, hx, rfl⟩
    | zero => simp [kM2]
    | add x y _ _ a b => rw [kM2, add_kronecker]; exact V.add_mem a b
    | smul a x _ b => rw [kM2, smul_kronecker]; exact V.smul_mem a b
  have h2 : ∀ u x, kM2 x u ∈ V := fun u x => by
    have hu : u ∈ Submodule.span k U := by rw [hU]; trivial
    induction hu using Submodule.span_induction with
    | mem u hu => exact h1 u hu x
    | zero => simp [kM2]
    | add x y _ _ a b => rw [kM2, kronecker_add]; exact V.add_mem a b
    | smul a x _ b => rw [kM2, kronecker_smul]; exact V.smul_mem a b
  rw [eq_top_iff]
  intro Y _
  have : Y = ∑ i, ∑ j, kM2 (kroneckerBlock i j Y) (single i j 1) := kroneckerBlock_ext fun i j => by
    ext a b
    simp [kroneckerBlock, kM2, Matrix.sum_apply, single_apply, ite_and]
  rw [this]
  exact V.sum_mem fun i _ => V.sum_mem fun j _ => h2 _ _

theorem inv_N (N : Subgroup (GL (Fin m) k)) (hm : 0 < m)
    (h1 : ∀ c : GL (Fin m) k → k, (∀ g ∈ N, ∀ h ∈ N, c (g * h) = c g + c h) → ∀ g ∈ N, c g = 0)
    (sp : Submodule.span k ((fun g : GL (Fin m) k => g.val) '' N) = ⊤) (Y : Mat (m * c) k)
    (hY : ∀ n ∈ N, ∃ a : k, kM2 n.val 1 * Y * kM2 n⁻¹.val 1 = Y + a • 1) :
    ∃ W : Mat c k, Y = kM2 1 W := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ⟨0, by ext p; exact absurd p.2 (by simp)⟩
  let p : Fin (m * c) := finProdFinEquiv (⟨0, hm⟩, ⟨0, hc⟩)
  let s : GL (Fin m) k → k := fun n => (kM2 n.val 1 * Y * kM2 n⁻¹.val 1 - Y : Mat (m * c) k) p p
  have hs : ∀ n ∈ N, kM2 n.val 1 * Y * kM2 n⁻¹.val 1 = Y + s n • 1 := fun n hn => by
    obtain ⟨a, ha⟩ := hY n hn
    have : s n = a := by simp only [s, ha]; simp
    rw [this, ha]
  have s0 := h1 s fun g hg h hh => by
    have e : kM2 (g * h).val 1 * Y * kM2 (g * h)⁻¹.val 1 =
        kM2 g.val 1 * (kM2 h.val 1 * Y * kM2 h⁻¹.val 1) * kM2 g⁻¹.val 1 := by
      simp only [Units.val_mul, _root_.mul_inv_rev, kroneckerMat_mul_left_one, mul_assoc]
    rw [hs _ (N.mul_mem hg hh), hs h hh, mul_add, add_mul, hs g hg, mul_smul_comm, smul_mul_assoc,
      mul_one, kroneckerMat_mul_inv_left] at e
    have := congrFun (congrFun e p) p
    simp at this
    linear_combination this
  have cm : ∀ i j, ∀ x : Mat m k, x * kroneckerBlock i j Y = kroneckerBlock i j Y * x := fun i j x => by
    have hx : x ∈ Submodule.span k ((fun g : GL (Fin m) k => g.val) '' N) := by rw [sp]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, hn, rfl⟩ := hx
      have e := congrArg (kroneckerBlock i j) (hs n hn)
      rw [s0 n hn, zero_smul, add_zero, kroneckerBlock_kroneckerMat_mul_mul] at e
      show n.val * _ = _ * n.val
      calc n.val * kroneckerBlock i j Y = n.val * kroneckerBlock i j Y * n⁻¹.val * n.val := by
            rw [mul_assoc _ n⁻¹.val, Units.inv_mul, mul_one]
        _ = _ := by rw [e]
    | zero => simp
    | add x y _ _ a b => rw [add_mul, mul_add, a, b]
    | smul a x _ b => rw [smul_mul_assoc, mul_smul_comm, b]
  choose w hw using fun i j => mem_range_scalar_iff_commute_single'.2 fun a b => cm i j (single a b 1)
  refine ⟨of w, kroneckerBlock_ext fun i j => ?_⟩
  rw [kroneckerBlock_kroneckerMat_one_left, ← hw i j, of_apply, scalar_apply, smul_one_eq_diagonal]

end TameTaylorWilesSystems.Ad
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage
open scoped Kronecker

namespace TameTaylorWilesSystems.Ad
variable {l : ℕ} [Fact l.Prime] {m c : ℕ}

theorem kroneckerMat_one_add_smul_add (A B : Mat c (kl l)) (a : (kl l)) :
    kM2 (1 : Mat m (kl l)) (A + a • 1) + kM2 1 B = kM2 1 (A + B) + a • 1 := by
  refine kroneckerBlock_ext fun i j => ?_
  rw [kroneckerBlock_add, kroneckerBlock_add, kroneckerBlock_smul, kroneckerBlock_kroneckerMat_one_left, kroneckerBlock_kroneckerMat_one_left, kroneckerBlock_kroneckerMat_one_left, kroneckerBlock_one]
  by_cases e : i = j <;> simp [e, add_smul, one_apply] <;> abel

theorem eq_add_smul_of_kroneckerMat_one_eq (hm : 0 < m) {A B : Mat c (kl l)} {s : (kl l)} (h : kM2 (1 : Mat m (kl l)) A = kM2 1 B + s • 1) :
    A = B + s • 1 := by
  ext i j
  have := congrFun (congrFun (congrArg (kroneckerBlock i j) h) ⟨0, hm⟩) ⟨0, hm⟩
  rw [kroneckerBlock_add, kroneckerBlock_smul, kroneckerBlock_kroneckerMat_one_left, kroneckerBlock_kroneckerMat_one_left, kroneckerBlock_one] at this
  by_cases e : i = j <;> simpa [e, one_apply] using this

theorem kroneckerProdHom_conj_kroneckerMat_one (x : GL (Fin m) (kl l) × GL (Fin c) (kl l)) (Z : Mat c (kl l)) :
    (kroneckerProdHom x).val * kM2 1 Z * (kroneckerProdHom x)⁻¹.val = kM2 1 (x.2.val * Z * x.2⁻¹.val) := by
  rw [← map_inv, kroneckerProdHom_val, kroneckerProdHom_val, kroneckerMat_mul, kroneckerMat_mul, mul_one, Prod.fst_inv, Units.mul_inv,
    Prod.snd_inv]

theorem conj_smul {n : ℕ} (g : GL (Fin n) (kl l)) (a : (kl l)) : g.val * (a • 1) * g⁻¹.val = a • 1 := by
  rw [mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv]

theorem Coc.mono {Δ : Type} [Group Δ] {n : ℕ} {ψ : Δ →* GL (Fin n) (kl l)} {Γ Γ' : Subgroup Δ}
    {c' : Δ → Mat n (kl l)} (h : Coc ψ Γ c') (le : Γ' ≤ Γ) : Coc ψ Γ' c' :=
  fun g hg h' hh => h g (le hg) h' (le hh)


noncomputable def G0 (Γ : Subgroup (GL (Fin m) (kl l) × GL (Fin c) (kl l))) : Subgroup (GL (Fin m) (kl l) × GL (Fin c) (kl l)) := Γ ⊓ (MonoidHom.snd _ _).ker

theorem G0_mem {Γ : Subgroup (GL (Fin m) (kl l) × GL (Fin c) (kl l))} {x} : x ∈ G0 Γ ↔ x ∈ Γ ∧ x.2 = 1 := Iff.rfl

theorem map_inl_le_and_not_dvd_relIndex (Γ : Subgroup (GL (Fin m) (kl l) × GL (Fin c) (kl l))) {N H : Subgroup (GL (Fin m) (kl l))} (g1 : ∀ x ∈ Γ, x.1 ∈ H) (hN : ∀ n ∈ N, ((n, 1) : _) ∈ Γ)
    (ind : ¬ l ∣ N.relIndex H) : N.map (MonoidHom.inl _ _) ≤ G0 Γ ∧
      ¬ l ∣ (N.map (MonoidHom.inl _ _)).relIndex (G0 Γ) := by
  have a1 : N.map (MonoidHom.inl _ _) ≤ G0 Γ := by
    rintro _ ⟨n, hn, rfl⟩; exact ⟨hN n hn, rfl⟩
  have a2 : G0 Γ ≤ H.map (MonoidHom.inl (GL (Fin m) (kl l)) (GL (Fin c) (kl l))) := fun x hx =>
    ⟨x.1, g1 x hx.1, Prod.ext rfl hx.2.symm⟩
  refine ⟨a1, fun d => ind ?_⟩
  rw [← Subgroup.relIndex_map_map_of_injective _ _ (f := MonoidHom.inl (GL (Fin m) (kl l)) (GL (Fin c) (kl l)))
    (fun a b h => congrArg Prod.fst h), ← Subgroup.relIndex_mul_relIndex _ _ _ a1 a2]
  exact d.mul_right _

theorem descend (Γ : Subgroup (GL (Fin m) (kl l) × GL (Fin c) (kl l))) {M : Type} [Zero M] (f : GL (Fin m) (kl l) × GL (Fin c) (kl l) → M)
    (h : ∀ x ∈ Γ, ∀ y ∈ Γ, x.2 = y.2 → f x = f y) :
    ∃ F : GL (Fin c) (kl l) → M, ∀ x ∈ Γ, f x = F x.2 := by
  classical
  refine ⟨fun w => if e : ∃ x ∈ Γ, x.2 = w then f e.choose else 0, fun x hx => ?_⟩
  have e : ∃ y ∈ Γ, y.2 = x.2 := ⟨x, hx, rfl⟩
  show _ = dite _ _ _
  rw [dif_pos e]
  exact h _ hx _ e.choose_spec.1 e.choose_spec.2.symm

end TameTaylorWilesSystems.Ad
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage
open scoped Kronecker

namespace TameTaylorWilesSystems.Ad
variable {l : ℕ} [Fact l.Prime] {m c : ℕ}

theorem kroneckerMat_one_add (A B : Mat c (kl l)) : kM2 (1 : Mat m (kl l)) (A + B) = kM2 1 A + kM2 1 B :=
  kroneckerBlock_ext fun i j => by rw [kroneckerBlock_add, kroneckerBlock_kroneckerMat_one_left, kroneckerBlock_kroneckerMat_one_left, kroneckerBlock_kroneckerMat_one_left, Matrix.add_apply, add_smul]
theorem kroneckerMat_one_sub (A B : Mat c (kl l)) : kM2 (1 : Mat m (kl l)) (A - B) = kM2 1 A - kM2 1 B :=
  kroneckerBlock_ext fun i j => by rw [kroneckerBlock_sub, kroneckerBlock_kroneckerMat_one_left, kroneckerBlock_kroneckerMat_one_left, kroneckerBlock_kroneckerMat_one_left, Matrix.sub_apply, sub_smul]
theorem kroneckerMat_one_smul_one (a : (kl l)) : kM2 (1 : Mat m (kl l)) (a • (1 : Mat c (kl l))) = a • 1 :=
  kroneckerBlock_ext fun i j => by
    rw [kroneckerBlock_smul, kroneckerBlock_kroneckerMat_one_left, kroneckerBlock_one]; by_cases e : i = j <;> simp [e, one_apply]
theorem kroneckerProdHom_inl_val (n : GL (Fin m) (kl l)) : (kroneckerProdHom ((n, 1) : GL (Fin m) (kl l) × GL (Fin c) (kl l))).val = kM2 n.val 1 := by
  rw [kroneckerProdHom_val]; rfl
theorem kroneckerProdHom_inl_inv_val (n : GL (Fin m) (kl l)) :
    (kroneckerProdHom ((n, 1) : GL (Fin m) (kl l) × GL (Fin c) (kl l)))⁻¹.val = kM2 n⁻¹.val 1 := by
  rw [← map_inv, kroneckerProdHom_val]; simp

theorem fin0 (Γ : Subgroup (GL (Fin m) (kl l) × GL (Fin c) (kl l))) [Finite Γ] :
    Finite (G0 Γ) := Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)

theorem core_h1 (Γ : Subgroup (GL (Fin m) (kl l) × GL (Fin c) (kl l))) [Finite Γ] (N H : Subgroup (GL (Fin m) (kl l)))
    (U : Subgroup (GL (Fin c) (kl l))) (g1 : ∀ x ∈ Γ, x.1 ∈ H) (g2 : ∀ x ∈ Γ, x.2 ∈ U)
    (gU : ∀ w ∈ U, ∃ x ∈ Γ, x.2 = w) (hN : ∀ n ∈ N, ((n, 1) : _) ∈ Γ) (ind : ¬ l ∣ N.relIndex H)
    (ad1 : ∀ c : GL (Fin m) (kl l) → (kl l), (∀ g ∈ N, ∀ h ∈ N, c (g * h) = c g + c h) → ∀ g ∈ N, c g = 0)
    (u1 : ∀ c : GL (Fin c) (kl l) → (kl l), (∀ g ∈ (U : Set _), ∀ h ∈ (U : Set _),
      c (g * h) = c g + c h) → ∀ g ∈ (U : Set _), c g = 0)
    (f : GL (Fin m) (kl l) × GL (Fin c) (kl l) → (kl l)) (hf : ∀ g ∈ Γ, ∀ h ∈ Γ, f (g * h) = f g + f h) :
    ∀ g ∈ Γ, f g = 0 := by
  obtain ⟨a1, ix⟩ := map_inl_le_and_not_dvd_relIndex Γ g1 hN ind
  have := fin0 Γ
  have z0 := hom_res ix (fun g hg h hh => hf g hg.1 h hh.1) (by
    rintro _ ⟨n, hn, rfl⟩
    exact ad1 (fun n => f (n, 1)) (fun a ha b hb => by
      rw [← hf _ (hN a ha) _ (hN b hb)]; simp) n hn)
  obtain ⟨F, hF⟩ := descend Γ f fun x hx y hy e => by
    have hm : x⁻¹ * y ∈ G0 Γ := G0_mem.2 ⟨mul_mem (inv_mem hx) hy, by simp [e]⟩
    have := hf x hx _ (mul_mem (inv_mem hx) hy)
    rw [mul_inv_cancel_left, z0 _ hm, add_zero] at this
    exact this.symm
  have := u1 F fun w hw w' hw' => by
    obtain ⟨x, hx, rfl⟩ := gU w hw
    obtain ⟨y, hy, rfl⟩ := gU w' hw'
    rw [← hF x hx, ← hF y hy, ← Prod.snd_mul, ← hF _ (mul_mem hx hy), hf x hx y hy]
  exact fun g hg => (hF g hg).trans (this _ (g2 g hg))

theorem core_h2 (Γ : Subgroup (GL (Fin m) (kl l) × GL (Fin c) (kl l))) [Finite Γ] (N H : Subgroup (GL (Fin m) (kl l)))
    (U : Subgroup (GL (Fin c) (kl l))) (g1 : ∀ x ∈ Γ, x.1 ∈ H) (g2 : ∀ x ∈ Γ, x.2 ∈ U)
    (gU : ∀ w ∈ U, ∃ x ∈ Γ, x.2 = w) (hN : ∀ n ∈ N, ((n, 1) : _) ∈ Γ) (ind : ¬ l ∣ N.relIndex H)
    (ad1 : ∀ c : GL (Fin m) (kl l) → (kl l), (∀ g ∈ N, ∀ h ∈ N, c (g * h) = c g + c h) → ∀ g ∈ N, c g = 0)
    (hm : 0 < m) (hc0 : 0 < c)
    (ad2 : ∀ c : GL (Fin m) (kl l) → Mat m (kl l),
      (∀ g ∈ N, ∀ h ∈ N, ∃ a : (kl l), c (g * h) = c g + g.val * c h * g⁻¹.val + a • 1) →
      ∃ X, ∀ g ∈ N, ∃ a : (kl l), c g = g.val * X * g⁻¹.val - X + a • 1)
    (spN : Submodule.span (kl l) ((fun g : GL (Fin m) (kl l) => g.val) '' N) = ⊤)
    (u2 : ∀ c : GL (Fin c) (kl l) → Mat c (kl l),
      (∀ g ∈ (U : Set _), ∀ h ∈ (U : Set _), ∃ a : (kl l), c (g * h) = c g + g.val * c h * g⁻¹.val + a • 1) →
      ∃ X, ∀ g ∈ (U : Set _), ∃ a : (kl l), c g = g.val * X * g⁻¹.val - X + a • 1)
    (c' : GL (Fin m) (kl l) × GL (Fin c) (kl l) → Mat (m * c) (kl l)) (hc : Coc kroneckerProdHom Γ c') : Cob kroneckerProdHom Γ c' := by
  classical
  obtain ⟨a1, ix⟩ := map_inl_le_and_not_dvd_relIndex Γ g1 hN ind
  have := fin0 Γ
  have s1 : Cob kroneckerProdHom (N.map (MonoidHom.inl _ _)) c' := by
    obtain ⟨X, hX⟩ := cocycle_kronecker_one_isCoboundary_mod_scalars hc0 hm N ad1 ad2 (fun n => c' (n, 1)) fun g hg h hh => by
      obtain ⟨a, ha⟩ := hc _ (hN g hg) _ (hN h hh)
      refine ⟨a, ?_⟩
      rw [← kroneckerProdHom_inl_val, ← kroneckerProdHom_inl_inv_val, ← ha]; simp
    refine ⟨X, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨a, ha⟩ := hX n hn
    exact ⟨a, by rw [MonoidHom.inl_apply, kroneckerProdHom_inl_val, kroneckerProdHom_inl_inv_val]; exact ha⟩
  obtain ⟨X, hX⟩ := cob_res ix (hc.mono inf_le_left) s1
  refine Cob.of_sub (X := X) ?_
  set d := fun g => c' g - ((kroneckerProdHom g).val * X * (kroneckerProdHom g)⁻¹.val - X) with hd'
  have hd : Coc kroneckerProdHom Γ d := hc.sub X
  have hd0 : ∀ h ∈ G0 Γ, ∃ b : (kl l), d h = b • 1 := fun h hh => by
    obtain ⟨a, ha⟩ := hX h hh
    exact ⟨a, by simp only [hd', ha]; abel⟩
  have key5 : ∀ γ ∈ Γ, ∀ h ∈ G0 Γ, ∃ s : (kl l), d (γ * h) = d γ + s • 1 := fun γ hγ h hh => by
    obtain ⟨a, ha⟩ := hd γ hγ h hh.1
    obtain ⟨b, hb⟩ := hd0 h hh
    exact ⟨b + a, by rw [ha, hb, conj_smul, add_smul, add_assoc]⟩
  have inv : ∀ γ ∈ Γ, ∃ W, d γ = kM2 1 W := fun γ hγ => inv_N N hm ad1 spN (d γ) fun n hn => by
    obtain ⟨a, e1⟩ := hd _ (hN n hn) γ hγ
    obtain ⟨b, hb⟩ := hd0 _ (G0_mem.2 ⟨hN n hn, rfl⟩)
    have mem : γ⁻¹ * (n, 1) * γ ∈ G0 Γ := G0_mem.2 ⟨mul_mem (mul_mem (inv_mem hγ) (hN n hn)) hγ, by simp⟩
    obtain ⟨s, e2⟩ := key5 γ hγ _ mem
    rw [show γ * (γ⁻¹ * (n, 1) * γ) = (n, 1) * γ by group] at e2
    rw [kroneckerProdHom_inl_val, kroneckerProdHom_inl_inv_val] at e1
    refine ⟨s - b - a, ?_⟩
    calc _ = (b • 1 + kM2 n.val 1 * d γ * kM2 n⁻¹.val 1 + a • 1) - b • 1 - a • 1 := by abel
      _ = d γ + s • 1 - b • 1 - a • 1 := by rw [← hb, ← e1, e2]
      _ = _ := by rw [sub_smul, sub_smul]; abel
  choose! W hW using inv
  let Wd : GL (Fin c) (kl l) → Mat c (kl l) := fun w => if e : ∃ x ∈ Γ, x.2 = w then W e.choose else 0
  have rel : ∀ γ ∈ Γ, ∃ s : (kl l), W γ = Wd γ.2 + s • 1 := fun γ hγ => by
    have e : ∃ x ∈ Γ, x.2 = γ.2 := ⟨γ, hγ, rfl⟩
    obtain ⟨h1, h2⟩ := e.choose_spec
    have mem : e.choose⁻¹ * γ ∈ G0 Γ := G0_mem.2 ⟨mul_mem (inv_mem h1) hγ, by simp [h2]⟩
    obtain ⟨s, hs⟩ := key5 _ h1 _ mem
    rw [mul_inv_cancel_left, hW _ hγ, hW _ h1] at hs
    refine ⟨s, ?_⟩
    show _ = dite _ _ _ + _
    rw [dif_pos e]
    exact eq_add_smul_of_kroneckerMat_one_eq hm hs
  obtain ⟨Z, hZ⟩ := u2 Wd fun w hw w' hw' => by
    obtain ⟨x, hx, rfl⟩ := gU w hw
    obtain ⟨y, hy, rfl⟩ := gU w' hw'
    obtain ⟨a, e⟩ := hd x hx y hy
    rw [hW _ (mul_mem hx hy), hW _ hx, hW _ hy, kroneckerProdHom_conj_kroneckerMat_one, ← kroneckerMat_one_add] at e
    have e := eq_add_smul_of_kroneckerMat_one_eq hm e
    obtain ⟨s1, r1⟩ := rel _ (mul_mem hx hy)
    obtain ⟨s2, r2⟩ := rel _ hx
    obtain ⟨s3, r3⟩ := rel _ hy
    rw [r1, r2, r3, mul_add, add_mul, conj_smul, Prod.snd_mul] at e
    refine ⟨s2 + s3 + a - s1, ?_⟩
    rw [← sub_eq_zero] at e ⊢
    rw [← e]; simp only [sub_smul, add_smul]; abel
  refine ⟨kM2 1 Z, fun γ hγ => ?_⟩
  obtain ⟨s, r⟩ := rel γ hγ
  obtain ⟨a, ha⟩ := hZ _ (g2 γ hγ)
  refine ⟨a + s, ?_⟩
  rw [hW γ hγ, r, ha, kroneckerProdHom_conj_kroneckerMat_one, kroneckerMat_one_add, kroneckerMat_one_add, kroneckerMat_one_sub, kroneckerMat_one_smul_one, kroneckerMat_one_smul_one, add_smul]
  abel
end TameTaylorWilesSystems.Ad

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems
open Ad

def imS {M : Type} [Group M] (H₀ : Subgroup G) (r : G → M) (hr : IsHom H₀ r) : Subgroup M where
  carrier := r '' H₀
  one_mem' := ⟨1, H₀.one_mem, hr.one⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, H₀.mul_mem ha hb, hr a ha b hb⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, H₀.inv_mem ha, hr.inv ha⟩

theorem _root_.AutomorphyLiftingStatement.IsHom.prod' {M M' : Type} [Monoid M] [Monoid M'] {H₀ : Subgroup G} {r : G → M} {u : G → M'}
    (hr : IsHom H₀ r) (hu : IsHom H₀ u) : IsHom H₀ fun g => (r g, u g) :=
  fun a ha b hb => Prod.ext (hr a ha b hb) (hu a ha b hb)

theorem as_empty {n l : ℕ} [Fact l.Prime] [IsEmpty (Fin n)] (S : Set (GL (Fin n) (kl l)))
    (hS : S.Nonempty) : IsAdequateSpanning S := by
  have ss : ∀ x y : GL (Fin n) (kl l), x = y := fun x y => Units.ext (Subsingleton.elim _ _)
  have e : S = ((⊤ : Subgroup (GL (Fin n) (kl l))) : Set _) := by
    obtain ⟨a, ha⟩ := hS
    ext x; simp only [Subgroup.coe_top, Set.mem_univ, iff_true]; exact ss a x ▸ ha
  have : Finite (⊤ : Subgroup (GL (Fin n) (kl l))) := Finite.of_injective (fun _ => ()) fun x y _ =>
    Subtype.ext (ss _ _)
  refine ⟨⊤, e.symm, this, ⟨fun c hc g hg => ?_, fun c hc => ⟨0, fun g _ => ⟨0, Subsingleton.elim _ _⟩⟩,
    fun V hV => absurd (Subsingleton.elim V ⊥) hV⟩, Subsingleton.elim _ _⟩
  have := hc g hg g hg
  rw [ss (g * g) g] at this
  simpa using this

theorem adTens : T.AdTens := by
  classical
  intro m c l _ H₀ K r u hm ho hr hu hB hU hKH hn hns ⟨V, sV, hV⟩
  have hl : l.Prime := Fact.out
  obtain ⟨N, H, hH, fH, le, ind, per, ⟨ad1, ad2, -⟩, cp⟩ := TensorProductLifting.big_struct hm ho (BigS.big hB)
  obtain ⟨U, hUs, fU, ⟨u1, u2, -⟩, usp⟩ := hU
  rw [← hUs] at u1 u2 usp
  have m0 : 0 < m := by omega
  rcases Nat.eq_zero_or_pos c with rfl | c0
  · haveI : IsEmpty (Fin (m * 0)) := by rw [mul_zero]; infer_instance
    have as := as_empty (kroneckerRep₃ r u '' H₀) ⟨_, 1, H₀.one_mem, rfl⟩
    exact ⟨as, irr_of_as as⟩
  let Γ := imS H₀ _ (hr.prod' hu)
  have g1 : ∀ x ∈ Γ, x.1 ∈ H := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← SetLike.mem_coe, hH]; exact ⟨a, ha, rfl⟩
  have g2 : ∀ x ∈ Γ, x.2 ∈ U := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← SetLike.mem_coe, hUs]; exact ⟨a, ha, rfl⟩
  have gU : ∀ w ∈ U, ∃ x ∈ Γ, x.2 = w := fun w hw => by
    rw [← SetLike.mem_coe, hUs] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  let RK := imS K r (hr.mono hKH)
  have hB' : IsBigSimpleModCentre (H : Set (GL (Fin m) (kl l))) := by rw [hH]; exact hB
  have k1 := ((adNormal m l H hm).2 RK RK hB' le_rfl (by
    rintro _ ⟨g, hg, rfl⟩; rw [← SetLike.mem_coe, hH]; exact ⟨g, hKH hg, rfl⟩) (by
    intro g hg h hh
    rw [← SetLike.mem_coe, hH] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    obtain ⟨b, hb, rfl⟩ := hh
    exact ⟨a * b * a⁻¹, hn a ha b hb, by
      rw [hr _ (H₀.mul_mem ha (hKH hb)) _ (H₀.inv_mem ha), hr _ ha _ (hKH hb), hr.inv ha]⟩) (by
    obtain ⟨h0, hk0, hns0⟩ := hns
    exact fun h => hns0 (h ⟨h0, hk0, rfl⟩))).1
  have hNK : N ≤ RK := by
    rw [← per]; exact (Subgroup.commutator_mono le le).trans k1
  let ΓK := imS K _ ((hr.prod' hu).mono hKH)
  have hN : ∀ n ∈ N, ((n, 1) : _) ∈ Γ := fun n hn => by
    have := TensorProductLifting.perfect_le ΓK N V (hU := sV) per (fun n hn => by
      obtain ⟨g, hg, rfl⟩ := hNK hn
      exact ⟨u g, g, hg, rfl⟩) (by rintro _ ⟨g, hg, rfl⟩; exact hV g hg) n hn
    obtain ⟨g, hg, e⟩ := this
    exact ⟨g, hKH hg, e⟩
  have fΓ : Finite Γ := Finite.of_injective
    (fun x : Γ => ((⟨x.1.1, g1 _ x.2⟩ : H), (⟨x.1.2, g2 _ x.2⟩ : U))) fun x y e =>
      Subtype.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
  let T := Γ.map kroneckerProdHom
  have hT : (T : Set _) = kroneckerRep₃ r u '' H₀ := by
    rw [Subgroup.coe_map]; exact Set.image_image _ (fun g => (r g, u g)) _
  have fT : Finite T := Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  have mT : ∀ x ∈ Γ, kroneckerProdHom x ∈ T := fun x hx => ⟨x, hx, rfl⟩
  have spN : Submodule.span (kl l) ((fun g : GL (Fin m) (kl l) => g.val) '' N) = ⊤ :=
    eq_top_mono (Submodule.span_mono (by
      rintro _ ⟨n, hn, n', hn', rfl, -⟩
      exact ⟨n * 1 * n', N.mul_mem (N.mul_mem hn N.one_mem) hn', rfl⟩)) (cp 1 (le N.one_mem))
  have as : IsAdequateSpanning (T : Set (GL (Fin (m * c)) (kl l))) := by
    refine as_of T (fun f hf g hg => ?_) (fun f hf => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := hg
      exact core_h1 Γ N H U g1 g2 gU hN ind ad1 u1 (f ∘ kroneckerProdHom) (fun a ha b hb => by
        simp only [Function.comp, map_mul]; exact hf _ (mT a ha) _ (mT b hb)) x hx
    · obtain ⟨X, hX⟩ := core_h2 Γ N H U g1 g2 gU hN ind ad1 m0 c0 ad2 spN u2 (f ∘ kroneckerProdHom)
        fun a ha b hb => by
          obtain ⟨z, hz⟩ := hf _ (mT a ha) _ (mT b hb)
          exact ⟨z, by simpa [Function.comp, map_mul] using hz⟩
      refine ⟨X, fun g hg => ?_⟩
      obtain ⟨x, hx, rfl⟩ := hg
      simpa using hX x hx
    · have hs := span_kroneckerMat_eq_top
        {y : Mat m (kl l) × Mat c (kl l) | ∃ x ∈ Γ, (x.1.val, x.2.val) = y ∧ ¬ l ∣ orderOf x.1 ∧
          ¬ l ∣ orderOf x.2} _ usp ?_
      · refine eq_top_mono (Submodule.span_mono ?_) hs
        rintro _ ⟨_, ⟨x, hx, rfl, o1, o2⟩, rfl⟩
        refine ⟨kroneckerProdHom x, mT x hx, rfl, fun d => ?_⟩
        have : orderOf (kroneckerProdHom x) ∣ orderOf x.1 * orderOf x.2 := orderOf_dvd_of_pow_eq_one (by
          rw [← map_pow]
          convert map_one kroneckerProdHom
          exact Prod.ext (by simp [pow_mul, pow_orderOf_eq_one])
            (by simp [pow_mul', pow_orderOf_eq_one]))
        exact (hl.dvd_mul.1 (d.trans this)).elim o1 o2
      · rintro _ ⟨w, hw, rfl, ow⟩
        obtain ⟨x, hx, rfl⟩ := gU w hw
        refine eq_top_mono (Submodule.span_mono ?_) (cp x.1 (g1 x hx))
        rintro _ ⟨n, hn, n', hn', rfl, hg⟩
        have mem : ((n, 1) * x * (n', 1) : _) ∈ Γ := Γ.mul_mem (Γ.mul_mem (hN n hn) hx) (hN n' hn')
        refine ⟨_, mem, by simp, ?_, by simpa using ow⟩
        have o := GaloisComparison.not_dvd_order _ (ord_ne (g1 _ mem)) (hg.semisimple)
        simpa using o
  rw [hT] at as
  exact ⟨as, irr_of_as as⟩

end TameTaylorWilesSystems
end
