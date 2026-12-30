import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Setting
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.ProbeConstruction
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.BoundsAlgebra
namespace ArtinSoluble.G.Fld
open R Filter
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {L L' M : LimitField p} {u v w : Place p} {g x : 𝔾 p} {F : Set (Place p)}

theorem sy {H : Subgroup (𝔾 p)} (h : v ∈ w.prime H) : w ∈ v.prime H := Place.prime_eq_of_mem h ▸ w.mem_prime_self H
theorem tr {H : Subgroup (𝔾 p)} (h : u ∈ v.prime H) (k : v ∈ w.prime H) : u ∈ w.prime H := Place.prime_eq_of_mem k ▸ h
theorem up (le : L' ≤ L) (h : v ∈ w.prime L') : v ∈ w.prime L := let ⟨g, hg, e⟩ := h; ⟨g, le hg, e⟩
theorem char_eq {H : Subgroup (𝔾 p)} (h : v ∈ w.prime H) : w.char = v.char := by obtain ⟨g, -, rfl⟩ := h; simp

def NormalisesLimitField (L : LimitField p) (g : 𝔾 p) : Prop := ∀ x, g * x * g⁻¹ ∈ L.toSubgroup ↔ x ∈ L.toSubgroup
theorem nm (h : IsGaloisExt L.toSubgroup L') (hg : g ∈ L) : NormalisesLimitField L' g := fun x =>
  ⟨fun k => by simpa [mul_assoc] using h.conj_mem _ (inv_mem hg) _ k, h.conj_mem g hg x⟩
theorem NormalisesLimitField.prime (h : NormalisesLimitField L g) (k : v ∈ w.prime L) : g • v ∈ (g • w).prime L := by
  obtain ⟨x, hx, rfl⟩ := k; exact ⟨_, (h x).2 hx, by simp [mul_smul]⟩
theorem le_iff {A B A' B' : Subgroup (𝔾 p)} (h : ∀ x, g * x * g⁻¹ ∈ A' ↔ x ∈ A) (k : ∀ x, g * x * g⁻¹ ∈ B' ↔ x ∈ B) : A' ≤ B' ↔ A ≤ B := by
  rw [Place.Aux.eq_map h, Place.Aux.eq_map k, Subgroup.map_le_map_iff_of_injective (MulAut.conj g).injective]
theorem NormalisesLimitField.I_le (h : NormalisesLimitField L g) : (g • w).I ≤ L ↔ w.I ≤ L := le_iff (fun _ => Place.conj_mem_I_smul) h
theorem NormalisesLimitField.unram (h : NormalisesLimitField L g) (k : NormalisesLimitField L' g) : (g • w).Unram L L' ↔ w.Unram L L' :=
  le_iff (g := g) (fun x => and_congr Place.conj_mem_I_smul (h x)) k
theorem NormalisesLimitField.split (h : NormalisesLimitField L g) (k : NormalisesLimitField L' g) : (g • w).Split L L' ↔ w.Split L L' :=
  le_iff (g := g) (fun x => and_congr Place.conj_mem_D_smul (h x)) k
theorem NormalisesLimitField.deg (h : NormalisesLimitField L g) (k : NormalisesLimitField L' g) : deg L L' (g • w) = deg L L' w :=
  (congrArg₂ Subgroup.relIndex (Place.Aux.eq_map k) (Place.Aux.eq_map (g := g) (K := w.D ⊓ L) (L := (g • w).D ⊓ L)
    fun x => and_congr Place.conj_mem_D_smul (h x))).trans (Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective)

theorem normal (h : IsGaloisExt L.toSubgroup L') : (L'.toSubgroup.subgroupOf L).Normal := ⟨fun x hx g => h.conj_mem g g.2 x hx⟩
theorem pow_idx (h : IsGaloisExt L.toSubgroup L') (hg : g ∈ L) : g ^ L'.toSubgroup.relIndex L ∈ L' :=
  have := normal h; (L'.toSubgroup.subgroupOf L).pow_index_mem ⟨g, hg⟩
theorem of_sq (h : IsGaloisExt L.toSubgroup L') (o : Odd (L'.toSubgroup.relIndex L)) (hg : g ∈ L) (s : g * g ∈ L') : g ∈ L' :=
  Setting.Aux.mem_of_sq_mem L'.toSubgroup o (pow_idx h hg) s
theorem pExt (h : IsGaloisExt L.toSubgroup L') (e : ∃ k, L'.toSubgroup.relIndex L = p ^ k) : IsGalPExt p L.toSubgroup L' :=
  ⟨L'.isOpen, h.le, h.conj_mem, e.imp fun _ e _ hg => by rw [← e]; exact pow_idx h hg⟩
theorem deg_dvd (h : IsGaloisExt L.toSubgroup L') (w) : deg L L' w ∣ L'.toSubgroup.relIndex L := by
  have := normal h
  rw [deg, ← Subgroup.relIndex_subgroupOf (L := L.toSubgroup) inf_le_right]; exact Subgroup.relIndex_dvd_index_of_normal _ _

theorem corr (h : IsGaloisExt L.toSubgroup L') : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : L.toSubgroup →* Q),
    Function.Surjective π ∧ (∀ x, π x = 1 ↔ x.1 ∈ L') ∧ ∃ m : Subgroup Q → LimitField p,
      (∀ H x, x ∈ m H ↔ ∃ y, π y ∈ H ∧ y.1 = x) ∧ (∀ H H', (m H).toSubgroup.relIndex (m H') = H.relIndex H') ∧
      StrictMono m ∧ m ⊥ = L' ∧ m ⊤ = L ∧ ∀ M, L' ≤ M → M ≤ L → ∃ H, m H = M ∧ ∀ x, π x ∈ H ↔ x.1 ∈ M := by
  have := normal h
  let π := QuotientGroup.mk' (L'.toSubgroup.subgroupOf L)
  have s : Function.Surjective π := QuotientGroup.mk'_surjective _
  have k : π.ker = L'.toSubgroup.subgroupOf L := QuotientGroup.ker_mk' _
  have bot : ((⊥ : Subgroup _).comap π).map L.toSubgroup.subtype = L' := by
    rw [MonoidHom.comap_bot, k, Subgroup.map_subgroupOf_eq_of_le h.le]
  refine ⟨_, _, inferInstance, π, s, fun x => QuotientGroup.eq_one_iff x, fun H => ⟨(H.comap π).map L.toSubgroup.subtype,
    Subgroup.isOpen_mono (bot.ge.trans (Subgroup.map_mono (Subgroup.comap_mono bot_le))) L'.isOpen⟩, fun _ _ => .rfl, fun H H' => ?_,
    fun H H' l => Subgroup.map_subtype_lt_map_subtype.2 ((Subgroup.comap_lt_comap_of_surjective s).2 l),
    OpenSubgroup.toSubgroup_injective bot, OpenSubgroup.toSubgroup_injective ?_, fun M a b => ?_⟩
  · dsimp only
    rw [Subgroup.relIndex_map_map_of_injective _ _ (Subgroup.subtype_injective _), Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective s]
  · dsimp only; rw [Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · have e := Subgroup.comap_map_eq_self (f := π) (H := M.toSubgroup.subgroupOf L) (k.le.trans fun _ hx => a hx)
    refine ⟨(M.toSubgroup.subgroupOf L).map π, OpenSubgroup.toSubgroup_injective ?_, SetLike.ext_iff.1 e⟩
    dsimp only; rw [e]; exact Subgroup.map_subgroupOf_eq_of_le b

theorem ind {P : LimitField p → Prop} (L : LimitField p) (h : ∀ L, (∀ M, L < M → P M) → P L) : P L :=
  (measure fun L : LimitField p => L.toSubgroup.index).wf.induction L fun L ih => h L fun M l =>
    ih M (Subgroup.index_strictAnti (H := L.toSubgroup) (K := M.toSubgroup) l)

theorem reached_of (h : Reached D L) (hU : IsGalPExt p L.toSubgroup L') (h1 : L' ≤ M) (h2 : M ≤ L) (n : ¬ M ≤ D.K1) : Reached D M := by
  obtain ⟨Q, _, _, π, s, k, m, mem, idx, mono, -, top, all⟩ := corr ⟨hU.le, hU.conj_mem⟩
  have hQ : IsPGroup p Q := s.forall.2 fun x => hU.pow_mem.imp fun n hn => by rw [← map_pow, k]; exact hn _ x.2
  induction M using ind with | h M ih => ?_
  obtain ⟨H, rfl, -⟩ := all M h1 h2
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 (hQ.to_subgroup H)
  obtain ⟨_ | b, hb⟩ := hQ.index H
  · rwa [Subgroup.index_eq_one.1 hb, top]
  obtain ⟨H', c, le⟩ := Sylow.exists_subgroup_card_pow_succ ⟨p ^ b, by rw [← H.card_mul_index, ha, hb]; ring⟩ ha
  have e : H.relIndex H' = p := by
    simpa [Subgroup.relIndex_bot_left, ha, c, pow_succ, hp.out.ne_zero] using Subgroup.relIndex_mul_relIndex ⊥ H H' bot_le le
  have lt := mono (le.lt_of_not_ge fun l => hp.out.ne_one (e.symm.trans (Subgroup.relIndex_eq_one.2 l)))
  have nor : (H.subgroupOf H').Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [c, hp.out.pow_minFac (by omega)]; exact e)
  refine .step (ih _ lt (h1.trans lt.le) ((mono.monotone le_top).trans top.le) fun l => n (lt.le.trans l)) ⟨lt.le, fun g hg x hx => ?_⟩ ((idx _ _).trans e) n
  obtain ⟨g, a, rfl⟩ := (mem _ _).1 hg
  obtain ⟨x, b, rfl⟩ := (mem _ _).1 hx
  exact (mem _ _).2 ⟨g * x * g⁻¹, by rw [map_mul, map_mul, map_inv]; exact nor.conj_mem ⟨_, le b⟩ b ⟨_, a⟩, rfl⟩

theorem reached_Kω (h1 : D.N ≤ L) (h2 : L ≤ D.Kω) (n : ¬ L ≤ D.K1) : Reached D L :=
  let ⟨U, hU, le⟩ := exists_isGalPExt_subset (p := p) (H := D.Kω.toSubgroup) D.Kω.isOpen L.isOpen h1
  reached_of (L' := ⟨U, hU.isOpen⟩) .Kω hU le h2 n

theorem not_le_K1 (h : ∃ g ∈ L, D.rot g = 1) : ¬ L ≤ D.K1 := fun l =>
  let ⟨_, hg, e⟩ := h; one_ne_zero (e.symm.trans (D.mem_K1.1 (l hg)).2)
theorem two_ne (D : Setting p) : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact D.p_ne_two)
theorem rot_comm (hg : g ∈ D.F) (o : D.ω g = -1) (hx : x ∈ D.Kω) : D.rot (g * x * g⁻¹ * x⁻¹) = -2 * D.rot x := by
  have := D.rot_mul_Kω (mul_mem (D.conj_mem_Kω hg hx) (inv_mem hx)) (D.K_le_F (D.Kω_le_K hx))
  rw [inv_mul_cancel_right, D.rot_conj hg hx, o] at this
  push_cast at this; linear_combination -this

theorem ok (h : Reached D L) : L ≤ D.K ∧ D.N ≤ L ∧ (L ≤ D.Kω ∧ ¬ L ≤ D.K1 ∨ ∀ s ∈ D.K, s * s ∈ D.N → s ∈ L) := by
  induction h with
  | K => exact ⟨le_rfl, D.N_le_K, .inr fun _ h _ => h⟩
  | Kω => exact ⟨D.Kω_le_K, D.N_le_Kω, .inl ⟨le_rfl, not_le_K1 (D.rot_surj 1)⟩⟩
  | step _ g e n ih =>
    have N := D.N_le_of_isGalPExt ih.2.1 (pExt g ⟨1, by simpa using e⟩)
    exact ⟨fun _ h => ih.1 (g.le h), N, ih.2.2.imp (fun h => ⟨fun _ k => h.1 (g.le k), n⟩)
      fun h s a b => of_sq g (by rw [e]; exact D.p_odd) (h s a b) (N b)⟩

theorem nm_c_of_isFld (h : IsFld D L) : NormalisesLimitField L D.c := fun x => ⟨fun k =>
  (Place.Aux.conj_iff ((ok h.1).2.1 D.c_sq) x).1 (by simpa [mul_assoc] using h.conj_mem _ k), h.conj_mem x⟩
theorem cc (h : IsFld D L) (w : Place p) : D.c • D.c • w ∈ w.prime L := ⟨_, (ok h.1).2.1 D.c_sq, mul_smul _ _ _⟩
theorem nm_of_mem_Kc₂ (hg : g ∈ D.Kc) : NormalisesLimitField D.K g := nm D.K_galois (D.basicData_Kc_le_F hg)
theorem nm_of_mem_Kc (hg : g ∈ D.Kc) : NormalisesLimitField D.K1 g := nm (L := D.F) ⟨D.K1_le_K.trans D.K_le_F, fun _ h _ => D.conj_mem_K1 h⟩ (D.basicData_Kc_le_F hg)

theorem sq_mem (hg : g ∈ D.Kc) : g * g ∈ D.Kω := by
  refine D.mem_Kω.2 ⟨(D.mem_Kc.1 hg).elim (fun h => mul_mem h h) fun h => ?_, by simp⟩
  simpa [mul_assoc] using mul_mem (mul_mem (D.conj_mem_K D.c_mem_F h) (show _ ∈ D.K from D.N_le_K D.c_sq)) h

theorem layer_step {B B' : D.Layer} (lt : B'.U < B.U) : ∃ A : D.Layer, B'.U < A.U ∧ A.U ≤ B.U ∧ B'.U.toSubgroup.relIndex A.U = p := by
  obtain ⟨Q, _, _, π, s, k, m, mem, idx, mono, bot, -, all⟩ := corr (L := D.Kc) (L' := B'.U) ⟨B'.le_K.trans D.setting_le_conjugationFixedField, B'.conj_mem⟩
  have : ∀ A : D.Layer, B'.U ≤ A.U → ∃ H : Subgroup Q, H.Normal ∧ m H = A.U ∧ ∀ x, π x ∈ H ↔ x.1 ∈ A.U := fun A l =>
    (all _ l (A.le_K.trans D.setting_le_conjugationFixedField)).imp fun H h => ⟨⟨s.forall.2 fun x hx => s.forall.2 fun g => by
      rw [← map_inv, ← map_mul, ← map_mul, h.2]; exact A.conj_mem g g.2 x ((h.2 x).1 hx)⟩, h⟩
  obtain ⟨P, _, -, hP⟩ := this ⊤ B'.le_Kω
  obtain ⟨N, _, eN, hN⟩ := this B lt.le
  have le : N ≤ P := s.forall.2 fun x hx => (hP x).2 (B.le_Kω ((hN x).1 hx))
  have pP : IsPGroup p P := Subtype.forall.2 <| s.forall.2 fun x hx => (Setting.Layer.isGalPExt (le_top (a := B'))).pow_mem.imp
    fun n hn => Subtype.ext ((map_pow π x _).symm.trans ((k _).2 (hn _ ((hP x).1 hx))))
  obtain ⟨x, hx, x1, -, ev⟩ := Bounds.exists_central_eigen P N pP le (fun e => lt.ne (by rw [← eN, e, bot]))
    (s.forall.2 fun g => by rw [← map_mul, hP]; exact sq_mem g.2)
  obtain ⟨j, o⟩ : ∃ j : ℕ, orderOf (x ^ j) = p := ⟨_, orderOf_pow_orderOf_div (orderOf_pos x).ne' (by
    simpa [x1] using (pP.to_le (Subgroup.zpowers_le.2 (le hx))).card_eq_or_dvd)⟩
  have l1 : B'.U < m (.zpowers (x ^ j)) := bot.ge.trans_lt (mono (Subgroup.zpowers_ne_bot.2 fun e => hp.out.ne_one (by rw [← o, e, orderOf_one])).bot_lt)
  have l2 : m (.zpowers (x ^ j)) ≤ B.U := (mono.monotone (Subgroup.zpowers_le.2 (pow_mem hx j))).trans eN.le
  refine ⟨⟨_, l2.trans B.le_Kω, fun _ h => l1.le (B'.N_le h), fun g hg y hy => ?_, fun w a b _ h => l1.le (B'.unram w a b h)⟩, l1, l2, ?_⟩
  · obtain ⟨y, ⟨n, e⟩, rfl⟩ := (mem _ _).1 hy
    refine (mem _ _).2 ⟨⟨g, hg⟩ * y * ⟨g, hg⟩⁻¹, ?_, rfl⟩
    rw [map_mul, map_mul, map_inv, ← e, ← conj_zpow, ← conj_pow]
    rcases ev (π ⟨g, hg⟩) with e | e <;> simp [e]
  · dsimp only; rw [← bot, idx, Subgroup.relIndex_bot_left, Nat.card_zpowers, o]

theorem real_galois (h : RealExt D L L') : IsGaloisExt L.toSubgroup L' :=
  ⟨h.le, fun g hg x hx => by simpa using mul_mem (h.comm g hg x (h.le hx)) (show x ∈ L' from hx)⟩

theorem exists_order {C : Ctx D} {η : C.UnitValuedFunctions} (mul : ∀ g ∈ L, ∀ h ∈ L, η (g * h) = η g * η h) (ker : ∀ g ∈ L, η g = 1 ↔ g ∈ L') :
    ∃ g ∈ L, orderOf (η g) = L'.toSubgroup.relIndex L := by
  let f : L.toSubgroup →* C.Oˣ := .mk' (fun g => η g) fun g h => mul g g.2 h h.2
  have e : Nat.card f.range = L'.toSubgroup.relIndex L := (Subgroup.index_ker f).symm.trans (congrArg _ (Subgroup.ext fun g => ker g g.2))
  have : Finite f.range := Nat.finite_of_card_ne_zero (e ▸ Subgroup.FiniteIndex.index_ne_zero)
  obtain ⟨x, h⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := f.range)
  obtain ⟨g, k⟩ := x.2
  exact ⟨g, g.2, by rw [← e, ← h, ← Subgroup.orderOf_coe, ← k]; rfl⟩

theorem dual {C : Ctx D} {η : C.UnitValuedFunctions} (mul : ∀ g ∈ L, ∀ h ∈ L, η (g * h) = η g * η h) (ker : ∀ g ∈ L, η g = 1 ↔ g ∈ L')
    (h : Reached D L) (h' : Reached D L') (le : L' ≤ L) (d : (L = D.K ∧ L' = D.Kω) ∨ ∃ k, L'.toSubgroup.relIndex L = p ^ k)
    {n : ℕ} (e : L'.toSubgroup.relIndex L = n) : C.Dual L L' fun j : Fin n => η ^ (j : ℕ) := by
  obtain ⟨g, hg, o⟩ := exists_order mul ker
  exact ⟨h, h', le, d, by simp [e], fun s a ha b hb => by simp [mul a ha b hb, mul_pow], fun s a ha => by simp [(ker a (le ha)).2 ha],
    fun s t k => Fin.ext (pow_injOn_Iio_orderOf (x := η g) (by simp [o, e]) (by simp [o, e]) (k g hg))⟩

theorem relIndex_Kω (D : Setting p) : D.Kω.toSubgroup.relIndex D.K = 2 :=
  Subgroup.relIndex_eq_two_iff.2 ⟨D.σ, D.σ_mem_K, fun b (hb : b ∈ D.K) => by
    rcases Int.units_eq_one_or (D.ω b) with e | e <;> simp [D.mem_Kω, hb, mul_mem hb D.σ_mem_K, e]⟩

theorem act_surj (hg : g ∈ D.Kc) : Function.Surjective (D.act g) := fun j =>
  ⟨D.act g⁻¹ j, by rw [← D.act_mul (D.basicData_Kc_le_F hg) (D.basicData_Kc_le_F (inv_mem hg))]; simp⟩
theorem ξ_conj (hg : g ∈ D.Kc) (hx : x ∈ D.K1) {i j} (e : D.ξ (D.act g i) (g * x * g⁻¹) = D.ξ (D.act g j) (g * x * g⁻¹)) : D.ξ i x = D.ξ j x := by
  rcases D.mem_Kc.1 hg with h | h
  · rwa [D.ξ_conj h hx, D.ξ_conj h hx] at e
  obtain ⟨g, rfl⟩ := mul_left_surjective D.c g
  rw [inv_mul_cancel_left] at h
  rw [show D.c * g * x * (D.c * g)⁻¹ = D.c * (g * x * g⁻¹) * D.c⁻¹ by group] at e
  simpa [D.ξ_c _ _ (D.conj_mem_K (D.K_le_F h) (D.K1_le_K hx)), D.act_mul D.c_mem_F (D.K_le_F h), D.ξ_conj h hx] using e

theorem exists_fixed (h1 : D.N ≤ L) (h2 : L ≤ D.Kω) (hc : ∀ x ∈ L, D.c * x * D.c⁻¹ ∈ L) (hi : Inert D L v) :
    ∃ t ∈ L, ∃ n ∈ D.N, D.c * n ∈ (t • v).D := by
  obtain ⟨l, hl : l ∈ L, e⟩ := sy hi
  suffices ∃ t ∈ L, ∃ e ∈ v.D, t * e * t⁻¹ * D.c⁻¹ ∈ D.N by
    obtain ⟨t, ht, e, he, h⟩ := this
    exact ⟨t, ht, _, D.conj_mem_N (inv_mem D.c_mem_F) h, by simpa [Place.mem_D_smul, mul_assoc] using he⟩
  by_contra! H
  obtain ⟨U, hU, sub⟩ := exists_isGalPExt_subset (p := p) (H := D.Kω.toSubgroup) D.Kω.isOpen ((L.isClosed.prod v.isClosed_D).isCompact.image
    (f := fun x : 𝔾 p × 𝔾 p => x.1 * x.2 * x.1⁻¹ * D.c⁻¹) (by fun_prop)).isClosed.isOpen_compl (by
      rintro _ h ⟨x, hx, rfl⟩; exact H _ hx.1 _ hx.2 h)
  obtain ⟨V, hV, le, nor⟩ := Setting.Aux.exists_core D.F.toSubgroup U hU.isOpen
  obtain ⟨n, hn⟩ := hU.pow_mem
  obtain ⟨a, ha⟩ := D.p_odd.pow (n := n)
  obtain ⟨Q, _, _, π, -, k, -⟩ := corr (L := D.F) (L' := V) ⟨fun _ h => D.K_le_F (D.Kω_le_K (hU.le (le h))), nor⟩
  have pw : ∀ x : D.F.toSubgroup, x.1 ∈ L → π x ^ (2 * a + 1) = 1 := fun x hx => by
    rw [← map_pow, k, hV, ← ha]; intro g hg; rw [Subgroup.coe_pow, ← conj_pow]; exact hn _ (D.conj_mem_Kω hg (h2 hx))
  obtain ⟨c, ec⟩ : ∃ c : D.F.toSubgroup, c.1 = D.c := ⟨⟨_, D.c_mem_F⟩, rfl⟩
  obtain ⟨d, ed⟩ : ∃ d : D.F.toSubgroup, d.1 = l * D.c := ⟨⟨l * D.c, mul_mem (D.K_le_F (D.Kω_le_K (h2 hl))) D.c_mem_F⟩, rfl⟩
  have m1 : d.1 ^ 2 ∈ L := by simpa [ed, sq, mul_assoc] using mul_mem (mul_mem hl (hc l hl)) (show _ ∈ L from h1 D.c_sq)
  have m2 : d.1 ^ (2 * a + 1) * c.1⁻¹ ∈ L := by
    rw [pow_succ, pow_mul, mul_assoc]; exact mul_mem (pow_mem m1 a) (by simpa [ed, ec] using hl)
  have := Setting.PointWeights.conj_involution (e := π (d ^ (2 * a + 1))) (c := π c) (a := a)
    (by rw [← pw (d ^ 2) m1, ← sq, map_pow, map_pow, pow_right_comm])
    (by rw [← map_mul, k, hV, Subgroup.coe_mul, ec]; exact fun g hg => hU.proPKer_le (D.conj_mem_N hg D.c_sq))
    (by rw [← map_inv, ← map_mul]; exact pw _ m2)
  simp only [← map_inv, ← map_mul, ← map_pow, k] at this
  exact sub (le this) ⟨(_, d.1 ^ (2 * a + 1)), ⟨pow_mem m2 a, v.D.pow_mem (by rw [ed, Place.mem_D, mul_smul, e]) _⟩, by simp [ec]⟩

theorem commutator_frobenius_mem (q : D.Probe) (hD : g ∈ q.w.D) (hg : g ∈ D.Kc) : g * q.φ * g⁻¹ * q.φ⁻¹ ∈ D.N := by
  have com : ∀ x ∈ q.w.D, x ∈ D.K → x * q.φ * x⁻¹ = q.φ := fun x a b =>
    (q.isDeep.deep.commute ⟨a, b⟩ ⟨q.isDeep.isFrob.mem_D, q.φK.2⟩).mul_inv_cancel
  rcases D.mem_Kc.1 hg with h | h
  · simp [com g hD h]
  obtain ⟨n, hn, d⟩ := q.c_fixes
  have e := com ((D.c * n)⁻¹ * g) (mul_mem (inv_mem d) hD) (by
    rw [mul_inv_rev, mul_assoc]; exact mul_mem (D.N_le_K (inv_mem hn)) h)
  rw [show g * q.φ * g⁻¹ = D.c * n * ((D.c * n)⁻¹ * g * q.φ * ((D.c * n)⁻¹ * g)⁻¹) * (D.c * n)⁻¹ by group, e]
  simpa [mul_assoc] using mul_mem (D.conj_mem_N D.c_mem_F (mul_mem hn (D.conj_mem_N (g := q.φ) (D.K_le_F q.φK.2) (inv_mem hn)))) q.c_φ

theorem exists_probe_eq_smul (q : D.Probe) (hg : g ∈ D.K) (h : ∃ n ∈ D.N, D.c * n ∈ (g • q.w).D) :
    ∃ q' : D.Probe, q'.w = g • q.w ∧ q'.φ = g * q.φ * g⁻¹ := by
  have gc := D.setting_le_conjugationFixedField hg
  have d := q.isDeep.conj (nm_of_mem_Kc₂ gc)
  obtain ⟨τ, hτ, t⟩ := Place.tame_surjOn (w := g • q.w) d.moving.not_mem_pPlaces 1
  have k1 := D.conj_mem_K1 (D.K_le_F hg) q.φ_mem_K1
  have cφ : D.c * (g * q.φ * g⁻¹) * D.c⁻¹ * (g * q.φ * g⁻¹)⁻¹ ∈ D.N := by
    obtain ⟨n, hn, h⟩ := h
    have a := D.conj_mem_N (D.K_le_F hg) (commutator_frobenius_mem q (Place.mem_D_smul.1 h)
      (mul_mem (mul_mem (inv_mem gc) (mul_mem D.conjugation_mem_conjugationFixedField (D.setting_le_conjugationFixedField (D.N_le_K hn)))) gc))
    simpa [mul_assoc] using mul_mem (D.conj_mem_N D.c_mem_F (mul_mem (D.conj_mem_N (D.K_le_F (D.K1_le_K k1)) hn) (inv_mem hn))) a
  have one : ∀ j, D.ξ j (g * q.φ * g⁻¹) = 1 → j = D.act g 0 := (act_surj gc).forall.2 fun j e =>
    congrArg _ (by_contra fun n => q.ξ_ne_one j n (by rwa [D.ξ_conj hg q.φ_mem_K1] at e))
  refine ⟨⟨⟨g • q.w, τ, g * q.φ * g⁻¹⟩, ⟨⟨d.moving, ⟨⟨hτ, D.K_fixed _ (d.moving.toAbsoluteGalois_eq_one_of_mem_inertia hτ)⟩, fun _ _ => t ▸ one_dvd _⟩, d.isFrob⟩, d.deep⟩,
    t, h, cφ, fun j n e => n ((one j e).trans (one 0 ?_).symm)⟩, rfl, rfl⟩
  have := D.ξ_mul_K1 (D.N_le_K cφ) k1 0
  rwa [inv_mul_cancel_right, D.ξ_c _ _ (D.K1_le_K k1), D.ξ_N cφ, one_mul, neg_zero, inv_eq_iff_mul_eq_one, ← sq,
    pow_eq_one_iff_left two_ne_zero] at this

variable (D) in
structure Gen (g : 𝔾 p) : Prop where
  K1 : g ∈ D.K1
  eps : eps p g = 1
  good : D.IsNontrivialInGamma g
  sidon : ∀ i j k l, D.ξ i g * D.ξ j g = D.ξ k g * D.ξ l g → i = k ∨ i = l

theorem avoid {A : Type} [CommGroup A] [IsMulTorsionFree A] {a b : A} (h : a ≠ 1 ∨ b ≠ 1) : ∀ᶠ n : ℕ in cofinite, a * b ^ n ≠ 1 := by
  by_cases e : b = 1
  · simp_all
  exact ((mul_right_injective a).comp (injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree e))).tendsto_cofinite.eventually
    (eventually_cofinite_ne 1)

theorem exists_gen (hg : g ∈ D.K1) (he : eps p g = 1) (L : LimitField p) : ∃ x ∈ L, Gen D (g * x) := by
  obtain ⟨y, yL, y1, ye, _, good⟩ := D.exists_goodElt (D.K1_le_K hg) L
  obtain ⟨m, hm⟩ := D.ξ_open
  obtain ⟨z, z1, ze, hz⟩ := hm fun j => .ofAdd fun t => (j.val : ℤ_[p]) ^ t.1
  obtain ⟨r, r0, -, zL⟩ := L.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero z
  let a : D.K1.toSubgroup := ⟨g * y, mul_mem hg y1⟩
  let b : D.K1.toSubgroup := ⟨z, z1⟩
  have : ∀ᶠ n : ℕ in cofinite, ∀ i j k l, ¬ (i = k ∨ i = l) → ((D.ξHom i * D.ξHom j).toMonoidHom / (D.ξHom k * D.ξHom l).toMonoidHom) (a * (b ^ r) ^ n) ≠ 1 := by
    simp only [eventually_all, map_mul, map_pow]
    refine fun i j k l n => avoid (.inr fun e => n ?_)
    replace e : D.ξ i z * D.ξ j z = D.ξ k z * D.ξ l z := div_eq_one.1 ((pow_eq_one_iff_left r0.ne').1 e)
    simp only [hz, ← mul_pow] at e
    replace e : ∀ t : Fin D.d, (i.val : ℤ_[p]) ^ t.1 + j.val ^ t.1 = k.val ^ t.1 + l.val ^ t.1 :=
      congrFun (pow_left_injective (M := D.W) (pow_ne_zero m hp.out.ne_zero) e)
    have := D.le_d; have := D.seven_le
    have e1 := e ⟨1, by omega⟩; have e2 := e ⟨2, by omega⟩
    dsimp only at e1 e2
    have : (2 : ℤ_[p]) * ((i.val - k.val) * (i.val - l.val)) = 0 := by linear_combination e2 - (j.val + k.val + l.val - i.val : ℤ_[p]) * e1
    simpa only [mul_eq_zero, two_ne_zero, false_or, sub_eq_zero, Nat.cast_inj, (ZMod.val_injective p).eq_iff] using this
  obtain ⟨n, h1, h2⟩ := (this.and (avoid (b := D.toΓ (⟨z, D.K1_le_K z1⟩ ^ r)) (.inl good))).exists
  rw [← map_pow, ← map_mul] at h2
  refine ⟨y * (z ^ r) ^ n, mul_mem yL (pow_mem zL n), ?_⟩
  rw [← mul_assoc]
  exact ⟨(a * (b ^ r) ^ n).2, by simp [he, ye, ze], ⟨_, h2⟩, fun i j k l e => by_contra fun n => h1 i j k l n (div_eq_one.2 e)⟩

theorem exists_level (hF : Bdd F) : ∃ S : Set (Place p), IsLevel ⊤ S ∧ F ⊆ S ∧ ∀ v ∉ S, New F v :=
  ⟨pPlaces p ∪ Place.char ⁻¹' (Place.char '' F), (isLevel_pPlaces ⊤).union ⟨fun _ _ _ h => by simpa using h, hF.subset (Set.image_preimage_subset _ _)⟩,
    fun v h => .inr ⟨v, h, rfl⟩, fun _ h u hu e => h (.inr ⟨u, hu, e⟩)⟩
theorem bdd_union {F' : Set (Place p)} (h : Bdd F) (k : Bdd F') : Bdd (F ∪ F') := by rw [Bdd, Set.image_union]; exact Set.Finite.union h k

theorem exists_line {s : 𝔾 p} (hs : s = 1 ∨ s = D.σ) (hg : g ∈ D.K1) (he : eps p g = 1) (L : LimitField p) (hF : Bdd F) :
    ∃ v x, Line D v ∧ D.Good v ∧ New F v ∧ v.I ≤ L ∧ v.IsFrob D.K (s * x) ∧ x ∈ D.K1 ∧ g⁻¹ * x ∈ L := by
  obtain ⟨sK, se, sΓ⟩ : ∃ h : s ∈ D.K, eps p s = 1 ∧ D.toΓ ⟨s, h⟩ = 1 := by
    rcases hs with rfl | rfl
    exacts [⟨one_mem _, map_one _, map_one D.toΓ⟩, ⟨D.σ_mem_K, D.eps_σ, D.map_σ D.toΓ⟩]
  obtain ⟨y, yL, G⟩ := exists_gen hg he L
  obtain ⟨S, hS, sub, new⟩ := exists_level (bdd_union hF D.R_primeSet.finite)
  obtain ⟨q, o, -, -, nS, ram, e, -, m⟩ := chebotarev (K := D.K) (hS.1.mono le_top) (mul_mem sK (D.K1_le_K G.K1)) (Set.countable_singleton L)
  obtain ⟨r, hr⟩ := mul_left_surjective (s * (g * y)) q.φ
  have fr := o.isFrob
  have np := o.moving.not_mem_pPlaces
  simp only [← hr, inv_mul_cancel_left] at ram m fr
  replace nS : q.w ∉ S := by simpa using nS 1
  have w := Setting.PointWeights.wt_ramKer (D := D) (ramKer_mono le_rfl hS.2 ram)
  have r1 := (w 0).1
  have rξ : ∀ j, D.ξ j (g * y * r) = D.ξ j (g * y) := fun j => by
    rw [D.ξ_mul_K1 (D.K1_le_K G.K1) r1, show D.ξ j r = 1 from congrArg Prod.fst (w j).2, mul_one]
  have good : D.Good q.w := (D.good_iff np fr).2 <| (Setting.Aux.goodElt_coe D (⟨s, sK⟩ * ⟨_, G.good.1⟩ * ⟨r, D.K1_le_K r1⟩)).2 <| by
    rw [map_mul, map_mul, sΓ, one_mul, ← D.clToΓ_toCl hS.2 ⟨r, _⟩, ← cl_of_mem, cl_eq_one_of_mem_ramKer ram, map_one, mul_one]
    exact G.good.2
  rw [mul_assoc s] at fr
  have x1 := mul_mem G.K1 r1
  have sid := G.sidon
  simp only [← rξ] at sid
  refine ⟨q.w, _, ⟨(o.isFrob.isDeep_iff np).2 (by rw [e, map_mul, se, G.eps, one_mul]), fun h => nS (sub (.inr h)), .inr ⟨good, _, fr, ?_⟩⟩,
    good, fun v hv => new _ nS v (.inl hv), by simpa using (m L rfl).1 1, fr, x1, by simpa [mul_assoc] using mul_mem yL (m L rfl).2⟩
  generalize g * y * r = x at x1 sid
  rcases hs with rfl | rfl
  · rw [one_mul]; exact .inl ⟨x1, fun i j e => or_self_iff.1 (sid i i j j (congrArg₂ _ e e))⟩
  have xK := D.K1_le_K x1
  refine .inr ⟨by simp [(D.mem_Kω.1 (D.K1_le_Kω x1)).2], 0, fun k e => ?_⟩
  simp only [D.ξ_mul (mul_mem sK xK) (mul_mem sK xK), D.ξ_mul_K1 sK x1, D.ξ_σ, one_mul, D.act_mul (D.K_le_F sK) (D.K_le_F xK), D.act_K1 x1] at e
  simpa using sid _ _ _ _ e

theorem zpFinite (hS : IsPrimeSet L F) : IsFiniteZpModule p (Cl L.toSubgroup F) :=
  ⟨Fact.out, inferInstance, inferInstance, inferInstance, fun U g => (Cl.exists_pow_mem U).imp fun _ h => h g,
    (Cl.fg hS).imp fun _ h => dense_iff_closure_eq.2 (congrArg SetLike.coe h)⟩

theorem exists_new_probe_cl_eq_one (h : IsGaloisExt D.Kc.toSubgroup L) (le : L ≤ D.K) (hN : D.N ≤ L) (hr : ∃ g ∈ L, g ∈ D.Kω ∧ D.rot g = -1) (hF : Bdd F) :
    ∃ q : D.Probe, New F q.w ∧ q.w.I ≤ L ∧ q.φ ∈ L ∧ ∀ S ⊆ F, cl L S q.φ = 1 := by
  obtain ⟨δ, δL, δω, rot⟩ := hr
  obtain ⟨g, gL, G⟩ := exists_gen (one_mem D.K1) (map_one _) L
  rw [one_mul] at G
  obtain ⟨T, hT, unr⟩ := L.exists_level
  obtain ⟨S, hS, sub, new⟩ := exists_level (bdd_union hF hT.finite)
  replace unr : ∀ w ∉ S, w.I ≤ L := fun w hw => unr w fun h => hw (sub (.inr h))
  have u1 := mul_mem (D.conj_mem_K1 (D.K_le_F (le δL)) G.K1) (inv_mem G.K1)
  have uξ : ∀ j, D.ξ j (δ * g * δ⁻¹ * g⁻¹) = D.ξ (j + 1) g / D.ξ j g := fun j => by
    rw [eq_div_iff_mul_eq', ← D.ξ_mul_K1 (D.K1_le_K u1) G.K1, inv_mul_cancel_right, ← D.ξ_conj (le δL) G.K1, D.act_Kω δω, rot]; simp
  obtain ⟨q, nS, -, t, t1, r, -, ram, e⟩ := Setting.PointWeights.exists_over u1 (by simp) (fun j n e => by
    rw [uξ, uξ, div_eq_one, div_eq_div_iff_mul_eq_mul] at e
    rcases G.sidon _ _ _ _ e with e | e
    · exact mul_ne_zero (two_ne D) n (by linear_combination e)
    · simp at e) (hS.1.mono le_top)
  obtain ⟨Z, hZ⟩ : ∃ Z : Subgroup (𝔾 p), ∀ {x}, x ∈ Z ↔ x ∈ L.toSubgroup ∧ cl L S x = 1 :=
    ⟨(toCl L.toSubgroup S).toMonoidHom.ker.map L.toSubgroup.subtype, by rintro ⟨x, h, rfl⟩; exact ⟨x.2, (cl_coe x).trans h⟩,
      fun h => ⟨⟨_, h.1⟩, (cl_of_mem h.1).symm.trans h.2, rfl⟩⟩
  have nor : ∀ g ∈ D.Kc, ∀ {x}, x ∈ Z → g * x * g⁻¹ ∈ Z := fun g hg x hx => hZ.2 ⟨h.conj_mem g hg x (hZ.1 hx).1, by
    rw [← Cl.conj_cl (T := S) (h.conj_mem g hg) (fun _ => (hS.stable.smul_mem_iff trivial).1) (hZ.1 hx).1, (hZ.1 hx).2, map_one]⟩
  have := zpFinite (L := L) (hS.1.mono le_top)
  have uZ : δ * g * δ⁻¹ * g⁻¹ ∈ Z := (fun a b : L.toSubgroup => hZ.2 ⟨(a * b * a⁻¹ * b⁻¹).2, by rw [cl_coe]; simp⟩) ⟨δ, δL⟩ ⟨g, gL⟩
  have cZ : D.c * D.c ∈ Z := hZ.2 ⟨hN D.c_sq, by rw [cl_of_mem (hN D.c_sq)]; exact D.map_N_of_le hN _ D.c_sq⟩
  rw [← ramKer_eq (L := L.toSubgroup) (hS.stable.mono le_top) le fun w hw => inf_le_left.trans (unr w hw)] at ram
  have : q.φ ∈ Z := by
    rw [e]
    refine nor t (D.setting_le_conjugationFixedField (D.K1_le_K t1)) (mul_mem ?_ (hZ.2 ⟨ramKer_le L S ram, cl_eq_one_of_mem_ramKer ram⟩))
    simpa [sq, mul_assoc] using mul_mem (mul_mem uZ (nor _ D.conjugation_mem_conjugationFixedField uZ)) cZ
  refine ⟨q, fun v hv => new _ nS v (.inl hv), unr _ nS, (hZ.1 this).1, fun S' l => ?_⟩
  rw [← Cl.map_cl (T := S) le_rfl (fun _ h => sub (.inl (l h))) (hZ.1 this).1, (hZ.1 this).2, map_one]

theorem exists_family {α : Type} (f : α → Place p) {P : α → Prop} (h : ∀ F, Bdd F → ∃ a, New F (f a) ∧ P a) (hF : Bdd F) (σ : Type) [Finite σ] :
    ∃ z : σ → α, (∀ i j, (f (z i)).char = (f (z j)).char → i = j) ∧ ∀ i, New F (f (z i)) ∧ P (z i) := by
  have inf : ((fun a => (f a).char) '' {a | New F (f a) ∧ P a}).Infinite := fun fin => by
    obtain ⟨a, n, k⟩ := h _ (bdd_union (F' := f '' {a | New F (f a) ∧ P a}) hF (by rwa [Bdd, Set.image_image]))
    exact n _ (.inr ⟨a, ⟨fun v hv => n v (.inl hv), k⟩, rfl⟩) rfl
  obtain ⟨n, hn⟩ := exists_injective_nat σ
  choose z hz e using fun i => (inf.natEmbedding _ (n i)).2
  exact ⟨z, fun i j k => hn ((inf.natEmbedding _).injective (Subtype.ext ((e i).symm.trans (k.trans (e j))))), hz⟩

end ArtinSoluble.G.Fld
