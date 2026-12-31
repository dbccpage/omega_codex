import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Chevalley Ground _root_.ArthurParameters.Carrier Finset
variable {ι n J : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J] {C : Cartan ι} (G : Chevalley C n)

variable (J) in
theorem exists_hasFlag (w) {a : C.Node → ℕ} (pos : ∀ s, 0 < a s) : ∃ Q, ∀ (𝔊 : Ground) (𝔖 : Setup G 𝔊 w), Q ≤ 𝔊.q →
    ∀ (c : ℕ) (S : Fin (w.length + 1) → System 𝔖), 0 < c → ∀ embeds : Embeds S, (∀ j, (S j).weight = c • hodgeWeight 𝔊 w a j) →
      (∀ l : Fin w.length, Matches 𝔖 l (S l.castSucc).weight (S l.succ).weight) →
        ∀ T : J → System 𝔖, ∃ (E : Embedding 𝔖) (e : _ ↪ E.τ), (∀ j, E.sys (e j) = Sum.elim S T j) ∧ E.HasFlag := by
  refine (exists_strata w a pos).imp fun Q h 𝔊 𝔖 large c S pc embeds weight same T => ?_
  obtain ⟨h, ph, strata⟩ := h 𝔊 large
  let E₀ : Embedding 𝔖 := ⟨_, S, embeds⟩
  let E : Embedding 𝔖 := ⟨_, Sum.elim S T, fun y z h => embeds.1 y z (h <| .inl ·), fun z v h => embeds.2 z v (h <| .inl ·)⟩
  obtain ⟨B₀, pB, dvd⟩ : ∃ B > 0, ∀ s, a s * (𝔊.q - 1) ∣ B :=
    ⟨_, prod_pos fun s _ => Nat.mul_pos (pos s) (Nat.sub_pos_of_lt 𝔊.F₀.one_lt_q), fun s => dvd_prod_of_mem (fun s => a s * (𝔊.q - 1)) (mem_univ s)⟩
  have step (l : Fin w.length) : (S l.succ).weight = (S l.castSucc).weight + Pi.single l (c * (a w[l] * (𝔊.q - 1) : ℕ) : ℤ) := funext fun i => by
    obtain h | rfl | h := lt_trichotomy i l
    · simp [weight, hodgeWeight, h, h.le, h.ne]
    · simp [weight, hodgeWeight, Nat.cast_pred q_pos]; ring
    · simp [weight, hodgeWeight, h.not_ge, h.not_gt, h.ne']
  obtain ⟨x, (hx : ∑ j, x j • (S j).weight = _)⟩ : (c * B₀) • ∑ j, (T j).weight ∈ E₀.weight.range := by
    rw [← univ_sum_single (∑ j, (T j).weight), smul_sum]
    refine sum_mem fun l _ => ?_
    obtain ⟨v, e⟩ := dvd w[l]
    convert E₀.weight.range.zsmul_mem (x := (S l.succ).weight - (S l.castSucc).weight) (sub_mem ⟨_, E₀.weight_single _⟩ ⟨_, E₀.weight_single _⟩) (v * (∑ j, (T j).weight) l) using 1
    rw [step, add_sub_cancel_left, ← Pi.single_smul, ← Pi.single_smul]; congr 1; simp [e]; ring
  obtain ⟨B, posB, dvd, lt⟩ : ∃ B : ℕ, 0 < B ∧ (∀ s, a s * (𝔊.q - 1) ∣ B) ∧ ∀ j, x j < B * h j :=
    have ⟨M, le⟩ := Finite.exists_le fun j => (x j).toNat
    ⟨B₀ * (M + 1), by positivity, fun s => (dvd s).mul_right _, fun j => by have := Nat.mul_pos pB (ph j); push_cast; nlinarith [Int.toNat_le.1 (le j)]⟩
  let H : E.τ → ℕ := Sum.elim (fun j => (B * h j - x j).toNat) fun _ => c * B₀
  have eq : E.weight (H ·) = ∑ j, ((B * h j : ℕ) : ℤ) • (S j).weight := by
    refine (Fintype.sum_sum_type _).trans ?_
    change ∑ j, ((B * h j - x j).toNat : ℤ) • (S j).weight + ∑ j, ((c * B₀ : ℕ) : ℤ) • (T j).weight = _
    simp only [Int.toNat_of_nonneg (sub_pos.2 (lt _)).le, sub_smul, sum_sub_distrib, natCast_zsmul, ← smul_sum, ← hx]
    exact (sub_add_cancel ..).trans (by simp)
  obtain ⟨τ, _, s, t, K, hasse, hs, ht⟩ := exists_isHasse (fun j => (S j).weight) _ step same (E.weight (H ·)) fun J => by
    obtain ⟨u, hu, sum⟩ := strata J
    choose v e using dvd
    refine ⟨fun i => c * B * u i, fun l => v w[l] * (∑ j, h j * hodgeWeight 𝔊 w a j l + ∑ i, u i * meet 𝔊 w i l), ?_, fun l m => mul_eq_zero_of_right _ (sum l m), fun l => ?_⟩
    · simpa [pc.ne', posB.ne'] using hu
    simp only [eq, weight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul (α := ℤ), mul_add, add_mul, mul_sum, sum_mul, e w[l], Nat.cast_mul]
    congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  obtain ⟨g, e⟩ : ∑ l : Fin w.length, (K • (S l.castSucc).weight + K • (S l.succ).weight) ∈ E.weight.range :=
    sum_mem fun l _ => add_mem (E.weight.range.nsmul_mem ⟨_, E.weight_single (.inl l.castSucc)⟩ K) (E.weight.range.nsmul_mem ⟨_, E.weight_single (.inl l.succ)⟩ K)
  obtain ⟨T, flag⟩ := E.exists_hasFlag hasse (g := g) (H := H) (Sum.rec (fun j => Int.pos_iff_toNat_pos.1 (sub_pos.2 (lt j))) fun _ => Nat.mul_pos pc pB) (e ▸ hs) (e ▸ ht)
  exact ⟨E.insert T, .some, fun _ => rfl, flag⟩

variable {G}

theorem exists_systems (rank : ∀ i, ∃ j ≠ i, C.A i j ≠ 0) {w : List C.Node} (all : ∀ s, s ∈ w) (two : 2 ≤ w.length) (b : n) (p : ℕ) :
    ∃ K Q : ℕ, ∀ R, ∀ᶠ r in .atTop, ∀ (𝔊 : Ground) [RamanujanBound.Formal.IsLocallyFinite 𝔊.k 𝔊.p], 𝔊.p = p → Q ≤ 𝔊.q → 𝔊.r = r →
      ∃ (𝔖 : Setup G 𝔊 w) (_ : 𝔖.Wide) (E : Embedding 𝔖) (M : E.Moduli) (e : Fin (w.length + 1) ⊕ Fin (w.length + 1) ↪ E.τ) (c N : ℕ), R ≤ 𝔖.radius ∧ M.cover₂.Lefschetz ∧
        0 < c ∧ c ≤ K * N ∧ (∀ j, (E.sys (e (.inl j))).IsHodge j c N) ∧ ∀ j l, (E.sys (e (.inr j))).weight l = -(c * G.lineDeg b w[l] * if l.1 < j then 1 else 𝔊.q) := by
  obtain ⟨⟨Q, flag⟩, ⟨Q', moduli⟩, N, surfaces⟩ := And.intro (exists_hasFlag (Fin (w.length + 1)) G w (nodeDeg_pos G)) (And.intro (nonempty_moduli G all) (exists_surfaces G w rank))
  obtain ⟨small, joined⟩ := exists_small (G := G) (G.stride * w.length)
  have : Nonempty n := ⟨b⟩
  refine ⟨breadth G w * Fintype.card n, Q + Q' + p ^ 4, fun R => ?_⟩
  filter_upwards [exists_inside G w (small := small) (radius := R + N + reach G w + 100 * (small + w.length + 1)) (by omega)] with r h 𝔊 _ e large deep
  obtain ⟨𝔖, -, radius, ⟨A⟩⟩ := h 𝔊 deep
    ((Nat.pow_le_pow_iff_right 𝔊.F₀.p_prime.one_lt).1 (by rw [← 𝔊.F₀.q_eq, show 𝔊.F₀.p = p from e]; exact le_of_add_le_right large)) (joined 𝔊)
  obtain ⟨E, e, sub, flag⟩ := flag 𝔊 𝔖 (by omega) _ A.system A.H.pos ⟨fun y z h => A.separates y z h, fun z v => A.immersion z v (exists_tangent v).choose_spec⟩
    (fun j => funext fun l => by simp [(A.isHodge j).weight, hodgeWeight, nodeDeg, (G.sum_lineDeg_pos _).le, mul_assoc])
    (fun l => ⟨n → A.H.ι, inferInstance, _, _, (A.system _).isSection, (A.system _).isSection, fun z => ⟨(A.system _).free z, (A.system _).free z⟩,
      fun _ _ _ _ _ x i i' z => A.proportional x l z i i'⟩) fun j => ⟨A.H.ι, _, _, fun i => A.isSection b j (A.H.f i), fun z => A.H.exists_ne (z.family.linear b j)⟩
  obtain ⟨⟨M⟩, d, len⟩ := And.intro (moduli 𝔊 𝔖 E (by omega)) (Nat.le.dest two)
  obtain ⟨H, ample, ⟨F⟩⟩ := flag.exists_flag M.toModel (surfaces 𝔊 𝔖 (by omega)) len (I := M.I₂) fun x =>
    ⟨fun ⟨m, max⟩ => (M.exists_pt (M.I_le.trans m) max).imp fun z (e : (M.germ z).pt = x) => ⟨M.pt_mem_zeros₂.1 (e ▸ m), e⟩,
      fun ⟨z, h, e⟩ => e ▸ ⟨M.pt_mem_zeros₂.2 h, RamanujanBound.Variety.Coords.isMax_pt _⟩⟩
  refine ⟨𝔖, ⟨by omega⟩, E, M, e, _, _, by omega, F.lefschetz (C := M.cover₂) 𝔊.p ample (fun x m => M.smooth x (M.I_le.trans m)) (M.weak_lefschetz_second_ideal all) (M.dim_eq.trans len.symm)
    fun _ => M.dim_le_two, A.H.pos, A.H.le, fun j => by rw [sub]; exact A.isHodge j, fun j l => ?_⟩
  rw [sub, ← two_mul_wallDeg]; dsimp only [Sum.elim_inr]; push_cast; ring

end ArthurParameters.Ramified
