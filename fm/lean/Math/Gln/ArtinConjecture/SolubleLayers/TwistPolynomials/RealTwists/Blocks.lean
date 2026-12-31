import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RealTwists.Algebra
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CyclotomicDerivative
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
noncomputable section
namespace ArtinSoluble.G.Real
open R Charts Char Ctx
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι ι' : Type} {χ χ' ψ : C.UnitValuedFunctions}
  {w : ι → Place p} {c : ι → ι} {v : Place p} {S Z : Set (Place p)} {k : ℕ} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem mul_fin (h : C.Passes L χ w) (t : C.IsTwist L ψ) (pow : ψ ^ p ^ k = 1) (triv : ∀ i, ∀ g ∈ (w i).D, g ∈ L → ψ g = 1)
    (m : ∀ v ∉ D.pR, C.Unr L ψ v ∨ C.Moves L χ v) : C.Passes L (χ * ψ) w ∧ C.P L C.red (χ * ψ) w = C.P L C.red χ w := by
  obtain ⟨r, e⟩ := h.reg.mul t.1 (RingHom.ker_ne_top C.red) (fun g _ => by simp [PlaceDescent.red_root (z := ψ g) (congrFun pow g)]) m
  have th := fun i => ((h.through i).mul_iff h.reg.reached.le_K (.inl t.1)).2 (triv i)
  exact ⟨⟨h.twist.mul t, r, th⟩, funext₂ fun b J => (RingHom.sub_mem_ker_iff C.red).1
    (e b _ (J.finite_toSet.image w) (Set.forall_mem_image.2 fun i _ => ⟨h.through i, th i⟩))⟩

theorem mul_suitable (h : C.Passes L χ w) (s : C.Suitable L Z w k ψ) (m : ∀ v ∉ D.pR, C.Unr L ψ v ∨ C.Moves L χ v) (n : ℕ) :
    C.Passes L (χ * ψ ^ n) w ∧ C.P L C.red (χ * ψ ^ n) w = C.P L C.red χ w :=
  mul_fin (k := k) h (by simpa using s.twist.zpow n) (by rw [pow_right_comm, s.pow, one_pow]) (fun i g a b => by simp [s.triv i g a b])
    fun v hv => (m v hv).imp_left fun u g a b => by simp [u g a b]

theorem exists_places {Δ : Type} [CommGroup Δ] {γ : L.toSubgroup →* Δ} (hγ : Function.Surjective γ) (le : L' ≤ L)
    (ker : ∀ g : L.toSubgroup, ↑g ∈ L' ↔ γ g = 1) (d : Distinct L w) (free : ∀ i, (w i).Split L L') :
    ∃ w' : ι × Δ → Place p, Over L L' w w' Prod.fst ∧ ∀ {A : Type} {G : Matrix _ _ A}, Invariant L L' w' G →
      ∀ q q' h g g', G (q, h * g) (q', h * g') = G (q, g) (q', g') := by
  choose o ho using hγ
  have key : ∀ (g : L.toSubgroup) i, (g : 𝔾 p) • w i ∈ ((o (γ g) : 𝔾 p) • w i).prime L' := fun g i =>
    ⟨_, (ker (g * (o (γ g))⁻¹)).2 (by simp [ho]), by simp [mul_smul]⟩
  refine ⟨fun a => (o a.2 : 𝔾 p) • w a.1, ⟨d, ?_, fun a => ⟨_, (o a.2).2, rfl⟩, fun i v ⟨g, hg, e⟩ => ⟨(i, _), e ▸ key ⟨g, hg⟩ i⟩⟩,
    fun inv q q' h g g' => inv _ (o h).2 _ _ _ _ (by simpa [ho, mul_smul] using key (o h * o g) q)
      (by simpa [ho, mul_smul] using key (o h * o g') q')⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ ⟨g, hg, e⟩
  lift g to L.toSubgroup using le hg
  have e : ((o b)⁻¹ * g * o a : L.toSubgroup).1 • w i = w j := by simp [mul_smul, e]
  obtain rfl := d i j ⟨_, Subtype.prop _, e⟩
  have : b = a := by simpa [ho, (ker g).1 hg, inv_mul_eq_one] using (ker _).1 (free i ⟨Place.mem_D.2 e, Subtype.prop _⟩)
  rw [this]

theorem exists_integral {M : Matrix ι ι C.Ω} (sk : IsSkew id M) {a : Finset ι → C.O} (h : pminor M = fun J => C.inc (a J)) :
    ∃ N : Matrix ι ι C.O, N.map C.inc = M ∧ pminor (N.map C.red) = fun J => C.red (a J) := by
  have : ∀ i j, ∃ b, C.inc b = M i j := fun i j => by
    rcases eq_or_ne i j with rfl | n
    · exact ⟨0, (map_zero _).trans (CharZero.eq_neg_self_iff.1 (sk i i)).symm⟩
    have e := bracket_principalMinor M n
    rw [h, show M j i = -M i j from sk i j] at e
    exact PlaceDescent.exists_lift C two_pos (a := br a i j) (by simpa [br, sq] using e.symm)
  choose N hN using this
  obtain rfl : (Matrix.of N).map C.inc = M := Matrix.ext hN
  refine ⟨_, rfl, funext fun J => ?_⟩
  rw [map_pminor, C.inc_injective ((map_pminor _ _ J).symm.trans (congrFun h J))]

theorem exists_blocks (h : C.Passes L χ w) (ha : C.Anti L χ) (hL : IsFld D L) (hw : Lines D L w id) (s : C.SeesAll L Z w) (hψ : C.Suitable L Z w k ψ)
    (m : ∀ v ∉ D.pR, C.Unr L ψ v ∨ C.Moves L χ v) : ∃ M : Fin (p ^ k) → Pair ι C.Ω,
    (∀ e t, ∏ j : Fin (p ^ k), ev (C.P L C.inc (χ * ψ ^ (j : ℕ)) w e) t = ∏ j, ev (pminor (M j e)) t) ∧
    (enough (rk D L) ≤ Fintype.card ι → Full id (rk D L) (C.P L C.red χ w).uncurry → ∀ j, (diff (M j)).rank ≤ rk D L) := by
  have le := hL.reached.le_K
  have fr := fun z hz => (mark_isDeep (C := C) le (s.line z hz).1 (s.line z hz).2.2).isFrob
  obtain ⟨L', mem, r, d⟩ := exists_realField hL hψ.twist.1 hψ.real (fun g _ => congrFun hψ.pow g)
    (s.nonempty.elim fun z hz => ⟨_, (fr z hz).1, (hψ.hub z hz).2⟩)
  have unr : ∀ {v}, C.Unr L ψ v → v.Unram L L' := fun u g hg => (mem g).2 ⟨hg.2, u g hg.1 hg.2⟩
  have free : ∀ i, (w i).Split L L' := fun i g hg => (mem g).2 ⟨hg.2, hψ.triv i g hg.1 hg.2⟩
  have idx : L'.toSubgroup.relIndex L = p ^ k := by simpa using d.card.symm
  obtain ⟨Δ, _, γ, ν, hγ, hν, ker⟩ : ∃ (Δ : Type) (_ : CommGroup Δ) (γ : L.toSubgroup →* Δ) (ν : Δ →* C.Oˣ), Function.Surjective γ ∧
      (∀ g, ν (γ g) = ψ g) ∧ ∀ g : L.toSubgroup, ↑g ∈ L' ↔ γ g = 1 :=
    ⟨(hom hψ.twist.1.map_mul).range, inferInstance, _, Subgroup.subtype _, MonoidHom.rangeRestrict_surjective _, fun _ => rfl,
      fun g => (mem g).trans ⟨fun e => Subtype.ext e.2, fun e => ⟨g.2, congrArg Subtype.val e⟩⟩⟩
  have hΔ : Nat.card Δ = p ^ k := by
    rw [← idx, Subgroup.relIndex, show L'.toSubgroup.subgroupOf L = γ.ker from Subgroup.ext ker, Subgroup.index_ker,
      γ.range_eq_top.2 hγ, Subgroup.card_top]
  have := Nat.finite_of_card_ne_zero (hΔ ▸ NeZero.ne (p ^ k))
  have := Fintype.ofFinite Δ
  have := Classical.decEq Δ
  rw [Nat.card_eq_fintype_card] at hΔ
  obtain ⟨w', o, inv⟩ := exists_places hγ r.le ker hw.distinct free
  have mv : C.MovesOn L L' χ := fun v hv => (m v hv).imp_left unr
  have reg := d.reg h.twist.1 mv h.reg fun a b => (PlaceDescent.not_Kω r.pPow a b).elim
  have hub : C.IsArtinFormalismSituation L L' _ χ w w' Prod.fst := ⟨d, o, h.twist.1, mv, reg, fun a => PlaceDescent.through_up h.reg r.le (o.mem a) (h.through _)
    (PlaceDescent.I_le_prime (PlaceDescent.gal_real r) (o.mem a) (PlaceDescent.I_le_of_split (free _) (hw.unram _)))⟩
  have down : ∀ {B : Type} [CommRing B] (n : ℕ) (t : ι → B), C.down L L' (χ * ψ ^ n) w t = t := fun n t => funext fun i => by
    simp [Ctx.down, (mul_suitable h hψ m n).1.through i, PlaceDescent.deg_eq_one.2 (free i)]
  obtain ⟨M, hM, rank⟩ := h.descent ha ⟨hL, r, fun v hv => or_iff_not_imp_left.2 fun n =>
    ⟨(hψ.twist.deep hv).resolve_left (n ∘ unr), fun i => n (unr (hψ.twist.unr v i))⟩, hw, free, o⟩ reg fun a =>
    (((s.sees a.1 (hw.conj _)).up hL (hw.conj _) r d (fun x hx => unr (hx.elim (hψ.twist.unr x) fun z => (hψ.hub x z).1)) (o.mem a)).1
      (free _) fun z hz => Nat.dvd_right_iff_eq.1 fun n => ((fr z hz).pow_mem_iff r.le (unr (hψ.hub z hz).1) n).symm.trans (by
        rw [idx, ← (hψ.hub z hz).2, orderOf_dvd_iff_pow_eq_one, mem, pow' (.inl hψ.twist.1) (fr z hz).1]
        exact and_iff_right (pow_mem (fr z hz).1 n))).2
  let η : Fin (p ^ k) → Δ →* C.Ω := fun j => C.inc.toMonoidHom.comp ((Units.coeHom _).comp (ν ^ (j : ℕ)))
  have inj : Function.Injective η := fun i j e => d.inj i j fun g hg => by
    rw [Pi.pow_apply, Pi.pow_apply, ← hν ⟨g, hg⟩]
    exact Units.ext (C.inc_injective (DFunLike.congr_fun e (γ ⟨g, hg⟩)))
  have hc : Fintype.card (Fin (p ^ k)) = Fintype.card Δ := by simp [hΔ]
  let B : Fin (p ^ k) → Pair ι C.Ω := fun j e => .of fun q q' => ∑ g, M e (q, 1) (q', g) * η j g
  refine ⟨B, fun e t => ?_, fun en full => ?_⟩
  · refine .trans ?_ ((G.blocks inj hc (inv (hM e).2.1)).1 t)
    simp only [(hM e).2.2, hub.artin, down]
  have two : (2 : C.κ) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq C.κ p]; exact D.p_ne_two)
  obtain ⟨U, hU⟩ := exists_univ (c := (id : ι → ι)) two (fun _ => rfl) (rk D L)
  have res : ∀ H : Pair (ι × Δ) C.κ, (∀ e, Invariant L L' w' (H e) ∧ pminor (H e) = C.P L' C.red χ w' e) → rk D L ≤ (aug (diff H)).rank := by
    intro H hH
    have : ∀ e, pminor (aug (H e)) = C.P L C.red χ w e := fun e => ev_injective fun t => iterateFrobenius_inj _ p k (by
      rw [iterateFrobenius_def, ← ev_eq hΔ (inv (hH e).1), (hH e).2, hub.artin]
      simp [down, fun n => (mul_suitable h hψ m n).2, iterateFrobenius_def])
    rw [show aug (diff H) = diff fun e => aug (H e) by ext; simp [aug, diff]]
    exact (hU.general two (fun _ => rfl) (even_rk le) (by simpa using en)).le_rank
      ((full U hU.1).congr (fun x => (congrFun (this x.1) x.2).symm) fun _ => rfl)
  rw [rk_eq le r.le, idx] at rank
  have rank := rank fun H hH => le_rank hΔ (by simp [diff, fun e => inv (hH e).2.1]) (res H fun e => (hH e).2)
  have dB : ∀ j, (Matrix.of fun q q' => ∑ g, diff M (q, 1) (q', g) * η j g) = diff (B j) := fun j => by ext; simp [B, diff, sub_mul]
  rw [(G.blocks inj hc (by simp [diff, fun e => inv (hM e).2.1])).2] at rank
  simp only [dB] at rank
  choose N n1 n3 using fun e => exists_integral (hM e).1 (hM e).2.2
  have low : ∀ j, rk D L ≤ (diff (B j)).rank := fun j => by
    refine (res (fun e => (N e).map C.red) fun e => ⟨fun g hg a b a' b' x y =>
      congrArg C.red (C.inc_injective (((n1 e).symm ▸ (hM e).2.1 : Invariant L L' w' ((N e).map C.inc)) g hg a b a' b' x y)), n3 e⟩).trans ?_
    have one : ∀ g, C.red (ν g) = 1 := hγ.forall.2 fun g => hν g ▸ PlaceDescent.red_root (congrFun hψ.pow g)
    rw [← dB]
    convert Gauge.rank_map_le C.inc C.red C.inc_injective (.of fun q q' => ∑ g, diff N (q, 1) (q', g) * (ν g : C.O) ^ (j : ℕ)) using 2 <;>
      ext <;> simp [aug, diff, one, η, ← n1]
  exact fun j => not_lt.1 fun lt => (Finset.sum_lt_sum (fun j _ => low j) ⟨j, Finset.mem_univ _, lt⟩).not_ge (by simpa using rank)

end ArtinSoluble.G.Real
