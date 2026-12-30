import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.RankAlgebra
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Fields
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Congruences
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Domination
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Sum
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {B Δ : Type} [CommGroup Δ] [Fintype Δ]
  {u v : Place p} {w : B → Place p} {cB : B → B}

theorem mem_iff {K : Subgroup (𝔾 p)} : u ∈ v.prime K ↔ u.prime K = v.prime K := ⟨Place.prime_eq_of_mem, fun h => h ▸ u.mem_prime_self K⟩

theorem conj_prime (h : IsFld D L) : u ∈ v.prime L → D.c • u ∈ (D.c • v).prime L := by
  rintro ⟨g, hg, rfl⟩; exact ⟨_, h.conj_mem g hg, by simp [mul_smul]⟩

theorem idx_eq (h : Distinct L w) {i j} (hi : u ∈ (w i).prime L) (hj : u ∈ (w j).prime L) : i = j :=
  h i j (mem_iff.2 ((mem_iff.1 hj).symm.trans (mem_iff.1 hi)))

theorem conj_idx (h : Lines D L w cB) (hL : IsFld D L) {i} (hi : u ∈ (w i).prime L) : D.c • u ∈ (w (cB i)).prime L :=
  mem_iff.1 (h.conj i) ▸ conj_prime hL hi

theorem two_ne (C : Ctx D) : (2 : C.κ) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq C.κ p]; exact D.p_ne_two)

variable (D L L' Δ) in
structure Gal where
  lay : IsLayer D L
  lay' : IsLayer D L'
  step : Step D L L'
  θ : L.toSubgroup →* Δ
  γ : Δ → L.toSubgroup
  ker : ∀ x, θ x = 1 ↔ x.1 ∈ L'
  sec : ∀ k, θ (γ k) = k
  card : Fintype.card Δ = L'.toSubgroup.relIndex L
  prime : (Fintype.card Δ).Prime

theorem exists_gal (h : IsLayer D L) (h' : IsLayer D L') (s : Step D L L') : ∃ (Δ : Type) (_ : CommGroup Δ) (_ : Fintype Δ), Nonempty (Gal D L L' Δ) := by
  let N := L'.toSubgroup.subgroupOf L
  have : N.Normal := ⟨fun x hx g => s.galois.conj_mem g g.2 x hx⟩
  have hp : (L'.toSubgroup.relIndex L).Prime := by
    obtain ⟨e, e'⟩ | e := s.degree
    · rw [e, e', Fld.relIndex_Kω D]; exact Nat.prime_two
    · rw [e]; exact Fact.out
  have := Fact.mk hp
  have : Finite (L.toSubgroup ⧸ N) := Nat.finite_of_card_ne_zero hp.ne_zero
  have := Fintype.ofFinite (L.toSubgroup ⧸ N)
  have : IsCyclic (L.toSubgroup ⧸ N) := isCyclic_of_prime_card (p := L'.toSubgroup.relIndex L) rfl
  let _ : CommGroup (L.toSubgroup ⧸ N) := IsCyclic.commGroup
  exact ⟨L.toSubgroup ⧸ N, inferInstance, inferInstance, ⟨h, h', s, QuotientGroup.mk' N, Quotient.out, QuotientGroup.eq_one_iff,
    QuotientGroup.out_eq', Nat.card_eq_fintype_card.symm, by rwa [← Nat.card_eq_fintype_card]⟩⟩

namespace Gal
variable (Q : Gal D L L' Δ)
include Q

def up (w : B → Place p) (x : B × Δ) : Place p := (Q.γ x.2).1 • w x.1

theorem rk : rk D L' = Fintype.card Δ * rk D L := by rw [Q.card]; exact rk_eq Q.lay.isFld.reached.le_K Q.step.galois.le
theorem free (h : v.Split D.K L') : v.Split L L' := fun _ hx => h ⟨hx.1, Q.lay.isFld.reached.le_K hx.2⟩

theorem split_smul (h : v.Split D.K L') {g} (hg : g ∈ L) : (g • v).Split D.K L' := fun x hx => by
  have hK := Q.lay.isFld.reached.le_K hg
  have := Q.step.galois.conj_mem g hg _ (h ⟨Place.mem_D_smul.1 hx.1, D.K.mul_mem (D.K.mul_mem (D.K.inv_mem hK) hx.2) hK⟩)
  simpa [mul_assoc] using this

theorem mem_up (x : L.toSubgroup) (q) : x.1 • w q ∈ (Q.up w (q, Q.θ x)).prime L' :=
  ⟨_, (Q.ker (x * (Q.γ (Q.θ x))⁻¹)).1 (by simp [Q.sec]), by simp [up, mul_smul]⟩

theorem smul_up (x : L.toSubgroup) (a) : x.1 • Q.up w a ∈ (Q.up w (a.1, Q.θ x * a.2)).prime L' := by
  simpa [Q.sec, mul_smul, up] using Q.mem_up (w := w) (x * Q.γ a.2) a.1

theorem above (h : Distinct L w) (sp : ∀ i, (w i).Split D.K L') : Over L L' w (Q.up w) Prod.fst := by
  have mem : ∀ a, Q.up w a ∈ (w a.1).prime L := fun a => ⟨_, (Q.γ _).2, rfl⟩
  refine ⟨h, ?_, mem, fun i v ⟨g, hg, e⟩ => ⟨_, e ▸ Q.mem_up ⟨g, hg⟩ i⟩⟩
  rintro ⟨q, k⟩ ⟨q', l⟩ ⟨g, hg, e⟩
  have hL := Q.step.galois.le hg
  obtain rfl : q = q' := idx_eq h (mem_iff.1 (mem (q, k)) ▸ ⟨g, hL, e⟩) (mem (q', l))
  have := (Q.ker ((Q.γ l)⁻¹ * ⟨g, hL⟩ * Q.γ k)).2 (Q.free (sp q) ⟨Place.mem_D.2 (by simpa [mul_smul, inv_smul_eq_iff, up] using e), Subtype.prop _⟩)
  rw [map_mul, map_mul, (Q.ker ⟨g, hL⟩).2 hg, map_inv, Q.sec, Q.sec, mul_one, inv_mul_eq_one] at this
  rw [this]

theorem hub (h : deg L L' v = L'.toSubgroup.relIndex L) {g} (hg : g ∈ L) : ∃ x ∈ L', ∃ d ∈ v.D, d ∈ L ∧ x * d = g := by
  let f := Q.θ.comp (Subgroup.inclusion (inf_le_right (a := v.D)))
  obtain ⟨d, hd⟩ := MonoidHom.range_eq_top.1 (f.range.eq_top_of_card_eq (by
    rw [← Subgroup.index_ker, Nat.card_eq_fintype_card, Q.card, ← h]
    exact congrArg Subgroup.index (Subgroup.ext fun x => Q.ker _))) (Q.θ ⟨g, hg⟩)
  exact ⟨_, (Q.ker (⟨g, hg⟩ / ⟨d, d.2.2⟩)).1 (by rw [map_div, div_eq_one]; exact hd.symm), d, d.2.1, d.2.2, by simp⟩

end Gal

variable [Fintype B] [DecidableEq B] [DecidableEq Δ]

structure TwistConfiguration (C : Ctx D) (Q : Gal D L L' Δ) (w : B → Place p) (cB : B → B) where
  Z : Type
  σ : Type
  [fZ : Fintype Z]
  [dZ : DecidableEq Z]
  [fσ : Fintype σ]
  [dσ : DecidableEq σ]
  z : Z → Place p
  cZ : Z → Z
  c : B × Δ → B × Δ
  χ : C.UnitValuedFunctions
  η : σ → C.UnitValuedFunctions
  s₀ : σ
  triv : η s₀ = 1
  big : 8 * Fintype.card B ^ 2 + 5 ≤ Fintype.card Z
  ne : ∀ y, cZ y ≠ y
  sp : ∀ i, (w i).Split D.K L'
  hz : ∀ y, D.Good (z y) ∧ New (Set.range w) (z y) ∧ (z y).Split D.K L ∧ deg L L' (z y) = L'.toSubgroup.relIndex L
  lw : Lines D L w cB
  lz : Lines D L z cZ
  lw' : Lines D L' (Q.up w) c
  lines : Lines D L (Sum.elim w z) (Sum.map cB cZ)
  lines' : Lines D L' (Sum.elim (Q.up w) z) (Sum.map c cZ)
  cover : Cover c cB Prod.fst (Fintype.card Δ)
  nice : C.Nice L χ (Sum.elim w z)
  isArtinSituation : C.IsArtinFormalismSituation L L' η χ (Sum.elim w z) (Sum.elim (Q.up w) z) (Sum.map Prod.fst id)
  full : Full (Sum.map cB cZ) (rk D L) (C.P L C.red χ (Sum.elim w z)).uncurry
  alt : Fintype.card Δ = p ∨ Fintype.card Δ = 2 ∧ ∃ s, s₀ ≠ s ∧ Finset.univ = {s₀, s} ∧ Full cB (rk D L) (C.P L C.red (χ * η s) w).uncurry

attribute [instance] TwistConfiguration.fZ TwistConfiguration.dZ TwistConfiguration.fσ TwistConfiguration.dσ

theorem nonempty_twistConfiguration (Q : Gal D L L' Δ) (am : C.Ample L) (hw : Lines D L w cB) (sp : ∀ i, (w i).Split D.K L') : Nonempty (TwistConfiguration C Q w cB) := by
  have fL := Q.step.lower
  have fL' := Q.step.upper
  have le : L' ≤ L := Q.step.galois.le
  obtain ⟨z, lz, hz⟩ := exists_new_split_hubs Q.lay Q.lay' Q.step ((Set.finite_range w).image _) (Fin (8 * Fintype.card B ^ 2 + 5))
  have o := Q.above hw.distinct sp
  have un : ∀ i, (Sum.elim w z i).I ≤ L' :=
    Sum.forall.2 ⟨fun i _ hx => Q.free (sp i) ⟨Place.I_le_D _ hx, hw.unram i hx⟩, (lz L' fL' le_rfl).unram⟩
  obtain ⟨c, lw', hc⟩ := o.lines hw fL Q.step.galois fun i => un (inl i)
  have l := hw.sum (lz L fL le) fun y => (hz y).2.1
  have l' := lw'.sum (lz L' fL' le_rfl) fun y => Set.forall_mem_range.2 fun a => by
    rw [Gal.up, Place.char_smul]; exact (hz y).2.1 _ ⟨_, rfl⟩
  obtain ⟨χ, n, fu, om⟩ : ∃ χ, C.Nice L χ (Sum.elim w z) ∧ Full (Sum.map cB swap) (rk D L) (C.P L C.red χ (Sum.elim w z)).uncurry ∧
      (L = D.K → L' = D.Kω → C.Reg L (χ * C.om) ∧ Full cB (rk D L) (C.P L C.red (χ * C.om) w).uncurry) := by
    by_cases h : L = D.K ∧ L' = D.Kω
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨χ, n, r, h⟩ := C.base l inl_injective (c' := cB) (fun _ => rfl) sp
      exact ⟨χ, n, fun H hH => (h H 0 hH ⟨by simp [Charts.IsSkew], by simp [diff]⟩).comp inl,
        fun _ _ => ⟨r, fun H hH => (h 0 H ⟨by simp [Charts.IsSkew], by simp [diff]⟩ hH).comp inr⟩⟩
    · obtain ⟨χ, n, f⟩ := am _ _ _ l (Sum.forall.2 ⟨fun i _ hx => le (sp i hx), fun y => (hz y).2.2.1⟩)
      exact ⟨χ, n, f, fun a b => (h ⟨a, b⟩).elim⟩
  have ram := cSet_ram fL fL' Q.step.galois
  obtain ⟨ψ, tw, -, dm, an, gd, mv, -⟩ := Ctx.exists_dominates (χ := fun _ : Unit => χ) fL l (fun _ => ⟨n.twist, n.reg.nondeg, n.through⟩) ram.finite
    (fun v hv => ⟨mt (Q.step.unram v) hv, fun i hi => by
      obtain ⟨g, hg, e⟩ := mem_iff.2 (mem_iff.1 hi).symm
      exact ram.stable g hg v hv (by rw [e]; exact fun _ hx => un i hx.1)⟩) ram.finite
  have mem : ∀ i, Sum.elim w z i ∈ primesOf L (Set.range (Sum.elim w z)) := fun i => ⟨_, ⟨i, rfl⟩, Place.mem_prime_self _ _⟩
  obtain ⟨rg, th, dom⟩ := (dm ()).simple le_rfl n.reg fun i => ⟨mem i, n.through i⟩
  obtain ⟨η, η1, -, η2, du⟩ := Q.step.exists_char C
  have mv' : C.MovesOn L L' ψ := fun v _ => (em _).imp_right (mv v)
  refine ⟨{
    Z := _, σ := _, z, cZ := swap, c, χ := ψ, η := fun j : Fin (L'.toSubgroup.relIndex L) => η ^ (j : ℕ), s₀ := ⟨0, Q.card ▸ Q.prime.pos⟩
    triv := pow_zero _, big := by simp, ne := by simp, sp, hz, lw := hw, lz := lz L fL le, lw', lines := l, lines' := l'
    cover := ⟨lw'.invol fL', hw.invol fL, hc, fun q => ?_, fun q => ?_⟩
    nice := ⟨⟨tw, rg, th⟩, gd fun _ => n.good, an fun _ => n.anti⟩
    isArtinSituation := ⟨du, ⟨l.distinct, l'.distinct, Sum.forall.2 ⟨o.mem, fun _ => Place.mem_prime_self _ _⟩, ?_⟩, tw.isChar, mv',
      du.reg tw.isChar mv' rg fun a b => (dm ()).reg L le_rfl _ (a ▸ Ctx.isFin_omega) (om a b).1, fun a => ?_⟩
    full := fun H hH => (dom.spec C.red).trans (fu H hH), alt := ?_ }⟩
  · by_cases h : cB q = q
    · obtain ⟨x, hx⟩ := (hw.line q).exists_probe_mem_prime_of_inert fL ((hw.inert_iff q).2 h)
      obtain ⟨a, ha⟩ := o.surj q _ hx
      exact ⟨a, idx_eq hw.distinct (mem_iff.1 (o.mem a) ▸ ha.imp fun _ h => ⟨le h.1, h.2⟩) hx,
        fun _ => idx_eq lw'.distinct (conj_idx lw' fL' ha) (mem_iff.1 ha ▸ (probe_line_and_inert x fL'.reached).2)⟩
    · exact ⟨(q, 1), rfl, fun e => (h e).elim⟩
  · rw [Q.card, ← o.card_fibre Q.step.galois q, deg, Subgroup.relIndex_eq_one.2 (Q.free (sp q)), mul_one]
  · rintro (q | y) v hv
    · exact (o.surj q v hv).elim fun a h => ⟨inl a, h⟩
    · obtain ⟨g, hg, rfl⟩ := hv
      obtain ⟨x, hx, d, hd, -, rfl⟩ := Q.hub (hz y).2.2.2 hg
      exact ⟨inr y, x, hx, by simp [mul_smul, Place.mem_D.1 hd]⟩
  · refine Ctx.Through.mono ?_ fL.reached.le_K rg.isChar' le (l'.unram a)
    obtain a | y := a
    exacts [(th (inl a.1)).smul fL.reached.le_K rg.isChar' (Q.γ _).2, th (inr y)]
  · refine Q.step.degree.symm.imp Q.card.trans ?_
    rintro ⟨rfl, rfl⟩
    have e := Fld.relIndex_Kω D
    refine ⟨Q.card.trans e, ⟨1, by omega⟩, by simp, by ext ⟨s, hs⟩; simp; omega, fun H hH => .trans ?_ ((om rfl rfl).2 H hH)⟩
    obtain rfl := η2 rfl
    simp only [pow_one]
    refine ((dm ()).dom (Bool × Finset B) (fun _ => D.K) (fun _ => C.om) (·.1) (fun x => w '' x.2) fun x =>
      ⟨le_rfl, Ctx.isFin_omega, (om rfl rfl).1, Set.toFinite _, ?_⟩).spec C.red
    rintro _ ⟨q, -, rfl⟩
    exact ⟨mem (inl q), ((n.through (inl q)).mul_iff le_rfl Ctx.isFin_omega.1).2 fun g h1 h2 => (η1 g h2).2 (sp q ⟨h1, h2⟩)⟩

namespace TwistConfiguration
variable {Q : Gal D L L' Δ} (X : TwistConfiguration C Q w cB)

theorem nice' : C.Nice L' X.χ (Sum.elim (Q.up w) X.z) :=
  have le : L' ≤ L := Q.step.galois.le
  ⟨⟨X.nice.twist.mono le, X.isArtinSituation.reg, X.isArtinSituation.through⟩, fun v a b g h1 h2 => X.nice.good v a b g h1 (le h2), fun g h => X.nice.anti g (le h)⟩

theorem P_empty {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (j : C.O →+* A) (s) (w : ι → Place p) (e) : C.P L j (X.χ * X.η s) w e ∅ = 1 := by
  rw [Ctx.P, ((X.isArtinSituation.dual.reg_iff X.isArtinSituation.isChar X.isArtinSituation.moves).1 X.isArtinSituation.reg s).A_empty, map_one]

theorem down {A : Type} [CommRing A] (s) (u : B → A) (t : X.Z → A) : C.down L L' (X.χ * X.η s) (Sum.elim w X.z) (Sum.elim u t) =
    Sum.elim u (if s = X.s₀ then fun y => Fintype.card Δ * t y else 0) := by
  have du := X.isArtinSituation.dual
  ext i
  have h := (X.nice.through i).mul_iff Q.step.lower.reached.le_K (du.isFin s).1
  obtain q | y := i
  · rw [Ctx.down, if_pos (h.2 fun g h1 h2 => du.triv s g (Q.free (X.sp q) ⟨h1, h2⟩))]
    simp [deg, Subgroup.relIndex_eq_one.2 (Q.free (X.sp q))]
  by_cases e : s = X.s₀
  · rw [Ctx.down, if_pos (h.2 (by simp [e, X.triv]))]; simp [e, X.hz, Q.card]
  rw [Ctx.down, if_neg e, if_neg]; rfl
  refine fun th => e (du.inj _ _ fun g hg => ?_)
  obtain ⟨x, hx, d, h1, h2, rfl⟩ := Q.hub (X.hz y).2.2.2 hg
  rw [du.mul s x (du.le hx) d h2, du.triv s x hx, h.1 th d h1 h2]; simp [X.triv]

end TwistConfiguration
end ArtinSoluble.G.LayerInduction
