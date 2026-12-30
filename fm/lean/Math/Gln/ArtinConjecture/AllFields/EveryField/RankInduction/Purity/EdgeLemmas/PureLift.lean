import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Main
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InitialPoints
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.EdgePurity
open IsLocalRing Gal ArtinSoluble.CA Function
open ArtinSoluble (IsCont IsFiniteZpModule)
open EisensteinLadder.FlagFilling (IsDef IsTri HasContinuousEntries ch sd centralTwist₂ res_t)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {O A Z R k : Type} [CommRing O] [CommRing A] [CommRing Z] [CommRing R] [Field k]
  {t : Fin n → R} {l l' m : Mat n R} {s : Bool}

theorem entry_zero {i c} (e : triangularAlgebraMul t l m = triangularAlgebraMul t m l') (u : IsUnit (l i i - l' c c)) (a : ∀ r ≠ i, l i r = 0 ∨ m r c = 0) (b : ∀ r ≠ c, m i r = 0 ∨ l' r c = 0) : m i c = 0 := by
  have := congrFun₂ e i c
  rw [orderMul_apply, orderMul_apply, Fintype.sum_eq_single i fun r h => by rcases a r h with h | h <;> simp [h],
    Fintype.sum_eq_single c fun r h => by rcases b r h with h | h <;> simp [h], cst_left, cst_right] at this
  exact u.mul_right_eq_zero.1 (by linear_combination this)

theorem tri_of_comm (h : ∀ i c, i ≠ c → ∃ l ∈ tri n R s, ∃ l' ∈ tri n R s, triangularAlgebraMul t l m = triangularAlgebraMul t m l' ∧ IsUnit (l i i - l' c c)) : m ∈ tri n R s := by
  suffices ∀ d (i c : Fin (n + 1)), n < d + (i.1 - c) + (c.1 - i) → Out s i c → m i c = 0 from fun i c => this (n + 1) i c (by omega)
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro i c lt o
    obtain ⟨l, a, l', b, e, u⟩ := h i c (by rintro rfl; simp [Out] at o)
    refine entry_zero e u (fun r ne => Or.imp (a i r) (and_imp.2 (ih r c)) ?_) fun r ne => Or.imp (and_imp.2 (ih i r)) (b r c) ?_ <;>
      cases s <;> simp only [Out, Bool.false_eq_true, if_true, if_false] at o ⊢ <;> omega

theorem zero_of_comm (a : l ∈ tri n R true) (u : ∀ i c, i ≠ c → IsUnit (l i i - l c c)) (e : triangularAlgebraMul t l m = triangularAlgebraMul t m l) (z : ∀ i c, c ≤ i → m i c = 0) : m = 0 := by
  suffices ∀ d (i c : Fin (n + 1)), c.1 ≤ i + d → m i c = 0 from Matrix.ext fun i c => this n i c (by omega)
  intro d
  induction d with
  | zero => exact z
  | succ d ih =>
    refine fun i c le => (le_or_gt c i).elim (z i c) fun lt =>
      entry_zero e (u i c lt.ne) (fun r ne => Or.imp (a i r) (ih r c) ?_) fun r ne => Or.imp (ih i r) (a r c) ?_ <;> simp only [Out, if_true] <;> omega

theorem unit_map (f : R →+* Z) : IsUnit (Ot.of (f ∘ t) (m.map f)) ↔ IsUnit (f (toMat t m).det) := by rw [Ot.isUnit_iff, ← map_toMat, f.map_det]; rfl
theorem unit_res [IsLocalRing R] (h : IsUnit (Ot.of (residue R ∘ t) (m.map (residue R)))) : IsUnit (Ot.of t m) := (Ot.isUnit_iff t).2 (.of_map _ _ ((unit_map _).1 h))

section
variable {Γ M N : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommMonoid M] [CommMonoid N] {d : ℕ} (ex : ∀ u : M, u ^ p ^ d = 1)
include ex

theorem loc_const (f : Γ →* M) : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open _).2 fun a =>
  ⟨_, (ArtinSoluble.IsFiniteZpModule.isOpen_range_pow (G := Γ) d).preimage (continuous_const_mul a⁻¹), ⟨1, by simp⟩, fun b ⟨c, e⟩ => by
    obtain rfl : a * c ^ p ^ d = b := eq_inv_mul_iff_mul_eq.1 e
    simp [ex]⟩

theorem lift_hom (π : M →* N) (su : Surjective π) (f : Γ →* N) (tf : ∀ g, IsOfFinOrder g → f g = 1) :
    ∃ z : Γ →* M, (∀ g, IsOfFinOrder g → z g = 1) ∧ ∀ g, π (z g) = f g := by
  obtain ⟨r, q, a, -, -, e, gen⟩ := Sheet.exists_basis (p := p) (Γ := Γ)
  choose u hu using fun i => su (f (a i))
  let w : Multiplicative (Fin r → ℤ_[p]) →* M := ⟨⟨fun v => ∏ i, u i ^ (PadicInt.toZModPow d (v.toAdd i)).val, by simp⟩, fun v v' => by
    simp only [toAdd_mul, Pi.add_apply, map_add, ZMod.val_add, ← pow_eq_pow_mod _ (ex _), pow_add, Finset.prod_mul_distrib]⟩
  have tz (g) (h : IsOfFinOrder g) : w (q g) = 1 := by rw [(q.isOfFinOrder h).eq_one', map_one]
  have ex' : ∀ u : N, u ^ p ^ d = 1 := su.forall.2 fun u => by rw [← map_pow, ex, map_one]
  refine ⟨w.comp q, tz, gen ((π.comp (w.comp q)).eqLocus f) ?_ (fun g h => show π (w _) = _ by rw [tz g h, tf g h, map_one]) fun i => show π (w _) = _ from ?_⟩
  · exact ⟨(loc_const ex' (π.comp (w.comp q))).prodMk (loc_const ex' f) {x | x.1 ≠ x.2}⟩
  · rw [e, ← hu]
    refine congrArg π ((Fintype.prod_eq_single i fun j h => by simp [h]).trans ?_)
    simp [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (ex _)]
end

variable [IsCoef p O] [IsLocalRing R] [IsArtinianRing R] [IsCNL A] [IsCNL Z] [Algebra A R] {x : ArtinAllFields.Pt O (S.Tor (n + 1)) R} {γ γ' : Fin (n + 1) → Fin (n + 1) → F.G} {D : EisensteinLadder.FlagFilling.Dat S n R}

theorem exists_central (h : IsDef A x γ D) (φ : S.LevelClassGroup → Fin n → ResidueField R) (add : ∀ a b j, φ (a * b) j = φ a j + φ b j) (tf : ∀ a, IsOfFinOrder a → ∀ j, φ a j = 0) :
    ∃ D', IsDef A x γ D' ∧ (∀ g, (D'.x g).y = (D.x g).y) ∧ ∀ c j, residue R (D'.θ (S.sec c) j) = φ c j := by
  obtain ⟨D, h, -, ey, z0⟩ := h.exists_twist
  obtain ⟨d, nil⟩ := EisensteinLadder.FlagFilling.exists_nil R
  have : CompactSpace F.G := isCompact_iff_compactSpace.1 F.K.isClosed.isCompact
  have t0 (j) : residue R (D.t j) = 0 := congrFun (res_t h.t_mem) j
  have ex (j) (u : EisensteinLadder.FlagFilling.CentreCoordinate (D.t j)) : u ^ p ^ d = 1 := EisensteinLadder.FlagFilling.CentreCoordinate.ext (nil _ (u.pow_mem (EisensteinLadder.FlagFilling.p_mem h.seed) (h.t_mem j) d))
  choose z tz ez using fun j => lift_hom (Γ := S.LevelClassGroup) (N := Multiplicative (ResidueField R)) (ex j)
    ⟨⟨fun u => .ofAdd (residue R u.1), rfl⟩, fun a b => show residue R (a.1 + b.1 - _ * _ * _) = residue R a.1 + residue R b.1 by simp [t0]⟩
    (fun c => (residue_surjective c.toAdd).elim fun a e => ⟨⟨a⟩, e⟩) (.mk' (fun c => .ofAdd (φ c j)) (add · · j)) (tf · · j)
  have mul (a b j) : (z j (a * b)).1 = (z j a).1 + (z j b).1 - D.t j * (z j a).1 * (z j b).1 := congrArg (·.1) ((z j).map_mul a b)
  have one (j) : (z j 1).1 = 0 := congrArg (·.1) (z j).map_one
  refine ⟨⟨D.t, fun g => centralTwist₂ D.t (D.x g) fun j => (z j (S.toCl g)).1, D.k, fun a j => D.θ a j + (z j (S.art a)).1 - D.t j * D.θ a j * (z j (S.art a)).1⟩, ?_, ey,
    fun c j => by simp only [(BaseChange₃.hypU_of_full h.seed.large.toFull).artin_section, z0, zero_add, mul_zero, zero_mul, sub_zero]; exact ez j c⟩
  exact
  { h with
    one := by simp only [map_one S.toCl, one]; simp [h.one]
    mul g g' := by simp only [EisensteinLadder.FlagFilling.gmul_ctw_ctw, ← mul, h.mul, map_mul S.toCl]
    cont := ⟨h.cont.y, fun j => (h.cont.e j).add ((h.cont.a _ j).mul (.of_isLocallyConstant
      (((loc_const (ex j) (z j)).comp (·.1)).comp_continuous (f := fun g => S.toCl g) (by fun_prop))))⟩
    unr g m := by simp only [EisensteinLadder.FlagFilling.toCl_unr m, one]; simp [h.unr g m]
    loc v g m := by
      simp only [EisensteinLadder.FlagFilling.Dat.loc, EisensteinLadder.FlagFilling.uconj_ctw_comm, S.artin_loc (S.mem_primes.1 v.2) g m]
      exact (h.loc v g m).isTri_centralTwist _
    θ_mul a b j := by simp only [h.θ_mul, map_mul S.art, mul]; ring
    θ_tors a m j := by simp [h.θ_tors _ m, show (z j (S.art a)).1 = 0 from congrArg (·.1) (tz j _ (S.art.toMonoidHom.isOfFinOrder m))] }

def Apart (x : ArtinAllFields.Pt O (S.Tor (n + 1)) k) : Prop := ∀ (v : S.primes) i c, i ≠ c → ∃ g ∈ Dec v.1, ch x i (S.loc v.1.place g) ≠ ch x c (S.loc v.1.place g)

theorem t_zero [Algebra Z k] {x : ArtinAllFields.Pt O (S.Tor (n + 1)) k} {D} (h : IsDef Z x γ D) : D.t = 0 := funext fun j => by simpa using h.t_mem j

theorem eq_of_y [Algebra Z k] {x : ArtinAllFields.Pt O (S.Tor (n + 1)) k} {D D'} (h : IsDef Z x γ D) (h' : IsDef Z x γ' D') (ap : Apart x) (ey : ∀ g, (D.x g).y = (D'.x g).y)
    (eθ : ∀ c j, D.θ (S.sec c) j = D'.θ (S.sec c) j) (g) : D.x g = D'.x g := by
  have fl := h.flag_y; have fl' := h'.flag_y
  simp only [t_zero h, t_zero h', ← ey] at fl fl'
  have un (v) := EisensteinLadder.FlagFilling.isUnit_uni (t := 0) (h.uni v)
  have can {v a b} (e : triangularAlgebraMul 0 (D.k v) a = triangularAlgebraMul 0 (D.k v) b) : a = b := (un v).mul_left_cancel e
  have ek (v) : D'.k v = D.k v := by
    obtain ⟨b, e⟩ : ∃ b, D'.k v = triangularAlgebraMul 0 (D.k v) b := (un v).dvd (a := Ot.of 0 (D'.k v))
    refine luDecomposition_unique 0 (x := 1) (h'.uni v) (h.uni v) EisensteinLadder.FlagFilling.uni_one.1 (tri_of_comm (t := 0) fun i c ne => ?_) isUnit_one ((orderMul_one ..).trans e)
    obtain ⟨g, m, u⟩ := ap v i c ne
    exact ⟨_, (h.loc v g m).1, _, (h'.loc v g m).1, can (v := v) (by rw [← orderMul_assoc, ← fl, orderMul_assoc, ← e, fl', e, orderMul_assoc]),
      by rw [(h.loc v g m).2, (h'.loc v g m).2]; exact (sub_ne_zero.2 u).isUnit⟩
  refine El.ext (ey g) (funext fun j => sub_eq_zero.1 ((EisensteinLadder.FlagFilling.ext_zero (A := Z) (by simpa using EisensteinLadder.FlagFilling.p_mem h.seed) (BaseChange₃.hypU_of_full h.seed.large.toFull)
    ⟨⟨fun g => (D.x g).a D.t j, by simp [h.one]⟩, by simp [h.mul]⟩ (h.cont.a _ j) (fun g => (D.x g).e j - (D'.x g).e j) (fun a => D.θ a j - D'.θ a j)
    (fun a b => ?_) ((h.cont.e j).sub (h'.cont.e j)) (fun g m => by simp [h.unr g m, h'.unr g m]) (fun a b => ?_) (fun v g m => ?_) fun c => sub_eq_zero.2 (eθ c j)).1 g))
  · simp [h.mul, h'.mul, groupLaw₂, El.a, t_zero h, t_zero h', ey]; ring
  · simp [h.θ_mul, h'.θ_mul, t_zero h, t_zero h']; ring
  · have a := h.flag_e v g j; have b := h'.flag_e v g j
    have c : (D.x g).a D.t j = (D.loc v g).a D.t j := (congrFun ((h.uni v).a_unipotentConj _ _) j).symm
    rw [El.a.eq_1 _ (D.loc v g), (h.loc v g m).minor, show D.t j = 0 from congrFun (t_zero h) j] at c
    rw [t_zero h, (h.loc v g m).e] at a
    rw [t_zero h', (h'.loc v g m).e, ← ey, ek, show (D'.loc v g).y = (D.loc v g).y from can (v := v) (by rw [← fl, ← ek, fl'])] at b
    show _ = (D.x g).a D.t j * _
    rw [c]; linear_combination a - b

theorem exists_lift [Algebra Z (ResidueField R)] {D'} (h : IsDef A x γ D) (h' : IsDef Z (x.map (residue R)) γ' D') (ap : Apart (x.map (residue R)))
    (co : ∀ f : F.G → ResidueField R, IsCont A f → IsCont Z f) : ∃ D, IsDef A x γ D ∧ ∀ g, (D.x g).map (residue R) = D'.x g := by
  have res {D} (h : IsDef A x γ D) : IsDef Z (x.map (residue R)) γ (D.map (residue R)) :=
    { h.res with top := h'.top, cont := ⟨fun _ _ => co _ (h.res.cont.y ..), fun _ => co _ (h.res.cont.e _)⟩ }
  obtain ⟨s, u, un, -, e⟩ := (res h).sym h'
  obtain ⟨u, rfl⟩ : ∃ v : Mat n R, v.map (residue R) = u := (residue_surjective (R := R)).comp_left.comp_left u
  obtain ⟨ρ, κ, h₁, e₁, -⟩ := h.exists_conj (unit_res un)
  have y₁ (g) : (ρ g).y.map (residue R) = toMat (fun j => (s j).1) (D'.x g).y := un.mul_left_cancel (show triangularAlgebraMul (residue R ∘ D.t) _ _ = _ from
    ((map_orderMul ..).symm.trans ((congrArg (Matrix.map · (residue R)) (e₁ g)).trans (map_orderMul ..))).trans (e g).symm)
  choose r hr using fun j => residue_surjective (s j)⁻¹.1
  have ur (j) : IsUnit (r j) := .of_map (residue R) _ (hr j ▸ Units.isUnit _)
  obtain ⟨t, et⟩ := (Pi.isUnit_iff.2 ur).dvd (a := D.t)
  obtain ⟨D₃, h₃, y₃, θ₃⟩ := exists_central (h₁.scale r ur et) (fun c => D'.θ (S.sec c)) (by simp [h'.θ_mul, t_zero h'])
    fun a m => h'.θ_tors _ (S.sec.toMonoidHom.isOfFinOrder m)
  refine ⟨D₃, h₃, eq_of_y (res h₃) h' ap (fun g => (congrArg (Matrix.map · (residue R)) (y₃ g)).trans ((map_toMat ..).trans ?_)) θ₃⟩
  rw [y₁, EisensteinLadder.FlagFilling.toMat_scale]
  ext; simp [toMat_apply, wt, hr]

theorem exists_frame (h : IsDef A x γ D) (ap : Apart (x.map (residue R))) (v : S.primes) {J : El n (ResidueField R)} (un : IsUnit (Ot.of (residue R ∘ D.t) J.y))
    {c : Dec v.1 → El n _} (e : ∀ g : Dec v.1, groupLaw₂ (residue R ∘ D.t) ((D.x g).map (residue R)) J = groupLaw₂ (residue R ∘ D.t) J (c g)) (tr : ∀ g, (c g).y ∈ tri n _ (sd v.1))
    (dg : ∀ g i, (c g).y i i = ch (x.map (residue R)) i (S.loc v.1.place g.1)) :
    ∃ U V : El n R, groupLaw₂ D.t U V = 1 ∧ groupLaw₂ D.t V U = 1 ∧ U.map (residue R) = J ∧
      ∀ g ∈ Dec v.1, IsTri (sd v.1) (groupLaw₂ D.t V (groupLaw₂ D.t (D.x g) U)) (ch x · (S.loc v.1.place g)) (D.θ (S.loc v.1.place g)) := by
  have uJ := EisensteinLadder.FlagFilling.unit_gt (t := residue R ∘ D.t) h.res.t_mem un
  obtain ⟨b, eb⟩ : ∃ b, El.map (residue R) ⟨D.k v, 0⟩ = groupLaw₂ (residue R ∘ D.t) J b := uJ.dvd (a := TriangularMonoid.of _ _)
  have ey : (D.map (residue R)).k v = triangularAlgebraMul (residue R ∘ D.t) J.y b.y := congrArg El.y eb
  have tb : b.y ∈ tri n _ (sd v.1) := tri_of_comm (t := residue R ∘ D.t) fun i l ne => by
    obtain ⟨g, m, u⟩ := ap v i l ne
    refine ⟨_, tr ⟨g, m⟩, _, (h.res.loc v g m).1, un.mul_left_cancel (?_ : triangularAlgebraMul (residue R ∘ D.t) J.y (triangularAlgebraMul (residue R ∘ D.t) _ _) = triangularAlgebraMul (residue R ∘ D.t) J.y (triangularAlgebraMul (residue R ∘ D.t) _ _)), by
      rw [dg, (h.res.loc v g m).2]; exact (sub_ne_zero.2 u).isUnit⟩
    rw [← orderMul_assoc, ← orderMul_assoc, ← groupMul_y_eq_algebraMul, ← e, groupMul_y_eq_algebraMul, orderMul_assoc, ← ey]; exact h.res.flag_y v g
  obtain ⟨b, tb', rfl⟩ : ∃ b' : El n R, b'.y ∈ tri n R (sd v.1) ∧ b'.map (residue R) = b := by
    choose f hf using residue_surjective (R := R)
    refine ⟨⟨.of fun i l => if Out (sd v.1) i l then 0 else f (b.y i l), f ∘ b.e⟩, fun _ _ o => if_pos o, El.ext (Matrix.ext fun i l => ?_) (funext fun _ => hf _)⟩
    by_cases o : Out (sd v.1) i l <;> simp [o, hf, tb i l]
  have ub : IsUnit (Ot.of D.t b.y) := unit_res (un.mul_left_iff.1 (by have := EisensteinLadder.FlagFilling.isUnit_uni (t := residue R ∘ D.t) (h.res.uni v); rwa [ey] at this))
  obtain ⟨b', i₁, i₂⟩ : ∃ b', groupLaw₂ D.t b b' = 1 ∧ groupLaw₂ D.t b' b = 1 := isUnit_iff_exists.1 (EisensteinLadder.FlagFilling.unit_gt h.t_mem ub)
  obtain ⟨-, k₁, k₂⟩ := (h.uni v).uinv D.t
  refine ⟨groupLaw₂ D.t ⟨D.k v, 0⟩ b', groupLaw₂ D.t b ⟨uinv D.t (D.k v), 0⟩, ?_, ?_, ?_, fun g m => (h.loc v g m).conj h.t_mem tb' ub ?_⟩
  · rw [groupMul_assoc, ← groupMul_assoc _ b', i₂, one_groupMul, k₂]
  · rw [groupMul_assoc, ← groupMul_assoc _ _ _ b', k₁, one_groupMul, i₁]
  · rw [map_groupMul, eb, groupMul_assoc, ← map_groupMul, i₁, El.map_one, groupMul_one]
  · simp only [EisensteinLadder.FlagFilling.Dat.loc, unipotentConj, groupMul_assoc, i₂, groupMul_one]

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.EdgePurity
