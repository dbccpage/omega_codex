import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Characters.Finite
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Characters.Local
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent
open Topology Sh.PatchedCuspForms Op.EulerCycleRatio
open ArtinSoluble (QPlace GQ)
open ArtinSoluble.Z.PadicHeckeCharacter (pt recip)
open ArtinSoluble.C.Zeta (pl)
open Op.EulerCycleRatio.RatioDeterminant (sd lc lv un)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Sh.Num F) {Q : F.Lev} {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] (e : O →+* ℂ) {P : Rep p n O} {δ : Fin (n + 1) → Q.H →* Oˣ}

variable (E P) in
def smoothWildTrace (v : QPlace) (g : GQ) : ℂ := ∑ i : Fin (n + 1), e (P.δ (.ofQ p v) (ArtinSoluble.ofAbsGaloisRat p g) i) *
  (e (algebraMap ℤ_[p] O (ArtinSoluble.eps p (ArtinSoluble.ofAbsGaloisRat p g))) / LocalCharacterField.weilAbsoluteValue v g) ^ ((if ArtinSoluble.Place.ofQ p v ∈ E.P then 1 else -1) * (2 * i.1 - n) : ℤ)

variable (δ) in
abbrev chars : Top.Chars 𝔫.fld (n + 1) ℂ := Sh.PatchedCuspForms.smooth (sd 𝔫) (fun i => (δ i).comp (lc 𝔫 Q)) (fun _ i => i) e

variable (h : IsTuple Q P)
include h

theorem exists_finite {R : Type} [CommRing R] [ArtinSoluble.CA.IsCNL R] [ArtinSoluble.PComplete p R] [Algebra ℤ_[p] R] [Ints p R] (f : O →+* R) {δ : _ → Q.H →* Rˣ} (nb : Numbers δ (P.map f)) :
    ∃ (O' : Type) (_ : CommRing O') (_ : ArtinSoluble.CA.IsCNL O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra ℤ_[p] O') (a : O →+* O') (g : O' →+* R) (δ' : _ → Q.H →* O'ˣ),
      IsLocalHom g ∧ Function.Injective g ∧ g.comp a = f ∧ IsTuple Q (P.map a) ∧ Numbers δ' (P.map a) ∧ δ = fun i => (Units.map g.toMonoidHom).comp (δ' i) := by
  have := h.finite; have := LocalCharacterField.isScal p R
  obtain ⟨O', _, cnl, d, dvr, _, a, g, _, loc, inj, rfl, r⟩ := LocalCharacterField.exists_range f nb
  obtain ⟨δ', rfl⟩ : ∃ δ' : _ → Q.H →* O'ˣ, δ = fun i => (Units.map g.toMonoidHom).comp (δ' i) := by
    choose δ' r using r
    exact ⟨fun i => .mk' (δ' i) fun x y => Units.map_injective (f := g.toMonoidHom) inj (by simp only [map_mul, r]), funext fun i => MonoidHom.ext fun x => (r i x).symm⟩
  have := g.charZero
  have : IsLocalHom (a : O →+* O') := ⟨fun x => not_imp_not.1 fun m => (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' (a : O →+* O')
    (RingHom.Finite.of_comp_finite (f := algebraMap ℤ_[p] O) (by rwa [a.comp_algebraMap, RingHom.finite_algebraMap])).to_isIntegral (IsLocalRing.maximalIdeal O'))).ge m⟩
  exact ⟨O', _, cnl, d, dvr, _, a, g, δ', loc, inj, rfl, TupleFiniteness.tuple_map h a, LocalCharacterField.numbers_of_map inj nb, rfl⟩

variable (nb : Numbers δ P)
include nb

theorem small (i a) : (δ i a).1 - 1 ∈ IsLocalRing.maximalIdeal O := Interpolation₂.numbers_small h.toIsRep nb i a

theorem isLow : Sh.PatchedCuspForms.IsLow (sd 𝔫) (fun i => (δ i).comp (lc 𝔫 Q)) (fun _ i => i) (lv 𝔫 Q) := by
  refine ⟨𝔫.isLev Q 0, fun _ _ _ _ l => Nat.cast_lt.2 l, fun v m => (LocalCharacterField.turn_turn (sd 𝔫) v).surjective.forall.2 fun i => ?_⟩
  simp only [LocalCharacterField.unweightedCharacter_turn, MonoidHom.comp_apply]
  by_cases wd : v ∈ Cx.wild p _
  swap
  · filter_upwards [(LocalCharacterField.tendsto_idele v).eventually ((RatioDeterminant.near_tame (lc 𝔫 Q) wd).and (RatioDeterminant.near_tame (RatioDeterminant.rc 𝔫 Q) wd))] with u ⟨l, r⟩
    rw [LocalCharacterField.part_self] at l r
    rw [LocalCharacterField.eps_map, RatioDeterminant.eps_eq 𝔫 (r.trans (map_one Q.toCl).symm), l]
    simp only [map_one, one_zpow, mul_one]
  obtain ⟨c, alg⟩ := h.alg
  filter_upwards [(LocalCharacterField.tendsto_idele v).eventually (RatioDeterminant.near_unit.and (Sh.FixedFieldPlaces.pows_nhds (Set.finite_singleton v) (p ^ c)))] with u ⟨unit, y, k⟩
  replace unit : Valued.v u.1 = 1 := (congrArg Valued.v (Top.ev_idele_self v u)).symm.trans (unit v)
  replace unit : ‖u.1‖ = 1 := (Valued.toNormedField.norm_le_one_iff.2 unit.le).antisymm (Valued.toNormedField.one_le_norm_iff.2 unit.ge)
  obtain ⟨x, rfl⟩ : ∃ x, x ^ p ^ c = u := ⟨Cx.Lc.evU v y, by rw [← map_pow, k, LocalCharacterField.part_self, LocalCharacterField.ev_self]⟩
  rw [Units.val_pow_eq_pow_val, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ c))] at unit
  obtain ⟨v, rfl⟩ := RatioDeterminant.un_surjective 𝔫 v
  obtain ⟨w, r, -, I, -⟩ := ArtinSoluble.L.Op.CentralCharacterReciprocity.exists_W (K := 𝔫.fld) v x
  obtain ⟨d, l, ε⟩ := LocalCharacterField.at_weil (O := O) 𝔫 h.fixed m r
  replace wd := RatioDeterminant.ofQ_wild.2 ((RatioDeterminant.un_mem_wild_iff_char_eq 𝔫 Fact.out).1 wd)
  have alg := (alg _ (ArtinSoluble.ofAbsGaloisRat p w) ⟨ArtinSoluble.Place.ofAbsGaloisRat_mem_I_ofQ.2 (I unit), d.2⟩).2 wd i
  rw [← nb.wild _ wd _ d] at alg
  rw [map_pow, map_pow, map_pow, map_pow, ← zpow_natCast (Cx.eps _ _ _ _), zpow_comm, zpow_natCast, ← mul_pow, l, ε, ← map_zpow,
    if_congr (show un 𝔫 v ∈ (sd 𝔫).P ↔ _ from 𝔫.mem_P v) rfl rfl]
  exact Units.ext alg

theorem sum_mu (inj : Function.Injective e) {v : QPlace} (m : ArtinSoluble.Place.ofQ p v ∈ Q) (w : (pt 𝔫.fld v).W) : ∑ i, mu (chars 𝔫 e δ (pl 𝔫.fld v)) i (recip 𝔫.fld v w) =
    if v.char = p then smoothWildTrace E e P v w else e (Gal.toMat P.t (P.x (ArtinSoluble.ofAbsGaloisRat p w))).trace := by
  obtain ⟨u, r, nm⟩ : ∃ u : (AdelicSymplecticBasics.Fv 𝔫.fld (un 𝔫 v))ˣ, recip 𝔫.fld v w = u ∧ ‖u.1‖ = LocalCharacterField.weilAbsoluteValue v w := ⟨_, rfl, LocalCharacterField.norm_recip w⟩
  obtain ⟨d, l, ε⟩ := LocalCharacterField.at_weil (O := O) 𝔫 h.fixed ((RatioDeterminant.un_mem_level_iff 𝔫 h.fixed).2 m) r
  rw [r]
  refine ((LocalCharacterField.turn_turn (sd 𝔫) (un 𝔫 v)).bijective.sum_comp (mu (chars 𝔫 e δ (un 𝔫 v)) · u)).symm.trans ?_
  split_ifs with c
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [LocalCharacterField.mu_turn, MonoidHom.comp_apply, l, ε, nm, nb.wild _ (RatioDeterminant.ofQ_wild.2 c) _ d, if_congr (show un 𝔫 v ∈ (sd 𝔫).P ↔ _ from 𝔫.mem_P v) rfl rfl]; rfl
  · simp only [LocalCharacterField.mu_tame _ _ _ (mt (RatioDeterminant.un_mem_wild_iff_char_eq 𝔫 Fact.out).1 c), MonoidHom.comp_apply, l, LocalCharacterField.trace_eq nb m d, map_sum]

theorem unlinked (inj : Function.Injective e)
    (irr : ∀ w ∈ tames Q, ∀ i k, i ≠ k → ∃ g : F.G, ↑g ∈ w.D ∧ (δ i (Q.loc w g)).1 ≠ algebraMap ℤ_[p] O (F.ε g) * δ k (Q.loc w g)) : ∀ v ∈ lv 𝔫 Q, Unlinked (chars 𝔫 e δ v) := fun v m => by
  have := h.finite
  have pm := LocalCharacterField.p_mem p O
  by_cases wd : v ∈ Cx.wild p _
  · exact LocalCharacterField.unlinked_wild _ _ e inj pm wd
  have su := (LocalCharacterField.turn_turn (n := n + 1) (sd 𝔫) v).surjective
  refine su.forall₂.2 fun i k ne => not_forall.1 fun eq => ?_
  simp only [LocalCharacterField.mu_tame _ _ _ wd, ← LocalCharacterField.eps_tame (sd 𝔫) e wd, ← e.map_mul, inj.eq_iff] at eq
  have mem := Q.mem_primes.1 ((RatioDeterminant.mem_level_iff₂ 𝔫 h.fixed).1 m)
  obtain ⟨g, d, ne⟩ := irr _ ⟨mem, fun w => wd (RatioDeterminant.pl_pr_eq_self 𝔫 v 0 ▸ (𝔫.stagePlace_wild _ 0).1.2 w)⟩ i k (ne_of_apply_ne _ ne)
  obtain ⟨ε, hε⟩ : ∃ ε : Q.H →* O, ∀ {x g}, Q.toCl g = Q.art x → ε x = algebraMap ℤ_[p] O (F.ε g) :=
    ⟨(algebraMap ℤ_[p] O).toMonoidHom.comp ((Units.coeHom _).comp ((Q.desc F.ε).comp Q.art.toMonoidHom)), fun e => by rw [← Q.desc_toCl Q.has_ε, e]; rfl⟩
  rw [← hε (Q.artin_loc mem g d).symm] at ne
  refine ne (LocalCharacterField.eq_of_idele 𝔫 h.fixed pm (χ := (Units.coeHom O).comp (δ i)) (ψ := ε * (Units.coeHom O).comp (δ k)) (fun x => ?_) (fun u => (eq u).trans (congrArg (· * _) ?_)) g)
  · have : ε x - 1 ∈ IsLocalRing.maximalIdeal O := Ideal.mem_of_dvd _ (by
      simpa only [hε (Q.toCl_out _), map_natCast, map_sub, map_one] using map_dvd (algebraMap ℤ_[p] O) (show (p : ℤ_[p]) ∣ F.ε (Q.out (Q.art x)) - 1 from F.mu _ (Q.out _).2)) pm
    change (δ i x).1 - ε x * δ k x ∈ _
    convert sub_mem (sub_mem (small h nb i x) this) (Ideal.mul_mem_left _ (ε x) (small h nb k x)) using 1; ring
  · have r := RatioDeterminant.rc_part 𝔫 h.fixed (T := {v}) (a := Top.idele v u) (by rintro _ n rfl; exact (n m).elim)
    rw [LocalCharacterField.part_self] at r
    rw [hε (Q.toCl_out _), LocalCharacterField.eps_map, RatioDeterminant.eps_eq 𝔫 (r.trans (Q.toCl_out _).symm)]; rfl

end ArtinAllFields.EF.MC.TupleDescent
