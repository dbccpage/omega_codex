import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.CyclicExtensions.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Form

noncomputable section
namespace ArtinSoluble.C.Zeta.CyclicExtensions
open TateFactors Z.PadicHeckeCharacter Function
open Finset (range)
open AutomorphicRepresentationsGL (Hecke)
open LocalCoefficients.BaseChangeRankOne (heckeCharCompNorm)

variable {F L : IntermediateField ℚ Qb} [NumberField F] [NumberField L] {ξ : grp F →* ℂˣ} {δ : Hecke F}

theorem place_surjective₅ : Surjective (pl F) := fun v =>
  ⟨⟨_, (WeilDeligneTheory.ptV F v).max⟩, IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV F v).ov⟩

variable (F L) in
def dn (w : Pl L) : Pl F := pl F (surjInv place_surjective₅ w)

theorem placeBelow_place (le : F ≤ L) (V) : dn F L (pl L V) = pl F V :=
  (place_eq_iff_exists_smul F).2 (((place_eq_iff_exists_smul L).1 (surjInv_eq place_surjective₅ _)).imp fun _ h => ⟨IntermediateField.fixingSubgroup_antitone le h.1, h.2⟩)

theorem image_place_eq_preimage_placeBelow (le : F ≤ L) {S : Set QPlace} (st : ∀ g ∈ grp F, ∀ v ∈ S, g • v ∈ S) : pl L '' S = dn F L ⁻¹' (pl F '' S) :=
  Set.Subset.antisymm (Set.image_subset_iff.2 fun V m => ⟨V, m, (placeBelow_place le V).symm⟩) (place_surjective₅.forall.2 fun V ⟨U, m, e⟩ =>
    ((place_eq_iff_exists_smul F).1 (e.trans (placeBelow_place le V))).elim fun g h => ⟨V, h.2 ▸ st g h.1 U m, rfl⟩)

theorem weil_eq (le : F ≤ L) (V) : (Z.PadicHeckeCharacter.pt L V).W = (Z.PadicHeckeCharacter.pt F V).W ⊓ grp L := (LocalCoefficients.Loc.WeilGroupRankOne.weil.sub (Z.PadicHeckeCharacter.pt F V) (Z.PadicHeckeCharacter.pt L V) ⟨le, rfl⟩).1

theorem cont (η : Hecke F) (w) : Continuous (η.loc w) := η.loc_cont w

theorem indep (v : Pl F) (P Q a b c d) : let x : WeilDeligneTheory.Pt := ⟨F, inferInstance, v, P, a, b⟩; let y : WeilDeligneTheory.Pt := ⟨F, inferInstance, v, Q, c, d⟩
    sat x = sat y ∧ gam x = gam y := by
  have q (x : WeilDeligneTheory.Pt) : x.q = x.v.asIdeal.absNorm := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi x).2.2.2
  refine ⟨rfl, funext₂ fun χ s => ?_⟩
  simp only [gam, tateEpsilonFactor, WeilDeligneTheory.tate, dx, WeilDeligneTheory.sd, q]
  rfl

theorem sat_pt (V χ) : sat (WeilDeligneTheory.ptV F (pl F V)) χ = sat (Z.PadicHeckeCharacter.pt F V) χ :=
  congrFun (indep (pl F V) _ _ (WeilDeligneTheory.ptV F (pl F V)).max (WeilDeligneTheory.ptV F (pl F V)).ov (Z.PadicHeckeCharacter.pt F V).max (Z.PadicHeckeCharacter.pt F V).ov).1 χ

theorem gam_pt (V χ s) : gam (WeilDeligneTheory.ptV F (pl F V)) χ s = gam (Z.PadicHeckeCharacter.pt F V) χ s :=
  congrFun₂ (indep (pl F V) _ _ (WeilDeligneTheory.ptV F (pl F V)).max (WeilDeligneTheory.ptV F (pl F V)).ov (Z.PadicHeckeCharacter.pt F V).max (Z.PadicHeckeCharacter.pt F V).ov).2 χ s

theorem eulerFactor_ptV_eq_pt (V χ) (s : ℂ) :
    1 - sat (WeilDeligneTheory.ptV F (pl F V)) χ * ((pl F V).asIdeal.absNorm : ℂ) ^ s = 1 - sat (Z.PadicHeckeCharacter.pt F V) χ * ((Z.PadicHeckeCharacter.pt F V).q : ℂ) ^ s :=
  congrArg₂ (fun (a : ℂ) (q : ℕ) => 1 - a * (q : ℂ) ^ s) (sat_pt V χ) (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi (Z.PadicHeckeCharacter.pt F V)).2.2.2.symm

theorem res_heckeCharCompNorm_loc (le : F ≤ L) (η : Hecke F) (V) : Res (Z.PadicHeckeCharacter.pt F V) (Z.PadicHeckeCharacter.pt L V) (η.loc (pl F V)) ((heckeCharCompNorm le η).loc (pl L V)) :=
  ⟨cont η _, cont (heckeCharCompNorm le η) _, fun w h => (DFunLike.congr_fun (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc le η V.ideal V.isMaximal) _).trans
    (congrArg (η.loc (pl F V)) (BaseChangeAndInduction.SupportCharacterSeparation.localNorm_reciprocity (x := Z.PadicHeckeCharacter.pt F V) (y := Z.PadicHeckeCharacter.pt L V) ⟨le, rfl⟩ ⟨w, h⟩ w.2))⟩

theorem isAv_comp_norm {p} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {η : Hecke F} {χ} (h : Z.IsPadicAvatar₂ ι η χ) (le : F ≤ L) : Z.IsPadicAvatar₂ ι (heckeCharCompNorm le η) χ :=
  ⟨char_res h.char (IntermediateField.fixingSubgroup_antitone le), fun V n w => (h.loc V n ⟨w, ((weil_eq le V).le w.2).1⟩).trans
    (congrArg (fun u : ℂˣ => ι u) ((res_heckeCharCompNorm_loc le η V).eq ⟨w, ((weil_eq le V).le w.2).1⟩ w.2).symm)⟩

theorem hasProd_push {α β : Type} {d : α → β} {f : α → ℂ} {g : β → ℂ} (h : ∀ v, HasProd (fun w : {w // d w = v} => f w) (g v))
    {S : Set β} {a} (k : HasProd (fun w : d ⁻¹' S => f w) a) : HasProd (fun v : S => g v) a :=
  HasProd.sigma ((Equiv.sigmaSubtypeFiberEquivSubtype d (p := (· ∈ d ⁻¹' S)) (q := (· ∈ S)) fun _ => .rfl).hasProd_iff.2 k) fun v => h v

theorem hasProd_finite {α : Type} {S : Set α} (h : S.Finite) (f : α → ℂ) : HasProd (fun v : S => f v) (∏ᶠ v ∈ S, f v) := by
  lift S to Finset α using h
  exact finprod_mem_coe_finset f S ▸ S.hasProd f

variable (L ξ δ) in
structure Ext : Prop where
  le : F ≤ L
  pos : 0 < orderOf ξ
  ker : ∀ g : grp F, g.1 ∈ grp L ↔ ξ g = 1
  loc : ∀ V w, δ.loc (pl F V) (recip F V w) = ξ ⟨w, mem_grp w⟩

namespace Ext
variable (c : Ext L ξ δ) (V : QPlace)
include c

theorem cuts : Cuts (Z.PadicHeckeCharacter.pt F V) (Z.PadicHeckeCharacter.pt L V) (δ.loc (pl F V)) := by
  have : δ.loc (pl F V) ^ orderOf ξ = 1 := MonoidHom.ext (recip_surj.forall.2 fun w => by
    rw [MonoidHom.pow_apply, c.loc, ← MonoidHom.pow_apply, pow_orderOf_eq_one]; rfl)
  refine ⟨⟨c.le, rfl⟩, cont δ _, Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one this) c.pos, fun w => ?_⟩
  exact ((SetLike.ext_iff.1 (weil_eq c.le V) w.1).trans (and_iff_right w.2)).trans ((c.ker ⟨w, mem_grp w⟩).trans (c.loc V w).congr_left.symm)

theorem card : orderOf (δ.loc (pl F V)) * Nat.card {w // dn F L w = pl F V} = orderOf ξ := by
  have key (a b : grp F) : pl L (a.1 • V) = pl L (b.1 • V) ↔ a⁻¹ * b ∈ (δ.loc (pl F V)).range.comap ξ := by
    simp only [place_eq_iff_exists_smul, Subgroup.mem_comap, MonoidHom.mem_range, (recip_surj (K := F) (v := V)).exists, c.loc]
    refine ⟨fun ⟨g, hg, e⟩ => ?_, fun ⟨w, e⟩ => ?_⟩
    · lift g to grp F using IntermediateField.fixingSubgroup_antitone c.le hg
      have : ((g * a)⁻¹ * b).1 • V = V := by simp [mul_smul, ← e]
      obtain ⟨w, hw, m⟩ := LocalCoefficients.Loc.WeilGroupRankOne.weil.dense (Z.PadicHeckeCharacter.pt F V) L inferInstance ((g * a)⁻¹ * b).1 ⟨congrArg QPlace.ideal this, Subtype.prop _⟩
      lift w to grp F using mem_grp (K := F) (v := V) ⟨w, hw⟩
      have := (c.ker (w⁻¹ * ((g * a)⁻¹ * b))).1 (by rw [Subgroup.coe_mul, Subgroup.coe_inv]; exact m)
      rw [map_mul, map_inv, inv_mul_eq_one] at this
      exact ⟨⟨w, hw⟩, this.trans (by simp [(c.ker g).1 hg])⟩
    · obtain ⟨u, hu, e⟩ : ∃ u : grp F, u.1⁻¹ • V = V ∧ ξ u = ξ (a⁻¹ * b) :=
        ⟨⟨w, mem_grp w⟩, QPlace.ext ((LocalCoefficients.Loc.WeilGroupRankOne.weil.le _).2 w⁻¹.2).1, e⟩
      exact ⟨_, (c.ker (b * u⁻¹ * a⁻¹)).2 (by simp [e]), by simp [mul_smul, hu]⟩
  have : ((δ.loc (pl F V)).range.comap ξ).index = Nat.card {w // dn F L w = pl F V} := by
    refine Nat.card_eq_of_bijective (Quotient.lift (fun a : grp F => ⟨pl L (a.1 • V), (placeBelow_place c.le _).trans ((place_eq_iff_exists_smul F).2 ⟨a, a.2, rfl⟩).symm⟩)
      fun a b h => Subtype.ext ((key a b).2 (QuotientGroup.leftRel_apply.1 h))) ⟨?_, fun ⟨w, e⟩ => ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ e; exact QuotientGroup.eq.2 ((key a b).1 (congrArg Subtype.val e))
    · obtain ⟨U, rfl⟩ := place_surjective₅ w
      obtain ⟨g, hg, rfl⟩ := (place_eq_iff_exists_smul F).1 (e.symm.trans (placeBelow_place c.le U))
      exact ⟨⟦⟨g, hg⟩⟧, rfl⟩
  rw [← this, Subgroup.index_comap, ← card_range c.pos, ← card_range (φ := δ.loc (pl F V)) (c.cuts V).pos,
    ← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_bot_left]
  exact Subgroup.relIndex_mul_relIndex _ _ _ bot_le (Set.range_subset_iff.2 (recip_surj.forall.2 fun w => ⟨_, (c.loc V w).symm⟩))

theorem fibre (η : Hecke F) {f : Pl L → ℂ} (g : ∀ v : Pl F, ((AdelicSymplecticBasics.Fv F v)ˣ →* ℂˣ) → ℂ)
    (h : ∀ V, f (pl L V) = ∏ i ∈ range (orderOf (δ.loc (pl F V))), g _ (η.loc (pl F V) * δ.loc (pl F V) ^ i)) (v) :
    HasProd (fun w : {w // dn F L w = v} => (f w)⁻¹) (∏ i ∈ range (orderOf ξ), (g v ((η.mul (δ.pow i)).loc v))⁻¹) := by
  have n : orderOf (δ.loc v) * Nat.card {w // dn F L w = v} = orderOf ξ := by obtain ⟨V, rfl⟩ := place_surjective₅ v; exact c.card V
  have := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (right_ne_zero_of_mul (n.trans_ne c.pos.ne')))
  have e (w : {w // dn F L w = v}) : f w = ∏ i ∈ range (orderOf (δ.loc v)), g v (η.loc v * δ.loc v ^ i) := by
    obtain ⟨V, e⟩ := place_surjective₅ w.1
    obtain rfl : pl F V = v := by rw [← placeBelow_place c.le, e]; exact w.2
    rw [← e, h]
  have l (i : ℕ) : (η.mul (δ.pow i)).loc v = η.loc v * δ.loc v ^ i := MonoidHom.ext fun u => by
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Hecke.loc_apply]; rfl
  suffices (∏ i ∈ range (orderOf ξ), (g v ((η.mul (δ.pow i)).loc v))⁻¹) = ∏ w : {w // dn F L w = v}, (f w)⁻¹ from this ▸ hasProd_fintype _
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, inv_inj]
  simp only [e, l, Finset.prod_const, ← n, Finset.card_univ, Nat.card_eq_fintype_card]
  induction Fintype.card {w // dn F L w = v} with
  | zero => simp
  | succ k ih => simp only [Nat.mul_succ, Finset.prod_range_add, ih, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, pow_one]

theorem hasProd_fibre_eulerFactor (η : Hecke F) (s v) :
    HasProd (fun w : {w // dn F L w = v} => (eu (heckeCharCompNorm c.le η) w s)⁻¹) (∏ i ∈ range (orderOf ξ), (eu (η.mul (δ.pow i)) v s)⁻¹) :=
  c.fibre η (f := (eu (heckeCharCompNorm c.le η) · s)) (fun v χ => 1 - sat (WeilDeligneTheory.ptV F v) χ * (v.asIdeal.absNorm : ℂ) ^ (-s)) (fun V =>
    (eulerFactor_ptV_eq_pt (F := L) V ((heckeCharCompNorm c.le η).loc (pl L V)) (-s)).trans (((c.cuts V).euler (res_heckeCharCompNorm_loc c.le η V) (-s)).trans
      (Finset.prod_congr rfl fun i _ => (eulerFactor_ptV_eq_pt (F := F) V (η.loc (pl F V) * δ.loc (pl F V) ^ i) (-s)).symm))) v

theorem hasProd_fibre_gammaFactor (odd : Odd (orderOf ξ)) (η : Hecke F) (s v) :
    HasProd (fun w : {w // dn F L w = v} => (ga (heckeCharCompNorm c.le η) w s)⁻¹) (∏ i ∈ range (orderOf ξ), (ga (η.mul (δ.pow i)) v s)⁻¹) :=
  c.fibre η (f := (ga (heckeCharCompNorm c.le η) · s)) (fun v χ => gam (WeilDeligneTheory.ptV F v) χ s) (fun V =>
    (gam_pt (F := L) V ((heckeCharCompNorm c.le η).loc (pl L V)) s).trans (((c.cuts V).gam_eq (res_heckeCharCompNorm_loc c.le η V) (odd.of_dvd_nat ⟨_, (c.card V).symm⟩) s).trans
      (Finset.prod_congr rfl fun i _ => (gam_pt (F := F) V (η.loc (pl F V) * δ.loc (pl F V) ^ i) s).symm))) v

theorem bracket_compNorm_eq_prod {η : Hecke F} {S T : Set (Pl F)} (odd : T = ∅ ∨ Odd (orderOf ξ)) (fin : T.Finite) (fin' : (dn F L ⁻¹' T).Finite) {A} {B : ℕ → ℂ → ℂ}
    (a : IsEntireLGammaQuotient (heckeCharCompNorm c.le η) (dn F L ⁻¹' S) (dn F L ⁻¹' T) A) (b : ∀ i : ℕ, IsEntireLGammaQuotient (η.mul (δ.pow i)) S T (B i)) :
    A = ∏ i ∈ range (orderOf ξ), B i := by
  choose d x b using b
  obtain ⟨y, hy⟩ := a.2
  obtain ⟨z, hz⟩ := ((range (orderOf ξ)).image x).exists_le
  refine a.unique ⟨Differentiable.finset_prod fun i _ => d i, max y z, fun s hs => ?_⟩
  obtain ⟨P, hP, -⟩ := hy s (max_lt_iff.1 hs).1
  choose! Q hQ e using fun i hi => b i s ((hz _ (Finset.mem_image_of_mem x hi)).trans_lt (max_lt_iff.1 hs).2)
  have E := c.hasProd_fibre_eulerFactor η s
  refine ⟨P, hP, ?_⟩
  rw [Finset.prod_apply, Finset.prod_congr rfl e, Finset.prod_mul_distrib, (hasProd_push (f := fun w => (eu (heckeCharCompNorm c.le η) w s)⁻¹) (S := Sᶜ) E hP).unique (hasProd_prod hQ)]
  obtain rfl | odd := odd
  · simp only [Set.preimage_empty, finprod_mem_empty, Finset.prod_const_one]
  have G := c.hasProd_fibre_gammaFactor odd η s
  rw [(hasProd_push (f := fun w => (ga (heckeCharCompNorm c.le η) w s)⁻¹) G (hasProd_finite fin' fun w => (ga (heckeCharCompNorm c.le η) w s)⁻¹)).unique
      (hasProd_finite fin fun v => ∏ i ∈ range (orderOf ξ), (ga (η.mul (δ.pow i)) v s)⁻¹)]
  simp only [finprod_mem_eq_finite_toFinset_prod _ fin]
  rw [Finset.prod_comm]

end Ext
end ArtinSoluble.C.Zeta.CyclicExtensions
