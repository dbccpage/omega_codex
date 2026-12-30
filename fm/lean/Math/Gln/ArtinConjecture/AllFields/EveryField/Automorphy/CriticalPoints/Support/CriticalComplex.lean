import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Support.Annihilator
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Support.LocalDataRing
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant.IdeleCompletion
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalSupport
open CategoryTheory ArtinSoluble.CA Gal IsLocalRing Function Sh
open scoped RankInduction₂.Fr
open ArtinAllFields.OperatorCalculus (tens)
variable {p N : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} {S : D.K.Lev} {A B L κ : Type} [CommRing A] [CommRing B] [Field L] [CharZero L] {d : ℤ}

theorem exists_onto (g : A →+* L) (θ : κ → L) : ∃ (A' : Type) (_ : CommRing A') (i : A →+* A') (t : κ → A') (g' : A' →+* L), Surjective g' ∧ g'.comp i = g ∧ g' ∘ t = θ ∧
    ∀ c, g' c ≠ 0 → ∃ Q : MvPolynomial κ A, Q.eval₂ g θ ≠ 0 ∧ ∀ {B : Type} [CommRing B] (f : A →+* B) τ, ∃ f' : A' →+* B, f'.comp i = f ∧ f' ∘ t = τ ∧ f' c = Q.eval₂ f τ := by
  open MvPolynomial in
  refine ⟨MvPolynomial L (MvPolynomial κ A), inferInstance, MvPolynomial.C.comp MvPolynomial.C, fun k => .C (.X k), eval₂Hom (eval₂Hom g θ) id, fun l => ⟨.X l, by simp⟩,
    by ext; simp, by ext; simp, fun c ne => ?_⟩
  obtain ⟨z, h⟩ : ∃ z, eval₂Hom g θ (MvPolynomial.eval z c) ≠ 0 := by
    contrapose! ne
    have : MvPolynomial.map (eval₂Hom g θ) c = 0 := funext_set (fun _ => .range (Nat.cast : ℕ → L)) (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x m => by
      choose z h using fun i => m i trivial
      rw [map_zero, ← ne (z ·), MvPolynomial.map_eval]; simp only [comp_def, map_natCast, h]
    rw [coe_eval₂Hom, ← MvPolynomial.eval_map, this, map_zero]
  exact ⟨_, h, fun f τ => ⟨(eval₂Hom f τ).comp (MvPolynomial.eval z), by ext; simp, by ext; simp, rfl⟩⟩

variable (S) in
abbrev HeckeIndex : Type := {v : D.K.Prime // v ∉ S.primes} × ℕ
def HeckeIndex.val (P : RankInduction₂.Dat D.K N A) (a : HeckeIndex S) : A := P.rev ⟨a.1, fun h => a.1.2 (S.mem_primes.2 (S.isLevel.2 h))⟩ a.2

section
variable {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)] {x : StageRingProduct R →+* A} {V : Tower N 𝔫.K R}

theorem op_push (ae : FactorsThroughGerm x) (φ : ∀ i : StageIndex₂, R' i.1 →+* R i.1) (a : HeckeIndex S) : 𝔫.op x ⊥ (𝔫.push S φ (𝔫.hecke N S R' a.1 a.2)) = 𝔫.op x ⊥ (𝔫.hecke N S R a.1 a.2) := by
  have : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, 𝔫.pl a.1 i.2 ∉ 𝔫.lev S i.2 := PatchedBaseChange.ae_snd (P := fun m => 𝔫.pl a.1 m ∉ 𝔫.lev S m) <| (𝔫.mem_lev S a.1).mono fun _ h => mt h.1 a.1.2
  exact patchOp_congr _ _ _ _ _ _ _ ae (this.mono fun i h => Oper.push_hecke _ subset_rfl (𝔫.isLev S _) (𝔫.isLev S _) _ h _)

theorem sharp_congr {y z : Datum N (StageRingProduct R) S} (a : y.η = z.η) (b : y.s = z.s) : 𝔫.sharp y = 𝔫.sharp z := by
  cases y; cases z; cases a; cases b; rfl

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp

theorem hecke_comm : HomotopyMultiplicities.Comm fun a : HeckeIndex S => (𝔫.op x ⊥ (𝔫.hecke N S R a.1 a.2)).app V := by
  have key {G : Type 1} [Ring G] {Y : ArtinAllFields.OperatorCalculus.Cx A} {op : G → (Y ⟶ Y)} (h : ∃ f : G →+* CategoryTheory.End Y, ⇑f = op) (T : HeckeIndex S → G) (c : ∀ a b, T a * T b = T b * T a) :
      HomotopyMultiplicities.Comm fun a => op (T a) := by
    obtain ⟨f, rfl⟩ := h
    exact fun a b => (Commute.map (c b a) f).eq
  exact key (RankInduction₂.InductionComplexes.opHom S 𝔫 x V) (fun a => 𝔫.hecke N S R a.1 a.2) fun a b => funext fun j => (Oper.hecke_comm 𝔫.X (𝔫.isLev S j.2) (𝔫.pl a.1 j.2) (𝔫.pl b.1 j.2) a.2 b.2).eq

structure Eqn (x : StageRingProduct R →+* A) (V : Tower N 𝔫.K R) (t : HeckeIndex S → A) (d : ℤ) (r : A) : Prop where
  out : Ann (fun a : HeckeIndex S => (𝔫.op x ⊥ (𝔫.hecke N S R a.1 a.2)).app V) t d r

theorem eqn_point (f : A →+* B) {t r} : Eqn (f.comp x) V t d r ↔ Ann (fun a : HeckeIndex S => (tens f).cx.map ((𝔫.op x ⊥ (𝔫.hecke N S R a.1 a.2)).app V)) t d r := by
  obtain ⟨e, h⟩ := RankInduction₂.InductionComplexes.point S 𝔫 x V f _ rfl
  exact .trans ⟨Eqn.out, .mk⟩ (ann_iso e fun a : HeckeIndex S => h (𝔫.hecke N S R a.1 a.2)).symm

variable [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra ℤ_[p] (R' j)] {y : Datum N (StageRingProduct R) S} (ok : y.Ok)
include ok

theorem blkWild_congr {z : Datum N (StageRingProduct R) S} (ok' : z.Ok) (h : ∀ (v : RankInduction₂.WildPrime D.K) i (g : Dec v.1), y.δ i (S.loc v.1.place g.1) = z.δ i (S.loc v.1.place g.1))
    {M} (B : Sh.Blk N M 𝔫.K) : 𝔫.blkWild y B = 𝔫.blkWild z B := by
  replace h (i a) : y.δ i (𝔫.toH S a) = z.δ i (𝔫.toH S a) := by
    rw [← S.prod_incl_proj (𝔫.toH S a), map_prod, map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases w : Wild v.1
    · obtain ⟨g, e⟩ := ArtinSoluble.toCl_surjective _ _ (S.proj v (𝔫.toH S a))
      rw [← e, ← ArtinSoluble.cl_coe, ← S.loc_place]; exact h ⟨v, w⟩ i ⟨⟨g, g.2.2⟩, g.2.1⟩
    · rw [RankInduction₂.LocusDeterminant.proj_tame 𝔫 ⟨v, w⟩]; simp only [map_one]
  have e (i) : 𝔫.X.wt (ArtinAllFields.Cx.wild p _) (𝔫.stageCharacter₂ y i) = 𝔫.X.wt (ArtinAllFields.Cx.wild p _) (𝔫.stageCharacter₂ z i) := Finset.prod_congr rfl fun k _ => MonoidHom.ext fun t => by
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, 𝔫.stageCharacter_part_wild ok, 𝔫.stageCharacter_part_wild ok', Datum.map, h]
  exact congrArg Functor.pi (funext fun i => congrArg (fun 𝔅 => onComplexes (Sh.ind 𝔅)) (by rw [parRel, parRel, e]))

variable {c : ℕ} (fin : 𝔫.IsFin y (p ^ c) V)
include fin

theorem Eqn.spread (ae : FactorsThroughGerm x) {g : A →+* L} {θ : HeckeIndex S → L} {r} (h : Eqn (g.comp x) ((𝔫.sharp y).obj V) θ d r) (ne : r ≠ 0) :
    ∃ Q : MvPolynomial (HeckeIndex S) A, Q.eval₂ g θ ≠ 0 ∧ ∀ {B : Type} [CommRing B] (f : A →+* B) t, Eqn (f.comp x) ((𝔫.sharp y).obj V) t d (Q.eval₂ f t) := by
  obtain ⟨A', _, i, t, g, su, rfl, rfl, H⟩ := exists_onto g θ
  obtain ⟨_, be⟩ := fin.betti ok (ae.comp i) (.inl rfl)
  rw [RingHom.comp_assoc] at h
  obtain ⟨c, ne, k⟩ := exists_eqn su be (by rw [map_natCast]; exact NeZero.ne _) ne ((eqn_point g).1 h)
  refine (H c ne).imp fun Q => And.imp_right fun H B _ f τ => ?_
  obtain ⟨f, rfl, rfl, e⟩ := H f τ
  rw [← e, RingHom.comp_assoc]; exact (eqn_point f).2 (k f)

theorem eqn_change [∀ j, IsSt p (R' j)] (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) {x : StageRingProduct R' →+* L} (ae : FactorsThroughGerm x) (t : HeckeIndex S → L) (d r) {V' : Tower N 𝔫.K R'}
    (b : ∀ i, Nonempty (ComplexBaseChangeData (φ i) (V i) (V' i))) : Eqn (x.comp (sqMap φ)) ((𝔫.sharp y).obj V) t d r ↔ Eqn x ((𝔫.sharp (y.map (sqMap φ))).obj V') t d r := by
  obtain ⟨g, k, ca, h⟩ := 𝔫.change_sharp φ ok ae (.inl rfl) fin (fun i => (b i).some) (NeZero.ne _).isUnit
  have un {Y : ArtinAllFields.OperatorCalculus.Cx L} {T : _ → (Y ⟶ Y)} (h : Ann T t d ((p ^ c : ℕ) ^ k * r)) : Ann T t d r := by
    have := (ann_isog (T' := T) (f := 𝟙 Y) (u := ((p ^ c : ℕ) ^ k : L)⁻¹) ⟨_, ⟨.ofEq (Category.id_comp _)⟩, ⟨.ofEq (Category.comp_id _)⟩⟩ fun _ => by simp).1 h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero _ (NeZero.ne _))] at this
  have := ann_isog (t := t) (j := d) (r := r) h fun a : HeckeIndex S => ca (𝔫.hecke N S R a.1 a.2)
  simp only [op_push ae φ] at this
  exact ⟨fun h => ⟨un (this.1 h.1)⟩, fun h => ⟨un (this.2 h.1)⟩⟩
end

variable (V : An.Block D 𝔫) [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] (y : Datum D.N A S) (j : ∀ u, An.NormalClosureIntegers (V.𝒦 u) →+* A) (w : A)

def roots : V.ι → Fin D.N → A := V.ordRoots V.𝒱 fun u k => (y.δ k (S.loc (V.idx u).1.1.place (frob (V.idx u).1.1)) ^ cond (V.s u) (1 : ℤ) (-1))⁻¹ *
  Units.map (algebraMap ℤ_[p] _).toMonoidHom (D.K.ε (frob (V.idx u).1.1) ^ D.h k)

theorem roots_dvd : ∃ c : ℕ, ∀ u a, roots V y u a ∣ p ^ c := by
  obtain ⟨c, h⟩ := Finite.exists_le fun a : V.ι × Fin D.N => (V.idx a.1).1.1.place.resDeg D.K.G * (V.𝒱.hw a.2 + a.2.rev)
  exact ⟨c, fun u a => Units.mul_right_dvd.2 (by rw [V.q_eq, Nat.cast_pow, ← pow_mul]; exact pow_dvd_pow _ (h (u, a)))⟩

theorem map_roots (φ : A →+* B) (al : φ.comp (algebraMap ℤ_[p] _) = algebraMap _ _) (y' : Datum D.N B S)
    (h : ∀ (v : RankInduction₂.WildPrime D.K) i (g : Dec v.1), φ (y.δ i (S.loc v.1.place g.1)) = y'.δ i (S.loc v.1.place g.1)) (u k) : φ (roots V y u k) = roots V y' u k := by
  have e : Units.map φ.toMonoidHom (y.δ k (S.loc _ (frob (V.idx u).1.1))) = y'.δ k (S.loc _ (frob (V.idx u).1.1)) := Units.ext (h (V.idx u).1 k ⟨_, (FixedFieldPlaces.isFrob_frob _).mem_D⟩)
  simp only [roots, An.Places.ordRoots]
  rw [← e, ← map_zpow (Units.map φ.toMonoidHom), ← map_inv (Units.map φ.toMonoidHom), ← al, Units.val_mul, Units.val_mul, map_mul, map_mul, map_pow, map_natCast]; rfl

variable [IsCNL A] [IsCNL B]

def test : Tower D.N 𝔫.K (TruncatedStageRing A) := fun i =>
  V.critTest (fun u => (algebraMap A (TruncatedStageRing A i.1)).comp (j u)) (algebraMap _ _ w) 0 fun u k => algebraMap _ _ (roots V y u k)

abbrev tow := (𝔫.sharp y.st).obj ((𝔫.blkWild y.st V.blk).obj (test V y j w))

theorem test_tower (ok : y.st.Ok) : IsTower V.set (test V y j w) := (V.isTest_crit _ _ _ (fun j => (ok.ring j).nil) _ _ _ (RankInduction₂.InductionComplexes.two_lt D)).isTower _

theorem test_fin (ok : y.st.Ok) : ∃ c, 𝔫.IsFin y.st (p ^ c) ((𝔫.blkWild y.st V.blk).obj (test V y j w)) := by
  obtain ⟨c, h⟩ := roots_dvd V y
  have : ∃ b : ℕ, IsSlope p V.set (p ^ b) (test V y j w) := V.isSlope_crit (c := c) V.𝒱 V.k 0 (fun j => (ok.ring j).nil) _ _ _ (RankInduction₂.InductionComplexes.two_lt D)
    (by have := D.two_le; change 2 ≤ 2 * D.b + 1; omega) fun i u a => by simpa only [map_pow, map_natCast] using map_dvd (algebraMap A (TruncatedStageRing A i.1)) (h u (a - 1))
  exact this.imp fun c => .blk V.blk _ c V.set_le (test_tower V y j w ok)

variable (A) in
theorem ae_lim : FactorsThroughGerm (Sh.lim A) := factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing A)) (isLim_lim A)

variable [Finite (ResidueField A)]
variable (A) in
def std : OO A →+* A := (RingEquiv.ofBijective _ (const_bij A)).symm
theorem std_const (a : A) : std A (RankInduction₂.Fr.const A a) = a := (RingEquiv.ofBijective _ (const_bij A)).symm_apply_apply a

theorem exists_stages (φ : A →+* B) [IsLocalHom φ] : ∃ ψ : ∀ i : StageIndex₂, TruncatedStageRing A i.1 →+* TruncatedStageRing B i.1, (∀ i a, ψ i (algebraMap _ _ a) = algebraMap _ _ (φ a)) ∧
    (Sh.lim B).comp (sqMap ψ) = ((RankInduction₂.Fr.const B).comp φ).comp ((std A).comp (Sh.lim A)) := by
  obtain ⟨ψ, h⟩ : ∃ ψ : ∀ i : StageIndex₂, TruncatedStageRing A i.1 →+* TruncatedStageRing B i.1, ∀ i a, ψ i (algebraMap _ _ a) = algebraMap _ _ (φ a) :=
    ⟨fun i => Ideal.quotientMap _ φ ((Ideal.pow_right_mono (maximalIdeal_comap φ).ge _).trans (Ideal.le_comap_pow _ _)), fun _ _ => rfl⟩
  refine ⟨ψ, h, RingHom.ext ((red_surjective A).forall.2 fun a => ?_)⟩
  obtain ⟨Φ, k⟩ : ∃ Φ : OO A → OO B, ∀ a, Φ (Pat.ultraLimitHom A a) = Pat.ultraLimitHom B (φ ∘ a) := ⟨ArtinSoluble.UltraRing.map (ArtinSoluble.UltraRing.map φ), fun _ => rfl⟩
  obtain ⟨c, e⟩ := (const_bij A).2 (Pat.ultraLimitHom A a)
  simp only [RingHom.comp_apply]
  rw [show sqMap ψ (Sh.red A a) = Sh.red B (φ ∘ a) from funext fun i => h i _, lim_red, lim_red, ← k, ← e, std_const]; exact k _

theorem tow_change (ok : y.st.Ok) (hp : ¬ IsUnit (p : B)) (φ : A →+* B) [IsLocalHom φ] {y' : Datum D.N B S} (sm : y'.Small) {w'} (e : ∀ k, φ (CriticalCoordinate.of y w k) = CriticalCoordinate.of y' w' k)
    (f : OO B →+* L) {t : HeckeIndex S → L} {r} : Eqn ((f.comp ((RankInduction₂.Fr.const B).comp φ)).comp ((std A).comp (Sh.lim A))) (tow V y j w) t d r ↔
      Eqn (f.comp (Sh.lim B)) (tow V y' (fun u => φ.comp (j u)) w') t d r := by
  have ok' := sm.ok ok.deep hp
  have st := ok'.ring
  have : ArtinSoluble.PComplete p B := .of_mem (maximalIdeal B) hp
  obtain ⟨ψ, h, pt⟩ := exists_stages φ
  have bc (i) : Nonempty (ComplexBaseChangeData (ψ i) (test V y j w i) (test V y' (fun u => φ.comp (j u)) w' i)) := by
    have := V.nonempty_baseChange_critical_test V.𝒱 V.k 0 (fun u k => algebraMap _ _ (roots V y u (k - 1))) (fun u => (algebraMap A (TruncatedStageRing A i.1)).comp (j u)) (RankInduction₂.InductionComplexes.two_lt D) (ok.ring _).nil (ψ i) (algebraMap _ _ w)
    have c (u) : (ψ i).comp ((algebraMap A _).comp (j u)) = (algebraMap _ _).comp (φ.comp (j u)) := RingHom.ext fun _ => h _ _
    simp only [h, c, show φ w = w' from e .w, map_roots V y φ ((padicIntHom_unique ..).trans (padicIntHom_unique ..).symm) y' fun v i g => e (.δ v i g)] at this
    exact this
  have H := eqn_change ok (test_fin V y j w ok).choose_spec ψ ((ae_lim B).comp f) t d r fun i => 𝔫.nonempty_baseChange_blkWild (B := V.blk) ψ ok V.set_le (test_tower V y j w ok) i (bc i).some
  have q (k) : sqMap ψ (algebraMap _ _ (CriticalCoordinate.of y w k)) = algebraMap _ _ (CriticalCoordinate.of y' w' k) := funext fun i => e k ▸ h i _
  rw [blkWild_congr (RankInduction₂.InductionComplexes.datum_valid_map ok st ψ) ok' fun v i g => Units.ext (q (.δ v i g)), RingHom.comp_assoc, pt,
    sharp_congr (y := y.st.map (sqMap ψ)) (z := y'.st) (funext₂ fun v i => q (.η v i)) (funext₂ fun v i => q (.s v i))] at H
  simpa only [RingHom.comp_assoc] using H

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalSupport
