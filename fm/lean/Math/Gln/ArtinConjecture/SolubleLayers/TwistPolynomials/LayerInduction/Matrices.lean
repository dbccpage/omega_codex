import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.Configuration
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.Independence
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Pluecker
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum

section
variable {A A' F P : Type} [CommRing A] [CommRing A'] [Field F] [Fintype P] [DecidableEq P]

theorem principalMinor_map₃ (j : A →+* A') (G : Matrix P P A) : pminor (G.map j) = fun J => j (pminor G J) := funext fun _ => (j.map_det _).symm

def dn (F : Type) [Field F] : F →+* DualNumber F := algebraMap _ _
@[simp] theorem dn_fst (x : F) : (dn F x).fst = x := rfl
@[simp] theorem dn_snd (x : F) : (dn F x).snd = 0 := rfl

variable {t : P → DualNumber F} (ht : ∀ i, (t i).fst = 0)
include ht

theorem shift_eps (a : Finset P → F) (J) : (shift (fun J => dn F (a J)) t J).fst = a J ∧
    (shift (fun J => dn F (a J)) t J).snd = ∑ i ∈ Jᶜ, a (insert i J) * (t i).snd := by
  unfold shift
  generalize Jᶜ = S
  induction S using Finset.induction_on generalizing J with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_powerset_insert hi, Finset.sum_insert hi, show ∑ K ∈ S.powerset, dn F (a (J ∪ insert i K)) * ∏ i ∈ insert i K, t i =
        (∑ K ∈ S.powerset, dn F (a (insert i J ∪ K)) * ∏ i ∈ K, t i) * t i by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun K hK => by rw [Finset.prod_insert fun h => hi (Finset.mem_powerset.1 hK h)]; simp; ring]
    simp [-Finset.insert_union, ih, ht, add_comm]

theorem unit_eps {a : Finset P → F} (h : a ∅ = 1) : IsUnit (ev (fun J => dn F (a J)) t) := by
  rw [show ev _ t = shift (fun J => dn F (a J)) t ∅ by simp [ev, shift], TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp only [shift_eps ht, h, isUnit_one]

theorem slope_eps {a : Finset P → F} (h : a ∅ = 1) {i} (hi : t i = 0) :
    (slope (fun J => dn F (a J)) t {i}).snd = ∑ j, br a i j * (t j).snd := by
  have e : shift (fun J => dn F (a J)) t ∅ * slope (fun J => dn F (a J)) t {i} = shift (fun J => dn F (a J)) t {i} := by
    rw [← show ev (fun J => dn F (a J)) t = shift (fun J => dn F (a J)) t ∅ by simp [ev, shift]]
    exact Ring.mul_inverse_cancel_left _ _ (unit_eps ht h)
  have e1 := congrArg TrivSqZeroExt.fst e
  have e2 := congrArg TrivSqZeroExt.snd e
  simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, shift_eps ht, h, one_mul] at e1 e2
  rw [eq_sub_of_add_eq e2, e1, Finset.sum_subset (Finset.subset_univ {i}ᶜ) (by simp [hi]), Finset.compl_empty, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp [br, Finset.pair_comm i j]; ring

theorem snd_bracket_slope_eq_sum (G : Matrix P P F) {z w} (n : z ≠ w) : (br (slope (fun J => dn F (pminor G J)) t) z w).snd =
    ∑ x, (G z x * G x w * G w z + G z w * (G w x * G x z)) * (t x).snd := by
  have u := unit_eps ht (a := pminor G) det_isEmpty
  rw [← principalMinor_map₃] at u ⊢
  rw [slope_pminor u, bracket_principalMinor _ n]
  rw [ev_pminor] at u
  have e : matrixResolventSlope (G.map (dn F)) t * _ = _ := nonsing_inv_mul_cancel_right _ (G.map (dn F)) u
  generalize matrixResolventSlope (G.map (dn F)) t = H at *
  simp only [mul_add, mul_one, ← mul_assoc, ← Matrix.ext_iff, Matrix.add_apply, mul_apply (M := H * diagonal t), mul_diagonal] at e
  have e1 : ∀ a b, (H a b).fst = G a b := fun a b => by simpa [TrivSqZeroExt.fst_sum, ht] using congrArg TrivSqZeroExt.fst (e a b)
  have e2 : ∀ a b, (H a b).snd = -∑ x, G a x * (t x).snd * G x b := fun a b => eq_neg_of_add_eq_zero_left (by
    simpa [TrivSqZeroExt.snd_sum, ht, e1] using congrArg TrivSqZeroExt.snd (e a b))
  simp [e1, e2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {B Δ : Type} [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]
  [Fintype B] [DecidableEq B] {w : B → Place p} {cB : B → B} {Q : Gal D L L' Δ}

theorem P_eq {A : Type} [CommRing A] (j : C.O →+* A) {χ e G} (h : pminor G = C.A L χ w e) : C.P L j χ w e = pminor (G.map j) := by
  rw [principalMinor_map₃, h]; rfl

namespace TwistConfiguration
variable (X : TwistConfiguration C Q w cB)

theorem down₀ {A : Type} [CommRing A] (u : B → A) (t : X.Z → A) : C.down L L' X.χ (Sum.elim w X.z) (Sum.elim u t) =
    Sum.elim u fun y => Fintype.card Δ * t y := by simpa [X.triv] using X.down X.s₀ u t

theorem exists_eps (q : B) : ∃ t : B ⊕ X.Z → DualNumber C.Ω, (∀ i, (t i).fst = 0) ∧ (∀ s, C.down L L' (X.χ * X.η s) (Sum.elim w X.z) t = t) ∧
    (∀ q' ≠ q, t (inl q') = 0) ∧ (∀ f : _ → C.Ω, ∑ x, f x * (t x).snd = f (inl q)) ∧
    ∀ f : B × Δ ⊕ X.Z → C.Ω, ∑ x, f x * ((t ∘ Sum.map Prod.fst id) x).snd = ∑ l, f (inl (q, l)) := by
  refine ⟨Sum.elim (fun x => if x = q then DualNumber.eps else 0) 0, by simp [apply_ite TrivSqZeroExt.fst], fun s => ?_, by simp +contextual, by simp [apply_ite TrivSqZeroExt.snd],
    by simp [Fintype.sum_prod_type_right, apply_ite TrivSqZeroExt.snd]⟩
  rw [X.down]; simp [Pi.zero_def]

theorem sum_bracket_up_eq_sum_bracket_twist (e) {q q' : B} (n : q ≠ q') : Fintype.card Δ * ∑ l, br (C.P L' C.inc X.χ (Sum.elim (Q.up w) X.z) e) (inl (q, 1)) (inl (q', l)) =
    ∑ s, br (C.P L C.inc (X.χ * X.η s) (Sum.elim w X.z) e) (inl q) (inl q') := by
  obtain ⟨t, t1, t2, t3, t4, t5⟩ := X.exists_eps q'
  have a1 : C.P L' C.inc X.χ (Sum.elim (Q.up w) X.z) e ∅ = 1 := by rw [Ctx.P, X.isArtinSituation.reg.A_empty, map_one]
  have t1' : ∀ i : B × Δ ⊕ X.Z, ((t ∘ Sum.map Prod.fst id) i).fst = 0 := fun i => t1 _
  have := congrArg TrivSqZeroExt.snd (X.isArtinSituation.deriv ((dn _).comp C.inc) e t (unit_eps t1' a1) (a := inl (q, 1)) (Q.free (X.sp q)))
  simp only [t2, DualNumber.snd_mul, TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast, zero_mul, add_zero,
    X.isArtinSituation.dual.card, ← Q.card] at this
  rw [← t5, ← slope_eps t1' a1 (i := inl (q, 1)) (t3 q n)]
  exact this.trans (Finset.sum_congr rfl fun s _ => (slope_eps t1 (X.P_empty C.inc s _ e) (t3 q n)).trans (t4 _))

theorem exists_lift (big : 3 ≤ Fintype.card B) (e) {g : Matrix (B ⊕ X.Z) (B ⊕ X.Z) C.O} (hg : pminor g = C.A L X.χ (Sum.elim w X.z) e)
    (sk : IsSkew (Sum.map cB X.cZ) g) (gen : Generic (g.map C.inc)) (un : ∀ a b, b ≠ Sum.map cB X.cZ a → IsUnit (g a b)) :
    ∃ G, pminor G = C.A L' X.χ (Sum.elim (Q.up w) X.z) e ∧ Normal Prod.fst (Fintype.card Δ : C.O) g G ∧ Above g.toBlocks₁₁ G.toBlocks₁₁ ∧
      IsSkew X.c G.toBlocks₁₁ ∧ Varies cB (G.map C.inc).toBlocks₁₁ := by
  have : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  have eg := P_eq C.inc hg
  obtain ⟨G₀, h₀⟩ := X.nice'.toPasses.exists_matrix Q.lay' X.lines'
    (Sum.forall.2 ⟨fun a _ => Q.split_smul (X.sp a.1) (Q.γ _).2, by simp [X.ne]⟩) e
  have cp : ∀ t : X.Z → C.Ω, Sum.elim (0 : B × Δ → C.Ω) t = Sum.elim (0 : B → C.Ω) t ∘ Sum.map Prod.fst id := fun t => by ext (a | a) <;> rfl
  obtain ⟨G, eG, nG⟩ := gen.exists_normal (π := Prod.fst) (m := (Fintype.card Δ : C.Ω)) (by simp) G₀ (fun t => by
      rw [h₀, cp, X.isArtinSituation.artin, Fintype.prod_eq_single X.s₀, X.triv, mul_one, X.down₀, eg]
      intro s hs
      simp [X.down, hs, ev, zero_pow_eq, X.P_empty])
    fun a => ⟨∑ s ∈ {X.s₀}ᶜ, slope (C.P L C.inc (X.χ * X.η s) (Sum.elim w X.z) e) (Sum.elim 0 0) {inl a.1}, fun t ht => by
      rw [h₀, cp] at ht ⊢
      have := X.isArtinSituation.deriv C.inc e _ ht.isUnit (a := inl a) (Q.free (X.sp a.1))
      rw [X.isArtinSituation.dual.card, ← Q.card, Fintype.sum_eq_add_sum_compl X.s₀, X.triv, mul_one, X.down₀, eg] at this
      rw [this]; congr 1
      exact Finset.sum_congr rfl fun s hs => by rw [X.down, if_neg (by simpa using hs)]; rfl⟩
  rw [h₀] at eG
  obtain ⟨ab, va, uq⟩ := nG.unique (cB := cB) gen Q.prime big (fun d => by
      rw [eG]
      refine funext fun J => congrArg C.inc (congrFun (X.isArtinSituation.invariant (Q.γ d).2 ?_ e) J)
      rintro (a | y)
      · have := Q.smul_up (w := w) (Q.γ d) a; rwa [Q.sec] at this
      · obtain ⟨x, hx, d, hd, -, h⟩ := Q.hub (X.hz y).2.2.2 (Q.γ d).2
        exact ⟨x, hx, by simp [← h, mul_smul, Place.mem_D.1 hd]⟩)
    (fun z a q' => by
      obtain ⟨t, t1, t2, t3, t4, t5⟩ := X.exists_eps q'
      have t1' : ∀ i : B × Δ ⊕ X.Z, ((t ∘ Sum.map Prod.fst id) i).fst = 0 := fun i => t1 _
      have e1 : C.P L' ((dn _).comp C.inc) X.χ (Sum.elim (Q.up w) X.z) e = fun J => dn _ (pminor G J) := by rw [eG]; rfl
      have e2 : C.P L ((dn _).comp C.inc) X.χ (Sum.elim w X.z) e = fun J => dn _ (pminor (g.map C.inc) J) := by rw [← eg]; rfl
      have := congrArg TrivSqZeroExt.snd (X.isArtinSituation.hub ((dn _).comp C.inc) e t (by rw [e1]; exact unit_eps t1' det_isEmpty)
        (a := inl a) (z := inr z) inl_ne_inr (Q.free (X.sp a.1)) (X.hz z).2.2.2 (X.nice.through _))
      have t2 := t2 X.s₀
      rw [X.triv, mul_one] at t2
      rwa [t2, e1, e2, snd_bracket_slope_eq_sum t1' _ inr_ne_inl, snd_bracket_slope_eq_sum t1 _ (by simp), t4, t5] at this)
    fun q q' n n' h => by
      rw [eG, ← eg] at h
      obtain hp | ⟨-, s, ns, us, fu⟩ := X.alt
      · have : p * ∑ l, br (C.A L' X.χ (Sum.elim (Q.up w) X.z) e) (inl (q, 1)) (inl (q', l)) = br (pminor g) (inl q) (inl q') :=
          C.inc_injective (by simpa only [br, Ctx.P, hg, hp, map_mul, map_sum, map_sub, map_natCast] using h)
        refine (C.isUnit_iff _).1 ((un (inl q) (inl q') (by simpa)).mul (un (inl q') (inl q) (by simpa [← X.cover.invB.eq_iff] using n'.symm))).neg ?_
        rw [← bracket_principalMinor _ (by simpa using n.symm), ← this]; simp
      · rw [X.sum_bracket_up_eq_sum_bracket_twist e n.symm, us, Finset.sum_pair ns, X.triv, mul_one, add_eq_left] at h
        have h1 : br (C.A L (X.χ * X.η s) w e) q q' = 0 := C.inc_injective (by simpa [br, Ctx.P, Ctx.A, Set.image_pair] using h)
        obtain ⟨U, hU⟩ := exists_univ (two_ne C) X.cover.invB (rk D L)
        have := fu U hU.toSkewPair (br (fun J => .X (e, J)) q q') (by simpa [br, Ctx.P] using congrArg C.red h1)
        simp only [br, map_sub, map_mul, MvPolynomial.aeval_X] at this
        exact neg_ne_zero.2 (mul_ne_zero (hU.ne_zero X.cover.invB e n') (hU.ne_zero X.cover.invB e (mt X.cover.invB.eq_iff.2 n'.symm)))
          ((bracket_principalMinor (U e) n.symm).symm.trans this)
  have ic := X.lines'.invol Q.step.upper
  have dg := uq (dagger (Sum.map X.c X.cZ) G) (by
      have sk' := sk
      simp only [IsSkew, Sum.forall, Sum.map_inl, Sum.map_inr] at sk'
      constructor <;> simp [dagger, nG.inrInrEq, nG.wz, nG.zw, X.cover.comm, sk'])
    (funext fun J => by
      simp only [pminor_dagger ic.injective, eG, Ctx.P, (X.nice'.toPasses.fe Q.step.upper X.lines' X.nice'.anti).2]
      simp [← mul_assoc, ← mul_pow])
  obtain ⟨G, rfl⟩ : ∃ G' : Matrix _ _ C.O, G'.map C.inc = G := by
    suffices ∀ a b, ∃ x, C.inc x = G a b by choose G' h using this; exact ⟨of G', Matrix.ext h⟩
    have : IsLocalHom C.red := ⟨fun x h => (C.isUnit_iff x).2 h.ne_zero⟩
    have : Infinite (IsLocalRing.ResidueField C.O) := .of_surjective (IsLocalRing.ResidueField.lift C.red)
      (C.red_surjective.forall.2 fun x => ⟨IsLocalRing.residue _ x, rfl⟩)
    rintro (a | a) (b | b)
    · obtain ⟨d, H, d0, hH⟩ := exists_integral_gauge (R := C.O) (G := G) fun J => ⟨_, (congrFun eG J).symm⟩
      obtain ⟨z, -⟩ := gen.cycle
      obtain ⟨x, hx⟩ := ((un (inl b.1) (inr z) (by simp)).mul (un (inr z) (inl a.1) (by simp))).dvd
        (a := H (inl a) (inl b) * H (inl b) (inr z) * H (inr z) (inl a))
      have hH : ∀ a b, C.inc (H a b) = d a * G a b / d b := congrFun₂ hH
      refine ⟨x, mul_left_cancel₀ (mul_ne_zero (gen.qz b.1 z) (gen.zq a.1 z)) ?_⟩
      have h := congrArg C.inc hx
      simp only [map_mul, hH, nG.wz, nG.zw, map_apply] at h ⊢
      have := d0 (inl a); have := d0 (inl b); have := d0 (inr z)
      rw [← h]; field_simp
    exacts [⟨_, (nG.wz a b).symm⟩, ⟨_, (nG.zw b a).symm⟩, ⟨Fintype.card Δ * g (inr a) (inr b), by simp [nG.inrInrEq]⟩]
  have i := C.inc_injective
  rw [principalMinor_map₃] at eG
  exact ⟨G, funext fun J => i (congrFun eG J), ⟨fun a b => i (by rw [map_mul, map_natCast]; exact nG.inrInrEq a b), fun a b => i (nG.wz a b), fun a b => i (nG.zw a b)⟩,
    ⟨fun q q' h k l => i (ab.inv q q' h k l), fun q q' k => i (by rw [map_sum]; exact ab.push q q' k)⟩,
    fun a b => i (by rw [map_neg]; exact neg_eq_iff_eq_neg.1 (congrFun₂ dg (inl a) (inl b))), va⟩

end TwistConfiguration

structure Mats (C : Ctx D) (Q : Gal D L L' Δ) (w : B → Place p) (cB : B → B) extends TwistConfiguration C Q w cB where
  g : Pair (B ⊕ Z) C.O
  M : Pair (B × Δ ⊕ Z) C.O
  en : enough (Fintype.card Δ * rk D L) ≤ Fintype.card {q // cB q = q}
  hg : ∀ e, pminor (g e) = C.A L χ (Sum.elim w z) e
  hM : ∀ e, pminor (M e) = C.A L' χ (Sum.elim (Q.up w) z) e
  situation_map_inc : IndependenceSetting c cB cZ (rk D L) (fun e => (g e).map C.inc) fun e => (M e).map C.inc
  situation_map_red : IndependenceSetting c cB cZ (rk D L) (fun e => (g e).map C.red) fun e => (M e).map C.red
  varies : ∀ e, Varies cB ((M e).map C.inc).toBlocks₁₁

theorem diff_map {A A' : Type} [CommRing A] [CommRing A'] (j : A →+* A') (g : Pair B A) : (diff fun e => (g e).map j) = (diff g).map j := by
  ext; simp [diff]

theorem exists_mats (Q : Gal D L L' Δ) (am : C.Ample L) (hw : Lines D L w cB) (sp : ∀ i, (w i).Split D.K L')
    (en : enough (Fintype.card Δ * rk D L) ≤ Fintype.card {q // cB q = q}) : Nonempty (Mats C Q w cB) := by
  obtain ⟨X⟩ := nonempty_twistConfiguration Q am hw sp
  have ic := X.lines.invol Q.step.lower
  have iZ := X.lz.invol Q.step.lower
  have er := even_rk Q.step.lower.reached.le_K
  have c1 : 1000 * (_ + 1) ≤ _ := en
  have c2 := Nat.le_mul_of_pos_left (rk D L) Q.prime.pos
  have c3 := Fintype.card_subtype_le fun q => cB q = q
  have c4 := X.big
  obtain ⟨U, hU⟩ := exists_univ (two_ne C) ic (rk D L)
  have : IsLocalHom C.red := ⟨fun x h => (C.isUnit_iff x).2 h.ne_zero⟩
  obtain ⟨g, hg, sk, rg, sg⟩ := (hU.general (two_ne C) ic er (le_trans (by unfold enough; omega)
    (Fintype.card_le_of_injective _ (Subtype.map_injective (p := fun q => cB q = q) (by simp) inl_injective)))).exists_skew C.Ω C.red C.red_surjective ic hU.skew
    (am.inC Q.lay X.lines (Sum.forall.2 ⟨fun i _ hx => Q.step.galois.le (sp i hx), fun y => (X.hz y).2.2.1⟩) X.nice.toPasses)
    (X.nice.toPasses.fe Q.step.lower X.lines X.nice.anti).2 (X.full U hU.toSkewPair)
  have s0 : Spec (ents fun e => (g e).map C.inc) (ents fun e => (g e).map C.red) := Spec.of_hom C.inc C.red (by simp) (ents g)
  have hg' : ∀ e, pminor (g e) = C.A L X.χ (Sum.elim w X.z) e := fun e => funext fun J => congrFun hg (e, J)
  choose G G1 G2 G3 G4 G5 using fun e => X.exists_lift (by omega) e (hg' e) (sk e)
    (generic_of_spec X.cover.invB iZ X.ne (by omega) (two_ne C) hU (s0.trans sg) e)
    fun a b n => (C.isUnit_iff _).2 (mt (by simpa [ents] using sg (.X (e, a, b))) (hU.ne_zero ic e n))
  have sit : ∀ (F : Type) [Field F] [Infinite F] (j : C.O →+* F), (2 : F) ≠ 0 → (diff fun e => (g e).map j).rank ≤ rk D L →
      Spec (ents fun e => (g e).map j) (ents U) → IndependenceSetting X.c cB X.cZ (rk D L) (fun e => (g e).map j) fun e => (G e).map j := by
    intro F _ _ j h2 hr s
    have pr : SkewPair (Sum.map cB X.cZ) (rk D L) fun e => (g e).map j := ⟨fun e a b => by simp [sk e a b], hr⟩
    exact ⟨X.cover, er, h2, fun e => by constructor <;> simp [(G2 e).inrInrEq, (G2 e).wz, (G2 e).zw],
      fun e => ⟨fun q q' h k l => congrArg j ((G3 e).inv q q' h k l), fun q q' k => (map_sum j _ _).symm.trans (congrArg j ((G3 e).push q q' k))⟩,
      ⟨fun e a b => pr.skew e (inl a) (inl b), (rank_submatrix_le (diff fun e => (g e).map j) inl inl).trans hr⟩,
      fun e a b => (congrArg j (G4 e a b)).trans (map_neg j _), dominant_univ (two_ne C) X.cover.invB iZ X.ne er (by omega) (by omega) pr hU s⟩
  rw [← diff_map] at rg
  exact ⟨⟨X, g, G, en, hg', G1, sit _ _ two_ne_zero rg (s0.trans sg), sit _ _ (two_ne C) (s0.rank_le.trans rg) sg, G5⟩⟩

end ArtinSoluble.G.LayerInduction
