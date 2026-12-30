import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.Matrices
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Unfolding
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CyclotomicDerivative
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {F P B Z Δ ι κ σ σ' : Type} [Field F] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Fintype Z] [DecidableEq Z]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ] {cB : B → B} {cZ : Z → Z}

theorem InZariskiClosure.spec {S : Set (σ → F)} {x} (h : InZariskiClosure S x) {a : σ' → F} (φ : (σ → F) → σ' → F) (hφ : ∀ s, (φ · s) ∈ reg x)
    (hs : ∀ y ∈ S, Spec a (φ y)) : Spec a (φ x) := fun f hf => by
  have := h.map (S' := {y | Spec a y}) φ hφ (.of_forall hs) (MvPolynomial.map (algebraMap ℤ F) f)
  simp only [MvPolynomial.eval_map] at this
  exact this fun y hy => hy f hf

theorem HasRegularEntries.pminor {x : σ → F} {M : _ → Matrix P P F} (h : HasRegularEntries x M) (J : Finset P) : (fun y => pminor (M y) J) ∈ reg x :=
  (HasRegularEntries.det_adj (M := fun y => (M y).submatrix (Subtype.val : J → P) Subtype.val) fun a b => h a b).1

theorem SatisfiesResolventIdentity.poly {G G' : Matrix P P F} {t} (h : SatisfiesResolventIdentity G (diagonal t) G') : ev (pminor G) t ≠ 0 ∧ slope (pminor G) t = pminor G' := by
  obtain ⟨h1, rfl⟩ := sl_iff.1 h
  rw [← ev_pminor] at h1
  exact ⟨h1, slope_pminor h1.isUnit⟩

theorem limit_spec {c : P → P} {G : Pair (P ⊕ Z) F} {H} (h2 : (2 : F) ≠ 0) {g : κ → P} {b}
    (s : SlopesTo True (Sum.map c cZ) (inl ∘ g) b fun e => pminor (G e)) (f : ι → κ) (inj : Function.Injective (g ∘ f))
    (h : ∀ k, k ∈ Set.range f ∨ c (g k) = g k) (l : Limit c cZ G (Set.range (g ∘ f)) H) :
    Spec (fun e => part f (b e)).uncurry (polys fun e => (H e).submatrix (g ∘ f) (g ∘ f)) := by
  refine InZariskiClosure.spec l (fun y => polys fun e => (pairOfEntryList y e).submatrix (g ∘ f) (g ∘ f))
    (fun x => HasRegularEntries.pminor (M := fun y => (pairOfEntryList y x.1).submatrix (g ∘ f) (g ∘ f)) (fun _ _ => reg_apply _) x.2) ?_
  rintro y ⟨t, t1, t2, t3⟩
  choose G' G1 G2 using t3
  have := (s t (fun k => (h k).elim (fun ⟨i, e⟩ => t2 _ ⟨i, congrArg g e⟩) fun e => by
    have := t1 (inl (g k))
    rw [map_inl, e] at this
    exact mul_left_cancel₀ h2 (by rw [Function.comp]; linear_combination this)) fun _ => t1).comp
    fun x : Bool × Finset ι => (⟨x.1, (G1 _).poly.1⟩, x.2.image f)
  refine Eq.subst (motive := Spec _) (funext fun x => ?_) this
  simp only [(G1 _).poly.2, part, Finset.image_image]
  exact (congrFun (part_pminor_eq_pminor_submatrix (inl_injective.comp inj) _) x.2).trans (congrArg (pminor · x.2) (Matrix.ext fun a b => G2 _ _ ⟨a, rfl⟩ _ ⟨b, rfl⟩))

theorem Attains.le_rank [IsAlgClosed F] {c : P → P} {G : Pair (P ⊕ Z) F} {n} (h : Attains c (Limit c cZ G) n) (h2 : (2 : F) ≠ 0)
    {M : Pair {a // c a = a} F} (hM : ∀ e, IsSkew id (M e))
    (s : SlopesTo True (Sum.map c cZ) (inl ∘ Subtype.val) (fun e => pminor (M e)) fun e => pminor (G e)) : n ≤ (diff M).rank := by
  obtain ⟨ι, _, f, D, inj, hf, hD, hn, l⟩ := h
  have := Classical.decEq ι
  let k : ι → {a // c a = a} := fun i => ⟨_, hf i⟩
  have := limit_spec h2 s k inj (fun a => .inr a.2) l
  simp only [part_pminor_eq_pminor_submatrix (Function.Injective.of_comp (f := Subtype.val) (g := k) inj)] at this
  obtain ⟨H, s, hH, e⟩ := Spec.alt (G := fun e => (M e).submatrix k k) (fun e a b => hM e (k a) (k b)) this
  have r1 := s.rank_le.trans (rank_submatrix_le (diff M) k k)
  have r2 : (H true).rank ≤ 0 := (alt_rank_le_iff (hH _)).2 fun J hJ => (congrFun e (true, J)).trans
    ((alt_rank_le_iff (M := (0 : Matrix ι ι F)) (by simp [IsSkew])).1 (by simp) J hJ)
  have r3 := (alt_rank_le_iff hD).2 fun J hJ => (congrFun e (false, J)).symm.trans ((alt_rank_le_iff (hH false)).1 le_rfl J hJ)
  have r4 := rank_add (diff H) (H true)
  rw [show diff H + H true = H false from sub_add_cancel _ _] at r4; omega

structure Main (c : B × Δ → B × Δ) (cZ : Z → Z) (n : ℕ) (G : Pair (B × Δ ⊕ Z) F) (W : Finset B) : Prop where
  all : All c (Limit c cZ G) {a | a.1 ∈ W} (diff (free G))
  rank : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a b : κ → B × Δ), (∀ k, (a k).1 ∈ W) → (∀ k, (b k).1 ∈ W) →
    ((diff (free G)).submatrix a b).rank ≤ n

theorem IndependenceSetting.main [Infinite F] {c : B × Δ → B × Δ} {r g} {G : Pair _ F} (S : IndependenceSetting c cB cZ r g G) (I : IndepU cB r (free G))
    (bd : ¬ Attains c (Limit c cZ G) (Fintype.card Δ * r + 2)) {W Y : Finset B} (hW : ∀ q, cB q ∈ W ↔ q ∈ W) (sp : ∀ q ∈ Y, cB q ∉ Y)
    (dj : ∀ q ∈ W, q ∉ Y) (hY : 3 * (Fintype.card Δ * r) + 2 * r + Fintype.card Δ * W.card + W.card ≤ Y.card)
    (hI : Fintype.card Δ * r + 2 ≤ Nat.card {q // q ∈ W ∧ cB q = q}) : Main c cZ (Fintype.card Δ * r) G W := by
  have al := all_of_translates (isLim_limit c cZ G) S.cover S.two S.skew S.translates I.indep S.even
    (hI.trans (Nat.card_le_card_of_injective _ (Subtype.map_injective (fun _ h => h.2) Function.injective_id))) bd
    (fun a b e => ⟨.prodCongr (.refl _) (.mulLeft (b.2 / a.2)), Prod.ext e (div_mul_cancel _ _), fun _ => rfl,
      fun e x y => (S.above e).inv x.1 y.1 _ x.2 y.2⟩) hW sp dj hY
  obtain ⟨s, s1, s2, -⟩ := S.cover.section (X := ∅) (by simp [Loose])
  exact ⟨al, fun a b ha hb => not_lt.1 fun h => bd ((isLim_limit c cZ G).attains S.cover.inv S.two al (skew_diff S.skew)
    (by simp [S.cover.comm, hW]) ((S.even.mul_left _).add even_two)
    (hI.trans (Nat.card_le_card_of_injective _ (Subtype.map_injective (f := s) (fun q h => by simp [s1, ← s2, h]) (Function.LeftInverse.injective s1))))
    (a := a) (b := b) ha hb (by omega))⟩

theorem Above.ev_two {g : Matrix B B F} {G} (h : Above g G) {γ : Δ} (tw : Two γ) (t : B → F) :
    ev (pminor G) (t ∘ Prod.fst) = ev (pminor g) t * ev (pminor (om γ G)) t := by
  have : Above (1 + diagonal t * g) (1 + diagonal (t ∘ Prod.fst) * G) :=
    ⟨by simp [one_apply, h.inv], fun q q' k => by by_cases e : q = q' <;> simp [one_apply, e, Finset.sum_add_distrib, ← Finset.mul_sum, h.push]⟩
  simp only [ev_pminor, this.det_two tw]
  congr 2; ext; simp [om, one_apply, tw.ne.symm]; ring

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {w : B → Place p} {Q : Gal D L L' Δ}

theorem P_eq_principalMinor_map (j : C.O →+* F) {χ} {G : Pair B C.O} (h : ∀ e, pminor (G e) = C.A L χ w e) : C.P L j χ w = fun e => pminor ((G e).map j) :=
  funext fun e => P_eq j (h e)

theorem P_free (j : C.O →+* F) {χ} {z : Z → Place p} {G : Pair _ C.O} (h : ∀ e, pminor (G e) = C.A L χ (Sum.elim w z) e) (e) :
    C.P L j χ w e = pminor (free (fun e => (G e).map j) e) :=
  (Ctx.P_comp (w := Sum.elim w z) j inl e).trans (by rw [P_eq j (h e), part_pminor_eq_pminor_submatrix inl_injective]; rfl)

namespace Mats
variable (X : Mats C Q w cB)

theorem bound : ¬ Attains X.c (Limit X.c X.cZ fun e => (X.M e).map C.red) (Fintype.card Δ * rk D L + 2) ∧
    (Attains X.c (Limit X.c X.cZ fun e => (X.M e).map C.red) (Fintype.card Δ * rk D L) →
      ¬ Attains X.c (Limit X.c X.cZ fun e => (X.M e).map C.inc) (Fintype.card Δ * rk D L + 2)) := by
  have fL := Q.step.upper
  let f : {a // X.c a = a} → B × Δ ⊕ X.Z := inl ∘ Subtype.val
  obtain ⟨ψ, ps, an, -, s1, s2, -⟩ := X.nice'.toPasses.unfold True fL X.lines' (f := f) (by
    rintro (a | y) h
    · have n : X.c a ≠ a := fun e => h ⟨⟨a, e⟩, rfl⟩
      exact ⟨inl_injective.ne n, fun ⟨b, e⟩ => n (X.cover.inv.injective (inl_injective e ▸ b.2))⟩
    · simp [f, X.ne]) (fun _ => X.nice'.anti) (Set.finite_empty.image _)
  have l := X.lines'.comp (f := f) (c' := id) (inl_injective.comp Subtype.val_injective) fun a => congrArg inl a.2.symm
  have fi : FreeInert D L' L' _ _ id := ⟨fL, ⟨le_rfl, fun g a h b => mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b), ⟨0, by simp⟩,
    fun g h => mul_mem (fL.conj_mem g h) (inv_mem h)⟩, fun _ _ => .inl inf_le_right, l, fun _ => inf_le_right,
    l.distinct, l.distinct, fun _ => Place.mem_prime_self _ _, fun i _ h => ⟨i, h⟩⟩
  rw [P_eq_principalMinor_map _ X.hM] at s1 s2
  rw [← Q.rk]
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · obtain ⟨M, h1, h2⟩ := ps.resid_alt (an trivial) fi ps.reg
    rw [← funext fun e => (h2 e).2] at s2
    have := (h.le_rank (two_ne C) h1.skew s2).trans h1.rank; omega
  · obtain ⟨M, h1, h2⟩ := ps.descent (an trivial) fi ps.reg fun a e =>
      (C.exists_steep Q.lay' l (i := a) rfl (Q.split_smul (X.sp _) (Q.γ _).2) e).imp fun χ h => ⟨h.1.twist, h.2.1, h.1.reg, h.1.reg, h.2.2⟩
    rw [← funext fun e => (h1 e).2.2] at s1
    have := (h'.le_rank two_ne_zero (fun e => (h1 e).1) s1).trans (h2 fun H hH =>
      h.le_rank (two_ne C) (fun e => (hH e).1) (by rw [funext fun e => (hH e).2.2]; exact s2))
    omega

include X in
theorem inert : Fintype.card Δ * rk D L + 2 ≤ Nat.card {q // cB q = q} := by
  rw [Nat.card_eq_fintype_card]; exact le_trans (by unfold enough; omega) X.en

theorem indepκ : IndepU cB (rk D L) (free fun e => (X.M e).map C.red) := by
  intro α β _ _ _ _ a b f h
  have S := X.situation_map_red
  have key := fun g => h.det_ne_of_full (g := g) S.cover.invB S.even S.two
    (le_trans (by have := Nat.le_mul_of_pos_left (rk D L) Q.prime.pos; unfold enough; omega) X.en)
  have h0 := key _ S.pair.rank (by
    have := X.full.part (X.lines.invol Q.step.lower) inl_injective (c' := cB) fun _ => rfl
    simp only [P_eq_principalMinor_map _ X.hg, part_pminor_eq_pminor_submatrix inl_injective] at this
    exact this)
  obtain hp | ⟨h2, s, ns, us, fu⟩ := X.alt
  · exact (above_mat S.above).det_p h0 p hp
  obtain ⟨γ, γ1, γ2⟩ := (Nat.card_eq_two_iff' (1 : Δ)).1 (by simpa)
  have tw : Two γ := ⟨γ1, fun k => (em _).imp_right (γ2 k)⟩
  rw [(above_mat S.above).det_two tw]
  refine mul_ne_zero h0 fun z => key _ (S.rank_omega_block_le tw (by simpa only [h2] using X.inert) (by simpa only [h2] using X.bound.1)) ?_
    (.trans (congrArg det (by ext (i | i) j <;> simp [om, sumIndexedMatrix, mat]; ring)) z)
  suffices e : C.P L C.red (X.χ * X.η s) w = fun e => pminor (om γ (free (fun e => (X.M e).map C.red) e)) by rw [e] at fu; exact fu
  refine funext fun e => ev_injective fun t => by_contra fun hn => ?_
  obtain ⟨t, n1, n2⟩ := near_inter (reg_inv (sub_mem (reg_ev _ id reg_apply) (reg_ev _ id reg_apply)) (sub_ne_zero.2 hn)).2
    (reg_inv (reg_ev (x := (0 : B → C.κ)) (pminor (free (fun e => (X.g e).map C.red) e)) id reg_apply) (by simp [ev_pminor])).2
  have hb : C.IsArtinFormalismSituation L L' X.η X.χ w (Q.up w) Prod.fst :=
    ⟨X.isArtinSituation.dual, Q.above X.lw.distinct X.sp, X.isArtinSituation.isChar, X.isArtinSituation.moves, X.isArtinSituation.reg, fun a => X.isArtinSituation.through (inl a)⟩
  have := hb.artin C.red e t
  simp only [show ∀ s, C.down L L' (X.χ * X.η s) w t = t from fun s => funext fun q => congrFun (X.down s t 0) (inl q)] at this
  rw [us, Finset.prod_pair ns, X.triv, mul_one, P_free _ X.hg, P_free _ X.hM, (S.above e).ev_two tw] at this
  exact n1 (sub_eq_zero.2 (mul_left_cancel₀ n2 this.symm))

theorem indepΩ : IndepU cB (rk D L) (free fun e => (X.M e).map C.inc) := fun α β _ _ _ _ a b f h z =>
  X.indepκ α β a b f h ((det_sumIndexedMatrix_map C.red (free X.M)).trans (by
    rw [(map_eq_zero_iff _ C.inc_injective).1 ((det_sumIndexedMatrix_map C.inc (free X.M)).symm.trans z), map_zero]))

end Mats

theorem exists_main (Q : Gal D L L' Δ) (am : C.Ample L) {v : ι → Place p} {c} (hv : Lines D L v c) (sp : ∀ i, (v i).Split D.K L')
    (en : enough (Fintype.card Δ * rk D L) ≤ Fintype.card {i // c i = i}) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (w : B → Place p) (cB : B → B) (j : ι → B) (W : Finset B) (X : Mats C Q w cB),
      w ∘ j = v ∧ Function.Injective j ∧ (∀ i, cB (j i) = j (c i)) ∧ (∀ i, j i ∈ W) ∧ (∀ q, q ∈ Set.range j ∨ D.Good (w q)) ∧
      Main X.c X.cZ (Fintype.card Δ * rk D L) (fun e => (X.M e).map C.red) W ∧ Main X.c X.cZ (Fintype.card Δ * rk D L) (fun e => (X.M e).map C.inc) W := by
  obtain ⟨n, hn⟩ : ∃ n, 3 * (Fintype.card Δ * rk D L) + 2 * rk D L + Fintype.card Δ * Fintype.card ι + Fintype.card ι ≤ n := ⟨_, le_rfl⟩
  obtain ⟨y, ly, hy⟩ := exists_free Q.lay' ((Set.finite_range v).image _) (Fin n)
  obtain ⟨X⟩ := exists_mats Q am (hv.sum (ly L Q.step.lower Q.step.galois.le) fun i => (hy i).2.1) (Sum.forall.2 ⟨sp, fun i => (hy i).2.2.1⟩)
    (en.trans (Fintype.card_le_of_injective _ (Subtype.map_injective (by simp) inl_injective)))
  let W : Finset (ι ⊕ Fin n ⊕ Fin n) := Finset.univ.disjSum ∅
  let Y : Finset (ι ⊕ Fin n ⊕ Fin n) := Finset.disjSum ∅ (Finset.univ.disjSum ∅)
  have hI : Fintype.card Δ * rk D L + 2 ≤ Nat.card {q // q ∈ W ∧ Sum.map c Sum.swap q = q} := by
    rw [Nat.card_eq_fintype_card]
    exact le_trans (by unfold enough; omega) (en.trans (Fintype.card_le_of_injective _ (Subtype.map_injective (by simp [W]) inl_injective)))
  have S := X.situation_map_red
  have at' := attains_rank (isLim_limit _ _ _) S.cover S.two S.skew S.translates X.indepκ.indep S.even (le_self_add.trans X.inert) (Y := Y) (by simp [Y]) (by simp [Y]; omega)
  refine ⟨_, _, _, _, _, inl, W, X, rfl, inl_injective, fun _ => rfl, by simp [W], by simp [hy], S.main X.indepκ X.bound.1 (Y := Y) ?_ ?_ ?_ ?_ hI,
    X.situation_map_inc.main X.indepΩ (X.bound.2 at') (Y := Y) ?_ ?_ ?_ ?_ hI⟩ <;> simp [W, Y, hn]

theorem extend_pair {c : ι → ι} {j : ι → B} (hc : Function.Involutive c) (hB : Function.Involutive cB) (inj : Function.Injective j)
    (hj : ∀ i, cB (j i) = j (c i)) {r} {H : Pair ι F} (h : SkewPair c r H) : ∃ H' : Pair B F, SkewPair cB r H' ∧ H = fun e => (H' e).submatrix j j := by
  let E : Matrix B ι F := (1 : Matrix B B F).submatrix id j
  refine ⟨fun e => E * H e * Eᵀ, ⟨fun e a b => ?_, ?_⟩, by ext; simp [E, mul_apply, one_apply, inj.eq_iff]⟩
  · have : ∀ a i, E (cB a) (c i) = E a i := by simp [E, one_apply, ← hj, hB.injective.eq_iff]
    simp only [mul_apply, transpose_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [← hc.bijective.sum_comp, Finset.sum_comm, ← hc.bijective.sum_comp]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [this, this, h.skew]; ring
  · rw [diff, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans h.rank)

end ArtinSoluble.G.LayerInduction
