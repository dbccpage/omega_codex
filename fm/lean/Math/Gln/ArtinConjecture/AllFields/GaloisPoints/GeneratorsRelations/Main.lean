import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Equations
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LiftingObstruction
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
noncomputable section
namespace ArtinAllFields.Gal.Pres
open ArtinSoluble ArtinSoluble.CA IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Frame F} {S : F.Lev} {R R₀ : Type} [CommRing R] [CommRing R₀]
  {P : GPt F n R} {𝔪 : Ideal R} {u : F.Prime} {Rs : Finset (Root F n)} {B : Finset F.G}

variable (n S B) in
abbrev Var : Type := Fin n ⊕ B × Fin (n + 1) × Fin (n + 1) ⊕ B × Fin n ⊕ (Σ v : wilds F, pos n (up v.1)) ⊕ tames S × Fin (n + 1)

def var : Var n S B → Coord F n := Sum.elim .t <| Sum.elim (fun q => .y q.1 q.2.1 q.2.2) <| Sum.elim (fun q => .e q.1 q.2) <|
  Sum.elim (fun q => .k q.1 q.2.1.1 q.2.1.2) fun q => .η q.1 q.2

theorem var_injective : Function.Injective (var : Var n S B → _) := by
  rintro (j | ⟨⟨g, _⟩, i, k⟩ | ⟨⟨g, _⟩, j⟩ | ⟨⟨v, _⟩, ⟨i, k⟩, _⟩ | ⟨⟨v, _⟩, i⟩)
    (j | ⟨⟨g, _⟩, i, k⟩ | ⟨⟨g, _⟩, j⟩ | ⟨⟨v, _⟩, ⟨i, k⟩, _⟩ | ⟨⟨v, _⟩, i⟩) e <;> cases e <;> rfl

theorem shape {A : Type} [CommRing A] [Algebra A R] (h : IsPt b S A P) : Shape S P := ⟨h.uni, h.k_tame, h.η_zero⟩

theorem isPt_near_universalPoint_map (f : Y n b S →+* R) (N : Nil p 𝔪) (hf : maximalIdeal (Y n b S) ≤ 𝔪.comap f) :
    IsPt b S ℤ ((upt n b S).map f) ∧ Near b 𝔪 ((upt n b S).map f) := by
  have U := isLocPt_universalPoint n b S
  let _ := f.toAlgebra
  have H : IsPt b S (Y n b S) ((upt n b S).map f) := U.toIsPt.map (.id _) (fun _ h => h) f fun _ => rfl
  obtain ⟨k, e⟩ := N.pow
  have c {h : F.G → Y n b S} (c : IsCont (Y n b S) h) : IsCont ℤ fun g => f (h g) :=
    .of_isLocallyConstant <| (IsLocallyConstant.iff_eventually_eq _).2 fun g => (isCont_self_iff.1 c k g).mono fun _ m =>
      (RingHom.sub_mem_ker_iff f).1 (e.le (Ideal.le_comap_pow f k (Ideal.pow_right_mono hf k m)))
  exact ⟨{ H with cont_y := fun i k => c (U.cont_y i k), cont_e := fun j => c (U.cont_e j) }, (near_map f).2 fun c => hf (U.mem c)⟩

theorem rigid (hd : S.IsDeep) (hB : IsGens S B) (hp : (p : R) ∈ 𝔪) (hJ : ∀ a ∈ 𝔪, ∀ z ∈ 𝔪, a * z = 0) (pt : IsPt b S ℤ P) (near : Near b 𝔪 P)
    (h : ∀ i : Var n S B, P.coord (var i) = (b.o n R).coord (var i)) : P = b.o n R := by
  refine GPt.ext (funext fun j => h (.inl j)) (funext fun g => ?_) (funext fun v => Matrix.ext fun i k => ?_) (funext fun w => ?_)
  · have H := near.hom pt
    have : Module (ZMod p) (el (n := n) 𝔪) := AddCommGroup.zmodModule fun z => Subtype.ext (p_smul hJ hp z.2)
    refine sub_eq_zero.1 (congrArg Subtype.val (hB.inj (X := el (n := n) 𝔪) (fun g => ⟨_, H.res g⟩)
      ⟨fun g h => Subtype.ext ?_, .desc _ Subtype.val (H.lc.comp (· - 1)) Subtype.val_injective, fun g h => Subtype.ext (sub_eq_zero.2 (pt.unr g h))⟩
      (fun g m => Subtype.ext (sub_eq_zero.2 (El.ext (Matrix.ext fun i k => h (.inr (.inl ⟨⟨g, m⟩, i, k⟩)))
        (funext fun j => h (.inr (.inr (.inl ⟨⟨g, m⟩, j⟩))))))) g))
    have := groupMul_add_add hJ le_rfl (t := P.t) (g := 1) (h := 1) (by simp) (by simp) (H.res g) (H.res h)
    rw [add_sub_cancel, add_sub_cancel, one_groupMul, ← H.mul, add_assoc] at this
    exact sub_eq_iff_eq_add'.2 this
  · by_cases c : Wild v ∧ Out (up v) i k
    · exact h (.inr (.inr (.inr (.inl ⟨⟨v, mem_wilds.2 c.1⟩, (i, k), mem_pos.2 c.2⟩))))
    · simp only [(shape pt).k_eq c, Frame.o, Matrix.one_apply, Matrix.of_apply]
      congr 1; exact propext (or_iff_left fun a => c ⟨a.1, a.2.2.1⟩).symm
  · by_cases c : Deep w ∧ w.place ∈ S
    exacts [funext fun i => h (.inr (.inr (.inr (.inr ⟨⟨w, (mem_tames hd).2 c⟩, i⟩)))), pt.η_zero w c]

variable (n b S B) in
def maximalIdealVar (i : Var n S B) : Y n b S := (upt n b S).coord (var i) - (b.o n _).coord (var i)

theorem maximalIdealVar_gen (hd : S.IsDeep) (hB : IsGens S B) {K : Ideal (Y n b S)} (le : maximalIdeal (Y n b S) ^ 2 ≤ K) (h : ∀ i, maximalIdealVar n b S B i ∈ K)
    (z : Y n b S) : ∃ a : ℤ, z - a ∈ K := by
  let f := Ideal.Quotient.mk K
  have sq : (maximalIdeal (Y n b S)).map f ^ 2 = ⊥ := by rw [← Ideal.map_pow]; exact Ideal.map_mk_eq_bot_of_le le
  have N : Nil p ((maximalIdeal (Y n b S)).map f) := ⟨⟨2, sq⟩, map_natCast f p ▸ Ideal.mem_map_of_mem f (isLocPt_universalPoint n b S).p_mem⟩
  obtain ⟨pt, near⟩ := isPt_near_universalPoint_map f N Ideal.le_comap_map
  have e := rigid hd hB N.p_mem (fun a ha z hz => sq.le (by rw [pow_two]; exact Ideal.mul_mem_mul ha hz)) pt near fun i => by
    rw [GPt.coord_map, ← map_o f]; exact Ideal.Quotient.eq.2 (h i)
  obtain ⟨q, hq⟩ := Y.dense z 2
  refine ⟨MvPolynomial.eval (b.o n ℤ).coord q, Ideal.Quotient.eq.1 ((Ideal.Quotient.eq.2 (le hq)).trans ?_)⟩
  have (c : Coord F n) : Ideal.Quotient.mk K ((upt n b S).coord c) = (b.o n ℤ).coord c := by
    rw [← GPt.coord_map _ f, e]; exact (map_o (Int.castRingHom (Y n b S ⧸ K)) c).symm
  clear hq
  rw [map_intCast]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ a c => simp only [map_add, a, c, Int.cast_add]
  | mul_X _ _ a => simp only [map_mul, a, Int.cast_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, this]

theorem exists_galoisPointData_lift (hd : S.IsDeep) {π : R₀ →+* R} (su : Function.Surjective π) (sh : Shape S P) (y : Var n S B → R₀)
    (hy : ∀ i, π (y i) = P.coord (var i)) : ∃ Q : GPt F n R₀, Shape S Q ∧ Q.map π = P ∧ ∀ i, Q.coord (var i) = y i := by
  classical
  have (c : Coord F n) : ∃ r, π r = P.coord c ∧ ∀ i, var i = c → r = y i := by
    by_cases! h : ∃ i : Var n S B, var i = c
    · obtain ⟨i, rfl⟩ := h; exact ⟨y i, hy i, fun j e => by rw [var_injective e]⟩
    · exact (su (P.coord c)).imp fun _ e => ⟨e, by simp only [h, false_imp_iff, implies_true]⟩
  choose L hL Ly using this
  refine ⟨⟨(GPt.ofCoord L).t, (GPt.ofCoord L).x, fun v => .of fun i k => if Wild v ∧ Out (up v) i k then L (.k v i k) else (1 : Mat n R₀) i k,
    fun w i => if Deep w ∧ w.place ∈ S then L (.η w i) else 0⟩,
    ⟨fun v => ⟨fun i k o => by simp [out_not o, out_ne o], fun i => by simp [Out]⟩, fun v w => by ext; simp [w], fun w c => funext fun _ => if_neg c⟩,
    ?_, fun i => Eq.trans ?_ (Ly _ i rfl)⟩
  · refine GPt.ext (funext fun j => hL (.t j)) (funext fun g => El.ext (Matrix.ext fun i k => hL (.y g i k)) (funext fun j => hL (.e g j)))
      (funext fun v => Matrix.ext fun i k => ?_) (funext₂ fun w i => ?_) <;>
      simp only [GPt.map, Matrix.map_apply, Matrix.of_apply, Function.comp_apply] <;> split_ifs with c
    exacts [hL _, by simp [sh.k_eq c, Matrix.one_apply], hL _, by simp [sh.η_zero w c]]
  · obtain j | j | j | j | j := i
    exacts [rfl, rfl, rfl, if_pos ⟨mem_wilds.1 j.1.2, mem_pos.1 j.2.2⟩, if_pos ((mem_tames hd).1 j.1.2)]

theorem lift_count (ok : Ok n b S) (hB : IsGens S B) (hu : Wild u) (hR : ∀ α ∈ Rs, α.v = u) {π : R₀ →+* R} (sm : Small p π 𝔪) (f : Y n b S →+* R)
    (hf : maximalIdeal (Y n b S) ≤ 𝔪.comap f) (hI : ⨆ α ∈ Rs, (upt n b S).rootIdeal α ≤ RingHom.ker f) (y : Var n S B → R₀)
    (hy : ∀ i, π (y i) = f (maximalIdealVar n b S B i)) :
    ∃ s : Finset R₀, s.card + expectedDimension n S + n ≤ Nat.card (Var n S B) + Rs.card * (u.place.locDeg F.G + 1) ∧ (∀ a ∈ s, π a = 0) ∧
      ∃ f' : Y n b S →+* R₀ ⧸ Ideal.span (s : Set R₀), ⨆ α ∈ Rs, (upt n b S).rootIdeal α ≤ RingHom.ker f' ∧
        ∀ i, f' (maximalIdealVar n b S B i) = Ideal.Quotient.mk _ (y i) := by
  classical
  simp only [iSup₂_le_iff, ← onRoot_map] at hI ⊢
  obtain ⟨pt, near⟩ := isPt_near_universalPoint_map f sm.nil hf
  obtain ⟨P, sh, e, Py⟩ := exists_galoisPointData_lift ok.deep sm.surj (shape pt) (fun i => y i + (b.o n R₀).coord (var i)) fun i => by
    simp only [map_add, hy, maximalIdealVar, map_sub, map_o, sub_add_cancel, GPt.coord_map]
  rw [← e] at pt near hI
  obtain ⟨s, cs, s0, X, hX⟩ := exists_globLift ok hB hu hR sm near pt sh hI
  let Q : GPt F n R₀ := { P with x := X }
  rw [← show Q.map π = P.map π from GPt.ext rfl (funext hX.map) rfl rfl] at pt near hI
  have Qy : ∀ i : Var n S B, Q.coord (var i) = P.coord (var i) := by
    rintro (j | j | j | j | j)
    exacts [rfl, congrArg (·.y j.2.1 j.2.2) (hX.eq _ j.1.2), congrArg (·.e j.2) (hX.eq _ j.1.2), rfl, rfl]
  obtain ⟨m, ⟨t, ct, ht⟩, hm⟩ := cost_equation_count_eq_sum b S Q Rs hu
  refine ⟨s ∪ t, ?_, Finset.forall_mem_union.2 ⟨s0, (ht _).1 ((pointEquationsMod_map_iff π).1 (pointEquationsMod_of_isPt ok pt hI))⟩, ?_⟩
  · rw [Finset.sum_const_nat (m := u.place.locDeg F.G + 1) fun α h => by rw [hR α h]] at hm
    rw [du_mul_two] at hm cs
    have := Nat.mul_le_mul_right ((n + 1) * (n + 1) + n) (card_primes S ▸ hB.card)
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_sigma, card_pos,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, expectedDimension, card_tames]
    linarith [s.card_union_le t]
  set q := Ideal.Quotient.mk (Ideal.span (↑(s ∪ t) : Set R₀))
  obtain ⟨qs, qt⟩ := Finset.forall_mem_union.1 fun a (h : a ∈ s ∪ t) => show a ∈ RingHom.ker q from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)
  have near' := ((near_map π).1 near).map q
  have one {g} (h : X g = 1) : (Q.map q).x g = 1 := (congrArg (El.map q) h).trans (El.map_one q)
  obtain ⟨nil, r⟩ := ((pointEquationsMod_map_iff q).2 ((ht _).2 qt)).isNilPt ok (sm.comap.map q) near' (Shape.map (P := Q) ⟨sh.1, sh.2, sh.3⟩ q)
    ⟨one hX.one, fun g h => ((sub_ker q).1 (idealElements_mono (Ideal.span_le.2 qs) (hX.mul g h))).symm.trans (map_groupMul ..), hX.lc.comp (El.map q), near'.x⟩
    fun g h => one (hX.unr g h)
  obtain ⟨f', -, e'⟩ := nil.exists_hom
  refine ⟨f', e' ▸ r, fun i => ?_⟩
  rw [maximalIdealVar, map_sub, map_o, ← GPt.coord_map _ f', e', GPt.coord_map, Qy, Py, map_add, map_o, add_sub_cancel_right]

theorem isCut_roots (ok : Ok n b S) (hu : Wild u) (hR : ∀ α ∈ Rs, α.v = u) {d : ℕ} (hd : d + Rs.card * (u.place.locDeg F.G + 1) ≤ expectedDimension n S + n) :
    IsCut p (⨆ α ∈ Rs, (upt n b S).rootIdeal α) d := by
  obtain ⟨B, hB⟩ := exists_gens S
  have U := isLocPt_universalPoint n b S
  let f := residue (Y n b S)
  have hf : maximalIdeal (Y n b S) ≤ Ideal.comap f ⊥ := fun _ => (residue_eq_zero_iff _).2
  have N : Nil p (⊥ : Ideal (ResidueField (Y n b S))) := ⟨⟨1, pow_one _⟩, map_natCast f p ▸ hf U.p_mem⟩
  have le : ⨆ α ∈ Rs, (upt n b S).rootIdeal α ≤ RingHom.ker f := iSup₂_le fun α _ => (onRoot_map f α).1 <| by
    obtain ⟨pt, near⟩ := isPt_near_universalPoint_map f N hf
    have (g : F.G) : ((upt n b S).map f).loc α.v g = 1 := sub_eq_zero.1 (mem_idealElements_bot.1 (((near.hom pt).isHom_unipotentConj (pt.uni _)).res g))
    simp only [OnRoot, GPt.δ, this]; simp [out_ne (root_out α)]
  obtain ⟨s, cs, -⟩ := lift_count ok hB hu hR (π := .id _) ⟨N, Function.surjective_id, fun a _ z (h : z = 0) => by rw [h, mul_zero]⟩ f hf le
    (fun i => f (maximalIdealVar n b S B i)) fun _ => rfl
  refine Lifts.isCut (y := maximalIdealVar n b S B) (m := Nat.card (Var n S B) - d) (fun R R₀ _ _ π 𝔪 sm f hf hI y hy => ?_)
    (ne_top_of_le_ne_top (RingHom.ker_ne_top f) le) U.p_mem (fun _ => U.mem _)
    (maximalIdealVar_gen ok.deep hB le_sup_right fun i => Ideal.mem_sup_left (Ideal.subset_span (.inr ⟨i, rfl⟩))) (by omega)
  obtain ⟨s, cs, h⟩ := lift_count ok hB hu hR sm f hf hI y hy
  exact ⟨s, by omega, h⟩

end ArtinAllFields.Gal.Pres
