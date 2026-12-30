import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Origins.SolutionKernel
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Origins.Specialisation
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.TripodOrigins
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J J' : Type} [Fintype J] [Fintype J'] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)}
  {π : Equiv.Perm (Fin (n + 1))} {a : J}
open scoped JetLifting PowerSeries
open RingHom (ker)
variable {R R' B B' : Type} [CommRing R] [CommRing R'] [CommRing B] [Algebra O B] [IsCNL B] [CommRing B'] [Algebra O B'] [IsCNL B']
  {L : Loc D.K n R} {P : Pl D J n B} {I I' ω : Ideal (PlainUniversalRing O D J n)} {X : Set (WildPrime D.K)}

theorem dmul_diagonal_eq_mul (ok : d.Ok) (t : Fin n → R) (l x y) : scaledMul d t l (.diagonal x) y = .diagonal x * y := by
  ext i j; simp [dmul_apply_eq_sum, Matrix.diagonal_apply, scaledStructureConst, ok.self]

theorem Dg.isPlLoc (g : Dg L) {d' : Exp J' n} (ok : d.Ok) (ok' : d'.Ok) {l l'} (s : IsPlainLocalData d H R L l) : IsPlainLocalData d' H R L l' :=
  ⟨s.δ_mul, s.δ_cont, s.δ_tors, s.c_e, s.c_one, by simpa only [g.c, dmul_diagonal_eq_mul ok, dmul_diagonal_eq_mul ok'] using s.c_mul, s.c_cont,
    by simpa only [star, g.c, Matrix.diagonal_transpose, dmul_diagonal_eq_mul ok, dmul_diagonal_eq_mul ok'] using s.link⟩

variable (O D d) in
def diagonalLocalIdeal : Ideal (PlainLocalUniversalRing O D J n) := plainLocalIdeal O D d D.F ⊔ (dC D).ideal O (uQ O D J n)

theorem exists_tr {d' : Exp J' n} (ok : d.Ok) (ok' : d'.Ok) (f : PlainLocalUniversalRing O D J n →ₐ[O] B) [IsLocalHom f] (le : diagonalLocalIdeal O D d ≤ ker f) (l : J' → B) (m : ∀ b, l b ∈ maximalIdeal B) :
    ∃ g : PlainLocalUniversalRing O D J' n →ₐ[O] B, IsLocalHom g ∧ diagonalLocalIdeal O D d' ≤ ker g ∧ (∀ i, g (Ser.X O (.inl i)) = f (Ser.X O (.inl i))) ∧ ∀ b, g (Ser.X O (.inr b)) = l b := by
  have := JetLifting.local_alg f
  have m : ∀ i, Sum.elim (fun i => f (Ser.X O (.inl i))) l i ∈ maximalIdeal B := Sum.forall.2 ⟨fun _ => RankInduction₂.Rep.X_mem f _, m⟩
  obtain ⟨g, e⟩ := AnalyticLocalRing.ex (O := O) _ m
  have loc := (Ser.isLocalHom_iff g).2 (by simpa only [e] using m)
  refine ⟨g, loc, ?_, fun _ => e _, fun _ => e _⟩
  have : (uQ O D J' n).map g = (uQ O D J n).map f := by simp only [uQ, Lo.map_of, e, Sum.elim_inl]
  rw [diagonalLocalIdeal, sup_le_iff, Lo.ideal_le_ker] at le ⊢
  rw [Std.plainLocalIdeal_le ⟨ok, .inr rfl⟩] at le
  rw [Std.plainLocalIdeal_le ⟨ok', .inr rfl⟩, this]
  exact ⟨((ideal_eq_bot_iff_isDiagonalLocalData le.1.c_e).1 le.2).isPlLoc ok ok' le.1, le.2⟩

theorem par_zero (Z) : IsPar ({ zero := Z } : Cond D.K) n := ⟨⟨by simp, by simp⟩, by simp, by simp, by simp⟩

variable (J') in
theorem exists_forget (x : PlainLocalUniversalRing O D J n) : ∃ y : PlainLocalUniversalRing O D J' n, ∀ {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : PlainLocalUniversalRing O D J n →ₐ[O] B) [IsLocalHom f]
    (g : PlainLocalUniversalRing O D J' n →ₐ[O] B), (∀ i, g (Ser.X O (.inl i)) = f (Ser.X O (.inl i))) → (∀ b, f (Ser.X O (.inr b)) = 0) → f x = g y := by
  obtain ⟨φ, e⟩ := AnalyticLocalRing.ex (O := O) (Sum.elim (fun i => Ser.X O (.inl i)) fun _ : J => (0 : PlainLocalUniversalRing O D J' n)) (Sum.forall.2 ⟨fun _ => Ser.X_mem _, fun _ => zero_mem _⟩)
  refine ⟨φ x, fun f _ g a b => ?_⟩
  have := JetLifting.local_alg f
  exact AlgHom.congr_fun (Ser.hom_ext f (g.comp φ) (by simp [e, a, b])) x

theorem isRegularLocalRing_quotient_dloc : IsRegularLocalRing (PlainLocalUniversalRing O D Unit n ⧸ diagonalLocalIdeal O D (disc n)) := by
  have c := par_zero (D := D) (n := n) .univ
  obtain ⟨B, _, _, _, f, reg, _, onto, k⟩ := exists_regular (I := diagonalLocalIdeal O D (0 : Exp Empty n))
    ((Lo.smooth_diag (O := O) c (maximalIdeal.isMaximal _).isPrime (le_maximalIdeal (Lo.prime_diag c).ne_top)).regAt FlaggedLoci.reg_coef)
  obtain ⟨φ, _, le, a, b⟩ := exists_tr isAssociativeExponents_zero disc_ok ((cC O B).comp f) (fun x m => by simp [show f x = 0 from k.ge m]) (fun _ => .X)
    fun _ => mem_series.2 (by simp)
  have no : IsNoetherianRing (_ ⧸ diagonalLocalIdeal O D (disc n)) := FlaggedLoci.noeth le_sup_left (Std.isCNL_quotient_plainLocalIdeal ⟨disc_ok, .inr rfl⟩).isNoetherianRing
  refine reg_line no φ.toRingHom le (b ()) (onto.forall.2 fun x => ?_) fun x z => Lo.mem_of_forall_isLocalHom_eq_zero (FlaggedLoci.noeth le_sup_left no) fun C _ _ _ g _ l => ?_
  · obtain ⟨y, h⟩ := exists_forget Unit x
    exact ⟨y, (h f ((c0 O B).comp φ) (by simp [a]) nofun).symm⟩
  · obtain ⟨y, h⟩ := exists_forget Empty x
    obtain ⟨g', -, le, e, -⟩ := exists_tr (J' := Empty) disc_ok isAssociativeExponents_zero g (le_sup_left.trans l) 0 nofun
    rw [h g g' e fun _ => l (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))]
    exact le (k.le ((h ((c0 O B).comp φ) f (by simp [a]) (by simp [b])).symm.trans z))

theorem plainLocalToUniversal_X (a) : plainLocalToUniversal O D J n (Ser.X O a) = Sum.elim (uP O D J n).toLoc.co (uP O D J n).l a :=
  Ser.ev_X (a := Sum.elim (uP O D J n).toLoc.co (uP O D J n).l) (Sum.forall.2 ⟨fun a => Pl.uP_mem' (.inl (.loc a)), fun _ => Ser.X_mem _⟩) a

theorem smoothAt_dloc_pall (sm : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.F) (plainSolutionIdeal O d D.F S) I) (l : conditionSolutionIdeal O d D.F (dC D) S ≤ I) :
    SmoothAt (plainLocalToUniversal O D J n) (diagonalLocalIdeal O D d) (conditionSolutionIdeal O d D.F (dC D) S) I := by
  have : (uQ O D J n).map (plainLocalToUniversal O D J n) = (uP O D J n).toLoc := by simp only [uQ, Lo.map_of, plainLocalToUniversal_X, Sum.elim_inl, Lo.of_co]
  rw [conditionSolutionIdeal, ← this, ← Cond.map_ideal] at l ⊢
  exact sm.sup (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans l))

theorem IsSolutionKernel.exists_lift [IsDomain B] (h : IsSolutionKernel P I) (ok : d.Ok) (c : Core O S d P) (sm : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.F) (plainSolutionIdeal O d D.F S) I) (z : P.l a = 0) :
    ∃ 𝔶 ≤ I, 𝔶.IsPrime ∧ parallelDiagonalIdeal O d .univ S ≤ 𝔶 ∧ ∀ q, parameters₂ (uP O D J n) q ∈ 𝔶 ↔ q ≠ .inr a ∧ parameters₂ P q = 0 := by
  replace sm := smoothAt_dloc_pall sm ((h.pall_le_iff_isPl_and_dg ok).2 ⟨c.sol, c.dg⟩)
  obtain ⟨f, _, k, fi, fl⟩ : ∃ f : PlainLocalUniversalRing O D J n →ₐ[O] B, IsLocalHom f ∧ ker f = I.comap (plainLocalToUniversal O D J n) ∧ (∀ i, f (Ser.X O (.inl i)) = 0) ∧ ∀ b, f (Ser.X O (.inr b)) = P.l b := by
    have co := (JetLifting.parallelDiagonalIdeal_le.1 ((h.core_iff ok).2 c)).2.2
    obtain ⟨f, _, rfl, rfl⟩ := h
    exact ⟨f.comp (plainLocalToUniversal O D J n), inferInstance, rfl, fun i => (congrArg f (plainLocalToUniversal_X _)).trans (co i), fun b => congrArg f (plainLocalToUniversal_X _)⟩
  have := JetLifting.local_alg f
  have cc (b) : PowerSeries.constantCoeff (if b = a then .X else .C (P.l b)) = P.l b := by split_ifs with h <;> simp [h, z]
  obtain ⟨g, _, le, gi, gl⟩ := exists_tr ok ok ((cC O B).comp f) (fun x m => by simp [show f x = 0 from k.ge (sm.mem (sm.le m))])
    (fun b => if b = a then .X else .C (P.l b)) fun b => by rw [mem_series, cc]; exact h.mem (.inr (.inl b))
  have e := Ser.hom_ext f ((c0 O B).comp g) (by simp [gi, gl, cc, fl])
  obtain ⟨𝔶, q, ge, le, e⟩ := sm.goingDown (RingHom.ker_isPrime g) le fun x (z : g x = 0) => k.le (by simp [e, z])
  have key (x) : plainLocalToUniversal O D J n x ∈ 𝔶 ↔ g x = 0 := SetLike.ext_iff.1 e x
  have co (i) : (uP O D J n).toLoc.co i ∈ 𝔶 := by simpa only [plainLocalToUniversal_X, Sum.elim_inl] using (key (Ser.X O (.inl i))).2 (by simp [gi, fi])
  refine ⟨𝔶, le, q, JetLifting.parallelDiagonalIdeal_le.2 ⟨le_sup_left.trans ge, fun x u => ?_, co⟩, Sum.forall.2 ⟨fun j => iff_of_true (co (.t j)) ⟨nofun, congrFun c.dg.t j⟩, fun b => ?_⟩⟩
  · rw [← (plainLocalToUniversal O D J n).commutes, key, g.commutes, PowerSeries.algebraMap_apply, c.modp x u, map_zero]
  · rw [show parameters₂ (uP O D J n) (.inr b) = _ from (plainLocalToUniversal_X (.inr b)).symm, key, gl]
    split_ifs with h <;> simp [h, parameters₂, map_eq_zero_iff _ PowerSeries.C_injective]

def gen (N : Set (Fin n ⊕ J)) (P : Pl D J n B) : Pl D J n B⟦X⟧ := re (fun q => if q ∈ N then 0 else .X) (P.map PowerSeries.C)

theorem prm_gen_eq_zero_iff {N q} : parameters₂ (gen N P) q = 0 ↔ q ∈ N := by simp [gen, prm_re_eq]

theorem IsSolutionKernel.exists_gen (h : IsSolutionKernel P I) (ok : d.Ok) (ha : d a = disc n ()) (s : IsPlainSolution d H B S P) (z : ∀ q, parameters₂ P q = 0) (Q Z) :
    ∃ I' ≤ I, IsSolutionKernel (gen (insert (.inr a) Q ∪ Z) P) I' ∧ IsPlainSolution d H B⟦X⟧ S (gen (insert (.inr a) Q ∪ Z) P) ∧
      ∀ {k} {e : Fin (k + 1) → _}, IsFigure d Q Z e → I'.comap (dMap O D d Q e a) ≤ summandIdeal e I := by
  generalize hN : insert (.inr a) Q ∪ Z = N
  have N0 (q) (m : q ∈ insert (.inr a) Q) : q ∈ N := hN.le (.inl m)
  have ev {C J : Type} [CommRing C] [Algebra O C] {k} (f : PlainUniversalRing O D J k →ₐ[O] C) (i) : f (Ser.X O i) = ((uP O D J k).map f).co i := by rw [Pl.co_map, uP, Pl.co_of]
  obtain ⟨I', le, h'⟩ : ∃ I' ≤ I, IsSolutionKernel (gen N P) I' := by
    have sp : (gen N P).map PowerSeries.constantCoeff = P := by
      have k (q) : PowerSeries.constantCoeff (if q ∈ N then 0 else .X) = parameters₂ P q := by split_ifs <;> simp [z]
      exact Pl.ext rfl rfl (funext fun j => k (.inl j)) rfl rfl rfl rfl (funext fun b => k (.inr b)) rfl
    have m (i) : (gen N P).co i ∈ maximalIdeal _ := by rw [mem_series, ← Pl.co_map, sp]; exact h.mem i
    obtain ⟨f, _, e, rfl⟩ := h
    have := JetLifting.local_alg f; have := JetLifting.local_alg ((cC O B).comp f)
    have eg := Pl.map_hom (O := O) m
    generalize (gen N P).hom O = g at eg
    have e := Ser.hom_ext f ((c0 O B).comp g) fun i => by rw [AlgHom.comp_apply, ev, ev, e, eg, c0_apply, ← Pl.co_map, sp]
    exact ⟨ker g, fun x (z : g x = 0) => by simp [e, z], g, (Ser.isLocalHom_iff g).2 fun i => by rw [ev, eg]; exact m i, eg, rfl⟩
  have s₁ : IsPlainSolution d H B⟦X⟧ S (P.map (PowerSeries.C (R := B))) := s.map ok (PowerSeries.C (R := B)) (·.localHom _) (ok.units h.mem).j
  have s₂ := isPl_re_of_l_eq_zero s₁ ok ok ha ha ((congrArg PowerSeries.C (z (.inr a))).trans (map_zero _)) (fun q => if q ∈ N then 0 else .X) (if_pos (N0 _ (.inl rfl)))
  refine ⟨I', le, h', s₂, fun {k e} fg => ?_⟩
  obtain ⟨F, -, eF, kF⟩ := h'.dMap fg a
  obtain ⟨f, -, ef, kf⟩ := h.isSolutionKernel_summandIdeal fg.inj
  rw [← kF, ← kf]
  refine ker_cone F f (unscaledFigure d Q e a (fun q => if q ∈ N then 0 else .X) (P.map Polynomial.C)).co (fun i => Ideal.mem_map_C_iff.1 (unscaledFigure_mem fg
    (fun i => by rw [Pl.co_map]; exact Ideal.mem_map_of_mem _ (h.mem i)) (fun q m => by simp [N0 q m]) i)) (fun i => ?_) fun i => ?_
  · rw [ev, eF, ← Polynomial.coeToPowerSeries.ringHom_apply, ← Pl.co_map, unscaledFigure_map, gen, prm_re_eq]
    exact congrArg₂ (fun τ (f : B → B⟦X⟧) => (unscaledFigure d Q e a τ (P.map f)).co i) (y' := fun x => Polynomial.C x) (funext fun q => by by_cases h : q ∈ N <;> simp [h])
      (funext fun x => (Polynomial.coe_C x).symm)
  · rw [ev, ef, ← Polynomial.coe_evalRingHom, ← Pl.co_map, unscaledFigure_map,
      show (P.map Polynomial.C).map (Polynomial.evalRingHom 1) = P from Pl.co_inj.2 fun i => by rw [Pl.co_map, Pl.co_map]; simp,
      unscaledFigure_along fg ha s.x (fun q m => by simp [N0 q m]) fun q a b => by simp [show q ∉ N from fun m => (hN.ge m).elim a b]]

end ArtinAllFields.EF.LocalAtP.TripodSolutions.TripodOrigins
