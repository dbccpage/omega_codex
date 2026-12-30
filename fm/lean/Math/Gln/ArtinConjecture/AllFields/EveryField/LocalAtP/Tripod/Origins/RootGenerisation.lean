import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Origins.DiagonalLocalData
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

theorem quiet_eq_univ_of_lt (lt : n < 3 * D.N) : quiet D (0 + n) = .univ := Set.eq_univ_of_forall fun _ => .inr (.inr (by omega))
theorem le_of_inj (inj : Injective e) : k ≤ n := by simpa using Fintype.card_le_of_injective e inj
theorem core_le : conditionSolutionIdeal O d D.F (dC D) S ≤ parallelDiagonalIdeal O d X S := le_sup_of_le_left <| sup_le_sup_left (Ideal.span_mono fun r e => by
  generalize (uP O D J n).toLoc = L at e
  cases e with
  | w => exact .w
  | tri v g i k o => exact .tri v g i k o
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt _ _ _ _ h => cases h
  | zero j h => exact .zero j h
  | cut v g i k a => exact .cut v g i k a
  | _ => exact False.elim ‹_›) _

theorem exists_core (ok : d.Ok) (b : IsPBase d A I .univ) :
    ∃ (T : A.Level) (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (_ : IsDomain B) (P : Pl D J n B), IsSolutionKernel P I ∧ Core O T.1 d P := by
  obtain ⟨T, l⟩ := b.level
  obtain ⟨B, _, _, c, dom, P, h⟩ := exists_is ⟨ok, .inr rfl⟩ b.prime (JetLifting.parallelDiagonalIdeal_le.1 l).1
  exact ⟨T, B, _, _, c, dom, P, h, (h.core_iff ok).1 l⟩

theorem isRoot (r : Roots O A) (lt : n < 3 * D.N) : IsPBase (disc n) A (r.root 0 n) .univ := quiet_eq_univ_of_lt lt ▸ r.isRoot 0 n

theorem summ_le_root {r : Roots O A} (lt : n < 3 * D.N) (inj : Injective e) (l : I ≤ rootOf n J r) : summandIdeal e I ≤ r.root 0 k := by
  obtain ⟨T, B, _, _, _, _, P, h, -⟩ := exists_core disc_ok (isRoot r lt)
  exact (Ideal.comap_mono ((Ideal.comap_mono l).trans (((h.unl J).unl Unit).unique h
    (congrArg (Pl.mk P.toSol · P.r) (funext fun _ => ((h.prm_mem_iff_eq_zero (.inr ())).1 (r.l_mem 0 n)).symm : 0 = P.l))).le)).trans (r.symm n lt k ⟨e, inj⟩).le

section
variable (ok : d.Ok) (ha : d a = disc n ()) (lt : n < 3 * D.N)
include ok ha lt

theorem root (r : Roots O A) : IsPBase d A (rootOf n J r) .univ ∧ ∀ q, parameters₂ (uP O D J n) q ∈ rootOf n J r := by
  obtain ⟨T, B, _, _, _, _, P, h, c⟩ := exists_core disc_ok (isRoot r lt)
  have h' : IsSolutionKernel (unl J P) (rootOf n J r) := h.unl J
  exact ⟨h'.isPBase ok (h.wide (isRoot r lt) le_rfl :)
    ⟨isPl_re_of_l_eq_zero (a := ()) c.sol disc_ok ok rfl ha ((h.prm_mem_iff_eq_zero (.inr ())).1 (r.l_mem 0 n)) (Sum.elim P.t 0) rfl, c.dg, c.modp, c.δ⟩,
    fun q => (h'.prm_mem_iff_eq_zero q).2 (q.rec (congrFun c.dg.t) fun _ => rfl)⟩

theorem exists_base (𝔅 : Bases O A) (t : ∀ j, .inl j ∈ Q) (hQ : .inr a ∉ Q) (sy : Symm d Q) :
    ∃ 𝔶 ≤ rootOf n J 𝔅.toRoots, IsPBase d A 𝔶 .univ ∧ (∀ q, parameters₂ (uP O D J n) q ∈ 𝔶 ↔ q ∈ Q) ∧ ∀ (k) (e : Fin (k + 1) → _), IsFigure d Q Q e →
      IsPBase 0 A (𝔶.comap (figureAlgHom O D d Q e)) .univ ∧ IsParallelAkin 0 A (𝔶.comap (figureAlgHom O D d Q e)) (𝔅.pt 0 k) .univ := by
  obtain ⟨b, z⟩ := root ok ha lt 𝔅.toRoots
  obtain ⟨S, sm, c, lev, -⟩ := ((Lo.far_smooth ok b).and ((b.level.elim (Lo.far_core ok)).and far_isLevel)).exists
  obtain ⟨B₀, _, _, _, _, P₀, h₀⟩ := exists_is ⟨ok, .inr rfl⟩ b.prime sm.mem
  rw [h₀.core_iff ok] at c
  obtain ⟨I, le, h₁, s, cone⟩ := h₀.exists_gen ok ha c.sol (fun q => (h₀.prm_mem_iff_eq_zero q).1 (z q)) Q Q
  have g := c.dg.map PowerSeries.C
  have c₁ : Core O S d (gen (insert (.inr a) Q ∪ Q) P₀) := ⟨s, ⟨g.w, funext fun j => (prm_gen_eq_zero_iff (q := .inl j)).2 (.inr (t j)), g.c⟩,
    fun x n => by rw [PowerSeries.algebraMap_apply, c.modp x n, map_zero], fun v g i => (congrArg PowerSeries.C (c.δ v g i)).trans (map_one _)⟩
  obtain ⟨𝔶, le', q, c, pr⟩ := h₁.exists_lift (a := a) ok c₁ (sm.mono h₁.prime (JetLifting.parallelDiagonalIdeal_le.1 ((h₁.core_iff ok).2 c₁)).1 le) ((prm_gen_eq_zero_iff (q := .inr a)).2 (.inl (.inl rfl)))
  replace pr (q) : parameters₂ (uP O D J n) q ∈ 𝔶 ↔ q ∈ Q := by rw [pr, prm_gen_eq_zero_iff]; by_cases h : q = .inr a <;> simp [h, hQ]
  obtain ⟨B, _, _, _, _, P, h⟩ := exists_is ⟨ok, .inr rfl⟩ q (JetLifting.parallelDiagonalIdeal_le.1 c).1
  rw [h.core_iff ok] at c
  refine ⟨𝔶, le'.trans le, h.isPBase (T := ⟨S, lev⟩) ok (h.wide b (le'.trans le)) c, pr, fun k e fg => ?_⟩
  simp only [h.prm_mem_iff_eq_zero] at pr
  have ne := mt (pr _).1 hQ
  have h' := h.dMap fg a
  have le := (Ideal.comap_mono le').trans ((cone fg).trans (summ_le_root lt fg.inj le_rfl))
  have w := h'.wide (𝔅.isRoot 0 k) le
  have c' : Core O S (disc k) (unscaledFigure d Q e a (parameters₂ P) P) := ⟨isPl_unscaledFigure fg ha hQ hQ c.sol (ok.units h.mem) (fun q => (pr q).2) (.inr sy),
    c.dg.push (fun x => by ext i j; by_cases h : i = j <;> simp [figureMatrix_apply, fg.inj.eq_iff, h, mon_self ok]) (figureParam_zero fg fun q => (pr q).2),
    c.modp, fun v g i => c.δ v g (e i)⟩
  obtain ⟨𝔰, l, b', -, -, eq⟩ := 𝔅.of_root 0 k
  rw [quiet_eq_univ_of_lt ((le_of_inj fg.inj).trans_lt lt)] at b'
  rw [comap_figureAlgHom fg ha hQ, ← eq]
  exact ⟨h'.ch.isPBase (T := ⟨S, lev⟩) isAssociativeExponents_zero (w.mul (fun i j => ∏ u, parameters₂ P (.inr a) ^ disc k u i j) (by simp [ne]) (by simp [disc]) fun _ _ _ => rfl)
    ⟨h'.isPl_toChain c'.sol, c'.dg.toChain disc_ok, c.modp, c'.δ⟩,
    JetLifting.isParallelAkin_of_root (𝔅.isRoot 0 k) (h'.isPBase (T := ⟨S, lev⟩) disc_ok w c') b' le l (mt (h'.prm_mem_iff_eq_zero (.inr ())).1 ne)⟩
end

variable (A d ω) in
structure IsOrigin₂ : Prop where
  ok : d.Ok
  prime : ω.IsPrime
  char : (p : PlainUniversalRing O D J n) ∉ ω
  level : ∃ S : A.Level, conditionSolutionIdeal O d D.F (dC D) S.1 ≤ ω
  avoids : (uP O D J n).Avoids O 1 ω
  le : ∃ ρ X, IsPBase d A ρ X ∧ ω ≤ ρ

theorem org {r : Roots O A} (o : IsOrigin d r a ω) : IsOrigin₂ A d ω := ⟨o.ok, o.prime, o.char, o.level, o.avoids, _, _, (root o.ok o.disc o.lt r).1, o.le⟩

theorem single_zero {P : Pl D J n R} {i m k} (z : scaledStructureConst d P.t P.l i m k = 0) : P.mul d (.single i m 1) (.single m k 1) = 0 := by
  ext a b
  rw [Pl.mul, dmul_apply_eq_sum, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun c _ => by simp only [Matrix.single_apply]; split_ifs <;> simp_all

theorem splits {k'} {e' : Fin (k' + 1) → Fin (n + 1)} (h : IsFigure d Q Z e) (h' : IsFigure d Q Z e') (co : Bijective (Sum.elim e e')) {P : Pl D J n R}
    (z : ∀ q ∈ Z, parameters₂ P q = 0) : P.Splits d (.range e') := by
  have key {k} {e : Fin (k + 1) → _} (h : IsFigure d Q Z e) {i m j} : i ∈ Set.range e → j ∈ Set.range e → m ∉ Set.range e → scaledStructureConst d P.t P.l i m j = 0 := by
    rintro ⟨i, rfl⟩ ⟨j, rfl⟩ hm
    obtain ⟨q, hq, a, b⟩ := h.cut.resolve_left fun s => hm (s m)
    rw [scaledStructureConst_eq, Finset.prod_eq_zero (Finset.mem_univ q)]
    rw [← parameters₂, z q hq, a, zero_pow]
    have := b.imp (· i m hm) (· j m hm); omega
  have c (i) : i ∈ Set.range e ↔ i ∉ Set.range e' := by
    refine ⟨fun ⟨a, x⟩ ⟨b, y⟩ => Sum.inl_ne_inr (@co.1 (.inl a) (.inr b) (x.trans y.symm)), fun n => ?_⟩
    obtain ⟨a | a, x⟩ := co.2 i
    exacts [⟨a, x⟩, (n ⟨a, x⟩).elim]
  refine fun i m j a b => single_zero ?_
  by_cases x : i ∈ Set.range e'
  · exact key h' x (a.1 x) fun y => b (iff_of_true x y)
  · exact key h ((c i).2 x) ((c j).2 (mt a.2 x)) fun y => b (iff_of_false x ((c m).1 y))

theorem exists_z (ok : d.Ok) (ha : d a = disc n ()) (s : IsPlainSolution d D.F B S P) (z : P.l a = 0) : ∃ z ∈ D.K.G, eps p z ≠ 1 ∧ ∀ i, P.r z i i = 1 := by
  obtain ⟨x, -, ex⟩ := D.exists_witness D.E.v_mem
  obtain ⟨g, m, e⟩ := D.eps_onto (eps p x)
  rw [← e] at ex
  have m : g ∈ D.L := D.mem_L.2 ⟨m, by simp [ex]⟩
  have f : g ∈ D.F.toSubgroup := D.K_le_F (D.L_le_K m)
  have c : complexConjugation p ∈ D.F.toSubgroup := D.c_mem
  refine ⟨g * (complexConjugation p * g * (complexConjugation p)⁻¹), D.L_le_K (mul_mem m (D.galois_L.conj_mem _ c g m)), fun e => ?_, fun i => ?_⟩
  · simp only [map_mul, map_inv, mul_inv_cancel_comm, Units.ext_iff, Units.val_mul, ex, Units.val_one] at e
    have e : (1 + p ^ D.a) * (1 + p ^ D.a) = 1 := by exact_mod_cast e
    have := pow_pos (Fact.out : p.Prime).pos D.a
    have := Nat.eq_one_of_mul_eq_one_left e; omega
  have dg (x y) : scaledMul d P.t P.l x y i i = x i i * y i i := by simp [dmul_apply_eq_sum, scaledStructureConst_sq ok ha z, eq_comm (a := i)]
  rw [inv_eq_of_mul_eq_one_left complexConjugation_sq₂, s.mul g f _ (mul_mem (mul_mem c f) c), s.mul _ (mul_mem c f) _ c, s.mul _ c g f, s.junk (complexConjugation p) (.inr (.inr rfl)),
    star_of_mem (D.K.le (D.L_le_K m)), ok.star_one]
  simpa only [Pl.mul, dg, Matrix.one_apply_eq, mul_one, one_mul, Matrix.transpose_apply]
    using congrFun₂ (ok.mul_star (D := D) (g := complexConjugation p) (fun h => D.c_notMem ⟨c, h⟩) (s.unit_r ok g)) i i

namespace IsOrigin₂
variable (o : IsOrigin₂ A d ω)
include o

theorem char_comap [Algebra O R] (f : R →ₐ[O] PlainUniversalRing O D J n) : (p : R) ∉ ω.comap f := by rw [Ideal.mem_comap, map_natCast]; exact o.char

theorem eventually_conditionSolutionIdeal_le : ∀ᶠ S in far A, conditionSolutionIdeal O d D.F (dC D) S ≤ ω :=
  o.level.elim fun T l => (far_ge T.2).mono fun _ h => (sup_le_sup_right (Std.anti ⟨o.ok, .inr rfl⟩ h) _).trans l

theorem pt : ∃ (T : A.Level) (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (_ : IsDomain B) (P : Pl D J n B),
    IsSolutionKernel P ω ∧ IsPlainSolution d D.F B T.1 P ∧ Dg P.toLoc ∧ Wide A P.toK.r := by
  obtain ⟨T, l⟩ := o.level
  obtain ⟨_, _, b, le⟩ := o.le
  obtain ⟨B, _, _, c, dom, P, h⟩ := exists_is ⟨o.ok, .inr rfl⟩ o.prime (le_sup_left.trans l)
  rw [h.pall_le_iff_isPl_and_dg o.ok] at l
  exact ⟨T, B, _, _, c, dom, P, h, l.1, l.2, (h.wide b le).mul (fun _ _ => 1) (fun _ _ => one_ne_zero) (fun _ => rfl) fun g i j => by rw [toK_r l.1.x, one_mul]⟩

theorem eventually_fl_le_comap_toK_of_mem : ∀ᶠ S in far A, ∀ Z π, (∀ b, .inr b ∈ Z → (uP O D J n).l b ∈ ω) → fl O S d Z π ≤ ω.comap (toK O D J n) := by
  obtain ⟨T, B, _, _, _, _, P, h, s, g, -⟩ := o.pt
  exact (far_ge T.2).mono fun S l Z π z => (h.toK.fl_le_iff_isPlainSolution o.ok).2 ⟨(s.mono l).toK o.ok D.K_le_F,
    Sum.forall.2 ⟨fun j _ => congrFun g.t j, fun b m => (h.prm_mem_iff_eq_zero (.inr b)).1 (z b m)⟩, Dg.isFlaggedInOrder_of_diagonal (L := P.toK.toLoc) ⟨g.w, g.t, g.c⟩ π⟩

theorem overK : IsBig d A (ω.comap (toK O D J n)) ∧ (∃ S : A.Level, plainSolutionIdeal O d D.K.G S.1 ≤ ω.comap (toK O D J n)) ∧ (uP O D J n).Avoids O 1 (ω.comap (toK O D J n)) := by
  obtain ⟨T, B, _, _, _, _, P, h, s, g, w⟩ := o.pt
  exact ⟨h.toK.isBig o.ok w g.t, o.level.imp fun _ l => (Std.plainSolutionIdeal_le_comap_toK ⟨o.ok, .inr rfl⟩).trans (Ideal.comap_mono (le_sup_left.trans l)),
    h.toK.avoids.2 (h.avoids.1 o.avoids)⟩

theorem across (ha : d a = disc n ()) (z : (uP O D J n).l a ∈ ω) (I) : ∀ᶠ S in far A, ∃ u ∉ ω.comap (toK O D J n), ∀ 𝔮 : Ideal _, 𝔮.IsPrime →
    plainSolutionIdeal O d D.K.G S ≤ 𝔮 → u ∉ 𝔮 → (atP 𝔮).Splits d I → FreeAcross d D.K.G S I 𝔮 := by
  obtain ⟨b, ⟨T, l⟩, -⟩ := o.overK
  obtain ⟨_, B, _, _, _, _, P, h, s, -, w⟩ := o.pt
  have z := (h.prm_mem_iff_eq_zero (.inr a)).1 z
  have c := o.char_comap (toK O D J n)
  replace h := h.toK
  generalize ω.comap (toK O D J n) = 𝔭 at *
  have sq (i m k) (x : i ≠ m) (y : m ≠ k) := single_zero (d := d) (P := atP 𝔭)
    ((scaledStructureConst_sq o.ok ha (l := (atP 𝔭).l) ((Lo.frac_zero 𝔭).2 ((h.prm_mem_iff_eq_zero (.inr a)).2 z)) _ i m k).trans (if_neg (not_or_intro x y)))
  obtain ⟨v, m, -⟩ := StableLevel.exists_frob A T.1 (map_one D.K.ε)
  obtain ⟨g, k, ne, one⟩ := exists_z o.ok ha s z
  exact IsBig.freeAcross ⟨o.ok, .inl rfl⟩ T.2 b l (fun _ => c) (fun i m k x y => sq i m k (by rintro rfl; exact y .rfl) (by rintro rfl; exact y x))
    (fun i k x => sq i k i x x.symm) (fun _ => sq) ⟨frob v, A.split _ m (frob_mem v), (h.wide_at w).indep v m⟩
    fun _ => ⟨g, k, ne, fun i => h.r_at ((congrFun₂ (toK_r s.x ⟨g, k⟩) i i).trans (one i))⟩
end IsOrigin₂

theorem org_summ_of_isOrigin {r : Roots O A} (o : IsOrigin d r a ω) (inj : Injective e) : IsOrigin₂ A (disc k) (summandIdeal e ω) := by
  obtain ⟨T, B, _, _, _, _, P, h, s, g, -⟩ := (org o).pt
  have h' := h.isSolutionKernel_summandIdeal inj
  exact ⟨disc_ok, h'.prime, by simpa only [summandIdeal, Ideal.mem_comap, map_natCast] using o.char, ⟨T, (h'.pall_le_iff_isPl_and_dg disc_ok).2
    ⟨isPl_along_of_injective (P := unl Unit P) (isPl_re_of_l_eq_zero (a' := ()) s o.ok disc_ok o.disc rfl ((h.prm_mem_iff_eq_zero (.inr a)).1 (o.l a)) (Sum.elim P.t 0) rfl) (disc_ok.units (h.unl Unit).mem) rfl inj,
      Dg.push (P := unl Unit P) g (fun x => Matrix.submatrix_diagonal x e inj) rfl⟩⟩,
    h'.avoids.2 fun v _ _ ne => h.avoids.1 o.avoids v (inj.ne ne), _, _, r.isRoot 0 k, summ_le_root o.lt inj o.le⟩

theorem germ_le {r : Roots O A} (o : IsOrigin d r a ω) : ∀ᶠ S in far A, ∀ {k} {e : Fin (k + 1) → _} {Q Z} (π), IsFigure d Q Z e →
    (sat (fl O S d Z π) (ω.comap (toK O D J n))).comap (dMap O D d Q e a) ≤ (summandIdeal e ω).comap (toK O D Unit k) := by
  obtain ⟨T, B, _, _, _, _, P, h, s, g, -⟩ := (org o).pt
  filter_upwards [far_ge T.2] with S l k e Q Z π fg
  obtain ⟨I, le, h', s', cone⟩ := h.toK.exists_gen o.ok o.disc ((s.mono l).toK o.ok D.K_le_F)
    (Sum.forall.2 ⟨congrFun g.t, fun b => (h.prm_mem_iff_eq_zero (.inr b)).1 (o.l b)⟩) Q Z
  have f := (g.map PowerSeries.C).isFlaggedInOrder_of_diagonal π
  exact (Ideal.comap_mono (sat_le h'.prime ((h'.fl_le_iff_isPlainSolution o.ok).2 ⟨s', fun q m => prm_gen_eq_zero_iff.2 (.inr m), f.w, f.tri, f.chr⟩) le)).trans
    ((cone fg).trans ((h.toK.isSolutionKernel_summandIdeal fg.inj).unique (h.isSolutionKernel_summandIdeal fg.inj).toK (toK_along (P := unl Unit P) s.x fg.inj)).le)

end ArtinAllFields.EF.LocalAtP.TripodSolutions.TripodOrigins
