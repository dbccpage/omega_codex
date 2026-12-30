import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Origins.DiscAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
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

structure Dg (L : Loc D.K n R) : Prop where
  w : L.w = 0
  t : L.t = 0
  c : ∀ v g, (L.c v g).y = .diagonal (L.δ v g)
variable (D) in
abbrev dC : Cond D.K := .diag { zero := .univ }

theorem Dg.isFlaggedInOrder_of_diagonal (h : Dg L) (π) : Flagged π L :=
  ⟨h.w, fun v g i k o => by rw [h.c]; exact Matrix.diagonal_apply_ne _ (π.injective.ne (by rintro rfl; simp [Out] at o)), by simp [h.c]⟩
theorem Dg.map (h : Dg L) (f : R →+* R') : Dg (L.map f) :=
  ⟨by simp [h.w], by ext; simp [h.t], fun v g => (congrArg (·.map f) (h.c v g)).trans (Matrix.diagonal_map f.map_zero)⟩
theorem Dg.push {P : Pl D J n R} (h : Dg P.toLoc) {f : Mat n R → Mat k R} (dg : ∀ x, f (.diagonal x) = .diagonal (x ∘ e)) {t η} {l : J' → R} (z : t = 0) :
    Dg (P.push f e t l η).toLoc := ⟨h.w, z, fun v g => (congrArg f (h.c v g)).trans (dg _)⟩

theorem ideal_diag_iff [Algebra O R] (ce : ∀ v g, (L.c v g).e = 0) {m : Prop} :
    Cond.ideal O (.diag { zero := .univ, modp := m }) L = ⊥ ↔ Dg L ∧ (m → ∀ c : O, ¬ IsUnit c → algebraMap O R c = 0) := by
  refine Ideal.span_eq_bot.trans ⟨fun z => ⟨⟨z _ .w, funext fun j => z _ (.zero j trivial), fun v g => ?_⟩, fun m c n => z _ (.modp c m n)⟩, fun ⟨h, z⟩ r e => ?_⟩
  · ext i j; obtain rfl | ne := eq_or_ne i j
    · rw [Matrix.diagonal_apply_eq]; exact sub_eq_zero.1 (z _ (.chr v g i))
    · rw [Matrix.diagonal_apply_ne _ ne]; exact z _ (.cut v g i j (FlaggedLoci.across_univ (Fin.val_ne_of_ne ne)))
  cases e with
  | w => exact h.w
  | tri v g i k o => exact (h.isFlaggedInOrder_of_diagonal 1).tri v g i k o
  | chr | tors => simp [h.c, ce]
  | wt _ _ _ _ h => cases h
  | zero j => exact congrFun h.t j
  | cut v g i k a => simp [h.c, Fin.ne_of_val_ne (FlaggedLoci.across_ne a)]
  | modp c m n => exact z m c n
  | _ => exact False.elim ‹_›
theorem ideal_eq_bot_iff_isDiagonalLocalData [Algebra O R] (ce : ∀ v g, (L.c v g).e = 0) : (dC D).ideal O L = ⊥ ↔ Dg L := (ideal_diag_iff ce).trans (and_iff_left False.elim)

variable (O d S P) in
structure Core : Prop where
  sol : IsPlainSolution d D.F B S P
  dg : Dg P.toLoc
  modp : ∀ c : O, ¬ IsUnit c → algebraMap O B c = 0
  δ : ∀ v g i, P.δ v g i = 1

variable (A) in
structure Wide (r : 𝔾 p → Mat n R) : Prop where
  det : ∃ g : Fin (n + 1) × Fin (n + 1) → D.Γ, (Matrix.of fun a b => r (g b) a.1 a.2).det ≠ 0
  indep : ∀ v : D.K.Prime, v.place ∈ A.set → Lo.Indep fun i => r (frob v) i i

theorem Wide.of_ker {U : Type} [CommRing U] (P : Pl D J n U) (f : U →+* R) (f' : U →+* R') (k : ∀ x, f' x = 0 → f x = 0) (w : Wide A (P.map f).r) : Wide A (P.map f').r := by
  refine ⟨w.det.imp fun g => mt ?_, fun v m a b e => w.indep v m ?_⟩
  · have := k (Matrix.of fun a b => P.r (g b) a.1 a.2).det
    rwa [RingHom.map_det, RingHom.map_det] at this
  · have := k (∏ i, P.r (frob v) i i ^ a i - ∏ i, P.r (frob v) i i ^ b i)
    simp only [map_sub, map_prod, map_pow, sub_eq_zero] at this
    exact this e

theorem Wide.mul [IsDomain R] {r r' : 𝔾 p → Mat n R} (w : Wide A r) (c : Fin (n + 1) → Fin (n + 1) → R) (ne : ∀ i j, c i j ≠ 0) (one : ∀ i, c i i = 1)
    (h : ∀ (g : D.K.G) i j, r' g i j = c i j * r g i j) : Wide A r' := by
  refine ⟨w.det.imp fun g z => ?_, by simpa only [h, one, one_mul] using w.indep⟩
  have h (g : D.Γ) (i j) : r' g i j = c i j * r g i j := h ⟨g, D.Γ_le_K g.2⟩ i j
  simp only [h]
  exact (Matrix.det_mul_column (fun a => c a.1 a.2) (.of fun a b => r (g b) a.1 a.2)).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => ne _ _) z)

theorem spans_iff (P : Pl D J n R) {I : Ideal R} (q : I.IsPrime) : SpansAt (fun g : D.Γ => P.r g) ⊤ I ↔
    ∃ g : Fin (n + 1) × Fin (n + 1) → D.Γ, (Matrix.of fun a b => (P.map (Lo.frac I)).r (g b) a.1 a.2).det ≠ 0 :=
  (JetLifting.spans_iff q).trans (exists_congr fun g => by rw [← Lo.frac_zero, RingHom.map_det]; rfl)

theorem Wide.sep (ok : d.Ok) (P : Pl D J n R) {I : Ideal R} (_ : I.IsPrime) (t : ∀ j, P.t j ∈ I) (w : Wide A (P.map (Lo.frac I)).r) (v : D.K.Prime)
    (m : v.place ∈ A.set) : ((P.map (Lo.frac I)).charpoly d (frob v)).Separable := by
  rw [Pl.charpoly, Matrix.charpoly_of_upperTriangular, Polynomial.separable_prod_X_sub_C_iff]
  · simpa [toMat_apply, scale, ok.self] using (w.indep v m).inj
  · intro i k (l : k < i)
    rw [toMat_apply, wt, Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩), zero_mul]
    exact (if_pos ⟨le_rfl, l⟩).trans ((Lo.frac_zero I).2 (t _))

theorem atP_eq_map_frac : atP I = (uP O D J n).map (Lo.frac I) := rfl
theorem parameters_uP_mem_maximalIdeal : ∀ q, parameters₂ (uP O D J n) q ∈ maximalIdeal _ := Sum.forall.2 ⟨fun _ => Ser.X_mem _, fun _ => Ser.X_mem _⟩

variable (P I) in
def IsSolutionKernel : Prop := ∃ f : PlainUniversalRing O D J n →ₐ[O] B, IsLocalHom f ∧ (uP O D J n).map f = P ∧ ker f = I

theorem exists_is (st : Std D d H) (q : I.IsPrime) (l : plainSolutionIdeal O d H S ≤ I) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (_ : IsDomain B) (P : Pl D J n B), IsSolutionKernel P I := by
  obtain ⟨B, _, _, c, f, l, k, dom, -⟩ := JetLifting.exists_quot st.isCNL_quotient_plainSolutionIdeal₂ l q.ne_top
  exact ⟨B, _, _, c, dom q, _, f, l, rfl, k⟩

variable (O D k) in
def ch : PlainUniversalRingEmpty O D k →ₐ[O] PlainUniversalRing O D Unit k := ((uP O D Unit k).toChain (disc k)).hom O
variable (O D d Q e a) in
def dMap : PlainUniversalRing O D Unit k →ₐ[O] PlainUniversalRing O D J n := (unscaledFigure d Q e a (parameters₂ (uP O D J n)) (uP O D J n)).hom O
variable (e I) in
def summandIdeal : Ideal (PlainUniversalRing O D Unit k) := (I.comap ((unl Unit (uP O D J n)).hom O)).comap (((uP O D Unit n).along e).hom O)

namespace IsSolutionKernel
variable (h : IsSolutionKernel P I)
include h

theorem op {U : Pl D J' k (PlainUniversalRing O D J n)} (m : ∀ a, U.co a ∈ maximalIdeal _) (F : Pl D J n B → Pl D J' k B)
    (nat : ∀ f : PlainUniversalRing O D J n →+* B, U.map f = F ((uP O D J n).map f)) : IsSolutionKernel (F P) (I.comap (U.hom O)) := by
  obtain ⟨f, _, rfl, rfl⟩ := h
  exact ⟨f.comp (U.hom O), inferInstance, (congrArg (Pl.map f) (Pl.map_hom (O := O) m)).trans (nat f.toRingHom), rfl⟩

theorem unique {P' : Pl D J n B} (h' : IsSolutionKernel P' I') (e : P = P') : I = I' := by
  obtain ⟨f, _, rfl, rfl⟩ := h
  obtain ⟨f', _, rfl, rfl⟩ := h'
  have := JetLifting.local_alg f
  rw [← Pl.hom_map f, e, Pl.hom_map]

theorem prime [IsDomain B] : I.IsPrime := by obtain ⟨f, -, -, rfl⟩ := h; exact RingHom.ker_isPrime f
theorem mem : ∀ a, P.co a ∈ maximalIdeal B := by obtain ⟨f, _, rfl, -⟩ := h; exact Pl.uP_mem f
theorem prm_mem_iff_eq_zero (q) : parameters₂ (uP O D J n) q ∈ I ↔ parameters₂ P q = 0 := by obtain ⟨f, -, rfl, rfl⟩ := h; rw [← comp_prm_eq_prm_map]; rfl
theorem avoids : (uP O D J n).Avoids O 1 I ↔ P.Avoids O 1 ⊥ := by
  obtain ⟨f, -, rfl, rfl⟩ := h; exact Lo.avoids_comap (P := (uP O D J n).toLoc) (f := f) (𝔭 := ⊥) rfl

theorem fl_le_iff_isPlainSolution (ok : d.Ok) : fl O S d Z π ≤ I ↔ IsPlainSolution d D.K.G B S P ∧ (∀ q ∈ Z, parameters₂ P q = 0) ∧ Flagged π P.toLoc := by
  obtain ⟨f, _, rfl, rfl⟩ := h
  rw [fl_le_ker_iff, Std.plainSolutionIdeal_le ⟨ok, .inl rfl⟩, ← comp_prm_eq_prm_map]; rfl

theorem pall_le_iff_isPl_and_dg (ok : d.Ok) : conditionSolutionIdeal O d D.F (dC D) S ≤ I ↔ IsPlainSolution d D.F B S P ∧ Dg P.toLoc := by
  obtain ⟨f, _, rfl, rfl⟩ := h
  rw [conditionSolutionIdeal, sup_le_iff, Std.plainSolutionIdeal_le ⟨ok, .inr rfl⟩, Lo.ideal_le_ker]
  exact and_congr_right fun s => ideal_eq_bot_iff_isDiagonalLocalData s.c_e

theorem core_iff (ok : d.Ok) : parallelDiagonalIdeal O d .univ S ≤ I ↔ Core O S d P := by
  obtain ⟨f, _, e, rfl⟩ := h
  have k (v g i) : (uP O D J n).δ v g i - 1 ∈ ker f ↔ P.δ v g i = 1 := by rw [RingHom.sub_mem_ker_iff, map_one, ← e]; rfl
  rw [parallelDiagonalIdeal, conditionSolutionIdeal, sup_le_iff, sup_le_iff, Std.plainSolutionIdeal_le ⟨ok, .inr rfl⟩, Lo.ideal_le_ker, Ideal.span_le, e,
    show (uP O D J n).toLoc.map f = P.toLoc from congrArg (·.toLoc) e]
  refine ⟨fun ⟨⟨s, i⟩, δ⟩ => ?_, fun c => ⟨⟨c.sol, (ideal_diag_iff c.sol.c_e).2 ⟨c.dg, fun _ => c.modp⟩⟩, ?_⟩⟩
  · rw [ideal_diag_iff s.c_e] at i
    exact ⟨s, i.1, i.2 trivial, fun v g i => (k v g i).1 (δ ⟨v, trivial, g, i, rfl⟩)⟩
  · rintro _ ⟨v, -, g, i, rfl⟩; exact (k v g i).2 (c.δ v g i)

theorem wide (b : IsPBase d A I' X) (l : I ≤ I') : Wide A P.r := by
  obtain ⟨f, -, rfl, rfl⟩ := h
  exact .of_ker (uP O D J n) (Lo.frac I') f.toRingHom (fun _ z => (Lo.frac_zero I').2 (l z)) ⟨(spans_iff _ b.prime).1 b.spans, b.indep⟩

theorem wide_at (w : Wide A P.r) : Wide A (atP I).r := by
  obtain ⟨f, -, rfl, e⟩ := h
  exact .of_ker (uP O D J n) f.toRingHom (Lo.frac I) (fun _ z => e.ge ((Lo.frac_zero I).1 z)) w

theorem r_at {g i j} (z : P.r g i j = 1) : (atP I).r g i j = 1 := by
  obtain ⟨f, -, rfl, e⟩ := h
  exact ((Lo.frac_eq I).2 (e.le ((RingHom.sub_mem_ker_iff f).2 (z.trans (map_one f).symm)))).trans (Lo.frac I).map_one

theorem isBig [IsDomain B] (ok : d.Ok) (w : Wide A P.r) (t : P.t = 0) : IsBig d A I :=
  ⟨h.prime, (spans_iff _ h.prime).2 (h.wide_at w).det, Wide.sep ok (uP O D J n) h.prime (fun j => (h.prm_mem_iff_eq_zero (.inl j)).2 (congrFun t j)) (h.wide_at w)⟩

theorem isPBase [IsDomain B] (ok : d.Ok) (w : Wide A P.r) {T : A.Level} (c : Core O T.1 d P) : IsPBase d A I .univ :=
  ⟨h.isBig ok w c.dg.t, ⟨T, (h.core_iff ok).2 c⟩, (h.wide_at w).indep⟩

protected theorem toK : IsSolutionKernel P.toK (I.comap (toK O D J n)) :=
  h.op (U := (uP O D J n).toK) (Pl.plain_mem (fun a => Pl.uP_mem' (.inl a)) fun _ => Ser.X_mem _) Pl.toK fun f => Pl.plain_map f ..
variable (J') in
protected theorem unl : IsSolutionKernel (unl J' P) (I.comap ((unl J' (uP O D J n)).hom O)) := h.op (unl_co_mem Pl.uP_mem') (unl J') unl_map_comm
protected theorem isSolutionKernel_summandIdeal (inj : Injective e) : IsSolutionKernel ((unl Unit P).along e) (summandIdeal e I) := (h.unl Unit).op (along_mem inj Pl.uP_mem') (Pl.along e) along_map
protected theorem dMap (f : IsFigure d Q Z e) (a) : IsSolutionKernel (unscaledFigure d Q e a (parameters₂ P) P) (I.comap (dMap O D d Q e a)) :=
  h.op (unscaledFigure_mem f Pl.uP_mem' fun q _ => parameters_uP_mem_maximalIdeal q) (fun P => unscaledFigure d Q e a (parameters₂ P) P) fun f => by rw [unscaledFigure_map, comp_prm_eq_prm_map]
omit h in
protected theorem ch {P : Pl D Unit k B} {I : Ideal (PlainUniversalRing O D Unit k)} (h : IsSolutionKernel P I) : IsSolutionKernel (P.toChain (disc k)) (I.comap (ch O D k)) :=
  h.op (Pl.toChain_mem disc_ok Pl.uP_mem') (Pl.toChain _) fun f => Pl.toChain_map f _
end IsSolutionKernel

theorem comap_figureAlgHom (h : IsFigure d Q Z e) (ha : d a = disc n ()) (hQ : .inr a ∉ Q) : I.comap (figureAlgHom O D d Q e) = (I.comap (dMap O D d Q e a)).comap (ch O D k) := by
  have m : (uP O D Unit k).map (dMap O D d Q e a).toRingHom = _ := Pl.map_hom (unscaledFigure_mem h Pl.uP_mem' fun q _ => parameters_uP_mem_maximalIdeal q)
  have c : (uP O D Empty k).map (ch O D k) = _ := Pl.map_hom (Pl.toChain_mem disc_ok Pl.uP_mem')
  rw [figureAlgHom, ← unscaledFigure_toChain h ha hQ, ← m, ← Pl.toChain_map, ← c]
  exact congrArg (I.comap ·) (Pl.hom_map ((dMap O D d Q e a).comp (ch O D k)))

theorem Dg.toChain (h : Dg P.toLoc) (ok : d.Ok) : Dg (P.toChain d).toLoc :=
  h.push (fun x => by ext i j; by_cases h : i = j <;> simp [scale, h, ok.self]) h.t
theorem IsSolutionKernel.isPl_toChain {P : Pl D Unit k B} {I : Ideal (PlainUniversalRing O D Unit k)} (h : IsSolutionKernel P I) (s : IsPlainSolution (disc k) H B S P) : IsPlainSolution 0 H B S (P.toChain (disc k)) :=
  s.toChain disc_ok (disc_ok.units h.mem) (by simp [disc, eq_comm])

end ArtinAllFields.EF.LocalAtP.TripodSolutions.TripodOrigins
