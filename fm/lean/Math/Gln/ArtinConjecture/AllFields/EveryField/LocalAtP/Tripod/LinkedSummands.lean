import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.ChainRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SheetsNearOrigin
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.TripodFunctor
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.LocalDataSmoothness
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.ParallelPoint
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.TwistedPoint
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {B : Bases O A} {𝔜 : Chain O A}

theorem sat_open {U ι : Type} [CommRing U] [Finite ι] {K ω : Ideal U} [IsNoetherianRing (U ⧸ K)] (q : ω.IsPrime) (I : ι → Ideal U) (l : ∀ i, K ≤ I i) :
    ∃ u ∉ ω, ∀ (i) (𝔮 : Ideal U), 𝔮.IsPrime → u ∉ 𝔮 → I i ≤ 𝔮 → sat (I i) ω ≤ 𝔮 := by
  have := Fintype.ofFinite ι
  choose u n h using fun i => LocalRingUniversalProperty.uniform (K := K) (J' := I i) q (sat_mono le_sup_right le_rfl)
  exact ⟨∏ i, u i, ω.primeCompl.prod_mem fun i _ => n i, fun i 𝔮 q n le r m => (q.mem_or_mem (le (sup_le (l i) le_rfl (h i r m)))).resolve_left
    fun m => n (𝔮.prod_mem (Finset.mem_univ i) m)⟩

theorem near_open {a : J} {ω} (o : IsOrigin d B.toRoots a ω) (un : B.Under 𝔜) : ∀ᶠ S in high A, ∃ u ∉ ω.comap (toK O D J n),
    ∀ 𝔭 : Ideal _, 𝔭.IsPrime → plainSolutionIdeal O d D.K.G S ≤ 𝔭 → u ∉ 𝔭 → Good S d 𝔭 ∧ Near S d 𝔜 a 𝔭 := by
  first | have min := locus_minimal un | have min := locus_minimal 𝔜
  filter_upwards [far_isLevel.filter_mono high_le, o.good.filter_mono high_le, o.locus_le un,
    (Set.finite_Iic n).eventually_all.2 fun k _ => min k] with S ⟨lev, _⟩ ⟨u, nu, good⟩ loc min
  have := Std.isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S) ⟨o.ok, .inl rfl⟩
  have q := o.prime.comap (toK O D J n)
  obtain ⟨w, nw, op⟩ := sat_open (K := plainSolutionIdeal O d D.K.G S) q (fun i : Set (Fin n ⊕ J) × Equiv.Perm (Fin (n + 1)) => fl O S d i.1 i.2) fun _ => plainSolutionIdeal_le_fl
  refine ⟨u * w, q.mul_notMem nu nw, fun 𝔭 q mem ne => ?_⟩
  rw [q.mul_mem_iff_mem_or_mem, not_or] at ne
  have g := good 𝔭 q mem ne.1
  refine ⟨g, g.char, fun l => ?_, fun {k e Q Z π 𝔮 Z'} F P cut => ?_⟩
  · obtain ⟨r, z⟩ := g.regAt o.ok lev l
    have c := Comp.mk r rfl
    exact ⟨c, c.prime, c.ge, c.reg.le, fun q => not_imp_not.1 (z q)⟩
  have g := (good 𝔮 P.prime (plainSolutionIdeal_le_fl.trans P.mem) fun m => ne.1 (P.le m)).figureAux F.toIsFigure lev fun q => ⟨P.memOfParameterMem q, fun m => P.mem (prm_mem_fl_of_mem m)⟩
  have le := (loc k e Q Z π Z' F.toIsFigure F.ord F.disc (fun m => F.disc (F.le m)) fun j h => (cut j h).imp fun _ h => ⟨F.le h.1, h⟩).trans
    (Ideal.comap_mono (op (Z, π) 𝔮 P.prime (fun m => ne.2 (P.le m)) P.mem))
  have min := min k (by simpa using Fintype.card_le_of_injective _ F.inj) Z'
  exact .of_minimal min (g.regAt isAssociativeExponents_zero lev (min.1.2.trans le)).1 le

theorem ab_c : Bijective (Sum.elim (ab D) (vx D 2)) := (Fintype.bijective_iff_injective_and_card _).2
  ⟨ab_mono.injective.sumElim vx_strictMono.injective fun a b => Fin.ne_of_val_ne (by simp only [ab_val, vx_val, Fin.val_two]; omega),
    by simp only [Fintype.card_sum, Fintype.card_fin, n₃]; omega⟩

theorem IsRegularSheetPoint.regWt {z : PlainUniversalRingEmpty O D k →ₐ[O] E.Λ} (o : IsRegularSheetPoint S 𝔜 (RingHom.ker z)) (g : Good S 0 (RingHom.ker z)) (lev : D.IsLevel A.set S) (W : WildPrime D.K → ℤ → Prop)
    (gap : ∀ v h, W v h → ¬ W v (h + 1)) (wt : ∀ v ∈ DistinguishedWildPrimes D, ∀ i, ∃ h, W v h ∧ ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → ((uP O D Empty k).map z).δ v g i = epow O g.1 h) :
    RegAt (pl k S 𝔜 ∅ ⊔ .span {r | z r = 0 ∧ ∃ v ∈ DistinguishedWildPrimes D, ∃ (g : Dec v.1) (i : _) (h : ℤ), g.1.1 ∈ v.1.place.I ∧ r = (uP O D Empty _).δ v g i - epow O g.1 h}) (RingHom.ker z) := by
  choose! w hw eq using wt
  obtain ⟨f, hf⟩ : ∃ f : WildPrime D.K → ℕ → Option ℤ, ∀ v (i : Fin (k + 1)) h, f v i = some h ↔ v ∈ DistinguishedWildPrimes D ∧ w v i = h :=
    ⟨fun v i => if v ∈ DistinguishedWildPrimes D then some (w v (.ofNat _ i)) else none, by simp⟩
  have val : Cond.Valid { wt := f } k := ⟨fun v i hi l hl h a b => by
    obtain ⟨m, a⟩ := (hf v ⟨i, by omega⟩ _).1 a
    exact gap v h (a ▸ hw v m _) (((hf v ⟨l, by omega⟩ _).1 b).2 ▸ hw v m _), fun _ => False.elim⟩
  set X : Set (PlainUniversalRingEmpty O D k) := {r | z r = 0 ∧ ∃ v ∈ DistinguishedWildPrimes D, ∃ (g : Dec v.1) (i : _) (h : ℤ), g.1.1 ∈ v.1.place.I ∧ r = (uP O D Empty _).δ v g i - epow O g.1 h}
  have ge := o.ge
  simp only [fl, sup_le_iff, iSup_le_iff, Ideal.span_singleton_le_iff_mem] at ge
  have le : Cond.ideal O { wt := f } (uP O D Empty k).toLoc ≤ pl k S 𝔜 ∅ ⊔ .span X := Ideal.span_le.2 fun r e => by
    induction e with
    | w => exact Ideal.mem_sup_left ge.1.1.2
    | tri v g i k o => exact Ideal.mem_sup_left (ge.1.2 v g i k o)
    | chr v g i => exact Ideal.mem_sup_left (ge.2 v g i)
    | tors v g j => exact Ideal.mem_sup_left (ge.1.1.1.1 (JetLifting.mem_plainSolutionIdeal fun B _ _ f s => congrFun (s.c_e v g) j))
    | wt v g i h a I =>
      obtain ⟨m, rfl⟩ := (hf ..).1 a
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨(RingHom.sub_mem_ker_iff z).2 ((eq v m i g I).trans (z.commutes _).symm), v, m, g, i, _, I, rfl⟩)
    | cut _ _ _ _ a => exact a.choose_spec.1.elim
    | zero _ a | half _ _ _ _ a | tie _ _ _ _ a | modp _ a => exact a.elim
  have m {r} (e : Cond.Eqn O { wt := f } (uP O D Empty k).toLoc r) : r ∈ conditionSolutionIdeal O 0 D.K.G { wt := f } S := Ideal.mem_sup_right (Ideal.subset_span e)
  refine (Lo.K.regAt_pall_of_avoids val id (g.smooth isAssociativeExponents_zero lev) (le.trans (sup_le o.reg.le (Ideal.span_le.2 fun _ h => h.1))) g.avoids).congr
    ((sup_le (le_sup_of_le_left ge.1.1.1.1) le).trans (le_sat g.prime)) (sup_le (o.eq.ge.trans (sat_mono ?_ le_rfl)) ((Ideal.span_le.2 ?_).trans (le_sat g.prime)))
  · simp only [fl, sup_le_iff, iSup_le_iff, Ideal.span_singleton_le_iff_mem, Set.image_empty, Ideal.span_empty]
    exact ⟨⟨⟨⟨le_sup_left, bot_le⟩, m .w⟩, fun v g i k o => m (.tri v g i k o)⟩, fun v g i => m (.chr v g i)⟩
  rintro _ ⟨e, v, hv, a, i, h, I, rfl⟩
  have inj (f : ℤ_[p] →+* E.Λ) : Injective f := (injective_iff_map_eq_zero f).2 fun a e => by_contra fun ne => by
    have := (algebraMap E.Λ E.κ).charZero
    rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at e
    exact mul_ne_zero ((Units.isUnit _).map f).ne_zero (pow_ne_zero _ (NeZero.ne _)) e
  have : (D.K.ε a.1 ^ w v i).1 = (D.K.ε a.1 ^ h).1 := inj ((algebraMap O _).comp (padicIntHom p O))
    ((eq v hv i a I).symm.trans (((RingHom.sub_mem_ker_iff z).1 e).trans (z.commutes _)))
  rw [epow, ← this]
  exact m (.wt v a i _ ((hf ..).2 ⟨hv, rfl⟩) I)

def IsSummandWeight (j : ℤ) (v : WildPrime D.K) (h : ℤ) : Prop := ∃ i a, (RankInduction₂.blk D 0).wt v i = some a ∧ (h = a ∨ h = j + a)

variable (D) in
theorem exists_isSummandWeight_not_succ : ∃ k : ℕ, ∀ j : ℤ, (p : ℤ) ^ k ∣ j → ∀ (v : WildPrime D.K) (h), IsSummandWeight j v h → ¬ IsSummandWeight j v (h + 1) := by
  have bd {v i a} (h : (RankInduction₂.blk D 0).wt v i = some a) : -(D.κ * D.b : ℤ) ≤ a ∧ a ≤ D.κ * D.b := by
    obtain ⟨⟨-, -, l⟩, rfl⟩ := Lo.blk_wt.1 h
    have l : (i : ℤ) ≤ 2 * D.b := by omega
    have : (0 : ℤ) < D.κ := mod_cast D.κ_pos
    have := Int.natCast_nonneg i
    clear h; push_cast; split_ifs <;> constructor <;> nlinarith
  obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt (2 * (D.κ * D.b) + 1 : ℤ) (y := (p : ℤ)) (mod_cast (Fact.out : p.Prime).one_lt)
  refine ⟨k, fun j dv v h ⟨i, a, ha, e⟩ ⟨l, b, hb, f⟩ => ?_⟩
  have := bd ha; have := bd hb
  have : b ≠ a + 1 := fun e => (Lo.par_blk (n := i + l)).gap v i (by omega) l (by omega) a ha (hb.trans (congrArg _ e))
  have : j = 0 := Int.eq_zero_of_abs_lt_dvd dv (abs_lt.2 (by omega))
  omega

theorem exists_wts_and_inertia_eq_epow {z : U₃ O D →ₐ[O] E.Λ} {u : WildPrime D.K} {j : ℤ} (s : Shape (fun v => if v = u then j else 0) z)
    (l : (RankInduction₂.blk D 0).ideal O (uP O D Empty _).toLoc ≤ RingHom.ker (z.comp (leg O D (ab D)))) (v) (m : v ∈ DistinguishedWildPrimes D) (i) :
    ∃ h, IsSummandWeight j v h ∧ ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → ((uP O D Empty _).map (z.comp (leg O D (ac D)))).δ v g i = epow O g.1 h := by
  obtain ⟨c, a, e⟩ : ∃ c a, ac D i = vx D c a := if h : i.1 ≤ 2 * D.b then ⟨0, ⟨i, by omega⟩, Fin.ext (by simp only [ac_val, vx_val, Fin.val_zero]; split_ifs <;> omega)⟩
    else ⟨2, ⟨i - (2 * D.b + 1), by omega⟩, Fin.ext (by simp only [ac_val, vx_val, Fin.val_two]; split_ifs <;> omega)⟩
  obtain ⟨h, w⟩ : ∃ h, (RankInduction₂.blk D 0).wt v a = some h := ⟨_, Lo.blk_wt.2 ⟨⟨m, by omega, by omega⟩, rfl⟩⟩
  refine ⟨(if c = 2 then if v = u then j else 0 else 0) + h, ⟨_, _, w, by split_ifs <;> simp⟩, fun g I => ?_⟩
  have k : ((uP O D Empty _).map (z.comp (leg O D (ab D)))).δ v g ⟨a, by omega⟩ = epow O g.1 h :=
    sub_eq_zero.1 (Ideal.span_eq_bot.1 ((Lo.ideal_le_ker _).1 l) _ (.wt v g _ h w I))
  rw [fAb.map_eq] at k; rw [fAc.map_eq]
  have k : z (((u₃ O D).c v g).y (vx D 0 a) (vx D 0 a)) = epow O g.1 h :=
    (s.flag.chr v g _).trans ((congrArg (((u₃ O D).map z).δ v g) (Fin.ext (by simp [ab_val, vx_val]))).trans k)
  refine (congrArg (((u₃ O D).map z).δ v g) e).trans ((s.flag.chr v g _).symm.trans ((s.c v g c c a a).trans ?_))
  rw [if_pos rfl, k]; simp only [epow, zpow_add, Units.val_mul, map_mul]

theorem Centre.linked [IsIntegrallyClosed E.Λ] {z₀ z : U₃ O D →ₐ[O] E.Λ} {u : WildPrime D.K} {j : ℤ} (H : Centre S 𝔜 (fun v => if v = u then j else 0) z)
    (lev : D.IsLevel A.set S) (g : Good S (d₃ D) (RingHom.ker z)) (fr : FreeAcross (d₃ D) D.K.G S (.range (vx D 2)) (RingHom.ker z)) (sh : Shape 0 z₀)
    (gap : ∀ (v : WildPrime D.K) (h), IsSummandWeight j v h → ¬ IsSummandWeight j v (h + 1)) (wt : (RankInduction₂.blk D 0).ideal O (uP O D Empty _).toLoc ≤ RingHom.ker ((z₀.comp (leg O D (ab D))).comp (toK O D Empty _)))
    (eq : z.comp (leg O D (ab D)) = (z₀.comp (toK O D _ _)).comp (leg O D (ab D)))
    (tw : IsTwist (figureAux (d₃ D) (Q₂ D) (vx D 2) ((u₃ O D).map z)) (figureAux (d₃ D) (Q₂ D) (vx D 2) ((u₃ O D).map (z₀.comp (toK O D _ _))))) :
    Linked 𝔜 S u j (z₀.comp (leg O D (vx D 2))) ((z₀.comp (leg O D (ab D))).comp (toK O D Empty _)) (z.comp (leg O D (ac D))) := by
  rw [AlgHom.comp_assoc, fAb.figureAlgHom_comp_toK, ← AlgHom.comp_assoc, ← eq] at wt ⊢
  refine ⟨local_comp H.shape.loc _, (H.near.div pAc.all.fits H.pt cutsAc).reg.le, (H.sheet pAc).reg,
    (H.sheet pAc).regWt (g.figureAux fAc lev H.shape.parameterEqZeroIff) lev _ gap (exists_wts_and_inertia_eq_epow H.shape wt), (ac_fst H.shape).trans (ab_fst H.shape).symm,
    by rw [ac_snd H.shape]; exact (H.sheet (pVx 2)).reg, ?_, fun ρ rA no reg zAC zA R x₁ x₂ t => ?_⟩
  · have c := comps_C H.shape
    have c₀ := comps_C (shape_comp_toK sh)
    rw [← ab_fst H.shape, eq, ab_fst (shape_comp_toK sh)] at c
    rw [FigureSolutions.uP_map_comp_toK] at tw c₀
    rw [ac_sub H.shape, (fVx 2).map_eq]
    refine ⟨tw.t, tw.x, tw.j, fun v g => (c v g).trans (congrArg _ (.symm (.trans (c₀ v g) ?_)))⟩
    rw [epow, Pi.zero_apply, zpow_zero, Units.val_one, map_one, map_one, one_smul]
  have rB := no _ (.head _); have rC := no _ (.tail _ (.head _))
  rw [ab_fst H.shape] at rA zA; rw [ab_snd H.shape] at rB; rw [ac_snd H.shape] at rC
  obtain ⟨G, G₂, r, val⟩ := H.isRatio ρ rC reg zAC (g.smooth ok₃ lev) rA rB zA
  obtain ⟨a₁, a₂, e⟩ := r.flat lev g fr H.shape (X := DistinguishedWildPrimes D \ {u}) (fun v m => ⟨m.1, if_neg m.2⟩) t
  obtain ⟨h₁, a₁, e₁⟩ := val _ _ a₁
  obtain ⟨h₂, a₂, e₂⟩ := val _ _ a₂
  exact ⟨h₁, h₂, a₁, a₂, e₁.symm.trans (e.trans e₂)⟩

theorem tripod (h : B.Under 𝔜) (C : Type) [Field C] [CharZero C] [IsAlgClosed C] [Algebra O C]
    {v : D.K.Prime} (hv : v.place ∈ A.set) : ∀ᶠ S in high A, ∀ f ∉ B.Z 0 (2 * D.b) 0 S, ∃ g ∉ genericParallelLegIdeal O D,
    ∀ v₀ : PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] C, Module.Finite O v₀.range → genericParallelLegIdeal O D ≤ RingHom.ker v₀ → v₀ g ≠ 0 →
    ∀ X : Set (PlainUniversalRingEmpty O D (2 * D.b)), X.Countable → (∀ 𝔓 ∈ B.fibre S (RingHom.ker v₀), Disjoint X 𝔓) →
    ∃ (N : Num O C) (z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] N.Λ) (c : _ →ₐ[O] N.Λ), B.Z 0 _ 0 S ≤ RingHom.ker z ∧ z f ≠ 0 ∧
      Apart (E := N.E) (frob v) z ∧ B.General S v₀ X (z.comp (subSolutionHom O D _ 0 _)) ∧ B.General S v₀ X c ∧ ∃ k : ℕ, ∀ u ∈ DistinguishedWildPrimes D, ∀ j : ℤ,
        ∃ z', Apart (E := N.E) (frob v) z' ∧ Linked (E := N.E) 𝔜 S u (p ^ k * j) c (z.comp (toK O D Empty _)) z' := by
  obtain ⟨ω, o, pt⟩ := TripodSolutions.point B C hv
  first | have across := o.across fAb (fVx 2) ab_c | have across := o.across (fVx 2)
  filter_upwards [far_isLevel.filter_mono high_le, pt.filter_mono high_le, (TripodSolutions.twist O A C).filter_mono high_le, near_open o h,
    across.filter_mono high_le, (Lo.eventually_far_un (B.isBase 0 (2 * D.b + 2 * D.b + 1))).filter_mono high_le] with S ⟨lev, _⟩ pt tw ⟨a, na, near⟩ ⟨b, nb, across⟩ U f nf
  obtain ⟨k', gap⟩ := exists_isSummandWeight_not_succ D
  have ge : conditionSolutionIdeal O 0 D.F (RankInduction₂.blk D 0) S ≤ B.Z 0 (2 * D.b) 0 S := (sup_le_sup_left (Lo.blk_le_z (b := 0) (c := 0) (zero_add _).le (.inl rfl)) _).trans
    (U.isLocus (Lo.par_z (zero_add _).le) (Lo.z_core.trans U.core)).min.1.2
  refine (pt f nf _ ((o.prime.comap (toK O D _ _)).mul_notMem na nb)).imp fun g pt => ⟨pt.1, fun v₀ fin l ng X cX dX => ?_⟩
  obtain ⟨N, z, mem, sh, ne, sp, lZ, nf, gA, gC⟩ := pt.2 v₀ fin l ng X cX dX
  have open_ {μ} {z : U₃ O D →ₐ[O] N.Λ} (mem) (sh : TripodSolutions.Shape μ z) (ne : z (a * b) ≠ 0) :=
    And.intro (near _ (RingHom.ker_isPrime z) mem fun m => ne (Ideal.mul_mem_right b _ m))
      (across _ (RingHom.ker_isPrime z) mem (fun m => ne (Ideal.mul_mem_left _ a m)) fun q => (sh.parameterEqZeroIff q).2)
  have F : Std D (d₃ D) D.F := ⟨ok₃, .inr rfl⟩
  have K : Std D (d₃ D) D.K.G := ⟨ok₃, .inl rfl⟩
  have := sh.loc
  have x := ((F.plainSolutionIdeal_le z).1 mem).x (frob v)
  have shK := shape_comp_toK (E := N.E) sh
  obtain ⟨⟨g, -⟩, fr⟩ := open_ (z := z.comp (toK O D _ _)) (fun _ m => mem (F.plainSolutionIdeal_le_comap_toK m)) shK ne
  obtain ⟨k, tw⟩ := tw N _ (a * b) (frob v) g fr shK ne <| by
    rw [FigureSolutions.uP_map_comp_toK, Pl.charpoly, show ((u₃ O D).map z).toK.r (frob v) = ((u₃ O D).map z).r (frob v) from (dif_pos (frob v).2).trans (congrArg El.y x)]
    exact sp
  refine ⟨N, _, _, lZ, nf, apart (E := N.E) sh x sp (.inl rfl), (congrArg _ (ab_fst (E := N.E) sh)).mpr gA, gC, k + k', fun u _ j => ?_⟩
  rw [pow_add, mul_assoc]
  obtain ⟨z', mem', sh', ne', sp', eq, t⟩ := tw u (p ^ k' * j)
  obtain ⟨⟨g, nr⟩, fr⟩ := open_ mem' sh' ne'
  have := sh'.loc
  exact ⟨_, apart (E := N.E) sh' (((K.plainSolutionIdeal_le z').1 mem').x _) sp' (.inr rfl), Centre.linked (E := N.E) ⟨nr, sh', mem'⟩ lev g fr sh
    (gap _ ((dvd_mul_right ..).mul_left _)) (le_sup_right.trans (JetLifting.pall_le_comap_toK (ge.trans lZ))) eq t⟩

end ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
