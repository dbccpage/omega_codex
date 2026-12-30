import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.MatrixSolution
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Jets.Jet
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Jets.Periods
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble Gal RankInduction₂ Filter
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W C : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CharZero C] [IsAlgClosed C] [Algebra O C] {n : ℕ} {E 𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

theorem CriticalJets.datOf_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (π : Par D.K n R) (P : EveryFieldAutomorphy.Sol D.K n R) : datOf (π.map f) (P.map f) = (datOf π P).map f := by
  have k (y : Mat n R) (i) : (y.map f - 1).charpoly.coeff i = f ((y - 1).charpoly.coeff i) := by
    rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, Matrix.map_sub _ (map_sub f), Matrix.map_one _ f.map_zero f.map_one]
  exact Dat.ext rfl rfl rfl (funext₂ fun _ _ => k _ _)

theorem CriticalJets.isJet (hC : Bounded O C) {z : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] C} (M : Model S z) {B : Dom E} {P : EveryFieldAutomorphy.Sol D.K (2 * D.b) B} {π : Par D.K _ B} {m} {b : B.Pt}
    (sol : EveryFieldAutomorphy.IsSol S P) (mk : IsMarked π m) (ez : P.map b.f = M.sol) (par : π.map b.f = M.P.toPar.map Subtype.val) (tri : ∀ v : PrimeOutsideSet D, EveryFieldAutomorphy.IsTri (P.c v))
    (off : ∀ (v : PrimeOutsideSet D) g i, π.δ v g i = P.c v g i i) {R : ArtinLocalAlgebra C} [Algebra O R] [IsScalarTower O C R] {f : B →+* R}
    (lin : ∀ a : IntegerSubring₂ E, f (algebraMap _ B a) = algebraMap C R (algebraMap (PadicAlgCl p) C a)) (res : ∀ a, R.r (f a) = algebraMap _ C (b.f a)) :
    IsJet M (π.map f) (P.map f) := by
  have zp (a) : f (algebraMap _ B (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E a)) = algebraMap O R (padicIntHom p O a) := by rw [lin, IsScalarTower.algebraMap_apply O C R, algebraMap_padicIntHom_eq hC]; rfl
  have ct {X : Type} [TopologicalSpace X] {u : X → B} : IsCont B u → IsCont O fun t => f (u t) :=
    (dom_jet b f (by simp [nil_iff, res]) _ zp).2 (IsLocalRing.ringJacobson_eq_maximalIdeal O ▸ IsScal.p_mem)
  let F : Mat (2 * D.b) B →+* _ := f.mapMatrix
  have rep {G : Type} [Group G] [TopologicalSpace G] {x : G → _} (h : EveryFieldAutomorphy.IsLift x) : IsRep O fun g => F (x g) := by
    have r : (IsLocalRing.residue B).mapMatrix (x 1 - 1) = 0 := Matrix.ext fun i k => (IsLocalRing.residue_eq_zero_iff _).2 (h.res 1 i k)
    rw [map_sub, sub_eq_zero] at r
    have u : IsUnit (x 1) := (Matrix.isUnit_iff_isUnit_det _).2 (.of_map (IsLocalRing.residue B) _ (by rw [RingHom.map_det, r]; simp))
    exact ⟨by rw [show x 1 = 1 from u.mul_left_cancel (by rw [← h.mul, mul_one, mul_one]), map_one], fun _ _ => by rw [h.mul, map_mul],
      cont_mat.2 fun i k => ct (EveryFieldAutomorphy.DomainFamilyAlgebra.isCont_mat.1 h.cont i k)⟩
  refine ⟨⟨fun v g h i => (congrArg f ((mk.chr v i).mul g h)).trans (map_mul ..), fun v i => ct (mk.chr v i).cont,
    fun v g i t => (congrArg f ((mk.chr v i).tors g t)).trans f.map_one, rep sol.rep, fun v => rep (sol.comp v), fun g m => (congrArg F (sol.unr g m)).trans F.map_one, fun v => ?_,
    fun v m => funext fun _ => by simp [sol.η_zero v m], fun v g => (F.map_mul ..).symm.trans ((congrArg F (sol.frame v g)).trans (F.map_mul ..))⟩, fun v g i h e m => ?_,
    fun v m g i => ⟨congrArg f (off ⟨v, m⟩ g i).symm, fun k o => (congrArg f ((tri ⟨v, m⟩).tri g i k o)).trans f.map_zero⟩,
    (congrArg (π.map ·) (funext res)).trans (congrArg (Par.map (algebraMap _ C)) par), by rw [← ez]; exact congrArg P.map (funext res)⟩
  · have sm (a : B) (y) : F (a • y) = f a • F y := Matrix.ext fun _ _ => f.map_mul ..
    have := congrArg F (sol.chart v)
    simp only [map_add, map_sum, sm, map_pow, map_sub, map_one] at this
    exact this
  · obtain rfl := Option.some.inj (e.symm.trans (blk_wt ⟨v.1, v.2⟩ i))
    refine (congrArg f (sub_eq_zero.1 (B.dense _ fun b _ => ?_))).trans (zp _)
    rw [map_sub, sub_eq_zero, b.lin]
    have w (g : Dec v.1.1) (m) := (mk.wt ⟨v.1, v.2⟩ g i b m).trans (toQ_zpow ..).symm
    dsimp only at w ⊢
    split_ifs at w ⊢
    · exact w g m
    · have := w g⁻¹ (inv_mem m)
      rwa [inv_inv, Subgroup.coe_inv, map_inv, inv_zpow'] at this

theorem jetsOn (hC : Bounded O C) (hE : IntermediateField.normalClosure ℚ_[p] 𝒦 (PadicAlgCl p) ≤ E)
    {V} {I : ℕ → Ideal (𝕋 O D.K (2 * D.b))} {z : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] C} (M : Model S z) (H : HoldsAt V (z.comp (blockP O D _ 0)))
    (on : ∀ m, ∃ u, z (toK O D Empty _ u) ≠ 0 ∧ ∀ r ∈ I m, u * plainDataHom O D _ r ∈ onC V S m _ 0) {Y} {U : Pins D Y 𝒦} (hU : Carried U)
    {B : Dom E} {P : EveryFieldAutomorphy.Sol D.K (2 * D.b) B} {w : B} {ρ : InV D → 𝒦.fixingSubgroup → Mat (2 * D.b) B} {m : InV D → _} {b : B.Pt}
    (sol : EveryFieldAutomorphy.IsSol S P) (ez : P.map b.f = M.sol) (w0 : b.f w = 0) (fl : (blk D 0).ideal O (uP O D Empty _).toLoc ≤ RingHom.ker z)
    (tri : ∀ v : PrimeOutsideSet D, EveryFieldAutomorphy.IsTri (P.c v)) (tie : ∀ (v : InV D) s, EveryFieldAutomorphy.side (P.c v) (U.e v s) = ρ (U.π v) s) (tr : ∀ u, EveryFieldAutomorphy.TrueAt D.toConst b w (ρ u) (m u)) :
    ∃ δ, IsMarked ⟨w, δ⟩ (m ∘ U.π) ∧ (∀ (v : PrimeOutsideSet D) g i, δ v g i = P.c v g i i) ∧ JetsOn C I (datOf ⟨w, δ⟩ P) b := by
  classical
  choose δ X pow cont diag mark det per using tr
  choose χ cχ eχ wt using fun (v : InV D) i => CriticalJets.exists_char (U.pin v) _ (cont (U.π v) i) (mark _ i)
  obtain ⟨Δ, ins, off⟩ : ∃ Δ : ∀ v : WildPrime D.K, Dec v.1 → Fin D.N → B, (∀ (v : InV D) g i, Δ v g i = χ v i g) ∧ ∀ (v : PrimeOutsideSet D) g i, Δ v g i = P.c v g i i :=
    ⟨fun v g i => if h : v.1.place ∈ D.V then χ ⟨v, h⟩ i g else P.c v g i i, fun v _ _ => dif_pos v.2, fun v _ _ => dif_neg v.2⟩
  have both {Φ : WildPrime D.K → Prop} (a : ∀ v : InV D, Φ v) (b : ∀ v : PrimeOutsideSet D, Φ v) (v) : Φ v := if h : _ then a ⟨v, h⟩ else b ⟨v, h⟩
  have val : ∀ v g i, b.f (Δ v g i) = b.f (P.c v g i i) := both (fun v g i => by
    have k : ∀ g, b.f (χ v i (if up v.1.1 then g else g⁻¹)) = b.f (EveryFieldAutomorphy.side (P.c v) g i i) := (U.e v).surjective.forall.2 fun s => by rw [eχ, tie, diag]
    unfold EveryFieldAutomorphy.side at k
    rw [ins]
    split_ifs at k
    exacts [k g, by simpa using k g⁻¹]) fun v g i => by rw [off]
  have val' (v g i) : b.f (Δ v g i) = M.P.δ v g i := by rw [val, ← CriticalJets.sol_diag M fl, ← ez]; rfl
  have sm (v g i) : ¬ IsUnit (Δ v g i - 1) := (CriticalJets.nonunit_iff b).2 (by simpa [val] using b.lt _ ((sol.comp v).res g i i))
  have nu : ¬ IsUnit w := fun u => (u.map b.f).ne_zero w0
  have mk : IsMarked ⟨w, Δ⟩ (m ∘ U.π) := by
    refine ⟨fun a => a.casesOn nu sm, both (fun v i => ?_) fun v i => ?_, fun v g i b => by simpa only [ins] using (wt v i g b).1, fun v g i b => by simpa only [ins, Function.comp] using (wt v i g b).2⟩
    · simp only [ins]
      exact ⟨map_mul _, cχ v i, fun g t => CriticalJets.tors_one b _ (cχ v i) (fun g => ins v g i ▸ sm v g i) t (by rw [← ins, val', M.isPlainSolution₂.δ_tors _ _ _ t]; rfl)⟩
    simp only [off]
    refine ⟨fun g h => ?_, EveryFieldAutomorphy.DomainFamilyAlgebra.isCont_mat.1 (sol.comp v).cont i i, fun g t => (tri v).tors g t i⟩
    rw [(sol.comp v).mul, Matrix.mul_apply]
    refine Fintype.sum_eq_single i fun k ne => ?_
    obtain o | o : Out (up v.1.1) i k ∨ Out (up v.1.1) k i := by unfold Out; split <;> omega
    all_goals simp [(tri v).tri _ _ _ o]
  refine ⟨Δ, mk, off, fun R _ _ f lin res => ?_⟩
  have wz : M.P.w.1 = 0 := (map_eq_zero (algebraMap _ C)).1 ((congrArg (·.w) M.eq).symm.trans (CriticalJets.eqn fl .w))
  have jet := CriticalJets.isJet hC M sol mk ez (Par.ext (w0.trans wz.symm) (funext₃ val')) tri off lin res
  have rep (d) (v : InV D) (s) : repAt (CriticalJets.plainSolutionBlock d (.map f ⟨w, Δ⟩) (P.map f)) (u := v) (U.e v) s = CriticalJets.cj d ((ρ (U.π v) s).map f) :=
    (CriticalJets.repAt_plainSolutionBlock ..).trans (congrArg _ (by rw [← tie, EveryFieldAutomorphy.map_side]; rfl))
  have chr (d) (v : InV D) (s) : chrAt (CriticalJets.plainSolutionBlock d (.map f ⟨w, Δ⟩) (P.map f)) (u := v) (U.e v) s = fun i => f (δ (U.π v) i s) :=
    funext fun i => congrArg f ((ins v ..).trans (eχ ..))
  have tr (d u) (Q : Blk D R) (v : DistinguishedWildPrimes D) (e : 𝒦.fixingSubgroup ≃ₜ* Dec v.1.1) (rep : ∀ s, repAt Q e s = CriticalJets.cj d ((ρ u s).map f))
      (chr : ∀ s, chrAt Q e s = fun i => f (δ u i s)) (ew : Q.w = f w) : DetAt C Q e ∧ PeriodsAt C Q e := by
    simp only [DetAt, PeriodsAt, rep, chr, ew]
    refine ⟨fun s l le e m z => ?_, fun i ne => ?_⟩
    · rw [CriticalJets.det_diagonalConj₂, ← CriticalJets.pow_jet hE (pow u) nu lin le e z, ← map_prod, ← map_mul, ← det, f.map_det]; rfl
    let _ := ((algebraMap C R).comp (algebraMap ℂ_[p] C)).toAlgebra
    have tw (a) : algebraMap C R (algebraMap (PadicAlgCl p) C a) = algebraMap ℂ_[p] R a := congrArg _ (IsScalarTower.algebraMap_apply _ ℂ_[p] C a)
    obtain ⟨T, _, mem⟩ := (CriticalJets.dom_jet b f (by simp [CriticalJets.nil_iff, res]) ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap _ _)) fun a => (lin _).trans (tw _)).1
    have : CA.IsCNL ℂ_[p] := ⟨⟩
    have := CriticalJets.isCNL_subalgebra_of_finite T
    refine CriticalJets.hasPeriod_diagonalConj (CriticalJets.period_base (per u T (f.codRestrict T mem) (fun a => Subtype.ext ((lin a).trans (tw _))) (fun a => ?_) i ne) T.val.toRingHom fun _ => rfl) d⁻¹ fun s j k => ?_
    · exact (IsNilpotent.map_iff (f := T.val) Subtype.val_injective).1 (by simp [CriticalJets.nil_iff, ← tw, res])
    · simp [CriticalJets.diagonalConj_apply₂]; ring
  obtain ⟨k, x, c, le, e⟩ := jet.onC hC H (fun d y e => CriticalJets.parB_le hU e (fun u s => CriticalJets.cj d ((ρ u s).map f)) (fun u s i => f (δ u i s)) (rep d) (chr d))
    fun d v => ⟨𝒦, ‹_›, U.e v, U.pin v, tr d _ _ v _ (rep d v) (chr d v) rfl⟩
  obtain ⟨u, ne, mem⟩ := on k
  rw [CriticalJets.datOf_map] at e
  exact ⟨k, x.comp (plainDataHom O D _), fun r h => (CriticalJets.unit_of_r (a := x u) ((DFunLike.congr_fun c u).trans_ne ne)).mul_right_eq_zero.1 ((map_mul x ..).symm.trans (le (mem r h))), e⟩

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
