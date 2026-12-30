import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.KidaFormula.GroupRingTensors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.GaussPointHypotheses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.AnticyclotomicSystem
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.PluckerVectors
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.KidaFormula
open Charts Function Matrix Lines ArtinSoluble.R.Red ArtinSoluble.R.Setting ArtinSoluble.R.Moduli IsLocalRing SelmerSummand
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {S : Set (Place p)} {O κ : Type} [CommRing O] [Field κ]

theorem eul_eq {K : LimitField p} (h : IsPrimeSet K S) : ∃ (I : Type) (_ : Fintype I) (v : I → Place p) (φ : I → K.toSubgroup), IsReps K S v ∧
    (∀ i, (v i).IsFrob K (φ i)) ∧ ∀ (A : Type) [CommRing A] (ρ : MatRep K.toSubgroup (ZMod p) A), eul ρ S = ∏ i, (1 - ρ (φ i)).det := by
  obtain ⟨n, v, hv⟩ := h.exists_reps
  have fin : {v : MulAction.orbitRel.Quotient K.toSubgroup (Place p) | v.out ∈ S}.Finite := (Set.finite_range fun i => ⟦v i⟧).subset fun q m =>
    (hv.surj _ m).imp fun i ⟨g, m, e⟩ => (Quotient.sound (by exact ⟨⟨g, m⟩, e⟩)).symm.trans q.out_eq
  have := fin.fintype
  refine ⟨_, this, (·.1.out), fun v => inK K (Classical.epsilon (v.1.out.IsFrob K)),
    ⟨(·.2), fun w m => ?_, fun i j g m e => Subtype.ext (Quotient.out_equiv_out.1 (by exact ⟨⟨g, m⟩, e⟩)).symm⟩, fun v => ?_,
    fun A _ ρ => (finprod_set_coe_eq_finprod_mem {v : MulAction.orbitRel.Quotient K.toSubgroup (Place p) | v.out ∈ S}).symm.trans (finprod_eq_prod_of_fintype _)⟩
  · obtain ⟨g, e⟩ := Quotient.mk_out (s := MulAction.orbitRel K.toSubgroup (Place p)) w
    exact ⟨⟨⟦w⟧, Set.mem_of_eq_of_mem (s := S) e.symm (h.stable g g.2 w m)⟩, _, g⁻¹.2, inv_smul_eq_iff.2 e.symm⟩
  · have := Classical.epsilon_spec (v.1.out.exists_isFrob K)
    beta_reduce; rwa [inK_of_mem this.mem]

theorem tame_set {K : LimitField p} (h : IsLevel K S) : IsPrimeSet K (S \ pPlaces p) := h.1.diff (isLevel_pPlaces _).stable

theorem katz {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CA.IsCNL A] [Algebra A O] [IsLocalRing O] {K : LimitField p}
    {ρ : MatRep K.toSubgroup (ZMod p) O} {Q : ι → Marked p} {ℓ} (hL : ∀ t, ρ.Lined A (D.side t) (pPlaces p) (pPlaces p \ (D.side t).P) Q ℓ)
    (pt : ∀ (k : Type) [Field k] [Algebra A k] [Algebra O k] [IsScalarTower A O k], (ρ.base k).IsBundlePoint A (pPlaces p) Q fun i => algebraMap O k ∘ ℓ i)
    (hS : IsLevel K S) (new : ∀ i, (Q i).w ∉ S) (κ : Type) [Field κ] [Algebra A κ] [Algebra O κ] [IsScalarTower A O κ] :
    ∃ L : Bool → Matrix _ ι O, Cross (K.toSubgroup.relIndex D.E.E * p) L ∧
      ((ρ.base κ).lineSpace A (pPlaces p) ∅ Q fun i => algebraMap O κ ∘ ℓ i) = flag (fib κ L) true ∧
      ((ρ.base κ).lineSpace A (pPlaces p) (pPlaces p) Q fun i => algebraMap O κ ∘ ℓ i) ≤ flag (fib κ L) false ∧
      ∀ t (V : _ → O), (∃ u : Oˣ, ∀ a, ρ.galVec A S (S \ (D.side t).P) Q ℓ a = u * V a) →
        ∃ u : Oˣ, (algebraMap O κ u * eul (ρ.base κ) (S \ pPlaces p)) • fib κ L t = fun a => algebraMap O κ (V a) := by
  choose L _ un gv _ bc using fun t => (hL t).bundle_L (k := ResidueField O) D.p_ne_two (pt _)
  have vec (k : Type) [Field k] [Algebra O k] (t) : IsVec (fib k L t) :=
    ⟨isPlucker_pluckerVector₂ _, Function.ne_iff.2 ((un t).imp fun a u => (over_apply L t a).trans_ne (u.map _).ne_zero)⟩
  have sp (k : Type) [Field k] [Algebra A k] [Algebra O k] [IsScalarTower A O k] (t) := (bc t k).trans ((vec k t).space_eq (one_smul _ _).symm).symm
  have li (k : Type) [Field k] [Algebra A k] [Algebra O k] [IsScalarTower A O k] :=
    (hL false).map (algebraMap O k) (.id A) fun a => (IsScalarTower.algebraMap_apply A O k a).symm
  have top (k : Type) [Field k] [Algebra A k] [Algebra O k] [IsScalarTower A O k] :
      ((ρ.base k).lineSpace A (pPlaces p) ∅ Q fun i => algebraMap O k ∘ ℓ i) = flag (fib k L) true := by
    rw [flag, ← sp, ← sp, sup_comm]; exact ((li k).bundle_sup (k := k) D.p_ne_two (pt k) (hL true).bal).symm
  refine ⟨L, fun k _ _ => ⟨vec k, ?_⟩, top κ, le_inf ?_ ?_, fun t V ⟨u, e⟩ => ?_⟩
  · let _ := ((algebraMap O k).comp (algebraMap A O)).toAlgebra
    have : IsScalarTower A O k := .of_algebraMap_eq' rfl
    rw [← top, ArtinSoluble.Bundle.point_Y (li k) (pt k), ZMod.card]; rfl
  iterate 2 rw [← sp]; exact Submodule.map_mono fun _ a => ⟨a.1, fun z hz => a.2 z hz.1⟩
  classical
  obtain ⟨I, _, v, φ, hv, hφ, E⟩ := eul_eq (tame_set hS)
  obtain ⟨u', e'⟩ := (hL t).galVec_union (tame_set hS).stable hv (fun i e => e.elim (hv.mem i).2 fun e => by
    obtain ⟨z, g, e⟩ := mem_primes.1 e
    exact new z ((hS.stable.smul_mem_iff g.2).1 (Set.mem_of_eq_of_mem e (hv.mem i).1))) hφ
  rw [Set.union_diff_cancel hS.2, Set.union_comm, Set.diff_union_diff_cancel hS.2 (D.side t).P_subset] at e'
  obtain ⟨u'', e''⟩ := gv t
  refine ⟨u⁻¹ * u' * u'', funext fun a => ?_⟩
  have d : ∀ g, (1 - ρ.base κ g).det = algebraMap O κ (1 - ρ g).det := fun g => by rw [RingHom.map_det, _root_.map_sub, _root_.map_one]; rfl
  rw [← u.inv_mul_eq_iff_eq_mul.2 (e a), e', e'', Pi.smul_apply, over_apply, E]
  simp only [d, Units.val_mul, _root_.map_mul, map_prod, smul_eq_mul]; ring

variable {X : R.SliceRing p D.d} {B : D.Layer} {Q : Finset D.Probe} {y : D.Pt X} [Algebra (Iwasawa X.Λbar D.Γ) O] [Algebra (Iwasawa X.Λbar D.Γ) κ]

theorem branch_point (s : B.Sufficient y Q) (hk : ∀ a, algebraMap (Iwasawa X.Λbar D.Γ) κ a = 0 → a ∈ y.asIdeal) (η : B.Gal →* κ) (a : Adm B S) :
    (rep X η).IsBundlePoint (Iwasawa X.Λbar D.Γ) (pPlaces p) (marksK Q) (baseFieldRows κ Q) := by
  have P := s.isBundlePoint_field κ hk
  have n := near_VΓ _ hk
  obtain ⟨r, hr, H⟩ := s.spread
  obtain ⟨d, d'⟩ := H κ (Ne.isUnit (mt (hk r) hr))
  have e : (rep X η).tate (Iwasawa X.Λbar D.Γ) = (rep X η).dual := by
    rw [MatRep.tate_eq_dual]
    · rw [← map_natCast (algebraMap (Iwasawa X.Λbar D.Γ) κ), CharP.cast_eq_zero, map_zero]
    · intro g hg
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, D.eps_K g hg, map_one]
  have le (ρ : MatRep D.GK (ZMod p) κ) (w : Place p) : localInv ρ.lin w ≤ localInv (ρ.res (L := B.U.toSubgroup) B.le_K).lin w := fun _ h g e => h ⟨g, B.le_K g.2⟩ e
  exact ⟨fun w m => eq_bot_mono (le _ w) (by rw [rep_res]; exact P.reg w m),
    fun w m => eq_bot_mono (le _ w) (by rw [← MatRep.tate_res, rep_res]; exact P.reg_tate w m),
    SelmerSummand.detects s n ((rowFixed_VΓ D X).map _) (tw₀ X κ).rep.unr d (fun _ => rep_U η) (fun _ => ⟨_, rfl⟩) (fun _ _ _ h => (h.2 h.1).elim),
    baseFieldRows κ Q, fun q => by rw [inK_frobenius, (SelmerSummand.tw X η a).map_φ, diagonal_mulVec_single]; simp,
    SelmerSummand.detects s n.dual ((rowFixed_dual D X).map (algebraMap (Iwasawa X.Λbar D.Γ) κ)) (tw₀ X κ).rep.dual.unr d'
      (fun g m => by rw [e]; exact congrArg transpose (rep_U η (g := g⁻¹) (inv_mem m)))
      (fun g => by rw [e]; exact ⟨η.toHomUnits (B.toGal g⁻¹), rfl⟩) fun _ _ _ h => (h.2 h.1).elim⟩

theorem eul_ne (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)) (a : Adm B S) (b) : eul (rep X (LagrangianSigns.br κ B b)) (S \ pPlaces p) ≠ 0 := by
  obtain ⟨I, _, v, φ, hv, hφ, E⟩ := eul_eq (tame_set a.level)
  refine (E _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ z => ?_)
  have g := a.good _ (hv.mem i)
  refine ((harmless_iff le_rfl g.1 (hφ i)).1 ((harmless_bot (X := X)).2 g)).det_notMem (s := ((cond b B.ωGal 1 (B.toGal (φ i)) : ℤˣ) : ℤ))
    (by rw [sq, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]) ((map_eq_zero_iff _ inj).1 (Eq.trans ?_ z))
  rw [RingHom.map_det, RingHom.map_sub, RingHom.map_one]
  exact congrArg (det <| 1 - ·) (Matrix.ext fun _ _ => ((algebraMap (Iwasawa X.Λbar D.Γ) κ).map_mul _ _).trans (congrArg (· * _) (map_intCast (algebraMap (Iwasawa X.Λbar D.Γ) κ) _)))

theorem testPlace_notMem (a : Adm B S) (q : D.Probe) : q.w ∉ S := fun h => q.not_good (a.good _ ⟨h, q.notMem_pPlaces⟩)

abbrev comm (a : Adm B S) : CommGroup B.Gal where
  mul_comm g h := by
    have : B.toGal (B.lift g * B.lift h * (B.lift g)⁻¹ * (B.lift h)⁻¹) = 1 := B.toGal_eq_one.2 (a.anti.abelian _ (B.lift g).2 _ (B.lift h).2)
    simpa only [_root_.map_mul, map_inv, B.toGal_lift, mul_inv_eq_iff_eq_mul, one_mul] using this

theorem exists_galMat {A : Type} [CommRing A] [CA.IsCNL A] [Algebra A O] [IsLocalRing O] {ρ : MatRep D.GK (ZMod p) O} {θ} (h : IsTw A ρ (pPlaces p) θ)
    (a : Adm B S) (s : B.Splits Q) (si : SimpleFor θ Q) (t) : letI := comm a
    ∀ ρ' : MatRep D.GK (ZMod p) (MonoidAlgebra O B.Gal), (∀ k i j, ρ' k i j = .single (B.toGal k) (ρ k i j)) →
      ρ'.Lined A (D.side t) S (S \ (D.side t).P) (marksK Q) (baseFieldRows _ Q) → ∃ M : GalMat (MonoidAlgebra O B.Gal) Q,
      (∃ u : Oˣ, ∀ x, (R.Red.up B ρ).galVec A S (S \ (D.side t).P) (marksL B Q) (layerRows B Q ρ) x = u * exVec M x) ∧
      ∀ η : B.Gal →* O, ∃ u : Oˣ, ∀ x, (ρ.twist (η.toHomUnits.comp B.toGal)).galVec A S (S \ (D.side t).P) (marksK Q) (baseFieldRows O Q) x = u * val η (M.vec x) := by
  letI := comm a
  intro ρ' e l
  obtain ⟨M, hM, ev, -⟩ := l.exists_galMat
  refine ⟨M, ?_, fun η => ?_⟩
  · have h' : IsTw A ρ S θ := { h with rep := h.rep.mono a.level.2, level := a.level, notMem := testPlace_notMem a }
    obtain ⟨z, hz⟩ := (D.side t).nonempty_Pbar.mono l.bal.lower
    have T : Taut B.U ρ ρ' (S ∪ primes D.K (marksK Q)) (S \ (D.side t).P) B.toGal B.lift := ⟨B.le_K, fun _ => B.toGal_eq_one, B.toGal_lift, e,
      fun g m w => Or.imp (a.level.stable g m w) fun k => mem_primes.2 ((mem_primes.1 k).imp fun _ ⟨x, e⟩ => ⟨⟨g, m⟩ * x, by rw [← e]; exact mul_smul g x.1 _⟩),
      l.bal.stable, fun w n => a.unram w fun m => n (.inl m)⟩
    refine (h'.lined_over_layer t s si).galVec_eq_of_hasModel hz ?_
    rw [← (h.above s).primes_le.antisymm fun w m => by
      obtain ⟨i, g, rfl⟩ := mem_primes.1 m
      exact mem_primes.2 ⟨i.1, ⟨g, B.le_K g.2⟩ * B.lift i.2, mul_smul g.1 (B.lift i.2).1 _⟩]
    exact ((T.hasModel (B := M.B) (C := M.C) (h.above s) hz (by rw [rows_map]; exact Lines.hasModel l hM hz)).reindex dist)
  have := l.galVec_map (val η).toRingHom (.id A) ((val η).restrictScalars A).commutes
  rwa [rows_map, ← ev, show ρ'.map (val η).toRingHom = ρ.twist (η.toHomUnits.comp B.toGal) from MonoidHom.ext fun k => Matrix.ext fun i j =>
    show val η (ρ' k i j) = η (B.toGal k) * ρ k i j by simp [e, mul_comm]] at this

theorem simple (s : B.Sufficient y Q) (u : ∀ a ∉ y.asIdeal, IsUnit (algebraMap (Iwasawa X.Λbar D.Γ) O a)) : SimpleFor (θΓ X O) Q := fun q m j h => by
  have := u _ (simple_iff.1 (s.simple q m) j h); rwa [RingHom.map_sub, RingHom.map_one] at this

theorem rK_eq : D.K.toSubgroup.relIndex D.E.E * p = rK D := by
  rw [rK, Rep.half, ← Subgroup.relIndex_mul_index (show D.K.toSubgroup ≤ D.E.E from D.K_le_E), D.E.index_eq]; simp [mul_comm]

theorem r_eq : B.U.toSubgroup.relIndex D.E.E * p = Fintype.card B.Gal * rK D := by
  rw [← rK_eq, ← mul_assoc, ← Subgroup.relIndex_mul_relIndex B.U.toSubgroup D.K D.E.E B.le_K D.K_le_E, ← Nat.card_eq_fintype_card]; rfl

variable [IsLocalRing O] [Algebra O κ] [IsScalarTower (Iwasawa X.Λbar D.Γ) O κ] (a : Adm B S) (s : B.Sufficient y Q) (u : ∀ a ∉ y.asIdeal, IsUnit (algebraMap (Iwasawa X.Λbar D.Γ) O a))

include u in
theorem unit_up (k : Type) [CommRing k] [Algebra (Iwasawa X.Λbar D.Γ) k] [Algebra O k] [IsScalarTower (Iwasawa X.Λbar D.Γ) O k] (a) (h : a ∉ y.asIdeal) : IsUnit (algebraMap (Iwasawa X.Λbar D.Γ) k a) :=
  IsScalarTower.algebraMap_apply (Iwasawa X.Λbar D.Γ) O k a ▸ (u a h).map _

include a s u
variable (κ)

theorem katz_layer : ∃ L : Bool → Matrix _ (B.Places Q) O, Cross (Fintype.card B.Gal * rK D) L ∧ trueFlag X B Q κ true = flag (fib κ L) true ∧
    trueFlag X B Q κ false ≤ flag (fib κ L) false ∧ ∀ t (V : _ → O),
      (∃ u : Oˣ, ∀ a, (R.Red.up B ((D.VΓ X).base O)).galVec (Iwasawa X.Λbar D.Γ) S (S \ (D.side t).P) (marksL B Q) (layerRows B Q ((D.VΓ X).base O)) a = u * V a) →
      ∃ u : Oˣ, (algebraMap O κ u * eul (R.Red.up B ((D.VΓ X).base κ)) (S \ pPlaces p)) • fib κ L t = fun a => algebraMap O κ (V a) := by
  unfold trueFlag Layer.selmerBundle
  rw [← r_eq, show (D.VΓ X).base κ = ((D.VΓ X).base O).base κ from MonoidHom.ext fun _ => Matrix.ext fun _ _ => IsScalarTower.algebraMap_apply (Iwasawa X.Λbar D.Γ) O κ _]
  have := katz (fun t => (tw₀ X O).lined_over_layer t s.splits (simple s u))
    (fun k _ _ _ _ => s.isBundlePoint_tower O k fun a => not_imp_not.1 fun n => (unit_up u k a n).ne_zero) ⟨a.level.1.mono B.le_K, a.level.2⟩
    (fun z m => testPlace_notMem a z.1 ((a.level.stable.smul_mem_iff (B.lift z.2).2).1 m)) κ
  exact this

theorem katz_branch (b) : ∃ L : Bool → Matrix _ Q O, Cross (rK D) L ∧ ∀ t (V : _ → O),
    (∃ u : Oˣ, ∀ a, (rep X (LagrangianSigns.br O B b)).galVec (Iwasawa X.Λbar D.Γ) S (S \ (D.side t).P) (marksK Q) (baseFieldRows O Q) a = u * V a) →
    ∃ u : Oˣ, (algebraMap O κ u * eul (rep X (LagrangianSigns.br κ B b)) (S \ pPlaces p)) • fib κ L t = fun a => algebraMap O κ (V a) := by
  have h : IsTw (Iwasawa X.Λbar D.Γ) (rep X (LagrangianSigns.br O B b)) (pPlaces p) (θΓ X O) := (tw₀ X O).twist a.anti _ le_rfl (isLevel_pPlaces _) (by simp)
    fun g ⟨w, n, m⟩ => Units.ext (by cases b <;> simp [(D.mem_Kω.1 (D.K1_le_Kω (D.K1_unram w ⟨m, D.K_le_F g.2⟩))).2])
  obtain ⟨L, c, -, -, e⟩ := katz (fun t => h.linedK t s.splits (simple s u))
    (fun k _ _ _ _ => by rw [rep_base, rows_map]; exact branch_point s (fun a => not_imp_not.1 fun n => (unit_up u k a n).ne_zero) _ a)
    a.level (fun q => testPlace_notMem a q) κ
  rw [rep_base, show (algebraMap O κ).toMonoidHom.comp (LagrangianSigns.br O B b) = LagrangianSigns.br κ B b from MonoidHom.ext fun _ => map_intCast (algebraMap O κ) _] at e
  exact ⟨L, rK_eq (D := D) ▸ c, e⟩

theorem katz_kida (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)) {m} : letI := comm a
    Two (LagrangianSigns.br κ B) m → ∃ (L : Bool → Matrix _ (B.Places Q) O) (l : Bool → Bool → Matrix _ Q O), Cross (Fintype.card B.Gal * rK D) L ∧ (∀ b, Cross (rK D) (l b)) ∧
      trueFlag X B Q κ true = flag (fib κ L) true ∧ trueFlag X B Q κ false ≤ flag (fib κ L) false ∧
      ∀ t, ∃ (U : Oˣ) (u : Bool → Oˣ), Kid (LagrangianSigns.br κ B) m ((algebraMap O κ U * eul (R.Red.up B ((D.VΓ X).base κ)) (S \ pPlaces p)) • fib κ L t)
        fun b => (algebraMap O κ (u b) * eul (rep X (LagrangianSigns.br κ B b)) (S \ pPlaces p)) • fib κ (l b) t := by
  letI := comm a
  obtain ⟨L, cL, f1, f0, eL⟩ := katz_layer κ a s u
  choose l cl el using katz_branch κ a s u
  refine fun T => ⟨L, l, cL, cl, f1, f0, fun t => ?_⟩
  obtain ⟨M, h1, h2⟩ := exists_galMat (tw₀ X O) a s.splits (simple s u) t (rep X (MonoidAlgebra.of O B.Gal))
    (fun k i j => (rep_apply _ k i j).trans ((MonoidAlgebra.single_eq_algebraMap_mul_of _ _).trans (mul_comm _ _)).symm)
    ((SelmerSummand.tw X _ a).linedK t s.splits (simple s (unit_up u _)))
  obtain ⟨U, eL⟩ := eL t _ h1
  choose v el using fun b => el b t _ (h2 (LagrangianSigns.br O B b))
  have vm : ∀ b x, val (LagrangianSigns.br κ B b) ((M.map (MonoidAlgebra.mapRingHom B.Gal (algebraMap O κ))).vec x) = algebraMap O κ (val (LagrangianSigns.br O B b) (M.vec x)) := fun b x => by
    rw [M.vec_map]
    induction M.vec x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => simp only [_root_.map_add, a, b]
    | single g r => simp [LagrangianSigns.br]
  have := T.auxiliary_term (M.map (MonoidAlgebra.mapRingHom B.Gal (algebraMap O κ))) fun b => (Function.ne_iff.1 ((el b).symm.trans_ne
    (smul_ne_zero (mul_ne_zero ((v b).isUnit.map _).ne_zero (eul_ne inj a b)) ((cl b κ).1 t).ne))).imp fun x => (vm b x).trans_ne
  exact ⟨U, v, by simpa only [eL, el, vm, funext (exVec_map M (algebraMap O κ))] using this⟩

end ArtinSoluble.L.LagrangianBundles.Tr.KidaFormula
