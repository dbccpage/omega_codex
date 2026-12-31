import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Origins.DiagonalLocalData
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.CoreRegularity
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.BasePoints₂
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function TripodSolutions TripodSolutions.TripodOrigins
open scoped Classical Matrix JetLifting PowerSeries
open RingHom (ker)
variable {p : ℕ} [Fact p.Prime] {O R R' B C J : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n c k : ℕ} {S : D.K.Lev} [Fintype J] {d : Exp J n}
  [CommRing R] [CommRing R'] [Algebra O R] [Algebra O R'] [CommRing B] [Algebra O B] [IsCNL B] [CommRing C] [Algebra O C] [IsCNL C] {L : Loc D.K n R} {X Y : Set (WildPrime D.K)}

theorem reg_section [IsRegularLocalRing R] [Nontrivial R'] (a : R' →+* R) (b : R →+* R') (h : LeftInverse b a) : IsRegularLocalRing R' :=
  have := FlaggedLoci.reg_retract (le_maximalIdeal (RingHom.ker_ne_top b)) (a.comp b) (fun x (z : b x = 0) => by simp [z]) fun r => by simp [h _]
  .of_ringEquiv (RingHom.quotientKerEquivOfSurjective h.surjective)

theorem exists_line (_ : IsRegularLocalRing B) (ψ : B →ₐ[O] C) {l} (m : l ∈ maximalIdeal C) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (_ : IsCNL R)
    (i : B →ₐ[O] R) (b : R →ₐ[O] C), IsRegularLocalRing R ∧ IsLocalHom i ∧ b.comp i = ψ ∧ ∃ x, b x = l := by
  obtain ⟨b, c, x⟩ := Smo.ev (n := 1) ψ.toRingHom (maximalIdeal C) (fun _ => l) fun _ => m
  exact ⟨MvPowerSeries (Fin 1) B, inferInstance, inferInstance, {}, ⟨MvPowerSeries.C, fun _ => MvPowerSeries.algebraMap_apply.symm⟩,
    ⟨b, by simp [MvPowerSeries.algebraMap_apply, c]⟩, inferInstance, ⟨fun _ u => by simpa using u.map MvPowerSeries.constantCoeff⟩, AlgHom.ext c, _, x 0⟩

theorem exists_factor (f : R →ₐ[O] R') (s : Surjective f) (g : R →ₐ[O] C) (l : ker f ≤ ker g) : ∃ ψ : R' →ₐ[O] C, ψ.comp f = g :=
  ⟨_, AlgHom.liftOfSurjective_comp f s g l⟩

variable (O X L) in
structure IsDiagonalTrivialAt : Prop where
  dg : Dg L
  modp : ∀ c : O, ¬ IsUnit c → algebraMap O R c = 0
  δ : ∀ v ∈ X, ∀ g i, L.δ v g i = 1

variable (O X L) in
def eqs : Ideal R := (FlaggedLoci.𝔡 D.K).ideal O L ⊔ FlaggedLoci.triv X L.toPar

theorem map_equationIdeal (f : R →ₐ[O] R') : (eqs O L X).map f = eqs O (L.map f) X := by
  rw [eqs, eqs, Ideal.map_sup, Cond.map_ideal, FlaggedLoci.triv, Ideal.map_span, FlaggedLoci.triv]
  congr 2; ext r; constructor
  · rintro ⟨_, ⟨v, m, g, i, rfl⟩, rfl⟩; exact ⟨v, m, g, i, by simp⟩
  · rintro ⟨v, m, g, i, rfl⟩; exact ⟨_, ⟨v, m, g, i, rfl⟩, by simp⟩

theorem equationIdeal_le_ker_iff (f : R →ₐ[O] R') (ce : ∀ v g, ((L.map f).c v g).e = 0) : eqs O L X ≤ ker f ↔ IsDiagonalTrivialAt O (L.map f) X := by
  rw [← Ideal.map_eq_bot_iff_le_ker, map_equationIdeal, eqs, sup_eq_bot_iff, ideal_diag_iff ce, FlaggedLoci.triv, Ideal.span_eq_bot]
  exact ⟨fun h => ⟨h.1.1, h.1.2 trivial, fun v m g i => sub_eq_zero.1 (h.2 _ ⟨v, m, g, i, rfl⟩)⟩,
    fun h => ⟨⟨h.dg, fun _ => h.modp⟩, fun r ⟨v, m, g, i, e⟩ => e.trans (sub_eq_zero.2 (h.δ v m g i))⟩⟩

theorem parallelDiagonalIdeal_eq : parallelDiagonalIdeal O d X S = plainSolutionIdeal O d D.F S ⊔ eqs O (uP O D J n).toLoc X := by rw [parallelDiagonalIdeal, conditionSolutionIdeal, eqs, sup_assoc, FlaggedLoci.triv]

theorem core_iff {P : Pl D J n B} {I : Ideal (PlainUniversalRing O D J n)} (h : IsSolutionKernel P I) (ok : d.Ok) : parallelDiagonalIdeal O d X S ≤ I ↔ IsPlainSolution d D.F B S P ∧ IsDiagonalTrivialAt O P.toLoc X := by
  obtain ⟨f, _, rfl, rfl⟩ := h
  rw [parallelDiagonalIdeal_eq, sup_le_iff, Std.plainSolutionIdeal_le ⟨ok, .inr rfl⟩]
  exact and_congr_right fun s => equationIdeal_le_ker_iff f s.c_e

variable (O d X) in
def parallelCoreLocalIdeal : Ideal (PlainLocalUniversalRing O D J n) := plainLocalIdeal O D d D.F ⊔ eqs O (uQ O D J n) X

theorem cloc_le_ker_iff (ok : d.Ok) (f : PlainLocalUniversalRing O D J n →ₐ[O] B) [IsLocalHom f] :
    parallelCoreLocalIdeal O d X ≤ ker f ↔ IsPlainLocalData (0 : Exp Empty n) D.F B ((uQ O D J n).map f) 0 ∧ IsDiagonalTrivialAt O ((uQ O D J n).map f) X := by
  rw [parallelCoreLocalIdeal, sup_le_iff, Std.plainLocalIdeal_le ⟨ok, .inr rfl⟩]
  exact (and_congr_right fun s => equationIdeal_le_ker_iff f s.c_e).trans (and_congr_left fun q => ⟨q.dg.isPlLoc ok isAssociativeExponents_zero, q.dg.isPlLoc isAssociativeExponents_zero ok⟩)

theorem smoothAt_cloc_parallelDiagonalIdeal {I} (sm : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.F) (plainSolutionIdeal O d D.F S) I) (l : parallelDiagonalIdeal O d X S ≤ I) :
    SmoothAt (plainLocalToUniversal O D J n) (parallelCoreLocalIdeal O d X) (parallelDiagonalIdeal O d X S) I := by
  have : (uQ O D J n).map (plainLocalToUniversal O D J n) = (uP O D J n).toLoc := by simp only [uQ, Lo.map_of, plainLocalToUniversal_X, Sum.elim_inl, Lo.of_co]
  rw [parallelDiagonalIdeal_eq, ← this, ← map_equationIdeal] at l ⊢
  exact sm.sup (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans l))

variable (O J) in
theorem exists_hom [IsLocalHom (algebraMap O B)] {L : Loc D.K n B} (m : ∀ a, L.co a ∈ maximalIdeal B) {l} (ml : l ∈ maximalIdeal B) :
    ∃ g : PlainLocalUniversalRing O D J n →ₐ[O] B, IsLocalHom g ∧ (uQ O D J n).map g = L ∧ ∀ b, g (Ser.X O (.inr b)) = l := by
  have m : ∀ i, Sum.elim L.co (fun _ : J => l) i ∈ maximalIdeal B := Sum.forall.2 ⟨m, fun _ => ml⟩
  obtain ⟨g, e⟩ := AnalyticLocalRing.ex (O := O) _ m
  exact ⟨g, (Ser.isLocalHom_iff g).2 (by simpa only [e] using m), by simp only [uQ, Lo.map_of, e, Sum.elim_inl, Lo.of_co], fun _ => e _⟩

variable (L X) in
def mask : Loc D.K n R := ⟨⟨L.w, fun v g => if base D v ∈ base D '' X then 1 else L.δ v g⟩, L.t, fun v g => if base D v ∈ base D '' X then ⟨1, 0⟩ else L.c v g⟩

theorem mask_map (f : R →ₐ[O] R') : (mask L X).map f = mask (L.map f) X := by
  ext <;> simp only [mask, Loc.map, Par.map] <;> split_ifs <;> simp [Matrix.one_apply]

theorem mask_mem {I : Ideal R} (m : ∀ a, L.co a ∈ I) (a) : (mask L X).co a ∈ I := by
  have := m a
  rcases a with (_ | _) | _ | ⟨v, g, _ | _⟩ <;> first | exact this | (simp only [mask, Loc.co, Par.co, ElementCoordinate.val]; split_ifs; exacts [by simp, this])

theorem isDiagonalTrivialAt_mask (q : IsDiagonalTrivialAt O L Y) : IsDiagonalTrivialAt O (mask L X) X :=
  ⟨⟨q.dg.w, q.dg.t, fun v g => by simp only [mask]; split_ifs; exacts [rfl, q.dg.c v g]⟩, q.modp, fun v m g i => congrFun (if_pos ⟨v, m, rfl⟩) i⟩

theorem mask_sol (ok : d.Ok) {l} (s : IsPlainLocalData d D.F R L l) : IsPlainLocalData d D.F R (mask L X) l := by
  constructor <;> intro v <;> by_cases m : base D v ∈ base D '' X <;>
    simp only [mask, show base D (base D v) ∈ base D '' X ↔ base D v ∈ base D '' X by rw [Lo.base_base], m, if_true, if_false]
  all_goals first | exact s.δ_mul v | exact s.δ_cont v | exact s.δ_tors v | exact s.c_e v | exact s.c_one v | exact s.c_mul v | exact s.c_cont v | exact s.link v
                  | simp [ok.one_mul, ok.star_one, IsCont.const]

theorem mask_eq {l} (s : IsPlainLocalData d D.F R L l) (q : IsDiagonalTrivialAt O L X) : mask L X = L := by
  have link (v g) := (s.link v (Lo.carry_spec v).1 g _ (Lo.pull_iff.1 rfl)).2
  have one : ∀ u ∈ base D '' X, ∀ h, L.δ u h = 1 := by
    rintro _ ⟨v, m, rfl⟩ h
    obtain ⟨g, e⟩ := Lo.pull_onto (v := v) (if up v.1 then h else h⁻¹)
    rw [← show L.δ v g = 1 from funext (q.δ v m g), link v, e]; split_ifs <;> simp
  have one (v g) (m : base D v ∈ base D '' X) : L.δ v g = 1 := (link v g).trans (one _ m _)
  exact Loc.ext rfl (funext₂ fun v g => ite_eq_right_iff.2 fun m => (one v g m).symm) rfl
    (funext₂ fun v g => ite_eq_right_iff.2 fun m => El.ext (by rw [q.dg.c, one v g m]; rfl) (s.c_e v g).symm)

theorem reg_of_ker (π : PlainLocalUniversalRing O D Unit n →ₐ[O] C) (sπ : Surjective π) (kπ : ker π = parallelCoreLocalIdeal O (disc n) X) : IsRegularLocalRing C := by
  have : IsLocalHom π := ⟨(IsLocalHom.of_surjective π.toRingHom sπ).1⟩
  have := JetLifting.local_alg π
  have c : IsPar ({ zero := .univ, modp := True } : Cond D.K) n := ⟨⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  obtain ⟨B, _, _, _, f, reg, _, onto, k⟩ := exists_regular
    ((Lo.smooth_diag (O := O) c (maximalIdeal.isMaximal _).isPrime (le_maximalIdeal (Lo.prime_diag c).ne_top)).regAt FlaggedLoci.reg_coef)
  replace k : ker f = parallelCoreLocalIdeal O 0 ∅ := by
    rw [k, conditionLocalIdeal₂, parallelCoreLocalIdeal, eqs, show FlaggedLoci.triv ∅ (uQ O D Empty n).toPar = ⊥ from Ideal.span_eq_bot.2 fun _ ⟨_, h, _⟩ => h.elim, sup_bot_eq]
  obtain ⟨s, q⟩ := (cloc_le_ker_iff disc_ok π).1 kπ.ge
  obtain ⟨g, lg, eg, -⟩ := exists_hom O Empty (Pl.uQ_map_co_mem_maximalIdeal π) (zero_mem _)
  obtain ⟨ψ, rfl⟩ := exists_factor f onto g (by rw [k, cloc_le_ker_iff isAssociativeExponents_zero, eg]; exact ⟨s, q.dg, q.modp, fun _ h => h.elim⟩)
  have ml := RankInduction₂.Rep.X_mem π (.inr ())
  obtain ⟨R, _, _, _, i, b, _, _, rfl, x, ex⟩ := exists_line reg ψ ml
  have := JetLifting.local_alg (i.comp f)
  obtain ⟨s', q'⟩ := (cloc_le_ker_iff (X := ∅) isAssociativeExponents_zero (i.comp f)).1 (k.ge.trans fun x (z : f x = 0) => by simp [z])
  obtain ⟨a, la, ea, xa⟩ := exists_hom O Unit (mask_mem (X := X) (Pl.uQ_map_co_mem_maximalIdeal (i.comp f))) (l := x) fun u => ml (ex ▸ u.map b)
  have e : (uQ O D Unit n).map π = (uQ O D Unit n).map (b.comp a) := by
    rw [Lo.map_comp, ea, mask_map, ← Lo.map_comp, ← AlgHom.comp_assoc, eg, mask_eq s q]
  replace e := Ser.hom_ext π (b.comp a) (Sum.forall.2 ⟨Lo.X_eq e, fun _ => by rw [AlgHom.comp_apply, xa, ex]⟩)
  obtain ⟨a, rfl⟩ := exists_factor π sπ a (by rw [kπ, cloc_le_ker_iff disc_ok, ea]; exact ⟨mask_sol isAssociativeExponents_zero s', isDiagonalTrivialAt_mask q'⟩)
  exact reg_section a.toRingHom b.toRingHom (sπ.forall.2 fun y => (AlgHom.congr_fun e y).symm)

theorem regAt_core {I} (sm : SmoothAt (plainLocalToUniversal O D Unit n) (plainLocalIdeal O D (disc n) D.F) (plainSolutionIdeal O (disc n) D.F S) I) (l : parallelDiagonalIdeal O (disc n) X S ≤ I) :
    RegAt (parallelDiagonalIdeal O (disc n) X S) I :=
  have s := smoothAt_cloc_parallelDiagonalIdeal sm l; have := s.cnl
  s.regAt' (reg_of_ker (X := X) (Ideal.Quotient.mkₐ O (parallelCoreLocalIdeal O (disc n) X)) Ideal.Quotient.mk_surjective Ideal.mk_ker)

end ArtinAllFields.EF.LocalAtP.BasePoints₂
