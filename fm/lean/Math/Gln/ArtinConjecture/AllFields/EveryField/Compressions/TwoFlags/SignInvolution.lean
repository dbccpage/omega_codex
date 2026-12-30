import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericBlock
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Jets
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.MatrixAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SubstitutionSolutions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Origins.Specialisation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
noncomputable section
namespace ArtinAllFields.EF.Rat.Two
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O B B' Λ J : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [CommRing B'] [CommRing Λ] [Algebra Λ B]
  {D : Setting p} {n b m : ℕ} {S : D.K.Lev} {v : WildPrime D.K}
open RealPair (mid)

abbrev bare (P : Pl D J n B) : Pl D Empty n B := P.push id id P.t Empty.elim P.η
theorem toChain_eq [Fintype J] (P : Pl D J n B) : P.toChain 0 = bare P := congrArg (P.push · id _ _ _) (by ext; simp [scale])
theorem bare_eq {f : PlainUniversalRingEmpty O D n →ₐ[O] B} (l : plainSolutionIdeal O 0 D.K.G S ≤ RingHom.ker f) : bare ((uP O D Empty n).map f) = (uP O D Empty n).map f := .symm <|
  Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext rfl (funext fun j => l (JetLifting.mem_plainSolutionIdeal fun _ _ _ _ s => congrFun (s.c_e v g) j)))
    (funext fun g => El.ext rfl (funext fun j => l (JetLifting.mem_plainSolutionIdeal fun _ _ _ _ s => congrArg (·.e j) (s.x g)))) rfl
    (funext fun v => El.ext rfl (funext fun j => l (JetLifting.mem_plainSolutionIdeal fun _ _ _ _ s => congrFun (s.j_e v) j))) (Subsingleton.elim ..) rfl

variable {W : B} {t : Fin (n + n + 1) → B} {P : Pl D Empty (n + n + 1) B} {𝔠 : Cond D.K}
variable (W t P) in
def sc : Pl D Empty (n + n + 1) B := P.push (toMat (mid n W)) id t Empty.elim P.η

theorem sc_apply (y i k) : toMat (mid n W) y i k = (if k.1 ≤ n ∧ n < i.1 then W else 1) * y i k := by
  rw [toMat_apply, Gal.wt, Fintype.prod_eq_single ⟨n, by omega⟩ fun j h => by simp [mid, show j.1 ≠ n from Fin.val_ne_of_ne h]]; simp only [mid, if_true]
theorem sc_in (y) {i k : Fin _} (h : ¬ (k.1 ≤ n ∧ n < i.1)) : toMat (mid n W) y i k = y i k := by rw [sc_apply, if_neg h, one_mul]
theorem sc_c (v g) : ((sc W t P).c v g).y = toMat (mid n W) (P.c v g).y := rfl
theorem map_mid (f : B →+* B') : f ∘ mid n W = mid n (f W) := by ext; simp [mid, apply_ite f]
theorem sc_map (f : B →+* B') : (sc W t P).map f = sc (f W) (f ∘ t) (P.map f) := by
  rw [sc, Pl.push_map f (f' := toMat (mid n (f W))) fun y => by rw [map_toMat, map_mid], Subsingleton.elim (f ∘ Empty.elim) Empty.elim]; rfl
theorem sc_mem {I : Ideal B} (m : ∀ a, P.co a ∈ I) (h : ∀ j, t j ∈ I) : ∀ a, (sc W t P).co a ∈ I :=
  Pl.push_mem m (fun y h i j => by rw [← toMat_one (mid n W), Matrix.sub_apply, toMat_apply, toMat_apply, ← mul_sub]; exact I.mul_mem_left _ (h i j)) h nofun
    fun v i => m (.inl (.η v i))

theorem isPl_sc (s : IsPlainSolution 0 D.K.G Λ S P) (u : P.Units 0) (e : mid n W * t = P.t) : IsPlainSolution 0 D.K.G Λ S (sc W t P) := by
  have one : toMatLin (mid n W) 1 = 1 := toMat_one _
  have mul (x y) : toMatLin (mid n W) (scaledMul 0 P.t P.l x y) = scaledMul 0 t Empty.elim (toMatLin (mid n W) x) (toMatLin (mid n W) y) := by
    simp only [dmul_zero_exp_eq_omul, ← e]; exact RealPair.toMat_mul ..
  refine s.push isAssociativeExponents_zero isAssociativeExponents_zero u (toMatLin (mid n W)) id one mul (fun g a b => (b (D.K.le a)).elim) (fun v => ?_) fun _ => id
  generalize toMatLin (mid n W) = F at one mul
  have pow (y i) : F ((scaledMul 0 P.t P.l y)^[i] 1) = (scaledMul 0 t Empty.elim (F y))^[i] 1 := by
    induction i with
    | zero => exact one
    | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', mul, ih]
  simp only [s.chart, map_add, map_sum, map_smul, pow, map_sub, one]

theorem sc_ideal (z : 𝔠.zero = ∅) : 𝔠.ideal O (sc W t P).toLoc ≤ 𝔠.ideal O P.toLoc := Ideal.span_le.2 fun r e => by
  have m {r} (e : 𝔠.Eqn O P.toLoc r) : r ∈ 𝔠.ideal O P.toLoc := Ideal.subset_span e
  induction e with
  | w => exact m .w
  | tri v g i k o => exact Ideal.mul_mem_left _ _ (m (.tri v g i k o))
  | chr v g i => rw [sc_c, sc_in _ (by omega)]; exact m (.chr v g i)
  | tors => exact zero_mem _
  | wt v g i h a I => exact m (.wt v g i h a I)
  | zero j a => exact (z.le a).elim
  | cut v g i k a => exact Ideal.mul_mem_left _ _ (m (.cut v g i k a))
  | half v g i k a c => exact Ideal.mul_mem_left _ _ (m (.half v g i k a c))
  | tie v g i k a =>
    rw [sc_c, sc_in _ (by rw [Summands₂.sh_val (by omega), Summands₂.sh_val (by omega)]; omega), sc_in _ (by rw [Summands₂.sh_val (by omega)]; omega)]; exact m (.tie v g i k a)
  | modp a c u => exact m (.modp a c u)

theorem sc_sc : sc (-1) P.t (sc (-1) t P) = bare P :=
  congrArg (P.push · id P.t Empty.elim P.η) (show toMat (mid n (-1)) ∘ toMat (mid n (-1)) = id by ext; simp only [comp_apply, sc_apply]; split <;> simp)
theorem mid_mid : mid n (-1) * (mid n (-1) * t) = t := by ext; simp only [Pi.mul_apply, mid]; split <;> simp
theorem mid_zero (z : t ⟨n, by omega⟩ = 0) : mid n W * t = t := by
  ext ⟨j, _⟩; simp only [Pi.mul_apply, mid]; split_ifs with h
  exacts [by subst h; rw [z, mul_zero], one_mul _]

variable (P) in
def sg : Pl D Empty (n + n + 1) B := sc (-1) (mid n (-1) * P.t) P
theorem signInvolution_signInvolution : sg (sg P) = bare P := (congrArg (sc (-1) · (sg P)) mid_mid).trans sc_sc
theorem signInvolution_map (f : B →+* B') : (sg P).map f = sg (P.map f) := by
  rw [sg, sc_map, show f ∘ (mid n (-1) * P.t) = f ∘ mid n (-1) * f ∘ P.t from funext fun _ => f.map_mul .., map_mid, map_neg, map_one]; rfl
theorem prod_mid : ∏ j, (mid n (-1 : B) * t) j = -∏ j, t j := by
  simp only [Pi.mul_apply, Finset.prod_mul_distrib]
  rw [Fintype.prod_eq_single (f := mid n (-1 : B)) ⟨n, by omega⟩ fun j h => if_neg (Fin.val_ne_of_ne h)]; simp [mid]

theorem sg_block_eq (h : b + 2 * D.b ≤ n + n + 1) (o : b + 2 * D.b ≤ n ∨ n < b) : (sg P).block D b = P.block D b := by
  have t : blockParameter₂ b (2 * D.b) (sg P).t = blockParameter₂ b _ P.t := funext fun j => by
    simp only [Summands₂.blockParameter_eq h]; exact (congrArg (· * P.t (Summands₂.ed h j)) (if_neg (show b + j.1 ≠ n by omega))).trans (one_mul _)
  have y (v g) : (((sg P).c v g).y.submatrix (sh b) (sh b) : Mat (2 * D.b) B) = (P.c v g).y.submatrix (sh b) (sh b) :=
    Matrix.ext fun i k => sc_in _ (by simp only [Summands₂.sh_val h]; omega)
  simp only [Loc.block, t, y]; rfl

theorem turnMat_mid_neg_one_mul (ζ) : turnMat D (if up v.1 then -ζ else ζ) (mid n (-1) * t) v = toMat (mid n (-1)) (turnMat D ζ t v) := by
  have add (y : Mat _ B) : toMat (mid n (-1)) (1 + y) = 1 + toMat (mid n (-1)) y := ((toMatLin (mid n (-1 : B))).map_add 1 y).trans (congrArg (· + toMat _ y) (toMat_one _))
  have low (ζ) : RealPair.lowerShiftMatrix ζ (mid n (-1) * t) = RealPair.lowerShiftMatrix ζ t := Matrix.ext fun i k => ite_congr rfl (fun e => congrArg _ (Finset.prod_congr rfl fun j m => by
    have := (Finset.mem_filter.1 m).2; rw [Pi.mul_apply, mid, if_neg (by omega), one_mul])) fun _ => rfl
  simp only [RealPair.turnMat_eq, low, Matrix.transpose_add, Matrix.transpose_one]
  split_ifs
  on_goal 3 => rw [toMat_one]
  all_goals
    rw [add]; congr 1; ext i k
    simp only [sc_apply, RealPair.lowerShiftMatrix, Matrix.of_apply, Matrix.transpose_apply]; split_ifs <;> first | ring1 | omega

theorem sg_plain_turn_neg (P : Sol D.K (n + n + 1) B) (ζ) (inv : ∀ v, uinv P.t (turnMat D ζ P.t v) = turnMat D (-ζ) P.t v) :
    (sg (plain P Empty.elim)).turn (-ζ) = sg (plain (P.turn D ζ) Empty.elim) := by
  have mul := RealPair.toMat_mul (mid n (-1)) (mid n (-1) * P.t)
  rw [mid_mid] at mul
  refine Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ rfl) rfl rfl (funext fun v => El.ext ?_ rfl) rfl rfl <;>
    simp only [Pl.turn, sg, sc, plain, Pl.push, RankInduction₂.Sol.turn, unipotentConj, groupLaw₂, id, inv, mul, orderMul_assoc, ← turnMat_mid_neg_one_mul, neg_neg]

variable (O D n) in
@[irreducible] def sgn : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] PlainUniversalRingEmpty O D (n + n + 1) := (sg (uP O D Empty _)).hom O
theorem map_sgn : (uP O D Empty _).map (sgn O D n) = sg (uP O D Empty _) := by
  rw [sgn]; exact Pl.map_hom (sc_mem Pl.uP_mem' fun j => Ideal.mul_mem_left _ _ (Ser.X_mem _))
theorem loc_sgn : (uP O D Empty _).toLoc.map (sgn O D n) = (sg (uP O D Empty _)).toLoc := by rw [← map_sgn]; rfl
theorem comp_sgn (f : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] B) : (uP O D Empty _).map (f.comp (sgn O D n)) = sg ((uP O D Empty _).map f) := by
  rw [TripodSolutions.FigureSolutions.map_comp, map_sgn, signInvolution_map]; rfl

theorem comp_ext_of_map_universal {σ : Type} [Fintype J] (f : Ser O σ →ₐ[O] B) (g g' : PlainUniversalRing O D J n →ₐ[O] Ser O σ) (h : (uP O D J n).map (f.comp g) = (uP O D J n).map (f.comp g')) :
    f.comp g = f.comp g' := TripodSolutions.FigureSolutions.comp_ext f h
theorem sgn_sgn {f : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] B} (l : plainSolutionIdeal O 0 D.K.G S ≤ RingHom.ker f) : (f.comp (sgn O D n)).comp (sgn O D n) = f :=
  comp_ext_of_map_universal f ((sgn O D n).comp (sgn O D n)) (.id O _) (by rw [← AlgHom.comp_assoc, comp_sgn, comp_sgn, signInvolution_signInvolution, bare_eq l, AlgHom.comp_id])

theorem plainSolutionIdeal_sgn : plainSolutionIdeal O 0 D.K.G S ≤ (plainSolutionIdeal O 0 D.K.G S).comap (sgn O D n) := by
  rw [sgn]
  refine isAssociativeExponents_zero.plainSolutionIdeal_le_cut (sc_mem Pl.uP_mem' fun j => Ideal.mul_mem_left _ _ (Ser.X_mem _)) fun B _ _ _ f _ l => ?_
  rw [signInvolution_map]
  exact isPl_sc ((RealPair.std_zero_K_G.plainSolutionIdeal_le f).1 l) (isAssociativeExponents_zero.units (Pl.uP_mem f)) mid_mid

theorem pall_le_comap_sgn (z : 𝔠.zero = ∅) : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ (conditionSolutionIdeal O 0 D.K.G 𝔠 S).comap (sgn O D n) :=
  sup_le (plainSolutionIdeal_sgn.trans (Ideal.comap_mono le_sup_left)) <| Ideal.map_le_iff_le_comap.1 <| le_sup_of_le_right <| by
    rw [Cond.map_ideal, loc_sgn]; exact sc_ideal z

theorem block_map (f : B →+* B') (P : Loc D.K n B) : (P.block D b).map f = (P.map f).block D b := by
  refine Blk.ext rfl rfl (funext₂ fun v g => ?_)
  simp only [Blk.map, Loc.block]; split <;> simp only [Matrix.transpose_map, map_toMat, Summands₂.map_blockParameter] <;> rfl

theorem onC_le_comap_sgn {V} (h : b + 2 * D.b ≤ n + n + 1) (o : b + 2 * D.b ≤ n ∨ n < b) : onC V S m _ b ≤ (onC V S m _ b).comap (sgn O D n) := by
  have e : (uP O D Empty _).toLoc.map (sgn O D n) = (sg (uP O D Empty _)).toLoc := loc_sgn
  have bl : (sgn O D n).comp (blockP O D _ b) = blockP O D _ b := (RealPair.block_comp h (fun a => Pl.uP_mem' (J := Empty) (.inl (.loc a))) e).trans (congrArg _ (sg_block_eq h o))
  rw [← Ideal.map_le_iff_le_comap, onC, Ideal.map_sup, Ideal.map_sup, Ideal.map_mapₐ, bl]
  refine sup_le_sup_right (sup_le_sup (Ideal.map_le_iff_le_comap.2 plainSolutionIdeal_sgn) (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_))) _
  generalize uP O D Empty (n + n + 1) = P at e
  have y (v g i k) : sgn O D n ((P.c v g).y i k) = toMat (mid n (-1)) (P.c v g).y i k := congrArg (fun P => (P.c v g).y i k) e
  intro r m; rw [SetLike.mem_coe, Ideal.mem_comap]
  have s := Ideal.subset_span m
  induction m with
  | tri => rw [y]; exact Ideal.mul_mem_left _ _ s
  | chr v g i => rwa [map_sub, y, sc_in _ (by omega), show sgn O D n (P.δ v g i) = P.δ v g i from congrArg (·.δ v g i) e]
  | tors v g j => rw [show sgn O D n ((P.c v g).e j) = 0 from congrArg (fun P => (P.c v g).e j) e]; exact zero_mem _

theorem X_co [Fintype J] (f : PlainUniversalRing O D J n →ₐ[O] B) (i) : f (Ser.X O i) = ((uP O D J n).map f).co i := by rw [Pl.co_map, uP, Pl.co_of]
theorem cond_le (f : PlainUniversalRingEmpty O D n →ₐ[O] B) : 𝔠.ideal O (uP O D Empty n).toLoc ≤ RingHom.ker f ↔ 𝔠.ideal O ((uP O D Empty n).map f).toLoc = ⊥ :=
  (LocalAtP.Lo.ideal_le_ker f).trans (by rw [show (uP O D Empty n).toLoc.map f = ((uP O D Empty n).map f).toLoc from rfl])

variable [IsCNL B] (z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] B) [IsLocalHom z]
theorem exists_sc (nz : 𝔠.zero = ∅) (l : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ RingHom.ker z) (e : (uP O D Empty _).map z = P) (t : P.t ⟨n, by omega⟩ = 0) (W) :
    ∃ F : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] B, (uP O D Empty _).map F = sc W P.t P ∧ conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ RingHom.ker F := by
  have := JetLifting.local_alg (p := p) z
  have m := Pl.uP_mem z
  rw [conditionSolutionIdeal, sup_le_iff, RealPair.std_zero_K_G.plainSolutionIdeal_le, cond_le, e] at l; rw [e] at m
  have mF := sc_mem (W := W) (t := P.t) m fun j => m (.inl (.loc (.t j)))
  obtain ⟨F, eF⟩ : ∃ F : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] B, (uP O D Empty _).map F = sc W P.t P := ⟨_, Pl.map_hom mF⟩
  have : IsLocalHom F := (Ser.isLocalHom_iff F).2 fun i => by rw [X_co F, eF]; exact mF i
  use F, eF
  rw [conditionSolutionIdeal, sup_le_iff, RealPair.std_zero_K_G.plainSolutionIdeal_le, cond_le, eF]
  exact ⟨isPl_sc l.1 (isAssociativeExponents_zero.units m) (mid_zero t), eq_bot_mono (sc_ideal nz) l.2⟩

open scoped TripodSolutions.TripodOrigins Polynomial PowerSeries
theorem ker_line (m : ∀ a, P.co a ∈ maximalIdeal B) {F : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] B⟦X⟧} (eF : (uP O D Empty _).map F = sc .X (P.map PowerSeries.C).t (P.map PowerSeries.C))
    (f : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] B) (W) (e : (uP O D Empty _).map f = sc W P.t P) : RingHom.ker F ≤ RingHom.ker f := fun r h => by
  have mx (a) : (P.map Polynomial.C).co a ∈ (maximalIdeal B).map Polynomial.C := by rw [Pl.co_map]; exact Ideal.mem_map_of_mem _ (m a)
  have mx := sc_mem (W := Polynomial.X) (t := (P.map Polynomial.C).t) mx fun j => mx (.inl (.loc (.t j)))
  have key {R : Type} [CommRing R] (φ : B[X] →+* R) (g : B → R) (W) (hW : φ .X = W) (hg : φ ∘ Polynomial.C = g) :
      sc W (P.map g).t (P.map g) = (sc Polynomial.X (P.map Polynomial.C).t (P.map Polynomial.C)).map φ := by rw [sc_map, hW, ← hg]; rfl
  generalize sc Polynomial.X (P.map Polynomial.C).t (P.map Polynomial.C) = Q at mx key
  rw [key Polynomial.coeToPowerSeries.ringHom PowerSeries.C _ Polynomial.coe_X (funext Polynomial.coe_C)] at eF
  have e := e.trans (key (Polynomial.evalRingHom W) id W Polynomial.eval_X (funext fun _ => Polynomial.eval_C))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : B⟦X⟧ →ₐ[O] B⟦X⟧, ∀ a, ρ a = a.rescale W :=
    ⟨⟨PowerSeries.rescale W, fun c => by ext (_ | k) <;> simp [PowerSeries.algebraMap_apply, -PowerSeries.coeff_zero_eq_constantCoeff]⟩, fun _ => rfl⟩
  refine TripodSolutions.TripodOrigins.ker_cone (ρ.comp F) f (fun i => (Q.co i).comp (.C W * .X)) (fun i k => ?_) (fun i => ?_) (fun i => ?_) ((congrArg ρ (RingHom.mem_ker.1 h)).trans (map_zero _))
  · rw [Polynomial.comp_C_mul_X_coeff]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_C_iff.1 (mx i) k)
  · rw [AlgHom.comp_apply, X_co F, eF, Pl.co_map, hρ]; ext k; simpa using mul_comm _ _
  · rw [X_co f, e, Pl.co_map]; simp

theorem exists_line [IsDomain B] (nz : 𝔠.zero = ∅) (l : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ RingHom.ker z) (t : ((uP O D Empty _).map z).t ⟨n, by omega⟩ = 0) :
    ∃ 𝔞 : Ideal (PlainUniversalRingEmpty O D (n + n + 1)), 𝔞.IsPrime ∧ conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ 𝔞 ∧ 𝔞 ≤ RingHom.ker z ∧ 𝔞 ≤ RingHom.ker (z.comp (sgn O D n)) := by
  have : IsLocalHom ((TripodSolutions.TripodOrigins.cC O B).comp z) := JetLifting.local_comp ..
  have m := Pl.uP_mem z; have e := bare_eq (le_sup_left.trans l)
  generalize eP : (uP O D Empty _).map z = P at t m e
  obtain ⟨F, eF, le⟩ := exists_sc (S := S) (P := P.map PowerSeries.C) ((TripodSolutions.TripodOrigins.cC O B).comp z) nz
    (fun _ m => by rw [RingHom.mem_ker, AlgHom.comp_apply, RingHom.mem_ker.1 (l m), map_zero]) (by rw [JetLifting.map_comp, eP]; rfl) ((congrArg PowerSeries.C t).trans (map_zero _)) .X
  refine ⟨_, RingHom.ker_isPrime F, le, ker_line m eF _ 1 ?_, ker_line m eF _ (-1) (by rw [comp_sgn, eP, sg, mid_zero t])⟩
  rw [eP, sc, show toMat (mid n (1 : B)) = id by ext; simp [sc_apply]]; exact e.symm

end ArtinAllFields.EF.Rat.Two
