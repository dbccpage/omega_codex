import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.SimpleZeros.RootNumberings
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasures
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndLemmas.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalLevel.CharacterQuotient
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Quotient
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Split
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.DualDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.OpenConditions
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
open RingHom (ker)
open Polynomial hiding C
variable {p : ℕ} [Fact p.Prime] {W R B O : Type} [CommRing W] [IsScal p W] [CommRing R] [CommRing B] [CommRing O] [IsDomain O] [IsDomain B] {D : Setting p} {n c k : ℕ} {S : D.K.Lev}
  {C : Cut n} {𝔠 : Cond D.K}

theorem det_aeval {M : Mat n O} {l : Fin (n + 1) → O} (h : M.charpoly = ∏ i, (X - .C (l i))) (P : O[X]) : (aeval M P).det = ∏ i, P.eval (l i) := by
  obtain ⟨K, _, _, j, inj⟩ := exists_closed O
  refine inj ?_
  rw [j.map_det, map_aeval_eq_aeval_map (φ := j) (by ext; simp [Matrix.algebraMap_matrix_apply, apply_ite j]),
    MC.TupleFiniteness.det_aeval (l := j ∘ l) (by simp [Matrix.charpoly_map, h, Polynomial.map_prod]) (IsAlgClosed.splits _)]
  simp

theorem separable {K : Type} [Field K] {P : R[X]} (m : P.Monic) {s : R →+* B} {f : R →+* K} (le : ker f ≤ ker s) {x : Fin k → B} (inj : Injective x)
    (e : P.map s = ∏ i, (X - .C (x i))) : (P.map f).Separable := by
  have key {K : Type} [Field K] (f : R →+* K) : (P.map f).Separable ↔ f (P.resultant P.derivative) ≠ 0 := by
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := f) (p := P.derivative))
    rw [← resultant_map_map, ← m.natDegree_map f, e, resultant_add_right_deg _ _ _ _ _ le_rfl, (m.map f).coeff_natDegree, one_pow, one_mul, ← isUnit_iff_ne_zero,
      isUnit_resultant_iff_isCoprime (m.map f), ← derivative_map]; rfl
  obtain ⟨L, _, -, j, ij⟩ := exists_closed B
  refine (key f).2 fun z => (key (j.comp s)).1 ?_ ((congrArg j (le z)).trans j.map_zero)
  simpa [← Polynomial.map_map, e, Polynomial.map_prod] using separable_prod_X_sub_C_iff.2 (ij.comp inj)

variable [IsCNL O] [PComplete p O]

theorem pair_dual {ρ : MatRep D.K.G (Fin k) O} {χ} (h : BlockStep₂.IsPair S ρ χ) : BlockStep₂.IsPair S (MC.dualRep ρ) χ⁻¹ where
  char := h.char
  rep := by
    obtain ⟨a, b, c⟩ := h.rep
    constructor <;> first | assumption | exact fun i l => (h.rep.cont l i).comp continuous_inv |
      exact fun g m => (congrArg Matrix.transpose (ρ.ker.inv_mem (h.rep.unr g m))).trans Matrix.transpose_one
  unip g := by simpa [MC.dualRep, ← Matrix.transpose_map] using Matrix.isNilpotent_transpose_iff.2 (h.unip g⁻¹)
  small g := by simpa using h.small g⁻¹
  level g e := by simp [h.level g e]
  free w m := (h.free w m).elim fun g k => ⟨g⁻¹, inv_mem k.1, by simpa [MC.dualRep] using k.2⟩

theorem reg_dual {ρ : MatRep D.K.G (Fin k) O} {χ a} (h : BlockStep₂.IsReg S ρ χ a) : BlockStep₂.IsReg S (MC.dualRep ρ) χ⁻¹ a⁻¹ :=
  ⟨by rw [map_inv, h.eps, inv_one], by simpa using h.inf, by simpa [MC.dualRep] using h.sep, by simpa [MC.dualRep] using h.ne⟩

variable {g : 𝒰 W D.K n →+* O} [lo : IsLocalHom g] (l : 𝔠.all W n S ≤ ker g)
include l

theorem isRep {ρ : MatRep D.K.G (Fin (n + 1)) O} (h : ∀ a, ρ a = g.mapMatrix ((uS W D.K n).mat a)) : ρ.IsRep O S.set ∧ ∀ a, (residue O).mapMatrix (ρ a) = 1 := by
  obtain ⟨r, e, u, c⟩ := DirectSums.exists_mat g (le_sup_left.trans l)
  obtain rfl : ρ = r := MonoidHom.ext fun a => (h a).trans (Matrix.ext (e a)).symm
  refine ⟨by constructor <;> first | exact c inferInstance lo | exact u | exact EndLemmas.p_mem g lo, fun a => ?_⟩
  have : ((uS W D.K n).x a).y.map ((residue O).comp g) = (1 : Mat n _).map ((residue O).comp g) := Matrix.ext fun i k =>
    (RingHom.sub_mem_ker_iff ((residue O).comp g)).1 ((residue_eq_zero_iff _).2 (map_nonunit g _ (Summands₂.universalSolution_coord_mem (O := W) (.x a (.y i k)))))
  rw [h]
  refine (map_toMat (uS W D.K n).t ((residue O).comp g) _).trans ?_
  rw [this, Matrix.map_one _ (map_zero _) (map_one _)]; simp

theorem exists_det : ∃ ψ : S.LevelClassGroup →* Oˣ, (∀ a, ¬ IsUnit ((ψ a).1 - 1)) ∧ ∀ a, ψ (S.toCl a) = (g.mapMatrix ((uS W D.K n).mat a)).det := by
  obtain ⟨ρ, e⟩ : ∃ ρ : MatRep D.K.G (Fin (n + 1)) O, ∀ a, ρ a = g.mapMatrix ((uS W D.K n).mat a) := ⟨InnerPoints.rep (le_sup_left.trans l), InnerPoints.rep_apply _⟩
  obtain ⟨r, one⟩ := isRep l e
  have sm (a) : (ρ a).det - 1 ∈ maximalIdeal O := by rw [← residue_eq_zero_iff, map_sub, RingHom.map_det, one]; simp
  have has : S.Has (Matrix.detMonoidHom.comp ρ).toHomUnits := S.has_of_adic _ (EndLemmas.p_mem g lo) sm (isCont_char_iff.1 (IsCont.det r.cont))
    fun w a g b => Units.ext (by simp [r.unr g ⟨w, a, b⟩])
  exact ⟨S.desc _, fun a => by rw [← S.toCl_out a, S.desc_toCl has]; exact sm _, fun a => by rw [S.desc_toCl has, ← e]; rfl⟩

theorem central (dp : S.IsDeep) {δ} (nb : Nums (ld S ((uT W D.K n).map (g.comp (data W D.K n).toRingHom))) δ) {a} (u : a ∈ S.U) : ∏ j, δ j a = 1 := by
  obtain ⟨ψ, sm, det⟩ := exists_det l
  rw [show (uT W D.K n).map (g.comp (data W D.K n).toRingHom) = ((uS W D.K n).map g).dat by rw [Sol.dat_map, ← map_data]; rfl] at nb
  have ar (v : S.primes) {a} (m : a ∈ Dec v.1) : ψ (S.art (S.loc v.1.place a)) = (InnerPoints.rep (le_sup_left.trans l) a).det := by
    rw [S.artin_loc (S.mem_primes.1 v.2) a m, det, InnerPoints.rep_apply]
  have co (a) : ((∏ j, δ j) a).1 = ∏ j, (δ j a).1 := by simp
  suffices k : ∀ (v : S.primes) x, (∏ j, δ j) (S.incl v x) = ψ (S.art (S.incl v x)) by
    rw [← MonoidHom.finsetProd_apply, ← S.prod_incl_proj a, map_prod]
    simp only [k]; simp only [← map_prod, S.prod_incl_proj, S.mem_U.1 u, map_one]
  refine fun v x => Units.ext ?_
  by_cases w : Wild v.1
  · obtain ⟨a, rfl⟩ : ∃ g : Dec v.1, cl _ _ g.1.1 = x := let ⟨g, e⟩ := toCl_surjective _ _ x; ⟨⟨⟨g, g.2.2⟩, g.2.1⟩, (cl_of_mem g.2).trans e⟩
    have := det_aeval (VersalLevel.charpoly_wild l ⟨v, w⟩ a) X
    rw [aeval_X] at this
    rw [← S.loc_place, ar v a.2, InnerPoints.rep_apply, this, co]
    exact Fintype.prod_congr _ _ fun j => (nb.wild ⟨v, w⟩ a j).trans eval_X.symm
  have ev := det_aeval (M := InnerPoints.rep (le_sup_left.trans l) (frob v.1) - 1) (.trans (by rw [InnerPoints.rep_apply, RingHom.mapMatrix_apply, Sol.mat, map_toMat]; rfl)
    ((Summands₂.Q_dat ((uS W D.K n).map g) ⟨v, w⟩).symm.trans (nb.roots ⟨v, w⟩)))
  have d := EndLemmas.TamePrimeOfLevel.deep (S := S) ⟨⟨v, w⟩, v.2⟩ dp
  have a : ((∏ j, δ j) (S.loc v.1.place (frob v.1))).1 = ψ (S.art (S.loc v.1.place (frob v.1))) := by
    rw [co, ar v (frob_mem _)]
    refine .trans (Fintype.prod_congr _ _ fun j => ?_) ((ev (X + 1)).symm.trans (congrArg _ ?_))
    · rw [eval_add, eval_X, eval_one]; exact (sub_add_cancel ..).symm
    exact (show ∀ M : Mat n O, aeval (M - 1) (X + 1 : O[X]) = M by simp) _
  have b : ((∏ j, δ j) (S.loc v.1.place (tau v.1))).1 = ψ (S.art (S.loc v.1.place (tau v.1))) := by
    rw [co, ar v (tau_mem w), show InnerPoints.rep (le_sup_left.trans l) (tau v.1) = _ from InnerPoints.rep_chart (le_sup_left.trans l) (⟨v.1, w⟩ : TamePrime D.K)]
    refine .trans (Fintype.prod_congr _ _ fun j => ?_) ((ev (1 + poly fun i => g ((uS W D.K n).η ⟨v, w⟩ i))).symm.trans ?_)
    · rw [eval_add, eval_one]; exact nb.chart ⟨v, w⟩ j
    exact congrArg _ <| (show ∀ (M : Mat n O) (η : Fin (n + 1) → O), aeval M (1 + poly η) = 1 + ∑ i, η i • M ^ i.1 by simp [poly, Algebra.smul_def]) _ _
  rw [S.loc_place] at a b
  refine EndLemmas.deep_ext d (EndLemmas.p_mem g lo) ((∏ j, δ j).comp (S.incl v).toMonoidHom) (ψ.comp (S.art.comp (S.incl v)).toMonoidHom) (fun _ => ?_) (fun _ => sm _) a b x
  rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, MonoidHom.comp_apply, co, map_prod]
  exact Finset.prod_eq_one fun _ _ => (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (nb.small _ _)

theorem isRep_sub (o : VersalLevel.Off n c k 𝔠) {ρ : MatRep D.K.G (Fin (k + 1)) O} (h : ∀ a, ρ a = (((uS W D.K n).sub c k).mat a).map g) :
    ρ.IsRep O S.set ∧ ∀ a, (residue O).mapMatrix (ρ a) = 1 := by
  have := EndLemmas.local_comp g lo (subMap W D.K n c k)
  exact isRep (o.le l) fun a => by rw [VersalLevel.sub_mat g o.1, h, RingHom.mapMatrix_apply]

theorem exists_chr (o : VersalLevel.Off n c 0 𝔠) : ∃ ψ : S.LevelClassGroup →* Oˣ, (∀ a, ¬ IsUnit ((ψ a).1 - 1)) ∧ ∀ a, ψ (S.toCl a) = g (((uS W D.K n).sub c 0).mat a 0 0) := by
  have := EndLemmas.local_comp g lo (subMap W D.K n c 0)
  exact (exists_det (o.le l)).imp fun _ h => ⟨h.1, fun a => by rw [h.2, VersalLevel.sub_mat g o.1, Matrix.det_fin_one, RingHom.mapMatrix_apply, Matrix.map_apply]⟩

omit l in
theorem charpoly_sub (P : Sol D.K n R) (s : R →+* B) (t : ∀ j, s (P.t j) = 0) (a) :
    ((P.sub C.c C.k).mat a).charpoly.map s = ∏ i : Fin (C.k + 1), (X - .C (s ((P.x a).y (sh C.c i) (sh C.c i)))) := by
  obtain ⟨L, _, -, j, ij⟩ := exists_closed B
  refine map_injective j ij ?_
  simp only [Polynomial.map_map, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  exact EisensteinContinuation₃.PlainPoints.charpoly_zero (j.comp s) (t := blockParameter₂ C.c C.k P.t) (fun j => by rw [Summands₂.blockParameter_eq (Summands₂.cut_le C)]; simp [t]) _

theorem pair [IsLocalRing B] [CharP B p] [CharP O p] (e : C.k' = 0) (z : C.edge ∈ 𝔠.zero) {s : 𝒰 W D.K n →+* B} (le : ker g ≤ ker s) (t : ∀ j, s ((uS W D.K n).t j) = 0)
    {ψ : Fin (n + 1) → S.LevelClassGroup →* Bˣ} (sm : ∀ i a, ¬ IsUnit ((ψ i a).1 - 1)) (val : ∀ i a, s (VersalLevel.dg W i a) = ψ i (S.toCl a))
    (ne : ∀ v ∈ S.primes, ∀ k ≠ sh C.c' (0 : Fin 1), ∃ a : Dec v, ψ k (S.toCl a) ≠ ψ (sh C.c' (0 : Fin 1)) (S.toCl a))
    {ρ : MatRep D.K.G (Fin (C.k + 1)) O} {χ : D.K.G →* Oˣ} (hρ : ∀ a, ρ a = (((uS W D.K n).sub C.c C.k).mat a).map g) (hχ : ∀ a, χ a = g (((uS W D.K n).sub C.c' 0).mat a 0 0)) :
    BlockStep₂.IsPair S ρ χ ∧ ∀ a, D.K.ε a = 1 → Injective (ψ · (S.toCl a)) → BlockStep₂.IsReg S ρ χ a := by
  obtain ⟨o₁, o₂⟩ := VersalLevel.off e z
  obtain ⟨r, one⟩ := isRep_sub l o₁ hρ
  obtain ⟨ξ, sξ, eξ⟩ := exists_chr l o₂
  replace eξ (a) : χ a = ξ (S.toCl a) := Units.ext (by rw [eξ, hχ])
  have ch (a) : (((uS W D.K n).sub C.c C.k).mat a).charpoly.map s = ∏ i : Fin (C.k + 1), (X - .C (s (VersalLevel.dg W (sh C.c i) a))) :=
    charpoly_sub _ s t a
  simp only [val] at ch
  have ev {a} (h : ∀ i : Fin (C.k + 1), ψ (sh C.c i) (S.toCl a) ≠ ψ (sh C.c' (0 : Fin 1)) (S.toCl a)) : (ρ a).charpoly.eval (χ a : O) ≠ 0 := by
    rw [hρ, hχ, Matrix.charpoly_map, eval_map_apply, VersalLevel.universalSolution_summand_diag]
    refine mt (@le _) (show s _ ≠ 0 from ?_)
    rw [← eval_map_apply, ch, val, eval_prod, Finset.prod_ne_zero_iff]
    exact fun i _ => by simpa [sub_eq_zero, Units.val_inj] using (h i).symm
  have tor {O : Type} [CommRing O] [IsLocalRing O] [IsDomain O] [CharP O p] {ξ : S.LevelClassGroup →* Oˣ} (sm : ∀ a, ¬ IsUnit ((ξ a).1 - 1)) {a} (h : BlockStep₂.toG S a = 1) : ξ (S.toCl a) = 1 :=
    Units.ext (Sh.WeightEigenvalues.eq_one_of_order p (((Units.coeHom O).comp ξ).isOfFinOrder (BlockStep₂.toG_eq_one_iff.1 h)) (sm _))
  refine ⟨⟨CharP.cast_eq_zero .., r, fun a => ?_, fun a => eξ a ▸ sξ _, fun a h => (eξ a).trans (tor sξ h), fun w m => ?_⟩,
    fun a ε inj => ⟨ε, fun h => VersalLevel.sh_ne (C := C) 0 (inj ((tor (sm _) h).trans (tor (sm _) h).symm)), ?_, ev fun i => inj.ne (VersalLevel.sh_ne i)⟩⟩
  · rw [← RingHom.mapMatrix_apply, map_sub, one, map_one, sub_self]; exact .zero
  · obtain ⟨a, -, h⟩ := avoid p (fun i : Fin (C.k + 1) => (ψ (sh C.c i) / ψ (sh C.c' (0 : Fin 1))).comp (S.toCl.toMonoidHom.comp (Dec (D.K.prime w)).subtype))
      (fun i a => (Ideal.Quotient.mk_eq_one_iff_sub_mem (I := maximalIdeal B) _).1 (by
        rw [MonoidHom.comp_apply, MonoidHom.div_apply, div_eq_mul_inv, ← map_inv, Units.val_mul, map_mul]
        simp only [fun i a => (Ideal.Quotient.mk_eq_one_iff_sub_mem (I := maximalIdeal B) _).2 (sm i a), mul_one]))
      (fun i => (ne _ (S.prime_mem_primes.2 m) _ (VersalLevel.sh_ne i)).imp fun _ => div_ne_one.2) (fun _ => True) (fun _ _ => id) ⟨1, trivial⟩
    obtain ⟨x, mx, ex⟩ := (D.K.prime_eq_iff (v := w) (w := (D.K.prime w).place)).1 (by simp)
    refine ⟨⟨x, mx⟩ * a.1 * ⟨x, mx⟩⁻¹, ?_, ev fun i => by simp only [map_mul S.toCl, map_inv S.toCl, mul_inv_cancel_comm]; exact div_ne_one.1 (h i)⟩
    have : a.1.1 • (D.K.prime w).place = _ := a.2
    change (x * a.1.1 * x⁻¹) • w = w
    rw [mul_smul, mul_smul, ← eq_inv_smul_iff.2 ex, this, ex]
  rw [hρ, Matrix.charpoly_map, Polynomial.map_map]
  refine separable (Matrix.charpoly_monic _) ((RingHom.ker_comp_of_injective g (IsFractionRing.injective O (FractionRing O))).trans_le le) (fun i k h => ?_) (ch a)
  have := congrArg Fin.val (inj (Units.ext h))
  simp only [Summands₂.sh_val (Summands₂.cut_le C)] at this; omega

end ArtinAllFields.EF.RankInduction₂.Purity₃.OpenConditions
