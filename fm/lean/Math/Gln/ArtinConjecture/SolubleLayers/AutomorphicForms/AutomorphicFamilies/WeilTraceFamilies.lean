import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.CentralCharacter
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.RamificationSlopes
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
noncomputable section
namespace ArtinSoluble.X.Fr.WeilTraceSum
open NumberField Filter
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)
open scoped Classical

abbrev Tr (F : Type) [Field F] [NumberField F] : Type := ∀ v : RamanujanSelberg.Pl F, (lf v).W → ℂ

def IsUnramifiedTraceAt (c : Tr ℚ) (v : RamanujanSelberg.Pl ℚ) : Prop := ∀ w, deg w = 0 → c v w = c v 1

def Good (c : Tr ℚ) : Prop := (∀ᶠ v in cofinite, IsUnramifiedTraceAt c v) ∧ ∀ v, c v 1 ≠ 0 ∧ ∀ w, deg w = 0 → c v w = c v 1 ∨ (c v w).re < (c v 1).re

theorem trace_det {n} (h : n = 1) (A : LocalCorrespondence.Mat n) : A.trace = A.det := by subst h; simp [Matrix.trace]

theorem tr_unr {x n} {V : WD x n} (u : V.Unr) (w) (d : deg w = 0) : V.tr w = V.tr 1 := congrArg Matrix.trace <|
  Matrix.ext_iff_mulVec.2 fun y => by simpa using (A12.Slope.mem_inertiaInvariants_ker_monodromy (V := V) (v := y) |>.1 (by simp [WD.inertiaInvariantsKerMonodromy, u.1, u.2])).1 w d

theorem tr_of_res {x y n} {e : LocalCorrespondence.Ext x y} {V : WD x n} {U : WD y n} (d : e.deg = 1) (r : WD.IsRes e V U) (h : U.tr = 1) : V.tr = 1 := funext fun w => by
  obtain ⟨M, M', -, -, dg, -, H⟩ := LocalCorrespondence.exAll' x y e
  obtain ⟨X, -, r⟩ := r
  rw [WD.tr, ← Matrix.trace_units_conj X, ← r (M'.θ.symm ⟨_, Subgroup.relIndex_eq_one.1 (dg.symm.trans d) (M.θ w).2⟩) w ((H _ _).2 (by simp)),
    Units.mul_inv_cancel_right]
  exact congrFun h _

theorem norm_tr {x n} [NeZero n] (V : WD x n) {w} (d : deg w = 0) : ‖V.tr w‖ ≤ n := by
  obtain ⟨L, _, _, t⟩ := WeilDeligneDictionary.inertiaThroughFiniteExtension_holds x n V
  obtain ⟨k, k0, e⟩ := (isOfFinOrder_of_finite (AlgEquiv.restrictNormalHom L w.1.1)).exists_pow_eq_one
  rw [← map_pow] at e
  have := t (w ^ k) (by simp_all [deg]) fun z m => (A12.Slope.res_apply (w ^ k) ⟨z, m⟩).symm.trans (congrArg (fun s : L ≃ₐ[x.K] L => (s ⟨z, m⟩).1) e)
  rw [WD.tr, Matrix.trace_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 (Multiset.forall_mem_map_iff.2 fun z m => ?_)).trans
    (by simpa using (V.ρ w).charpoly.card_roots'))
  have s := spectrum.pow_mem_pow _ k (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))
  rw [← map_pow, this, spectrum.one_eq] at s
  exact (Complex.norm_eq_one_of_pow_eq_one s k0.ne').le

theorem good_tr {n} (V : ∀ v : RamanujanSelberg.Pl ℚ, WD (lf v) n) (n0 : 0 < n) (u : ∀ᶠ v in cofinite, (V v).Unr) : Good fun v => (V v).tr :=
  ⟨u.mono fun _ => tr_unr, fun v => by
    have := NeZero.of_pos n0
    simp only [show (V v).tr 1 = n by simp [WD.tr], Complex.natCast_re]
    refine ⟨NeZero.ne _, fun w d => ?_⟩
    have l := Complex.re_le_norm ((V v).tr w)
    exact (l.trans (norm_tr _ d)).eq_or_lt.imp_left fun e => Complex.ext e (Complex.re_eq_norm.1 (l.antisymm ((norm_tr _ d).trans e.ge))).2.symm⟩

open IsDedekindDomain.HeightOneSpectrum in
theorem exists_rat (v : RamanujanSelberg.Pl ℚ) (k : ℤ) : ∃ x : ℚ, 0 < x ∧ v.valuation ℚ x = WithZero.exp k ∧ ∀ u ≠ v, u.valuation ℚ x = 1 := by
  obtain ⟨g, (e : _ = Ideal.span {g})⟩ := (IsPrincipalIdealRing.of_surjective _ Rat.ringOfIntegersEquiv.symm.surjective).principal v.asIdeal
  have g0 : g ≠ 0 := fun h => v.ne_bot (by simp [e, h])
  have ab : ∀ (u : RamanujanSelberg.Pl ℚ) x, u.valuation ℚ |x| = u.valuation ℚ x := fun u x => by obtain h | h := abs_choice x <;> simp [h]
  refine ⟨|algebraMap _ ℚ g| ^ (-k), zpow_pos (by simpa) _, ?_, fun u n => ?_⟩ <;> rw [map_zpow₀, ab, valuation_of_algebraMap]
  · rw [v.intValuation_singleton g0 e, ← WithZero.exp_zsmul]; simp
  · rw [intValuation_eq_one_iff.2 fun m => n (IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top (by simpa [e])).symm), one_zpow]

open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F in
theorem hecke_one (ω : AutomorphicRepresentationsGL.Hecke ℚ) {m : ℕ} (m0 : 0 < m) (pw : ∀ v z, ω.loc v z ^ m = 1) (u : ∀ v (z : (AdelicSymplecticBasics.Fv ℚ v)ˣ), Valued.v z.1 = 1 → ω.loc v z = 1) (v z) : ω.loc v z = 1 := by
  have fin := LocalCoefficients.Lift.heckeChar_eq_of_loc_eq (K := ℚ) (a := ⟨ω.χ ^ m, ω.cont.pow m, by simp [ω.triv]⟩) (b := ⟨1, continuous_const, fun _ => rfl⟩) ∅
    fun v _ z => by simpa [Hecke.loc_apply] using pw v z
  obtain ⟨x, x0, xv, xu⟩ := exists_rat v (Valued.v z.1).log
  rw [WithZero.exp_log (by simp)] at xv
  let i := principalIdele₂ ℚ (.mk0 x x0.ne')
  have val : ∀ w, Valued.v (evI w i).1 = w.valuation ℚ x := fun w => IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x
  have inf : ω.χ (i.1, 1) = 1 := by
    rw [show ((i.1, 1) : IdeleGroup₃ ℚ) = ((fun _ => .mk0 ((x : ℝ) ^ (m : ℝ)⁻¹) (by positivity), 1), 1) ^ m from Prod.ext (Prod.ext
      (funext fun w => Units.ext ((eq_ratCast (InfinitePlace.embedding_of_isReal w.2) x).trans (Real.rpow_inv_natCast_pow (Rat.cast_nonneg.2 x0.le) m0.ne').symm))
      (funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)).elim)) (one_pow _).symm, map_pow]
    exact DFunLike.congr_fun (congrArg Hecke.χ fin) _
  have e : ω.χ i = 1 := ω.triv _
  rw [← Prod.fst_mul_snd i, map_mul, inf, one_mul, LocalCoefficients.BaseChangeRankOne.fin_prod ω {v} i fun w n => u _ _ ((val w).trans (xu w (by simpa using n))), Finset.prod_singleton] at e
  rw [← u v (z / evI v i) (by rw [Units.val_div_eq_div_val, map_div₀, val, xv, div_self (by simp)]), map_div, e, div_one]

open ArtinGaloisProofs AutomorphicRepresentationsGL BaseChangeAndInduction.QuadraticCharacterInduction CharacterNormComposite F8B_cen in
theorem exists_cc {K : Type} [Field K] [NumberField K] (f : RamanujanSelberg.Form K) : ∃ ω : Hecke K, ∀ v z g, f.φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal f.n z)) = ω.loc v z * f.φ g := by
  obtain ⟨ω, h, -⟩ := A12.CentralCharacter₃.exists_hecke f
  refine ⟨ω, fun v z g => ?_⟩
  have c : ∀ z, RamanujanSelberg.blockScalarDiagonal f.n z * g = g * RamanujanSelberg.blockScalarDiagonal f.n z := fun z => by ext : 2; simp [RamanujanSelberg.blockScalarDiagonal, mul_comm]
  rw [Hecke.loc_apply, ← toIdeleModel_localIdele, ← h, c]
  exact congrArg (f.φ <| g * ·) (CyclicBaseChange.CentralCharacterForm.emb_scalarGL₂ _ _)

theorem eq_one_of_ur {a} (art : LocalCorrespondence.IsArt a) (f : RamanujanSelberg.Form ℚ) {c : Tr ℚ} (h : ∀ v w g, f.φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal f.n (a (lf v) w))) = c v w * f.φ g)
    {m : ℕ} (m0 : 0 < m) (pw : c ^ m = 1) (u : ∀ v, IsUnramifiedTraceAt c v) : c = 1 := by
  obtain ⟨ω, k⟩ := exists_cc f
  obtain ⟨g, hg⟩ : ∃ g, f.φ g ≠ 0 := Function.ne_iff.1 f.cusp.ne
  obtain rfl : c = fun v w => (ω.loc v (a (lf v) w)).1 := funext₂ fun v w => mul_right_cancel₀ hg ((h v w g).symm.trans (k v _ g))
  refine funext₂ fun v w => congrArg Units.val (hecke_one ω m0 (fun v z => ?_) (fun v z e => ?_) v _)
  · obtain ⟨w, rfl⟩ := (art (lf v)).1 z; exact Units.ext (congrFun₂ pw v w)
  replace e : ‖z.1‖ = 1 := (Valued.toNormedField.norm_le_one_iff.2 e.le).antisymm (Valued.toNormedField.one_le_norm_iff.2 e.ge)
  obtain ⟨w, rfl⟩ := (art (lf v)).1 z
  exact (Units.ext (u v w ((zpow_right_strictMono₀ (Nat.one_lt_cast.2 (A12.Slope.one_lt_q (lf v)))).injective
    (((art _).2.1 w).symm.trans (e.trans (zpow_zero _).symm))))).trans ((ω.loc v).comp (a (lf v))).map_one

variable {R : Type} [CommRing R] (D : Tr ℚ →+* R) (C : Tr ℚ → Prop) (t : Tr ℚ) (S : Set (RamanujanSelberg.Pl ℚ))

structure Sol (P : Set (RamanujanSelberg.Pl ℚ)) (A X : Multiset (Tr ℚ)) : Prop where
  cuspCondition₂ : ∀ c ∈ A, C c
  chr : ∀ χ ∈ X, C χ ∧ (∀ c, C c → C (c * χ)) ∧ ((∀ v, IsUnramifiedTraceAt χ v) → χ = 1) ∧ ∀ v ∈ P, χ v = 1
  one : 1 ∈ X
  nodup : X.Nodup
  ae : D A.sum = D (t * X.sum)
  loc : ∀ v ∉ S, A.sum v = (t * X.sum) v

def twistMultiset (A X : Multiset (Tr ℚ)) : Multiset (Tr ℚ) := X.bind fun χ => A.map (· * χ)
def unr (A : Multiset (Tr ℚ)) : Multiset (Tr ℚ) := A.filter fun c => ∀ v ∉ S, IsUnramifiedTraceAt c v

theorem sum_twistMultiset (A X) : (twistMultiset A X).sum = A.sum * X.sum := by simpa [twistMultiset, Multiset.sum_map_mul_right] using Multiset.sum_map_mul_left (s := X) (f := id) (a := A.sum)

variable {D C t S} (good : ∀ c, C c → Good c)
include good

theorem Sol.unramifiedPart_twist_eq {P Q A X} {U : Multiset (Tr ℚ)} (s : Sol D C t S P A X) (le : Q ⊆ P) (h : ∀ c ∈ U, C c ∧ ∀ v ∉ Q, IsUnramifiedTraceAt c v) : unr Q (twistMultiset U X) = U := by
  obtain ⟨Y, rfl⟩ := Multiset.exists_cons_of_mem s.one
  simp only [unr, twistMultiset, Multiset.cons_bind, mul_one, Multiset.map_id', Multiset.filter_add]
  rw [Multiset.filter_eq_self.2 fun c m => (h c m).2, add_eq_left, Multiset.filter_eq_nil]
  simp only [Multiset.mem_bind, Multiset.mem_map]
  rintro _ ⟨χ, m, c, k, rfl⟩ u
  obtain ⟨-, -, mk, sp⟩ := s.chr χ (Multiset.mem_cons_of_mem m)
  obtain rfl := mk fun v w d => (em (v ∈ Q)).elim (fun l => by simp [sp v (le l)]) fun n => by
    simpa [(h c k).2 v n w d, ((good c (h c k).1).2 v).1] using u v n w d
  exact s.nodup.notMem m

theorem core (indep : ∀ A A' : Multiset (Tr ℚ), (∀ c ∈ A + A', C c) → D A.sum = D A'.sum → A = A') (fin : S.Finite) (ut : ∀ v ∉ S, IsUnramifiedTraceAt t v)
    (ex : ∀ P : Set _, P.Finite → ∃ A X, Sol D C t S P A X) : ∃ U : Multiset (Tr ℚ), (∀ c ∈ U, C c) ∧ ∀ v ∉ S, U.sum v = t v := by
  have key : ∀ {P A X}, Sol D C t S P A X → S ⊆ P → ∃ Q : Set _, Q.Finite ∧ ∀ {P' A' X'}, Sol D C t S P' A' X' → Q ⊆ P' →
      A = twistMultiset (unr S A') X ∧ unr S A = unr S A' := fun {P A X} s le => by
    obtain ⟨Q, f, hQ⟩ := hasBasis_cofinite.eventually_iff.1 (fin.eventually_cofinite_notMem.and
      ((A.finite_toSet.eventually_all.2 fun c m => (good c (s.cuspCondition₂ c m)).1).and (X.finite_toSet.eventually_all.2 fun c m => (good c (s.chr c m).1).1)))
    refine ⟨Q, f, fun {P' A' X'} s' le' => ?_⟩
    suffices e : A = twistMultiset (unr S A') X from ⟨e, (congrArg _ e).trans (s.unramifiedPart_twist_eq good le fun c m => (Multiset.mem_filter.1 m).imp_left (s'.cuspCondition₂ c))⟩
    rw [← s'.unramifiedPart_twist_eq good le' (U := A) fun c m => ⟨s.cuspCondition₂ c m, fun v n => (hQ n).2.1 c m⟩, indep (twistMultiset A X') (twistMultiset A' X) (by
      simp only [twistMultiset, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map]
      rintro _ (⟨χ, m, c, k, rfl⟩ | ⟨χ, m, c, k, rfl⟩)
      exacts [(s'.chr χ m).2.1 c (s.cuspCondition₂ c k), (s.chr χ m).2.1 c (s'.cuspCondition₂ c k)]) (by simp only [sum_twistMultiset, map_mul, s.ae, s'.ae]; ring), unr, twistMultiset, Multiset.filter_bind]
    refine Multiset.bind_congr fun χ m => (Multiset.filter_map ..).trans (congrArg _ (Multiset.filter_congr fun c k => ?_))
    refine Iff.trans (b := ∀ v ∉ Q, IsUnramifiedTraceAt c v) (forall₄_congr fun v n w d => by simp [(hQ n).2.2 χ m w d, ((good χ (s.chr χ m).1).2 v).1])
      ⟨fun h v n => (em' _).elim (h v) fun l w d => ?_, fun h v n => h v (hQ n).1⟩
    have pos := fun c m => ((good c (s'.cuspCondition₂ c m)).2 v).2 w d
    refine (pos c k).resolve_right fun lt => (Multiset.sum_lt_sum (fun c m => (pos c m).elim (fun e => (congrArg Complex.re e).le) le_of_lt) ⟨c, k, lt⟩).ne ?_
    have : A'.sum v w = A'.sum v 1 := by
      rw [s'.loc v n]
      exact congrArg₂ (· * ·) (ut v n w d) (Multiset.sum_induction (fun c : Tr ℚ => c v w = c v 1) _ (fun _ _ => congrArg₂ (· + ·)) rfl
        fun χ m => by simp [(s'.chr χ m).2.2.2 v (le' l)])
    have := congrArg Complex.reAddGroupHom this
    simp only [Pi.multiset_sum_apply, map_multiset_sum, Multiset.map_map] at this
    exact this
  obtain ⟨A, X, s⟩ := ex S fin
  refine ⟨unr S A, fun c m => s.cuspCondition₂ c (Multiset.mem_of_mem_filter m), fun v n => ?_⟩
  obtain ⟨A', X', s'⟩ := ex _ (fin.insert v)
  obtain ⟨Q, f, h⟩ := key s le_rfl
  obtain ⟨Q', f', h'⟩ := key s' (Set.subset_insert ..)
  obtain ⟨_, _, u⟩ := ex _ (f.union f')
  have e := s'.loc v n
  rw [(h' u Set.subset_union_right).1, ← (h u Set.subset_union_left).2, sum_twistMultiset] at e
  refine funext fun w => mul_right_cancel₀ (b := X'.sum v w) ?_ (congrFun e w)
  rw [Pi.multiset_sum_apply, Multiset.map_congr rfl fun χ m => (s'.chr χ m).2.2.2 v (.inl rfl)]
  simpa using fun e : X' = 0 => Multiset.notMem_zero _ (e ▸ s'.one)

end ArtinSoluble.X.Fr.WeilTraceSum
