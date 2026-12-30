import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelFoot.Block
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelFoot.UniversalLift
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.ParallelFoot
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Lo IsLocalRing
open RingHom (ker)
open scoped Classical Matrix
variable {p n a c : ℕ} [Fact p.Prime] {O B R : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [CommRing R] [Algebra O R] {D : Setting p} {A : D.Cls}
  {S T : D.K.Lev} {𝔠 : Cond D.K} {𝔭 𝔮 : Ideal (PlainUniversalRing O D Empty n)} {𝔶 : Ideal (𝒰 O D.K n)} {X : Set (WildPrime D.K)}

variable (c) in
def SepOn (δ : ∀ v : WildPrime D.K, Dec v.1 → Fin (n + 1) → B) (𝔞 : Ideal B) : Prop := ∀ v (I J : Finset (Fin (n + 1))), (∀ i ∈ I ∪ J, (RankInduction₂.blk D c).wt v i ≠ none) →
  I.card = J.card → (∀ g, ∏ i ∈ I, δ v g i - ∏ i ∈ J, δ v g i ∈ 𝔞) → I = J

theorem sepOn_comap (f : B →ₐ[O] R) {δ : ∀ v : WildPrime D.K, Dec v.1 → Fin (n + 1) → B} {δ' : ∀ v : WildPrime D.K, Dec v.1 → Fin (n + 1) → R} (e : ∀ v g i, f (δ v g i) = δ' v g i) {𝔞 : Ideal R} :
    SepOn c δ (𝔞.comap f) ↔ SepOn c δ' 𝔞 := by simp only [SepOn, Ideal.mem_comap, map_sub, map_prod, e]

theorem Holds.copy [IsCNL B] [IsLocalHom (algebraMap O B)] (H : Holds n c O 𝔠) {P : Loc D.K n B} (s : IsLoc P) (z : (RankInduction₂.blk D c).ideal O P = ⊥)
    (mem : ∀ v g i, P.δ v g i - 1 ∈ maximalIdeal B) (sep : SepOn c P.δ ⊥) : ∃ f : _ →ₐ[O] B, conditionLocalIdeal₂ O n (wz 𝔠 .univ).diag ≤ ker f ∧ SepOn c (uQ O D Empty n).δ (ker f) := by
  obtain ⟨τ, wt, fix, tie⟩ := H.fold
  have eq {x y} (e : (RankInduction₂.blk D c).Eqn O P (x - y)) : x = y := sub_eq_zero.1 (Ideal.span_eq_bot.1 z _ e)
  let y : TriangularComponentFamily D n B := fun v g => .diagonal fun j => P.δ v g (τ j)
  have off {Z} (v g) (i k : Fin (n + 1)) (h : Across Z i k) : y v g i k = 0 := Matrix.diagonal_apply_ne _ (Fin.ne_of_val_ne (FlaggedLoci.across_ne h))
  have F : Lo.Flag (wz 𝔠 .univ).diag O B 0 y := by
    refine ⟨fun _ _ => rfl, fun _ => H.char.elim, fun v => ⟨fun g i k o => Matrix.diagonal_apply_ne _ (by rintro rfl; simp [Out] at o),
      by simp [y, ← eq (.chr v 1 _), (s.comp v).one], by simp [y, (s.chr v _).mul], fun i k => ?_, fun g i m => by simpa [y] using (s.chr v _).tors g m,
      fun g i h w m => by simpa [y] using eq (.wt v g _ h (wt v i h w) m), off v, fun g i k _ => off v g i k, fun g i k m => ?_⟩⟩
    · simp only [y, Matrix.diagonal_apply]; split
      exacts [(s.chr v _).cont, .const 0]
    · obtain ⟨⟨o, _⟩, -⟩ := H.isPar.tie v m
      simp only [y, Matrix.diagonal_apply, tie v m, (Summands₂.sh_inj (show 0 + n / 2 ≤ n by omega)).eq_iff, (Summands₂.sh_inj (show n / 2 + 1 + n / 2 ≤ n by omega)).eq_iff]
  have co : ∀ a, (flag 0 y).co a ∈ maximalIdeal B := by
    have d (v g i) : y v g i i - 1 ∈ maximalIdeal B := by simpa only [y, Matrix.diagonal_apply_eq] using mem v g (τ i)
    rintro ((_ | ⟨v, g, i⟩) | _ | ⟨v, g, ⟨i, j⟩ | _⟩)
    exacts [zero_mem _, d v g i, zero_mem _, if e : i = j then by simpa [Loc.co, ElementCoordinate.val, flag, e] using d v g j else by simp [Loc.co, ElementCoordinate.val, flag, y, e], zero_mem _]
  have loc := (Ser.isLocalHom_iff ((flag 0 y).hom O)).2 fun a => by rw [Loc.hom, Ser.ev_X co]; exact co a
  have e := Loc.map_hom (O := O) co
  generalize (flag 0 y).hom O = φ at e loc
  have l : (wz 𝔠 .univ).diag.loc O n ≤ ker φ := sup_le ((locs_le_ker_iff_isLoc φ).2 (e ▸ F.isLoc)) ((ideal_le_ker φ).2 (e ▸ F.ideal))
  have e : (uQ O D Empty n).map (φ.comp (ret O D n)) = parLoc (flag 0 y) := by rw [Lo.map_comp, map_ret, parLoc_map _ (map_zero φ), e]
  refine ⟨φ.comp (ret O D n), fun _ m => l (ret_le (isPar_wz H.isPar _).diag m),
    (sepOn_comap (φ.comp (ret O D n)) (δ' := fun v g i => par y v g i i) fun v g i => congrArg (·.δ v g i) e).2 fun v I J w card h => ?_⟩
  replace w (i m) : v ∈ DistinguishedWildPrimes D ∧ c ≤ Fin.val i ∧ i.1 < c + (2 * D.b + 1) := (Option.ne_none_iff_exists'.1 (w i m)).elim fun _ h => (blk_wt.1 h).1
  refine sep (base D v) I J (fun i m => Option.ne_none_iff_exists'.2 ⟨_, blk_wt.2 ⟨(w i m).imp_left (base_mem_VV_iff v).2, rfl⟩⟩) card (pull_onto.forall.2 fun g => ?_)
  have k (i) (m : i ∈ I ∪ J) : P.δ _ (pull v g) i = par y v (if up v.1 then g else g⁻¹) i i := by
    have := w i m
    by_cases u : up v.1 <;> simp [par, u, y, fix i (by omega) (by omega)]
  rw [Finset.prod_congr rfl fun i m => k i (Finset.mem_union_left _ m), Finset.prod_congr rfl fun i m => k i (Finset.mem_union_right _ m)]
  exact h _

theorem Holds.sep_loc (H : Holds n c O 𝔠) (b : IsBase A 𝔶) : ∃ 𝔞 : Ideal _, 𝔞.IsPrime ∧ conditionLocalIdeal₂ O n (wz 𝔠 .univ).diag ≤ 𝔞 ∧ maximalIdeal O ≤ 𝔞.comap (Algebra.ofId O _) ∧
    SepOn c (uQ O D Empty n).δ 𝔞 := by
  obtain ⟨S, 𝔰, cl⟩ : ∃ S 𝔰, Purity₃.Clear c 𝔶 S 𝔰 := by
    refine Filter.Eventually.exists (f := high A) ?_
    filter_upwards [Purity₃.seed_locus b c, high_le far_isLevel, show ∀ᶠ S in high A, S.Large from Filter.mem_inf_of_right (Filter.mem_principal_self _)] with S h l la
    exact ⟨_, (h S l.1 la le_rfl).toClear⟩
  have ge := (Purity₃.zero_condition_all_le_iff.1 (cl.zero_condition_all_le ∅)).1
  obtain ⟨B, _, _, _, π, _, rfl, dom, -⟩ := JetLifting.exists_quot (I := sols O n S) inferInstance (le_sup_left.trans ge) cl.prime.ne_top
  have := dom cl.prime; have := JetLifting.local_alg π
  obtain ⟨f, l, s⟩ := H.copy (P := (uS O D.K n).toLoc.map π) ((sols_le_ker π).1 (le_sup_left.trans ge)).toIsLoc ((ideal_le_ker π).1 (le_sup_right.trans ge))
    (fun v g i u => Summands₂.universalSolution_coord_mem (O := O) (.loc (.par (.δ v g i))) (.of_map π _ (by rw [← Summands₂.co_map]; exact u)))
    ((sepOn_comap π (δ := (uS O D.K n).δ) fun _ _ _ => rfl).1 fun v I J w e h => cl.sep v I J w ⟨e, fun g _ => h g⟩)
  exact ⟨_, RingHom.ker_isPrime f, l, fun a m => (f.commutes a).trans ((π.commutes a).symm.trans (cl.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.modp a trivial m))))), s⟩

theorem Holds.sep (H : Holds n c O 𝔠) (b : IsBase A 𝔶) (U : IsUnobstructedBasePoint 𝔭 X S) (l : conditionSolutionIdeal O 0 D.F (wz 𝔠 .univ).diag S ≤ 𝔭) :
    ∃ y, Purity₃.Btw (conditionSolutionIdeal O 0 D.F (wz 𝔠 .univ).diag S) y 𝔭 ∧ (p : PlainUniversalRing O D Empty n) ∈ y ∧ SepOn c (uP O D Empty n).δ y := by
  obtain ⟨𝔞, q, ge, m, s⟩ := H.sep_loc b
  have top := le_maximalIdeal q.ne_top
  have reg := ((smooth_diag (isPar_wz H.isPar .univ) (maximalIdeal.isMaximal _).isPrime (ge.trans top)).sup (m.trans (Ideal.comap_mono top))).regAt (by
    rw [FlaggedLoci.coef_neg (𝔠 := wz 𝔠 .univ) H.char, bot_sup_eq, ← FlaggedLoci.coef_pos (𝔠 := ({ modp := True } : Cond D.K)) trivial]; exact FlaggedLoci.reg_coef)
  obtain ⟨J, pr, ⟨g, mJ⟩, min⟩ : ∃ J : Ideal _, J.IsPrime ∧ (conditionLocalIdeal₂ O n (wz 𝔠 .univ).diag ≤ J ∧ (maximalIdeal O).map (Algebra.ofId O _) ≤ J) ∧
      ∀ 𝔞 : Ideal _, 𝔞.IsPrime → conditionLocalIdeal₂ O n (wz 𝔠 .univ).diag ≤ 𝔞 → maximalIdeal O ≤ 𝔞.comap (Algebra.ofId O _) → J ≤ 𝔞 :=
    ⟨_, reg.isPrime_sat, sup_le_iff.1 (le_sat (maximalIdeal.isMaximal _).isPrime), fun _ q a b => sat_le q (sup_le a (Ideal.map_le_iff_le_comap.2 b)) (le_maximalIdeal q.ne_top)⟩
  have r := U.rel U.smooth.prime l le_rfl
  obtain ⟨y, y1, y2, y3, rfl⟩ := r.goingDown pr g (min _ (r.prime.comap _) (r.le.trans (Ideal.comap_mono l)) fun a m => by
    rw [Ideal.mem_comap, Ideal.mem_comap, Algebra.ofId_apply, AlgHom.commutes]
    exact U.core (Ideal.mem_sup_left (Ideal.mem_sup_right (Cond.Eqn.mem (.modp a trivial m)))))
  exact ⟨y, ⟨y1, y2, y3⟩, by simpa only [Ideal.mem_comap, map_natCast] using mJ (Ideal.mem_map_of_mem _ (IsScal.p_mem (p := p))),
    (sepOn_comap (plainLocalToUniversal O D Empty n) (δ := (uQ O D Empty n).δ) fun v g i => congrArg (·.δ v g i) (map_plainLocalToUniversal (O := O))).1
      fun v I J w e h => s v I J w e fun g => min _ q ge m (h g)⟩

variable (S 𝔭) in
abbrev lift : Ideal (𝒰 O D.K n) := JetLifting.lifts S (𝔭.comap (toK O D Empty n))

theorem lift_mono (l : S ≤ T) (h : 𝔭 ≤ 𝔮) : lift T 𝔭 ≤ lift S 𝔮 := sup_le_sup (sup_le_sup_right (sols_anti l) _) (Ideal.map_mono (Ideal.comap_mono h))
theorem lifts_p (l : Lifts 𝔶 𝔭) : (p : 𝒰 O D.K n) ∈ 𝔶 ↔ (p : PlainUniversalRing O D Empty n) ∈ 𝔭 := by simpa only [Ideal.mem_comap, map_natCast] using SetLike.ext_iff.1 l (p : PlainUniversalRing O D Empty n)

theorem Holds.foot (H : Holds n c O 𝔠) (b : IsBase A 𝔶) (li : Lifts 𝔶 𝔭) (U : IsUnobstructedBasePoint 𝔭 X S) (ba : JetLifting.Based S) (V : IsUnobstructed₃ 𝔶 S) (l : 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔭) :
    ∃ 𝔣, Purity₃.Foot c 𝔶 S 𝔣 ∧ (p : 𝒰 O D.K n) ∉ 𝔣 ∧ ∀ T Z, S ≤ T → IsUnobstructedBasePoint 𝔭 X T → lift T (parallelLocus 0 𝔭 (wz 𝔠 Z) T) ≤ 𝔣 := by
  have d := diag_le (le_sup_left.trans U.core) (wz_ideal_le_of_un U l .univ)
  have pa := (isPar_wz H.isPar .univ).diag
  have Z := U.isLocus pa (le_sup_right.trans d)
  obtain ⟨N, lf⟩ := JetLifting.nice_par U ba V li pa (le_sup_right.trans d)
  obtain ⟨y, w, ch, s⟩ := H.sep b U d
  have ly : parallelLocus 0 𝔭 (wz 𝔠 .univ).diag S ≤ y := by
    obtain ⟨_, pr, ge, -, -, -, rfl⟩ := U.exists_diag pa (le_sup_right.trans d)
    exact (sat_le pr (pall_le_pall_diag.trans ge) le_rfl).trans (sat_le w.prime w.ge w.le)
  obtain ⟨q, e⟩ := ba.prime (w.prime.comap _) (JetLifting.good_par U ((U.mono pa (le_sup_right.trans d) JetLifting.par_nil JetLifting.empty_cond_ideal_le).trans ly))
  generalize parallelLocus 0 𝔭 (wz 𝔠 .univ).diag S = F at *
  have ge {𝔠' : Cond D.K} (W) (h : 𝔠'.ideal O (uP O D Empty n).toLoc ≤ 𝔠.ideal O (uP O D Empty n).toLoc) : conditionSolutionIdeal O 0 D.F (wz 𝔠' W).diag S ≤ F :=
    diag_le Z.min.1.2 ((wz_ideal_mono h (Set.subset_univ _) (Set.subset_univ _)).trans ((le_sup_right.trans pall_le_pall_diag).trans Z.min.1.2))
  replace s := (sepOn_comap _ (JetLifting.f_δ JetLifting.map_toK_eq_plain)).2 s
  rw [← e, sepOn_comap _ (JetLifting.f_δ JetLifting.map_plainToLadder)] at s
  refine ⟨lift S F, ⟨⟨N.prime, JetLifting.all_le (JetLifting.pall_le_comap_toK (ge .univ H.ge)), N.le, N.avoids⟩, lift S y,
    ⟨q, lift_mono le_rfl ly, JetLifting.lifts_le.2 ⟨JetLifting.flag_core.trans V.ge, (Ideal.comap_mono w.le).trans li.ge⟩⟩, (lifts_p e).2 ch,
    fun v I J w h => s v I J w h.1 fun g => h.2 g trivial⟩, fun m => H.char (Z.p_mem.1 ((lifts_p lf).1 m)), fun T W le U => lift_mono le ?_⟩
  have ge : conditionSolutionIdeal O 0 D.F (wz 𝔠 W).diag T ≤ F := (sup_le_sup_right (std.anti le) _).trans (ge W le_rfl)
  rw [U.locus_eq (isPar_wz H.isPar W) Z.min.1.1 ge Z.le Z.avoids]
  exact sat_le Z.min.1.1 (pall_le_pall_diag.trans ge) le_rfl

def HasUniversalFoot (B : Bases O A) (𝔜 : Chain O A) (a c : ℕ) (𝔭 : D.K.Lev → Ideal (PlainUniversalRing O D Empty n)) : Prop :=
  ∃ S₀ 𝔣, D.IsLevel A.set S₀ ∧ Purity₃.Foot c (𝔜.pt a n) S₀ 𝔣 ∧ (p : 𝒰 O D.K n) ∉ 𝔣 ∧
    ∀ᶠ S in far A, ∃ 𝔷, Nice ((RankInduction₂.blk D c).locus (𝔜.pt a n) S) (lift S (𝔭 S)) (𝔜.pt a n) ∧ Lifts (lift S (𝔭 S)) (𝔭 S) ∧ lift S (𝔭 S) ≤ 𝔷 ∧
      Purity₃.Btw ((Purity₃.zer D c (Purity₃.outside D c)).all O n S) 𝔷 𝔣 ∧ summand 𝔷 c (2 * D.b) = lift S (B.P (a + c) _ 0 S) ∧
      Nice ((RankInduction₂.blk D 0).locus (𝔜.pt (a + c) _) S) (summand 𝔷 c (2 * D.b)) (𝔜.pt (a + c) _) ∧ Lifts (summand 𝔷 c (2 * D.b)) (B.P (a + c) _ 0 S)

variable {B : Bases O A} {𝔜 : Chain O A} {b : ℕ}

theorem Holds.hasUniversalFoot_parallelLocus (H : Holds n c O 𝔠) (un : B.Under 𝔜) (l : ∀ S, 𝔠.ideal O (uP O D Empty n).toLoc ≤ parallelDiagonalIdeal O 0 (quiet D (a + n)) S) :
    HasUniversalFoot B 𝔜 a c (parallelLocus 0 (B.pt a n) 𝔠) := by
  have ok (a n) := (eventually_far_un (B.isBase a n)).and (𝔜.base a n).eventually_isUnobstructed
  obtain ⟨S₀, ⟨U, V⟩, ba, lev, -⟩ := ((ok a n).and (JetLifting.far_based.and far_isLevel)).exists
  replace l := (l _).trans U.core
  obtain ⟨𝔣, ft, ch, top⟩ := H.foot (𝔜.base a n) (un a n) U ba V l
  refine ⟨S₀, 𝔣, lev, ft, ch, ?_⟩
  have k := B.akin a n c _ H.le
  rw [← sb] at k
  filter_upwards [ok a n, ok (a + c) (2 * D.b), JetLifting.far_based, far_ge lev, H.block (B.isBase a n) l, locus_akin (base_sub H.le (B.isBase a n)) (B.isBase _ _) k]
  rintro S ⟨U, V⟩ ⟨U', V'⟩ ba le e e'
  replace e : (parallelLocus 0 (B.pt a n) (wz 𝔠 (Purity₃.outside D c)) S).comap (sb O D n c _) = B.P (a + c) (2 * D.b) 0 S := e.trans (e' _ par_blk blk_core)
  have pa := isPar_wz H.isPar (Purity₃.outside D c)
  have lz := wz_ideal_le_of_un U l (Purity₃.outside D c)
  obtain ⟨q, ge⟩ := (U.isLocus pa lz).min.1
  have g := JetLifting.good_par U (U.mono pa lz JetLifting.par_nil JetLifting.empty_cond_ideal_le)
  replace ge := JetLifting.all_le (JetLifting.pall_le_comap_toK (𝔠 := wz (RankInduction₂.blk D c) (Purity₃.outside D c)) (S := S) ((sup_le_sup_left (wz_ideal_mono H.ge H.zero le_rfl) _).trans ge))
  have s := summand_lifts ba H.le (q.comap _) g
  have sw (I : Ideal _) : (I.comap (sb O D n c (2 * D.b))).comap (toK O D Empty _) = (I.comap (toK O D Empty n)).comap (sb O D n c _) :=
    (JetLifting.f_sub JetLifting.map_toK_eq_plain H.le JetLifting.map_toK_eq_plain (sb O D n c _) (congrArg Pl.toSol (universalSolution_map_eq_sub H.le)) I).trans (by rw [sb])
  rw [← sw, e] at s
  replace s := s (JetLifting.good_par U' (U'.mono par_blk (blk_core.trans U'.core) JetLifting.par_nil JetLifting.empty_cond_ideal_le)) (JetLifting.flag_le.trans
    ((Cond.all_le_summand (𝔠 := wz (RankInduction₂.blk D c) (Purity₃.outside D c)) H.le fun j _ m => show _ ∨ _ by cases m <;> omega).trans (Ideal.comap_mono ge)))
  obtain ⟨N, lf⟩ := JetLifting.nice_par U ba V (un a n) H.isPar l
  refine ⟨lift S (parallelLocus 0 (B.pt a n) (wz 𝔠 (Purity₃.outside D c)) S),
    ⟨N.prime, (JetLifting.nice_par U ba V (un a n) par_blk (H.ge.trans l)).1.ge.trans (lift_mono le_rfl (U.mono H.isPar l par_blk H.ge)), N.le, N.avoids⟩, lf,
    lift_mono le_rfl (U.mono pa lz H.isPar (wz_ideal_mono le_rfl H.zero H.zero)), ⟨(ba.prime (q.comap _) g).1, ge, top S _ le U⟩, s, ?_⟩
  rw [s]
  exact JetLifting.nice_par U' ba V' (un _ _) par_blk (blk_core.trans U'.core)

theorem footed_P (un : B.Under 𝔜) (le : b + 2 * D.b ≤ n) : HasUniversalFoot B 𝔜 a b (B.P a n b) := (holds_blk le).hasUniversalFoot_parallelLocus un fun _ => blk_core

theorem footed_Z (un : B.Under 𝔜) (le : b + 2 * D.b ≤ n) (m : c ∈ [b, n + 1 + b]) : HasUniversalFoot B 𝔜 a c (B.Z a n b) := by
  obtain ⟨s, rfl⟩ : ∃ s, c = off n s + b := by simpa [off] using m
  exact (holds_z le s).hasUniversalFoot_parallelLocus un fun _ => z_core
end ArtinAllFields.EF.LocalAtP.ParallelFoot
