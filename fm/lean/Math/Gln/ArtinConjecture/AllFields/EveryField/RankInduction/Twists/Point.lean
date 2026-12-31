import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Twists.Frame
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.EigenvectorBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Twist
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.HeckeTwists
open CategoryTheory Gal IsLocalRing Sh
variable {p n b N : ℕ} [Fact p.Prime] {W A Λ : Type} [CommRing W] [CommRing A] [CommRing Λ]

theorem exists_vec_val_of_isHomotopyEquivalence {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {j} (c : RankInduction₂.Vec Y j) {f : Y' ⟶ Y} (h : IsHomotopyEquivalence f) : ∃ c' : RankInduction₂.Vec Y' j, ∀ a b, a ≫ f = f ≫ b → c'.val a = c.val b := by
  obtain ⟨e, rfl⟩ := h
  have k {a b : Y ⟶ Y} (h : Homotopy a b) : c.val a = c.val b := by
    obtain ⟨h, e⟩ := Tot.htpy_iff.1 ⟨h⟩
    have z (x) : c.ℓ ((Y.d (j - 1) j).hom x) = 0 := LinearMap.congr_fun c.cocyc x
    simp [Vec.val, e (j - 1) j (j + 1) (by simp) rfl, c.cyc, z]
  refine ⟨⟨_, _, InductionComplexes.cyc c e.inv, InductionComplexes.cocyc c e.hom, (k e.homotopyInvHomId).trans c.one⟩, fun a b q => ?_⟩
  change c.val (e.inv ≫ a ≫ e.hom) = _
  rw [q, ← Category.assoc, k (e.homotopyInvHomId.compRightId b)]

section
variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {𝔫 : Sh.Num F} {R : ℕ → Type} [∀ j, CommRing (R j)]

def Moves {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (a : 𝔫.Ops N S R → (Y' ⟶ Y')) (b : 𝔫.Ops N S R → (Y ⟶ Y)) (t : 𝔫.Ops N S R → 𝔫.Ops N S R) (u : F.Prime → A) : Prop :=
  ∃ e : Y' ⟶ Y, IsHomotopyEquivalence e ∧ (∀ T, a T ≫ e = e ≫ b (t T)) ∧ ∀ v ∉ S.primes, ∀ k, a (𝔫.hecke N S R v k) ≫ e = e ≫ (u v ^ k • b (𝔫.hecke N S R v k))

variable (𝔫) in
theorem exists_moves [∀ j, Algebra ℤ_[p] (R j)] {f : ∀ j, S.LevelClassGroup →* (R j)ˣ} {y : Sh.Datum N (StageRingProduct R) S} (ok : y.Ok) (φ : ∀ i : StageIndex₂, R i.1 →+* R i.1)
    (tw : ∀ i : StageIndex₂, ChartTwist.IsTwist (f i.1) ((y.map (sqMap φ)).at_ i) (y.at_ i)) (sm : ∀ j c, IsNilpotent ((f j c).1 - 1)) :
    ∃ t, ∀ {V V'} {c : ℕ}, 𝔫.IsFin y (p ^ c) V → ChartTwist.Pair 𝔫 f (y.map (sqMap φ)) y V' V → (∀ i, Nonempty (Sh.ComplexBaseChangeData (φ i) (V i) (V' i))) →
      ∀ {A : Type} [CommRing A] {x x' : StageRingProduct R →+* A}, IsUnit (p : A) → FactorsThroughGerm x → x.comp (sqMap φ) = x' →
        Moves (fun T : 𝔫.Ops N S R => (𝔫.op x' ⊥ T).app ((𝔫.sharp y).obj V)) (fun T => (𝔫.op x ⊥ T).app ((𝔫.sharp y).obj V)) t
          fun v => x fun i => f i.1 (S.toCl (frob v)) := by
  have st := ok.ring
  have loc (i a) (h : ¬ IsUnit a) : ¬ IsUnit (φ i a) := (FixedFieldPlaces.nil_iff (st _) _).1 (((FixedFieldPlaces.nil_iff (st _) _).2 h).map _)
  obtain ⟨t, ht⟩ := ChartTwist.exists_twist 𝔫 (y := y.map (sqMap φ)) ⟨ok.deep, st, fun i =>
    ⟨fun k a => by have := loc i _ ((ok.small i).δ k a); rwa [map_sub, map_one] at this, fun v k => loc i _ ((ok.small i).η v k)⟩⟩ ok tw sm
  refine ⟨fun T => t (𝔫.push S φ T), ?_⟩
  rintro V V' c fin pr bc A _ x _ u ae rfl
  obtain ⟨e, iso, h, k⟩ := ht pr ae ⊥ fun _ _ => nofun
  obtain ⟨g, l, car, is⟩ := 𝔫.change_sharp φ ok ae (.inl rfl) fin fun i => (bc i).some
  have he {X Y Z : ArtinAllFields.OperatorCalculus.Cx A} {g : X ⟶ Y} (e : Y ⟶ Z) [IsIso e] : IsHomotopyEquivalence g → IsHomotopyEquivalence (g ≫ e) := fun ⟨a, q⟩ => ⟨a.trans (.ofIso (asIso e)), q ▸ rfl⟩
  refine ⟨g ≫ e, he e (is.isHomotopyEquivalence_of_isog_of_isUnit (by rw [Nat.cast_pow]; exact (u.pow _).pow _)), fun T => ((CommSq.mk (car T)).vert_comp ⟨h _⟩).w,
    fun v n j => ((CommSq.mk (car _)).vert_comp ⟨?_⟩).w⟩
  have : 𝔫.op x ⊥ (𝔫.push S φ (𝔫.hecke N S R v j)) = 𝔫.op x ⊥ (𝔫.hecke N S R v j) := patchOp_congr _ _ _ _ _ _ _ ae <| Pat.eventually_stageUltrafilter_iff.2 <| .of_forall fun l =>
    (𝔫.mem_lev S v).mono fun m q => Oper.push_hecke _ le_rfl (𝔫.isLev S m) (𝔫.isLev S m) _ (mt q.1 n) j
  beta_reduce
  rw [this]; exact k v n j
end

def stMap [IsLocalRing Λ] (φ : Λ →+* Λ) (l : IsLocalHom φ) (i : StageIndex₂) : TruncatedStageRing Λ i.1 →+* TruncatedStageRing Λ i.1 :=
  Ideal.quotientMap _ φ ((Ideal.pow_right_mono (map_nonunit φ) _).trans (Ideal.le_comap_pow φ _))

variable {D : Setting p} {S : D.K.Lev} {𝔫 : Sh.Num D.K}

theorem exists_pair_baseChange_criticalTest {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {f : ∀ j, S.LevelClassGroup →* (R j)ˣ} {y : Sh.Datum N (StageRingProduct R) S} (ok : y.Ok)
    (φ : ∀ i : StageIndex₂, R i.1 →+* R i.1) (V : An.Block D 𝔫) (z : ∀ j, ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, f j (S.toCl g) = 1) {o le}
    {j : ∀ (i : StageIndex₂) u, An.NormalClosureIntegers (V.𝒦 u) →+* R i.1} {w : StageRingProduct R} {x : ∀ i : StageIndex₂, V.ι → Fin D.N → R i.1}
    (hj : ∀ i u, (φ i).comp (j i u) = j i u) (hw : ∀ i, φ i (w i) = w i) (hx : ∀ i u k, φ i (x i u k) = x i u k) {τ}
    (e : τ = (𝔫.blkWild y ⟨V.set, o, le⟩).obj fun i => V.critTest (j i) (w i) 0 (x i)) :
    ∃ τ', ChartTwist.Pair 𝔫 f (y.map (sqMap φ)) y τ' τ ∧ ∀ i, Nonempty (Sh.ComplexBaseChangeData (φ i) (τ i) (τ' i)) := by
  have st := ok.ring
  have hp : 2 < p := (Nat.Prime.two_le Fact.out).lt_of_ne' D.K.odd
  subst e
  refine ⟨_, .blk _ _ V.set_le fun j v w ⟨u, e⟩ => ?_, fun i => ?_⟩
  · obtain rfl : (V.idx u).1.1 = v := (𝔫.existsUnique_prime fun _ => V.pl u).unique (.of_forall (V.pl_eq u)) (.of_forall fun m => ((𝔫.stagePlace_wild v m).2.2 w).trans e.symm)
    exact z j _ (V.idx u).2
  have := V.nonempty_baseChange_critical_test V.𝒱 V.k 0 (fun u k => x i u (k - 1)) (j i) hp (st _).nil (φ i) (w i)
  rw [funext (hj i), hw, funext₂ fun u k => hx i u (k - 1)] at this
  exact 𝔫.nonempty_baseChange_blkWild φ ok V.set_le (Sh.IsTest.isTower 𝔫 (V.isTest_crit V.𝒱 V.k 0 (fun j => (st j).nil) j w (fun i u k => x i u (k - 1)) hp)) i this.some

theorem exists_vec_eigen_of_homotopyEquivalence {M : Type*} [Ring M] {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {j} {a : M → (Y' ⟶ Y')} {b : M → (Y ⟶ Y)} (ha : ∃ f : M →+* End Y', ⇑f = a) (hb : ∃ f : M →+* End Y, ⇑f = b)
    {c : RankInduction₂.Vec Y j} {val : M → A} (v : ∀ T, c.val (b T) = val T) {e : Y' ⟶ Y} (he : IsHomotopyEquivalence e) {t : M → M} (h : ∀ T, a T ≫ e = e ≫ b (t T)) :
    (∀ H (u : A), a H ≫ e = e ≫ (u • b H) → ∀ T, val (t (T * H)) = u * val (t T * H) ∧ val (t (H * T)) = u * val (H * t T)) ∧
      ∃ c' : RankInduction₂.Vec Y' j, ∀ T, c'.val (a T) = val (t T) := by
  obtain ⟨c', k⟩ := exists_vec_val_of_isHomotopyEquivalence c he
  replace ha (T H : M) : a (T * H) = a H ≫ a T := by obtain ⟨f, rfl⟩ := ha; exact f.map_mul T H
  replace hb (T H : M) : b (T * H) = b H ≫ b T := by obtain ⟨f, rfl⟩ := hb; exact f.map_mul T H
  have {T T'} {u : A} (q : a T ≫ e = e ≫ (u • b T')) : val (t T) = u * val T' := by rw [← v, ← v, ← k _ _ (h T), k _ _ q]; simp [Vec.val]
  refine ⟨fun H u q T => ⟨this ?_, this ?_⟩, c', fun T => (k _ _ (h T)).trans (v _)⟩
  · simp [ha, hb, h T, reassoc_of% q]
  · simp [ha, hb, q, reassoc_of% h T]

variable [IsScal p W] {𝔣 : RankInduction₂.Frame W n S} {g g' : 𝕋 (OO W) D.K n →+* A}

theorem Moves.has {τ : 𝔣.Tower 𝔫} {t u val} (m : Moves (𝔣.op τ g') (𝔣.op τ g) t u) (r : ∀ v i, g' ((uT _ _ n).rev v i) = u v.1 ^ i * g ((uT _ _ n).rev v i))
    (h : 𝔣.Has τ g val) : 𝔣.Has τ g' (val ∘ t) := by
  obtain ⟨e, he, a, b⟩ := m
  obtain ⟨ei, c, v⟩ := h
  obtain ⟨k, ex⟩ := exists_vec_eigen_of_homotopyEquivalence (𝔣.exists_opHom τ g') (𝔣.exists_opHom τ g) v he a
  refine ⟨fun v nv i T => ?_, ex⟩
  have := k _ _ (b v nv i) T
  rwa [(ei v nv i _).1, (ei v nv i _).2, ← mul_assoc, ← r] at this

variable [Algebra ℤ_[p] W] {f : S.LevelClassGroup →* ℤ_[p]ˣ}

variable (f 𝔣) in
def stChr (j : ℕ) : S.LevelClassGroup →* (TruncatedStageRing 𝔣.Λ j)ˣ := (Units.map (algebraMap 𝔣.Λ _).toMonoidHom).comp ((Units.map (algebraMap ℤ_[p] 𝔣.Λ).toMonoidHom).comp f)

variable (𝔣) in
theorem twist_frame_datum_valid (dp : S.IsDeep) : 𝔣.y.st.Ok := 𝔣.small.ok dp fun u => IsScal.p_mem (O := W) (by simpa only [map_natCast] using u.map MvPowerSeries.constantCoeff)

namespace Res
variable {φ : 𝔣.Λ →ₐ[W] 𝔣.Λ} (h : Res f 𝔣 φ)

def st : ∀ i : StageIndex₂, TruncatedStageRing 𝔣.Λ i.1 →+* TruncatedStageRing 𝔣.Λ i.1 := stMap φ.toRingHom ⟨h.loc.1⟩
theorem fix (i) {a} (e : φ a = a) : h.st i (algebraMap 𝔣.Λ _ a) = algebraMap 𝔣.Λ _ a := congrArg (algebraMap 𝔣.Λ (TruncatedStageRing 𝔣.Λ i.1)) e

theorem isTwist (i : StageIndex₂) : ChartTwist.IsTwist (stChr 𝔣 f i.1) ((𝔣.y.st.map (sqMap h.st)).at_ i) (𝔣.y.st.at_ i) :=
  have : ChartTwist.IsTwist ((Units.map (algebraMap ℤ_[p] 𝔣.Λ).toMonoidHom).comp f) (𝔣.y.map φ.toRingHom) 𝔣.y := ⟨fun k v w g m => Units.ext (h.δ ⟨v, w⟩ ⟨g, m⟩ k), h.η, h.s⟩
  this.map (algebraMap 𝔣.Λ (TruncatedStageRing 𝔣.Λ i.1))

theorem point (l : rel₀ (OO W) n S ≤ RingHom.ker g) : (g.comp 𝔣.x).comp (sqMap h.st) = (g.comp (aut n (f ∘ S.toCl) (sc W)).toRingHom).comp 𝔣.x :=
  RingHom.ext <| (Sh.red_surjective _).forall.2 fun a => by
    have e : sqMap h.st (Sh.red _ a) = Sh.red _ (φ ∘ a) := rfl
    simp only [RingHom.comp_apply, e, Frame.x, lim_red]
    exact (RingHom.sub_mem_ker_iff g).1 (l (h.ι a))

variable (𝔫) in
theorem has (dp : S.IsDeep) : ∃ t, ∀ {V V'} {c : ℕ}, 𝔫.IsFin 𝔣.y.st (p ^ c) V → ChartTwist.Pair 𝔫 (stChr 𝔣 f) (𝔣.y.st.map (sqMap h.st)) 𝔣.y.st V' V →
    (∀ i, Nonempty (Sh.ComplexBaseChangeData (h.st i) (V i) (V' i))) → ∀ {A : Type} [CommRing A] {g : 𝕋 (OO W) D.K n →+* A} {val}, 𝔣.Has V g val → IsUnit (p : A) →
      rel₀ (OO W) n S ≤ RingHom.ker g → 𝔣.Has V (g.comp (aut n (f ∘ S.toCl) (sc W)).toRingHom) (val ∘ t) := by
  obtain ⟨t, ht⟩ := exists_moves 𝔫 (twist_frame_datum_valid 𝔣 dp) h.st h.isTwist fun j c => by
    have := map_dvd ((algebraMap 𝔣.Λ (TruncatedStageRing 𝔣.Λ j)).comp (algebraMap ℤ_[p] _)) (h.adm.small c)
    rw [map_natCast, map_sub, map_one] at this
    exact (nilradical _).mem_of_dvd this ((twist_frame_datum_valid 𝔣 dp).ring j).nil
  refine ⟨t, fun {V V' c} fin pr bc A _ g val has u l => ?_⟩
  have ae : FactorsThroughGerm 𝔣.x := (factorsThroughGerm_of_isLim (isLim_lim 𝔣.Λ)).comp 𝔣.ι
  refine Moves.has (ht fin pr bc u (ae.comp g) (h.point l)) (fun v i => ?_) has
  have e : 𝔣.x (fun i => stChr 𝔣 f i.1 (S.toCl (frob v.1))) = _ :=
    (congrArg 𝔣.ι (lim_red 𝔣.Λ fun _ => algebraMap ℤ_[p] _ (f (S.toCl (frob v.1))))).trans (kap_sc 𝔣 _)
  rw [RingHom.comp_apply, RingHom.comp_apply, e, ← g.map_pow, ← g.map_mul, ← h.adm.rev]; rfl
end Res

variable (𝔱 : ComplexChoices W D) (z : ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, f (S.toCl g) = 1)
include z

theorem Res.roots {φ} (h : Res f (𝔱.fr n S) φ) (i u k) : h.st i (𝔱.roots n b S i u k) = 𝔱.roots n b S i u k := by
  have {B : Type} [CommRing B] (φ : B →+* B) (q k : ℕ) (e : ℤ) {x y : Bˣ} (a : φ x = x) (b : φ y = y) : φ (q ^ k * ((x ^ e)⁻¹ * y).1) = q ^ k * ((x ^ e)⁻¹ * y).1 := by
    have : Units.map φ.toMonoidHom (x ^ e)⁻¹ = (x ^ e)⁻¹ := by rw [map_inv, map_zpow, show Units.map φ.toMonoidHom x = x from Units.ext a]
    rw [Units.val_mul, map_mul, map_mul, b, map_pow, map_natCast, show φ (x ^ e)⁻¹.val = _ from congrArg Units.val this]
  have e := h.δ (𝔱.V.idx u).1 ⟨_, frob_mem _⟩ (sh b k)
  rw [z _ (𝔱.V.idx u).2 _ (frob_mem _), Units.val_one, map_one, one_mul] at e
  exact this _ _ _ _ (h.fix i e) (h.fix i ((φ.restrictScalars ℤ_[p]).commutes _))

theorem Adm.ker (h : Adm f) : RankInduction₂.rel₀ (OO W) n S ⊔ relWt _ n (blk D b) ≤ (RankInduction₂.rel₀ (OO W) n S ⊔ relWt _ n (blk D b)).comap (aut n (f ∘ S.toCl) (sc W)) :=
  sup_le (fun _ m => Ideal.mem_sup_left (h.rel₀ _ m)) <| Ideal.span_le.2 <| by
    rintro _ ⟨v, x, i, k, w, m, rfl⟩
    refine Ideal.mem_sup_right (Ideal.subset_span ⟨v, x, i, k, w, m, ?_⟩)
    rw [map_sub, h.δ, z v (FlaggedLoci.blk_wt.1 w).1.1 _ x.2, epow, AlgHom.commutes, Units.val_one, map_one, map_one, one_mul]

theorem Adm.isPt (a : Adm f) (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n) [IsLocalRing A] (u : IsUnit (p : A)) (P : 𝔱.IsPt n b S g) :
    𝔱.IsPt n b S (g.comp (aut n (f ∘ S.toCl) (sc W)).toRingHom) := by
  obtain ⟨φ, h⟩ := a.exists_res (𝔱.fr n S)
  obtain ⟨t, ht⟩ := h.has 𝔱.𝔫 dp
  obtain ⟨val, c, o⟩ := P.has
  have ok := twist_frame_datum_valid (𝔱.fr n S) dp
  have st := ok.ring
  obtain ⟨_, fo⟩ := 𝔱.isFin dp hb _ (.head _)
  obtain ⟨_, fc⟩ := 𝔱.isFin dp hb _ (.tail _ (.head _))
  have le : b + D.N ≤ n + 1 := Nat.succ_le_succ hb
  obtain ⟨τ, pr, bc⟩ := exists_pair_baseChange_criticalTest (f := stChr _ f) (τ := 𝔱.crit n b S) (o := fun _ => b) (le := fun _ => le) (j := fun _ u => (algebraMap W _).comp (𝔱.j u)) ok h.st 𝔱.V
    (fun j v m x d => by simp only [stChr, MonoidHom.comp_apply, z v m x d, map_one])
    (fun i u => RingHom.ext fun x => h.fix i (φ.commutes _)) (fun i => h.fix i h.w) (h.roots (b := b) 𝔱 z) (by rw [ComplexChoices.crit, ComplexChoices.onBlock, dif_pos le])
  have l := le_sup_left.trans P.ker
  exact ⟨P.art, fun r m => P.ker (a.ker z m), val ∘ t, ht fc pr bc c u l,
    ht fo .ord (𝔱.𝔫.nonempty_baseChange_ordWild h.st ok) o (by simpa only [map_natCast] using u.map (residue A)) fun r m => (congrArg (residue A) (l m)).trans (map_zero _)⟩

theorem Adm.family (a : Adm f) (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n) {J : Ideal (𝕋 (OO W) D.K n)} (hp : (p : 𝕋 (OO W) D.K n) ∉ J)
    (e : J.comap (aut n (f ∘ S.toCl) (sc W)).toRingHom = J) (m r) (h : r ∈ 𝔱.family n b S J m) : aut n (f ∘ S.toCl) (sc W) r ∈ 𝔱.family n b S J m := by
  simp only [ComplexChoices.family, Ideal.mem_iInf] at h ⊢
  rintro R _ l g P no rfl w
  refine h R _ l _ (a.isPt 𝔱 z dp hb (by simpa only [Ideal.mem_comap, map_natCast, notMem_maximalIdeal] using hp) P) ?_ e ((congrArg (g · ^ m) (a.w _)).trans w)
  rwa [← RingHom.map_range, (aut n (f ∘ S.toCl) (sc W)).toRingHom.range_eq_top_of_surjective (aut_surj _ fun _ => a.small _), ← RingHom.range_eq_map]

end ArtinAllFields.EF.RankInduction₂.HeckeTwists
