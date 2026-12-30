import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.Stalk
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.Values
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Words
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.Supports
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PerfectComplexOperators
open CategoryTheory _root_.ArtinAllFields.Cx IsLocalRing
attribute [local irreducible] patchingFunctor
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S T : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {W C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [∀ j, Algebra W (R j)]
  [CommRing C] {y : Datum (N + 1) (StageRingProduct R) S} {x : StageRingProduct R →+* A} {𝒜 : ℕ → Set (Pos D.K)} (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m))

theorem isSupp_supp₂ (𝒮 : Set (S.Fam N)) (m) : D.X.IsSupp (D.lev S m) (D.supp 𝒮 m) := fun _ ⟨J, m, I₀, e, s⟩ _ s' => ⟨J, m, I₀, e, EndAndLeviPositions.spec_trans s s'⟩

variable (S) in
theorem isSupp_lev_top (m) : D.X.IsSupp (D.lev S m) ((⊤ : ℕ → Set (Pos D.K)) m) := fun _ h _ _ => h

variable (x y) in
def act : D.Ops (N + 1) S R →* End (D.patchedFlagComplex x 𝒜 y) where
  toFun T := D.patchedOperatorEnd x _ T y
  map_one' := .trans (congrArg (patchingFunctor x).map (funext fun i => by exact dif_pos (su i.2))) ((patchingFunctor x).map_id _)
  map_mul' T U := .trans (congrArg (patchingFunctor x).map (funext fun i => by simp only [Pi.comp_apply, Oper.on, dif_pos (su i.2)]; rfl)) ((patchingFunctor x).map_comp _ _)

theorem act_apply (Z) : act D y x su Z = D.patchedOperatorEnd x 𝒜 Z y := by simp only [act, MonoidHom.coe_mk, OneHom.coe_mk]

theorem act_eq (Z) : act D y x su Z = (patchingFunctor x).map fun i : StageIndex₂ => (Z i).on (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) (𝒜 i.2) := by
  rw [act_apply, Num.patchedOperatorEnd]

theorem act_heq (Z) : act D y x su Z ≍ (patchingFunctor x).map (X := fun i : StageIndex₂ => functionChainComplex D.X (D.lev S i.2) (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) (𝒜 i.2))
    fun i : StageIndex₂ => (Z i).on (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) (𝒜 i.2) := heq_of_eq (act_eq D su Z)

theorem act_res : Carries (D.ordinaryRestriction x y ⊤ 𝒜) (fun Z => act D y x (isSupp_lev_top D S) Z) fun Z => act D y x su Z := by
  simp only [act_apply]
  exact D.carries_ores_operator (x := x) (y := y) (𝒜 := ⊤) (𝒜' := 𝒜) le_top fun m => ⟨isSupp_lev_top D S m, su m⟩

theorem eqv_point (φ : A →+* C) : Eqv (fun Z => (ArtinAllFields.OperatorCalculus.tens φ).cx.map (D.patchedOperatorEnd x 𝒜 Z y)) fun Z => D.patchedOperatorEnd (φ.comp x) 𝒜 Z y := by
  have {V} (U : D.Ops (N + 1) S R → (V ⟶ V)) : Eqv (fun Z => (ArtinAllFields.OperatorCalculus.tens φ).cx.map ((patchingFunctor x).map (U Z))) fun Z => (patchingFunctor (φ.comp x)).map (U Z) :=
    eqv_nat (nonempty_patF_comp_tens_iso x φ).some U
  unfold Num.patchedOperatorEnd Num.patchedFlagComplex
  exact this _

theorem exists_mul {ι : Type} [Finite ι] {φ : A →+* C} {a : ι → A} (h : ∀ i, IsUnit (φ (a i))) : ∃ t, IsUnit (φ t) ∧ ∀ i, a i ∣ t :=
  have := Fintype.ofFinite ι
  ⟨∏ i, a i, by rwa [map_prod, IsUnit.prod_univ_iff], fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩

theorem under_chr {δ : ArtinAllFields.Pt (OO W) (S.Tor (N + 1)) A} (un : y.Under x δ) (a) : (δ.chr a : A) = ∏ k, x (y.δ k (a k)) := by
  obtain ⟨φ, h, e⟩ := un
  conv_lhs => rw [← Finset.univ_prod_mulSingle a, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have := e fun i => (Pat.StageRing.of W (S.emb k (a k) : Pat.Qt (S.Tor (N + 1)) i.1)).val
  rw [Pat.lim_of tendsto_const_nhds] at this
  exact this.trans (congrArg x (funext fun i => h i k _))

variable [IsLocalRing A] [IsNoetherianRing A] (lm : Pat.IsLim StageUltrafilter₃ x)
include lm

unseal patchingFunctor in
theorem patF_map_congr_of_eventually_eq {V : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {a b : V ⟶ V} (e : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, a i = b i) : (patchingFunctor x).map a = (patchingFunctor x).map b := 
  HomologicalComplex.hom_ext (Pat.patchedMap x a) (Pat.patchedMap x b) fun n => ModuleCat.hom_ext <| LinearMap.ext <| (Pat.Ex.toPatched₂_surjective lm V n).forall.2 fun m => by
    rw [Pat.Ex.map_toPatched₂, Pat.Ex.map_toPatched₂]; exact Pat.Ex.congr_vec (h := lm) (π := Pat.Ex.toPatched₂ x V n) (e.mono fun i h => by rw [h])

unseal patchingFunctor in
theorem dense_lin {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (Z : ∀ i : StageIndex₂, ((Af D.K)ˣ → R i.1) → (Y i ⟶ Y i)) (lin : ∀ i : StageIndex₂, Pat.ClsLin (D.lev T i.2) (Z i))
    {ι : Type} [Fintype ι] {l : T.LevelClassGroup → A} {la} (h : D.Approx x l la) {l' : ι → T.LevelClassGroup → A} {la' : ι → _} (k : ∀ t, D.Approx x (l' t) (la' t)) (c : ι → A)
    {𝔟 : Ideal A} (m : ∀ g, l g - ∑ t, c t * l' t g ∈ 𝔟) {X : ArtinAllFields.OperatorCalculus.Cx A} (hX : X = (patchingFunctor x).obj Y) {a : End X} {b : ι → End X}
    (ha : a ≍ (patchingFunctor x).map fun i => Z i (la i)) (hb : ∀ t, b t ≍ (patchingFunctor x).map fun i => Z i (la' t i)) :
    a - ∑ t, c t • b t ∈ 𝔟 • (⊤ : Submodule A (End X)) := by
  subst hX ha
  obtain rfl := funext fun t => eq_of_heq (hb t)
  change Pat.patchedMap x (fun i => Z i (la i)) - ∑ t, c t • Pat.patchedMap x (fun i => Z i (la' t i)) ∈ 𝔟 • (⊤ : Submodule A (Pat.pat x Y ⟶ Pat.pat x Y))
  obtain ⟨c, rfl⟩ := lm.surj.comp_left c
  let d (i : StageIndex₂) (a) := la i a - ∑ t, c t i * la' t i a
  have cl (i : StageIndex₂) : IsClassFn (D.lev T i.2) (d i) := by
    refine Pat.cls_comp₂ (h.cls i) ?_ _
    rw [← Finset.sum_fn]
    exact Finset.sum_induction _ _ (fun _ _ a b => Pat.cls_comp₂ a b (· + ·)) (Pat.cls_const 0) fun t _ => Pat.cls_comp ((k t).cls i) _
  obtain ⟨r, g, hg, e⟩ := lm.exists_gen (𝔟 := 𝔟) (f := d) fun a => by
    rw [show (fun i => d i (a i)) = (fun i => la i (a i)) - ∑ t, c t * fun i => la' t i (a i) from funext fun i => by simp [d]]
    simp only [map_sub, map_sum, map_mul, h.lim, (k _).lim]
    exact m _
  let s (i : StageIndex₂) := Function.invFun fun c : Fin r → R i.1 => ∑ t, c t * g t i
  have (i : StageIndex₂) : Z i (la i) = ∑ t, c t i • Z i (la' t i) + ∑ t, g t i • Z i fun a => s i (d i a) t := by
    rw [(lin i).sum (c · i) (k := la i) (fun t => (k t).cls i) (cl i) (funext fun a => by simp [d]),
      (lin i).sum (g · i) (k := d i) (fun t => Pat.cls_comp (cl i) (s i · t)) (Pat.cls_const 0) (funext fun a => ?_), (lin i).zero, add_zero]
    rw [Pi.add_apply, add_zero, Finset.sum_apply]
    exact (Function.invFun_eq (Ideal.mem_span_range_iff_exists_fun.1 (e i a))).symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)
  simp only [this, Pat.patchedMap_add, Pat.patchedMap_sum, Pat.patchedMap_smul, Function.comp_apply, add_sub_cancel_left]
  exact sum_mem fun t _ => Submodule.smul_mem_smul (hg t) trivial

def cellAt {U : OpenSubgroup T.LevelClassGroup} (q : T.LevelClassGroup ⧸ U.toSubgroup) := (D.exists_approx lm (letter_cell q)).choose

theorem approx_cell {U : OpenSubgroup T.LevelClassGroup} (q : T.LevelClassGroup ⧸ U.toSubgroup) : D.Approx x (cell A q) (cellAt D lm q) := Exists.choose_spec _

variable (ok : y.Ok)
include ok

theorem dense (κ : D.KroneckerClassFamily₂ W) (le : S ≤ T) {l : T.LevelClassGroup → A} {la} (h : D.Approx x l la) {U : OpenSubgroup T.LevelClassGroup} [Fintype (T.LevelClassGroup ⧸ U.toSubgroup)]
    (c : T.LevelClassGroup ⧸ U.toSubgroup → A) {𝔟 : Ideal A} (m : ∀ g : T.LevelClassGroup, l g - c g ∈ 𝔟) :
    act D y x su (D.katz _ S κ T la) - ∑ q, c q • act D y x su (D.katz _ S κ T (cellAt D lm q)) ∈ 𝔟 • (⊤ : Submodule A (End (D.patchedFlagComplex x 𝒜 y))) := by
  refine dense_lin D lm (T := T) (Y := fun i : StageIndex₂ => functionChainComplex D.X (D.lev S i.2) (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) (𝒜 i.2))
    (fun (i : StageIndex₂) la => (Oper.zeta D.X (D.lev S i.2) (D.lev T i.2) (fun s U => algebraMap W _ (Zeta.kernel (κ i.2) (N + 1) (N + 1) s U)) la).on
    (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) (𝒜 i.2)) (fun i f g a b r => ?_) h (approx_cell D lm) c (𝔟 := 𝔟) (fun g => by simpa [cell] using m g)
    ?x ?a fun q => ?b
  case x => rw [Num.patchedFlagComplex]
  case a => exact act_heq D su _
  case b => exact act_heq D su _
  exact StageRingComparison.clsLin (κ := κ i.2) (D.stageCharacter₂ y i) (ok.ring _).nil (D.isLev T i.2) (D.lev_mono S le i.2) (su i.2) f g a b r

theorem katz_inWeakClosure (κ : D.KroneckerClassFamily₂ W) (le : S ≤ T) {l : T.LevelClassGroup → A} {la} (hl : CyclicPatchedModules.IsLetter l) (h : D.Approx x l la) {G}
    (m : ∀ (U : OpenSubgroup T.LevelClassGroup) (q : T.LevelClassGroup ⧸ U.toSubgroup), act D y x su (D.katz _ S κ T (cellAt D lm q)) ∈ G) :
    InWeakClosure₂ A G (act D y x su (D.katz _ S κ T la)) := .of_near fun n => by
  obtain ⟨U, k⟩ := letter_out hl n
  have := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  exact ⟨_, sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span (m U q)), dense D su lm ok κ le h (U := U) (l ·.out) k⟩

variable (full : S.Full) [IsLocalRing C] (φ : A →+* C)
  (int : S.IsInterior fun a : S.Tor (N + 1) => ∏ i, (y.map ((residue C).comp (φ.comp x))).δ i (a i))
include full int

include su in
theorem exists_isog : ∃ t, IsUnit (φ t) ∧ Isog t (D.ordinaryRestriction x y ⊤ 𝒜) := by
  have (J : {J : S.Fam (N + 1) // S.IsFamily J}) : ∃ a ∈ S.U, IsUnit (φ (x (∏ i, (y.δ i (S.torusElementOfFamily J.1 a i) : StageRingProduct R)) - 1)) := by
    by_contra! h
    refine int J.1 ⟨J.2, fun a m => Units.ext ?_⟩
    simpa [Datum.map, sub_eq_zero, -residue_eq_zero_iff] using (residue_eq_zero_iff _).2 (h a m)
  choose a m u using this
  obtain ⟨t, ut, d⟩ := exists_mul u
  obtain ⟨k, h⟩ := D.exists_isog_pow_ores_of_idle ok full lm (u := t) (𝒜 := ⊤) (𝒜' := 𝒜) le_top (fun m => ⟨isSupp_lev_top D S m, su m⟩)
    fun n I _ f => ⟨_, m ⟨_, D.isFamily_fam f n⟩, d ⟨_, D.isFamily_fam f n⟩⟩
  exact ⟨t ^ k, by rw [map_pow]; exact ut.pow k, h⟩

theorem eqv_tens_act_sop_of_isUnit_disc (nb : y.Numbered) (disc : IsUnit (φ (x y.disc))) (h : 𝒜 = ⊥ ∨ 𝒜 = ⊤) :
    Eqv (fun T => (ArtinAllFields.OperatorCalculus.tens φ).cx.map (act D y x (isSupp_lev_top D S) T)) fun T => D.sop 𝒜 (φ.comp x) y T := by
  have su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m) := by obtain rfl | rfl := h <;> exact fun _ _ h _ _ => h
  obtain ⟨t, un, is⟩ := exists_isog D su lm ok full φ int
  obtain ⟨c, k, ca, i⟩ := D.compare_ord ok (x := φ.comp x) (fun a e => (congrArg φ (factorsThroughGerm_of_isLim lm a e)).trans φ.map_zero) h nb
  have a := Eqv.of_isog is (act_res D su) (ArtinAllFields.OperatorCalculus.tens φ) un
  simp only [act_apply D su] at a
  have b := (a.trans (eqv_point D φ)).trans (Eqv.of_isHomotopyEquivalence (isHomotopyEquivalence_of_unit_isog i (disc.pow k)) ca).symm
  unfold Num.sop Num.borelChartComplex
  exact b

end ArtinAllFields.EF.Sh.PerfectComplexOperators
