import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SummandSmooth.DualNumbers
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SummandSmooth.Replacement
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.DualNumberSmoothLocus
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal Ideal.Quotient Filter
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O]

section
variable {E : ImagQuad p} {F : Fld E} {n c k : ℕ} {B : Type} [CommRing B] [Algebra O B] [IsCNL B]

theorem loc_algebraMap (f : 𝕃 O F n →ₐ[O] B) [hf : IsLocalHom f] : IsLocalHom (algebraMap O B) :=
  ⟨fun a u => (AnalyticLocalRing.loc (O := O) (B := 𝕃 O F n)).map_nonunit a (hf.map_nonunit _ (by rwa [AlgHom.commutes]))⟩

theorem exists_glue_tan {𝔠 : Cond F} (l : c + k ≤ n) (hz : ∀ v, ∀ j < n, j ∈ ends c k → j ∈ 𝔠.cut v) (ht : 𝔠.tie = ∅)
    (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] (hf : 𝔠.loc O n ≤ RingHom.ker f) {d : 𝕃 O F k →ₗ[O] B}
    (hd : d ∈ Tan (f.comp (subLoc O F n c k)) ((𝔠.shift c).loc O k))
    (hg : (𝔠.shift c).loc O k ≤ RingHom.ker (f.comp (subLoc O F n c k))) :
    ∃ d' ∈ Tan f (𝔠.loc O n), ∀ a, d' (subLoc O F n c k a) = d a := by
  haveI := loc_algebraMap f
  haveI : IsLocalHom (algebraMap O (Dual B)) :=
    ⟨fun a u => (loc_algebraMap f).map_nonunit a ((dual_unit _).1 u)⟩
  haveI := local_comp f (subLoc O F n c k)
  let H₀ := dualHom (f.comp (subLoc O F n c k)) hd
  haveI : IsLocalHom H₀ := isLocalHom_dual (f := f.comp (subLoc O F n c k)) H₀ (fst_dualHom hd)
  have k₀ : (𝔠.shift c).loc O k ≤ RingHom.ker H₀ := fun a m => dualHom_zero hd (hg m) (hd.2 a m)
  let ι : 𝕃 O F n →ₐ[O] Dual B := (TrivSqZeroExt.inlAlgHom O B B).comp f
  haveI : IsLocalHom ι := isLocalHom_dual (f := f) ι fun a => TrivSqZeroExt.fst_inl _ _
  have k₁ : 𝔠.loc O n ≤ RingHom.ker ι := fun a m => by
    show TrivSqZeroExt.inl (f a) = 0
    rw [show f a = 0 from hf m, TrivSqZeroExt.inl_zero]
  have H : Fits 𝔠 O ((uL O F n).map ι) ((uL O F k).map H₀) c :=
    ⟨l, (locs_le_ker_iff_isLoc ι).1 (le_sup_left.trans k₁), (locs_le_ker_iff_isLoc H₀).1 (le_sup_left.trans k₀),
      fun r e => eqn_zero ι k₁ e, fun r e => eqn_zero H₀ k₀ e, hz, ht⟩
  let π : Dual B →ₐ[O] B := TrivSqZeroExt.fstHom O B B
  have eP : ((uL O F n).map ι).map π = (uL O F n).map f := rfl
  have eQ : ((uL O F k).map H₀).map π = (uL O F k).map (f.comp (subLoc O F n c k)) := by
    have : (fun a => π (H₀ a)) = (f.comp (subLoc O F n c k) : 𝕃 O F k → B) := funext (fst_dualHom hd)
    exact congrArg (fun g : 𝕃 O F k → B => (uL O F k).map g) this
  have eR := H.map_glue π.toRingHom (eQ.trans ((map_comp_subLoc l f).trans (congrArg (fun X => Loc.sub c k X) eP.symm)))
  set R := glue c k ((uL O F n).map ι) ((uL O F k).map H₀) with hR
  have hm : ∀ a, R.co a ∈ maximalIdeal (Dual B) := fun a u => by
    have e := co_map π.toRingHom R a
    rw [eR] at e
    refine co_mem f a ?_
    rw [show ((uL O F n).map f).co a = π (R.co a) from e]
    exact u.map π
  let G := R.hom O
  have eG : (uL O F n).map G = R := Loc.map_hom hm
  haveI : IsLocalHom G := (Ser.isLocalHom_iff G).2 fun a => by
    have : ((uL O F n).map G).co a = G (Ser.X O a) := by rw [← univLocal_coord_eq_X a]; exact co_map G.toRingHom _ a
    rw [← this, eG]; exact hm a
  haveI : IsLocalHom π := ⟨fun a u => (dual_unit _).2 u⟩
  haveI := local_comp π G
  have fG : π.comp G = f := hom_eq _ _ (by
    show ((uL O F n).map G).map π = _
    rw [eG]; exact eR)
  haveI := local_comp G (subLoc O F n c k)
  have GH : G.comp (subLoc O F n c k) = H₀ := hom_eq _ _ (by rw [map_comp_subLoc l, eG]; exact H.sub_eq)
  have kG : 𝔠.loc O n ≤ RingHom.ker G := by
    refine sup_le ((locs_le_ker_iff_isLoc G).2 (eG.symm ▸ H.isLoc)) fun a m => ?_
    have m' : G a ∈ (𝔠.ideal O (uL O F n)).map G := Ideal.mem_map_of_mem _ m
    rw [Cond.map_ideal, eG] at m'
    have : 𝔠.ideal O R ≤ ⊥ := Ideal.span_le.2 fun r e => H.eqn e
    exact Ideal.mem_bot.1 (this m')
  refine ⟨_, snd_mem_tan G (fun a => DFunLike.congr_fun fG a) fun a m => kG m, fun a => ?_⟩
  show (G (subLoc O F n c k a)).snd = d a
  rw [show G (subLoc O F n c k a) = H₀ a from DFunLike.congr_fun GH a]
  exact snd_dualHom hd a

theorem erase_map (Z : WildPrime F → Set ℕ) : (uL O F n).map (erase O n Z) = { uL O F n with
    c := fun v g => ⟨.of fun i m => (open scoped Classical in if Across (Z v) i m then 0 else ((uL O F n).c v g).y i m),
      ((uL O F n).c v g).e⟩ } := by
  refine Loc.map_hom fun a => ?_
  rcases a with a | j | ⟨v, g, (⟨i, m⟩ | j)⟩
  · exact uL_co_mem_maximalIdeal (.par a)
  · exact uL_co_mem_maximalIdeal (.t j)
  · have := uL_co_mem_maximalIdeal (O := O) (F := F) (n := n) (.c v g (.y i m))
    simp only [Loc.co, ElementCoordinate.val, Matrix.sub_apply, Matrix.of_apply] at this ⊢
    split_ifs with a
    · have : i ≠ m := by rintro rfl; obtain ⟨j, _, e⟩ := a; omega
      simp [Matrix.one_apply_ne this]
    · exact this
  · exact uL_co_mem_maximalIdeal (.c v g (.e j))

theorem erase_subLoc (l : c + k ≤ n) :
    (erase O n (fun _ : WildPrime F => ends c k)).comp (subLoc O F n c k) = subLoc O F n c k := by
  classical
  haveI := local_comp (erase O n (fun _ : WildPrime F => ends c k)) (subLoc O F n c k)
  refine hom_eq _ _ ?_
  rw [map_comp_subLoc l, map_subLoc l, erase_map]
  have na {i m : Fin (n + 1)} (h : (c ≤ i.1 ∧ i.1 ≤ c + k) ∧ (c ≤ m.1 ∧ m.1 ≤ c + k) ∨ c + k < i.1 ∧ c + k < m.1) :
      ¬ Across (ends c k) i m := by
    rintro ⟨j, hj, e⟩
    rcases hj with hj | hj <;> omega
  ext v g
  · rfl
  · rfl
  · rfl
  · rename_i i m
    simp only [Loc.sub, submatrixElement, Matrix.submatrix_apply, Matrix.of_apply]
    have := sh_val (n := n) l i
    have := sh_val (n := n) l m
    exact if_neg (na (Or.inl ⟨by omega, by omega⟩))
  · simp only [Loc.sub, submatrixElement]
    split_ifs with hc
    · refine congrArg₂ _ rfl (congrArg Ring.inverse ?_)
      simp only [minor]
      congr 1
      ext ⟨i, hi⟩ ⟨m, hm⟩
      simp only [ArtinAllFields.Gal.blk, Matrix.of_apply, toMat_apply]
      rw [if_neg (na (Or.inr ⟨hi, hm⟩))]
    · rfl

end

variable {D : Setting p} {A : D.Cls} {n c k : ℕ} {S : D.K.Lev} {𝔠 : Cond D.K} {𝔶 : Ideal (𝒰 O D.K n)}

theorem cut_c_add_k_le (C : Cut n) : C.c + C.k ≤ n := by
  have := C.sum
  unfold Cut.c
  cases C.first <;> simp only [cond_true, cond_false] <;> omega

theorem eq_edge_of_mem_ends (C : Cut n) : ∀ j < n, j ∈ ends C.c C.k → j = C.edge := by
  have := C.sum
  intro j hj h
  unfold Cut.c ends at h
  unfold Cut.edge
  revert h
  cases C.first <;> simp only [cond_true, cond_false, Set.mem_setOf_eq] <;> omega

theorem subMap_comp_toLoc (l : c + k ≤ n) :
    (subMap O D.K n c k).comp (toLoc O D.K k) = (toLoc O D.K n).comp (subLoc O D.K n c k) := by
  haveI := local_comp (subMap O D.K n c k) (toLoc O D.K k)
  haveI := local_comp (toLoc O D.K n) (subLoc O D.K n c k)
  refine hom_eq _ _ ?_
  rw [map_comp_subLoc l, map_toLoc]
  show ((uL O D.K k).map (toLoc O D.K k)).map (subMap O D.K n c k) = _
  rw [map_toLoc]
  exact congrArg Sol.toLoc (map_subMap l)

theorem loc_shift_le (l : c + k ≤ n) :
    (Cond.shift { 𝔠 with cut := 𝔠.cut ⊔ fun _ => ends c k } c).loc O k ≤ (𝔠.shift c).loc O k := by
  refine sup_le le_sup_left (Ideal.span_le.2 fun r h => ?_)
  refine Ideal.mem_sup_right (Ideal.subset_span ?_)
  cases h with
  | w => exact .w
  | tri v g i m h => exact .tri v g i m h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h a b => exact .wt v g i h a b
  | zero j h => exact .zero j h
  | cut v g i m h =>
    obtain ⟨j, hj, e⟩ := h
    rcases hj with hj | hj | hj
    · exact .cut v g i m ⟨j, hj, e⟩
    · simp only at hj; omega
    · simp only at hj; omega
  | half v g i m a b => exact absurd a (Set.notMem_empty _)
  | tie v g i m a => exact absurd a (Set.notMem_empty _)
  | modp a b b' => exact .modp a b b'

theorem valid_shift (h : 𝔠.Valid n) (l : c + k ≤ n) : (𝔠.shift c).Valid k :=
  ⟨fun v i hi j hj => h.gap v (c + i) (by omega) (c + j) (by omega), fun _ m => absurd m (Set.notMem_empty _)⟩

theorem at_shift (hA : 𝔠.At 𝔶) (l : c + k ≤ n) (hz : ∀ j < n, j ∈ ends c k → j ∈ 𝔠.zero) (h : 𝔠.all O n S ≤ 𝔶) :
    (𝔠.shift c).At (RankInduction₂.summand 𝔶 c k) :=
  ⟨valid_shift hA.toValid l, le_sup_right.trans ((Cond.all_le_summand (S := S) l hz).trans (Ideal.comap_mono h))⟩

theorem avoids_sub (l : c + k ≤ n) {𝔭 : Ideal (𝒰 O D.K n)} (h : (uS O D.K n).Avoids O 1 𝔭) :
    (uS O D.K k).Avoids O 1 (RankInduction₂.summand 𝔭 c k) := by
  intro v i j hij
  obtain ⟨g, hg⟩ := h v ((sh_inj l).ne hij)
  refine ⟨g, fun m => hg ?_⟩
  have e (i) : subMap O D.K n c k ((uS O D.K k).δ v g i) = (uS O D.K n).δ v g (sh c i) :=
    congrArg (fun X : Sol D.K k (𝒰 O D.K n) => X.δ v g i) (map_subMap l)
  simpa [Ideal.mem_comap, epow, e] using m

theorem isCNL_quotient_prime_of_sols_le {𝔭 : Ideal (𝒰 O D.K n)} [𝔭.IsPrime] (h : sols O n S ≤ 𝔭) : IsCNL (𝒰 O D.K n ⧸ 𝔭) :=
  haveI : Nontrivial (𝒰 O D.K n ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.ne_top ‹_›)
  isCNL_of_surjective_of_nontrivial (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

theorem kills_all {B : Type} [CommRing B] [Algebra O B] {f : 𝒰 O D.K n →ₐ[O] B} {s} {d : 𝒰 O D.K n →ₗ[O] B}
    (hd : d ∈ Tan f s) (hf : 𝔠.all O n S ≤ RingHom.ker f) (h : ∀ a ∈ sols O n S, d a = 0)
    (h' : ∀ a ∈ 𝔠.ideal O (uL O D.K n), d (toLoc O D.K n a) = 0) : 𝔠.all O n S ≤ RingHom.ker (dualHom f hd) := by
  refine sup_le (fun a m => dualHom_zero hd (hf (Ideal.mem_sup_left m)) (h a m)) ?_
  rw [← map_toLoc, ← Cond.map_ideal, Ideal.map_le_iff_le_comap]
  intro a m
  refine dualHom_zero hd (hf (Ideal.mem_sup_right ?_)) (h' a m)
  rw [← map_toLoc, ← Cond.map_ideal]
  exact Ideal.mem_map_of_mem _ m

theorem eventually_smoothAt_summand {𝔶 : Ideal (𝒰 O D.K n)} (h : IsBase A 𝔶) (C : Cut n) : ∀ᶠ S in far A, ∀ (𝔠 : Cond D.K) 𝔭,
    𝔠.At 𝔶 → 𝔠.tie = ∅ → C.edge ∈ 𝔠.zero → Nice (𝔠.all O n S) 𝔭 𝔶 →
    SmoothAt (C.constituentSubMap O _) ((𝔠.shift C.c).all O C.k S) (𝔠.all O n S) 𝔭 := by
  have l := cut_c_add_k_le C
  filter_upwards [h.eventually_isUnobstructed, (h.summand l).eventually_isUnobstructed, h.link C ∅] with S U U' L
  intro 𝔠 𝔭 hA ht hz N
  haveI := N.prime
  have hends : ∀ j < n, j ∈ ends C.c C.k → j ∈ 𝔠.zero := fun j hj m => eq_edge_of_mem_ends C j hj m ▸ hz
  have hl : (𝔠.shift C.c).all O C.k S ≤ RankInduction₂.summand (𝔠.all O n S) C.c C.k := Cond.all_le_summand l hends
  have hA' := at_shift (c := C.c) (k := C.k) hA l hends (N.ge.trans N.le)
  have N' : Nice ((𝔠.shift C.c).all O C.k S) (RankInduction₂.summand 𝔭 C.c C.k) (RankInduction₂.summand 𝔶 C.c C.k) :=
    ⟨N.prime.comap _, hl.trans (Ideal.comap_mono N.ge), Ideal.comap_mono N.le, avoids_sub l N.avoids⟩
  refine SmoothAt.of_tan (g := Algebra.ofId O _) (𝔟 := 𝔠.coef O) ?_ (U'.smoothAt hA' N') hl ?_
  · rw [show (C.constituentSubMap O D.K).comp (Algebra.ofId O _) = Algebra.ofId O _ from Subsingleton.elim _ _]
    exact U.smoothAt hA N
  intro d hd
  have sl : sols O n S ≤ 𝔭 := le_sup_left.trans N.ge
  haveI := isCNL_quotient_prime_of_sols_le sl
  let π := mkₐ O 𝔭
  haveI : IsLocalHom π := Summands₂.mk_local N.prime.ne_top
  have kπ : 𝔠.all O n S ≤ RingHom.ker π := fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (N.ge m)
  haveI := local_comp π (toLoc O D.K n)
  let Z : WildPrime D.K → Set ℕ := fun _ => ends C.c C.k
  have ll : 𝔠.loc O n ≤ 𝔭.comap (toLoc O D.K n) := by
    refine sup_le (localIdeal_le_comap_solutionIdeal.trans (Ideal.comap_mono sl)) ?_
    rw [← Ideal.map_le_iff_le_comap, Cond.map_ideal, map_toLoc]
    exact le_sup_right.trans N.ge
  have sE := hA.toValid.smooth_erase D.f1 (N.prime.comap (toLoc O D.K n)) ll (FlaggedLoci.avoids_comap.2 N.avoids) Z
    (fun v m => by simp [ht] at m)
  have kl : 𝔠.loc O n ≤ RingHom.ker (π.comp (toLoc O D.K n)) := fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (ll m)
  haveI := local_comp (π.comp (toLoc O D.K n)) (erase O n Z)
  have e₁ (a) : π (toLoc O D.K n (erase O n Z (subLoc O D.K n C.c C.k a))) = π (C.constituentSubMap O D.K (toLoc O D.K C.k a)) := by
    rw [show erase O n Z (subLoc O D.K n C.c C.k a) = _ from DFunLike.congr_fun (erase_subLoc l) a]
    exact congrArg π (DFunLike.congr_fun (subMap_comp_toLoc l) a).symm
  have lk : (𝔠.shift C.c).loc O C.k ≤ ((𝔠.shift C.c).all O C.k S).comap (toLoc O D.K C.k) := by
    refine sup_le (localIdeal_le_comap_solutionIdeal.trans (Ideal.comap_mono le_sup_left)) ?_
    rw [← Ideal.map_le_iff_le_comap, Cond.map_ideal, map_toLoc]
    exact le_sup_right
  let d₁ : 𝕃 O D.K C.k →ₗ[O] _ := d.comp (toLoc O D.K C.k).toLinearMap
  have hd₁ : d₁ ∈ Tan (((π.comp (toLoc O D.K n)).comp (erase O n Z)).comp (subLoc O D.K n C.c C.k)) ((𝔠.shift C.c).loc O C.k) := by
    refine ⟨fun a b => ?_, fun a m => hd.2 _ (Or.inl (lk m))⟩
    show d (toLoc O D.K C.k (a * b)) =
      π (toLoc O D.K n (erase O n Z (subLoc O D.K n C.c C.k a))) * d (toLoc O D.K C.k b) +
        π (toLoc O D.K n (erase O n Z (subLoc O D.K n C.c C.k b))) * d (toLoc O D.K C.k a)
    rw [map_mul (toLoc O D.K C.k), e₁, e₁]
    exact hd.1 _ _
  obtain ⟨dE, hdE, eE⟩ := exists_glue_tan (𝔠 := { 𝔠 with cut := 𝔠.cut ⊔ Z }) l (fun v j _ m => Or.inr m) ht
    ((π.comp (toLoc O D.K n)).comp (erase O n Z)) (fun a m => kl (sE.le m))
    (d := d₁) ⟨hd₁.1, fun a m => hd.2 _ (Or.inl (lk (loc_shift_le l m)))⟩
    (fun a m => by
      show π (toLoc O D.K n (erase O n Z (subLoc O D.K n C.c C.k a))) = 0
      rw [e₁]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (N.ge (hl (lk (loc_shift_le l m)))))
  obtain ⟨u', hu', T'⟩ := sE.exists_tan
  obtain ⟨dL, hdL, eL⟩ := T' (π.comp (toLoc O D.K n)) kl dE hdE
  obtain ⟨u, hu, TA⟩ := (U.smooth.mono N.prime sl N.le).exists_tan
  obtain ⟨dA, hdA, eA⟩ := TA π (fun a m => kπ (Ideal.mem_sup_left m)) dL ⟨hdL.1, fun a m => hdL.2 a (Ideal.mem_sup_left m)⟩
  have kA := kills_all hdA kπ (fun a m => hdA.2 a m) fun a m => by
    rw [eA, hdL.2 a (Ideal.mem_sup_right m), mul_zero]
  have zA {a} (m : a ∈ (𝔠.shift C.c).all O C.k S) : dA (C.constituentSubMap O D.K a) = 0 := by
    have := congrArg TrivSqZeroExt.snd (kA (hl m) : dualHom π hdA (C.constituentSubMap O D.K a) = 0)
    simpa only [snd_dualHom, TrivSqZeroExt.snd_zero] using this
  have eS (a) : dL (subLoc O D.K n C.c C.k a) = π (toLoc O D.K n u') * d (toLoc O D.K C.k a) := by
    have := eL (subLoc O D.K n C.c C.k a)
    rw [show erase O n Z (subLoc O D.K n C.c C.k a) = _ from DFunLike.congr_fun (erase_subLoc l) a, eE] at this
    exact this
  let s := π u * π (toLoc O D.K n u')
  let dr : 𝒰 O D.K C.k →ₗ[O] (𝒰 O D.K n ⧸ 𝔭) := s • d - dA.comp (C.constituentSubMap O D.K).toLinearMap
  have hdr : dr ∈ Tan (π.comp (C.constituentSubMap O D.K)) (↑(sols O C.k S) ∪ Set.range (toLoc O D.K C.k)) := by
    refine ⟨fun a b => ?_, ?_⟩
    · show s * d (a * b) - dA (C.constituentSubMap O D.K (a * b)) = π (C.constituentSubMap O D.K a) * (s * d b - dA (C.constituentSubMap O D.K b)) +
        π (C.constituentSubMap O D.K b) * (s * d a - dA (C.constituentSubMap O D.K a))
      rw [map_mul (C.constituentSubMap O D.K), hd.1, hdA.1]
      show s * (π (C.constituentSubMap O D.K a) * d b + π (C.constituentSubMap O D.K b) * d a) - _ = _
      ring
    · rintro a (m | ⟨b, rfl⟩)
      · show s * d a - dA (C.constituentSubMap O D.K a) = 0
        rw [hd.2 a (Or.inl (Ideal.mem_sup_left m)), zA (Ideal.mem_sup_left m), mul_zero, sub_zero]
      · show s * d (toLoc O D.K C.k b) - dA (C.constituentSubMap O D.K (toLoc O D.K C.k b)) = 0
        rw [show C.constituentSubMap O D.K (toLoc O D.K C.k b) = _ from DFunLike.congr_fun (subMap_comp_toLoc l) b, AlgHom.comp_apply, eA, eS]
        ring
  have ht' : sols O n S ⊔ tIdeal O D n {C.edge} ≤ 𝔭 := sup_le sl <| by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    exact N.ge (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero j (by
      rw [Set.mem_setOf_eq, Set.mem_singleton_iff] at hj
      rwa [hj]))))
  obtain ⟨w, hw, dB, hdB, -, -, -, -, eB, -⟩ := L 𝔭 N.prime ht' N.le dr hdr 0 (zero_mem _)
  have kB := kills_all hdB kπ (fun a m => hdB.2 a (Or.inl m)) fun a _ => hdB.2 _ (Or.inr ⟨a, rfl⟩)
  refine ⟨dB + π w • dA, ⟨(add_mem (show dB ∈ Tan π ∅ from ⟨hdB.1, fun _ => False.elim⟩)
    (Submodule.smul_mem _ (π w) (show dA ∈ Tan π ∅ from ⟨hdA.1, fun _ => False.elim⟩))).1, fun a m => ?_⟩, π w * s, ?_, fun a => ?_⟩
  · have b₀ := congrArg TrivSqZeroExt.snd (kB m : dualHom π hdB a = 0)
    have a₀ := congrArg TrivSqZeroExt.snd (kA m : dualHom π hdA a = 0)
    simp only [snd_dualHom, TrivSqZeroExt.snd_zero] at a₀ b₀
    show dB a + π w * dA a = 0
    rw [b₀, a₀, mul_zero, add_zero]
  · have ne {r : 𝒰 O D.K n} (h : r ∉ 𝔭) : π r ≠ 0 := fun e => h (Ideal.Quotient.eq_zero_iff_mem.1 e)
    exact mul_ne_zero (ne fun m => hw (N.le m)) (mul_ne_zero (ne hu) (ne hu'))
  · show dB (C.constituentSubMap O D.K a) + π w * dA (C.constituentSubMap O D.K a) = _
    rw [eB]
    show π w * (s * d a - dA (C.constituentSubMap O D.K a)) + _ = _
    ring

end ArtinAllFieldsProofs.DualNumberSmoothLocus
