import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.DiagonalTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.WildCharacters
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.GenericPoint
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.EndColumn
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Ideal.Quotient
open ArtinAllFieldsProofs.DualNumberSmoothLocus hiding map_sub
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O B : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [IsCNL B] {D : Setting p} {A : D.Cls} {n c k : ℕ}
  {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K n)}

theorem glue_tan {𝔠 : Cond F} (l : c + k ≤ n) (hz : ∀ v, ∀ j < n, j ∈ ends c k → j ∈ 𝔠.cut v) (ht : 𝔠.tie = ∅)
    (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] (hf : 𝔠.loc O n ≤ RingHom.ker f) {d : 𝕃 O F k →ₗ[O] B}
    (hd : d ∈ Tan (f.comp (subLoc O F n c k)) ((𝔠.shift c).loc O k))
    (hg : (𝔠.shift c).loc O k ≤ RingHom.ker (f.comp (subLoc O F n c k))) :
    ∃ d' ∈ Tan f (𝔠.loc O n), (∀ v g (i : Fin (n + 1)), ¬ (c ≤ i.1 ∧ i.1 ≤ c + k) → d' ((uL O F n).δ v g i) = 0) ∧ ∀ a, d' (subLoc O F n c k a) = d a := by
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
  refine ⟨_, snd_mem_tan G (fun a => DFunLike.congr_fun fG a) fun a m => kG m,
    fun v g i h => congrArg TrivSqZeroExt.snd (show G ((uL O F n).δ v g i) = ι ((uL O F n).δ v g i) from (congrArg (·.δ v g i) eG).trans (if_neg h)), fun a => ?_⟩
  show (G (subLoc O F n c k a)).snd = d a
  rw [show G (subLoc O F n c k a) = H₀ a from DFunLike.congr_fun GH a]
  exact snd_dualHom hd a

variable {𝔠 : Cond D.K} (C : Cut n) {π : 𝒰 O D.K n →ₐ[O] B}

theorem shift_le (z : C.edge ∈ 𝔠.zero) : (𝔠.shift C.c).diag.all O C.k S ≤ (𝔠.diag.all O n S).comap (C.constituentSubMap O D.K) :=
  Cond.all_le_summand (𝔠 := 𝔠.diag) (cut_c_add_k_le C) fun j h m => eq_edge_of_mem_ends C j h m ▸ z

variable (𝔠 π S) in
def Onto : Prop := ∀ d ∈ Tan (π.comp (C.constituentSubMap O D.K)) ((𝔠.shift C.c).diag.all O C.k S), ∃ d' ∈ Tan π (𝔠.diag.all O n S), (∃ u ≠ 0, ∀ a, d' (C.constituentSubMap O D.K a) = u * d a) ∧
  ∀ v g (i : Fin (n + 1)), ¬ (C.c ≤ i.1 ∧ i.1 ≤ C.c + C.k) → d' ((uS O D.K n).δ v g i) = 0

theorem onto_of (_ : IsDomain B) (_ : IsLocalHom π) (ker : ∀ r, π r = 0 ↔ r ∈ 𝔶) (U : IsUnobstructed₃ 𝔶 S) (h : 𝔠.At 𝔶) (t : 𝔠.tie = ∅) (z : C.edge ∈ 𝔠.zero)
    (link : ∀ d ∈ Tan (π.comp (C.constituentSubMap O D.K)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)), ∃ u ∉ 𝔶, ∃ d' ∈ Tan π (sols O n S ∪ Set.range (toLoc O D.K n)),
      ∀ r, d' (C.constituentSubMap O D.K r) = π u * d r) : Onto S 𝔠 C π := fun d hd => by
  have kπ : 𝔠.diag.all O n S ≤ RingHom.ker π := fun a m => (ker a).2 (U.diag_le h m)
  have sm := U.smooth_loc U.smooth.prime (U.diag_le h) le_rfl
  have := local_comp π (toLoc O D.K n)
  have sq (a) : C.constituentSubMap O D.K (toLoc O D.K C.k a) = toLoc O D.K n (subLoc O D.K n C.c C.k a) := AlgHom.congr_fun (subMap_comp_toLoc (cut_c_add_k_le C)) a
  have lk (𝔠 : Cond D.K) : 𝔠.loc O C.k ≤ (𝔠.all O C.k S).comap (toLoc O D.K C.k) := by
    refine sup_le (localIdeal_le_comap_solutionIdeal.trans (Ideal.comap_mono le_sup_left)) ?_
    rw [← Ideal.map_le_iff_le_comap, RankInduction₂.FlaggedLoci.map_ideal]; exact le_sup_right
  obtain ⟨dL, hL, δ, eL⟩ := glue_tan (𝔠 := 𝔠.diag) (cut_c_add_k_le C) (fun _ _ _ _ => trivial) t (π.comp (toLoc O D.K n)) (fun _ m => kπ (sm.le m)) (d := d ∘ₗ (toLoc O D.K C.k).toLinearMap)
    ⟨fun a b => by simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hd.1, AlgHom.comp_apply, sq], fun a m => hd.2 _ (lk _ m)⟩
    fun a m => (congrArg π (sq a)).symm.trans (kπ (shift_le C z (lk _ m)))
  obtain ⟨u, hu, H⟩ := sm.exists_tan
  obtain ⟨d₁, h₁, e₁⟩ := H π kπ dL hL
  have h₀ := sub_mem (Submodule.smul_mem _ (π u) hd) (y := d₁ ∘ₗ (C.constituentSubMap O D.K).toLinearMap) ⟨(SerAux.tan_comp h₁ _).1, fun _ m => h₁.2 _ (shift_le C z m)⟩
  obtain ⟨w, hw, d₂, h₂, e₂⟩ := link _ ⟨h₀.1, by
    rintro a (m | ⟨a, rfl⟩)
    · exact h₀.2 a (Ideal.mem_sup_left m)
    · show π u * d _ - d₁ (C.constituentSubMap O D.K _) = 0
      rw [sq, e₁, eL]; exact sub_self _⟩
  have k := kills_all h₂ kπ (fun a m => h₂.2 a (.inl m)) fun a _ => h₂.2 _ (.inr ⟨a, rfl⟩)
  refine ⟨d₂ + π w • d₁, add_mem ⟨h₂.1, fun a m => (snd_dualHom h₂ a).symm.trans (congrArg TrivSqZeroExt.snd (k m))⟩ (Submodule.smul_mem _ _ h₁),
    ⟨π w * π u, mul_ne_zero (mt (ker _).1 hw) (mt (ker _).1 hu), fun a => ?_⟩, fun v g i o => ?_⟩ <;> rw [LinearMap.add_apply, LinearMap.smul_apply]
  · rw [e₂]; show π w * (π u * d a - d₁ (C.constituentSubMap O D.K a)) + π w * _ = _; ring
  · rw [← RankInduction₂.FlaggedLoci.toLoc_δ, h₂.2 _ (.inr ⟨_, rfl⟩), e₁, δ v g i o]; simp

variable (𝔠 𝔶 S) in
abbrev fibre : Ideal (𝒰 O D.K n) := 𝔠.diag.all O n S ⊔ (𝔶.comap (C.constituentSubMap O D.K)).map (C.constituentSubMap O D.K)

theorem tan_fibre [IsDomain B] (q : 𝔶.IsPrime) (le : RingHom.ker π ≤ 𝔶) (ge : sat (fibre S 𝔶 𝔠 C) 𝔶 ≤ RingHom.ker π) {d} (hd : d ∈ Tan π (𝔠.diag.all O n S))
    (z : ∀ a, d (C.constituentSubMap O D.K a) = 0) : d ∈ Tan π (sat (fibre S 𝔶 𝔠 C) 𝔶) := by
  rw [fibre, ← Ideal.span_eq (𝔠.diag.all O n S), Ideal.map, ← Ideal.span_union] at ge ⊢
  refine ⟨hd.1, fun a m => Sh.RegularPoints.tan_sat ?_ q le ge m⟩
  exact ⟨hd.1, fun a m => m.elim (hd.2 a) fun ⟨x, _, e⟩ => e ▸ z x⟩

theorem Onto.free (H : Onto S 𝔠 C π) (_ : IsDomain B) (ker : ∀ r, π r = 0 ↔ r ∈ 𝔶) (R : RegAt (fibre S 𝔶 𝔠 C) 𝔶) (z : C.edge ∈ 𝔠.zero) {d} (hd : d ∈ Tan π (𝔠.diag.all O n S))
    {v g m} (ne : d (∏ i ∈ {m}, (uS O D.K n).δ v g i - ∏ i ∈ ∅, (uS O D.K n).δ v g i) ≠ 0) (hm : ∀ i, i ≠ m ↔ C.c ≤ i.1 ∧ i.1 ≤ C.c + C.k) {I J : Finset _}
    (e : ∏ i ∈ I, (uS O D.K n).δ v g i - ∏ i ∈ J, (uS O D.K n).δ v g i ∈ sat (fibre S 𝔶 𝔠 C) 𝔶) : m ∈ I ↔ m ∈ J := by
  rw [Finset.prod_singleton, Finset.prod_empty, map_sub, RankInduction₂.FlaggedLoci.tan_one hd, sub_zero] at ne
  obtain ⟨d', h', ⟨u, u0, o⟩, δ⟩ := H (d ∘ₗ (C.constituentSubMap O D.K).toLinearMap) ⟨(SerAux.tan_comp hd _).1, fun _ m => hd.2 _ (shift_le C z m)⟩
  obtain ⟨d, hd, o, ne⟩ : ∃ d ∈ Tan π (𝔠.diag.all O n S), (∀ a, d (C.constituentSubMap O D.K a) = 0) ∧ d ((uS O D.K n).δ v g m) ≠ 0 :=
    ⟨u • d - d', sub_mem (Submodule.smul_mem _ _ hd) h', fun a => sub_eq_zero.2 (o a).symm, by
      rw [LinearMap.sub_apply, δ v g m fun h => (hm m).2 h rfl, sub_zero]; exact mul_ne_zero u0 ne⟩
  have zero (I : Finset _) (h : m ∉ I) : d (∏ i ∈ I, (uS O D.K n).δ v g i) = 0 :=
    Finset.prod_induction _ (d · = 0) (fun a b x y => by simp [hd.1, x, y]) (RankInduction₂.FlaggedLoci.tan_one hd) fun i k => by
      rw [← sh_idx (cut_c_add_k_le C) ((hm i).1 fun e => h (e ▸ k))]
      exact (congrArg (fun P => d (P.δ v g (idx C.c C.k i))) (map_subMap (O := O) (cut_c_add_k_le C))).symm.trans (o _)
  have k (I : Finset _) : m ∈ I ↔ d (∏ i ∈ I, (uS O D.K n).δ v g i) ≠ 0 := ⟨fun h => by
    rwa [← I.mul_prod_erase _ h, hd.1, zero _ (I.notMem_erase m), mul_zero, zero_add, Ne, IsUnit.mul_right_eq_zero]
    exact .map π (IsUnit.prod_iff.2 fun j _ => by
      simpa [Sol.co, RankInduction₂.Loc.co, Par.co] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (Summands₂.universalSolution_coord_mem (O := O) (.loc (.par (.δ v g j)))))), not_imp_comm.1 (zero I)⟩
  rw [k, k, ← sub_eq_zero.1 ((map_sub ..).symm.trans ((tan_fibre C R.1 (fun r => (ker r).1) (fun r m => (ker r).2 (sat_le R.1 R.le le_rfl m)) hd o).2 _ e))]

theorem smooth_diag (U : IsUnobstructed₃ 𝔶 S) (h : 𝔠.At 𝔶) : SmoothAt (Algebra.ofId O _) (𝔠.coef O) (𝔠.diag.all O n S) 𝔶 := by
  have q := U.smooth.prime
  have s := U.smooth_loc q (U.diag_le h) le_rfl
  have := s.comp ((h.toValid.smooth_diag (O := O) D.f1).mono inferInstance (s.le.trans (Ideal.comap_mono s.mem)) (le_maximalIdeal Ideal.IsPrime.ne_top'))
  rwa [Algebra.comp_ofId] at this

set_option maxHeartbeats 1000000 in
theorem far_smooth (y : IsBase A 𝔶) (h : 𝔠.At 𝔶) (t : 𝔠.tie = ∅) (z : C.edge ∈ 𝔠.zero) :
    ∀ᶠ S in far A, SmoothAt (C.constituentSubMap O D.K) ((𝔠.shift C.c).diag.all O C.k S) (𝔠.diag.all O n S) 𝔶 ∧ Onto S 𝔠 C (mkₐ O 𝔶) := by
  filter_upwards [y.eventually_isUnobstructed, (y.summand (cut_c_add_k_le C)).eventually_isUnobstructed, y.link C ∅] with S U U' L
  have q := y.prime
  have := isCNL_quotient_prime_of_sols_le U.smooth.mem
  have H : Onto S 𝔠 C (mkₐ O 𝔶) := onto_of C inferInstance (Summands₂.mk_local q.1) (fun _ => eq_zero_iff_mem) U h t z fun d hd => by
    obtain ⟨w, hw, d, hd, _, -, _, -, e, -⟩ := L 𝔶 q (sup_le U.smooth.mem (Ideal.span_le.2 (Set.image_subset_iff.2 fun j _ => U.ge (RankInduction₂.FlaggedLoci.mem_core (.zero j trivial)))))
      le_rfl d hd 0 (zero_mem _)
    exact ⟨w, hw, d, hd, e⟩
  have s := smooth_diag U h
  rw [Subsingleton.elim (Algebra.ofId O _) ((C.constituentSubMap O D.K).comp (Algebra.ofId O _))] at s
  have s' := smooth_diag U' (at_shift (S := S) h (cut_c_add_k_le C) (fun j h m => eq_edge_of_mem_ends C j h m ▸ z) (RankInduction₂.FlaggedLoci.all_le.trans (U.diag_le h)))
  refine ⟨SmoothAt.of_tan (𝔠 := (𝔠.shift C.c).diag.all O C.k S) s s' (shift_le C z) fun d hd => ?_, H⟩
  obtain ⟨d', m, e, -⟩ := H d ⟨hd.1, fun a m => hd.2 a (.inl m)⟩
  exact ⟨d', m, e⟩

end ArtinAllFields.EF.Rat.LinkedModules.EndColumn
