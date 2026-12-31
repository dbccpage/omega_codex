import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.ExistsDerivation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.JacobianCriterion.Basic
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {𝔶 𝔶' 𝔶'' : Ideal (𝒰 O D.K n)} {𝔠 : Cond D.K}

theorem IsBase.sep (h : IsBase A 𝔶) {v : D.K.Prime} (hv : v.place ∈ A.set) :
    Pairwise fun i k => ((uS O D.K n).x (frob v)).y i i - ((uS O D.K n).x (frob v)).y k k ∉ 𝔶 := by
  intro i k hik hmem
  obtain ⟨S, hS⟩ := h.level
  have := h.prime
  have ht : ∀ j, (uS O D.K n).t j ∈ 𝔶 := fun j =>
    hS <| Ideal.mem_sup_left <| Ideal.mem_sup_right <| Ideal.subset_span (Cond.Eqn.zero j (Set.mem_univ _))
  have hs : sols O n S.1 ≤ 𝔶 := le_trans (le_trans le_sup_left le_sup_left) hS
  have : IsCNL (𝒰 O D.K n ⧸ 𝔶) := isCNL_of_surjective_of_nontrivial (factor hs) (factor_surjective hs)
  have : IsLocalRing (𝒰 O D.K n ⧸ 𝔶) := IsCNL.isLocalRing
  have : IsLocalHom (mkₐ O 𝔶) :=
    ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔶) mk_surjective).map_nonunit⟩
  let P := (uS O D.K n).map (mkₐ O 𝔶)
  have hP : IsSol S.1 P := (sols_le_ker (mkₐ O 𝔶)).1 (hs.trans (mkₐ_ker O 𝔶).ge)
  have t0 : P.t = 0 := funext fun j => eq_zero_iff_mem.2 (ht j)
  let a : Fin (n + 1) → D.K.G → 𝒰 O D.K n ⧸ 𝔶 := fun l g => (P.x g).y l l
  have dg : ∀ (l) (x y : Mat n (𝒰 O D.K n ⧸ 𝔶)), triangularAlgebraMul 0 x y l l = x l l * y l l := by
    intro l x y
    rw [orderMul_apply, Finset.sum_eq_single l]
    · rw [cst_left, one_mul]
    · intro m _ hm
      rw [cst_zero, if_neg (fun c => hm (by omega)), zero_mul, zero_mul]
    · simp
  have a1 : ∀ l, a l 1 = 1 := fun l => by simp [a, hP.rep.one]
  have amul : ∀ l g g', a l (g * g') = a l g * a l g' := fun l g g' => by
    simp [a, hP.rep.mul, t0, dg]
  let H : Subgroup D.K.G :=
    { carrier := {g | a i g = a k g}
      one_mem' := by simp [a1]
      mul_mem' := fun {g g'} (e : a i g = a k g) (e' : a i g' = a k g') => by
        show a i (g * g') = a k (g * g')
        rw [amul, amul, e, e']
      inv_mem' := fun {g} (e : a i g = a k g) => by
        show a i g⁻¹ = a k g⁻¹
        have u : ∀ l, a l g⁻¹ * a l g = 1 := fun l => by rw [← amul, inv_mul_cancel, a1]
        exact left_inv_eq_right_inv (u i) (by rw [e, mul_comm]; exact u k) }
  have cl : IsClosed (H : Set D.K.G) := by
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro g hg
    obtain ⟨N, -, -, c⟩ := hP.rep.cont (.y i i)
    obtain ⟨N', -, -, c'⟩ := hP.rep.cont (.y k k)
    have hg' : a i g - a k g ≠ 0 := sub_ne_zero.2 hg
    obtain ⟨m, hm⟩ : ∃ m, a i g - a k g ∉ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) ^ m := by
      by_contra! hall
      exact hg' ((IsCNL.isAdicComplete (R := 𝒰 O D.K n ⧸ 𝔶)).toIsHausdorff.haus _ fun m => by
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact hall m)
    filter_upwards [c m g, c' m g] with g' e e' (eq : a i g' = a k g')
    rw [ringJacobson_eq_maximalIdeal] at e e'
    have le : ∀ M : Submodule (𝒰 O D.K n ⧸ 𝔶) (𝒰 O D.K n ⧸ 𝔶), maximalIdeal _ ^ m • M ≤ maximalIdeal _ ^ m :=
      fun M => le_trans (Submodule.smul_mono le_rfl le_top) (by rw [smul_eq_mul, Ideal.mul_top])
    refine hm ?_
    have := Ideal.sub_mem _ (le _ e') (le _ e)
    simp only [ElementCoordinate.val, Matrix.sub_apply, Matrix.one_apply_eq, sub_sub_sub_cancel_right] at this
    convert this using 1
    show a i g - a k g = (a k g' - a k g) - (a i g' - a i g)
    rw [eq]; ring
  have hf : frob v ∈ H := by
    show a i (frob v) = a k (frob v)
    refine sub_eq_zero.1 ?_
    have : Ideal.Quotient.mk 𝔶 (((uS O D.K n).x (frob v)).y i i - ((uS O D.K n).x (frob v)).y k k) = 0 :=
      eq_zero_iff_mem.2 hmem
    simpa [a, P] using this
  have hd := deep_of_mem hv
  have hw : ¬ Wild v := hd.not_wild
  have htau : tau v ∈ H := by
    have pw : ∀ (y : Mat n (𝒰 O D.K n ⧸ 𝔶)) (l : Fin (n + 1)) (m : ℕ), opow 0 y m l l = y l l ^ m := by
      intro y l m
      induction m with
      | zero => simp
      | succ m ih => rw [opow_succ, dg, ih, pow_succ]
    have d : ∀ l, a l (tau v) = 1 + ∑ m, P.η ⟨v, hw⟩ m * (a l (frob v) - 1) ^ (m : ℕ) := fun l => by
      show (P.x (tau v)).y l l = _
      rw [hP.chart ⟨v, hw⟩, t0]
      simp [a, orderPolyShift, Matrix.sum_apply, pw]
    show a i (tau v) = a k (tau v)
    rw [d, d, show a i (frob v) = a k (frob v) from hf]
  obtain ⟨g, hgD, hg⟩ := h.indep v hv (i := Pi.single i 1) (j := Pi.single k 1) fun e => hik <| by
    have := congrFun e i
    by_contra hne
    simp [hne] at this
  have key := hd.marked.toIsOver.D_le (K := D.K.K) (H := H.map D.K.G.subtype)
    (D.K.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ cl) ⟨_, htau, rfl⟩ ⟨_, hf, rfl⟩ ⟨hgD, g.2⟩
  obtain ⟨g', hg', e⟩ := key
  cases Subtype.ext e
  apply hg
  rw [← eq_zero_iff_mem, map_sub, sub_eq_zero]
  have eg : a i g = a k g := hg'
  simpa [a, P, Pi.single_apply, pow_ite] using eg
theorem IsBase.eventually_isUnobstructed (h : IsBase A 𝔶) : ∀ᶠ S in far A, IsUnobstructed₃ 𝔶 S := by
  obtain ⟨S₀, hS₀⟩ := h.level
  filter_upwards [ArtinAllFieldsProofs.BasePointObstruction.exists_der'' (O := O) h, far_ge S₀.2] with S hd hle
  obtain ⟨hsols, lam, hlam, d, hd0, hdI⟩ := hd
  refine ⟨le_trans ?_ hS₀, ?_⟩
  · unfold core Cond.all
    exact sup_le_sup_right (sup_le_sup_right (sols_anti hle) _) _
  · refine ArtinAllFieldsProofs.SmoothOfDerivations.smoothAt_of_der (e := SCo.loc) (fun a b hab => SCo.loc.inj hab) (toLoc O D.K n) (fun a => ?_)
      (locs O D.K n) (sols O n S) 𝔶 h.prime hsols localIdeal_le_comap_solutionIdeal lam hlam d (fun a => hd0 a) hdI
    have hco : ∀ b, ((uS O D.K n).toLoc).co b = Ser.X O (SCo.loc b) := by
      intro b; rcases b with ⟨_ | _⟩ | _ | ⟨_, _, _ | _⟩ <;> simp [Loc.co, Par.co, uS, Sol.of, Loc.of, Par.of, ElementCoordinate.of, ElementCoordinate.val]
    have hmem : ∀ b, ((uS O D.K n).toLoc).co b ∈ IsLocalRing.maximalIdeal (𝒰 O D.K n) := fun b => by
      rw [hco b]; exact Ser.X_mem _
    rw [toLoc, Loc.hom, Ser.ev_X hmem a, hco a]
theorem Akin.trans (h : IsBase A 𝔶') (a : Akin A 𝔶 𝔶') (a' : Akin A 𝔶' 𝔶'') : Akin A 𝔶 𝔶'' := by
  obtain ⟨⟨S₁, hS₁⟩, 𝔭, hp, hc, hle⟩ := a
  obtain ⟨⟨S₂, hS₂⟩, 𝔭', hp', hc', hle'⟩ := a'
  have : (far A).NeBot := inferInstance
  obtain ⟨S, hU, h₁, h₂, hS⟩ :=
    (h.eventually_isUnobstructed.and ((far_ge hS₁).and ((far_ge hS₂).and far_isLevel))).exists
  have anti : ∀ {S' : D.K.Lev}, S' ≤ S → core O n D S ≤ core O n D S' := fun l =>
    sup_le_sup_right (sup_le_sup_right (sols_anti l) _) _
  have R : RegAt (core O n D S) 𝔶' := hU.regAt_core
  refine ⟨⟨S, hS.1⟩, sat (core O n D S) 𝔶', R.isPrime_sat, le_sat h.prime, le_inf ?_ ?_⟩
  · exact (sat_le hp ((anti h₁).trans hc) (hle.trans inf_le_right)).trans (hle.trans inf_le_left)
  · exact (sat_le hp' ((anti h₂).trans hc') (hle'.trans inf_le_left)).trans (hle'.trans inf_le_right)
theorem Akin.locus_eq (a : Akin A 𝔶 𝔶') (h : IsBase A 𝔶) (h' : IsBase A 𝔶') :
    ∀ᶠ S in far A, ∀ (𝔠 : Cond D.K) b, 𝔠.Std n b → 𝔠.locus 𝔶 S = 𝔠.locus 𝔶' S := by
  obtain ⟨⟨S₀, hS₀⟩, 𝔭, hp, hc, hle⟩ := a
  filter_upwards [h.eventually_isUnobstructed, h'.eventually_isUnobstructed, far_ge hS₀] with S hU hU' l 𝔠 b hs
  have hd : 𝔠.diag.Std n b := ⟨hs.wt, hs.tie⟩
  have anti : core O n D S ≤ core O n D S₀ := sup_le_sup_right (sup_le_sup_right (sols_anti l) _) _
  have hdiag : 𝔠.diag.all O n S ≤ core O n D S := sup_le (le_sup_left.trans le_sup_left) hd.le_core
  exact hU.locus_eq (hU.at_of_std hs) hU' hp ((hdiag.trans anti).trans hc) hle

end ArtinAllFields.EF.RankInduction₂
