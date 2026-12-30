import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.LocalConditions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceZeroAdjointModule
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R]

theorem trivialOn_inertia_traceZeroAdjointRep {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) : ∀ w ∉ S.set, TrivialOn (traceZeroAdjointRep hP.rep) w.I := by
  intro w hw g hg M
  have h1 : P.x g = 1 := hP.unr g ⟨w, hw, hg⟩
  have h2 : P.x g⁻¹ = 1 := hP.unr g⁻¹ ⟨w, hw, by simpa using w.I.inv_mem hg⟩
  apply Subtype.ext
  show P.x g * M.1 * P.x g⁻¹ = M.1
  rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

theorem cc_unram {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (hN : IsUnit ((n + 1 : ℕ) : R)) {f : F.G → F.G → Mat n R}
    {w : WildPrime F → F.G → Mat n R} {e : TamePrime F → Mat n R} (ho : IsLiftObstruction S (Base.of P) f w e) :
    ∀ w' ∉ S.set, Unram2 ⊤ w' (cc P hN f) := by
  intro w' hw' a b j _ _ hj
  have hjI : j ∈ inertiaOff F.G S.set := ⟨w', hw', hj⟩
  have hj' : P.x j⁻¹ = 1 := hP.unr j⁻¹ ⟨w', hw', by simpa using w'.I.inv_mem hj⟩
  constructor
  · simp only [cc]
    rw [show f (a * j) b = f a b from ho.unrL b a j hjI,
      show (a * j * b)⁻¹ = b⁻¹ * j⁻¹ * a⁻¹ by group, show (a * b)⁻¹ = b⁻¹ * a⁻¹ by group, hP.rep.mul, hP.rep.mul,
      hP.rep.mul, hj', Matrix.mul_one]
  · simp only [cc]
    rw [show f a (b * j) = f a b from ho.unrR a b j hjI,
      show (a * (b * j))⁻¹ = j⁻¹ * (a * b)⁻¹ by group, hP.rep.mul, hj', Matrix.one_mul]

omit [IsLocalRing R] in
theorem res1_isUnit {M : Mat n R} [IsLocalRing R] (h : IsResiduallyTrivial M) : IsUnit M := by
  have hmap : M.map (IsLocalRing.residue R) = 1 := by
    ext i k
    have h0 : IsLocalRing.residue R ((M - 1) i k) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 (h i k))
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
    rw [Matrix.map_apply, h0]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  have hdet : IsLocalRing.residue R M.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one]
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [hdet]; exact one_ne_zero)

theorem pr_conj_eq_traceZeroAdjointRep (hN : IsUnit ((n + 1 : ℕ) : R)) {x : F.G → Mat n R} (h : IsLift x) (a : F.G) (M : Mat n R) :
    pr hN (x a * M * x a⁻¹) = traceZeroAdjointRep h a (pr hN M) := by
  apply Subtype.ext
  have htr : (x a * M * x a⁻¹).trace = M.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← h.mul, inv_mul_cancel, x_one h, Matrix.one_mul]
  show x a * M * x a⁻¹ - ((↑hN.unit⁻¹ : R) * (x a * M * x a⁻¹).trace) • (1 : Mat n R) =
    x a * (M - ((↑hN.unit⁻¹ : R) * M.trace) • (1 : Mat n R)) * x a⁻¹
  rw [htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← h.mul, mul_inv_cancel,
    x_one h]

theorem tt_triv {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (hN : IsUnit ((n + 1 : ℕ) : R)) {f : F.G → F.G → Mat n R}
    {w : WildPrime F → F.G → Mat n R} {e : TamePrime F → Mat n R} (ho : IsLiftObstruction S (Base.of P) f w e)
    (hf0 : ∀ g h, (f g h * P.x (g * h)⁻¹).trace = 0) (hw0 : ∀ v (g : Dec v.1), (w v ↑g * (P.x ↑g * P.j v)⁻¹).trace = 0)
    (i : LevelPrime S) (a b : F.G) (ha : ↑a ∈ (pl i).D) (hb : ↑b ∈ (pl i).D) :
    cc P hN f a b = traceZeroAdjointRep hP.rep a (tt P hN ho i b) - tt P hN ho i (a * b) + tt P hN ho i a := by
  have hxi : ∀ g, P.x g * P.x g⁻¹ = 1 := fun g => by rw [← hP.rep.mul, mul_inv_cancel, x_one hP.rep]
  have hinv : ∀ g, (P.x g)⁻¹ = P.x g⁻¹ := fun g => Matrix.inv_eq_right_inv (hxi g)
  have hY : P.x (a * b)⁻¹ = P.x b⁻¹ * P.x a⁻¹ := by rw [mul_inv_rev, hP.rep.mul]
  have ha' : a ∈ Dec i.1 := Subgroup.mem_subgroupOf.2 ha
  have hb' : b ∈ Dec i.1 := Subgroup.mem_subgroupOf.2 hb
  unfold tt
  split_ifs with hw
  · dsimp only
    set v : WildPrime F := ⟨i.1, hw⟩ with hv
    set J := P.j v
    have hJu : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).1 (res1_isUnit (hP.j_res v))
    have hJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJu
    have hJ' : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJu
    have hcb : P.c v ⟨b, hb'⟩ = J⁻¹ * P.x b * J := by
      rw [Matrix.mul_assoc, hP.frame v ⟨b, hb'⟩, ← Matrix.mul_assoc, hJ', Matrix.one_mul]
    have hfr := ho.frame v ⟨a, ha'⟩ ⟨b, hb'⟩
    simp only [Base.of] at hfr
    have key : f a b * P.x (a * b)⁻¹ = P.x a * (w v b * (P.x b * J)⁻¹) * P.x a⁻¹ - w v (a * b) * (P.x (a * b) * J)⁻¹ +
        w v a * (P.x a * J)⁻¹ := by
      simp only [Matrix.mul_inv_rev, hinv]
      rw [hfr, hcb, hY]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc J (J⁻¹) _, hJ, Matrix.one_mul, ← Matrix.mul_assoc (P.x b) (P.x b⁻¹) _, hxi, Matrix.one_mul]
      abel
    simp only [cc]
    rw [key, map_add, map_sub, pr_conj_eq_traceZeroAdjointRep hN hP.rep]
  · dsimp only
    have hm := (Classical.choose_spec (ho.tame ⟨i.1, hw⟩ i.2))
    set m := Classical.choose (ho.tame ⟨i.1, hw⟩ i.2) with hmd
    obtain ⟨δη, -, hm1, -⟩ := hm
    have hfm : f a b = m (a * b) - P.x a * m b - m a * P.x b := hm1 ⟨a, ha'⟩ ⟨b, hb'⟩
    have key : f a b * P.x (a * b)⁻¹ = -(P.x a * (m b * P.x b⁻¹) * P.x a⁻¹) + m (a * b) * P.x (a * b)⁻¹ -
        m a * P.x a⁻¹ := by
      rw [hfm, hY]
      simp only [Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P.x b) (P.x b⁻¹) _, hxi, Matrix.one_mul]
      abel
    simp only [cc]
    rw [key, map_sub, map_add, map_neg, pr_conj_eq_traceZeroAdjointRep hN hP.rep]
    simp only [map_neg]
    abel

theorem obstruction_cochain_cocycle_identity {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (hN : IsUnit ((n + 1 : ℕ) : R)) {f : F.G → F.G → Mat n R}
    {w : WildPrime F → F.G → Mat n R} {e : TamePrime F → Mat n R} (ho : IsLiftObstruction S (Base.of P) f w e) (a b c : F.G) :
    cc P hN f (a * b) c + cc P hN f a b = traceZeroAdjointRep hP.rep a (cc P hN f b c) + cc P hN f a (b * c) := by
  have hxi : ∀ g, P.x g * P.x g⁻¹ = 1 := fun g => by rw [← hP.rep.mul, mul_inv_cancel, x_one hP.rep]
  have hm := ho.mul a b c
  simp only [Base.of] at hm
  have key : f (a * b) c * P.x (a * b * c)⁻¹ + f a b * P.x (a * b)⁻¹ =
      P.x a * (f b c * P.x (b * c)⁻¹) * P.x a⁻¹ + f a (b * c) * P.x (a * (b * c))⁻¹ := by
    have h1 : P.x (a * b)⁻¹ = P.x c * P.x (a * b * c)⁻¹ := by
      rw [← hP.rep.mul, show c * (a * b * c)⁻¹ = (a * b)⁻¹ by group]
    have h2 : P.x (b * c)⁻¹ * P.x a⁻¹ = P.x (a * (b * c))⁻¹ := by
      rw [← hP.rep.mul, show (b * c)⁻¹ * a⁻¹ = (a * (b * c))⁻¹ by group]
    rw [h1, Matrix.mul_assoc (P.x a), Matrix.mul_assoc (f b c), h2, ← Matrix.mul_assoc (f a b), ← Matrix.mul_assoc (P.x a),
      show a * (b * c) = a * b * c by group, ← Matrix.add_mul, ← Matrix.add_mul, hm]
  simp only [cc]
  rw [← map_add, key, map_add, pr_conj_eq_traceZeroAdjointRep hN hP.rep]

theorem cc_mem_of_smooth {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (hN : IsUnit ((n + 1 : ℕ) : R))
    {f : F.G → F.G → Mat n R} {w : WildPrime F → F.G → Mat n R} {e : TamePrime F → Mat n R} (ho : IsLiftObstruction S (Base.of P) f w e)
    (hsm : SmoothOn₂ ⊤ (cc P hN f)) : cc P hN f ∈ Z2 (traceZeroAdjointRep hP.rep) ⊤ :=
  ⟨hsm, fun a b c _ _ _ => obstruction_cochain_cocycle_identity hP hN ho a b c⟩

omit [IsLocalRing R] in
theorem telescope (N M : Mat n R) (k : ℕ) :
    ∑ i ∈ Finset.range k, N ^ i * (N * M - M * N) * N ^ (k - 1 - i) = N ^ k * M - M * N ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, pow_zero, Matrix.mul_one]
    have : ∑ i ∈ Finset.range k, N ^ i * (N * M - M * N) * N ^ (k + 1 - 1 - i) =
        (∑ i ∈ Finset.range k, N ^ i * (N * M - M * N) * N ^ (k - 1 - i)) * N := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.1 hi
      rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, pow_succ]
      simp only [Matrix.mul_assoc]
    rw [this, ih, pow_succ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel

omit [IsLocalRing R] in
theorem chartLin_comm (A M : Mat n R) (η : Fin (n + 1) → R) :
    chartLin A η 0 (A * M - M * A) = (∑ i, η i • (A - 1) ^ (i : ℕ)) * M - M * ∑ i, η i • (A - 1) ^ (i : ℕ) := by
  have hAM : A * M - M * A = (A - 1) * M - M * (A - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  simp only [chartLin, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, hAM, telescope, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib, smul_sub]

theorem lc_le_of {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (hsm : Smooth (traceZeroAdjointRep hP.rep))
    (hτ : ∀ i : LevelPrime S, ¬ Wild i.1 → ((tau i.1 : F.G) : 𝔾 p) ∈ (pl i).D)
    (hφ : ∀ i : LevelPrime S, ¬ Wild i.1 → ((frob i.1 : F.G) : 𝔾 p) ∈ (pl i).D) (i : LevelPrime S) :
    B1 (traceZeroAdjointRep hP.rep) (pl i).D ≤ SelmerLocalCondition₂ P hP.rep i ∧ SelmerLocalCondition₂ P hP.rep i ≤ Z1 (traceZeroAdjointRep hP.rep) (pl i).D := by
  have hix : ∀ g, P.x g⁻¹ * P.x g = 1 := fun g => by rw [← hP.rep.mul, inv_mul_cancel, x_one hP.rep]
  unfold SelmerLocalCondition₂
  split_ifs with hw
  · exact ⟨le_rfl, B1_le_Z1 hsm⟩
  · refine ⟨fun X hX => ?_, fun X hX => hX.1⟩
    refine ⟨B1_le_Z1 hsm hX, 0, 0, 0, ?_⟩
    obtain ⟨M, hM⟩ := hX
    have hXτ : (X (tau i.1)).1 * P.x (tau i.1) = P.x (tau i.1) * M.1 - M.1 * P.x (tau i.1) := by
      rw [hM _ (hτ i hw)]
      show (P.x (tau i.1) * M.1 * P.x (tau i.1)⁻¹ - M.1) * P.x (tau i.1) = _
      rw [Matrix.sub_mul, Matrix.mul_assoc _ (P.x (tau i.1)⁻¹), hix, Matrix.mul_one]
    have hXφ : (X (frob i.1)).1 * P.x (frob i.1) = P.x (frob i.1) * M.1 - M.1 * P.x (frob i.1) := by
      rw [hM _ (hφ i hw)]
      show (P.x (frob i.1) * M.1 * P.x (frob i.1)⁻¹ - M.1) * P.x (frob i.1) = _
      rw [Matrix.sub_mul, Matrix.mul_assoc _ (P.x (frob i.1)⁻¹), hix, Matrix.mul_one]
    unfold tameRel
    rw [hXτ, hXφ, zero_smul, zero_smul, add_zero, add_zero, chartLin_comm, hP.chart ⟨i.1, hw⟩]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel

theorem locConst_x [Finite R] {x : F.G → Mat n R} (h : IsLift x) : IsLocallyConstant x := by
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  refine h.cont.isLocallyConstant (n := k) ?_
  intro r hr X
  rw [← Ideal.jacobson_bot, hk, Ideal.zero_eq_bot, Ideal.mem_bot] at hr
  rw [hr, zero_smul]

theorem traceZeroAdjointRep_smooth_of_finite [Finite R] {x : F.G → Mat n R} (h : IsLift x) : Smooth (traceZeroAdjointRep h) := by
  apply smooth_of_isOpen
  intro M
  have hl : IsLocallyConstant (fun g : F.G => x g * M.1 * x g⁻¹) :=
    IsLocallyConstant.comp₂ (locConst_x h) ((locConst_x h).comp_continuous continuous_inv) (fun A B => A * M.1 * B)
  convert hl.isOpen_fiber M.1 using 1
  ext g
  simp only [Set.mem_ofPred_eq, Subtype.ext_iff]
  rfl

theorem smoothOn₂_of_locConst {X : Type} {φ : F.G × F.G → X} (hφ : IsLocallyConstant φ) :
    SmoothOn₂ (⊤ : Subgroup (𝔾 p)) (fun a b : F.G => φ (a, b)) := by
  obtain ⟨N, hN⟩ := ArtinSoluble.PoitouTate₃.isContinuousCochain1_of_isLocallyConstant hφ
  let V : Set (𝔾 p) := Subtype.val '' {g : F.G | ((g, 1) : F.G × F.G) ∈ N ∧ ((1, g) : F.G × F.G) ∈ N}
  have hVo : IsOpen V := by
    apply F.K.isOpen.isOpenMap_subtype_val
    have h1 : IsOpen {g : F.G | ((g, 1) : F.G × F.G) ∈ N} :=
      N.isOpen.preimage (continuous_id.prodMk continuous_const)
    have h2 : IsOpen {g : F.G | ((1, g) : F.G × F.G) ∈ N} :=
      N.isOpen.preimage (continuous_const.prodMk continuous_id)
    exact h1.inter h2
  have hV1 : (1 : 𝔾 p) ∈ V := ⟨1, ⟨N.one_mem, N.one_mem⟩, rfl⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo hV1
  refine ⟨U, fun a b u v _ _ _ _ hu hv => ?_⟩
  obtain ⟨u', ⟨hu1, -⟩, hu'⟩ := hU hu
  obtain ⟨v', ⟨-, hv2⟩, hv'⟩ := hU hv
  have hu'' : u' = u := Subtype.ext hu'
  have hv'' : v' = v := Subtype.ext hv'
  subst hu'' hv''
  have hmem : ((u', v') : F.G × F.G) ∈ N := by
    have := N.mul_mem hu1 hv2
    rw [Prod.mk_mul_mk, mul_one, one_mul] at this
    exact this
  have := hN (a, b) (u', v') hmem
  simpa using this

theorem cc_smooth [Finite R] {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (hN : IsUnit ((n + 1 : ℕ) : R))
    {f : F.G → F.G → Mat n R} {w : WildPrime F → F.G → Mat n R} {e : TamePrime F → Mat n R} (ho : IsLiftObstruction S (Base.of P) f w e) :
    SmoothOn₂ ⊤ (cc P hN f) := by
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  have hf : IsLocallyConstant (fun gh : F.G × F.G => f gh.1 gh.2) := by
    refine ho.cont.isLocallyConstant (n := k) ?_
    intro r hr X
    rw [← Ideal.jacobson_bot, hk, Ideal.zero_eq_bot, Ideal.mem_bot] at hr
    rw [hr, zero_smul]
  have hx : IsLocallyConstant (fun gh : F.G × F.G => P.x (gh.1 * gh.2)⁻¹) :=
    (locConst_x hP.rep).comp_continuous ((continuous_fst.mul continuous_snd).inv)
  exact smoothOn₂_of_locConst (IsLocallyConstant.comp₂ hf hx (fun A B => pr hN (A * B)))

theorem obstruction_cochain_mem_Z2 [Finite R] {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (hN : IsUnit ((n + 1 : ℕ) : R))
    {f : F.G → F.G → Mat n R} {w : WildPrime F → F.G → Mat n R} {e : TamePrime F → Mat n R} (ho : IsLiftObstruction S (Base.of P) f w e)
    (_hf0 : ∀ g h, (f g h * P.x (g * h)⁻¹).trace = 0) : cc P hN f ∈ Z2 (traceZeroAdjointRep hP.rep) ⊤ :=
  cc_mem_of_smooth hP hN ho (cc_smooth hP hN ho)

theorem lc_le_fin [Finite R] {S : F.Lev} {P : Sol F n R} (hP : IsSol S P)
    (hτ : ∀ i : LevelPrime S, ¬ Wild i.1 → ((tau i.1 : F.G) : 𝔾 p) ∈ (pl i).D)
    (hφ : ∀ i : LevelPrime S, ¬ Wild i.1 → ((frob i.1 : F.G) : 𝔾 p) ∈ (pl i).D) (i : LevelPrime S) :
    B1 (traceZeroAdjointRep hP.rep) (pl i).D ≤ SelmerLocalCondition₂ P hP.rep i ∧ SelmerLocalCondition₂ P hP.rep i ≤ Z1 (traceZeroAdjointRep hP.rep) (pl i).D :=
  lc_le_of hP (traceZeroAdjointRep_smooth_of_finite hP.rep) hτ hφ i

end ArtinAllFieldsProofs.TraceZeroAdjointModule
