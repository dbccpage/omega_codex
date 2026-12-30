import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Pseudocharacters
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Flag
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TriangularBlockRetract.Retract
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularBlockRetract
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing
open scoped Classical ArtinAllFields.EF.RankInduction₂.Rep
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}
  {R R' B : Type} [CommRing R] [CommRing R'] [CommRing B] [Algebra O R] [Algebra O B]

def sub (P : Loc D.K (2 * D.b) R) : Blk D R := ⟨P.w, fun v g i => P.δ v.1 g i, fun v g => (P.c v.1 g).y⟩
def ext (P : Blk D R) : Loc D.K (2 * D.b) R :=
  ⟨⟨P.w, fun v g i => if m : v ∈ DistinguishedWildPrimes D then P.δ ⟨v, m⟩ g i else 1⟩, 0, fun v g => if m : v ∈ DistinguishedWildPrimes D then ⟨P.c ⟨v, m⟩ g, 0⟩ else 1⟩

omit [Algebra O R] in
theorem sub_ext (P : Blk D R) : sub (ext P) = P := by
  ext <;> simp [sub, ext]
omit [Algebra O R] in
theorem ext_map (P : Blk D R) (f : R →+* R') : (ext P).map f = ext (P.map f) := by
  ext v <;> simp [ext] <;> by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [m, Matrix.one_apply, apply_ite f]

variable (O D) in
def toL : 𝔹 O D →ₐ[O] 𝕃 O D.K (2 * D.b) := (sub (uL O D.K (2 * D.b))).hom O
variable (O D) in
def toB : 𝕃 O D.K (2 * D.b) →ₐ[O] 𝔹 O D := (ext (uB O D)).hom O

theorem univBlock_map_toLocal_eq_sub : (uB O D).map (toL O D) = sub (uL O D.K (2 * D.b)) := Blk.map_hom fun a => by
  cases a <;> simp [sub, Blk.co, uL, Loc.of, Par.of, ElementCoordinate.of] <;> exact Ser.X_mem _

theorem map_toB : (uL O D.K (2 * D.b)).map (toB O D) = ext (uB O D) := Loc.map_hom fun a => by
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, ⟨i, k⟩ | j⟩
  · exact Ser.X_mem _
  · by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [Loc.co, Par.co, ext, m, uB, Blk.of] <;> exact Ser.X_mem _
  · simp [Loc.co, ext]
  · by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [Loc.co, ElementCoordinate.val, ext, m, uB, Blk.of] <;> exact Ser.X_mem _
  · by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [Loc.co, ElementCoordinate.val, ext, m]

theorem univBlock_map_comp_toLocal (f : 𝕃 O D.K (2 * D.b) →ₐ[O] B) : (uB O D).map (f.comp (toL O D)) = sub ((uL O D.K (2 * D.b)).map f) := by
  rw [show (uB O D).map (f.comp (toL O D)) = ((uB O D).map (toL O D)).map f from rfl, univBlock_map_toLocal_eq_sub]; rfl

theorem map_comp_toB (f : 𝔹 O D →ₐ[O] B) : (uL O D.K (2 * D.b)).map (f.comp (toB O D)) = ext ((uB O D).map f) := by
  rw [show (uL O D.K (2 * D.b)).map (f.comp (toB O D)) = ((uL O D.K (2 * D.b)).map (toB O D)).map f from rfl, map_toB]
  exact ext_map _ f.toRingHom

theorem mem_of_forall_isCNL_map_eq_zero {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {σ : Type} {I : Ideal (Ser O σ)} (_ : IsNoetherianRing (_ ⧸ I)) {r}
    (h : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f], I ≤ RingHom.ker f → f r = 0) : r ∈ I := by
  obtain rfl | ne := eq_or_ne I ⊤
  · trivial
  have := Ser.isCompleteNoetherianLocal_series_quotient ne
  have : IsLocalHom (Ideal.Quotient.mkₐ O I) := ⟨(IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))).1⟩
  exact Ideal.Quotient.eq_zero_iff_mem.1 (h _ (Ideal.Quotient.mkₐ O I) fun _ => Ideal.Quotient.eq_zero_iff_mem.2)

theorem isNoetherianRing_quotient_triangularBlocks : IsNoetherianRing (_ ⧸ ordinaryBlockIdeal O D) :=
  FlaggedLoci.noeth (le_sup_left : blks O D ≤ ordinaryBlockIdeal O D) inferInstance
theorem noeth_loc {n} {𝔠 : Cond D.K} : IsNoetherianRing (_ ⧸ 𝔠.loc O n) :=
  FlaggedLoci.noeth (le_sup_left : locs O D.K n ≤ 𝔠.loc O n) inferInstance

variable (O) in
structure IsTri (P : Blk D R) : Prop extends IsBlk O P where
  w : P.w = 0
  out : ∀ (v : DistinguishedWildPrimes D) g i k, Out (up v.1.1) i k → P.c v g i k = 0
  diag : ∀ (v : DistinguishedWildPrimes D) g i, P.c v g i i = P.δ v g i
  one : ∀ v, P.c v 1 = 1

omit [IsScal p O] in
theorem one_tors (v : D.K.Prime) : ↑(1 : Dec v) ∈ Tors v := by
  refine ⟨one_mem _, ?_⟩
  rw [show ((↑(1 : Dec v) : D.K.G) : 𝔾 p) = 1 from rfl, cl_of_mem (one_mem v.D)]
  exact (map_one (toCl v.D Set.univ)) ▸ IsOfFinOrder.one

theorem le_ker_iff [IsCNL B] (f : 𝔹 O D →ₐ[O] B) [IsLocalHom f] : ordinaryBlockIdeal O D ≤ RingHom.ker f ↔ IsTri O ((uB O D).map f) := by
  rw [ordinaryBlockIdeal, sup_le_iff, blks_le_ker_iff_isBlk, Ideal.span_le]
  constructor
  · rintro ⟨H, l⟩
    have out (v : DistinguishedWildPrimes D) g i k (o : Out (up v.1.1) i k) : f ((uB O D).c v g i k) = 0 := l (Set.mem_insert_of_mem _ ⟨v, g, i, k, .inl ⟨o, rfl⟩⟩)
    have diag (v : DistinguishedWildPrimes D) g i : f ((uB O D).c v g i i) = f ((uB O D).δ v g i) :=
      sub_eq_zero.1 ((map_sub ..).symm.trans (l (Set.mem_insert_of_mem _ ⟨v, g, i, i, .inr rfl⟩)))
    refine ⟨H, l (Set.mem_insert _ _), out, diag, fun v => ?_⟩
    have u : IsUnit (((uB O D).map f).c v 1) := by
      rw [Matrix.isUnit_iff_isUnit_det, show (((uB O D).map f).c v 1).det = ∏ i, ((uB O D).map f).c v 1 i i from ?_]
      swap
      · cases hu : up v.1.1
        · exact Matrix.det_of_lowerTriangular _ fun i k l => out v 1 i k (by simpa [Out, hu] using l)
        · exact Matrix.det_of_upperTriangular fun i k l => out v 1 i k (by simpa [Out, hu] using l)
      exact IsUnit.prod_iff.2 fun i _ => by
        have : f ((uB O D).δ v 1 i) = 1 := (H.chr v i).tors 1 (one_tors _)
        simp [diag, this]
    exact (IsIdempotentElem.iff_eq_one_of_isUnit u).1 (by simpa [IsIdempotentElem] using (H.mul v 1 1).symm)
  · rintro h
    refine ⟨h.toIsBlk, fun r m => ?_⟩
    rcases m with rfl | ⟨v, g, i, k, ⟨o, rfl⟩ | rfl⟩
    · exact h.w
    · exact h.out v g i k o
    · exact (map_sub ..).trans (sub_eq_zero.2 (h.diag v g i))

theorem mem_VV_of_weight_eq_some {v : WildPrime D.K} {i : ℕ} {h : ℤ} (e : (RankInduction₂.blk D 0).wt v i = some h) : v ∈ DistinguishedWildPrimes D := (FlaggedLoci.blk_wt.1 e).1.1

theorem valid : (RankInduction₂.blk D 0).Valid (2 * D.b) where
  gap v i _ k _ h a b := by
    obtain ⟨-, a⟩ := FlaggedLoci.blk_wt.1 a
    obtain ⟨-, b⟩ := FlaggedLoci.blk_wt.1 b
    have d : (D.κ : ℤ) ∣ 1 := by
      rw [show (1 : ℤ) = (h + 1) - h by ring, ← b, ← a]
      exact dvd_sub ((dvd_mul_left _ _).mul_right _) ((dvd_mul_left _ _).mul_right _)
    have := D.two_le_κ
    have := Int.le_of_dvd one_pos d
    omega
  tie v m := by simp [RankInduction₂.blk] at m

theorem flag {P : Blk D R} (c : IsTri O P) : LocalAtP.Lo.Flag (RankInduction₂.blk D 0) O R (0 : Fin (2 * D.b) → R) (LocalAtP.Lo.ys (ext P)) where
  zero _ _ := rfl
  modp _ h := by simp [RankInduction₂.blk] at h
  loc v := by
    by_cases m : v ∈ DistinguishedWildPrimes D
    · refine ⟨fun g i k o => ?_, ?_, fun g h => ?_, fun i k => ?_, fun g i t => ?_, fun g i h a b => ?_, fun g i k a => ?_, fun g i k a => ?_, fun g i k a => ?_⟩ <;>
        simp only [LocalAtP.Lo.ys, ext, m, dif_pos]
      · exact c.out ⟨v, m⟩ g i k o
      · exact c.one ⟨v, m⟩
      · exact c.mul ⟨v, m⟩ g h
      · exact c.cont ⟨v, m⟩ i k
      · exact (c.diag ⟨v, m⟩ g i).trans ((c.chr ⟨v, m⟩ i).tors g t)
      · exact (c.diag ⟨v, m⟩ g i).trans (c.wt ⟨v, m⟩ g i h a b)
      · simp [RankInduction₂.blk, Across] at a
      · simp [RankInduction₂.blk] at a
      · simp [RankInduction₂.blk] at a
    · refine ⟨fun g i k o => ?_, ?_, fun g h => ?_, fun i k => ?_, fun g i _ => ?_, fun g i h a _ => absurd (mem_VV_of_weight_eq_some a) m, fun g i k a => ?_, fun g i k a => ?_, fun g i k a => ?_⟩ <;>
        simp only [LocalAtP.Lo.ys, ext, m, dif_neg, not_false_eq_true]
      · exact Matrix.one_apply_ne (by rintro rfl; simp [Out] at o)
      · rfl
      · exact (one_mul _).symm
      · exact .const _
      · exact Matrix.one_apply_eq i
      · simp [RankInduction₂.blk, Across] at a
      · simp [RankInduction₂.blk] at a
      · simp [RankInduction₂.blk] at a

theorem ext_eq_flag {P : Blk D R} (c : IsTri O (R := R) P) : ext P = LocalAtP.Lo.flag 0 (LocalAtP.Lo.ys (ext P)) := by
  ext v g <;> simp [LocalAtP.Lo.flag, LocalAtP.Lo.ys, ext, c.w] <;> by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [m, c.diag]

theorem of_loc {n : ℕ} {𝔠 : Cond D.K} [IsCNL B] (f : 𝕃 O D.K n →ₐ[O] B) [IsLocalHom f] (l : 𝔠.loc O n ≤ RingHom.ker f) :
    IsLoc ((uL O D.K n).map f) ∧ 𝔠.ideal O ((uL O D.K n).map f) = ⊥ :=
  ⟨(locs_le_ker_iff_isLoc f).1 (le_sup_left.trans l), by rw [← Cond.map_ideal, Ideal.map_eq_bot_iff_le_ker]; exact le_sup_right.trans l⟩

theorem toB_le : (RankInduction₂.blk D 0).loc O (2 * D.b) ≤ (ordinaryBlockIdeal O D).comap (toB O D) := fun r hr => Ideal.mem_comap.2 <|
  mem_of_forall_isCNL_map_eq_zero isNoetherianRing_quotient_triangularBlocks fun B _ _ _ f _ l => by
    have c := (le_ker_iff f).1 l
    have := Rep.local_comp f (toB O D)
    refine (?_ : (RankInduction₂.blk D 0).loc O _ ≤ RingHom.ker (f.comp (toB O D))) hr
    refine sup_le ((locs_le_ker_iff_isLoc _).2 ?_) ?_
    · rw [map_comp_toB, ext_eq_flag c]; exact (flag c).isLoc
    · rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, map_comp_toB, ext_eq_flag c]; exact (flag c).ideal

theorem triangularBlocks_le_comap_toLocal : ordinaryBlockIdeal O D ≤ ((RankInduction₂.blk D 0).loc O (2 * D.b)).comap (toL O D) := fun r hr => Ideal.mem_comap.2 <|
  mem_of_forall_isCNL_map_eq_zero noeth_loc fun B _ _ _ f _ l => by
    obtain ⟨H, z⟩ := of_loc f l
    have F := LocalAtP.Lo.of_isLoc H z
    have := Rep.local_comp f (toL O D)
    refine ((le_ker_iff (f.comp (toL O D))).2 ?_) hr
    rw [univBlock_map_comp_toLocal]
    generalize (uL O D.K (2 * D.b)).map f = P at H z F ⊢
    have z : ∀ {r}, (RankInduction₂.blk D 0).Eqn O P r → r = 0 := Ideal.span_eq_bot.1 z _
    exact ⟨⟨fun v i => H.chr v.1 i, fun v g i h a b => sub_eq_zero.1 (z (.wt v.1 g i h a b)), fun v g h => (F.loc v.1).mul g h, fun v i k => (F.loc v.1).cont i k⟩,
      z .w, fun v g i k o => z (.tri v.1 g i k o), fun v g i => sub_eq_zero.1 (z (.chr v.1 g i)), fun v => (F.loc v.1).one⟩

theorem toBlock_toLocal_sub_mem_triangularBlocks (r) : toB O D (toL O D r) - r ∈ ordinaryBlockIdeal O D := mem_of_forall_isCNL_map_eq_zero isNoetherianRing_quotient_triangularBlocks fun B _ _ _ f _ l => by
  have := Rep.local_comp f (toB O D)
  have := Rep.local_comp (f.comp (toB O D)) (toL O D)
  have e : (uB O D).map ((f.comp (toB O D)).comp (toL O D)) = (uB O D).map f := by rw [univBlock_map_comp_toLocal, map_comp_toB, sub_ext]
  have : IsLocalRing B := inferInstance
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  rw [map_sub, sub_eq_zero]
  have := congrArg (·.hom O) e
  rw [Blk.hom_map, Blk.hom_map] at this
  exact AlgHom.congr_fun this r

theorem padicIntHom_inj : Function.Injective (padicIntHom p O) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra ne
  rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast, mul_eq_zero] at hx
  rcases hx with e | e
  · exact ((PadicInt.unitCoeff ne).isUnit.map (padicIntHom p O)).ne_zero e
  · exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero (eq_zero_of_pow_eq_zero e)

omit [IsScal p O] in
theorem exists_inertia (v : WildPrime D.K) : ∃ g : Dec v.1, g.1.1 ∈ v.1.place.I ∧ ∀ h : ℤ, D.K.ε g.1 ^ h = 1 → h = 0 := by
  have u : IsUnit ((1 + p : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, Nat.cast_add, Nat.cast_one, add_comm]
    exact (PadicInt.norm_add_eq_max_of_ne (by simp [PadicInt.norm_p, (Fact.out : p.Prime).one_lt.ne'])).trans (by simp [PadicInt.norm_p, (Fact.out : p.Prime).one_lt.le, inv_le_one_of_one_le₀])
  obtain ⟨g, hg, e⟩ := exists_mem_I_eps_eq v.2 u.unit
  have : Finite (𝔾 p ⧸ D.K.K.toSubgroup) := D.K.K.toSubgroup.quotient_finite_of_isOpen D.K.K.isOpen
  have : D.K.K.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := D.K.K.toSubgroup)) g
  refine ⟨⟨⟨g ^ m, hm⟩, Place.I_le_D _ (pow_mem hg m)⟩, pow_mem hg m, fun h z => ?_⟩
  replace z : (u.unit ^ m) ^ h = 1 := by simpa [Fld.ε, map_pow, e] using z
  rw [← pow_natAbs_eq_one, ← pow_mul] at z
  replace z := congrArg Units.val z
  rw [Units.val_pow_eq_pow_val, Units.val_one, IsUnit.unit_spec, ← Nat.cast_pow, Nat.cast_eq_one, Nat.pow_eq_one] at z
  simpa [m0.ne', (Fact.out : p.Prime).ne_zero] using z

theorem epow_ne {𝔮 : Ideal (𝔹 O D)} (q : 𝔮.IsPrime) (h0 : (p : 𝔹 O D) ∉ 𝔮) {c : O} (hc : algebraMap O (𝔹 O D) c ∈ 𝔮) : c = 0 := by
  by_contra ne
  have P : (𝔮.comap (algebraMap O (𝔹 O D))).IsPrime := q.comap _
  have M := P.isMaximal fun e => ne (Ideal.mem_bot.1 (e ▸ Ideal.mem_comap.2 hc))
  have := (IsLocalRing.eq_maximalIdeal M) ▸ (IsScal.p_mem (p := p) (O := O))
  exact h0 (by simpa using this)

theorem avoids {𝔮 : Ideal (𝔹 O D)} (q : 𝔮.IsPrime) (l : ordinaryBlockIdeal O D ≤ 𝔮) (h0 : (p : 𝔹 O D) ∉ 𝔮) :
    (uL O D.K (2 * D.b)).Avoids O 1 (𝔮.comap (toB O D)) := by
  intro v i k ne
  obtain ⟨g, hg, inj⟩ := exists_inertia v
  refine ⟨g, fun m => ?_⟩
  by_cases hv : v ∈ DistinguishedWildPrimes D
  · have wts (j : Fin (2 * D.b + 1)) : ∃ h, (RankInduction₂.blk D 0).wt v j = some h := ⟨_, FlaggedLoci.blk_wt.2 ⟨⟨hv, Nat.zero_le _, by omega⟩, rfl⟩⟩
    obtain ⟨hi, ei⟩ := wts i
    obtain ⟨hk, ek⟩ := wts k
    have w (j : Fin (2 * D.b + 1)) h (e : (RankInduction₂.blk D 0).wt v j = some h) : (uL O D.K (2 * D.b)).δ v g j - epow O g.1 h ∈ 𝔮.comap (toB O D) :=
      Ideal.mem_comap.2 (l (toB_le (Ideal.mem_sup_right (Cond.Eqn.mem (.wt v g j h e hg)))))
    have := sub_mem m (sub_mem (w i hi ei) (Ideal.mul_mem_left _ (epow O g.1 1) (w k hk ek)))
    rw [show ∀ a b x y z : 𝕃 O D.K (2 * D.b), a - x * b - (a - y - x * (b - z)) = y - x * z by intros; ring] at this
    simp only [epow, ← map_mul, ← map_sub, Ideal.mem_comap, AlgHom.commutes] at this
    have z := sub_eq_zero.1 (padicIntHom_inj ((epow_ne q h0 this).trans (map_zero (padicIntHom p O)).symm))
    replace z : D.K.ε g.1 ^ hi = D.K.ε g.1 ^ (1 : ℤ) * D.K.ε g.1 ^ hk := Units.ext (by simpa using z)
    rw [← zpow_add] at z
    have := inj (hi - (1 + hk)) (by rw [zpow_sub, z, mul_inv_cancel])
    exact valid.gap v k (by omega) i (by omega) hk ek (by rw [ei]; congr 1; omega)
  · have one (j) : toB O D ((uL O D.K (2 * D.b)).δ v g j) = 1 := by
      have := congrArg (fun P => P.δ v g j) (map_toB (O := O) (D := D))
      simpa [ext, hv] using this
    rw [Ideal.mem_comap, map_sub, map_mul, one, one, mul_one, epow, AlgHom.commutes, ← map_one (algebraMap O (𝔹 O D)), ← map_sub] at m
    have z := sub_eq_zero.1 (epow_ne q h0 m)
    rw [← map_one (padicIntHom p O)] at z
    have := inj 1 (Units.ext (by simpa using (padicIntHom_inj z).symm))
    omega

theorem regAt {𝔮 : Ideal (𝔹 O D)} (q : 𝔮.IsPrime) (l : ordinaryBlockIdeal O D ≤ 𝔮) (h0 : (p : 𝔹 O D) ∉ 𝔮) : RegAt (ordinaryBlockIdeal O D) 𝔮 :=
  (retract (a := toL O D) (b := toB O D) triangularBlocks_le_comap_toLocal toB_le toBlock_toLocal_sub_mem_triangularBlocks q l
    (valid.smooth D.f1 (q.comap _) (fun _ hr => l (toB_le hr)) (avoids q l h0))).regAt FlaggedLoci.reg_coef

variable (O D) in
def diagonalBlockIdeal : Ideal (𝔹 O D) := ordinaryBlockIdeal O D ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k}

theorem diagonalBlockIdeal_eq_comap : diagonalBlockIdeal O D = ((RankInduction₂.blk D 0).diag.loc O (2 * D.b)).comap (toL O D) := by
  have la : diagonalBlockIdeal O D ≤ ((RankInduction₂.blk D 0).diag.loc O (2 * D.b)).comap (toL O D) := sup_le (triangularBlocks_le_comap_toLocal.trans (Ideal.comap_mono FlaggedLoci.loc_le)) <| Ideal.span_le.2 <| by
    rintro _ ⟨v, g, i, k, ne, rfl⟩
    have := congrArg (fun P => P.c v g i k) (univBlock_map_toLocal_eq_sub (O := O) (D := D))
    simp only [Blk.map_c, Matrix.map_apply] at this
    rw [SetLike.mem_coe, Ideal.mem_comap, this]
    exact Ideal.mem_sup_right (Cond.Eqn.mem (.cut v.1 g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne ne))))
  refine la.antisymm fun r hr => (Submodule.sub_mem_iff_right (diagonalBlockIdeal O D) (?_ : toB O D (toL O D r) ∈ diagonalBlockIdeal O D)).1 (Ideal.mem_sup_left (toBlock_toLocal_sub_mem_triangularBlocks r))
  refine mem_of_forall_isCNL_map_eq_zero (FlaggedLoci.noeth le_sup_left isNoetherianRing_quotient_triangularBlocks) fun B _ _ _ f _ l => ?_
  have c := (le_ker_iff f).1 (le_sup_left.trans l)
  have := Rep.local_comp f (toB O D)
  refine (?_ : (RankInduction₂.blk D 0).diag.loc O _ ≤ RingHom.ker (f.comp (toB O D))) hr
  refine sup_le ((locs_le_ker_iff_isLoc _).2 ?_) ?_
  · rw [map_comp_toB, ext_eq_flag c]; exact (flag c).isLoc
  · rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, map_comp_toB, FlaggedLoci.diag_ideal, eq_bot_iff, sup_le_iff, Ideal.span_le]
    refine ⟨le_of_eq (by rw [ext_eq_flag c, (flag c).ideal]), ?_⟩
    rintro _ ⟨v, g, i, k, ne, rfl⟩
    by_cases m : v ∈ DistinguishedWildPrimes D
    · simp [ext, m]
      exact l (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨v, m⟩, g, i, k, ne, rfl⟩))
    · simp [ext, m, ne]

theorem isPrime_diagonalBlockIdeal : (diagonalBlockIdeal O D).IsPrime := by
  rw [diagonalBlockIdeal_eq_comap]; exact (valid.prime_diag D.f1).comap _

theorem p_notMem : (p : 𝔹 O D) ∉ diagonalBlockIdeal O D := fun m => by
  rw [diagonalBlockIdeal_eq_comap, Ideal.mem_comap, map_natCast] at m
  have h := (valid (D := D)).smooth_diag (O := O) D.f1
  have : (p : O) ∈ ((sat ((RankInduction₂.blk D 0).diag.loc O (2 * D.b)) (maximalIdeal _)).comap (Algebra.ofId O _)) := by
    rw [Ideal.mem_comap, map_natCast]; exact le_sat inferInstance m
  have q : ((maximalIdeal (𝕃 O D.K (2 * D.b))).comap (Algebra.ofId O _)).IsPrime := Ideal.IsPrime.comap _
  rw [h.comap_sat, FlaggedLoci.coef_neg (by simp [RankInduction₂.blk]), mem_sat q] at this
  obtain ⟨u, hu, e⟩ := this
  rw [Ideal.mem_bot, mul_eq_zero] at e
  rcases e with rfl | e
  · exact hu (zero_mem _)
  · exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero e

end ArtinAllFieldsProofs.TriangularBlockRetract
