import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TiedLocusHalf.DualNumbers
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TiedLocusHalf.Gluing
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualNumberChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing Ideal.Quotient
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O]

section
variable {E : ImagQuad p} {F : Fld E} {n : ℕ} {R : Type} [CommRing R] [Algebra O R]

theorem ideal_congr {𝔠 𝔠' : Cond F} (P : Loc F n R) (w : ∀ v, ∀ i ≤ n, 𝔠.wt v i = 𝔠'.wt v i)
    (z : ∀ j < n, j ∈ 𝔠.zero ↔ j ∈ 𝔠'.zero) (c : 𝔠.cut = 𝔠'.cut) (t : 𝔠.tie = 𝔠'.tie) (m : 𝔠.modp ↔ 𝔠'.modp) :
    𝔠.ideal O P = 𝔠'.ideal O P := by
  refine congrArg Ideal.span (Set.ext fun r => ⟨fun h => ?_, fun h => ?_⟩)
  · cases h with
    | w => exact .w
    | tri v g i k h => exact .tri v g i k h
    | chr v g i => exact .chr v g i
    | tors v g j h => exact .tors v g j h
    | wt v g i h a b => exact .wt v g i h (w v i (by omega) ▸ a) b
    | zero j h => exact .zero j ((z j j.2).1 h)
    | cut v g i k h => exact .cut v g i k (c ▸ h)
    | half v g i k a b => exact .half v g i k (t ▸ a) b
    | tie v g i k a => exact .tie v g i k (t ▸ a)
    | modp a b c => exact .modp a (m.1 b) c
  · cases h with
    | w => exact .w
    | tri v g i k h => exact .tri v g i k h
    | chr v g i => exact .chr v g i
    | tors v g j h => exact .tors v g j h
    | wt v g i h a b => exact .wt v g i h ((w v i (by omega)).symm ▸ a) b
    | zero j h => exact .zero j ((z j j.2).2 h)
    | cut v g i k h => exact .cut v g i k (c.symm ▸ h)
    | half v g i k a b => exact .half v g i k (t.symm ▸ a) b
    | tie v g i k a => exact .tie v g i k (t.symm ▸ a)
    | modp a b c => exact .modp a (m.2 b) c

theorem all_congr {𝔠 𝔠' : Cond F} (S : F.Lev) (w : ∀ v, ∀ i ≤ n, 𝔠.wt v i = 𝔠'.wt v i)
    (z : ∀ j < n, j ∈ 𝔠.zero ↔ j ∈ 𝔠'.zero) (c : 𝔠.cut = 𝔠'.cut) (t : 𝔠.tie = 𝔠'.tie) (m : 𝔠.modp ↔ 𝔠'.modp) :
    𝔠.all O n S = 𝔠'.all O n S := by
  simp only [Cond.all, ideal_congr _ w z c t m]

theorem locus_congr {𝔠 𝔠' : Cond F} (S : F.Lev) (𝔶 : Ideal (𝒰 O F n)) (w : ∀ v, ∀ i ≤ n, 𝔠.wt v i = 𝔠'.wt v i)
    (z : ∀ j < n, j ∈ 𝔠.zero ↔ j ∈ 𝔠'.zero) (c : 𝔠.cut = 𝔠'.cut) (t : 𝔠.tie = 𝔠'.tie) (m : 𝔠.modp ↔ 𝔠'.modp) :
    𝔠.locus 𝔶 S = 𝔠'.locus 𝔶 S := by
  simp only [Cond.locus, all_congr S w z c t m,
    all_congr (𝔠 := 𝔠.diag) (𝔠' := 𝔠'.diag) S w z rfl t m]

theorem mk_local {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A] {I : Ideal A} (h : I ≤ maximalIdeal A) :
    IsLocalHom (mkₐ O I) := by
  refine ⟨fun x u => by_contra fun hx => ?_⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 u
  obtain ⟨y, rfl⟩ := mk_surjective y
  rw [mkₐ_eq_mk, ← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hy
  exact (maximalIdeal A).ne_top_iff_one.1 (maximalIdeal.isMaximal A).ne_top
    (by simpa using sub_mem ((maximalIdeal A).mul_mem_right y ((mem_maximalIdeal x).2 hx)) (h hy))

theorem isLocalHom_algHom_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra O A] [Algebra O B] [Algebra O C]
    (f : A →ₐ[O] B) (g : B →ₐ[O] C) [IsLocalHom f] [IsLocalHom g] : IsLocalHom (g.comp f) :=
  ⟨fun x h => IsLocalHom.map_nonunit (f := f) x (IsLocalHom.map_nonunit (f := g) (f x) h)⟩

variable {R' R'' : Type} [CommRing R'] [CommRing R'']

omit [Algebra O R] in
theorem map_map (P : Loc F n R) (f : R → R') (g : R' → R'') : (P.map f).map g = P.map (g ∘ f) := rfl

theorem coord_univLocal_eq_X (a : LCo F n) : (uL O F n).co a = Ser.X O a := by
  rcases a with ⟨_ | ⟨v, g, i⟩⟩ | j | ⟨v, g, i, k | j⟩ <;> simp [uL, Loc.co, Loc.of, Par.co, Par.of, ElementCoordinate.of, ElementCoordinate.val]

omit [Algebra O R] in
theorem co_map (f : R →+* R') (P : Loc F n R) (a : LCo F n) : (P.map f).co a = f (P.co a) := by
  rcases a with ⟨_ | ⟨v, g, i⟩⟩ | j | ⟨v, g, i, k | j⟩ <;>
    simp [Loc.co, Par.co, ElementCoordinate.val, Matrix.one_apply, apply_ite f]

theorem loc_ext [IsLocalRing R] [AnalyticLocalRing O R] (f g : 𝕃 O F n →ₐ[O] R) [IsLocalHom f] [IsLocalHom g]
    (h : (uL O F n).map f = (uL O F n).map g) : f = g := by
  rw [← Loc.hom_map f, h, Loc.hom_map g]

omit [Algebra O R] in
theorem map_sub (f : R →+* R') [IsLocalHom f] (P : Loc F n R) (c k : ℕ) : (P.sub c k).map f = (P.map f).sub c k := by
  have hT (t : Fin n → R) (j : Fin k) : f (blockParameter₂ c k t j) = blockParameter₂ c k (f ∘ t) j := by
    unfold blockParameter₂; split_ifs <;> simp
  refine Loc.ext rfl (funext fun v => funext fun g => funext fun i => rfl) (funext fun j => hT P.t j)
    (funext fun v => funext fun g => El.ext rfl (funext fun j => ?_))
  show f (blockParameter₂ c k (P.c v g).e j * _) = blockParameter₂ c k (f ∘ (P.c v g).e) j * _
  rw [map_mul, hT]
  split_ifs
  · rw [map_inverse, map_minor]; rfl
  · rw [map_one]

def er (k : ℕ) (P : Loc F n R) : Loc F n R :=
  { P with c := fun v g => ⟨.of fun i l => if Across {k} i.1 l.1 then 0 else (P.c v g).y i l, (P.c v g).e⟩ }

omit [Algebra O R] in
theorem map_erase₂ (f : R →+* R') (k : ℕ) (P : Loc F n R) : (er k P).map f = er k (P.map f) :=
  Loc.ext rfl rfl rfl (funext fun v => funext fun g => El.ext (by ext i l; simp [er, apply_ite f]) rfl)

theorem map_erase (k : ℕ) : (uL O F n).map (erase O n fun _ => {k}) = er k (uL O F n) := by
  have e : erase O n (fun _ => {k}) = Loc.hom O (er k (uL O F n)) := rfl
  rw [e, Loc.map_hom]
  intro a
  have := coord_univLocal_eq_X (O := O) (F := F) (n := n) a
  rcases a with ⟨_ | ⟨v, g, i⟩⟩ | j | ⟨v, g, ⟨i, l⟩ | j⟩ <;> simp only [Loc.co, Par.co, ElementCoordinate.val, er] at this ⊢ <;>
    try exact this ▸ Ser.X_mem _
  simp only [Matrix.sub_apply, Matrix.of_apply] at this ⊢
  split_ifs with h
  · simp [Matrix.one_apply_ne (show i ≠ l from fun e => FlaggedLoci.across_ne h (congrArg Fin.val e))]
  · exact this ▸ Ser.X_mem _

omit [Algebra O R] in
theorem sub_erase_eq_sub {k : ℕ} (s : Bool) (P : Loc F (k + k + 1) R) : (er k P).sub (st k s) k = P.sub (st k s) k := by
  refine Loc.ext rfl rfl rfl (funext fun v => funext fun g => El.ext ?_ (funext fun j => ?_))
  · ext a b
    simp [Loc.sub, submatrixElement, er, sh_st, across_pos]
  · cases s
    · simp [Loc.sub, submatrixElement, er, st]
    · simp only [Loc.sub, submatrixElement, er, st, cond_true, zero_add]
      congr 1
      rw [dif_pos (by omega : k < k + k + 1), dif_pos (by omega : k < k + k + 1)]
      refine congrArg Ring.inverse (congrArg Matrix.det ?_)
      ext i l
      have := i.2
      have := l.2
      simp [ArtinAllFields.Gal.blk, toMat_apply, Across]
      intro
      simp at *
      omega

end

variable {D : Setting p} {k b : ℕ} (s : Bool)

abbrev tc (D : Setting p) (k b : ℕ) : Cond D.K := tied₀ D (st k s + b) k

theorem std (h : b + 2 * D.b ≤ k) : (tc s D k b).Std (k + k + 1) (st k s + b) where
  wt _ _ _ := rfl
  tie v hv := ⟨hv, ⟨k, by omega⟩, id, by cases s <;> simp [st] <;> omega⟩

theorem shift_eq {S : D.K.Lev} :
    ((tc s D k b).shift (st k s)).all O k S = (RankInduction₂.blk D b).all O k S := by
  refine all_congr S (fun v i hi => ?_) (fun j hj => ?_) rfl rfl Iff.rfl
  · simp only [Cond.shift, tc, tied₀, RankInduction₂.blk]
    simp only [show (st k s + b ≤ st k s + i) = (b ≤ i) from propext (by omega),
      show (st k s + i < st k s + b + D.N) = (i < b + D.N) from propext (by omega)]
    split_ifs <;> first | rfl | (congr 1; push_cast; ring)
  · cases s <;> simp [Cond.shift, tc, tied₀, RankInduction₂.blk, st] <;> omega

theorem wt_half (h : b + 2 * D.b ≤ k) {v : WildPrime D.K} {i : Fin (k + k + 1 + 1)} {e : ℤ} (he : (tc s D k b).wt v i.1 = some e) :
    ∃ a, i = pos s a ∧ (RankInduction₂.blk D b).wt v a.1 = some e := by
  simp only [tc, tied₀, RankInduction₂.blk] at he ⊢
  rw [Option.ite_none_right_eq_some] at he
  obtain ⟨hi, he⟩ := he
  have hN : D.N = 2 * D.b + 1 := rfl
  refine ⟨⟨i.1 - st k s, by omega⟩, Fin.ext (by rw [pos_val]; show i.1 = st k s + (i.1 - st k s); omega), ?_⟩
  rw [if_pos ⟨hi.1, by simp only []; omega, by simp only []; omega⟩, ← he]
  simp only [Option.some.injEq]
  push_cast [show st k s ≤ i.1 by omega]
  ring

theorem tIdeal_le {n : ℕ} (𝔠 : Cond D.K) {Z : Set ℕ} (h : Z ⊆ 𝔠.zero) (S : D.K.Lev) :
    sols O n S ⊔ tIdeal O D n Z ≤ 𝔠.all O n S :=
  sup_le_sup_left (Ideal.span_le.2 (by
    rintro _ ⟨j, hj, rfl⟩
    exact (Cond.Eqn.zero (𝔠 := 𝔠) (P := (uS O D.K n).toLoc) j (h hj)).mem)) _

variable {A : D.Cls} {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K (k + k + 1))}

theorem locus_le {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)} {𝔠 𝔠' : Cond D.K} (U : IsUnobstructed₃ 𝔶 S) (h : 𝔠.At 𝔶) (h' : 𝔠'.At 𝔶)
    (l : 𝔠.ideal O (uS O D.K n).toLoc ≤ 𝔠'.ideal O (uS O D.K n).toLoc) : 𝔠.locus 𝔶 S ≤ 𝔠'.locus 𝔶 S := by
  have hall : 𝔠.all O n S ≤ 𝔠'.all O n S := sup_le_sup_left l _
  have M := U.nice h
  have M' := U.nice h'
  have N' := U.nice_diag h'
  have N : Nice (𝔠.all O n S) (sat (𝔠'.diag.all O n S) 𝔶) 𝔶 := { N' with ge := hall.trans N'.ge }
  have R := U.regAt_all h N
  have hd : sat (𝔠.diag.all O n S) 𝔶 ≤ sat (𝔠'.diag.all O n S) 𝔶 := by
    refine sat_le N'.prime (le_trans ?_ (le_sat U.smooth.prime)) N'.le
    refine sup_le_sup_left ?_ _
    rw [FlaggedLoci.diag_ideal, FlaggedLoci.diag_ideal]
    exact sup_le_sup_right l _
  have e : sat (𝔠.all O n S) (𝔠.locus 𝔶 S) = sat (𝔠.all O n S) (𝔠'.locus 𝔶 S) :=
    (R.sat_eq M.prime M.ge ((U.locus_le_diag h).trans hd)).trans
      (R.sat_eq M'.prime (hall.trans M'.ge) (U.locus_le_diag h')).symm
  rw [U.sat_eq h ⟨M.prime, le_rfl, M.le, M.avoids⟩] at e
  exact e.trans_le (sat_le M'.prime (hall.trans M'.ge) le_rfl)

def Linked (O : Type) [CommRing O] [IsScal p O] (k : ℕ) (s : Bool) (S : D.K.Lev) (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) : Prop :=
  ∀ 𝔭 : Ideal (𝒰 O D.K (k + k + 1)), 𝔭.IsPrime → sols O (k + k + 1) S ⊔ tIdeal O D (k + k + 1) {(Cut.half k s).edge} ≤ 𝔭 → 𝔭 ≤ 𝔶 →
    ∀ d₁ ∈ Tan ((mkₐ O 𝔭).comp ((Cut.half k s).constituentSubMap O _)) (sols O k S ∪ Set.range (toLoc O D.K k)),
    ∀ d₂ ∈ Tan ((mkₐ O 𝔭).comp ((Cut.half k s).other O _)) (sols O k S ∪ Set.range (toLoc O D.K k)),
      ∃ u ∉ 𝔶, ∃ d ∈ Tan (mkₐ O 𝔭) (sols O (k + k + 1) S ∪ Set.range (toLoc O D.K (k + k + 1))),
        ∀ r, d ((Cut.half k s).constituentSubMap O _ r) = mkₐ O 𝔭 u * d₁ r

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem half_tan (U : IsUnobstructed₃ 𝔶 S) (hl : Linked O k s S 𝔶) (h : b + 2 * D.b ≤ k) (z : Ideal (𝒰 O D.K (k + k + 1)))
    (hz : z = (tc s D k b).locus 𝔶 S) (d : 𝒰 O D.K k →ₗ[O] _ ⧸ z)
    (hd : d ∈ Tan ((mkₐ O z).comp (subMap O D.K (k + k + 1) (st k s) k)) ((RankInduction₂.blk D b).all O k S)) :
    ∃ d' ∈ Tan (mkₐ O z) ((tc s D k b).all O (k + k + 1) S), ∃ u ≠ 0,
      ∀ a, d' (subMap O D.K (k + k + 1) (st k s) k a) = u * d a := by
  set 𝔠 : Cond D.K := tc s D k b with h𝔠
  have hst : 𝔠.Std (k + k + 1) (st k s + b) := std s h
  have hAt := U.at_of_std hst
  have hN : Nice (𝔠.all O _ S) z 𝔶 := hz ▸ U.nice hAt
  have hcut : (st k s) + k ≤ k + k + 1 := st_le s
  have hall : (RankInduction₂.blk D b).all O k S ≤ RankInduction₂.summand (𝔠.all O (k + k + 1) S) (st k s) k := by
    rw [← shift_eq s]
    refine Cond.all_le_summand hcut fun j hj m => ?_
    cases s <;> simp [ends, st, h𝔠, tc, tied₀] at m ⊢ <;> omega
  haveI := hN.prime
  haveI : IsCNL (𝒰 O D.K (k + k + 1) ⧸ z) := hz ▸ U.isCompleteNoetherianLocal_locus hAt
  haveI lm : IsLocalHom (mkₐ O z) := mk_local (IsLocalRing.le_maximalIdeal hN.prime.ne_top)
  haveI : IsLocalHom (mkₐ O z).toRingHom := ⟨fun x u => lm.map_nonunit x u⟩
  haveI : IsLocalHom (algebraMap O (𝒰 O D.K (k + k + 1) ⧸ z)) :=
    ⟨fun c u => (AnalyticLocalRing.loc (O := O) (B := 𝒰 O D.K (k + k + 1))).map_nonunit c (lm.map_nonunit _ u)⟩
  haveI : IsCNL (TangentDualNumbers (𝒰 O D.K (k + k + 1) ⧸ z)) := isCompleteNoetherianLocal_dualNumber
  haveI : IsLocalHom (algebraMap O (TangentDualNumbers (𝒰 O D.K (k + k + 1) ⧸ z))) := isLocalHom_algebraMap_tangentDualNumbers
  have hzall {r} (m : r ∈ 𝔠.all O (k + k + 1) S) : mkₐ O z r = 0 := eq_zero_iff_mem.2 (hN.ge m)
  have hzloc : 𝔠.loc O (k + k + 1) ≤ z.comap (toLoc O D.K (k + k + 1)) := by
    refine sup_le (localIdeal_le_comap_solutionIdeal.trans (Ideal.comap_mono (le_sup_left.trans hN.ge))) ?_
    rw [← Ideal.map_le_iff_le_comap, FlaggedLoci.map_ideal]
    exact le_sup_right.trans hN.ge
  haveI h0 : IsLocalHom ((mkₐ O z).comp (subMap O D.K (k + k + 1) (st k s) k)) := isLocalHom_algHom_comp _ _
  haveI := isLocalHom_pair _ hd
  set Φd := pair _ hd with hΦd
  haveI : IsLocalHom Φd.toRingHom := ⟨fun x u => IsLocalHom.map_nonunit (f := Φd) x u⟩
  haveI : IsLocalHom (Φd.comp (toLoc O D.K k)) := isLocalHom_algHom_comp _ _
  have hker {r} (m : r ∈ (RankInduction₂.blk D b).all O k S) : Φd r = 0 := pair_zero _ hd (hzall (hall m)) (hd.2 r m)
  set A₀ := (uS O D.K k).toLoc.map Φd with hA₀
  have eA : (uL O D.K k).map (Φd.comp (toLoc O D.K k)) = A₀ := by
    rw [hA₀, ← map_toLoc, map_map]; rfl
  have lA : IsLoc A₀ := eA ▸ (locs_le_ker_iff_isLoc _).1 fun x m => hker (Ideal.mem_sup_left (localIdeal_le_comap_solutionIdeal m))
  have iA : (RankInduction₂.blk D b).ideal O A₀ = ⊥ := by
    rw [hA₀, ← Cond.map_ideal, Ideal.map_eq_bot_iff_le_ker]
    exact fun x m => hker (Ideal.mem_sup_right m)
  set 𝔠' : Cond D.K := { 𝔠 with cut := 𝔠.cut ⊔ fun _ => {k} } with h𝔠'
  have Sm := hAt.toValid.smooth_erase (O := O) D.f1 (hN.prime.comap (toLoc O D.K (k + k + 1))) hzloc
    (FlaggedLoci.avoids_comap.2 hN.avoids) (fun _ => {k}) fun v _ => .inl (by rw [show (k + k + 1) / 2 = k by omega])
  set g := (mkₐ O z).comp (toLoc O D.K (k + k + 1)) with hg
  haveI : IsLocalHom g := isLocalHom_algHom_comp _ _
  haveI := isLocalHom_dualInclusion (O := O) (B := 𝒰 O D.K (k + k + 1) ⧸ z)
  set ge := g.comp (erase O (k + k + 1) fun _ => {k}) with hge
  haveI : IsLocalHom ge := isLocalHom_algHom_comp _ _
  set ψ := (du0 O _).comp ge with hψ
  haveI : IsLocalHom ψ := isLocalHom_algHom_comp _ _
  have kψ : 𝔠'.loc O (k + k + 1) ≤ RingHom.ker ψ := fun x m => by
    show du0 O _ (mkₐ O z (toLoc O D.K _ (erase O _ _ x))) = 0
    rw [show mkₐ O z _ = 0 from eq_zero_iff_mem.2 (hzloc (Sm.le m)), map_zero]
  set Q := (uL O D.K (k + k + 1)).map ψ with hQd
  have lQ : IsLoc Q := (locs_le_ker_iff_isLoc ψ).1 (le_sup_left.trans kψ)
  have iQ : 𝔠'.ideal O Q = ⊥ := by
    rw [hQd, ← Cond.map_ideal, Ideal.map_eq_bot_iff_le_ker]
    exact le_sup_right.trans kψ
  have fA := IsFlaggedLocalData.of_ideal iA
  have fQ := IsFlaggedLocalData.of_ideal iQ
  have hQ (v : WildPrime D.K) (g : Dec v.1) (r : Bool) (a b : Fin (k + 1)) : (Q.c v g).y (pos r a) (pos (!r) b) = 0 := by
    refine eqn_zero iQ (.cut v g _ _ ?_)
    obtain ⟨j, m, hj⟩ := (across_pos (s := r) (s' := !r) (a := a) (b := b)).2 (by cases r <;> simp)
    exact ⟨j, Or.inr m, hj⟩
  set q := (uS O D.K (k + k + 1)).toLoc.map (mkₐ O z) with hq
  have eQ : Q.map (duFst O _) = er k q := by
    rw [hq, ← map_toLoc, map_map]
    rw [show ((duFst O (𝒰 O D.K (k + k + 1) ⧸ z)) : _ → _) ∘ ψ = g.toRingHom ∘ (erase O (k + k + 1) fun _ => {k}) from rfl,
      ← map_map, map_erase, map_erase₂]
    rfl
  have eA' : A₀.map (duFst O _) = q.sub (st k s) k := by
    rw [hA₀, map_map, show ((duFst O (𝒰 O D.K (k + k + 1) ⧸ z)) : _ → _) ∘ Φd =
      (mkₐ O z).toRingHom ∘ subMap O D.K (k + k + 1) (st k s) k from funext fun x => pair_fst _ hd x, ← map_map,
      show (uS O D.K k).toLoc.map (subMap O D.K (k + k + 1) (st k s) k) = (uS O D.K (k + k + 1)).toLoc.sub (st k s) k from
        congrArg Sol.toLoc (map_subMap hcut), map_sub]
    rfl
  have hA : A₀.map (duFst O _) = (Q.map (duFst O _)).sub (st k s) k := by rw [eA', eQ, sub_erase_eq_sub]
  have hT : ∀ v ∈ DistinguishedWildPrimes D, ∀ g : Dec v.1, ∀ r r' : Bool, ∀ a b : Fin (k + 1),
      (Q.c v g).y (pos r a) (pos r b) = (Q.c v g).y (pos r' a) (pos r' b) := by
    intro v hv g r r' a b
    have e : (k + k + 1) / 2 = k := by omega
    have p0 (x : Fin (k + 1)) : (sh 0 (Fin.cast (show k + 1 = (k + k + 1) / 2 + 1 by omega) x) : Fin (k + k + 1 + 1)) = pos true x :=
      Fin.ext ((FlaggedLoci.sh_val (Fin.cast (show k + 1 = (k + k + 1) / 2 + 1 by omega) x)
        (show 0 + (k + k + 1) / 2 ≤ k + k + 1 by rw [e]; omega)).trans (by rw [pos_val]; simp [st]))
    have p1 (x : Fin (k + 1)) : (sh ((k + k + 1) / 2 + 1) (Fin.cast (show k + 1 = (k + k + 1) / 2 + 1 by omega) x) :
        Fin (k + k + 1 + 1)) = pos false x :=
      Fin.ext ((FlaggedLoci.sh_val (Fin.cast (show k + 1 = (k + k + 1) / 2 + 1 by omega) x)
        (show (k + k + 1) / 2 + 1 + (k + k + 1) / 2 ≤ k + k + 1 by rw [e]; omega)).trans (by rw [pos_val]; simp [st, e]))
    have := sub_eq_zero.1 (eqn_zero iQ (.tie v g (Fin.cast (show k + 1 = (k + k + 1) / 2 + 1 by omega) a)
      (Fin.cast (show k + 1 = (k + k + 1) / 2 + 1 by omega) b) hv))
    rw [p0, p0, p1, p1] at this
    cases r <;> cases r' <;> first | rfl | exact this | exact this.symm
  set P' := glue s (DistinguishedWildPrimes D) A₀ Q with hP'
  have lP := (isFlaggedLocalData_and_isLoc_glue (s := s) (T := DistinguishedWildPrimes D) fA lA fQ lQ hQ).2
  have eP : P'.map (duFst O _).toRingHom = Q.map (duFst O _).toRingHom :=
    glue_map fA lA fQ lQ _ hA (fun v hv g r r' a b => congrArg _ (hT v hv g r r' a b)) hQ
  have mP (a : LCo D.K (k + k + 1)) : P'.co a ∈ maximalIdeal _ := by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_tangentDualNumbers_iff]
    intro u
    have e : (P'.map (duFst O _).toRingHom).co a = (Q.map (duFst O _).toRingHom).co a := by rw [eP]
    rw [co_map, co_map] at e
    rw [show (P'.co a).fst = (Q.co a).fst from e, hQd] at u
    rw [show ((uL O D.K (k + k + 1)).map ψ).co a = ψ.toRingHom ((uL O D.K (k + k + 1)).co a) from co_map _ _ _, coord_univLocal_eq_X] at u
    exact (mem_maximalIdeal _).1 (Ser.X_mem a) (IsLocalHom.map_nonunit (f := ge) _ u)
  set Φ0 := P'.hom O with hΦ0
  have eΦ0 : (uL O D.K (k + k + 1)).map Φ0 = P' := Loc.map_hom mP
  haveI : IsLocalHom Φ0 := (Ser.isLocalHom_iff _).2 fun a => by
    rw [← coord_univLocal_eq_X, ← show ((uL O D.K (k + k + 1)).map Φ0).co a = Φ0 ((uL O D.K (k + k + 1)).co a) from co_map Φ0.toRingHom _ _, eΦ0]
    exact mP a
  haveI : IsLocalHom ((duFst O (𝒰 O D.K (k + k + 1) ⧸ z))) := ⟨fun x u => isUnit_tangentDualNumbers_iff.2 u⟩
  haveI : IsLocalHom ((duFst O _).comp Φ0) := isLocalHom_algHom_comp _ _
  have fst0 : (duFst O _).comp Φ0 = ge := loc_ext _ _ (by
    rw [AlgHom.coe_comp, ← map_map, eΦ0]
    exact eP)
  have iP : 𝔠'.ideal O P' = ⊥ := by
    refine glue_ideal fA lA fQ lQ hQ (subset_refl _) id (fun v => ?_) (fun j hj => ?_) fun v i e he => ?_
    · show (∅ : Set ℕ) ∪ {k} ⊆ {k}
      simp
    · refine ⟨?_, eqn_zero iQ (.zero j hj)⟩
      have : j.1 = k := hj
      cases s <;> simp [st] <;> omega
    · obtain ⟨a, rfl, ha⟩ := wt_half s h he
      exact ⟨a, rfl, fun g hg => sub_eq_zero.1 (eqn_zero iA (.wt v g a e ha hg))⟩
  have kΦ0 : 𝔠'.loc O (k + k + 1) ≤ RingHom.ker Φ0 := sup_le ((locs_le_ker_iff_isLoc _).2 (eΦ0.symm ▸ lP)) (by
    rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, eΦ0, iP])
  have he₀ : der Φ0 ∈ Tan ge (𝔠'.loc O (k + k + 1)) := der_mem _ _ (AlgHom.congr_fun fst0) fun x m => kΦ0 m
  obtain ⟨u, hu, H⟩ := Sm.exists_tan
  obtain ⟨e, he, hee⟩ := H g (fun x m => eq_zero_iff_mem.2 (hzloc m)) _ he₀
  haveI := isLocalHom_pair g he
  set Φe := pair g he with hΦe
  haveI := isLocalHom_scale (O := O) (g u)
  haveI : IsLocalHom (scale (O := O) (g u)).toRingHom := ⟨fun x h => IsLocalHom.map_nonunit (f := scale (O := O) (g u)) x h⟩
  have ee : Φe.comp (erase O (k + k + 1) fun _ => {k}) = (scale (g u)).comp Φ0 := AlgHom.ext fun x => TrivSqZeroExt.ext
    (by simpa [hΦe, hge] using (AlgHom.congr_fun fst0 x).symm) (by simpa [hΦe] using hee x)
  have es : ((uL O D.K (k + k + 1)).map Φe).sub (st k s) k = A₀.map (scale (O := O) (g u)) := by
    rw [← sub_erase_eq_sub s, show er k ((uL O D.K (k + k + 1)).map Φe) = _ from (map_erase₂ Φe.toRingHom k _).symm, ← map_erase, map_map,
      show (Φe.toRingHom : _ → _) ∘ (erase O (k + k + 1) fun _ => {k}) = (scale (O := O) (g u)).toRingHom ∘ Φ0 from
        funext (AlgHom.congr_fun ee), ← map_map, eΦ0, ← map_sub, glue_sub fA lA fQ lQ]
    rfl
  have Sg : SmoothAt (toLoc O D.K (k + k + 1)) (𝔠.loc O (k + k + 1)) (𝔠.all O (k + k + 1) S) z := by
    have := (U.smooth.mono hN.prime (le_sup_left.trans hN.ge) hN.le).sup
      (le_sup_right.trans hzloc : 𝔠.ideal O (uL O D.K (k + k + 1)) ≤ _)
    rwa [FlaggedLoci.map_ideal] at this
  obtain ⟨u', hu', H'⟩ := Sg.exists_tan
  obtain ⟨d₀, hd₀, hd₀e⟩ := H' (mkₐ O z) (fun x m => hzall m) e he
  haveI := isLocalHom_pair (mkₐ O z) hd₀
  set Φ₀ := pair (mkₐ O z) hd₀ with hΦ₀
  haveI : IsLocalHom Φ₀.toRingHom := ⟨fun x h => IsLocalHom.map_nonunit (f := Φ₀) x h⟩
  haveI := isLocalHom_scale (O := O) (mkₐ O z u')
  haveI : IsLocalHom (scale (O := O) (mkₐ O z u')).toRingHom :=
    ⟨fun x h => IsLocalHom.map_nonunit (f := scale (O := O) (mkₐ O z u')) x h⟩
  have e0 : Φ₀.comp (toLoc O D.K (k + k + 1)) = (scale (mkₐ O z u')).comp Φe := AlgHom.ext fun x => TrivSqZeroExt.ext
    (by simp [hΦ₀, hΦe, hg]) (by simpa [hΦ₀, hΦe] using hd₀e x)
  haveI := isLocalHom_scale (O := O) (mkₐ O z u' * g u)
  haveI : IsLocalHom (Φ₀.comp (subMap O D.K (k + k + 1) (st k s) k)) := isLocalHom_algHom_comp _ _
  haveI : IsLocalHom ((Φ₀.comp (subMap O D.K (k + k + 1) (st k s) k)).comp (toLoc O D.K k)) := isLocalHom_algHom_comp _ _
  haveI : IsLocalHom ((scale (O := O) (mkₐ O z u' * g u)).comp (Φd.comp (toLoc O D.K k))) := isLocalHom_algHom_comp _ _
  have key : (Φ₀.comp (subMap O D.K (k + k + 1) (st k s) k)).comp (toLoc O D.K k) =
      (scale (mkₐ O z u' * g u)).comp (Φd.comp (toLoc O D.K k)) := loc_ext _ _ (by
    rw [AlgHom.coe_comp, AlgHom.coe_comp (scale _), ← map_map, ← map_map, eA, AlgHom.coe_comp Φ₀, map_toLoc, ← map_map,
      show (uS O D.K k).toLoc.map (subMap O D.K (k + k + 1) (st k s) k) = (uS O D.K (k + k + 1)).toLoc.sub (st k s) k from
        congrArg Sol.toLoc (map_subMap hcut),
      show ((uS O D.K (k + k + 1)).toLoc.sub (st k s) k).map Φ₀ = _ from map_sub Φ₀.toRingHom _ _ _, ← map_toLoc, map_map,
      show (Φ₀.toRingHom : _ → _) ∘ toLoc O D.K (k + k + 1) = (scale (O := O) (mkₐ O z u')).toRingHom ∘ Φe from
        funext (AlgHom.congr_fun e0), ← map_map, ← map_sub, es, map_map]
    exact congrArg A₀.map (funext (AlgHom.congr_fun (scale_scale _ _))))
  have key' (a) : d₀ (subMap O D.K (k + k + 1) (st k s) k (toLoc O D.K k a)) = mkₐ O z u' * g u * d (toLoc O D.K k a) := by
    simpa [hΦ₀, hΦd] using congrArg TrivSqZeroExt.snd (AlgHom.congr_fun key a)
  set c₀ := mkₐ O z u' * g u with hc₀
  have hd₁ : c₀ • d - d₀ ∘ₗ (subMap O D.K (k + k + 1) (st k s) k).toLinearMap ∈
      Tan ((mkₐ O z).comp ((Cut.half k s).constituentSubMap O _)) (sols O k S ∪ Set.range (toLoc O D.K k)) := by
    refine ⟨fun x y => ?_, ?_⟩
    · show c₀ * d (x * y) - d₀ (subMap O D.K (k + k + 1) (st k s) k (x * y)) =
        mkₐ O z (subMap O D.K (k + k + 1) (st k s) k x) * (c₀ * d y - d₀ (subMap O D.K (k + k + 1) (st k s) k y)) +
          mkₐ O z (subMap O D.K (k + k + 1) (st k s) k y) * (c₀ * d x - d₀ (subMap O D.K (k + k + 1) (st k s) k x))
      rw [map_mul (subMap O D.K (k + k + 1) (st k s) k), hd₀.1, hd.1, AlgHom.comp_apply, AlgHom.comp_apply]
      ring
    · rintro r (m | ⟨a, rfl⟩)
      · have m' : r ∈ (RankInduction₂.blk D b).all O k S := Ideal.mem_sup_left m
        show c₀ * d r - d₀ (subMap O D.K (k + k + 1) (st k s) k r) = 0
        rw [hd.2 r m', hd₀.2 _ (hall m'), mul_zero, sub_zero]
      · show c₀ * d (toLoc O D.K k a) - d₀ (subMap O D.K (k + k + 1) (st k s) k (toLoc O D.K k a)) = 0
        rw [key', sub_self]
  obtain ⟨u'', hu'', d'', hd'', hd''e⟩ := hl z hN.prime
    (le_trans (tIdeal_le 𝔠 (by cases s <;> simp [Cut.edge, h𝔠, tc, tied₀]) S) hN.ge) hN.le _ hd₁ 0 (zero_mem _)
  refine ⟨mkₐ O z u'' • d₀ + d'', ⟨?_, ?_⟩, mkₐ O z u'' * c₀, mul_ne_zero ?_ (mul_ne_zero ?_ ?_), fun a => ?_⟩
  · exact fun x y => by simp [hd₀.1, hd''.1]; ring
  · intro r hr
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hr
    have : 𝔠.ideal O (uS O D.K (k + k + 1)).toLoc ≤ RingHom.ker (pair (mkₐ O z) hd'') := by
      rw [← FlaggedLoci.map_ideal, Ideal.map_le_iff_le_comap]
      exact fun a m => pair_zero _ hd'' (eq_zero_iff_mem.2 (hzloc (Ideal.mem_sup_right m))) (hd''.2 _ (.inr ⟨a, rfl⟩))
    have hy' : d'' y = 0 := by simpa using congrArg TrivSqZeroExt.snd (RingHom.mem_ker.1 (this hy))
    simp [hd₀.2 (x + y) hr, hd''.2 x (.inl hx), hy']
  · exact fun m => hu'' (hN.le (eq_zero_iff_mem.1 m))
  · exact fun m => hu' (eq_zero_iff_mem.1 m)
  · exact fun m => hu (Ideal.mem_comap.2 (eq_zero_iff_mem.1 (show mkₐ O z (toLoc O D.K (k + k + 1) u) = 0 from m)))
  · have := hd''e a
    show mkₐ O z u'' * d₀ (subMap O D.K (k + k + 1) (st k s) k a) + d'' ((Cut.half k s).constituentSubMap O _ a) = _
    rw [this]
    show _ + mkₐ O z u'' * (c₀ * d a - d₀ (subMap O D.K (k + k + 1) (st k s) k a)) = _
    ring

theorem half_locus (U : IsUnobstructed₃ 𝔶 S) (U₁ : IsUnobstructed₃ (RankInduction₂.summand 𝔶 (st k s) k) S) (hl : Linked O k s S 𝔶) (h : b + 2 * D.b ≤ k)
    (hge : (RankInduction₂.blk D b).locus (RankInduction₂.summand 𝔶 (st k s) k) S ≤ RankInduction₂.summand ((tc s D k b).locus 𝔶 S) (st k s) k) :
    RankInduction₂.summand ((tc s D k b).locus 𝔶 S) (st k s) k = (RankInduction₂.blk D b).locus (RankInduction₂.summand 𝔶 (st k s) k) S := by
  have hAt := U.at_of_std (std s h)
  have hN := U.nice hAt
  haveI := hN.prime
  have hst₁ : (RankInduction₂.blk D b).Std k b := ⟨fun _ _ _ => rfl, fun v hv => absurd hv (Set.notMem_empty v)⟩
  have hAt₁ := U₁.at_of_std hst₁
  set z := (tc s D k b).locus 𝔶 S with hz
  have sh_inj {i j : Fin (k + 1)} (e : (sh (st k s) i : Fin (k + k + 1 + 1)) = sh (st k s) j) : i = j := by
    rw [sh_st, sh_st] at e; exact pos_inj.1 e
  have av : (uS O D.K k).Avoids O 1 (RankInduction₂.summand z (st k s) k) := fun v i j ne => by
    obtain ⟨g, hg⟩ := hN.avoids v (fun e => ne (sh_inj e))
    refine ⟨g, fun m => hg ?_⟩
    have e (i) : subMap O D.K (k + k + 1) (st k s) k ((uS O D.K k).δ v g i) = (uS O D.K (k + k + 1)).δ v g (sh (st k s) i) := by
      have := congrArg (fun P => P.δ v g i) (map_subMap (O := O) (D := D) (st_le (k := k) s))
      exact this
    simpa [Ideal.mem_comap, e] using m
  have N₁ : Nice ((RankInduction₂.blk D b).locus (RankInduction₂.summand 𝔶 (st k s) k) S) (RankInduction₂.summand z (st k s) k) (RankInduction₂.summand 𝔶 (st k s) k) :=
    ⟨Ideal.IsPrime.comap _, hge, Ideal.comap_mono hN.le, av⟩
  have N₂ : Nice ((RankInduction₂.blk D b).all O k S) (RankInduction₂.summand z (st k s) k) (RankInduction₂.summand 𝔶 (st k s) k) :=
    ⟨N₁.prime, (U₁.nice hAt₁).ge.trans hge, N₁.le, av⟩
  have hall : (RankInduction₂.blk D b).all O k S ≤ RankInduction₂.summand ((tc s D k b).all O (k + k + 1) S) (st k s) k := by
    rw [← shift_eq s]
    refine Cond.all_le_summand (st_le s) fun j hj m => ?_
    cases s <;> simp [ends, st, tc, tied₀] at m ⊢ <;> omega
  have s₁ := U₁.smoothAt hAt₁ N₂
  have s₀ := U.smoothAt hAt hN
  rw [FlaggedLoci.coef_neg id] at s₁ s₀
  have sm : SmoothAt (subMap O D.K (k + k + 1) (st k s) k) ((RankInduction₂.blk D b).all O k S) ((tc s D k b).all O _ S) z := by
    refine SmoothAt.of_tan (g := Algebra.ofId O _) (𝔟 := ⊥) ?_ s₁ hall fun d hd => ?_
    · rwa [show (subMap O D.K (k + k + 1) (st k s) k).comp (Algebra.ofId O _) = Algebra.ofId O _ from AlgHom.ext fun x => AlgHom.commutes _ x]
    · exact half_tan s U hl h z hz d ⟨hd.1, fun r m => hd.2 r (.inl m)⟩
  have := sm.comap_sat
  rwa [U.sat_eq hAt ⟨hN.prime, le_rfl, hN.le, hN.avoids⟩, U₁.sat_eq hAt₁ N₁] at this

end ArtinAllFieldsProofs.DualNumberChain
