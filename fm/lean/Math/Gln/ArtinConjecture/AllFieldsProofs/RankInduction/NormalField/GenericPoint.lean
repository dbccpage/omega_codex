import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalField.Block
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalField.TorsionFree
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace ArtinAllFieldsProofs.DualNumberNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
open scoped ArtinAllFields.EF.RankInduction₂.Summands₂

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem data_w' (n : ℕ) : data O D.K n (uT O D.K n).w = (uS O D.K n).w := congrArg (·.w) (map_data (O := O) (F := D.K) (n := n))

theorem map_epow' {A B : Type} [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] (f : A →ₐ[O] B) (g : D.K.G) (h : ℤ) :
    f (epow O g h) = epow O g h := f.commutes _

section err
variable {R U : Type} [CommRing R] [CommRing U] {w : R} {I : ℕ → Ideal R} {J : Ideal R} {f : R →+* U} {G : ℕ → Ideal U}
  {Y : Ideal U} {m : ℕ}

theorem err_zero (iR : IsRibbon w I J) (gR : IsRibbon (f w) G Y) (l : I m ≤ (G m).comap f) {r : R} (hr : r ∈ I (m + 1))
    (hfr : f r ∈ G (m + 1)) (b : U) : Err w I f G m r 0 b := by
  intro u s hs
  have ws : w * s ∈ I (m + 1) := by
    have := sub_mem (Ideal.mul_mem_left _ u hr) hs
    convert this using 1; ring
  have s_mem : s ∈ I m := (iR.mul m s).1 ws
  have : f (u * r - w * s) ∈ G (m + 1) := by
    rw [map_sub, map_mul, map_mul]
    exact sub_mem (Ideal.mul_mem_left _ _ hfr) ((gR.mul m (f s)).2 (l s_mem))
  show b * f (u * r - w * s) - 0 * f u * f w ^ m ∈ G (m + 1)
  rw [zero_mul, zero_mul, sub_zero]
  exact Ideal.mul_mem_left _ _ this

theorem err_w (iR : IsRibbon w I J) (gR : IsRibbon (f w) G Y) (l : I m ≤ (G m).comap f) (b : U) : Err w I f G m w 0 b := by
  intro u s hs
  have : u - s ∈ I m := (iR.mul m _).1 (by convert hs using 1; ring)
  show b * f (u * w - w * s) - 0 * f u * f w ^ m ∈ G (m + 1)
  rw [zero_mul, zero_mul, sub_zero]
  refine Ideal.mul_mem_left _ _ ?_
  have := (gR.mul m (f (u - s))).2 (l this)
  convert this using 1; simp only [map_sub, map_mul]; ring

theorem err_cross (iR : IsRibbon w I J) (gR : IsRibbon (f w) G Y) (e : Y.comap f = J) {r : R} (hr : r ∈ I 1) {a b a' b' : U}
    (h : Err w I f G m r a b) (h' : Err w I f G m r a' b') : b * a' - b' * a ∈ Y := by
  obtain ⟨u, hu, s, hs⟩ := iR.flat (m + 1) r hr
  have fu : f u ∉ Y := fun k => hu (by rw [← e]; exact k)
  have k := sub_mem (Ideal.mul_mem_left _ b' (h u s hs)) (Ideal.mul_mem_left _ b (h' u s hs))
  have k2 : f w ^ m * ((b * a' - b' * a) * f u) ∈ G (m + 1) := by
    convert k using 1; ring
  have := (gR.pow_mul m 1 _).1 k2
  rw [gR.one] at this
  exact (gR.prime.mem_or_mem this).resolve_right fu
end err

theorem blk_map_comp {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (P : Blk D R) (f : R →+* R') (g : R' →+* R'') :
    (P.map f).map g = P.map (g.comp f) := by
  ext <;> simp [Blk.map]

theorem blk_map_f {R R' : Type} [CommRing R] [CommRing R'] (P : Blk D R) (f : R →+* R') (v : DistinguishedWildPrimes D) (g : Dec v.1.1) :
    (P.map f).f v g = f (P.f v g) := by
  simp [Blk.f, Blk.map, Matrix.trace, map_sum, map_sub]

theorem blockFunction_mem_ordinary_of_inertia {𝔩 : Ideal (𝔹 O D)} (U : Uniserial 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1)
    (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : (uB O D).f v g ∈ ordinaryBlockComponent O D := by
  rw [U.ordinaryBlockComponent_eq γ hγ]
  exact le_sat U.prime (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v, Or.inl ⟨g, rfl⟩⟩)))

theorem delta_sub_epow_mem_blocks (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N) (h : ℤ) (hw : (blk D 0).wt v i = some h)
    (hg : g.1.1 ∈ v.1.1.place.I) : (uB O D).δ v g i - epow O g.1 h ∈ blks O D := by
  simp only [blks, Submodule.mem_iInf]
  intro B _ _ _ f _ hb
  rw [RingHom.mem_ker, map_sub, map_epow']
  have := hb.wt v g i h hw hg
  simp only [Blk.map_δ] at this
  rw [this, sub_self]

theorem charZero_quot {n : ℕ} {Y : Ideal (𝒰 O D.K n)} [Y.IsPrime] (hp : (p : 𝒰 O D.K n) ∉ Y) : CharZero (𝒰 O D.K n ⧸ Y) := by
  refine charZero_of_inj_zero fun k hk => ?_
  by_contra h0
  have hpR : ((p : ℕ) : 𝒰 O D.K n ⧸ Y) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Y), Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hp
  have ho : ((k : ℕ) : O) ≠ 0 := Nat.cast_ne_zero.2 h0
  have := algebraMap_ne_zero (O := O) hpR ho
  rw [map_natCast] at this
  exact this hk

theorem all_empty_le {n : ℕ} (S : D.K.Lev) : Cond.all O n {} S ≤ Cond.all O n (blk D 0) S := by
  refine sup_le_sup_left (Ideal.span_mono fun r hr => ?_) _
  cases hr with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h hh _ => simp at hh
  | zero j h => simp at h
  | cut v g i k h => simp [Across] at h
  | half v g i k h => simp at h
  | tie v g i k h => simp at h
  | modp a h => exact h.elim

variable {A : D.Cls} {𝔜 : Chain O A} {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} {V : ℕ → Ideal (𝔹 O D)}
  {𝔩 : Ideal (𝔹 O D)} {m : ℕ}

theorem exists_point (H : LadderSegmentFamilies 𝔜 I) (U : Uniserial 𝔩) (hV : IsLocal V 𝔩) (m0 : 0 < m)
    (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m)
    {α β : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → 𝔹 O D}
    (hE : Always A fun a n b S => ∀ v g, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g
      (blockMap O D n b (α v g)) (blockMap O D n b (β v g)))
    (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1) (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra O R) (_ : IsCNL R) (_ : IsLocalHom (algebraMap O R))
      (j : 𝔹 O D →ₐ[O] R) (_ : IsLocalHom j) (φ : 𝔹 O D →ₐ[O] DualNumber R) (K : R),
      RingHom.ker j = ordinaryBlockComponent O D ∧ (∀ x, (φ x).fst = j x) ∧ blks O D ≤ RingHom.ker φ ∧ (φ (uB O D).w).snd = 0 ∧
      K ≠ 0 ∧ (p : R) ≠ 0 ∧ ∀ v g, (φ ((uB O D).f v g)).snd * j (β v g) = K * j (α v g) := by
  classical
  have seg : IsSeg D 0 (2 * D.b) 0 := ⟨dvd_zero _, dvd_refl _, dvd_zero _, by omega⟩
  obtain ⟨S, hfam, hModuleSystemIntoStatement, hEE, homologyRelations, hU, hlev⟩ := ((H.family seg).and ((hm seg).and ((hE seg).and
    ((H.rels_le (m + 1) seg).and (((𝔜.base 0 (2 * D.b)).eventually_isUnobstructed.filter_mono high_le).and
      (far_isLevel.filter_mono high_le)))))).exists
  set n := 2 * D.b with hn
  set 𝔶 := 𝔜.pt 0 n
  set Y := (blk D 0).locus 𝔶 S with hY
  have std : (blk D 0).Std n 0 := ⟨fun _ _ _ => rfl, fun v hv => by simp [RankInduction₂.blk] at hv⟩
  have at_ := hU.at_of_std std
  have nice := hU.nice at_
  haveI Yp : Y.IsPrime := nice.prime
  haveI : IsCNL (𝒰 O D.K n ⧸ Y) := hU.isCompleteNoetherianLocal_locus at_
  haveI : Nontrivial (𝒰 O D.K n ⧸ Y) := Ideal.Quotient.nontrivial_iff.2 Yp.ne_top
  have p_notin : (p : 𝒰 O D.K n) ∉ Y := fun h => by simpa [RankInduction₂.blk] using (hU.p_mem at_).1 h
  have t_notin : ∀ j, (uS O D.K n).t j ∉ Y := fun j h => by simpa [RankInduction₂.blk] using (hU.t_mem at_ j).1 h
  set G := galois V 𝔶 0 S with hG
  have gR : IsRibbon (uS O D.K n).w G Y := hV.ribbon hU (by omega)
  have gR' : IsRibbon ((data O D.K n).toRingHom (uT O D.K n).w) G Y := by
    show IsRibbon (data O D.K n (uT O D.K n).w) G Y
    rw [data_w']; exact gR
  set II := I 0 n 0 S with hII
  have iR : IsRibbon (uT O D.K n).w II (hecke Y) := hfam.toIsRibbon
  have l : II m ≤ (G m).comap (data O D.K n).toRingHom := hModuleSystemIntoStatement
  haveI : IsNoetherianRing (𝕋 O D.K n ⧸ II (m + 1)) := hfam.noeth _
  have solsY : sols O n S ≤ Y := le_trans le_sup_left nice.ge
  have btriG : ∀ k, blockTriangularIdeal O D n 0 S ≤ G k := fun k => le_trans le_sup_left (le_sat Yp)
  have VG : ∀ k, (V k).map (blockMap O D n 0) ≤ G k := fun k => le_trans le_sup_right (le_sat Yp)
  haveI : IsNoetherianRing (𝒰 O D.K n ⧸ G (m + 1)) := by
    haveI := hU.smooth.isCompleteNoetherianLocal_quotient₄
    have l' : sols O n S ≤ G (m + 1) := le_trans le_sup_left (btriG (m + 1))
    exact isNoetherianRing_of_surjective _ _ (Ideal.Quotient.factor l') (Ideal.Quotient.factor_surjective l')
  obtain ⟨b0, hb0, ν, hν⟩ := iR.exists_err gR' rfl l
  set g0 : 𝕋 O D.K n →ₐ[O] 𝒰 O D.K n ⧸ Y := (Ideal.Quotient.mkₐ O Y).comp (data O D.K n) with hg0
  have hker : RingHom.ker g0 = hecke Y := by
    ext x; simp [g0, Ideal.Quotient.eq_zero_iff_mem]
  have : IsLocalHom (Ideal.Quotient.mkₐ O Y) := FlaggedLoci.local_mk Y
  have : IsLocalHom g0 := ⟨fun x hx => isUnit_of_map_unit (data O D.K n) x (isUnit_of_map_unit (Ideal.Quotient.mkₐ O Y) _ hx)⟩
  have : IsNoetherianRing (𝕋 O D.K n ⧸ RingHom.ker g0) := by rw [hker, ← iR.one]; exact hfam.noeth 1
  have : CharZero (𝒰 O D.K n ⧸ Y) := charZero_quot p_notin
  let ν' : RingHom.ker g0 →ₛₗ[g0.toRingHom] 𝒰 O D.K n ⧸ Y :=
    { toFun := fun r => ν ⟨r.1, hker ▸ r.2⟩
      map_add' := fun x y => ν.map_add ⟨x.1, hker ▸ x.2⟩ ⟨y.1, hker ▸ y.2⟩
      map_smul' := fun c x => ν.map_smulₛₗ c ⟨x.1, hker ▸ x.2⟩ }
  obtain ⟨d, hd, u, hu, hdu⟩ := exists_tan_of_normal g0 ν'
  have dν : ∀ r (h : r ∈ hecke Y), d r = u * ν ⟨r, h⟩ := fun r h => hdu ⟨r, hker ▸ h⟩
  have inY : ∀ {r}, r ∈ II 1 → r ∈ hecke Y := fun h => by rw [← iR.one]; exact h
  have zero_of : ∀ r, r ∈ II (m + 1) → data O D.K n r ∈ G (m + 1) → d r = 0 := by
    intro r hr hdr
    have h1 : r ∈ hecke Y := inY (iR.anti (by omega) hr)
    rw [dν r h1, (hν ⟨r, h1⟩ 0).1 (err_zero iR gR' l hr hdr b0), map_zero, mul_zero]
  have hdrels : d ∈ Tan ((Ideal.Quotient.mkₐ O Y).comp (data O D.K n)) ↑(rels O D n S) :=
    ⟨hd.1, fun r hr => zero_of r (homologyRelations hr) (btriG _ (rels_le (b := 0) hr))⟩
  have Nemp : Nice (Cond.all O n {} S) Y 𝔶 := { nice with ge := le_trans (all_empty_le S) nice.ge }
  obtain ⟨u', hu', d', hd', -, hd'u⟩ := (𝔜.base 0 n).exists_galois hlev.1 Nemp p_notin t_notin hdrels
  set ψ := dualHom (Ideal.Quotient.mkₐ O Y) d' hd' with hψ
  have ψfst : ∀ x, (ψ x).fst = Ideal.Quotient.mk Y x := fun x => dualHom_fst _ _ hd' x
  have ψsnd : ∀ x, (ψ x).snd = d' x := fun x => dualHom_snd _ _ hd' x
  have : IsLocalHom ψ := ⟨fun x hx => by
    have := (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hx)
    rw [ψfst] at this
    exact isUnit_of_map_unit (Ideal.Quotient.mkₐ O Y) x this⟩
  have ψ0 : ∀ x, Ideal.Quotient.mk Y x = 0 → d' x = 0 → ψ x = 0 := fun x h1 h2 => by
    ext
    · rw [ψfst, h1]; rfl
    · rw [ψsnd, h2]; rfl
  have hs : IsSol S ((uS O D.K n).map ψ) := (sols_le_ker ψ).1 fun x hx =>
    ψ0 x (Ideal.Quotient.eq_zero_iff_mem.2 (solsY hx)) (hd'.2 x hx)
  have bMblk : (uB O D).map (blockMap O D n 0) = (uS O D.K n).toLoc.block D 0 := map_blockMap (by omega)
  have hwt : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N) (h : ℤ), (RankInduction₂.blk D 0).wt v i = some h → g.1.1 ∈ v.1.1.place.I →
      ((uS O D.K n).map ψ).δ v g i = epow O g.1 h := by
    intro v g i h hw hg
    have hx0 : Ideal.Quotient.mk Y ((uS O D.K n).δ v g i - epow O g.1 h) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact nice.ge (Ideal.mem_sup_right (Ideal.subset_span
        (Cond.Eqn.wt (𝔠 := RankInduction₂.blk D 0) (P := (uS O D.K n).toLoc) v.1 g i h hw hg)))
    have hdata : data O D.K n ((uT O D.K n).δ v g i - epow O g.1 h) = (uS O D.K n).δ v g i - epow O g.1 h := by
      rw [map_sub, map_epow']; congr 1
      exact congrArg (fun P : Dat D.K n _ => P.δ v g i) (map_data (O := O) (F := D.K) (n := n))
    have hy : (uT O D.K n).δ v g i - epow O g.1 h ∈ II (m + 1) :=
      hfam.ge (m + 1) (Ideal.mem_sup_right (Ideal.subset_span ⟨v.1, g, i, h, hw, hg, rfl⟩))
    have hyG : data O D.K n ((uT O D.K n).δ v g i - epow O g.1 h) ∈ G (m + 1) := by
      rw [hdata]
      have e : blockMap O D n 0 ((uB O D).δ v g i - epow O g.1 h) = (uS O D.K n).δ v g i - epow O g.1 h := by
        rw [map_sub, map_epow']
        have := congrArg (fun P : Blk D _ => P.δ v g i) bMblk
        simp only [Blk.map_δ] at this
        rw [this]; simp [Loc.block, sh_zero]
      rw [← e]
      exact VG _ (Ideal.mem_map_of_mem _ (hV.ge (m + 1) (delta_sub_epow_mem_blocks v g i h hw hg)))
    have hd'x : d' ((uS O D.K n).δ v g i - epow O g.1 h) = 0 := by
      rw [← hdata, hd'u, zero_of _ hy hyG, mul_zero]
    have := ψ0 _ hx0 hd'x
    rw [map_sub, map_epow', sub_eq_zero] at this
    simpa using this
  set φ : 𝔹 O D →ₐ[O] DualNumber (𝒰 O D.K n ⧸ Y) := ψ.comp (blockMap O D n 0) with hφ
  have : IsLocalHom φ := ⟨fun x hx => isUnit_of_map_unit (blockMap O D n 0) x (isUnit_of_map_unit ψ _ hx)⟩
  have mapφ : (uB O D).map φ = ((uS O D.K n).map ψ).toLoc.block D 0 := by
    rw [Sol.map_toLoc]
    have e1 : (uB O D).map φ = ((uB O D).map (blockMap O D n 0)).map ψ := by
      ext <;> simp [Blk.map, Matrix.map_map, φ]
    rw [e1, bMblk]
    exact block_map (uS O D.K n).toLoc ψ.toRingHom 0
  have hblk : blks O D ≤ RingHom.ker φ := (blks_le_ker_iff_isBlk φ).2 (mapφ ▸ isBlk_block hs hwt)
  have hcomap : Y.comap (blockMap O D n 0) = ordinaryBlockComponent O D :=
    hU.comap_blockMap (by omega) std (by simp [RankInduction₂.blk]) (fun v _ j hj => by simp [RankInduction₂.blk] at hj)
  have bMw : blockMap O D n 0 (uB O D).w = (uS O D.K n).w := by
    have := congrArg (fun P : Blk D _ => P.w) bMblk
    simpa [Loc.block] using this
  have wI : (uT O D.K n).w ∈ hecke Y := by
    have := (iR.mul 0 1).2 (by rw [iR.zero]; trivial)
    rw [mul_one] at this; exact inY this
  have φw : (φ (uB O D).w).snd = 0 := by
    show (ψ (blockMap O D n 0 (uB O D).w)).snd = 0
    rw [bMw, ψsnd, ← data_w', hd'u, dν _ wI, (hν ⟨_, wI⟩ 0).1 (err_w iR gR' l b0), map_zero, mul_zero, mul_zero]
  have hf : ∀ v g, (φ ((uB O D).f v g)).snd * Ideal.Quotient.mk Y (blockMap O D n 0 (β v g)) =
      (u' * u * Ideal.Quotient.mk Y b0) * Ideal.Quotient.mk Y (blockMap O D n 0 (α v g)) := by
    intro v g
    set P := (uS O D.K n).map ψ with hP
    have hJ : IsUnit (toMat P.t (P.j v.1).y).det := by
      refine isUnit_det_frame _ _ fun i k => ?_
      have e : ((P.j v.1).y - 1) i k = ψ ((((uS O D.K n).j v.1).y - 1) i k) := by
        simp only [P, Sol.map_j, El.map_y, Matrix.sub_apply, Matrix.map_apply, map_sub]
        congr 1; by_cases h : i = k <;> simp [h, Matrix.one_apply]
      rw [e]
      exact (mem_maximalIdeal _).2 fun hu =>
        (mem_maximalIdeal _).1 (Rep.universalSolution_coord_mem_maximalIdeal (O := O) (.j v.1 (.y i k))) (isUnit_of_map_unit ψ _ hu)
    have htr : (P.mat g.1).trace = (P.c v.1 g).y.trace := trace_mat_eq hs v.1 g hJ
    have m1 : P.mat g.1 = ((uS O D.K n).mat g.1).map ψ := by
      show toMat (ψ ∘ (uS O D.K n).t) (((uS O D.K n).x g.1).y.map ψ) = (toMat (uS O D.K n).t ((uS O D.K n).x g.1).y).map ψ
      exact (map_toMat _ ψ.toRingHom _).symm
    have trmap : ∀ M : Mat n (𝒰 O D.K n), ψ M.trace = (M.map ψ).trace := fun M => by
      simp [Matrix.trace, map_sum]
    have e1 : ψ (blockMap O D n 0 ((uB O D).f v g)) = ((P.toLoc).block D 0).f v g := by
      rw [← mapφ]; exact (blk_map_f (uB O D) φ.toRingHom v g).symm
    have e2 : ψ (data O D.K n ((uT O D.K n).f S v g)) = (P.mat g.1).trace - ∑ i, P.δ v.1 g i := by
      have h0 := ψ0 _ (Ideal.Quotient.eq_zero_iff_mem.2 (solsY (data_T S g.1))) (hd'.2 _ (data_T S g.1))
      rw [map_sub, sub_eq_zero] at h0
      have hδ : ∀ i, data O D.K n ((uT O D.K n).δ v.1 g i) = (uS O D.K n).δ v.1 g i := fun i =>
        congrArg (fun Q : Dat D.K n _ => Q.δ v.1 g i) (map_data (O := O) (F := D.K) (n := n))
      simp only [Dat.f, map_sub, map_sum, h0, hδ, m1, ← trmap]
      rfl
    have key : ψ (blockMap O D n 0 ((uB O D).f v g)) = ψ (data O D.K n ((uT O D.K n).f S v g)) := by
      rw [e1, e2, htr]
      simp only [Blk.f]
      rw [trace_block]
      congr 1
      simp [Loc.block, sh_zero]
      rfl
    have hfB : (uB O D).f v g ∈ ordinaryBlockComponent O D := blockFunction_mem_ordinary_of_inertia U γ hγ v g
    have hfT : (uT O D.K n).f S v g ∈ hecke Y := by
      show data O D.K n ((uT O D.K n).f S v g) ∈ Y
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← ψfst, ← key, ψfst, Ideal.Quotient.eq_zero_iff_mem]
      rw [← hcomap] at hfB; exact hfB
    obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective (ν ⟨_, hfT⟩)
    have h1 := (hν ⟨_, hfT⟩ a0).2 ha0.symm
    have h2 := hEE v g
    have cr := err_cross iR gR' rfl (by rw [iR.one]; exact hfT) h1 h2
    have snd_eq : (φ ((uB O D).f v g)).snd = u' * (u * Ideal.Quotient.mk Y a0) := by
      show (ψ (blockMap O D n 0 ((uB O D).f v g))).snd = _
      rw [key, ψsnd, hd'u, dν _ hfT, ha0]
    rw [snd_eq]
    have := Ideal.Quotient.eq_zero_iff_mem.2 cr
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    linear_combination -(u' * u) * this
  refine ⟨𝒰 O D.K n ⧸ Y, inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    (Ideal.Quotient.mkₐ O Y).comp (blockMap O D n 0), ?_, φ, u' * u * Ideal.Quotient.mk Y b0, ?_, fun x => ψfst _, hblk, φw,
    ?_, ?_, fun v g => hf v g⟩
  · exact ⟨fun a h => (AnalyticLocalRing.loc (O := O) (B := 𝒰 O D.K n)).1 a (isUnit_of_map_unit (Ideal.Quotient.mkₐ O Y) _ h)⟩
  · exact ⟨fun x hx => isUnit_of_map_unit (blockMap O D n 0) x (isUnit_of_map_unit (Ideal.Quotient.mkₐ O Y) _ hx)⟩
  · ext x
    rw [RingHom.mem_ker, ← hcomap, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    rfl
  · exact mul_ne_zero (mul_ne_zero hu' hu) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  · rw [← map_natCast (Ideal.Quotient.mk Y), Ne, Ideal.Quotient.eq_zero_iff_mem]; exact p_notin

end ArtinAllFieldsProofs.DualNumberNormalField
