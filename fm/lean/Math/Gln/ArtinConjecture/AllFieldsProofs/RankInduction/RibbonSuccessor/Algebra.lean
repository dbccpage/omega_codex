import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalError

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonSuccessorAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing Ideal.Quotient

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

theorem tan_span {L R : Type} [CommRing L] [Algebra O L] [CommRing R] [Algebra O R] {f : L →ₐ[O] R} {s : Set L} {d : L →ₗ[O] R}
    (hd : d ∈ Tan f s) {G : Set L} (hG : ∀ a ∈ G, f a = 0 ∧ d a = 0) {a : L} (ha : a ∈ Ideal.span G) : f a = 0 ∧ d a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => simp
  | add x y _ _ hx hy => exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩
  | smul c x _ hx =>
    exact ⟨by rw [smul_eq_mul, map_mul, hx.1, mul_zero], by rw [smul_eq_mul, hd.1, hx.1, hx.2]; simp⟩

theorem all_empty_le (𝔠 : Cond D.K) : Cond.all O n {} S ≤ 𝔠.all O n S := by
  refine sup_le_sup_left ?_ _
  refine Ideal.span_le.2 ?_
  intro r hr
  refine Ideal.subset_span ?_
  cases hr with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h e => cases e
  | zero j h => exact h.elim
  | cut v g i k h => obtain ⟨j, hj, _⟩ := h; exact hj.elim
  | half v g i k h => exact h.elim
  | tie v g i k h => exact h.elim
  | modp a h => exact h.elim

theorem data_w : data O D.K n (uT O D.K n).w = (uS O D.K n).w :=
  congrArg (fun P : Dat D.K n (𝒰 O D.K n) => P.w) map_data

theorem data_δ (v : WildPrime D.K) (g : Dec v.1) (i : Fin (n + 1)) :
    data O D.K n ((uT O D.K n).δ v g i) = (uS O D.K n).δ v g i :=
  congrArg (fun P : Dat D.K n (𝒰 O D.K n) => P.δ v g i) map_data

theorem delta_sub_epow_mem_blocks_of_wt (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N) {h : ℤ} (e : (RankInduction₂.blk D 0).wt v i = some h)
    (hg : g.1.1 ∈ v.1.1.place.I) : (uB O D).δ v g i - epow O g.1 h ∈ blks O D := by
  simp only [blks, Ideal.mem_iInf]
  intro B _ _ _ f _ hf
  have := hf.wt v g i h e hg
  simp only [Blk.map_δ] at this
  rw [RingHom.mem_ker, map_sub, this]
  simp [epow]

theorem blockFunction_mem_ordinaryBlockIdeal (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : (uB O D).f v g ∈ ordinaryBlockComponent O D := by
  have hX : ∀ i : BlockCoordinate D, Ser.X O i ∈ maximalIdeal (𝔹 O D) := Ser.X_mem
  have hb : blks O D ≤ maximalIdeal (𝔹 O D) := le_maximalIdeal fun e => by
    have : IsCNL (𝔹 O D ⧸ blks O D) := inferInstance
    have := (maximalIdeal (𝔹 O D ⧸ blks O D)).ne_top_iff_one.1 (maximalIdeal.isMaximal _).ne_top
    exact this (by have h1 : (1 : 𝔹 O D ⧸ blks O D) = 0 := (Ideal.Quotient.eq_zero_iff_mem (a := (1 : 𝔹 O D))).2 (e ▸ Submodule.mem_top)
                   rw [h1]; exact zero_mem _)
  have hw : (uB O D).w ∈ maximalIdeal (𝔹 O D) := hX .w
  have hne : (1 : 𝔹 O D) ∉ ordinaryBlockIdeal O D ⊔ Ideal.span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k} := by
    intro h
    refine (maximalIdeal.isMaximal (𝔹 O D)).ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    refine (sup_le (sup_le hb (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)) h
    · rintro r (rfl | ⟨v, g, i, k, ⟨ho, rfl⟩ | rfl⟩)
      · exact hw
      · rcases eq_or_ne i k with rfl | hik
        · exact absurd ho (by simp [Out])
        · simpa [uB, Blk.of, hik] using hX (.c v g i k)
      · simpa [uB, Blk.of] using sub_mem (hX (.c v g i i)) (hX (.δ v g i))
    · rintro r ⟨v, g, i, k, hik, rfl⟩
      simpa [uB, Blk.of, hik] using hX (.c v g i k)
  refine Ideal.subset_span ⟨1, hne, ?_⟩
  rw [one_mul, Blk.f, Matrix.trace, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ =>
    Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v, g, i, i, .inr rfl⟩))

theorem relWt_le (hle : b + 2 * D.b ≤ n) :
    relWt O n (RankInduction₂.blk D b) ≤ hecke ((blks O D).map (blockMap O D n b)) := by
  refine Ideal.span_le.2 ?_
  rintro r ⟨v, g, i, h, e, hg, rfl⟩
  simp only [RankInduction₂.blk] at e
  split at e
  · rename_i hc
    obtain ⟨hv, h1, h2⟩ := hc
    have hi : i.1 - b < D.N := by omega
    let v' : DistinguishedWildPrimes D := ⟨v, hv⟩
    let j : Fin D.N := ⟨i.1 - b, hi⟩
    have e' : (RankInduction₂.blk D 0).wt (v' : WildPrime D.K) j = some h := by
      simp only [RankInduction₂.blk]
      rw [if_pos ⟨hv, Nat.zero_le _, by simpa using j.2⟩]
      rw [← e]
      simp only [j, v', Nat.cast_zero, add_zero, Option.some.injEq, Nat.cast_sub h1]
      ring
    have hj : sh b j = i := by
      apply Fin.ext
      simp only [sh, j, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hd : blockMap O D n b ((uB O D).δ v' g j) = (uS O D.K n).δ v g i := by
      have := congrArg (fun P : Blk D (𝒰 O D.K n) => P.δ v' g j) (map_blockMap (O := O) hle)
      simp only [Blk.map_δ, Loc.block] at this
      rw [this, hj]
    show data O D.K n _ ∈ Ideal.map _ _
    have := Ideal.mem_map_of_mem (blockMap O D n b) (delta_sub_epow_mem_blocks_of_wt (O := O) v' g j e' hg)
    rw [map_sub, hd] at this
    rw [map_sub, data_δ]
    convert this using 2
    simp [epow]
  · cases e

theorem into_succ_at {𝔶 : Ideal (𝒰 O D.K n)} {I : ℕ → Ideal (𝕋 O D.K n)} {V : ℕ → Ideal (𝔹 O D)} {𝔩 : Ideal (𝔹 O D)}
    (hV : IsLocal V 𝔩) (hle : b + 2 * D.b ≤ n) (hB : IsBase A 𝔶) (hS : D.IsLevel A.set S) (U : IsUnobstructed₃ 𝔶 S)
    (F : IsFamily I 𝔶 b S) (homologyRelations : rels O D n S ≤ I (m + 1)) (hm : Into I V 𝔶 b S m)
    (hE : ∀ v g, ErrorRationalFunction I V 𝔶 b S m v g 0 1) : Into I V 𝔶 b S (m + 1) := by
  let Y := (RankInduction₂.blk D b).locus 𝔶 S
  let G := galois V 𝔶 b S
  let f : 𝕋 O D.K n →+* 𝒰 O D.K n := (data O D.K n).toRingHom
  let w := (uT O D.K n).w
  have hStd : (RankInduction₂.blk D b).Std n b := ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
  have hAt : (RankInduction₂.blk D b).At 𝔶 := U.at_of_std hStd
  have N : Nice ((RankInduction₂.blk D b).all O n S) Y 𝔶 := U.nice hAt
  have hY : Y.IsPrime := N.prime
  have hall : (RankInduction₂.blk D b).all O n S ≤ Y := N.ge
  have N₀ : Nice (Cond.all O n {} S) Y 𝔶 := ⟨N.prime, (all_empty_le _).trans hall, N.le, N.avoids⟩
  have h0 : (p : 𝒰 O D.K n) ∉ Y := fun h => (U.p_mem hAt).1 h
  have ht : ∀ j, (uS O D.K n).t j ∉ Y := fun j h => ((U.t_mem hAt j).1 h).elim
  have hfw : f w = (uS O D.K n).w := data_w
  have hG : IsRibbon (f w) G Y := hfw ▸ hV.ribbon U hle
  have hR : IsRibbon w I (Y.comap f) := F.toIsRibbon
  have l : I m ≤ (G m).comap f := hm
  have hgal : blockTriangularIdeal O D n b S ⊔ (V (m + 1)).map (blockMap O D n b) ≤ G (m + 1) := ArtinAllFields.EF.le_sat hY
  have hbtri : blockTriangularIdeal O D n b S ≤ G (m + 1) := le_sup_left.trans hgal
  have hsols : sols O n S ≤ G (m + 1) := le_trans le_sup_left hbtri
  have hwt : relWt O n (RankInduction₂.blk D b) ≤ (G (m + 1)).comap f := fun r hr =>
    hgal (Ideal.mem_sup_right (Ideal.map_mono (hV.ge (m + 1)) (relWt_le hle hr)))
  have : IsNoetherianRing (𝕋 O D.K n ⧸ I (m + 1)) := F.noeth _
  have : IsNoetherianRing (𝒰 O D.K n ⧸ G (m + 1)) :=
    isNoetherianRing_of_surjective _ _ (Ideal.Quotient.factor hsols) (Ideal.Quotient.factor_surjective hsols)
  obtain ⟨c, hc, ν, hν⟩ := hR.exists_err hG rfl l
  refine (hR.le_succ_iff hG rfl l).2 ?_
  have kill : ∀ r : Y.comap f, r.1 ∈ I (m + 1) → f r.1 ∈ G (m + 1) → ν r = 0 := by
    intro r h1 h2
    rw [← map_zero (Ideal.Quotient.mk Y), ← hν]
    intro u s hus
    have h3 : w * s ∈ I (m + 1) := by
      simpa using (I (m + 1)).sub_mem ((I (m + 1)).mul_mem_left u h1) hus
    have h4 : f s ∈ G m := l ((hR.mul m s).1 h3)
    have h5 : f (u * r.1 - w * s) ∈ G (m + 1) := by
      rw [map_sub, map_mul, map_mul]
      exact sub_mem ((G (m + 1)).mul_mem_left _ h2) ((hG.mul m _).2 h4)
    show c * f (u * r.1 - w * s) - 0 * f u * f w ^ m ∈ G (m + 1)
    rw [zero_mul, zero_mul, sub_zero]
    exact (G (m + 1)).mul_mem_left _ h5
  have killE : ∀ r : Y.comap f, Err w I f G m r.1 0 1 → ν r = 0 := by
    intro r h
    rw [← map_zero (Ideal.Quotient.mk Y), ← hν]
    intro u s hus
    have h5 : 1 * f (u * r.1 - w * s) - 0 * f u * f w ^ m ∈ G (m + 1) := h u s hus
    show c * f (u * r.1 - w * s) - 0 * f u * f w ^ m ∈ G (m + 1)
    rw [zero_mul, zero_mul, sub_zero] at h5 ⊢
    rw [one_mul] at h5
    exact (G (m + 1)).mul_mem_left _ h5
  have hwJ : w ∈ Y.comap f := by
    rw [Ideal.mem_comap, hfw]
    exact hall (Ideal.mem_sup_right (Ideal.subset_span .w))
  have killw : ν ⟨w, hwJ⟩ = 0 := by
    refine killE _ ?_
    intro u s hus
    have h3 : w * (u - s) ∈ I (m + 1) := by rw [mul_sub, mul_comm w u]; exact hus
    show 1 * f (u * w - w * s) - 0 * f u * f w ^ m ∈ G (m + 1)
    rw [zero_mul, zero_mul, sub_zero, one_mul, show u * w - w * s = w * (u - s) by ring, map_mul]
    exact (hG.mul m _).2 (l ((hR.mul m _).1 h3))
  have : IsCNL (𝒰 O D.K n ⧸ Y) := U.isCompleteNoetherianLocal_locus hAt
  have : IsDomain (𝒰 O D.K n ⧸ Y) := (Ideal.Quotient.isDomain_iff_prime Y).2 hY
  have : Nontrivial (𝒰 O D.K n ⧸ Y) := IsDomain.toNontrivial
  have hinj : Function.Injective (algebraMap O (𝒰 O D.K n ⧸ Y)) := by
    rw [injective_iff_map_eq_zero]
    by_contra hh
    push Not at hh
    obtain ⟨x, hx, hx0⟩ := hh
    have hne : RingHom.ker (algebraMap O (𝒰 O D.K n ⧸ Y)) ≠ ⊥ := fun e => hx0 (e.le hx)
    have hmax := Ideal.IsPrime.isMaximal (RingHom.ker_isPrime (algebraMap O (𝒰 O D.K n ⧸ Y))) hne
    have hp : (p : O) ∈ RingHom.ker (algebraMap O (𝒰 O D.K n ⧸ Y)) := by
      rw [IsLocalRing.eq_maximalIdeal hmax]; exact IsScal.p_mem
    rw [RingHom.mem_ker, map_natCast] at hp
    exact h0 (Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_natCast]))
  have : CharZero (𝒰 O D.K n ⧸ Y) := charZero_of_injective_ringHom hinj
  let g : 𝕋 O D.K n →ₐ[O] 𝒰 O D.K n ⧸ Y := (mkₐ O Y).comp (data O D.K n)
  have : IsLocalHom g := ⟨fun a ha => by
    have : IsLocalHom (Ideal.Quotient.mk Y) := Ideal.Quotient.mk_surjective.isLocalHom
    exact isUnit_of_map_unit (data O D.K n) a (isUnit_of_map_unit (Ideal.Quotient.mk Y) _ ha)⟩
  have hk : RingHom.ker g = Y.comap f := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  have : IsNoetherianRing (𝕋 O D.K n ⧸ RingHom.ker g) := by
    have h1 := F.noeth 1
    rw [hR.one] at h1
    rw [hk]; exact h1
  let ν' : RingHom.ker g →ₛₗ[g.toRingHom] 𝒰 O D.K n ⧸ Y :=
    { toFun := fun r => ν ⟨r.1, hk.le r.2⟩
      map_add' := fun x y => ν.map_add ⟨x.1, hk.le x.2⟩ ⟨y.1, hk.le y.2⟩
      map_smul' := fun a x => ν.map_smulₛₗ a ⟨x.1, hk.le x.2⟩ }
  obtain ⟨d, hd, u₀, hu₀, hdν⟩ := exists_tan_of_normal g ν'
  have dν : ∀ r (hr : r ∈ Y.comap f), d r = u₀ * ν ⟨r, hr⟩ := fun r hr => hdν ⟨r, hk.ge hr⟩
  have hd' : d ∈ Tan ((mkₐ O Y).comp (data O D.K n)) (rels O D n S : Set (𝕋 O D.K n)) := by
    refine ⟨hd.1, fun r hr => ?_⟩
    have hJ : r ∈ Y.comap f := hR.one ▸ hR.anti (Nat.le_add_left 1 m) (homologyRelations hr)
    rw [dν r hJ, kill ⟨r, hJ⟩ (homologyRelations hr) (hbtri (ArtinAllFields.EF.RankInduction₂.rels_le hr)), mul_zero]
  have hw0 : d (uT O D.K n).w = 0 := by rw [dν w hwJ, killw, mul_zero]
  have hf0 : ∀ v ∈ DistinguishedWildPrimes D, ∀ g, d ((uT O D.K n).f S v g) = 0 := by
    intro v hv g
    have hfJ : (uT O D.K n).f S v g ∈ Y.comap f := by
      have h1 : data O D.K n ((uT O D.K n).f S v g) - blockMap O D n b ((uB O D).f ⟨v, hv⟩ g) ∈ Y :=
        hall (blockTriangularIdeal_le_all _ (data_f hle ⟨v, hv⟩ g))
      have h2 : (uB O D).f ⟨v, hv⟩ g ∈ ordinaryBlockComponent O D := by
        exact blockFunction_mem_ordinaryBlockIdeal ⟨v, hv⟩ g
      have h3 : blockMap O D n b ((uB O D).f ⟨v, hv⟩ g) ∈ Y := by
        rw [← U.comap_blockMap hle hStd id (fun _ _ _ h => h.elim)] at h2
        exact h2
      show data O D.K n _ ∈ Y
      simpa using Y.add_mem h1 h3
    rw [dν _ hfJ, killE ⟨_, hfJ⟩ (hE ⟨v, hv⟩ g), mul_zero]
  obtain ⟨u, hu, d', hd'', hdd⟩ := hB.exists_tangent_eq_mul_derivation hS N₀ h0 ht hd'
    (fun v => U.spansAt hAt hStd rfl id) hw0 hf0
  have dwt : ∀ r ∈ relWt O n (RankInduction₂.blk D b), f r ∈ Y → d' (f r) = 0 := by
    intro r hr hrY
    have hI : r ∈ I (m + 1) := F.ge _ (Ideal.mem_sup_right hr)
    show d' (data O D.K n r) = 0
    rw [hdd, dν r hrY, kill ⟨r, hrY⟩ hI (hwt hr), mul_zero, mul_zero]
  have dall : ∀ a ∈ (RankInduction₂.blk D b).all O n S, d' a = 0 := by
    intro a ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
    have hx0 : d' x = 0 := hd''.2 x (Ideal.mem_sup_left hx)
    rw [map_add, hx0, zero_add]
    refine (tan_span hd'' ?_ hy).2
    intro r hr
    refine ⟨Ideal.Quotient.eq_zero_iff_mem.2 (hall (Ideal.mem_sup_right (Ideal.subset_span hr))), ?_⟩
    have old : ∀ {e}, Cond.Eqn O ({} : Cond D.K) (uS O D.K n).toLoc e → d' e = 0 :=
      fun he => hd''.2 _ (Ideal.mem_sup_right (Ideal.subset_span he))
    cases hr with
    | w => exact old .w
    | tri v g i k h => exact old (.tri v g i k h)
    | chr v g i => exact old (.chr v g i)
    | tors v g j h => exact old (.tors v g j h)
    | wt v g i h e hg =>
      have key : f ((uT O D.K n).δ v g i - epow O g.1 h) = (uS O D.K n).δ v g i - epow O g.1 h := by
        show data O D.K n _ = _
        rw [map_sub, data_δ]; simp [epow]
      rw [← key]
      refine dwt _ (Ideal.subset_span ⟨v, g, i, h, e, hg, rfl⟩) ?_
      rw [key]
      exact hall (Ideal.mem_sup_right (Ideal.subset_span (.wt v g i h e hg)))
    | zero j h => exact h.elim
    | cut v g i k h => obtain ⟨j, hj, _⟩ := h; exact hj.elim
    | half v g i k h => exact h.elim
    | tie v g i k h => exact h.elim
    | modp a h => exact h.elim
  intro r hr
  have hν0 : ν ⟨r, hr⟩ = 0 := by
    have hs : f r ∈ sat ((RankInduction₂.blk D b).all O n S) Y := by
      rw [U.sat_eq hAt ⟨N.prime, le_rfl, N.le, N.avoids⟩]; exact hr
    obtain ⟨z, hz, hzr⟩ := (mem_sat hY).1 hs
    have h1 := hd''.1 z (f r)
    rw [dall _ hzr] at h1
    have hzero : mkₐ O Y (f r) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hr
    rw [hzero, zero_mul, add_zero] at h1
    have hz0 : mkₐ O Y z ≠ 0 := fun e => hz (Ideal.Quotient.eq_zero_iff_mem.1 e)
    have h2 : d' (data O D.K n r) = 0 := (mul_eq_zero.1 h1.symm).resolve_left hz0
    rw [hdd, dν r hr] at h2
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hu)).resolve_left hu₀)
  have he : Err w I f G m r 0 c := (hν ⟨r, hr⟩ 0).2 (by rw [map_zero]; exact hν0)
  intro u s hus
  have h6 : c * f (u * r - w * s) - 0 * f u * f w ^ m ∈ G (m + 1) := he u s hus
  show 1 * f (u * r - w * s) - 0 * f u * f w ^ m ∈ G (m + 1)
  rw [zero_mul, zero_mul, sub_zero] at h6 ⊢
  rw [one_mul]
  exact hG.cancel _ _ c hc h6

end ArtinAllFieldsProofs.RibbonSuccessorAlgebra
