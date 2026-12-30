import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharacteristicPDerivations
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient Filter Topology

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O]

theorem exists_ker_pow {D : Setting p} {v : D.K.Prime} (w : Wild v) (ν : Dec v →ₜ* Multiplicative ℤ_[p])
    (a : ∀ g : Dec v, g.1.1 ∈ v.place.I → ν g = 1) (b : ν ⟨frob v, frob_mem v⟩ = .ofAdd 1) :
    ∃ g : Dec v, D.K.ε g.1 = 1 ∧ ∃ N : ℕ, N ≠ 0 ∧ (ν g).toAdd = N := by
  obtain ⟨x, m, e⟩ := ArtinSoluble.exists_mem_I_eps_eq (w := v.place) w (D.K.ε (frob v))⁻¹
  obtain ⟨N, pos, -, k⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := D.K.G) Subgroup.index_ne_zero_of_finite x
  let y : Dec v := ⟨⟨_, k⟩, v.place.I_le_D (pow_mem m N)⟩
  refine ⟨⟨frob v, frob_mem v⟩ ^ N * y, ?_, N, pos.ne', ?_⟩
  · have hy : D.K.ε y.1 = ((D.K.ε (frob v))⁻¹) ^ N := (map_pow (eps p) x N).trans (by rw [e])
    rw [Subgroup.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, hy, inv_pow, mul_inv_cancel]
  · rw [map_mul, a y (pow_mem m N), mul_one, map_pow, b]
    simp

theorem exists_char (N : ℕ) (hN : N ≠ 0) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B), IsLocalHom (algebraMap O B) ∧
    (∀ a ∈ maximalIdeal O, algebraMap O B a = 0) ∧ ∃ α : ℤ_[p] → B, α 0 = 1 ∧ (∀ x y, α (x + y) = α x * α y) ∧
      (∀ x, α x - 1 ∈ maximalIdeal B) ∧ α N ≠ 1 ∧ ∀ {T : Type} [TopologicalSpace T] (f : T → ℤ_[p]), Continuous f → IsCont B fun t => α (f t) := by
  let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
  have : IsCNL (O ⧸ maximalIdeal O) := isCNL_of_surjective_of_nontrivial _ mk_surjective
  have : CharP (O ⧸ maximalIdeal O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal O))]; exact eq_zero_iff_mem.2 IsScal.p_mem)
  have : CharP (Smo.PS 1 (O ⧸ maximalIdeal O)) p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  let X : Smo.PS 1 (O ⧸ maximalIdeal O) := MvPowerSeries.X 0
  let J : Ideal (Smo.PS 1 (O ⧸ maximalIdeal O)) := .span {X ^ p ^ N}
  have low {j : ℕ} (h : j < p ^ N) : X ^ j ∉ J := fun h' => by
    have := (MvPowerSeries.X_pow_dvd_iff).1 (Ideal.mem_span_singleton.1 h') (Finsupp.single 0 j) (by simpa using h)
    simp [X, MvPowerSeries.coeff_X_pow] at this
  have M : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have ne : J ≠ ⊤ := fun e => low M (by rw [e]; trivial)
  have := Smo.isCNL_ps₂ (A := O ⧸ maximalIdeal O) (n := 1)
  have : Nontrivial (Smo.PS 1 (O ⧸ maximalIdeal O) ⧸ J) := Ideal.Quotient.nontrivial_iff.2 ne
  have cB : IsCNL (Smo.PS 1 (O ⧸ maximalIdeal O) ⧸ J) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk J) mk_surjective
  let B := Smo.PS 1 (O ⧸ maximalIdeal O) ⧸ J
  have red (a : O) (h : a ∈ maximalIdeal O) : algebraMap O B a = 0 := by
    rw [IsScalarTower.algebraMap_apply O (O ⧸ maximalIdeal O) B, algebraMap_eq, eq_zero_iff_mem.2 h, map_zero]
  let u : B := Ideal.Quotient.mk J (1 + X)
  have up (j : ℕ) : u ^ p ^ j = 1 + Ideal.Quotient.mk J (X ^ p ^ j) := by
    rw [← map_pow, add_pow_char_pow, one_pow, map_add, map_one]
  have uM : u ^ p ^ N = 1 := by rw [up, eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), add_zero]
  have hu : u - 1 ∈ maximalIdeal B := by
    have : IsNilpotent (u - 1) := ⟨p ^ N, by simp [u, ← map_pow, J]⟩
    exact fun h => this.not_isUnit h
  have rel {i k : ℕ} (e : (i : ZMod (p ^ N)) = k) : u ^ i = u ^ k := by
    rw [ZMod.natCast_eq_natCast_iff'] at e
    rw [pow_eq_pow_mod i uM, pow_eq_pow_mod k uM, e]
  let α : ℤ_[p] → B := fun x => u ^ (PadicInt.toZModPow N x).val
  refine ⟨B, _, _, cB, ⟨fun a h => by_contra fun c => not_isUnit_zero (M₀ := B) (red a c ▸ h)⟩, red, α, by simp [α], fun x y => ?_, fun x => ?_, fun h => ?_, fun f c => ?_⟩
  · rw [← pow_add]; exact rel (by simp)
  · exact Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one u _) hu
  · replace h : u ^ N = 1 := Eq.trans (rel (by simp)) h
    obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (Nat.gcd_dvd_right N (p ^ N))
    have lt : p ^ j < p ^ N := e ▸ (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hN)).trans_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    have : u ^ p ^ j = 1 := e ▸ pow_gcd_eq_one.2 ⟨h, uM⟩
    rw [up, add_eq_left, eq_zero_iff_mem] at this
    exact low lt this
  · refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun k t => ?_⟩
    filter_upwards [c.continuousAt (Metric.closedBall_mem_nhds (f t) (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-(N : ℤ))))] with t' h
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at h
    simp [α, h]

variable {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev}

theorem apart_wild {𝔶 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) {b : ℕ} {v : D.K.Prime} (w : Wild v) {I J : Finset (Fin (n + 1))}
    (h : ∀ g ∈ Dec v, D.K.ε g = 1 → ∏ i ∈ I, ((uS O D.K n).x g).y i i - ∏ i ∈ J, ((uS O D.K n).x g).y i i
      ∈ sat ((Cond.diag ({ RankInduction₂.blk D b with zero := .univ, modp := True } : Cond D.K)).all O n S) 𝔶) : I = J := by
  classical
  set 𝔠 : Cond D.K := { RankInduction₂.blk D b with zero := .univ, modp := True } with h𝔠
  have at' : 𝔠.At 𝔶 := U.at_of_std ⟨fun _ _ _ => rfl, fun _ m => m.elim⟩
  have comap := U.comap_diag at'
  set 𝔭 : Ideal (𝒰 O D.K n) := sat (𝔠.diag.all O n S) 𝔶
  have q : 𝔭.IsPrime := (U.regAt_diag at').isPrime_sat
  have ge : 𝔠.diag.all O n S ≤ 𝔭 := le_sat U.smooth.prime
  have hs : sols O n S ≤ 𝔭 := le_sup_left.trans ge
  have := U.smooth.isCompleteNoetherianLocal_quotient₄
  have : IsCNL (𝒰 O D.K n ⧸ 𝔭) := Smo.isCompleteNoetherianLocal_quotient_of_le hs le_rfl q
  have : Nontrivial (𝒰 O D.K n ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 q.ne_top
  have : IsLocalRing (𝒰 O D.K n ⧸ 𝔭) := IsCNL.isLocalRing
  have hl' := FlaggedLoci.local_mk (O := O) 𝔭
  have : IsLocalHom (mkₐ O 𝔭).toRingHom := ⟨hl'.map_nonunit⟩
  let P := (uS O D.K n).map (mkₐ O 𝔭)
  have hP : IsSol S P := (sols_le_ker (mkₐ O 𝔭)).1 (hs.trans (mkₐ_ker O 𝔭).ge)
  have eqn {r} (e : 𝔠.diag.Eqn O (uS O D.K n).toLoc r) : mkₐ O 𝔭 r = 0 := eq_zero_iff_mem.2 (ge (Ideal.mem_sup_right e.mem))
  have t0 : P.t = 0 := funext fun j => eqn (.zero j trivial)
  have dg : ∀ (l) (x y : Mat n (𝒰 O D.K n ⧸ 𝔭)), triangularAlgebraMul 0 x y l l = x l l * y l l := by
    intro l x y
    rw [orderMul_apply, Finset.sum_eq_single l]
    · rw [cst_left, one_mul]
    · intro m _ hm
      rw [cst_zero, if_neg (fun c => hm (by omega)), zero_mul, zero_mul]
    · simp
  have loc (g : Dec v) (i) : mkₐ O 𝔭 (((uS O D.K n).x g.1).y i i) = mkₐ O 𝔭 (toLoc O D.K n ((uL O D.K n).δ ⟨v, w⟩ g i)) := by
    have f := congrArg (fun z : El n _ => z.y i i) (hP.frame ⟨v, w⟩ g)
    simp only [groupLaw₂, t0, dg] at f
    have ju : IsUnit ((P.j ⟨v, w⟩).y i i) := not_not.1 fun c => (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal (𝒰 O D.K n ⧸ 𝔭)).ne_top (by
      have m : (P.j ⟨v, w⟩).y i i - 1 ∈ maximalIdeal _ := by
        simpa [P, uS, Sol.of, ElementCoordinate.of] using map_nonunit (mkₐ O 𝔭).toRingHom _ (Ser.X_mem (O := O) (SCo.j (F := D.K) (n := n) ⟨v, w⟩ (.y i i)))
      simpa using sub_mem (show (P.j ⟨v, w⟩).y i i ∈ maximalIdeal _ from c) m)
    have f' : (P.x g.1).y i i = (P.c ⟨v, w⟩ g).y i i := ju.mul_left_injective (f.trans (mul_comm ..))
    rw [FlaggedLoci.toLoc_δ, ← sub_eq_zero.1 ((map_sub ..).symm.trans (eqn (.chr ⟨v, w⟩ g i)))]
    exact f'
  have rel (g : Dec v) (e : D.K.ε g.1 = 1) : ∏ i ∈ I, (uL O D.K n).δ ⟨v, w⟩ g i - ∏ i ∈ J, (uL O D.K n).δ ⟨v, w⟩ g i ∈ 𝔠.diag.loc O n := by
    rw [← comap, Ideal.mem_comap]
    have := eq_zero_iff_mem.2 (h g.1 g.2 e)
    rw [← eq_zero_iff_mem, ← mkₐ_eq_mk O, map_sub, map_sub, sub_eq_zero, map_prod, map_prod]
    rw [← mkₐ_eq_mk O, map_sub, sub_eq_zero, map_prod, map_prod] at this
    simpa only [loc, map_prod] using this
  by_contra ne
  obtain ⟨l, hl⟩ : ∃ l, ¬(l ∈ I ↔ l ∈ J) := by simpa [Finset.ext_iff] using ne
  choose ν νI νf using FlaggedLoci.exists_unram (F := D.K)
  obtain ⟨g, eg, N, hN, νg⟩ := exists_ker_pow w (ν v) (νI v) (νf v)
  obtain ⟨B, _, _, _, _, red, α, α0, αadd, αm, αN, αc⟩ := exists_char (p := p) (O := O) N hN
  let δ : ∀ u : WildPrime D.K, Dec u.1 → Fin (n + 1) → B := fun u g i => if u.1 = v ∧ i = l then α (ν u.1 g).toAdd else 1
  let Q : Loc D.K n B := ⟨⟨0, δ⟩, 0, fun u g => ⟨.diagonal (δ u g), 0⟩⟩
  have mem (a) : Q.co a ∈ maximalIdeal B := by
    have δm (u g i) : δ u g i - 1 ∈ maximalIdeal B := by dsimp [δ]; split_ifs <;> simp [αm]
    rcases a with (_ | ⟨u, g, i⟩) | j | ⟨u, g, ⟨i, k⟩ | j⟩ <;> try simp [Loc.co, Par.co, ElementCoordinate.val, Q, δm]
    by_cases e : i = k
    · subst e; simpa using δm u g i
    · simp [e]
  have : IsLocalHom (Q.hom O) := (Ser.isLocalHom_iff _).2 fun a => by rw [Loc.hom, Ser.ev_X mem a]; exact mem a
  have em := Loc.map_hom (O := O) mem
  have δtri (u g) : (Q.c u g).y ∈ tri n B (up u.1) := fun i k o => Matrix.diagonal_apply_ne _ (by rintro rfl; simp [Out] at o)
  have δmul (u g g' i) : δ u (g * g') i = δ u g i * δ u g' i := by
    dsimp [δ]; split_ifs <;> simp [αadd]
  have δone (u i) : δ u 1 i = 1 := by dsimp [δ]; split_ifs <;> simp [α0]
  have δcont (u i) : IsCont B fun g => δ u g i := by
    dsimp [δ]; split_ifs
    exacts [αc _ (continuous_toAdd.comp (ν u.1).continuous), .const 1]
  have δtors (u : WildPrime D.K) (g : Dec u.1) (m : ↑g ∈ Tors u.1) (i) : δ u g i = 1 := by
    dsimp [δ]; split_ifs <;> simp [Pres.hom_tors _ m, α0]
  have l0 : 𝔠.diag.loc O n ≤ RingHom.ker (Q.hom O) := by
    refine sup_le ?_ ?_
    · rw [locs_le_ker_iff_isLoc, em]
      refine ⟨fun u i => ⟨fun g g' => δmul u g g' i, δcont u i, fun g m => δtors u g m i⟩, fun u => ⟨?_, fun g g' => ?_, ?_⟩, fun u g m => ?_⟩
      · refine El.ext ?_ rfl
        show Matrix.diagonal (δ u 1) = 1
        rw [funext (δone u), ← Matrix.diagonal_one]
      · refine El.ext ?_ (funext fun j => ?_)
        · simp only [groupLaw₂]
          rw [triangularAlgebraMul_eq_mul_of_triangular _ (δtri u g) (δtri u g')]
          simp [Q, δmul, Matrix.diagonal_mul_diagonal]
        · simp only [groupLaw₂, defect_tri _ (δtri u g) (δtri u g')]
          simp [Q]
      · rintro (⟨i, k⟩ | j)
        · by_cases e : i = k
          · subst e; simpa [ElementCoordinate.val, Q] using (δcont u i).sub (.const 1)
          · simpa [ElementCoordinate.val, Q, e] using IsCont.const (A := B) (0 : B)
        · exact .const 0
      · exact ⟨by rw [FlaggedLoci.det_tri _ (δtri u g)]; simp [Q, δtors u g m], fun j => by simp [El.a, Q, minor_tri _ (δtri u g), δtors u g m]⟩
    · rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, em, Cond.ideal, Ideal.span_eq_bot]
      intro r e
      cases e with
      | w => rfl
      | tri u g i k a => exact δtri u g i k a
      | chr u g i => simp [Q]
      | tors u g j a => rfl
      | wt u g i k a hg =>
        have z : epow O g.1 k = (1 : B) := by
          have := red _ (FlaggedLoci.eps_mem (O := O) g.1 k)
          rwa [map_sub, map_one, sub_eq_zero] at this
        have hν : ν u.1 g = 1 := νI u.1 g hg
        simp [Q, δ, z, hν, α0]
      | zero j _ => rfl
      | cut u g i k a => exact Matrix.diagonal_apply_ne _ (Fin.ne_of_val_ne (FlaggedLoci.across_ne a))
      | half u g i k a _ => exact a.elim
      | tie u g i k a => exact a.elim
      | modp a _ c => exact red a c
  have key := l0 (rel g eg)
  have eδ (i) : Q.hom O ((uL O D.K n).δ ⟨v, w⟩ g i) = δ ⟨v, w⟩ g i := congrArg (fun Z => Z.δ ⟨v, w⟩ g i) em
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_prod, map_prod] at key
  simp only [eδ, δ, true_and, Finset.prod_ite_eq', νg] at key
  by_cases hI : l ∈ I <;> by_cases hJ : l ∈ J <;> simp_all

end ArtinAllFieldsProofs.CharacteristicPDerivations
