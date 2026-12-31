import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SmoothOverBlocks.Lift
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.LocalDataOverBlocks
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.Smo
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}



theorem pow_sub_notMem {R : Type} [CommRing R] [IsDomain R] {x : R} (h0 : x ≠ 0) (hu : ¬ IsUnit x) {i k : ℕ} (ne : i ≠ k) : x ^ i - x ^ k ≠ 0 :=
  fun e => ne (pow_injective_of_not_isUnit hu h0 (sub_eq_zero.1 e))

set_option maxHeartbeats 1600000 in
theorem smoothAt_local_over_triangularBlocks {𝔭 : Ideal (𝕃 O D.K (2 * D.b))} (q : 𝔭.IsPrime) (l : (blk D 0).loc O (2 * D.b) ≤ 𝔭)
    (hO : ∀ a ∈ maximalIdeal O, algebraMap O _ a ∈ 𝔭)
    (av : ∀ v : WildPrime D.K, v ∉ DistinguishedWildPrimes D → Pairwise fun i k : Fin (2 * D.b + 1) => ∃ g,
      (uL O D.K (2 * D.b)).δ v g i - epow O g.1 1 * (uL O D.K (2 * D.b)).δ v g k ∉ 𝔭)
    (off : ∃ v : WildPrime D.K, v ∉ DistinguishedWildPrimes D ∧ ∃ g i, (uL O D.K (2 * D.b)).δ v g i - 1 ∉ 𝔭) :
    SmoothAt (bL O D) (ordinaryBlockIdeal O D) ((blk D 0).loc O (2 * D.b)) 𝔭 := by
  have nz := Ideal.Quotient.nontrivial_iff.2 q.ne_top
  have ne := ne_top_of_le_ne_top q.ne_top l
  have hne := FlaggedLoci.noeth (show locs O D.K (2 * D.b) ≤ (blk D 0).loc O (2 * D.b) from le_sup_left) inferInstance
  have cU : IsCNL (𝕃 O D.K (2 * D.b) ⧸ (blk D 0).loc O (2 * D.b)) := Ser.isCompleteNoetherianLocal_series_quotient ne
  have cK : IsCNL (𝕃 O D.K (2 * D.b) ⧸ 𝔭) := isCompleteNoetherianLocal_quotient_of_le l le_rfl q
  let U := 𝕃 O D.K (2 * D.b) ⧸ (blk D 0).loc O (2 * D.b)
  let K := 𝕃 O D.K (2 * D.b) ⧸ 𝔭
  let mkU : 𝕃 O D.K (2 * D.b) →ₐ[O] U := Ideal.Quotient.mkₐ O _
  have : IsLocalHom mkU := FlaggedLoci.local_mk _
  let χ : U →+* K := Ideal.Quotient.factor l
  have lχ : IsLocalHom χ := IsLocalHom.of_surjective _ (Ideal.Quotient.factor_surjective l)
  let P0 := (uL O D.K (2 * D.b)).map mkU
  have lk : (blk D 0).loc O (2 * D.b) ≤ RingHom.ker mkU := fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 h
  have F0 : IsFlaggedData P0 := flag_of mkU lk
  have hB : ordinaryBlockIdeal O D ≤ RingHom.ker (mkU.comp (bL O D)) := by
    have := Rep.local_comp mkU (bL O D)
    have e : (uB O D).map (mkU.comp (bL O D)) = P0.block D 0 := by
      have := univBlock_map_eq_univLocal_block (O := O) (D := D)
      rw [show P0 = (uL O D.K (2 * D.b)).map mkU.toRingHom from rfl, map_block, ← this]; rfl
    replace e : (uB O D).map (mkU.comp (bL O D)) = (⟨P0.w, fun v g i => P0.δ v.1 g i, fun v g => (P0.c v.1 g).y⟩ : Blk D U) :=
      e.trans (Blk.ext rfl (funext₃ (block_δ P0)) (funext₂ fun v g => block_c P0 v g (F0.tri _ _)))
    have hb : IsBlk O (⟨P0.w, fun v g i => P0.δ v.1 g i, fun v g => (P0.c v.1 g).y⟩ : Blk D U) := by
      refine ⟨fun v i => F0.loc.chr v.1 i, fun v g i h a b => ?_, fun v g k => ?_, fun v i k => ?_⟩
      · refine sub_eq_zero.1 (Eq.trans ?_ (FlaggedLoci.eqn lk (.wt v.1 g i h a b)))
        exact congrArg _ (mkU.commutes _).symm
      · exact ((congrArg El.y ((F0.loc.comp v.1).mul g k))).trans (triangularAlgebraMul_eq_mul_of_triangular _ (F0.tri _ _) (F0.tri _ _))
      · simpa [ElementCoordinate.val] using ((F0.loc.comp v.1).cont (.y i k)).add (.const ((1 : Mat (2 * D.b) U) i k))
    refine sup_le ((blks_le_ker_iff_isBlk _).2 (e.symm ▸ hb)) (Ideal.span_le.2 ?_)
    · rintro r (rfl | ⟨v, g, i, k, ⟨o, rfl⟩ | rfl⟩)
      · exact (congrArg Blk.w e).trans (FlaggedLoci.eqn lk .w)
      · exact (congrArg (fun P => Blk.c P v g i k) e).trans (F0.tri _ _ i k o)
      · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero]
        exact (congrArg (fun P => Blk.c P v g i i) e).trans ((F0.diag _ _ _).trans (congrArg (fun P => Blk.δ P v g i) e).symm)
  have le : ordinaryBlockIdeal O D ≤ ((blk D 0).loc O (2 * D.b)).comap (bL O D) := fun r h => Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 (show mkU (bL O D r) = 0 from hB h))
  have cA : IsCNL (𝔹 O D ⧸ ordinaryBlockIdeal O D) := isCompleteNoetherianLocal_quotient_of_le (J := ordinaryBlockIdeal O D) le_sup_left
    ((le.trans (Ideal.comap_mono l))) (q.comap (bL O D))
  obtain ⟨m, π, sπ, cπ⟩ := pres (f := bL O D) le
  refine of_pres q l le π sπ cπ fun t ht => ?_
  let P := PS m (𝔹 O D ⧸ ordinaryBlockIdeal O D)
  have cP : IsCNL P := isCNL_ps₂
  let πA : P →ₐ[O] U :=
    { π with
      commutes' := fun a => by
        have := cπ (algebraMap O _ a)
        rw [AlgHom.commutes] at this
        refine Eq.trans ?_ this
        exact congrArg π (MvPowerSeries.algebraMap_apply.trans rfl) }
  have hl : Fn (χ.comp πA.toRingHom) (RingHom.ker πA) t := ht
  have sχπ : Function.Surjective fun x => χ (πA x) := (Ideal.Quotient.factor_surjective l).comp sπ
  obtain ⟨v₀, hv₀, g₀, i₀, h₀⟩ := off
  let x : U := mkU ((uL O D.K (2 * D.b)).δ v₀ g₀ i₀ - 1)
  have xm : x ∈ maximalIdeal U := map_mem_maximalIdeal_of_isLocalHom mkU (by
    have := univLocal_coord_mem_maximalIdeal_two_mul (O := O) (D := D) (.par (.δ v₀ g₀ i₀))
    simpa only [Loc.co, Par.co] using this)
  have x0 : χ x ≠ 0 := fun e => h₀ (Ideal.Quotient.eq_zero_iff_mem.1 e)
  have hp : (p : U) ∈ maximalIdeal U := by
    have := map_mem_maximalIdeal_of_isLocalHom mkU (IsLocalRing.le_maximalIdeal q.ne_top (hO _ (IsScal.p_mem (p := p) (O := O))))
    simpa using this
  choose κ gb bb using fun v : D.K.Prime => Fr.exists_basis v
  choose ch hch hc hv using fun (v : WildPrime D.K) (i : Fin (2 * D.b + 1)) => (bb v.1).ex (B := U) hp (fun _ => x ^ (i.1 + 1)) fun _ => Ideal.pow_mem_of_mem _ xm _ i.1.succ_pos
  let δU (v : WildPrime D.K) (g : Dec v.1) (i : Fin (2 * D.b + 1)) : U := ch v i (cl v.1.D .univ g.1.1)
  let yU (v : WildPrime D.K) (g : Dec v.1) : Mat (2 * D.b) U := Matrix.diagonal (δU v g)
  have GU : Good {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} δU yU := by
    refine ⟨fun v _ i => hc v i, fun v _ g i k o => Matrix.diagonal_apply_ne _ fun e => by subst e; simp [Out] at o,
      fun v _ g i => Matrix.diagonal_apply_eq _ _, fun v _ => ?_, fun v _ g h => ?_, fun v _ i k => ?_⟩
    · refine (congrArg Matrix.diagonal (funext fun i => ?_)).trans Matrix.diagonal_one
      have sq := (hc v i).mul 1 1
      rw [mul_one] at sq
      exact ((Units.isUnit _).mul_eq_left).1 sq.symm
    · exact (congrArg Matrix.diagonal (funext fun i => (hc v i).mul g h)).trans (Matrix.diagonal_mul_diagonal _ _).symm
    · by_cases e : i = k
      · simpa [yU, e] using (hc v k).cont
      · simpa [yU, e] using IsCont.const (A := U) (0 : U)
  have FQ := F0.repl GU
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom mkU
  let θ₀ : 𝕃 O D.K (2 * D.b) →ₐ[O] U := (repl P0 {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} δU yU).hom O
  have Qm : ∀ a, (repl P0 {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} δU yU).co a ∈ maximalIdeal U := by
    have P0m (a) : P0.co a ∈ maximalIdeal U := by rw [FlaggedLoci.co_map]; exact map_mem_maximalIdeal_of_isLocalHom mkU (Ser.X_mem a)
    have dm (v : WildPrime D.K) (g : Dec v.1) (i) : δU v g i - 1 ∈ maximalIdeal U := hch v i _
    rintro ((_ | ⟨v, g, i⟩) | _ | ⟨v, g, a⟩)
    · exact P0m (.par .w)
    · by_cases m : v ∈ DistinguishedWildPrimes D
      · simpa [Loc.co, Par.co, repl, m] using dm v g i
      · simpa [Loc.co, Par.co, repl, m] using P0m (.par (.δ v g i))
    · exact P0m (.t _)
    · rcases a with ⟨i, k⟩ | j <;> by_cases m : v ∈ DistinguishedWildPrimes D
      · by_cases e : i = k
        · simpa [Loc.co, ElementCoordinate.val, repl, yU, m, e] using dm v g k
        · simp [Loc.co, ElementCoordinate.val, repl, yU, m, e]
      · simpa [Loc.co, ElementCoordinate.val, repl, m] using P0m (.c v g (.y i k))
      · simpa [Loc.co, ElementCoordinate.val, repl, m] using Ideal.mul_mem_right _ _ (P0m (.c v g (.e j)))
      · simpa [Loc.co, ElementCoordinate.val, repl, m] using P0m (.c v g (.e j))
  have lθ₀ : IsLocalHom θ₀ := (Ser.isLocalHom_iff _).2 fun a => by rw [show θ₀ (Ser.X O a) = _ from Ser.ev_X Qm a]; exact Qm a
  have eθ₀ : (uL O D.K (2 * D.b)).map θ₀ = repl P0 {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} δU yU := Loc.map_hom Qm
  have lk₀ : ({} : Cond D.K).loc O (2 * D.b) ≤ RingHom.ker θ₀ :=
    FQ.le_ker θ₀ eθ₀ (fun _ a => a.elim) (fun v g i k a => by simp [Across] at a) rfl (fun h => h.elim) (FlaggedLoci.eqn lk .w) fun v g i h a => by simp at a
  let φ : 𝕃 O D.K (2 * D.b) →+* K := χ.comp θ₀.toRingHom
  let 𝔭₁ := RingHom.ker φ
  have q₁ : 𝔭₁.IsPrime := RingHom.ker_isPrime _
  have l₁ : ({} : Cond D.K).loc O (2 * D.b) ≤ 𝔭₁ := fun r h => by
    change χ (θ₀ r) = 0
    rw [show θ₀ r = 0 from lk₀ h, map_zero]
  have av₁ : (uL O D.K (2 * D.b)).Avoids O 1 𝔭₁ := by
    intro v i k ne
    have key {g : Dec v.1} {a c : U} (ea : θ₀ ((uL O D.K (2 * D.b)).δ v g i) = a) (ec : θ₀ ((uL O D.K (2 * D.b)).δ v g k) = c)
        (h : χ a - χ c ≠ 0) : (uL O D.K (2 * D.b)).δ v g i - epow O g.1 1 * (uL O D.K (2 * D.b)).δ v g k ∉ 𝔭₁ := by
      intro z
      have z : χ (θ₀ _) = 0 := z
      have e1 : χ (θ₀ (epow O g.1 1)) = 1 := by
        rw [epow, AlgHom.commutes, ← sub_eq_zero]
        have := hO _ (FlaggedLoci.eps_mem (O := O) g.1 1)
        rw [map_sub, map_one] at this
        exact Ideal.Quotient.eq_zero_iff_mem.2 this
      rw [map_sub, map_sub, map_mul, map_mul, e1, one_mul, ea, ec] at z
      exact h z
    by_cases m : v ∈ DistinguishedWildPrimes D
    · have d (g) (j) : θ₀ ((uL O D.K (2 * D.b)).δ v g j) = δU v g j :=
        (congrArg (·.δ v g j) eθ₀).trans (replace_delta_of_mem m g j)
      rcases isEmpty_or_nonempty (Fin (κ v.1)) with em | ⟨⟨a⟩⟩
      · exfalso
        have vv : Cond.Valid ({ zero := .univ, modp := True } : Cond D.K) (2 * D.b) := ⟨by simp, by simp⟩
        obtain ⟨g, hg⟩ := (vv.avoids (O := O) D.f1) v ne
        have s := vv.smooth_diag (O := O) D.f1
        have c := s.isCompleteNoetherianLocal_quotient₄
        have := FlaggedLoci.local_mk (O := O) ((FlaggedLoci.𝔡 D.K).loc O (2 * D.b))
        have ld : (FlaggedLoci.𝔡 D.K).loc O (2 * D.b) ≤ RingHom.ker (Ideal.Quotient.mkₐ O ((FlaggedLoci.𝔡 D.K).loc O (2 * D.b))) :=
          fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 h
        have triv (j) : FlaggedLoci.chr ld v j g = 1 := (bb v.1).ext ((FlaggedLoci.isLoc ld).chr v j) ⟨fun _ _ => (one_mul 1).symm, .const 1, fun _ _ => rfl⟩ (fun a => em.elim a) g
        apply hg
        refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
        have hi := triv i; have hk := triv k
        simp only [FlaggedLoci.chr_apply, Ideal.Quotient.mkₐ_eq_mk] at hi hk
        rw [map_sub, map_mul, hi, hk, mul_one, sub_eq_zero, eq_comm, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, epow, ← map_one (algebraMap O (𝕃 O D.K (2 * D.b))), ← map_sub]
        exact Ideal.mem_sup_right (Cond.Eqn.mem (.modp _ trivial (FlaggedLoci.eps_mem (O := O) g.1 1)))
      · refine ⟨gb v.1 a, key (d _ _) (d _ _) ?_⟩
        simp only [δU, hv, map_add, map_one, add_sub_add_left_eq_sub, map_pow]
        exact pow_sub_notMem x0 (fun u => (mem_maximalIdeal _).1 xm (isUnit_of_map_unit χ _ u)) (by simp [Fin.val_inj, ne])
    · obtain ⟨g, hg⟩ := av v m ne
      have d (j) : θ₀ ((uL O D.K (2 * D.b)).δ v g j) = mkU ((uL O D.K (2 * D.b)).δ v g j) :=
        (congrArg (·.δ v g j) eθ₀).trans (δ_not m g j)
      refine ⟨g, key (d _) (d _) fun z => hg (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
      rw [map_sub, map_mul, epow, ← Ideal.Quotient.mkₐ_eq_mk O, AlgHom.commutes]
      have e1 : algebraMap O K (padicIntHom p O ↑(D.K.ε g.1 ^ (1 : ℤ))) = 1 := by
        rw [← sub_eq_zero, ← map_one (algebraMap O K), ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hO _ (FlaggedLoci.eps_mem (O := O) g.1 1))
      rw [e1, one_mul]
      exact z
  have s₁ := Cond.Valid.smooth (O := O) (𝔠 := ({} : Cond D.K)) (n := 2 * D.b) ⟨by simp, by simp⟩ D.f1 q₁ l₁ av₁
  have c₁ := s₁.isCompleteNoetherianLocal_quotient₄
  let θ : 𝕃 O D.K (2 * D.b) ⧸ ({} : Cond D.K).loc O (2 * D.b) →ₐ[O] U := Ideal.Quotient.liftₐ _ θ₀ lk₀
  have lθ : IsLocalHom θ := ⟨fun y hy => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (isUnit_of_map_unit θ₀ r hy).map _⟩
  have lχθ : IsLocalHom (χ.comp θ.toRingHom) := ⟨fun y hy => isUnit_of_map_unit θ y (isUnit_of_map_unit χ _ hy)⟩
  obtain ⟨u, hu, st⟩ := s₁.strong (χ.comp θ.toRingHom) fun r h => h
  have cc : IsCNL (O ⧸ ({} : Cond D.K).coef O) := s₁.cnl
  have := FlaggedLoci.local_mk (O := O) (({} : Cond D.K).loc O (2 * D.b))
  obtain ⟨m₁, π₁, sπ₁, cπ₁⟩ := exists_pres (A := O) (algebraMap O (𝕃 O D.K (2 * D.b) ⧸ ({} : Cond D.K).loc O (2 * D.b))) (Ideal.Quotient.mk_surjective.forall.2 fun r =>
    ⟨Ser.const O r, map_mem_maximalIdeal_of_isLocalHom (Ideal.Quotient.mkₐ O _) (Ser.sub_const_mem_max r)⟩)
  have cR : IsCNL (PS m₁ O) := isCNL_ps₂
  let π₁A : PS m₁ O →ₐ[O] 𝕃 O D.K (2 * D.b) ⧸ ({} : Cond D.K).loc O (2 * D.b) := { π₁ with commutes' := cπ₁ }
  have lπ₁ : IsLocalHom π₁ := IsLocalHom.of_surjective _ sπ₁
  have lπ : IsLocalHom π := IsLocalHom.of_surjective _ sπ
  choose z hz using fun i => sπ (θ (π₁ (MvPowerSeries.X i)))
  have zm (i) : z i ∈ maximalIdeal P := fun hu => map_mem_maximalIdeal_of_isLocalHom θ (X_mem sπ₁ i) (hz i ▸ hu.map π)
  obtain ⟨j, jc, jx⟩ := ev (algebraMap O P) (maximalIdeal P) z zm
  let jA : PS m₁ O →ₐ[O] P := { j with commutes' := jc }
  have ej : ∀ y, πA (jA y) = θ (π₁A y) := fun y => by
    refine ps_ext (πA.toRingHom.comp jA.toRingHom) (θ.toRingHom.comp π₁A.toRingHom) ?_ ?_ ?_ y
    · exact fun i => by simpa [πA, jA, π₁A, jx, hz] using map_mem_maximalIdeal_of_isLocalHom θ (X_mem sπ₁ i)
    · exact fun a => ((πA.comp jA).commutes a).trans ((θ.comp π₁A).commutes a).symm
    · exact fun i => by simp [πA, jA, π₁A, jx, hz]
  have t0 : t 0 = 0 := by simpa using hl.mul 0 0 (zero_mem _)
  have kj {y} (h : y ∈ RingHom.ker π₁) : jA y ∈ RingHom.ker πA := by
    change πA (jA y) = 0
    rw [ej, show π₁A y = 0 from h, map_zero]
  have hl₁ : Fn ((χ.comp θ.toRingHom).comp π₁) (RingHom.ker π₁) fun y => t (jA y) :=
    ⟨fun a ha b hb => by simp [hl.add _ (kj ha) _ (kj hb)], fun a b hb => by
      rw [map_mul, hl.mul _ _ (kj hb)]; exact congrArg (· * _) (congrArg χ (ej a)),
      fun a ha => by simp [show π₁ a = 0 from ha]⟩
  obtain ⟨d, hd, dj, dk⟩ := st (Ideal.Quotient.mk _) (MvPowerSeries.C) π₁ Ideal.Quotient.mk_surjective sπ₁
    (fun a => (cπ₁ a).trans rfl) (δ := fun _ => 0) Der.zero hl₁ fun a ha => by
      have ha := Ideal.Quotient.eq_zero_iff_mem.1 ha
      rw [show ({} : Cond D.K).coef O = ⊥ from Ideal.span_eq_bot.2 fun r h => h.1.elim, Ideal.mem_bot] at ha
      have : a = 0 := ha
      simp [this, t0]
  obtain ⟨Ψ, hΨ⟩ := exists_hom πA χ hl u π₁A sπ₁ θ jA ej sχπ (d := d) hd (fun a => by
    have := dj a; rwa [mul_zero] at this) fun y hy => dk y hy
  have cE := isCNL_extension πA χ hl u
  have lpr := isLocalHom_proj_of_surjective πA χ hl u sπ
  let prA := pr πA χ hl u
  let Ψ₀ : 𝕃 O D.K (2 * D.b) →ₐ[O] Ext πA χ hl u := Ψ.comp (Ideal.Quotient.mkₐ O _)
  have lΨ₀ : IsLocalHom Ψ₀ := ⟨fun r hr => isUnit_of_map_unit θ₀ r (by have := hr.map prA; rwa [show prA (Ψ₀ r) = θ₀ r from (hΨ _).trans rfl] at this)⟩
  have lk₁ : ({} : Cond D.K).loc O (2 * D.b) ≤ RingHom.ker Ψ₀ := fun r h => by
    simp [Ψ₀, Ideal.Quotient.eq_zero_iff_mem.2 h]
  let P1 := (uL O D.K (2 * D.b)).map Ψ₀
  have F1 : IsFlaggedData P1 := flag_of Ψ₀ lk₁
  have eP1 : P1.map prA = repl P0 {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} δU yU := by
    rw [← eθ₀]
    ext <;> simp [P1, Ψ₀, prA, hΨ] <;> rfl
  let β : 𝔹 O D →ₐ[O] Ext πA χ hl u :=
    (((Ideal.Quotient.mkₐ O (N πA χ hl u)).comp (TrivSqZeroExt.inlAlgHom O P P)).comp (IsScalarTower.toAlgHom O (𝔹 O D ⧸ ordinaryBlockIdeal O D) P)).comp (Ideal.Quotient.mkₐ O _)
  have eβ (r) : prA (β r) = mkU (bL O D r) := by
    simp only [β, AlgHom.comp_apply]
    exact cπ r
  have lβ : IsLocalHom β := ⟨fun r hr => by
    have := hr.map prA
    rw [eβ] at this
    exact isUnit_of_map_unit (bL O D) r (isUnit_of_map_unit mkU _ this)⟩
  have kβ : ordinaryBlockIdeal O D ≤ RingHom.ker β := fun r h => by simp [β, Ideal.Quotient.eq_zero_iff_mem.2 h]
  let δ₂ (v : WildPrime D.K) (g : Dec v.1) (i : Fin (2 * D.b + 1)) : Ext πA χ hl u := if m : v ∈ DistinguishedWildPrimes D then β ((uB O D).δ ⟨v, m⟩ g i) else 1
  let y₂ (v : WildPrime D.K) (g : Dec v.1) : Mat (2 * D.b) (Ext πA χ hl u) := if m : v ∈ DistinguishedWildPrimes D then ((uB O D).c ⟨v, m⟩ g).map β else 1
  have G₂ : Good {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} δ₂ y₂ := good_of β kβ (fun v g i => dif_pos v.2) fun v g => dif_pos v.2
  let P2 := repl P1 {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} δ₂ y₂
  have eB : (uB O D).map (mkU.comp (bL O D)) = P0.block D 0 := by
    have := univBlock_map_eq_univLocal_block (O := O) (D := D)
    rw [show P0 = (uL O D.K (2 * D.b)).map mkU.toRingHom from rfl, map_block, ← this]; rfl
  have eP2 : P2.map prA = P0 := by
    have eδ (v : DistinguishedWildPrimes D) g i : prA (δ₂ v.1 g i) = P0.δ v.1 g i := by
      rw [show δ₂ v.1 g i = β ((uB O D).δ v g i) from dif_pos v.2, eβ, ← block_δ P0 v g i, ← eB]; rfl
    have ey (v : DistinguishedWildPrimes D) g : (y₂ v.1 g).map prA = (P0.c v.1 g).y := by
      rw [show y₂ v.1 g = ((uB O D).c v g).map β from dif_pos v.2, ← block_c P0 v g (F0.tri _ _), ← eB]
      ext; simp [eβ]
    erw [map_replace prA.toRingHom]
    change repl (P1.map prA) _ _ _ = _
    rw [eP1]
    refine Eq.trans ?_ (replace_replace_self F0 GU)
    refine Loc.ext rfl (funext₃ fun v g i => ?_) rfl (funext₂ fun v g => El.ext (Matrix.ext fun i k => ?_) (funext fun j => ?_)) <;>
      by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [repl, ratio, m]
    · exact eδ ⟨v, m⟩ g i
    · exact congrFun₂ (ey ⟨v, m⟩ g) i k
    · congr 2; ext i; rw [eδ ⟨v, m⟩]
  let Ψ₂ := P2.hom O
  have P2m (a) : P2.co a ∈ maximalIdeal (Ext πA χ hl u) := fun hu => by
    have h := hu.map prA
    have : prA (P2.co a) = P0.co a := by
      rw [← eP2]
      rcases a with (_ | _) | _ | ⟨v, g, _ | _⟩ <;> simp [Loc.co, Par.co, ElementCoordinate.val, Matrix.one_apply, apply_ite] <;> intro a b <;> exact absurd a b
    rw [this, FlaggedLoci.co_map] at h
    exact map_mem_maximalIdeal_of_isLocalHom mkU (Ser.X_mem a) h
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom Ψ₀
  have lΨ₂ : IsLocalHom Ψ₂ := (Ser.isLocalHom_iff _).2 fun a => by rw [show Ψ₂ (Ser.X O a) = _ from Ser.ev_X P2m a]; exact P2m a
  have eΨ₂ : (uL O D.K (2 * D.b)).map Ψ₂ = P2 := Loc.map_hom P2m
  have B2 : IsBlk O ((uB O D).map β) := (blks_le_ker_iff_isBlk β).1 (le_sup_left.trans kβ)
  have lk₂ : (blk D 0).loc O (2 * D.b) ≤ RingHom.ker Ψ₂ :=
    (F1.repl G₂).le_ker Ψ₂ eΨ₂ (fun _ a => a.elim) (fun v g i k a => by simp [RankInduction₂.blk, Across] at a) rfl (fun h => h.elim) (FlaggedLoci.eqn lk₁ .w) fun v g i h a b => by
      have m : v ∈ DistinguishedWildPrimes D := (FlaggedLoci.blk_wt.1 a).1.1
      rw [replace_delta_of_mem (show v ∈ {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} from m)]
      simp only [δ₂, dif_pos m]
      exact B2.wt ⟨v, m⟩ g i h a b
  let s : U →ₐ[O] Ext πA χ hl u := Ideal.Quotient.liftₐ _ Ψ₂ lk₂
  have hs (y : U) : prA (s y) = y := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have := Rep.local_comp prA Ψ₂
    refine DFunLike.congr_fun (Ser.hom_ext (prA.comp Ψ₂) mkU fun a => ?_) r
    rw [← FlaggedLoci.co_map, ← FlaggedLoci.co_map]
    exact congrArg (fun Q => Loc.co Q a) ((by rw [← eP2, ← eΨ₂]; ext <;> simp : (uL O D.K (2 * D.b)).map (prA.comp Ψ₂) = P0))
  have hΨB : Ψ₂.comp (bL O D) = β := by
    have := Rep.local_comp Ψ₂ (bL O D)
    refine Ser.hom_ext _ _ fun a => ?_
    have e : (uB O D).map (Ψ₂.comp (bL O D)) = (uB O D).map β := by
      have h1 : (uB O D).map (Ψ₂.comp (bL O D)) = P2.block D 0 := by
        have := univBlock_map_eq_univLocal_block (O := O) (D := D)
        rw [← eΨ₂, show (uL O D.K (2 * D.b)).map Ψ₂ = (uL O D.K (2 * D.b)).map Ψ₂.toRingHom from rfl, map_block, ← this]; rfl
      rw [h1]
      refine Blk.ext ?_ (funext₃ fun v g i => ?_) (funext₂ fun v g => ?_)
      · have : β (uB O D).w = 0 := kβ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _)))
        exact (FlaggedLoci.eqn lk₁ .w).trans this.symm
      · rw [block_δ, replace_delta_of_mem (show v.1 ∈ {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} from v.2)]; exact dif_pos v.2
      · rw [block_c _ _ _ ((F1.repl G₂).tri _ _), replace_c_of_mem (show v.1 ∈ {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} from v.2)]; exact dif_pos v.2
    have := congrArg (fun Q => Blk.co Q a) e
    simpa only [Rep.blk_co_map, uB, Rep.blk_co_of] using this
  obtain ⟨d', hd', dc', dk'⟩ := exists_der πA χ hl u (MvPowerSeries.C : (𝔹 O D ⧸ ordinaryBlockIdeal O D) →+* P) s hs
    (Ideal.Quotient.mk_surjective.forall.2 fun r => by
      rw [show πA (MvPowerSeries.C (Ideal.Quotient.mk _ r)) = mkU (bL O D r) from cπ r]
      exact DFunLike.congr_fun hΨB r)
  exact ⟨u, hu, d', hd', dc', dk'⟩

end ArtinAllFieldsProofs.LocalDataOverBlocks
