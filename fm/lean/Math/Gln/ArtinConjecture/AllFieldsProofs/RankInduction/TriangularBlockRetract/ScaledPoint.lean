import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TriangularBlockRetract.TriangularLocus
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularBlockRetract
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing
open scoped Classical ArtinAllFields.EF.RankInduction₂.Rep
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}
  {B C : Type} [CommRing B] [CommRing C] [Algebra O B] [Algebra O C]

def dist {m : ℕ} (i k : Fin m) : ℕ := (i.1 - k.1) + (k.1 - i.1)
def scale (φ : B → C) (s : C) (P : Blk D B) : Blk D C := ⟨φ P.w, fun v g i => φ (P.δ v g i), fun v g => .of fun i k => s ^ dist i k * φ (P.c v g i k)⟩
def deg : BlockCoordinate D → ℕ | .c _ _ i k => dist i k | _ => 0

omit [IsScal p O] [Algebra O B] [Algebra O C] in
theorem scale_co (φ : B →+* C) (s : C) (P : Blk D B) (a) : (scale φ s P).co a = s ^ deg a * φ (P.co a) := by
  cases a with
  | w => simp [scale, Blk.co, deg]
  | δ v g i => simp [scale, Blk.co, deg]
  | c v g i k => by_cases e : i = k <;> simp [scale, Blk.co, deg, dist, e, Matrix.one_apply, mul_sub]

theorem IsTri.scale [IsLocalRing B] [IsLocalRing C] (φ : B →ₐ[O] C) [IsLocalHom φ.toRingHom] {P : Blk D B} (h : IsTri O P) (s : C) : IsTri O (scale φ s P) where
  chr v i := Rep.char_map φ.toRingHom (h.chr v i)
  wt v g i k a b := (congrArg φ (h.wt v g i k a b)).trans (φ.commutes _)
  cont v i k := (IsCont.const (s ^ dist i k)).mul ((h.cont v i k).localHom φ.toRingHom)
  mul v g g' := by
    ext i k
    simp only [TriangularBlockRetract.scale, Matrix.of_apply, Matrix.mul_apply, h.mul, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases a : Out (up v.1.1) i j
    · simp [h.out v g i j a]
    by_cases b : Out (up v.1.1) j k
    · simp [h.out v g' j k b]
    have : dist i k = dist i j + dist j k := by
      unfold dist Out at *
      split_ifs at a b <;> simp only [Fin.lt_def] at a b <;> omega
    rw [this, pow_add]; ring
  w := (congrArg φ h.w).trans (map_zero φ)
  out v g i k o := by simp [TriangularBlockRetract.scale, h.out v g i k o]
  diag v g i := by simp [TriangularBlockRetract.scale, dist, h.diag v g i]
  one v := by ext i k; by_cases e : i = k <;> simp [TriangularBlockRetract.scale, dist, h.one, e, Matrix.one_apply]

theorem exists_approx {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {σ : Type} (r : Ser O σ) (N : ℕ) :
    ∃ q ∈ Algebra.adjoin O (Set.range (Ser.X O (σ := σ))), r - q ∈ Ideal.span (Set.range (Ser.X O (σ := σ))) ^ N := by
  induction N generalizing r with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    suffices ∀ z ∈ Ideal.span (Set.range (Ser.X O (σ := σ))),
        ∃ q ∈ Algebra.adjoin O (Set.range (Ser.X O (σ := σ))), z - q ∈ Ideal.span (Set.range (Ser.X O (σ := σ))) ^ (N + 1) by
      obtain ⟨q, hq, e⟩ := this _ (Ser.sub_const_mem r)
      exact ⟨algebraMap O _ (Ser.const O r) + q, add_mem (Subalgebra.algebraMap_mem _ _) hq, by rwa [sub_add_eq_sub_sub]⟩
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact ⟨x, Algebra.subset_adjoin hx, by simp⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, ea⟩ := hx
      obtain ⟨b, hb, eb⟩ := hy
      exact ⟨a + b, add_mem ha hb, by rw [add_sub_add_comm]; exact add_mem ea eb⟩
    | smul c x hx ih' =>
      obtain ⟨q, hq, eq⟩ := ih'
      obtain ⟨c', hc, ec⟩ := ih c
      refine ⟨c' * q, mul_mem hc hq, ?_⟩
      rw [smul_eq_mul, show c * x - c' * q = (c - c') * x + c' * (x - q) by ring]
      exact add_mem (pow_succ (Ideal.span (Set.range (Ser.X O (σ := σ)))) N ▸ Ideal.mul_mem_mul ec hx) (Ideal.mul_mem_left _ _ eq)

theorem eq_zero_of_scale {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {B : Type} [CommRing B] [Algebra O B] {σ : Type} [IsCNL B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f] (d : σ → ℕ) (g : Ser O σ →ₐ[O] MvPowerSeries Unit B)
    (hg : ∀ a, g (Ser.X O a) = MvPowerSeries.X () ^ d a * MvPowerSeries.C (f (Ser.X O a))) {r} (h : g r = 0) : f r = 0 := by
  refine Rep.krull fun n => ?_
  obtain ⟨q, hq, e⟩ := exists_approx (p := p) r (n + 1)
  have k : ∃ Q : MvPolynomial Unit B, g q = Q ∧ f q = Q.eval fun _ => 1 := by
    clear e
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨MvPolynomial.X () ^ d a * MvPolynomial.C (f (Ser.X O a)), by simp [hg], by simp⟩
    | algebraMap c => exact ⟨MvPolynomial.C (algebraMap O B c), by simp [MvPowerSeries.algebraMap_apply], by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, a'⟩ := hx; obtain ⟨b, hb, b'⟩ := hy
      exact ⟨a + b, by simp [ha, hb], by simp [a', b']⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, a'⟩ := hx; obtain ⟨b, hb, b'⟩ := hy
      exact ⟨a * b, by simp [ha, hb], by simp [a', b']⟩
  obtain ⟨Q, hQ, hQ'⟩ := k
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have m (a) : f (Ser.X O a) ∈ maximalIdeal B := (Ser.isLocalHom_iff f).1 ‹_› a
  have mk : (Ideal.span (Set.range (Ser.X O (σ := σ)))).map g.toRingHom ≤ (maximalIdeal B).map (MvPowerSeries.C (σ := Unit)) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact (hg a).symm ▸ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (m a))
  have mf : (Ideal.span (Set.range (Ser.X O (σ := σ)))).map f.toRingHom ≤ maximalIdeal B := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact m a
  have e' : f (r - q) ∈ maximalIdeal B ^ (n + 1) := Ideal.pow_right_mono mf _ (Ideal.map_pow f.toRingHom _ _ ▸ Ideal.mem_map_of_mem f.toRingHom e)
  have e'' : g (r - q) ∈ ((maximalIdeal B) ^ (n + 1)).map (MvPowerSeries.C (σ := Unit)) := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono mk _ (Ideal.map_pow g.toRingHom _ _ ▸ Ideal.mem_map_of_mem g.toRingHom e)
  rw [map_sub, h, zero_sub, neg_mem_iff, hQ] at e''
  let π := Ideal.Quotient.mk (maximalIdeal B ^ (n + 1))
  have z : MvPowerSeries.map π (Q : MvPowerSeries Unit B) = 0 := by
    refine (Ideal.map_le_iff_le_comap (K := RingHom.ker (MvPowerSeries.map (σ := Unit) π))).2 (fun x hx => ?_) e''
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPowerSeries.map_C, show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  have z' : MvPolynomial.map π Q = 0 := MvPolynomial.coe_injective _ _ (by
    rw [MvPolynomial.coe_zero, ← z]; refine MvPowerSeries.ext fun x => ?_
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPowerSeries.coeff_map, MvPolynomial.coeff_coe])
  have : f q ∈ maximalIdeal B ^ (n + 1) := by
    rw [hQ', ← Ideal.Quotient.eq_zero_iff_mem]
    change π _ = 0
    rw [MvPolynomial.map_eval, z', map_zero]
  have fr : f r ∈ maximalIdeal B ^ (n + 1) := by simpa using add_mem e' this
  first
    | exact fr
    | exact Ideal.Quotient.eq_zero_iff_mem.2 fr

theorem ordinaryBlocks_le_of_isPrime {L : Ideal (𝔹 O D)} (q : L.IsPrime) (l : ordinaryBlockIdeal O D ≤ L) (h0 : (p : 𝔹 O D) ∉ L) : ordinaryBlockComponent O D ≤ L := by
  intro r hr
  have := FlaggedLoci.noeth l isNoetherianRing_quotient_triangularBlocks
  have := Ser.isCompleteNoetherianLocal_series_quotient q.ne_top
  have := FlaggedLoci.local_mk (O := O) L
  set f := Ideal.Quotient.mkₐ O L
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have P : IsTri O ((uB O D).map f) := (le_ker_iff f).1 fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (l hx)
  have : IsCNL (MvPowerSeries Unit (𝔹 O D ⧸ L)) := { isAdicComplete := isAdicComplete_mvPowerSeries Unit }
  let ι : (𝔹 O D ⧸ L) →ₐ[O] MvPowerSeries Unit (𝔹 O D ⧸ L) := { MvPowerSeries.C with commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }
  have : IsLocalHom ι.toRingHom := ⟨fun a u => by simpa [ι] using u.map (MvPowerSeries.constantCoeff (σ := Unit) (R := 𝔹 O D ⧸ L))⟩
  have : IsLocalHom (algebraMap O (MvPowerSeries Unit (𝔹 O D ⧸ L))) :=
    ⟨fun a u => (AnalyticLocalRing.loc (O := O) (B := 𝔹 O D ⧸ L)).1 a (by simpa [MvPowerSeries.algebraMap_apply] using u.map (MvPowerSeries.constantCoeff (σ := Unit) (R := 𝔹 O D ⧸ L)))⟩
  let Q := scale ι (MvPowerSeries.X ()) ((uB O D).map f)
  have co (a) : Q.co a = MvPowerSeries.X () ^ deg a * MvPowerSeries.C (f (Ser.X O a)) := by
    refine (scale_co ι.toRingHom _ ((uB O D).map f) a).trans ?_
    simp only [Rep.blk_co_map, uB, Rep.blk_co_of]; rfl
  have mem (a) : Q.co a ∈ maximalIdeal _ := by
    rw [co]; exact Ideal.mul_mem_left _ _ (map_nonunit ι.toRingHom _ ((Ser.isLocalHom_iff f).1 inferInstance a))
  have X (a) : Q.hom O (Ser.X O a) = Q.co a := Ser.ev_X mem a
  have : IsLocalHom (Q.hom O) := (Ser.isLocalHom_iff _).2 fun a => by rw [X]; exact mem a
  have lg : ordinaryBlockIdeal O D ≤ RingHom.ker (Q.hom O) := (le_ker_iff _).2 (by rw [Blk.map_hom mem]; exact P.scale ι _)
  have lc : IsDomain (MvPowerSeries Unit (𝔹 O D ⧸ L)) := inferInstance
  let χ := (MvPowerSeries.constantCoeff (σ := Unit) (R := 𝔹 O D ⧸ L)).comp (Q.hom O).toRingHom
  have q0 : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  have qg : (RingHom.ker (Q.hom O)).IsPrime := RingHom.ker_isPrime (Q.hom O).toRingHom
  have gχ : RingHom.ker (Q.hom O) ≤ RingHom.ker χ := fun x hx => by simp [χ, RingHom.mem_ker.1 hx]
  have pχ : (p : 𝔹 O D) ∉ RingHom.ker χ := fun m => h0 (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using m))
  have dχ : diagonalBlockIdeal O D ≤ RingHom.ker χ := sup_le (lg.trans gχ) <| Ideal.span_le.2 <| by
    rintro _ ⟨v, g, i, k, ne, rfl⟩
    have e := congrArg (fun P => P.c v g i k) (Blk.map_hom (O := O) mem)
    simp only [Blk.map_c, Matrix.map_apply] at e
    have d0 : dist i k ≠ 0 := fun z => ne (Fin.ext (by simp [dist] at z; omega))
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change MvPowerSeries.constantCoeff (Q.hom O ((uB O D).c v g i k)) = 0
    rw [e]
    simp [Q, scale, d0]
  have reg := regAt q0 (le_sup_left.trans dχ) pχ
  have e : sat (ordinaryBlockIdeal O D) (diagonalBlockIdeal O D) = sat (ordinaryBlockIdeal O D) (RingHom.ker χ) := reg.sat_eq isPrime_diagonalBlockIdeal le_sup_left dχ
  have hr' : r ∈ RingHom.ker (Q.hom O) := sat_le qg lg gχ (e.le hr)
  exact Ideal.Quotient.eq_zero_iff_mem.1 (eq_zero_of_scale (p := p) f deg (Q.hom O) (fun a => (X a).trans (co a)) hr')

theorem sat_triangularBlocks_eq_ordinaryBlocks {𝔩 : Ideal (𝔹 O D)} (q : 𝔩.IsPrime) (l : ordinaryBlockIdeal O D ≤ 𝔩) (h0 : (p : 𝔹 O D) ∉ 𝔩) : sat (ordinaryBlockIdeal O D) 𝔩 = ordinaryBlockComponent O D := by
  have le : sat (ordinaryBlockIdeal O D) 𝔩 ≤ 𝔩 := sat_le q l le_rfl
  have o : ordinaryBlockComponent O D ≤ sat (ordinaryBlockIdeal O D) 𝔩 := ordinaryBlocks_le_of_isPrime (regAt q l h0).isPrime_sat (le_sat q) fun m => h0 (le m)
  have P : (ordinaryBlockComponent O D).IsPrime := (regAt (O := O) (D := D) isPrime_diagonalBlockIdeal le_sup_left p_notMem).isPrime_sat
  exact (sat_le P (le_sat (isPrime_diagonalBlockIdeal (O := O) (D := D))) (o.trans le)).antisymm o

end ArtinAllFieldsProofs.TriangularBlockRetract
