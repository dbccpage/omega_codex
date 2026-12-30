import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniversalFamilyImage.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalPQuotientGenerators
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal Filter Topology IsLocalRing
variable {p : ℕ} [Fact p.Prime]

theorem lift_one {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R]
    {x : G → Mat n R} (h : IsLift x) : x 1 = 1 := by
  have e : (x 1).map (residue R) = 1 := DomainFamilyAlgebra.res_iff.1 (h.res 1)
  have u : IsUnit (x 1).det := by
    apply isUnit_of_map_unit (residue R)
    rw [RingHom.map_det, RingHom.mapMatrix_apply, e, Matrix.det_one]
    exact isUnit_one
  refine ((Matrix.isUnit_iff_isUnit_det _).2 u).mul_left_cancel ?_
  rw [mul_one, ← h.mul, one_mul]

theorem approx {E : PField p} (A : Dom E) {n : ℕ} {𝒦 : PField p} (T : Finset 𝒦.fixingSubgroup)
    (hT : ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q →
      ∀ φ : 𝒦.fixingSubgroup →* Q, (∀ᶠ g in 𝓝 1, φ g = 1) → ∀ s, φ s ∈ Submonoid.closure (φ '' ↑T))
    {ρ : 𝒦.fixingSubgroup → Mat n A} (hl : IsLift ρ) (s : 𝒦.fixingSubgroup) (k : ℕ) :
    ∃ g ∈ Submonoid.closure (T : Set 𝒦.fixingSubgroup), ∀ i j, ρ s i j - ρ g i j ∈ maximalIdeal A ^ k := by
  have := A.fin
  let mk := Ideal.Quotient.mk (maximalIdeal A ^ k)
  have := finite_quot A k
  let ψ : 𝒦.fixingSubgroup →* Mat n (A ⧸ maximalIdeal A ^ k) :=
    { toFun g := (ρ g).map mk
      map_one' := by simp [lift_one hl]
      map_mul' a b := by rw [hl.mul, Matrix.map_mul] }
  let φ := ψ.toHomUnits
  have hJ : ((maximalIdeal A).map mk) ^ k = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have hpJ : (p : A ⧸ maximalIdeal A ^ k) ∈ (maximalIdeal A).map mk := by
    rw [← map_natCast mk]; exact Ideal.mem_map_of_mem _ A.p_nonunit
  have hP : IsPGroup p φ.range := isPGroup_units hJ hpJ φ.range fun g ⟨a, ha⟩ i j => by
    subst ha
    have h1 : ((φ a).1 - 1) i j = mk ((ρ a - 1) i j) := (DomainFamilyAlgebra.map_sub_one mk (ρ a) i j)
    rw [h1]
    exact Ideal.mem_map_of_mem _ (hl.res a i j)
  have ev : ∀ᶠ g in 𝓝 1, φ.rangeRestrict g = 1 := by
    have h1 : ∀ᶠ g in 𝓝 1, ∀ i j, ρ g i j - ρ 1 i j ∈ maximalIdeal A ^ k :=
      eventually_all.2 fun i => eventually_all.2 fun j => isCont_self_iff.1 (DomainFamilyAlgebra.isCont_mat.1 hl.cont i j) k 1
    filter_upwards [h1] with g hg
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    change mk (ρ g i j) = (1 : Mat n (A ⧸ maximalIdeal A ^ k)) i j
    rw [show mk (ρ g i j) = mk (ρ 1 i j) from Ideal.Quotient.eq.2 (hg i j), lift_one hl]
    simp [Matrix.one_apply, apply_ite mk]
  have h := hT φ.range hP φ.rangeRestrict ev s
  rw [← MonoidHom.map_mclosure] at h
  obtain ⟨g, hg, e⟩ := Submonoid.mem_map.1 h
  refine ⟨g, hg, fun i j => Ideal.Quotient.eq.1 ?_⟩
  exact (congrFun (congrFun (congrArg (fun x : φ.range => ((x : (Mat n (A ⧸ maximalIdeal A ^ k))ˣ) : Mat n (A ⧸ maximalIdeal A ^ k))) e) i) j).symm

theorem l8image : ST.l8image (p := p) := by
  intro C 𝒦 _ I _ E ϖ hϖ A w ρ z hl hw hz hrep
  obtain ⟨fdE, -, -, hlt, -, hdvd⟩ := hϖ
  have := A.fd
  have := A.fin
  have hϖu : ¬ IsUnit ϖ := IntegerSubring₂.not_isUnit.2 hlt
  have hϖ0 : algebraMap (IntegerSubring₂ E) A ϖ ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := hdvd
    refine NeZero.ne (p : A) ?_
    rw [← map_natCast (algebraMap (IntegerSubring₂ E) A), hc, map_mul, map_pow, h, zero_pow three_ne_zero, zero_mul]
  choose cw hcwm hcw using Ideal.mem_span_singleton_mul.1 hw
  choose cz hczm hcz using fun u i => Ideal.mem_span_singleton_mul.1 (hz u i)
  choose cr hcrm hcr using fun u s i j => Ideal.mem_span_singleton_mul.1 (hrep u s i j)
  obtain ⟨T, hT⟩ := exists_gen 𝒦
  let G : Set A := insert cw ((Set.range fun a : I × Fin C.N => cz a.1 a.2) ∪
    Set.range fun a : I × T × Fin (2 * C.b + 1) × Fin (2 * C.b + 1) => cr a.1 a.2.1 a.2.2.1 a.2.2.2)
  have hfin : G.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert _
  have hG : ∀ d ∈ G, d ∈ maximalIdeal A := by
    rintro d (rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩)
    exacts [hcwm, hczm _ _, hcrm _ _ _ _]
  obtain ⟨Z, ι, inj, hι, loc, sub, top⟩ := sub A G hfin hG
  have := Z.fin
  let ϖZ : Z := algebraMap (IntegerSubring₂ E) Z ϖ
  have hϖZ : ι ϖZ = algebraMap (IntegerSubring₂ E) A ϖ := hι ϖ
  have pim : ∀ {c : Z}, ι c ∈ maximalIdeal A → ϖZ * c ∈ piM ϖ Z := fun hc =>
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) fun hu => hc (hu.map ι)
  obtain ⟨w', hw'⟩ := sub (show cw ∈ G from .inl rfl)
  choose z' hz' using fun u i => sub (show cz u i ∈ G from .inr (.inl ⟨(u, i), rfl⟩))
  have mem : ∀ u s i j, ∃ c, ι c = cr u s i j := fun u s i j => by
    let M : Submonoid 𝒦.fixingSubgroup :=
      { carrier := {g | ∀ i j, ∃ h, (ρ u g - 1) i j = algebraMap (IntegerSubring₂ E) A ϖ * ι h}
        one_mem' := fun i j => ⟨0, by simp [lift_one (hl u)]⟩
        mul_mem' := fun {a b} ha hb i j => by
          choose x hx using ha
          choose y hy using hb
          refine ⟨x i j + y i j + ∑ l, x i l * (ϖZ * y l j), ?_⟩
          have e : ρ u (a * b) - 1 = (ρ u a - 1) + (ρ u b - 1) + (ρ u a - 1) * (ρ u b - 1) := by
            rw [(hl u).mul]; noncomm_ring
          simp only [e, Matrix.add_apply, Matrix.mul_apply, hx, hy, map_add, map_sum, map_mul, hϖZ, mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring }
    have le : Submonoid.closure (T : Set 𝒦.fixingSubgroup) ≤ M := Submonoid.closure_le.2 fun g hg i j =>
      (sub (show cr u g i j ∈ G from .inr (.inr ⟨(u, ⟨g, hg⟩, i, j), rfl⟩))).imp fun c hc => by rw [hc, hcr]
    have seq : ∀ k, ∃ h : Z, algebraMap (IntegerSubring₂ E) A ϖ * cr u s i j - algebraMap (IntegerSubring₂ E) A ϖ * ι h ∈ maximalIdeal A ^ k := fun k => by
      obtain ⟨g, hg, e⟩ := approx A T hT (hl u) s k
      obtain ⟨h, eh⟩ := le hg i j
      refine ⟨h, ?_⟩
      rw [hcr, ← eh]
      simpa using e i j
    choose h eh using seq
    obtain ⟨L, hL⟩ := exists_lim Z h
    refine ⟨L, (mul_left_cancel₀ hϖ0 (sub_eq_zero.1 (haus fun n => ?_))).symm⟩
    obtain ⟨k, hk, e⟩ := hL n n
    convert sub_mem (Ideal.pow_le_pow_right hk (eh k)) (Ideal.mul_mem_left _ (algebraMap (IntegerSubring₂ E) A ϖ) (map_pow_mem ι e)) using 1
    rw [map_sub]; ring
  choose r hr using mem
  let ρZ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z := fun u s => 1 + Matrix.of fun i j => ϖZ * r u s i j
  let zZ : I → Fin C.N → Z := fun u i => 1 + ϖZ * z' u i
  have hρ : ∀ u s, (ρZ u s).map ι = ρ u s := fun u s => Matrix.ext fun i j => by
    simp only [ρZ, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add, map_mul, hϖZ, hr, hcr, Matrix.one_apply, apply_ite ι, map_one, map_zero, Matrix.sub_apply]
    ring
  have hzZ : ∀ u i, ι (zZ u i) = z u i := fun u i => by simp [zZ, hϖZ, hz', hcz]
  have hrZ : ∀ u s i j, (ρZ u s - 1) i j ∈ piM ϖ Z := fun u s i j => by
    simpa [ρZ] using pim (c := r u s i j) (by rw [hr]; exact hcrm u s i j)
  have piM_le : piM ϖ Z ≤ maximalIdeal Z := Ideal.mul_le_right
  refine ⟨Z, ι, ϖZ * w', ρZ, zZ, inj, by rw [map_mul, hϖZ, hw', hcw], hρ, hzZ, ⟨fun u => ⟨?_, ?_, ?_⟩, ?_, ?_, hrZ, ?_⟩, ?_, ?_⟩
  · intro a b
    apply Matrix.map_injective inj
    change (ρZ u (a * b)).map ι = (ρZ u a * ρZ u b).map ι
    rw [Matrix.map_mul, hρ, hρ, hρ, (hl u).mul]
  · refine DomainFamilyAlgebra.isCont_mat.2 fun i j => isCont_self_iff.2 fun N t => ?_
    obtain ⟨n, hn⟩ := chevalley_lemma_of_injective ι inj N
    refine (isCont_self_iff.1 (DomainFamilyAlgebra.isCont_mat.1 (hl u).cont i j) n t).mono fun t' h => hn _ ?_
    rw [map_sub]
    simpa [← hρ] using h
  · exact fun s i j => piM_le (hrZ u s i j)
  · exact pim (by rw [hw']; exact hcwm)
  · exact fun u i => by simpa [zZ] using pim (c := z' u i) (by rw [hz']; exact hczm u i)
  · intro a k
    obtain ⟨q, hq, e⟩ := top a k
    refine ⟨q, Algebra.adjoin_mono ?_ hq, e⟩
    rintro c (hc | ⟨x, hc⟩ | ⟨x, hc⟩)
    · exact .inl (congrArg (ϖZ * ·) (inj (hc.trans hw'.symm)))
    · refine .inr (.inl ⟨x.1, x.2, ?_⟩)
      rw [inj (hc.symm.trans (hz' x.1 x.2).symm)]
      simp [zZ, ϖZ]
    · refine .inr (.inr ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, ?_⟩)
      rw [inj (hc.symm.trans (hr _ _ _ _).symm)]
      simp [ρZ, ϖZ]
  · intro a
    exact Z.exists_pt (a.f.comp ι) fun o => by rw [RingHom.comp_apply, hι]; exact a.lin o
  · intro P hP c hc
    refine inj ((A.dense (ι c) fun a _ => ?_).trans (map_zero ι).symm)
    obtain ⟨b, hb⟩ := Z.exists_pt (a.f.comp ι) fun o => by rw [RingHom.comp_apply, hι]; exact a.lin o
    simpa [hb] using hc b (hP a b hb)

end ArtinAllFieldsProofs.LocalPQuotientGenerators
