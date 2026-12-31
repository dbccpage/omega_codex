import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.LatticeClass
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.MatrixEntries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.LinearChangeOfEntries
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K) (s : Bool)

def tubeCoordinate (i : F.Idx N) : Hol (MatrixDisc F N) := if Dg i then zY N F s i else qq 𝔈 s i

theorem zY_eq_sum_jac_smul (i) : zY N F s i = ∑ b, jac F s i.1 b • qq 𝔈 s (b, i.2) := by ext; simp [zY, lY, l_eq]
theorem entry_diag_eq_coord (k : Fin N) (b) : entry F k k (lA F (F.emb (s, b))) = tubeCoordinate F s (b, k, k) := (if_pos rfl).symm
theorem upperProj_coord (i) : prU N F (qq 𝔈 s i) = tubeCoordinate F s i.1 := by ext; simp [tubeCoordinate, Dg, i.2.ne]
theorem chart_eq (t) : chart N F s t = (MvPolynomial.aeval fun i => t • tubeCoordinate F s i).comp (mix (jac F s)) := MvPolynomial.algHom_ext fun i => by
  by_cases e : i.2.1 = i.2.2
  · simp [chart, mix, tubeCoordinate, Dg, e]
  · simp [chart, mix, tubeCoordinate, Dg, e, zY_eq_sum_jac_smul, Finset.smul_sum, smul_comm t]

variable {F s} {Φ : GL (Fin N) K → ℂ_[p]} {g : Pt p (Hol (MatrixDisc F N)) → ℂ_[p]} {x : Pt p (Hol (MatrixDisc F N))} {r : ℝ}
theorem apply_zY_eq_zero (h : ∀ i, x (tubeCoordinate F s i) = 0) (i) : x (zY N F s i) = 0 := by
  by_cases e : i.2.1 = i.2.2
  · simpa [tubeCoordinate, Dg, e] using h i
  · have (b : Fin F.a) : x.ev (qq 𝔈 s (b, i.2)) = 0 := by simpa [tubeCoordinate, Dg, e, x.ev_eq_zero] using h (b, i.2)
    exact x.ev_eq_zero.1 (by simp [zY_eq_sum_jac_smul, this])

theorem apply_zz_eq_zero_of_lt (h : x ∈ spec _ ∩ Tri F N) {i : F.Idx N} (l : i.2.2 < i.2.1) : x (tubeCoordinate F s i) = 0 :=
  (congrArg x (by ext; simp [tubeCoordinate, Dg, l.ne'])).trans (lower_zero h l (f := qq 𝔈 s i.1) (by simp [Curve.coord]))

theorem mapsTo_box {t : ℂ_[p]} (h : t ≠ 0) :
    MapsTo (Pt.comap (MvPolynomial.aeval fun i => t • tubeCoordinate F s i)) (InvertibleLocus F N ∩ Tri F N) (box Dg (triangularEntryList F.a N)) := fun x hx =>
  mem_box.2 ⟨fun b i j l => by simp [apply_zz_eq_zero_of_lt ⟨hx.1.1, hx.2⟩ (i := (b, i, j)) l],
    fun b k => by simpa [h, lY, entry_diag_eq_coord] using (det_ne_iff ⟨hx.1.1, hx.2⟩ _).1 (hx.1.2 (F.emb (s, b))) k⟩

theorem isOpen_off {R : Type} [CommRing R] [Algebra ℂ_[p] R] (s) (f : Emb p K → R) : IsOpen {x : Pt p R | ∀ σ, side σ ≠ s → x (f σ) ≠ 0} := by
  rw [setOf_forall]; refine isOpen_iInter_of_finite fun σ => ?_
  rw [setOf_forall]; exact isOpen_iInter_of_finite fun _ => isOpen_ne.preimage (Pt.continuous_val _)

variable (F s) in
theorem coh_circ {Ψ : Kˣ → ℂ_[p]} (h : IsCc Ψ) : ∀ᶠ r in 𝓝[>] 0, ∃ A ⊆ spec (EntryDisc F), IsCompact A ∧ (∀ x ∈ A, ∀ σ, x (lA F σ) ≠ 0) ∧
    Coh (spec _) A F.a (AlexanderSpanierDeRhamCochain.circ F s Ψ r) (AlexanderSpanierDeRhamCochain.circ F s Ψ r) := by
  obtain ⟨g, hg, e⟩ := exists_circ F s h
  have := thin_supp hg (fun x hx z => (zeros_eq (isZeros_l F s)).le ⟨hx, z⟩) (isOpen_off s (lA F)) fun a ha σ n => by
    simpa [cpt, l_pt, 𝔈.q_ξ_eq_zero, n] using mt (LocalModelProperties.extendByZeroFromUnits_of_not_isUnit Ψ) ha
  filter_upwards [nhdsWithin_le_nhds this, nhdsWithin_le_nhds (thin_const hg), self_mem_nhdsWithin] with r ⟨A, hA, cA, m⟩ con r0
  refine ⟨A ∩ ⋂ i, {x | x (lA F (F.emb (s, i))) = r}, fun x hx => (hA hx.1).1,
    cA.inter_right (isClosed_iInter fun i => isClosed_eq (Pt.continuous_val _) continuous_const), fun x hx σ => ?_, ?_⟩
  · by_cases n : side σ = s
    · obtain ⟨i, rfl⟩ := exists_emb F s n
      exact ne_of_eq_of_ne (mem_iInter.1 hx.2 i :) (ne_of_gt r0)
    · exact (hA hx.1).2 σ n
  · rw [e]
    exact (((Coh.prod fun i => cohomologous_rim_self r (lA F (F.emb (s, i)))).step hg.finite fun x hx k => con x hx fun i => le_of_eq (k i)).cast (by simp)).mono
      fun x hx k => ⟨m x hx (fun i => le_of_eq (k.1 i)) k.2, mem_iInter.2 k.1⟩

theorem card_diag_add_two_mul_card_upper : (F.a : ℤ) * Fintype.card (Fin N) + 2 * Fintype.card (Up N F) = dimY F N := by
  refine .trans ?_ (topClassDegree_upperIndexList (a := F.a) (N := N))
  simp [topClassDegree, triangularEntryList, Function.comp_def, Dg, fun i : Up N F => i.2.ne, List.length_product, mul_comm, -List.map_subtype]

variable (hg : IsTube (spec (MatrixDisc F N)) (tubeCoordinate F s) (cpt (MatrixDisc F N) ∘ F.pt s) (ext0 Φ) g)
include hg

theorem tube_exact : ∃ ρ > 0, ∀ {A k φ ψ}, Coh (InvertibleLocus F N ∩ Tri F N) A k φ ψ → IsClosed A →
    (∀ x ∈ A, ∀ i ∈ triangularEntryList F.a N, x (tubeCoordinate F s i) ≤ ρ ∧ (Dg i → x (tubeCoordinate F s i) ≠ 0)) → deRhamComplex.Exact (InvertibleLocus F N ∩ Tri F N) k (AlexanderSpanierDeRhamCochain.step g * φ - AlexanderSpanierDeRhamCochain.step g * ψ) := by
  have := thin_supp hg (fun x hx z => mem_range_point_of_coord_eq_zero F s hx (apply_zY_eq_zero z)) (isOpen_off s fun σ => (lY F N σ).det) fun a ha σ n => by
    obtain ⟨m, rfl⟩ := not_not.1 (mt (LocalModelProperties.extendByZeroFromUnits_of_not_isUnit Φ) ha)
    exact det_pt F s n m
  obtain ⟨ρ, ρ0, ⟨B, hB, cB, m⟩, con⟩ := (this.and (thin_const hg)).exists_gt
  refine ⟨ρ, ρ0, fun {A k φ ψ} H cl h => ?_⟩
  have sm x (hx : x ∈ InvertibleLocus F N ∩ Tri F N) (a : x ∈ A) i : x (tubeCoordinate F s i) ≤ ρ :=
    (le_or_gt i.2.1 i.2.2).elim (fun l => (h x a i (mem_upperIndexList.2 l)).1) fun l => (apply_zz_eq_zero_of_lt ⟨hx.1.1, hx.2⟩ l).trans_le ρ0.le
  refine ((H.step hg.finite fun x hx a => con x hx.1.1 (sm x hx a)).mono (A' := B ∩ (A ∩ Tri F N))
    fun x hx a => ⟨m x hx.1.1 (sm x hx a.1) a.2, a.1, hx.2⟩).exact (fun x hx => ⟨⟨(hB hx.1).1, fun σ => ?_⟩, hx.2.2⟩) (cB.inter_right (cl.inter (closed_tri F)))
  by_cases n : side σ = s
  · obtain ⟨b, rfl⟩ := exists_emb F s n
    refine (det_ne_iff ⟨(hB hx.1).1, hx.2.2⟩ _).2 fun k => ?_
    rw [lY, Matrix.of_apply, entry_diag_eq_coord]; exact (h x hx.2.1 (b, k, k) (mem_upperIndexList.2 le_rfl)).2 rfl
  · exact (hB hx.1).2 σ n

variable {Ψ : Fin N → Kˣ → ℂ_[p]} (hΨ : ∀ k, IsCc (Ψ k)) (hΦ : ∀ b : GL (Fin N) K, b.1.BlockTriangular id →
    Φ b = indicator {b : GL (Fin N) K | ∀ i j, i < j → ‖b i j‖ ≤ 1} (fun b => ∏ k, ext0 (Ψ k) (b k k)) b)
  {u : Pt p (Hol (𝔈.disc (Up N F))) → ℂ_[p]} (hu : Tube 𝔈 s ((lat N F : Set (Up N F → Q2 p)).indicator 1) u)
include hΨ hΦ hu

theorem split : ∀ᶠ r in 𝓝 0, 0 ≤ r → ∀ x ∈ spec _ ∩ Tri F N, gm x (AlexanderSpanierDeRhamCochain.step g * om Dg (triangularEntryList F.a N) r (tubeCoordinate F s)) =
    gm x (AlexanderSpanierDeRhamCochain.prod (fun k => AlexanderSpanierDeRhamCochain.map (entry F k k) (AlexanderSpanierDeRhamCochain.circ F s (Ψ k) r)) * AlexanderSpanierDeRhamCochain.map (prU N F) (cl 𝔈 s u r)) := by
  choose d hd e using fun k => exists_circ F s (hΨ k)
  choose A hA cA mA using fun k => tube_supp (hd k)
  obtain ⟨B, hB, cB, mB⟩ := tube_supp hu
  have con : ∀ᶠ r in 𝓝 0, ∀ x ∈ spec (MatrixDisc F N), (∀ i, x (tubeCoordinate F s i) ≤ r) →
      (∀ k, ∀ᶠ y in 𝓝 x, (d k ∘ Pt.comap (entry F k k)) y = (d k ∘ Pt.comap (entry F k k)) x) ∧
      ∀ᶠ y in 𝓝 x, (u ∘ Pt.comap (prU N F)) y = (u ∘ Pt.comap (prU N F)) x := by
    filter_upwards [eventually_all.2 fun k => thin_const (hd k), thin_const hu] with r a b x hx l
    exact ⟨fun k => ((Pt.continuous_comap _).tendsto x).eventually (a k _ (mapsTo_entry k k hx) fun i => by rw [Pt.comap_apply, entry_diag_eq_coord]; exact l _),
      ((Pt.continuous_comap _).tendsto x).eventually (b _ (mapsTo_upperProj F hx) fun i => by rw [Pt.comap_apply, upperProj_coord]; exact l _)⟩
  have eq := thin_eq (g' := fun x => (∏ k, (d k ∘ Pt.comap (entry F k k)) x) * (u ∘ Pt.comap (prU N F)) x) hg (closed_tri F)
    (fun x hx => hx.1.1) (compact_tri hA cA hB cB) (fun x hx n => ⟨hx, fun k => mA k _ (mapsTo_entry k k hx.1)
      (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul n) k (Finset.mem_univ k)), mB _ (mapsTo_upperProj F hx.1) (right_ne_zero_of_mul n)⟩) fun x hx z => by
      obtain ⟨a, b⟩ := con.self_of_nhds x hx.1 fun i => (z i).le
      filter_upwards [eventually_all.2 a, b] with y a b
      obtain ⟨m, rfl⟩ := mem_range_point_of_coord_eq_zero F s hx.1 (apply_zY_eq_zero z)
      rw [hg.eq, extendZero_triangular_eq_prod F s hΦ hx.2]
      simp only [a, b, ← hu.eq, ← (hd _).eq]
      exact congrArg₂ _ (Finset.prod_congr rfl fun k _ => congrArg (d k) (Pt.ext fun f => congrArg norm (ev_entry k k _ f)))
        (congrArg u (Pt.ext fun f => congrArg norm (eval_upperProj F _ f)))
  filter_upwards [con, eq, thin_const hg] with r con eq cg r0 x hx
  simp only [om_upperIndexList, e, cl, map_mul, map_coprod, AlexanderSpanierDeRhamCochain.map_step, AlexanderSpanierDeRhamCochain.map_radialCocycle, AlexanderSpanierDeRhamCochain.map_top, entry_diag_eq_coord, upperProj_coord]
  by_cases l : ∀ i, x (tubeCoordinate F s i) ≤ r
  · rw [gm_prod_step (con x hx.1 l).1, gm_step (con x hx.1 l).2, gm_step (cg x hx.1 l), smul_one_mul, smul_one_mul, smul_mul_smul_comm, eq x hx l]
  obtain ⟨⟨b, i, j⟩, n⟩ := not_forall.1 l
  obtain l | rfl | l := lt_trichotomy i j
  · rw [gm_prod_zero (⟨(b, i, j), l⟩ : Up N F) (by exact gm_top (mt le_of_eq n))]; simp
  · have := gm_prod_zero (φ := fun b => AlexanderSpanierDeRhamCochain.radialCocycle r (tubeCoordinate F s (b, i, i))) b (gm_rim_eq_zero (mt le_of_eq n))
    rw [gm_prod_zero i (by exact this), gm_prod_zero i (by rw [map_mul, this, mul_zero])]; simp
  · exact (n ((apply_zz_eq_zero_of_lt hx l).trans_le r0)).elim

theorem exact_omega_sub_prod {c : ℂ_[p]} (hc : ∀ᶠ r in 𝓝[>] 0, deRhamComplex.Exact (spec _) (2 * Fintype.card (Up N F)) (cl 𝔈 s u r - c • AlexanderSpanierDeRhamCochain.topOf _)) :
    ∀ᶠ r in 𝓝[>] 0, deRhamComplex.Exact (InvertibleLocus F N ∩ Tri F N) (dimY F N) (AlexanderSpanierDeRhamCochain.step g * om Dg (triangularEntryList F.a N) r (tubeCoordinate F s) -
      c • (AlexanderSpanierDeRhamCochain.prod (fun k => AlexanderSpanierDeRhamCochain.map (entry F k k) (AlexanderSpanierDeRhamCochain.circ F s (Ψ k) r)) * AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N)) := by
  filter_upwards [hc, eventually_all.2 fun k => coh_circ F s (hΨ k), nhdsWithin_le_nhds (split hg hΨ hΦ hu), Ioc_mem_nhdsGT one_pos] with r hc H e hr
  choose A hA cA ne H using H
  obtain ⟨B, hB, cB, H'⟩ := Coh.of_exact (ψ := cl 𝔈 s u r) ((Top.closed _).smul c) (by simpa only [neg_sub] using hc.neg)
  have top : AlexanderSpanierDeRhamCochain.map (prU N F) (AlexanderSpanierDeRhamCochain.topOf _) = AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N := by
    rw [AlexanderSpanierDeRhamCochain.topOf, map_coprod]
    exact congrArg _ (funext fun i => by rw [AlexanderSpanierDeRhamCochain.map_top, prU, PerfectoidCovers.pull_coord (isMor_upperProj F) (i := i.1) fun _ => rfl])
  have := (((Coh.prod fun k => (H k).map (Z' := InvertibleLocus F N ∩ Tri F N) fun x hx => mapsTo_entry k k hx.1.1).mul
    (H'.symm.map fun x hx => mapsTo_upperProj F hx.1.1)).cast card_diag_add_two_mul_card_upper).congr
    (deg_mul (AlexanderSpanierDeRhamCochain.deg_step hg.finite) (omega_smul_cohomologous (Z := ∅) (c := 1) Dg (triangularEntryList F.a N) (tubeCoordinate F s) hr.1 (by simpa using hr.2)).right ((zero_add _).trans topClassDegree_upperIndexList))
    fun x hx => e hr.1.le x ⟨hx.1.1, hx.2⟩
  rw [map_smul, top, mul_smul_comm] at this
  refine Coh.exact (this.mono ?_) ?_ (compact_tri hA cA hB cB)
  exacts [fun x hx m => ⟨⟨hx.1.1, hx.2⟩, m⟩, fun x hx => ⟨⟨hx.1.1, fun σ => (det_ne_iff hx.1 σ).2 fun k => ne k _ (hx.2.1 k) σ⟩, hx.1.2⟩]
end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
