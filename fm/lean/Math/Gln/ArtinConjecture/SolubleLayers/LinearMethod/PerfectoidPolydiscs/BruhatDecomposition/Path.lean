import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.HoledDisc
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Divisibility
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} {N : ℕ}

theorem HoledPerfectoidDisc.coprime_holedPerfectoidBall (𝔅 : FarguesFontaineRing Λ) {Z : Set (Pt p R)} {ι : Ω →ₐ[ℂ_[p]] R} (hι : ∀ x ∈ Z, ∀ a, x (ι a) = ‖a‖) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) {m}
    {χ : I → Hol Λ.B1.D →ₐ[ℂ_[p]] Ω} {y : Fin F.a → Hol Λ.B1.D →ₐ[ℂ_[p]] Ω} (hy : ∀ j, .of (y j) ∈ spec Λ.B1.D) (ne : ∀ j, 𝔅.one (y j) ≠ 0)
    (cov : ∀ φ, 𝔅.one φ ∈ Submodule.span K (.range fun j => 𝔅.one (y j)) → .of φ ∈ ball Λ.B1.D ρ → ∃ j, ‖φ (rt Λ m) - χ j (rt Λ m)‖ < ρ) :
    ∃ M, ∀ (Ω' : Geo p) (φ : R ⊗[ℂ_[p]] Hol Λ.B1.D →ₐ[ℂ_[p]] Ω'), .of φ ∈ holedPerfectoidBall Z ι ρ m χ →
      Coprime 𝔅 M (𝔅.one (φ.comp includeRight)) (∏ j, 𝔅.one (((φ.comp includeLeft).comp ι).comp (y j))) := by
  obtain ⟨B, hB⟩ := norm_bdd 𝔅 hρ
  obtain ⟨δ, δ0, hδ⟩ := of_norm 𝔅 hρ (rt Λ m) hρ.1
  obtain ⟨ε, ε0, hε⟩ := of_norm 𝔅 hρ (Hol.coord _ 0 1) hρ.1
  have sm {r : ℝ} (h : 0 < r) := tendsto_inv_atTop_zero.eventually_le_const h
  obtain ⟨A, ⟨A0, AB⟩, ⟨Aδ, Aε⟩, Ay⟩ := (((eventually_gt_atTop 0).and (eventually_ge_atTop B)).and (((sm δ0).and (sm ε0)).and
    (eventually_all.2 fun j => (sm (norm_pos_iff.2 (ne j))).and (eventually_ge_atTop ‖𝔅.one (y j)‖)))).exists
  refine (exists_coprime 𝔅 A0).imp fun M H Ω' φ h => ?_
  set i := (φ.comp includeLeft).comp ι
  set b := φ.comp includeRight
  have hi : ∀ a, ‖i a‖ = ‖a‖ := hι _ h.1.1
  have hb : .of b ∈ ball Λ.B1.D ρ := h.1.2
  refine H _ _ _ ((𝔅.isSec_one _).bij.1 (ball_le hρ hb)) ((hB _ hb).trans AB) fun j => ?_
  rw [(Ext.one (hy j)).norm hi]
  refine ⟨(𝔅.isSec_one _).bij.1 (comp_mem hi (hy j)), (Ay j).1, (Ay j).2, fun k => not_lt.1 fun lt => ?_⟩
  obtain ⟨ψ, hψ, e⟩ := (𝔅.isSec_one _).bij.2.2 (Submodule.smul_mem _ k ((𝔅.isSec_one _).bij.1 (hy j)))
  rw [Set.mem_setOf_eq] at hψ
  rw [← (Ext.eq_iff hi (.one hψ) (.smul (.one (hy j)) k)).1 e] at lt
  obtain ⟨l, hl⟩ := cov ψ (e ▸ Submodule.smul_mem _ k (Submodule.subset_span ⟨j, rfl⟩)) (BerkovichPoints.mem_ball hρ hψ (Fin.forall_fin_one.2 (by
    simpa [hi] using (IsUltrametricDist.norm_add_le_max _ (b (Hol.coord _ 0 1))).trans
      (max_le ((norm_sub_rev _ _).trans_le (hε _ _ hb (comp_mem hi hψ) (lt.trans_le Aε)).le) (BerkovichPoints.coord_le hb 0)))))
  rw [← hi, map_sub] at hl
  exact (h.2 l).not_gt (by rw [Pt.of_apply, map_sub]; exact near_trans (hδ _ _ hb (comp_mem hi hψ) (lt.trans_le Aδ)) hl)

open HoledPerfectoidDisc in
theorem exists_path (𝔅 : FarguesFontaineRing Λ) {Z : Set (Pt p R)} (hZ : IsSpace Z) {ι : Ω →ₐ[ℂ_[p]] R} (hι : ∀ x ∈ Z, ∀ a, x (ι a) = ‖a‖)
    {c : Hol (EntryDisc F) →ₐ[ℂ_[p]] Ω} (hc : .of c ∈ spec _) (ne : 𝔅.ent c ≠ 0) (u : Kˣ) :
    ∃ D b, IsPath 𝔅 Z (ι.comp c) u (Set.range (AlexanderSpanierDeRhamCochain.map ι)) D b := by
  obtain ⟨y, hy, ey⟩ := exists_legs (j := F.m) ((𝔅.isSec_ent Ω).bij.1 hc)
  have := FiniteDimensional.span_of_finite K (Set.finite_range fun j => 𝔅.one (y j))
  set V := Submodule.span K (.range fun j => 𝔅.one (y j))
  obtain ⟨b, nb, hb⟩ := exists_outside 𝔅 V
  obtain ⟨ρ, ⟨hρ, b1⟩, ⟨-, b2⟩, pρ, -⟩ := ((bdd 𝔅 ‖𝔅.one b‖).and ((bdd 𝔅 ‖𝔅.one (b.comp (dilationPullback Λ u))‖).and
    (Ioo_mem_nhdsLT (Ser.norm_p_lt (p := p))))).exists
  have far {b} (nb : 𝔅.one b ∉ V) (hb : .of b ∈ ball Λ.B1.D ρ) : ∀ᶠ m in atTop, ∀ {J : Type} {χ : J → Hol Λ.B1.D →ₐ[ℂ_[p]] Ω},
      (∀ j, .of (χ j) ∈ ball Λ.B1.D ρ ∧ 𝔅.one (χ j) ∈ V) → Clear ρ m χ b := by
    obtain ⟨r, r0, h⟩ := Metric.isOpen_iff.1 (proper (p := p) V).2.1 _ nb
    exact (to_norm 𝔅 hρ pρ r0).mono fun m H _ _ k => ⟨hb, fun j => H _ _ hb (k j).1 (not_lt.1 fun lt => h (mem_ball_iff_norm'.2 lt) (k j).2)⟩
  obtain ⟨m, c1, c2⟩ := ((far nb (b1 _ hb le_rfl)).and (far (b := b.comp (dilationPullback Λ u))
    (by rwa [dilationPullback, (𝔅.isSec_one Ω).smul b hb, V.smul_mem_iff u.ne_zero]) (b2 _ (Hol.mapsTo_pull ((Λ.B1.smul_mor u).mono le_top) hb) le_rfl))).exists
  obtain ⟨J, fin, χ, mem, sep, cov⟩ := exists_net 𝔅 hρ (rt Λ m) hρ.1 V
  refine ⟨holedPerfectoidBall Z ι ρ m χ, ι.comp b, proper_holedPerfectoidBall hρ.2, fun _ h => ball_le hρ h.1.2, (c1 mem).maps hι, (c2 mem).maps hι, ?_, fun U o k ω cl => ?_⟩
  · refine (coprime_holedPerfectoidBall 𝔅 hι hρ hy (fun j e => ne (ey.symm.trans (Finset.prod_eq_zero (Finset.mem_univ j) e))) cov).imp fun M H Ω' φ h => ?_
    have := H Ω' φ h
    rwa [(Ext.eq_iff (i := (φ.comp includeLeft).comp ι) (hι _ h.1.1) (.prod fun j => .one (hy j)) (.ent hc)).1 ey] at this
  have le : U ⊆ Z := o.choose_spec.2.le.trans Set.inter_subset_left
  rw [above_holedPerfectoidBall le] at cl
  obtain ⟨φ, ψ, cψ, H⟩ := homotopy hι hρ pρ (fun j => (mem j).1) sep le (hZ.openIn o) cl
  obtain ⟨κ, a, e⟩ := H _ (c2 mem)
  obtain ⟨κ', a', e'⟩ := H _ (c1 mem)
  refine ⟨J, fin, ψ, fun j => AlexanderSpanierDeRhamCochain.map ι (κ j) - AlexanderSpanierDeRhamCochain.map ι (κ' j), fun j => ⟨cψ j, ⟨sub_mem (a j).1 (a' j).1, fun x h => sub_mem ((a j).2 x h) ((a' j).2 x h),
    fun x h => by rw [map_sub]; exact sub_mem ((a j).3 x h) ((a' j).3 x h)⟩, _, map_sub _ _ _⟩, ?_⟩
  convert e.sub e' using 1
  simp only [mul_sub, Finset.sum_sub_distrib, AlgHom.comp_assoc]; abel
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
