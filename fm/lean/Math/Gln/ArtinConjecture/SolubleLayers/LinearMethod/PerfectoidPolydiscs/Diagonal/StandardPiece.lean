import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.OpenMapping
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PushforwardDefs
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
open C.Rec Loc 
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}

variable (Λ) in
def blkMap (k : Fin N) : Hol (LegDisc Λ (Fin F.a)) →ₐ[ℂ_[p]] Hol (LegDisc Λ (LegIndex F N)) := Hol.pull _ _ fun y i => y (k, i)
theorem mor_blk (k : Fin N) : (LegDisc Λ (LegIndex F N)).IsMor (LegDisc Λ (Fin F.a)) ⊤ fun y i => y (k, i) := PerfectoidCovers.mor_pi fun _ => PerfectoidCovers.mor_legAt _
theorem blk_legAt (k : Fin N) (i) : (blkMap Λ k).comp (legAt Λ i) = legAt Λ (k, i) := PerfectoidCovers.pull_comp (mor_blk k) (PerfectoidCovers.mor_legAt i)
def blk (k : Fin N) (y : Pt p (Hol (LegDisc Λ (LegIndex F N)))) : Pt p (Hol (LegDisc Λ (Fin F.a))) := y.comap (blkMap Λ k)
@[simp] theorem leg_blk (k : Fin N) (i y) : leg i (blk (Λ := Λ) k y) = leg (k, i) y := by simp only [leg, blk, Pt.comap_comap, blk_legAt]
theorem blk_spec (k : Fin N) {y} (h : y ∈ spec _) : blk (Λ := Λ) k y ∈ spec _ := Hol.mapsTo_pull (mor_blk k) h

variable {𝔅} {z : Pt p (Hol (MatrixLegDisc Λ N))} {t t' : Fin N → Kˣ} {U Q : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} {A : Set Kˣ} {x : Pt p (Hol (MatrixDisc F N))}
theorem entry_std (hz : z ∈ spec _) (h : 𝔅.IsStd t z) {k} {u : Fin F.a → Kˣ} (e : ∏ i, u i = t k) :
    mu ((blk k (z.comap (prP Λ N))).comap (monomialPullback Λ u 1)) = (z.comap (prY Λ N)).comap (entry F k k) := by
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  have m : .of ((φ.comp (prP Λ N)).comp (blkMap Λ k)) ∈ spec _ := blk_spec k (mapsTo_comap_prP hz)
  refine congrArg Pt.of ((comp_mulMap 𝔅 (PerfectoidCovers.comp_mem (mapsTo_entry k k) (PerfectoidCovers.comp_mem mapsTo_comap_prY hz)) (PerfectoidCovers.comp_mem (mapsTo_comap_actP u 1) m)).2
    (.trans ?_ (h Ω φ rfl k).symm))
  simp only [𝔅.legs_comp_actP m, Finset.prod_smul, ← e, Units.coe_prod]
  simp only [FarguesFontaineRing.legs, AlgHom.comp_assoc, blk_legAt, Equiv.Perm.one_apply]

theorem param_std (hU : U ⊆ Apart Λ _) (hz : z ∈ above (prY Λ N) (𝔅.X A U) (Tri F N)) (h : 𝔅.IsStd t z) :
    ∏ k, t k ∈ A ∧ ∀ t', 𝔅.IsStd t' z ↔ t' = t := by
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  obtain ⟨⟨⟨hz, m⟩, ν, hν, e⟩, tri⟩ := hz
  have n := (𝔅.of_mem_legged (PerfectoidCovers.comp_mem mapsTo_comap_prP hz)).1 (hU m).1
  replace e := e Ω φ rfl
  simp only [Matrix.det_of_upperTriangular ((𝔅.of_mem_tri (PerfectoidCovers.comp_mem mapsTo_comap_prY hz)).1 tri), h Ω φ rfl, Finset.prod_smul] at e
  rw [← Fintype.prod_prod_type, ← Units.coe_prod] at e
  exact ⟨Units.ext (smul_left_injective K (Finset.prod_ne_zero_iff.2 fun j _ => n j) e) ▸ hν, fun t' => ⟨fun h' => funext fun k =>
    Units.ext (smul_left_injective K (Finset.prod_ne_zero_iff.2 fun j _ => n _) ((h' Ω φ rfl k).symm.trans (h Ω φ rfl k))), (· ▸ h)⟩⟩

variable (𝔅 Q x) in
def HasLegs : Prop := ∀ (Ω : Geo p) (φ : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Ω), .of φ = x →
  ∃ ψ : Hol (LegDisc Λ (LegIndex F N)) →ₐ[ℂ_[p]] Ω, .of ψ ∈ spec _ ∧ .of ψ ∈ Q ∧ ∀ k, 𝔅.mat φ k k = ∏ i, 𝔅.legs ψ (k, i)

variable (𝔅) in
theorem hasLegs {q : Fin N → Pt p (Hol (LegDisc Λ (Fin F.a)))} (h : ∀ k, q k ∈ spec _) (n : ∀ k i, ∃ τ, leg i (q k) (lE Λ τ) ≠ 0)
    (e : ∀ k, mu (q k) = x.comap (entry F k k)) (hQ : ∀ y ∈ spec _, (∀ j : LegIndex F N, leg j y = leg j.2 (q j.1)) → y ∈ Q) : HasLegs 𝔅 Q x := by
  rintro Ω φ rfl
  choose χ a b using fun k => exists_over_eq 𝔅 (φ := φ.comp (entry F k k)) (h k) (n k) (e k)
  obtain rfl := funext a
  obtain ⟨ψ, hψ, E⟩ := 𝔅.exists_legs (fun j : LegIndex F N => 𝔅.legs (χ j.1) j.2) fun j => 𝔅.legs_mem (h _) _
  exact ⟨ψ, hψ, hQ _ hψ fun j => congrArg Pt.of ((𝔅.isSec_one Ω).bij.injOn (PerfectoidCovers.comp_mem (mapsTo_legAt j) hψ)
    (PerfectoidCovers.comp_mem (mapsTo_legAt j.2) (h j.1)) (congrFun E j)), fun k => E ▸ (b k).symm⟩

theorem HasLegs.mem_image (h : HasLegs 𝔅 Q x) (le : Q ⊆ U) (hx : x ∈ spec _) (tri : x ∈ Tri F N) : x ∈ Pt.comap (prY Λ N) '' 𝔅.X .univ U := by
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  obtain ⟨ψ, hψ, m, e⟩ := h Ω φ rfl
  have d : (𝔅.mat φ).det = ((1 : Kˣ) : K) • ∏ j, 𝔅.legs ψ j := by
    simp only [Matrix.det_of_upperTriangular ((𝔅.of_mem_tri hx).1 tri), e, Fintype.prod_prod_type, Units.val_one, one_smul]
  obtain ⟨χ, ⟨hχ, rfl, rfl⟩, -⟩ := PerfectoidCovers.existsUnique_pair hx hψ
  exact ⟨.of χ, ⟨⟨hχ, le m⟩, 1, trivial, ((FarguesFontaineRing.IsPoly.det (𝔅.isPoly_mat mapsTo_comap_prY)).forall_iff
    ((FarguesFontaineRing.IsPoly.prod _ (𝔅.isPoly_legs mapsTo_comap_prP)).smul _) hχ).2 d⟩, rfl⟩

theorem HasLegs.std {ε ϑ β V} (h : HasLegs 𝔅 Q (z.comap (prY Λ N))) (le : Q ⊆ U) (hU : IsEigenclassSheet U V ε ϑ β)
    (hz : z ∈ above (prY Λ N) (𝔅.X A U) (Tri F N)) :
    ∃ u, AreUnits u ∧ 𝔅.IsStd (blockProd u)⁻¹ z ∧ ∃ y ∈ Q, y.comap (monomialPullback Λ u 1) = z.comap (prP Λ N) := by
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  obtain ⟨⟨⟨hz, mU⟩, ν, -, d⟩, tri⟩ := hz
  obtain ⟨ψ, hψ, m, e⟩ := h Ω (φ.comp (prY Λ N)) rfl
  have hP := PerfectoidCovers.comp_mem mapsTo_comap_prP hz
  replace d := d Ω φ rfl
  simp only [Matrix.det_of_upperTriangular ((𝔅.of_mem_tri (PerfectoidCovers.comp_mem mapsTo_comap_prY hz)).1 tri), e] at d
  rw [← Fintype.prod_prod_type, Algebra.smul_def] at d
  obtain ⟨u, w, k⟩ := 𝔅.legs_unique (𝔅.legs_mem hψ) (𝔅.legs_mem hP) ((𝔅.of_mem_legged hψ).1 (hU.apart (hU.le (le m))).1) (Dvd.intro_left _ d.symm)
  have E : (Pt.of ψ).comap (monomialPullback Λ u w) = (Pt.of φ).comap (prP Λ N) :=
    congrArg Pt.of (𝔅.legs_inj (PerfectoidCovers.comp_mem (mapsTo_comap_actP u w) hψ) hP (funext fun j => by rw [𝔅.legs_comp_actP hψ, k]))
  obtain ⟨hu, rfl⟩ := (hU.mem_iff u w _ (le m)).1 (E ▸ mU)
  refine ⟨u, hu, fun Ω' φ' E' i => ((𝔅.isPoly_mat mapsTo_comap_prY i i).forall_iff
    ((FarguesFontaineRing.IsPoly.prod _ fun j => 𝔅.isPoly_legs mapsTo_comap_prP (i, j)).smul _) hz).2 ?_ Ω' φ' E', _, m, E⟩
  simp only [k, e, Finset.prod_smul, smul_smul, ← Units.coe_prod, Pi.inv_apply, blockProd, Units.inv_mul, one_smul, Equiv.Perm.one_apply]
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
