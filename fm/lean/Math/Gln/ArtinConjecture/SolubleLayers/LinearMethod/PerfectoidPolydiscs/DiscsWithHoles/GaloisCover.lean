import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
noncomputable section
open Filter Topology Polynomial
namespace ArtinSoluble.L.BerkovichSpaces.Hole.Gal
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {R S ι Γ : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {ρ : ℝ} {a : ι → R} {r : ι → ℝ}
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {σ : Γ →* S →ₐ[ℂ_[p]] S}

theorem compact (c : IsCompact Z) : IsCompact (discWithHoles Z ρ a r) := by
  have : ∀ P : R[X], ∃ B, ∀ x ∈ discWithHoles Z ρ a r, x P ≤ B := fun P => by
    induction P using Polynomial.induction_on' with
    | add P Q h k => obtain ⟨_, h⟩ := h; obtain ⟨_, k⟩ := k; exact ⟨_, fun x m => (x.add_le _ _).trans (max_le_max (h x m) (k x m))⟩
    | monomial n b =>
      obtain ⟨B, h⟩ := c.bddAbove_image (Pt.continuous_val b).continuousOn
      refine ⟨B * ρ ^ n, fun x m => ?_⟩
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have : x (.C b) ≤ B := h ⟨_, m.1, rfl⟩
      exact mul_le_mul this (pow_le_pow_left₀ (x.nonneg _) m.2.1 n) (pow_nonneg (x.nonneg _) n) ((x.nonneg _).trans this)
  choose B h using this
  refine (Pt.isCompact_le B).of_isClosed_subset ?_ fun x m P => h P x m
  simp only [discWithHoles, Set.setOf_and, Set.setOf_forall]
  exact (c.isClosed.preimage (Pt.continuous_comap _)).inter ((isClosed_le (Pt.continuous_val _) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_le continuous_const (Pt.continuous_val _)))

theorem above_eq {V} (l : V ⊆ Z) : above CAlgHom (discWithHoles Z ρ a r) V = discWithHoles V ρ a r :=
  Set.ext fun _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨l h.1, h.2⟩, h.1⟩⟩

theorem proper : IsProper CAlgHom (discWithHoles Z ρ a r) Z := ⟨fun _ m => m.1, fun _ l c => by rw [above_eq l]; exact compact c⟩

theorem proper_of (c : IsCompact Z') (m : Set.MapsTo (Pt.comap f) Z' Z) : IsProper f Z' Z :=
  ⟨m, fun _ _ k => c.inter_right (k.isClosed.preimage (Pt.continuous_comap f))⟩

theorem isCover (act : IsAction σ Z') (c' : IsCompact Z') (c : IsCompact Z) (maps : Set.MapsTo (Pt.comap f) Z' Z) (fix : ∀ γ, (σ γ).comp f = f)
    (lift : ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → ∃ ψ : S →ₐ[ℂ_[p]] Ω, .of ψ ∈ Z' ∧ ψ.comp f = φ)
    (orbit : ∀ (Ω : Geo p) (ψ ψ' : S →ₐ[ℂ_[p]] Ω), .of ψ ∈ Z' → .of ψ' ∈ Z' → ψ.comp f = ψ'.comp f → ∃! γ, ψ.comp (σ γ) = ψ') : IsCover σ f Z' Z := by
  refine ⟨act, fun _ _ => ⟨_, le_rfl, c', self_mem_nhdsWithin⟩, fun _ _ => ⟨_, le_rfl, c, self_mem_nhdsWithin⟩, maps, fix, fun V l k => ?_,
    fun V l k => ⟨_, Set.inter_subset_left, (proper_of c' maps).2 V l k, fun x m => ?_⟩, lift, orbit⟩
  · have := isCompact_iff_compactSpace.1 k
    have : Continuous fun z : Γ × V => z.2.1.comap (σ z.1) := continuous_induced_rng.2 (continuous_pi fun s => continuous_iff_continuousAt.2 fun z => by
      refine (((Pt.continuous_val (σ z.1 s)).comp continuous_snd.subtype_val).tendsto z).congr_dist (Metric.tendsto_nhds.2 fun ε h => ?_)
      filter_upwards [((continuous_fst.mul_const z.1⁻¹).tendsto' z 1 (mul_inv_cancel _)).eventually (act.cont V l k (σ z.1 s) ε h)] with y h
      replace h := (abs_sub_map_le_sub y.2.1 _ _).trans_lt (h _ y.2.2)
      rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel_right, abs_sub_comm] at h
      simpa [Real.dist_eq] using h)
    convert (k.isClosed.preimage this).isCompact.image continuous_fst
    ext; simp
  · obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    obtain ⟨ψ, h, rfl⟩ := lift Ω φ (l m)
    exact ⟨_, ⟨h, m⟩, rfl⟩

variable (f) in
theorem map_C : (mapAlgHom f).comp CAlgHom = CAlgHom.comp f := AlgHom.ext fun _ => Polynomial.map_C _

theorem comap_mem {y : Pt p S[X]} : y.comap (mapAlgHom f) ∈ discWithHoles Z ρ a r ↔ y ∈ discWithHoles (Pt.comap f ⁻¹' Z) ρ (f ∘ a) r := by
  simp [discWithHoles, Pt.comap_comap, map_C]

variable (σ) in
def act : Γ →* S[X] →ₐ[ℂ_[p]] S[X] := ⟨⟨fun γ => mapAlgHom (σ γ), by rw [map_one]; exact mapAlgHom_id⟩, fun _ _ => by
  dsimp only; rw [map_mul]; exact (mapAlgHom_comp _ _ _).symm⟩

theorem comp_map {Ω : Geo p} {ψ : S[X] →ₐ[ℂ_[p]] Ω} {φ} : ψ.comp (mapAlgHom f) = φ ↔ (ψ.comp CAlgHom).comp f = φ.comp CAlgHom ∧ ψ X = φ X := by
  rw [Polynomial.algHom_ext'_iff, AlgHom.comp_assoc, map_C, AlgHom.comp_assoc]; simp

theorem cover_discWithHoles (h : IsCover σ f Z' Z) (c' : IsCompact Z') (c : IsCompact Z) (pos : 0 < ρ) :
    IsCover (act σ) (mapAlgHom f) (discWithHoles Z' ρ (f ∘ a) r) (discWithHoles Z ρ a r) := by
  refine isCover ⟨fun γ y m => comap_mem.2 ?_, fun V l _ P ε e => ?_⟩ (compact c') (compact c) (fun y m => comap_mem.2 ⟨h.maps m.1, m.2⟩)
    (fun γ => (mapAlgHom_comp _ _ _).trans (congrArg _ (h.fix γ))) (fun Ω φ m => ?_) fun Ω ψ ψ' m m' e => ?_
  · rw [← Function.comp_assoc, ← AlgHom.coe_comp, h.fix]; exact ⟨h.stable γ m.1, m.2⟩
  · induction P using Polynomial.induction_on' with
    | add P Q h k =>
      filter_upwards [h, k] with γ h k x m
      rw [map_add, add_sub_add_comm]; exact (x.add_le _ _).trans_lt (max_lt (h x m) (k x m))
    | monomial n b =>
      filter_upwards [h.cont _ le_rfl c' b (ε / ρ ^ n) (by positivity)] with γ h x m
      rw [show act σ γ (monomial n b) = monomial n (σ γ b) from map_monomial _, ← map_sub, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (x.nonneg _) (l m).2.1 n) (x.nonneg _)).trans_lt ((lt_div_iff₀ (by positivity)).1 (h _ (l m).1))
  · obtain ⟨χ, k, e⟩ := h.lift Ω (φ.comp CAlgHom) m.1
    obtain ⟨ψ, rfl, x⟩ : ∃ ψ : S[X] →ₐ[ℂ_[p]] Ω, ψ.comp CAlgHom = χ ∧ ψ X = φ X := ⟨aevalTower χ (φ X), AlgHom.ext (aevalTower_C _ _), aevalTower_X _ _⟩
    obtain rfl := comp_map.2 ⟨e, x⟩
    exact ⟨ψ, ⟨k, ((comap_mem (y := .of ψ)).1 m).2⟩, rfl⟩
  · rw [comp_map, ψ'.comp_assoc, map_C] at e
    exact (existsUnique_congr fun γ => (comp_map (f := σ γ)).trans (and_iff_left (by simpa using e.2))).2
      (h.orbit Ω (ψ.comp CAlgHom) (ψ'.comp CAlgHom) m.1 m'.1 e.1)

theorem cover_point (x : Pt p R) (H : Type) [NormedField H] [NormedAlgebra ℂ_[p] H] [NormedAlgebra x.H H] [IsScalarTower ℂ_[p] x.H H]
    [IsUltrametricDist H] [IsGalois x.H H] : ∃ (σ : (H ≃ₐ[x.H] H) →* H →ₐ[ℂ_[p]] H) (f : _), IsCover σ f {base p H} {x} := by
  have iso : ∀ (Ω : Type) [NormedField Ω] [NormedAlgebra x.H Ω] (ψ : H →ₐ[x.H] Ω) z, ‖ψ z‖ = ‖z‖ := fun Ω _ _ ψ z =>
    (spectralNorm_unique_field_norm_ext (K := x.H) (f := (NormedField.toAbsoluteValue Ω).comp ψ.toRingHom.injective)
      (fun a => show ‖ψ _‖ = _ by simp) z).trans (NormedAlgebra.norm_eq_spectralNorm x.H z).symm
  let i := IsScalarTower.toAlgHom ℂ_[p] x.H H
  have ni : ∀ z, ‖i z‖ = ‖z‖ := norm_algebraMap' H
  refine ⟨⟨⟨fun γ => γ.toAlgHom.restrictScalars _, rfl⟩, fun _ _ => rfl⟩, i.comp x.ev, isCover ⟨fun γ => Set.mapsTo_singleton.2 (Pt.ext (iso H γ)),
    fun _ _ _ s ε e => ?_⟩ isCompact_singleton isCompact_singleton (Set.mapsTo_singleton.2 (Pt.ext fun a => (ni _).trans (x.norm_ev a)))
    (fun γ => AlgHom.ext fun _ => γ.commutes _) (fun Ω φ m => ?_) fun Ω ψ ψ' m m' e => ?_⟩
  · filter_upwards [(stabilizer_isOpen_of_isIntegral (K := x.H) s).mem_nhds (one_mem _)] with γ (h : γ s = s) y _
    exact show y (γ s - s) < ε by simpa [h]
  · let _ := Pt.algebraH (x := x) φ m
    have : IsScalarTower ℂ_[p] x.H Ω := .of_algHom (Pt.liftH φ m)
    let ψ : H →ₐ[x.H] Ω := IsAlgClosed.lift
    exact ⟨ψ.restrictScalars _, Pt.ext (iso Ω ψ), AlgHom.ext fun a => (ψ.commutes _).trans (Pt.liftH_ev φ m a)⟩
  · have q : ψ.comp i = ψ'.comp i := Pt.H_ext (fun z => (DFunLike.congr_fun (f := Pt.of ψ) m _).trans (ni z))
      (fun z => (DFunLike.congr_fun (f := Pt.of ψ') m' _).trans (ni z)) (AlgHom.congr_fun e)
    let _ := ψ.toRingHom.toAlgebra
    let _ := (ψ'.comp i).toRingHom.toAlgebra
    have : IsScalarTower x.H H Ω := .of_algebraMap_eq (AlgHom.congr_fun q.symm)
    let χ : H →ₐ[x.H] Ω := ⟨ψ'.toRingHom, fun _ => rfl⟩
    exact existsUnique_of_exists_of_unique ⟨χ.restrictNormal' H, AlgHom.ext (χ.restrictNormal_commutes H)⟩
      fun _ _ a b => AlgEquiv.ext fun z => ψ.toRingHom.injective (AlgHom.congr_fun (a.trans b.symm) z)

theorem exists_field (x : Pt p R) : ∃ (H : Type) (_ : NormedField H) (_ : NormedAlgebra ℂ_[p] H) (_ : NormedAlgebra x.H H),
    IsScalarTower ℂ_[p] x.H H ∧ IsUltrametricDist H ∧ IsGalois x.H H ∧ IsAlgClosed H := by
  obtain ⟨H, _, _, h⟩ : ∃ (H : Type) (_ : NormedField H) (_ : NormedAlgebra x.H H), IsGalois x.H H ∧ IsAlgClosed H :=
    ⟨AlgebraicClosure x.H, spectralNorm.normedField x.H _, spectralNorm.normedAlgebra x.H _, (inferInstance : IsGalois x.H (AlgebraicClosure x.H)),
      AlgebraicClosure.isAlgClosed _⟩
  let _ := P.Bdry.Closure.normedAlgebraOfIsometry ((algebraMap x.H H).comp (algebraMap ℂ_[p] _)) (by simp)
  exact ⟨H, ‹_›, ‹_›, ‹_›, .of_algebraMap_eq' rfl, .of_normedAlgebra x.H, h⟩

end ArtinSoluble.L.BerkovichSpaces.Hole.Gal
