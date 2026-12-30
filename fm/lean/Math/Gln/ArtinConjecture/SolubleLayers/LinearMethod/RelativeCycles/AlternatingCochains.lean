import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.BarycentricSubdivision
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
noncomputable section
namespace ArtinSoluble.L.FE
open Filter Topology ArtinGalois.Z
open scoped Classical
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {c c' : ℝ} {A : Type} [AddCommGroup A]

namespace AltSd
variable {Φ : ℕ → (List X.H → A) → List X.H → A} {f : List X.Z → A}

variable (Φ f) in
def lift : List X.Z → A
  | [] => 0
  | z :: s => Φ (z :: s).length (fun t => f (t.map (·, z.2))) ((z :: s).map Prod.fst)

theorem lift_map (a) {t : List X.H} (ne : t ≠ []) : lift Φ f (t.map (·, a)) = Φ t.length (fun t => f (t.map (·, a))) t := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ne
  simp [lift, Function.comp_def]

theorem inConeFibre_iff {s : List X.Z} : Ok X s ↔ ∃ a, ∃ t : List X.H, (∀ x ∈ t, x ∈ X.cone) ∧ s = t.map (·, a) := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, s.map Prod.fst, List.forall_mem_map.2 fun z m => (h z m).1, ?_⟩
    rw [List.map_map]
    exact s.map_id.symm.trans (List.map_congr_left fun z m => Prod.ext rfl (h z m).2)
  · rintro ⟨a, t, h, rfl⟩
    exact ⟨a, List.forall_mem_map.2 fun x m => ⟨h x m, rfl⟩⟩

theorem bdc_of_mem_convexHull {a} {s t : List X.H} (ne : s ≠ []) (h : X.Bdc c (s.map (·, a)).toFinset)
    (m : ∀ x ∈ t, x ∈ convexHull ℝ {y | y ∈ s}) : X.Bdc c (t.map (·, a)).toFinset := by
  obtain ⟨b, hb, v, v0, lat, h⟩ := h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s ne
  have e : a = QuotientGroup.mk b := hb (x, a) (by simpa)
  refine ⟨b, fun z hz => ?_, v, v0, lat, fun y hy => h y (convexHull_min (fun u hu => ?_) (convex_convexHull ℝ _) hy)⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    exact e
  · exact convexHull_mono (fun w hw => by simpa using hw) (m u (by simpa using hu))

theorem rel_lift (h : Rel X c f) (nat : ∀ (L : X.H →ₗ[ℝ] X.H) n c (s : List X.H), Φ n c (s.map L) = Φ n (fun t => c (t.map L)) s)
    (hull : ∀ S, Convex ℝ S → ∀ (c) (s : List X.H), (∀ x ∈ s, x ∈ S) → (∀ t : List X.H, (∀ x ∈ t, x ∈ S) → c t = 0) → Φ s.length c s = 0) :
    Rel X c (lift Φ f) where
  inv g s := by
    rcases s with _ | ⟨z, s⟩
    · rfl
    have e (t : List X.H) : f ((t.map (ArtinGaloisProofs.CapProductCycle.hermitianActionLinear X g)).map (·, (X.vertexAction₂ g z).2)) = f (t.map (·, z.2)) := by
      rw [← h.inv g (t.map (·, z.2)), List.map_map, List.map_map]; rfl
    have := nat (ArtinGaloisProofs.CapProductCycle.hermitianActionLinear X g) (z :: s).length (fun t => f (t.map (·, (X.vertexAction₂ g z).2))) ((z :: s).map Prod.fst)
    simp only [e] at this
    refine Eq.trans ?_ this
    simp only [List.map_cons, lift, List.length_cons, List.length_map, List.map_map]
    rfl
  bdc s ok b := by
    obtain ⟨a, t, m, rfl⟩ := inConeFibre_iff.1 ok
    rcases eq_or_ne t [] with rfl | ne
    · rfl
    rw [lift_map a ne]
    refine hull _ (convex_convexHull ℝ {y | y ∈ t}) _ _ (fun x hx => subset_convexHull ℝ _ hx) fun u hu => ?_
    exact h.bdc _ (inConeFibre_iff.2 ⟨a, u, fun x hx => convexHull_min m (ArtinGaloisProofs.CapProductCycle.cone_convex X) (hu x hx), rfl⟩) (bdc_of_mem_convexHull ne b hu)

theorem rel_sd (h : Rel X c f) : Rel X c (lift sd f) := rel_lift h sd_map fun _ hS _ _ m k => sd_eq_zero hS rfl m fun t _ => k t
theorem rel_ho (h : Rel X c f) : Rel X c (lift ho f) := rel_lift h ho_map fun _ hS _ _ m k => ho_eq_zero hS rfl m fun t _ => k t

variable (X) in
theorem card_pos : 0 < Fintype.card X.ι := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨τ, h⟩ : ∃ τ, τ ∈ X.Φ := by
    by_contra! h
    exact h σ ((X.typ σ).2 (h _))
  exact Fintype.card_pos_iff.2 ⟨⟨τ, h⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩⟩

theorem coboundary_fibre_eq_zero (h : Adm X c f) (a) (t : List X.H) (l : t.length = Fintype.card X.ι + 1) (m : ∀ x ∈ t, x ∈ X.cone) :
    cob (fun t : List X.H => f (t.map (·, a))) t = 0 := by
  rw [← ArtinSoluble.Z.K.cob_map]
  exact h.coboundaryEqZero _ (inConeFibre_iff.2 ⟨a, t, m, rfl⟩) (by rwa [List.length_map])

theorem adm_sd (h : Adm X c f) : Adm X c (lift sd f) := by
  refine ⟨rel_sd h.toRel, fun s ok l => ?_⟩
  obtain ⟨a, t, m, rfl⟩ := inConeFibre_iff.1 ok
  rw [List.length_map] at l
  rw [← sd_eq_zero (ArtinGaloisProofs.CapProductCycle.cone_convex X) l m (coboundary_fibre_eq_zero h a), sd_cob, ArtinSoluble.Z.K.cob_map]
  refine ArtinSoluble.Z.K.cob_congr fun u _ e => ?_
  have e : u.length = Fintype.card X.ι := by omega
  rw [lift_map a (List.ne_nil_of_length_pos (e ▸ card_pos X)), e]

theorem sd_eq (h : Adm X c f) {s : List X.Z} (ok : Ok X s) (l : s.length = Fintype.card X.ι) : lift sd f s = f s + cob (lift ho f) s := by
  obtain ⟨a, t, m, rfl⟩ := inConeFibre_iff.1 ok
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (card_pos X).ne'
  rw [List.length_map] at l
  have := ho_eq_zero (ArtinGaloisProofs.CapProductCycle.cone_convex X) l m (coboundary_fibre_eq_zero h a)
  rw [hn, ho_cob] at this
  rw [lift_map a (List.ne_nil_of_length_pos (by omega)), l, hn, ← sub_eq_iff_eq_add', sub_eq_zero.1 this, ArtinSoluble.Z.K.cob_map]
  refine ArtinSoluble.Z.K.cob_congr fun u _ e => ?_
  obtain rfl : u.length = n := by omega
  rcases eq_or_ne u [] with rfl | ne
  · rfl
  · rw [lift_map a ne]

theorem alt_sd : Alt X (lift sd f) := by
  rintro σ ⟨a, h⟩
  obtain ⟨τ, rfl⟩ : ∃ τ : Fin (Fintype.card X.ι) → X.H, σ = (·, a) ∘ τ :=
    ⟨Prod.fst ∘ σ, funext fun i => Prod.ext rfl (h _ (List.mem_ofFn.2 ⟨i, rfl⟩)).2⟩
  have e (τ : Fin (Fintype.card X.ι) → X.H) : lift sd f (.ofFn ((·, a) ∘ τ)) = sd (Fintype.card X.ι) (fun t => f (t.map (·, a))) (.ofFn τ) := by
    rw [← List.map_ofFn, lift_map a (List.ne_nil_of_length_pos (List.length_ofFn ▸ card_pos X)), List.length_ofFn]
  refine ⟨fun ni => ?_, fun π => by rw [Function.comp_assoc, e, e, sd_perm]⟩
  obtain ⟨i, j, eq, ne⟩ := Function.not_injective_iff.1 ni
  exact (e τ).trans (sd_deg _ (congrArg Prod.fst eq) ne)

end AltSd

theorem Adm.exists_alt (std : X.Std) {f : List X.Z → A} (h : Adm X c f) : ∃ f', Adm X c f' ∧ Alt X f' ∧ ∀ D, Cyc X c D → ev D f' = ev D f := by
  refine ⟨_, AltSd.adm_sd h, AltSd.alt_sd, fun D hD => ?_⟩
  rw [← add_zero (ev D f), ← hD.stokes (AltSd.rel_ho h.toRel), ev, ev, ev, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ m => by rw [AltSd.sd_eq h (hD.ok σ m) List.length_ofFn, smul_add]

end ArtinSoluble.L.FE
