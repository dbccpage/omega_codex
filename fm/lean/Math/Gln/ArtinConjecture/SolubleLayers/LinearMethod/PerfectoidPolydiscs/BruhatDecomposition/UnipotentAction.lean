import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Strata
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.TranslationInvariance
import Gln.ArtinConjecture.SolubleLayers.Algebra.JacquetLemma.ElementaryMatrices
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} {N : ℕ}
variable (𝔅 : FarguesFontaineRing Λ) {g h : GL (Fin N) K} {k : ℤ}

namespace UnipotentAction
variable {ι X : Type} [Fintype ι] [Nonempty X] {D : Disc p ι X} {act : GL (Fin N) K → GL (Fin N) K → Hol D →ₐ[ℂ_[p]] Hol D}
  {pr : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Hol D} {Z : Set (Pt p (Hol D))} {e : F.Idx N ↪ ι} {y : X → F.Idx N → 𝔈.X}

variable (act pr Z e y) in
structure Coords : Prop extends IsStrat 𝔅 act pr Z where
  le : Z ⊆ spec D
  T : ∀ x j, D.T x (e j) = 𝔈.D.T (y x j) ()
  evalPullback₂ : ∀ x f, Hol.ev D x (pr f) = Hol.ev _ (y x) f
  ev_act : ∀ g h x, ∃ x', (∀ f, Hol.ev D x (act g h f) = Hol.ev D x' f) ∧ y x' = 𝔈.lin (F.mulMat g.1 h.1) (y x) ∧ ∀ i ∉ Set.range e, D.T x' i = D.T x i
  sat : ∀ {Ω : Geo p} (φ ψ : Hol D →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → .of ψ ∈ spec D → (∀ i ∉ Set.range e, ∀ a, ψ (Hol.coord D i a) = φ (Hol.coord D i a)) →
    (𝔅.mat (ψ.comp pr)).det = (𝔅.mat (φ.comp pr)).det → .of ψ ∈ Z

def Fixes (Z : Set (Pt p R)) (A : R →ₐ[ℂ_[p]] R) : Prop := ∀ k φ, deRhamComplex.Closed Z k φ → deRhamComplex.Closed Z k (AlexanderSpanierDeRhamCochain.map A φ) ∧ deRhamComplex.Exact Z k (AlexanderSpanierDeRhamCochain.map A φ - φ)

theorem Fixes.comp {Z : Set (Pt p R)} {A B} (a : Fixes Z A) (b : Fixes Z B) : Fixes Z (A.comp B) := fun k φ c => by
  obtain ⟨c, e⟩ := b k φ c
  rw [← AlexanderSpanierDeRhamCochain.map_map]
  exact (a k _ c).imp_right fun h => by simpa only [sub_add_sub_cancel] using h.add e

theorem upper_ind {P : GL (Fin N) K → Prop} (one : P 1) (mul : ∀ g h, P g → P h → P (g * h)) (el : ∀ i j, i < j → ∀ b, P (Jacquet.el i j b))
    (hg : Multivectors.Upper g 1) : P g := by
  let H : Submonoid (GL (Fin N) K) := ⟨⟨{g | P g}, mul _ _⟩, one⟩
  have mem (i j : Fin N) (a : K) : a ∈ (if i < j then ⊤ else ⊥ : AddSubgroup K) ↔ i < j ∨ a = 0 := by split_ifs <;> simp [*]
  refine (Jacquet.mem_of_entries (fun i j => if i < j then ⊤ else ⊥) ?_ (by simp) (by simp [sub_eq_zero]) (H.units.comap toUnits.toMonoidHom) ?_ ?_ (g := g) ?_).1
  · simp only [mem]; rintro i j l a (h | rfl) b (h' | rfl); exact .inl (h.trans h'); all_goals simp
  · simp only [mem]; rintro i j n b (h | rfl)
    · exact ⟨el i j h b, (congrArg P (show Jacquet.el i j (-b) = (Jacquet.el i j b)⁻¹ by simp [Jacquet.el, n])).mp (el i j h _)⟩
    · rw [show Jacquet.el i j (0 : K) = 1 from Units.ext (by simp [Jacquet.coe_elementary_eq_transvection n])]; exact one_mem _
  · simp only [lt_irrefl, if_false, AddSubgroup.mem_bot, sub_eq_zero, Units.val_eq_one]; rintro i _ rfl
    rw [show Jacquet.dg i (1 : Kˣ) = 1 from Units.ext (by simp [Jacquet.dg, Jacquet.coe_diag])]; exact one_mem _
  · intro i j; rw [mem]
    rcases lt_trichotomy i j with h | rfl | h; exact .inl h; simp [hg.2]; simp [hg.1 h, h.ne']

variable {𝔅} (C : Coords 𝔅 act pr Z e y)
include C

theorem Coords.proper (hg : g.1.BlockTriangular id) (hh : h.1.BlockTriangular id) : IsProper (act g h) (above pr Z (Tri F N)) (above pr Z (Tri F N)) := by
  have maps := C.maps (fun r s => s < r) (by omega)
  have inv {g : GL (Fin N) K} (t : g.1.BlockTriangular id) : g⁻¹.1.BlockTriangular id := by
    have := g.invertible; simpa using Matrix.blockTriangular_inv_of_blockTriangular t
  refine ⟨maps g h hg hh, fun V le c => ?_⟩
  rw [above, ← Set.image_eq_preimage_of_inverse (f := Pt.comap (act g⁻¹ h⁻¹)) (fun x => by simp [Pt.comap_comap, C.comp, C.one])
    fun x => by simp [Pt.comap_comap, C.comp, C.one]]
  exact (congrArg IsCompact (Set.inter_eq_right.2 ((maps _ _ (inv hg) (inv hh)).mono_left le).image_subset)).mpr (c.image (Pt.continuous_comap _))

theorem Coords.shear (hg : g.1.BlockTriangular id) (hh : h.1.BlockTriangular id) (c : F.Idx N → Prop) (up : ∀ i, c i → i.2.1 < i.2.2)
    (hc : ∀ i j, c j ∨ ¬ c i ∧ ¬ j.2.2 < j.2.1 → F.mulMat g.1 h.1 i j = F.mulMat 1 1 i j) : Fixes (above pr Z (Tri F N)) (act g h) := by
  classical
  have co (i a) : pr (Hol.coord _ i a) = Hol.coord D (e i) a := by ext; simp only [C.evalPullback₂, PerfectoidCovers.ev_coord, C.T]; rfl
  obtain ⟨ε, hε⟩ : ∃ ε : Subtype c ↪ ι, ∀ j, ε j = e j := ⟨.trans (.subtype c) e, fun _ => rfl⟩
  have rng (i) : e i ∈ Set.range ε ↔ c i := ⟨fun ⟨j, q⟩ => e.injective ((hε j).symm.trans q) ▸ j.2, fun q => ⟨⟨i, q⟩, hε _⟩⟩
  have free : Free (e '' {i | i.2.2 < i.2.1} ∪ .range ε) (above pr Z (Tri F N)) ε := by
    refine ⟨C.space.closedIn ⟨_, isClosed_tri.preimage (Pt.continuous_comap _), rfl⟩, fun x m => C.le m.1, fun j => .inr ⟨j, rfl⟩, fun x m i q n => ?_,
      fun {Ω} φ ψ m sp eq => ?_⟩
    · obtain ⟨i, t, rfl⟩ := q.resolve_right n; rw [← co]; exact m.2 i t
    have low (i : F.Idx N) (q : i.2.2 ≤ i.2.1) (a) : ψ (pr (Hol.coord _ i a)) = φ (pr (Hol.coord _ i a)) := by
      rw [co, eq _ ((rng i).not.2 (mt (up i) q.not_gt))]
    have tri : (Pt.of ψ).comap pr ∈ Tri F N := fun i q => (congrArg norm (low i q.le 1)).trans (m.2 i q)
    have my := mor_of (𝔈 := 𝔈) (u := y) fun x j => (C.T x j).symm
    have ent {χ : Hol D →ₐ[ℂ_[p]] Ω} (s : .of χ ∈ spec D) (i j) : .of ((χ.comp pr).comp (entry F i j)) ∈ spec _ := by
      rw [show pr = Hol.pull D _ y by ext; rw [C.evalPullback₂, Hol.ev_pull my]]; exact mapsTo_entry i j (Hol.mapsTo_pull my s)
    have det {χ : Hol D →ₐ[ℂ_[p]] Ω} (s : .of χ ∈ spec D) (t : (Pt.of χ).comap pr ∈ Tri F N) :=
      Matrix.det_of_upperTriangular (M := 𝔅.mat (χ.comp pr)) fun i j q => by
        refine .trans (congrArg 𝔅.ent ?_) (((𝔅.isSec_ent Ω).smul _ (ent s i j) 0).trans (zero_smul ..))
        rw [(PerfectoidCovers.point_eq_origin PerfectoidCovers.disc_rad_zero (ent s i j)).2 fun b => by simpa using t (b, i, j) q]
        ext f; simp only [AlgHom.comp_apply, Hol.ev_pull (PerfectoidCovers.mor_lin _)]
        exact congrArg (fun x => Algebra.ofId _ Ω (Hol.ev _ x f)) (funext (by simp [Curve.lin]))
    refine ⟨C.sat φ ψ m.1 sp (fun i n => eq i fun ⟨j, q⟩ => n ⟨j, (hε j).symm.trans q⟩) ?_, tri⟩
    rw [det sp tri, det (C.le m.1) m.2]
    exact Finset.prod_congr rfl fun i _ => congrArg 𝔅.ent (PerfectoidCovers.point_ext (ent sp i i) (ent (C.le m.1) i i) (by simp [low]))
  refine fun k φ cl => ⟨cl.map (C.proper hg hh), free.exact' (𝔈 := 𝔈) (u := fun x (j : Subtype c) => y x j)
    (fun j => by rw [hε, e.injective.mem_set_image]; exact (up _ j.2).not_gt) (fun x j => by rw [hε, C.T]; rfl)
    ((PerfectoidCovers.mor_lin (.of fun (i : Subtype c) j => F.mulMat g.1 h.1 i j - F.mulMat 1 1 i j)).comp (mor_of (u := y) fun x j => (C.T x j).symm))
    (C.proper hg hh) (fun x low => ?_) cl⟩
  obtain ⟨x', ev, lin, fix⟩ := C.ev_act g h x
  replace lin (i) : y x' i = y x i + ∑ j, (F.mulMat g.1 h.1 i j - F.mulMat 1 1 i j) • y x j := by
    simp [lin, Curve.lin, sub_smul, F.mulMat_one, Matrix.one_apply]
  refine ⟨x', ev, fun i n => ?_, funext fun i => ((lin i).trans (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))).symm⟩
  · by_cases q : i ∈ Set.range e; swap; exact fix i q
    obtain ⟨i, rfl⟩ := q
    rw [C.T, C.T, lin, Finset.sum_eq_zero fun j _ => ?_, add_zero]
    by_cases q : j.2.2 < j.2.1
    · rw [𝔈.D.inj (funext fun _ => (C.T x j).symm.trans (low _ ⟨j, q, rfl⟩)), smul_zero]
    · simp [hc i j (.inr ⟨(rng i).not.1 n, q⟩)]
  by_cases q : c j; simp [hc i j (.inl q)]
  refine congrArg _ (𝔈.D.inj (funext fun ⟨⟩ => ?_))
  rw [← C.T, ← C.T, T_cut]; split_ifs with m; exacts [low _ (m.resolve_right ((rng j).not.2 q)), rfl]

theorem Coords.fixes (hg : Multivectors.Upper g 1) (hh : Multivectors.Upper h 1) : Fixes (above pr Z (Tri F N)) (act g h) := by
  have one : Fixes (above pr Z (Tri F N)) (act 1 1) := fun k φ c => by rw [C.one, AlexanderSpanierDeRhamCochain.map_id, sub_self]; exact ⟨c, .zero⟩
  have tri {i j : Fin N} (q : i < j) (b : K) : (Jacquet.el i j b).1.BlockTriangular id := by
    rw [Jacquet.coe_elementary_eq_transvection q.ne]; exact Matrix.blockTriangular_transvection q.le b
  have el {i j r s : Fin N} (q : i < j) (b : K) (n : ¬ (i = r ∧ j = s)) : (Jacquet.el i j b).1 r s = (1 : Matrix _ _ K) r s := by
    simp only [Jacquet.coe_elementary_eq_transvection q.ne, Matrix.transvection, Matrix.add_apply, Matrix.single_apply, if_neg n, add_zero]
  have l := upper_ind (P := fun g => Fixes (above pr Z (Tri F N)) (act g 1)) one (fun _ _ a b => by simpa [C.comp] using b.comp a)
    (fun i j q b => C.shear (tri q b) Matrix.blockTriangular_one (fun r => r.2.1 = i ∧ i < r.2.2) (by omega) fun r s n => by
      rw [Model.mulMat, Matrix.of_apply]
      by_cases m : s.2.2 = r.2.2; (rw [el q b (by omega)]; rfl); simp [Model.mulMat, m]) hg
  have r := upper_ind (P := fun h => Fixes (above pr Z (Tri F N)) (act 1 h)) one (fun _ _ a b => by simpa [C.comp] using a.comp b)
    (fun i j q b => C.shear Matrix.blockTriangular_one (tri q b) (fun r => r.2.2 = j ∧ r.2.1 < j) (by omega) fun r s n => by
      rw [Model.mulMat, Matrix.of_apply]
      by_cases m : r.2.1 = s.2.1; (rw [el q b (by omega)]; rfl); simp [Model.mulMat, m]) hh
  simpa [C.comp] using l.comp r

end UnipotentAction

include 𝔅 in
theorem triv_Y {φ} (hφ : deRhamComplex.Closed (InvertibleLocus F N ∩ Tri F N) k φ) (hg : Multivectors.Upper g 1) (hh : Multivectors.Upper h 1) :
    deRhamComplex.Exact (InvertibleLocus F N ∩ Tri F N) k (AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F g h) φ - φ) := by
  refine (UnipotentAction.Coords.fixes (e := .refl _) (y := id) ⟨isStrat_Y 𝔅, fun _ m => m.1, fun _ _ => rfl, fun _ _ => rfl,
    fun g h x => ⟨_, eval_actY g h x, rfl, fun i n => (n ⟨i, rfl⟩).elim⟩, fun {Ω} α β m s _ e => ⟨s, fun σ => ?_⟩⟩ hg hh k φ hφ).2
  have key {χ : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Ω} (s : .of χ ∈ spec _) : χ (lY F N σ).det = Λ.c σ ^ N • 𝔅.l Ω σ (𝔅.mat (χ.comp (.id _ _))).det := by
    rw [AlgHom.map_det, RingHom.map_det, show χ.mapMatrix (lY F N σ) = Λ.c σ • (𝔅.l Ω σ).mapMatrix (𝔅.mat χ) from
      Matrix.ext fun i j => (𝔅.l_ent σ (χ.comp (entry F i j)) (mapsTo_entry i j s)).symm]
    simp
  rw [Pt.of_apply, key s, e, ← key m.1]; exact m.2 σ

theorem triv_X {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} (hV : V ⊆ Apart Λ _) (hc : IsCompact V) {φ}
    (hφ : deRhamComplex.Closed (above (prY Λ N) (𝔅.X .univ V) (Tri F N)) k φ) (hg : Multivectors.Upper g 1) (hh : Multivectors.Upper h 1) :
    deRhamComplex.Exact (above (prY Λ N) (𝔅.X .univ V) (Tri F N)) k (AlexanderSpanierDeRhamCochain.map (actMatrixFactor Λ g h) φ - φ) := by
  refine (UnipotentAction.Coords.fixes (e := .inl) (y := Prod.fst) ⟨isStrat_X 𝔅 hV hc, fun _ m => m.1.1, fun _ _ => rfl, eval_prY,
    fun g h x => ⟨_, eval_actMatrixFactor g h x, rfl, Sum.rec (fun i n => (n ⟨i, rfl⟩).elim) fun _ _ => rfl⟩, fun {Ω} α β m s eq det => ?_⟩ hg hh k φ hφ).2
  have mP : Set.MapsTo (Pt.comap (prP Λ N)) (spec _) (spec _) := Hol.mapsTo_pull Disc.isMor_snd
  have legs : β.comp (prP Λ N) = α.comp (prP Λ N) := PerfectoidCovers.point_ext (mP s) (mP m.1.1) fun j a => by
    simpa only [AlgHom.comp_apply, prP_coord] using eq (.inr j) (by simp) a
  refine ⟨⟨s, by rw [Set.mem_preimage, Pt.comap_of, legs]; exact m.1.2⟩, m.2.imp fun ν q => ⟨trivial, fun Ω' χ same => ?_⟩⟩
  obtain ⟨n, -, hn⟩ := 𝔅.cont _ (LegIndex F N) (Fin N × Fin N) (fun j => (prP Λ N).comp (legAt Λ j)) (fun i => (prY Λ N).comp (entry F i.1 i.2))
    ((Matrix.of fun i j => .X (.inr (i, j))).det - (ν : K) • ∏ j, .X (.inl j)) (spec _)
    (fun j x m => Hol.mapsTo_pull (PerfectoidCovers.mor_legAt j) (mP m)) fun i x m => mapsTo_entry i.1 i.2 (mapsTo_comap_prY m)
  replace hn {Ω : Geo p} (χ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω) (s : .of χ ∈ spec _) :
      n (.of χ) = ‖(𝔅.mat (χ.comp (prY Λ N))).det - (ν : K) • ∏ j, 𝔅.legs (χ.comp (prP Λ N)) j‖ := by
    simp only [hn Ω χ s, map_sub, map_smul, map_prod, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map, Matrix.of_apply, MvPolynomial.aeval_X]; rfl
  rw [← norm_sub_eq_zero_iff, ← hn χ (same ▸ s), same, hn β s, det, legs, q.2 Ω α rfl, sub_self, norm_zero]
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
