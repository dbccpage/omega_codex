import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ModelCoordinates
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} {N : ℕ} {J : Type} [Fintype J]

namespace PerfectoidCovers
open Disc
variable {ι κ μ X Y Z : Type} [Fintype ι] [Fintype κ] [Fintype μ] {D : Disc p ι X} {E : Disc p κ Y} {G : Disc p μ Z}
@[simp] theorem ev_coord (x : X) (i a) : Hol.ev D x (Hol.coord D i a) = D.T x i a := Hol.ev_mk (T_mem i a) x
theorem pull_comp [Nonempty Y] [Nonempty Z] {f : X → Y} {g : Y → Z} (hf : D.IsMor E ⊤ f) (hg : E.IsMor G ⊤ g) :
    (Hol.pull D E f).comp (Hol.pull E G g) = Hol.pull D G fun x => g (f x) := by
  ext s x
  rw [AlgHom.comp_apply, Hol.ev_pull hf, Hol.ev_pull hg]; exact (Hol.ev_pull (hg.comp hf) x s).symm
theorem pull_coord [Nonempty Y] {f : X → Y} (hf : D.IsMor E ⊤ f) {i k} (h : ∀ x, E.T (f x) k = D.T x i) (a) :
    Hol.pull D E f (Hol.coord E k a) = Hol.coord D i a := by
  ext x; rw [Hol.ev_pull hf, ev_coord, ev_coord, h]

theorem mor_const (y : Y) : D.IsMor E ⊤ fun _ => y := fun i a => const_mem (c := E.T y i a) (Subring.mem_top _)
theorem mor_smul {f : X → Λ.B1.X} (k : K) (h : D.IsMor Λ.B1.D ⊤ f) : D.IsMor Λ.B1.D ⊤ fun x => k • f x :=
  ((Λ.B1.smul_mor k).mono le_top).comp h
theorem mor_add {f g : X → Λ.B1.X} (h : D.IsMor Λ.B1.D ⊤ f) (h' : D.IsMor Λ.B1.D ⊤ g) : D.IsMor Λ.B1.D ⊤ fun x => f x + g x :=
  (Λ.B1.add_mor.mono le_top).comp (h.prod h')
theorem mor_sub {f g : X → Λ.B1.X} (h : D.IsMor Λ.B1.D ⊤ f) (h' : D.IsMor Λ.B1.D ⊤ g) : D.IsMor Λ.B1.D ⊤ fun x => f x - g x := by
  simpa only [neg_one_smul, sub_eq_add_neg] using mor_add h (mor_smul (-1) h')
theorem mor_pi {f : X → J → Λ.B1.X} (h : ∀ j, D.IsMor Λ.B1.D ⊤ (f · j)) : D.IsMor (LegDisc Λ J) ⊤ f := fun j => h j 0
theorem mor_legAt (j : J) : (LegDisc Λ J).IsMor Λ.B1.D ⊤ (· j) := Fin.forall_fin_one.2 (T_mem (D := LegDisc Λ J) j)
theorem mor_entry (i j : Fin N) : (MatrixDisc F N).IsMor (EntryDisc F) ⊤ fun x b => x (b, i, j) := fun b => T_mem (D := MatrixDisc F N) (b, i, j)
theorem mor_lin (A : Matrix ι κ (Q2 p)) : (𝔈.disc κ).IsMor (𝔈.disc ι) ⊤ (𝔈.lin A) := (𝔈.isMor_lin A).mono le_top
theorem isMor_smul_perm_legDisc (u : J → Kˣ) (w : Equiv.Perm J) : (LegDisc Λ J).IsMor (LegDisc Λ J) ⊤ fun y j => (u j : K) • y (w j) :=
  mor_pi fun j => mor_smul _ (mor_legAt (w j))
theorem mor_gap (i j : J) (u : K) : (LegDisc Λ J).IsMor Λ.B1.D ⊤ fun y => y i - u • y j := mor_sub (mor_legAt i) (mor_smul u (mor_legAt j))
theorem mor_map {f : X → X} {g : Y → Y} (hf : D.IsMor D ⊤ f) (hg : E.IsMor E ⊤ g) : (D.prod E).IsMor (D.prod E) ⊤ (Prod.map f g) :=
  (hf.comp isMor_fst).prod (hg.comp isMor_snd)
theorem isMor_add_disc : ((𝔈.disc ι).prod (𝔈.disc ι)).IsMor (𝔈.disc ι) ⊤ fun x => x.1 + x.2 := fun i =>
  have h : (𝔈.disc ι).IsMor 𝔈.D ⊤ (· i) := fun _ => T_mem i
  (𝔈.add_mor.mono le_top).comp ((h.comp isMor_fst).prod (h.comp isMor_snd)) ()
theorem l_mem (σ) : F.l σ ∈ (EntryDisc F).hol := by
  unfold Model.l
  rw [← Finset.sum_fn]
  exact sum_mem fun i _ => mul_mem (const_mem (Subring.mem_top _))
    (IsMor.comp_mem (D := EntryDisc F) (φ := (· i)) (fun _ => T_mem i) (𝔈.q_mem _))
end PerfectoidCovers
open PerfectoidCovers

section
variable (g h g' h' : GL (Fin N) K) (u u' : J → Kˣ) (w w' : Equiv.Perm J) (σ : Emb p K) (k : K)
@[simp] theorem eval_lA (x) : Hol.ev _ x (lA F σ) = F.l σ x := Hol.ev_mk (l_mem σ) x
@[simp] theorem ev_lE (y) : Hol.ev _ y (lE Λ σ) = Λ.l σ y := Hol.ev_mk (Disc.mem_hol (Λ.B1.q_mem _)) y
@[simp] theorem ev_gap (i j : J) (y) : Hol.ev _ y (gap Λ i j k) = Λ.B1.D.T (y i - k • y j) 0 1 := Hol.ev_mk (mor_gap i j k 0 1) y
@[simp] theorem ev_entry (i j : Fin N) (x s) : Hol.ev _ x (entry F i j s) = Hol.ev _ (fun b => x (b, i, j)) s := Hol.ev_pull (mor_entry i j) x s
@[simp] theorem eval_actY (x s) : Hol.ev _ x (twoSidedMulPullback F g h s) = Hol.ev _ (𝔈.lin (F.mulMat g.1 h.1) x) s := Hol.ev_pull (mor_lin _) x s
@[simp] theorem eval_actE (y s) : Hol.ev _ y (dilationPullback Λ k s) = Hol.ev _ (k • y) s := Hol.ev_pull (mor_smul k Disc.isMor_id) y s
@[simp] theorem ev_legAt (j : J) (y s) : Hol.ev _ y (legAt Λ j s) = Hol.ev _ (y j) s := Hol.ev_pull (mor_legAt j) y s
@[simp] theorem eval_actP (y s) : Hol.ev _ y (monomialPullback Λ u w s) = Hol.ev _ (fun j => (u j : K) • y (w j)) s := Hol.ev_pull (isMor_smul_perm_legDisc u w) y s
@[simp] theorem eval_prY (z s) : Hol.ev _ z (prY Λ N s) = Hol.ev _ z.1 s := Hol.ev_pull Disc.isMor_fst z s
@[simp] theorem eval_prP (z s) : Hol.ev _ z (prP Λ N s) = Hol.ev _ z.2 s := Hol.ev_pull Disc.isMor_snd z s
@[simp] theorem eval_actMatrixFactor (z s) : Hol.ev _ z (actMatrixFactor Λ g h s) = Hol.ev _ (𝔈.lin (F.mulMat g.1 h.1) z.1, z.2) s :=
  Hol.ev_pull (mor_map (mor_lin _) Disc.isMor_id) z s
@[simp] theorem eval_actLegFactor (u : LegIndex F N → Kˣ) (w z s) : Hol.ev _ z (actLegFactor Λ u w s) = Hol.ev _ (z.1, fun j => (u j : K) • z.2 (w j)) s :=
  Hol.ev_pull (mor_map Disc.isMor_id (isMor_smul_perm_legDisc u w)) z s

@[simp] theorem entry_coord (i j : Fin N) (b a) : entry F i j (Hol.coord _ b a) = Hol.coord _ (b, i, j) a := pull_coord (mor_entry i j) (fun _ => rfl) a
@[simp] theorem legAt_coord (j : J) (a) : legAt Λ j (Hol.coord _ 0 a) = Hol.coord _ j a := pull_coord (mor_legAt j) (fun _ => rfl) a
theorem prY_coord (i a) : prY Λ N (Hol.coord _ i a) = Hol.coord _ (.inl i) a := pull_coord Disc.isMor_fst (fun _ => rfl) a
theorem prP_coord (j a) : prP Λ N (Hol.coord _ j a) = Hol.coord _ (.inr j) a := pull_coord Disc.isMor_snd (fun _ => rfl) a

theorem mapsTo_entry (i j : Fin N) : Set.MapsTo (Pt.comap (entry F i j)) (spec _) (spec _) := Hol.mapsTo_pull (mor_entry i j)
theorem mapsTo_comap_actY : Set.MapsTo (Pt.comap (twoSidedMulPullback F g h)) (spec _) (spec _) := Hol.mapsTo_pull (mor_lin _)
theorem mapsTo_comap_actE : Set.MapsTo (Pt.comap (dilationPullback Λ k)) (spec _) (spec _) := Hol.mapsTo_pull (mor_smul k Disc.isMor_id)
theorem mapsTo_legAt (j : J) : Set.MapsTo (Pt.comap (legAt Λ j)) (spec _) (spec _) := Hol.mapsTo_pull (mor_legAt j)
theorem mapsTo_comap_actP : Set.MapsTo (Pt.comap (monomialPullback Λ u w)) (spec _) (spec _) := Hol.mapsTo_pull (isMor_smul_perm_legDisc u w)
theorem mapsTo_comap_prY : Set.MapsTo (Pt.comap (prY Λ N)) (spec _) (spec _) := Hol.mapsTo_pull Disc.isMor_fst
theorem mapsTo_comap_prP : Set.MapsTo (Pt.comap (prP Λ N)) (spec _) (spec _) := Hol.mapsTo_pull Disc.isMor_snd
theorem mapsTo_comap_actMatrixFactor : Set.MapsTo (Pt.comap (actMatrixFactor Λ g h)) (spec _) (spec _) := Hol.mapsTo_pull (mor_map (mor_lin _) Disc.isMor_id)
theorem mapsTo_comap_actLegFactor (u : LegIndex F N → Kˣ) (w) : Set.MapsTo (Pt.comap (actLegFactor Λ u w)) (spec _) (spec _) := Hol.mapsTo_pull (mor_map Disc.isMor_id (isMor_smul_perm_legDisc u w))

theorem actY_one : twoSidedMulPullback F (1 : GL (Fin N) K) 1 = .id _ _ := by ext; simp [F.mulMat_one, LocalModelAction.lin_one]
theorem actY_comp : (twoSidedMulPullback F g h).comp (twoSidedMulPullback F g' h') = twoSidedMulPullback F (g' * g) (h * h') := by ext; simp [← LocalModelAction.lin_mul, F.mulMat_mul]
theorem actMatrixFactor_one : actMatrixFactor Λ (1 : GL (Fin N) K) 1 = .id _ _ := by ext; simp [F.mulMat_one, LocalModelAction.lin_one]
theorem actMatrixFactor_comp : (actMatrixFactor Λ g h).comp (actMatrixFactor Λ g' h') = actMatrixFactor Λ (g' * g) (h * h') := by ext; simp [← LocalModelAction.lin_mul, F.mulMat_mul]
theorem actMatrixFactor_comp_prY : (actMatrixFactor Λ g h).comp (prY Λ N) = (prY Λ N).comp (twoSidedMulPullback F g h) := by ext; simp
theorem actMatrixFactor_comp_prP : (actMatrixFactor Λ g h).comp (prP Λ N) = prP Λ N := by ext; simp
theorem actE_one : dilationPullback Λ 1 = .id _ _ := by ext; simp
theorem actE_comp (k' : K) : (dilationPullback Λ k).comp (dilationPullback Λ k') = dilationPullback Λ (k * k') := by ext; simp [smul_smul, mul_comm]
theorem actE_lE_eq_smul : dilationPullback Λ k (lE Λ σ) = cEmb σ k • lE Λ σ := by ext; simp [Legs.l, Cover.q_smul]
theorem actP_one : monomialPullback Λ (1 : J → Kˣ) 1 = .id _ _ := by ext; simp
theorem actP_comp : (monomialPullback Λ u w).comp (monomialPullback Λ u' w') = monomialPullback Λ (u ∘ w' * u') (w * w') := by ext; simp [smul_smul, mul_comm]
theorem actP_comp_legAt (j : J) : (monomialPullback Λ u w).comp (legAt Λ j) = (legAt Λ (w j)).comp (dilationPullback Λ (u j)) := by ext; simp
theorem actP_bijective : Function.Bijective (monomialPullback Λ u w) :=
  Function.bijective_iff_has_inverse.2 ⟨monomialPullback Λ (u ∘ w.symm)⁻¹ w.symm, fun s => by ext; simp, fun s => by ext; simp⟩
theorem actY_bijective : Function.Bijective (twoSidedMulPullback F g h) := by
  refine Function.bijective_iff_has_inverse.2 ⟨twoSidedMulPullback F g⁻¹ h⁻¹, fun s => ?_, fun s => ?_⟩ <;>
    rw [← AlgHom.comp_apply, actY_comp, inv_mul_cancel, mul_inv_cancel, actY_one, AlgHom.id_apply]
theorem actMatrixFactor_bijective : Function.Bijective (actMatrixFactor Λ g h) := by
  refine Function.bijective_iff_has_inverse.2 ⟨actMatrixFactor Λ g⁻¹ h⁻¹, fun s => ?_, fun s => ?_⟩ <;>
    rw [← AlgHom.comp_apply, actMatrixFactor_comp, inv_mul_cancel, mul_inv_cancel, actMatrixFactor_one, AlgHom.id_apply]
theorem map_actY_lY : (lY F N σ).map (twoSidedMulPullback F g h) =
    g.1.map (algebraMap ℂ_[p] _ ∘ cEmb σ) * lY F N σ * h.1.map (algebraMap ℂ_[p] _ ∘ cEmb σ) := by
  ext i j x
  refine mul_left_cancel₀ (𝔈.per_ne_zero true (side σ)) ?_
  have := congrFun₂ (F.coord_lin true σ g.1 h.1 x) i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Model.coord, Matrix.of_apply, lY, eval_actY, ev_entry, eval_lA, map_sum, map_mul,
    Function.comp_apply, AlgHom.commutes, Algebra.algebraMap_self_apply, Finset.sum_mul, Finset.mul_sum] at this ⊢
  refine this.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
  simp only [show ∀ k, embIn ℂ_[p] σ k = cEmb σ k from fun _ => rfl]; ring
end

variable (g h : GL (Fin N) K) (u u' : LegIndex F N → Kˣ) (w w' : Equiv.Perm (LegIndex F N))
theorem actLegFactor_one : actLegFactor Λ (1 : LegIndex F N → Kˣ) 1 = .id _ _ := by ext; simp
theorem actLegFactor_comp : (actLegFactor Λ u w).comp (actLegFactor Λ u' w') = actLegFactor Λ (u ∘ w' * u') (w * w') := by ext; simp [smul_smul, mul_comm]
theorem actMatrixFactor_comp_actLegFactor_comm : (actMatrixFactor Λ g h).comp (actLegFactor Λ u w) = (actLegFactor Λ u w).comp (actMatrixFactor Λ g h) := by ext; simp
theorem actLegFactor_comp_prY : (actLegFactor Λ u w).comp (prY Λ N) = prY Λ N := by ext; simp
theorem actLegFactor_comp_prP : (actLegFactor Λ u w).comp (prP Λ N) = (prP Λ N).comp (monomialPullback Λ u w) := by ext; simp
theorem actLegFactor_bijective : Function.Bijective (actLegFactor Λ u w) :=
  Function.bijective_iff_has_inverse.2 ⟨actLegFactor Λ (u ∘ w.symm)⁻¹ w.symm, fun s => by ext; simp, fun s => by ext; simp⟩
end ArtinSoluble.L.BerkovichSpaces
