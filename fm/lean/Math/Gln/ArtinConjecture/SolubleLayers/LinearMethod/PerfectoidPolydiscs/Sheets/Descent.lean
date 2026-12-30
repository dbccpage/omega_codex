import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets.SheetCover
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PushforwardDefs
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {U V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}
  {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} {T : Set (Pt p (Hol (MatrixDisc F N)))} {β : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ (LegIndex F N)))}
  {e : AlexanderSpanierDeRhamCochain p (Hol (MatrixLegDisc Λ N))} {h : AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N))} {A A' : Set Kˣ}
namespace SheetPushforward

theorem norm_prod_units {u : LegIndex F N → Kˣ} (hu : AreUnits u) : ‖((∏ j, u j : Kˣ) : K)‖ = 1 := by
  rw [Units.coe_prod, norm_prod]; exact Finset.prod_eq_one fun j _ => hu j

theorem dim_add : Fintype.card (LegIndex F N) + dimSubLegCount F N = dimY F N := add_sub_cancel ..

def Radial (A : Set Kˣ) : Prop := ∀ ν ∈ A, ∀ μ : Kˣ, ‖(μ : K)‖ = ‖(ν : K)‖ → μ ∈ A

theorem Radial.univ : Radial (.univ : Set Kˣ) := fun _ _ _ _ => trivial
theorem Radial.isOpen (h : Radial A) : IsOpen A := isOpen_iff_forall_mem_open.2 fun ν m =>
  ⟨Units.val ⁻¹' Metric.sphere (0 : K) ‖(ν : K)‖, fun μ k => h ν m μ (mem_sphere_zero_iff_norm.1 k),
    (IsUltrametricDist.isOpen_sphere _ (norm_ne_zero_iff.2 ν.ne_zero)).preimage Units.continuous_val, mem_sphere_zero_iff_norm.2 rfl⟩
theorem Radial.isClosed (h : Radial A) : IsClosed A := ⟨Radial.isOpen fun ν n μ e m => n (h μ m ν e.symm)⟩

variable [NeZero N] (hU : IsEigenclassSheet U V ε ϑ β)
include hU

theorem legged : U ⊆ NonzeroLegsLocus Λ _ := fun _ m => (hU.apart (hU.le m)).1

theorem above_eq : above (prP Λ N) (𝔅.X A V) U = 𝔅.X A U := by rw [𝔅.above_X, Set.inter_eq_right.2 hU.le]

theorem openIn_nu {Z} (le : Z ⊆ 𝔅.X A' U) (o : IsOpen A) : OpenIn (Z ∩ 𝔅.nu ⁻¹' A) Z :=
  let ⟨O, o, e⟩ := continuousOn_iff'.1 ((𝔅.continuousOn_nu (legged hU)).mono le) A o
  ⟨O, o, by rw [Set.inter_comm, e, Set.inter_comm]⟩

theorem closedIn_nu {Z} (le : Z ⊆ 𝔅.X A' U) (o : IsClosed A) : ClosedIn (Z ∩ 𝔅.nu ⁻¹' A) Z :=
  let ⟨O, o, e⟩ := continuousOn_iff_isClosed.1 ((𝔅.continuousOn_nu (legged hU)).mono le) A o
  ⟨O, o, by rw [Set.inter_comm, e, Set.inter_comm]⟩

theorem openIn_sheet : OpenIn (𝔅.X A U) (𝔅.X A (Apart Λ _)) :=
  let ⟨O, o, e⟩ := openIn_between hU.isOpen (hU.le.trans hU.apart) fun _ m => m.1.1
  ⟨_, o.preimage (Pt.continuous_comap (prP Λ N)), by rw [e, ← 𝔅.above_X]; rfl⟩

theorem comap_legAction_mem_iff {z} (m : z ∈ 𝔅.X A U) (u w) : z.comap (actLegFactor Λ u w) ∈ 𝔅.X A' U ↔ (AreUnits u ∧ w = 1) ∧ 𝔅.nu z / ∏ j, u j ∈ A' := by
  rw [← hU.mem_iff u w _ m.1.2]
  exact ⟨fun k => ⟨((𝔅.comap_actLegFactor_mem_iff u w).1 k).1.2, 𝔅.nu_comap_actLegFactor u w (legged hU) m ▸ 𝔅.nu_mem (legged hU) k⟩,
    fun k => (𝔅.comap_actLegFactor_mem_iff u w).2 (𝔅.mem_X_nu (A := A) ⟨⟨m.1.1, k.1⟩, m.2⟩ k.2)⟩

theorem isSheet (hA : Radial A) : IsSheet (rhoL Λ N) (LegGrp.units K _) (𝔅.X .univ (Apart Λ _)) (𝔅.X A U) :=
  ⟨openIn_trans (𝔅.openIn_X (legged hU) hA.isOpen) (openIn_sheet 𝔅 hU), fun γ _ m => (comap_legAction_mem_iff 𝔅 hU m γ.u γ.w).trans <|
    and_iff_left_of_imp fun k => hA _ (𝔅.nu_mem (legged hU) m) _ (by rw [Units.val_div_eq_div_val, norm_div, norm_prod_units k.1, div_one])⟩

theorem isSheet_one : IsSheet ((rhoL Λ N).comp (LegGrp.prod K _).ker.subtype) ((LegGrp.units K _).subgroupOf _) (𝔅.X {1} (Apart Λ _)) (𝔅.X {1} U) :=
  ⟨openIn_sheet 𝔅 hU, fun γ _ m => (comap_legAction_mem_iff 𝔅 hU m γ.1.u γ.1.w).trans <|
    and_iff_left (div_eq_one.2 ((Set.mem_singleton_iff.1 (𝔅.nu_mem (legged hU) m)).trans (MonoidHom.mem_ker.1 γ.2).symm))⟩

theorem image_invertibleLocus : Pt.comap (prY Λ N) '' 𝔅.X A U ⊆ InvertibleLocus F N :=
  Set.image_subset_iff.2 fun _ m => (𝔅.prY_mem_invertibleLocus m).2 fun σ j => hU.reg _ (hU.le m.1.2) j σ

theorem openIn_image (hA : Radial A) : OpenIn (Pt.comap (prY Λ N) '' 𝔅.X A U) (InvertibleLocus F N) :=
  openIn_between (openIn_trans ((𝔅.isCover N).openIn (isSheet 𝔅 hU hA).1) 𝔅.openIn_distinctLegsLocus) (image_invertibleLocus 𝔅 hU) fun _ m => m.1

theorem isCover (hA : Radial A) (hT : IsClosed T) :
    IsCover ((rhoL Λ N).comp (LegGrp.units K _).subtype) (prY Λ N) (above (prY Λ N) (𝔅.X A U) T) (Pt.comap (prY Λ N) '' 𝔅.X A U ∩ T) :=
  isCover_sheet (𝔅.isCover N) LegGrp.isCompact_units.isClosed (isSheet 𝔅 hU hA) hT

local instance compactUnits : CompactSpace (LegGrp.units K (LegIndex F N)) := isCompact_iff_compactSpace.1 LegGrp.isCompact_units

theorem above_inter : above (prY Λ N) (𝔅.X A U) T ∩ 𝔅.nu ⁻¹' A' = above (prY Λ N) (𝔅.X (A ∩ A') U) T := by
  rw [above, above, 𝔅.X_eq (legged hU) A, 𝔅.X_eq (legged hU) (A ∩ A'), Set.preimage_inter]; ac_rfl

variable {𝔅}
theorem exact_inter {k} (he : deRhamComplex.Exact (above (prY Λ N) (𝔅.X A U) T) k e) (c : IsClosed A') : deRhamComplex.Exact (above (prY Λ N) (𝔅.X (A ∩ A') U) T) k e :=
  above_inter 𝔅 hU ▸ he.restrict (closedIn_nu 𝔅 hU Set.inter_subset_left c)

theorem beta_mul_exact (he : deRhamComplex.Exact (above (prY Λ N) (𝔅.X A V) T) (dimSubLegCount F N) e) :
    deRhamComplex.Exact (above (prY Λ N) (𝔅.X A U) T) (dimY F N) (AlexanderSpanierDeRhamCochain.map (prP Λ N) β * e) := by
  have := mul_exact (prP Λ N) hU.closed he
  rw [dim_add] at this
  rwa [← above_eq 𝔅 hU, above, above, Set.inter_right_comm]

theorem exact_image (hA : Radial A) (hT : IsClosed T) (he : deRhamComplex.Exact (above (prY Λ N) (𝔅.X A V) T) (dimSubLegCount F N) e)
    (cl : deRhamComplex.Closed (Pt.comap (prY Λ N) '' 𝔅.X A U ∩ T) (dimY F N) h)
    (H : ∀ c : ℂ_[p]ˣ, deRhamComplex.Exact (above (prY Λ N) (𝔅.X (ϑ ⁻¹' {c}) U) T) (dimY F N) (AlexanderSpanierDeRhamCochain.map (prP Λ N) β * e - (c : ℂ_[p]) • AlexanderSpanierDeRhamCochain.map (prY Λ N) h)) :
    deRhamComplex.Exact (Pt.comap (prY Λ N) '' 𝔅.X A U ∩ T) (dimY F N) h := by
  have cov := isCover 𝔅 hU hA hT
  refine cov.exact_of_map cl (exact_of_pieces isSoft_deRham (c := ϑ ∘ 𝔅.nu) (fun c => openIn_nu 𝔅 hU Set.inter_subset_left (hU.smooth {c}))
    (cl.map cov.isProper) fun c => ?_)
  have b := exact_inter hU (H c) hA.isClosed
  rw [Set.inter_comm] at b
  have := ((exact_inter hU (beta_mul_exact hU he) (A' := ϑ ⁻¹' {c}) (hU.smooth.isClosed_fiber c)).sub b).smul (c : ℂ_[p])⁻¹
  rwa [sub_sub_cancel, inv_smul_smul₀ c.ne_zero, ← above_inter 𝔅 hU] at this

theorem beta_mul_eigen (he : 𝔅.IsEigen V ε e) {u} (hu : AreUnits u) : deRhamComplex.Exact (𝔅.X .univ U) (dimY F N)
    ((ϑ (∏ j, u j) : ℂ_[p]) • AlexanderSpanierDeRhamCochain.map (actLegFactor Λ u 1) (AlexanderSpanierDeRhamCochain.map (prP Λ N) β * e) - AlexanderSpanierDeRhamCochain.map (prP Λ N) β * e) := by
  have c := (isSoft_deRham.closed (he.eigen u hu)).add (he.closed.smul (∏ j, (ε j.1 (u j) : ℂ_[p])))
  rw [sub_add_cancel] at c
  have ne : ∏ j : LegIndex F N, (ε j.1 (u j) : ℂ_[p]) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Units.ne_zero _
  have pr : ∏ j : LegIndex F N, ((ε j.1 * ϑ) (u j) : ℂ_[p]) = (∏ j, (ε j.1 (u j) : ℂ_[p])) * ϑ (∏ j, u j) := by
    rw [map_prod, Units.coe_prod, ← Finset.prod_mul_distrib]; rfl
  have := ((exact_mul (prP Λ N) (hU.eigen u hu) c).add (mul_exact (prP Λ N) hU.closed (he.eigen u hu))).smul (∏ j, (ε j.1 (u j) : ℂ_[p]))⁻¹
  rwa [dim_add, above_eq 𝔅 hU, map_sub, sub_mul, mul_sub, sub_add_sub_cancel, map_smul, smul_mul_assoc, mul_smul_comm, pr, mul_smul, ← smul_sub,
    inv_smul_smul₀ ne, AlexanderSpanierDeRhamCochain.map_map, ← actLegFactor_comp_prP, ← AlexanderSpanierDeRhamCochain.map_map, ← map_mul (AlexanderSpanierDeRhamCochain.map (actLegFactor Λ u 1))] at this

theorem exists_push (he : 𝔅.IsEigen V ε e) : ∃ h, 𝔅.IsPush U .univ ϑ β e h := by
  have cov := isCover 𝔅 hU .univ isClosed_univ
  have cl := closed_mul (prP Λ N) hU.closed he.closed
  rw [dim_add, above_eq 𝔅 hU] at cl
  simp only [FarguesFontaineRing.IsPush, above, Set.preimage_univ, Set.inter_univ] at cov ⊢
  have eig (u : LegIndex F N → Kˣ) := beta_mul_eigen hU he (u := u)
  generalize AlexanderSpanierDeRhamCochain.map (prP Λ N) β * e = ω at *
  have o (c) : OpenIn (𝔅.X .univ U ∩ ϑ ∘ 𝔅.nu ⁻¹' {c}) (𝔅.X .univ U) := openIn_nu 𝔅 hU subset_rfl (hU.smooth {c})
  have k (c) : ClosedIn (𝔅.X .univ U ∩ ϑ ∘ 𝔅.nu ⁻¹' {c}) (𝔅.X .univ U) := closedIn_nu 𝔅 hU subset_rfl (hU.smooth.isClosed_fiber c)
  obtain ⟨ψ, hψ, tw⟩ := exists_twist o k cl fun c => (c : ℂ_[p])⁻¹
  obtain ⟨φ, hφ, eq⟩ := cov.descend hψ fun γ => by
    have c := (hψ.map (Z' := 𝔅.X .univ U) (.of_bijective (f := (rhoL Λ N).comp (LegGrp.units K _).subtype γ) (actLegFactor_bijective _ _) fun x =>
      ⟨fun m => by have := cov.stable γ⁻¹ m; rwa [Pt.comap_comap, ← AlgHom.End_toSemigroup_toMul_mul, ← map_mul, mul_inv_cancel, map_one] at this,
        fun m => cov.stable γ m⟩)).sub hψ
    obtain ⟨⟨u, w⟩, hu, rfl : w = 1⟩ := γ
    refine exact_of_pieces isSoft_deRham o c fun i => exact_congr (((eig u hu).restrict (k i)).smul (i : ℂ_[p])⁻¹) c.deg ?_
    rintro x ⟨m, rfl⟩
    convert sub_mem (AlexanderSpanierDeRhamCochain.null_map (tw _ ((comap_legAction_mem_iff 𝔅 hU m u 1).2 ⟨⟨hu, rfl⟩, trivial⟩))) (tw x m) using 1
    simp only [Function.comp_apply, 𝔅.nu_comap_actLegFactor u 1 (legged hU) m, map_div, Units.val_div_eq_div_val, inv_div, map_sub, map_smul,
      MonoidHom.comp_apply, Subgroup.subtype_apply, rhoL_apply]
    module
  obtain ⟨h, ch, e, n⟩ := exists_closed isSoft_deRham (openIn_image 𝔅 hU .univ) hφ
  refine ⟨h, h, ch, sub_self h ▸ .zero, n, fun c => ?_⟩
  rw [𝔅.X_eq (legged hU)]
  refine exact_congr ((eq.restrict (k c)).smul c) (sub_mem cl.deg (AlexanderSpanierDeRhamCochain.deg_smul (deg_map _ ch.deg) _)) ?_
  rintro x ⟨m, rfl⟩
  convert AlexanderSpanierDeRhamCochain.null_smul (sub_mem (AlexanderSpanierDeRhamCochain.null_map (e _ ⟨x, m, rfl⟩)) (tw x m)) (ϑ (𝔅.nu x)) using 1
  simp only [smul_sub, map_sub, Function.comp_apply, smul_inv_smul₀ (Units.ne_zero _)]
  abel

variable (𝔅) in
theorem image_nonunit : Pt.comap (prY Λ N) '' 𝔅.X {ν | ‖(ν : K)‖ ≠ 1} U = Pt.comap (prY Λ N) '' 𝔅.X .univ U \ Pt.comap (prY Λ N) '' 𝔅.X {1} U := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨z, m, rfl⟩
    refine ⟨⟨z, 𝔅.mem_X_nu m trivial, rfl⟩, fun ⟨z', m', e⟩ => ?_⟩
    obtain ⟨γ, rfl⟩ := 𝔅.exists_comap_matrixLegDiscAction_eq (legged hU) m' m e
    have ⟨a, b⟩ := (comap_legAction_mem_iff 𝔅 hU m' γ.u γ.w).1 m
    exact b (by rw [show 𝔅.nu z' = 1 from 𝔅.nu_mem (legged hU) m', Units.val_div_eq_div_val, norm_div, norm_prod_units a.1]; simp)
  · rintro ⟨⟨z, m, rfl⟩, n⟩
    refine ⟨z, 𝔅.mem_X_nu m fun k => n ⟨_, (comap_legAction_mem_iff 𝔅 hU m (Pi.mulSingle 0 (𝔅.nu z)) 1).2 ⟨⟨fun j => ?_, rfl⟩, by simp⟩,
      by rw [Pt.comap_comap, actLegFactor_comp_prY]⟩, rfl⟩
    rw [Pi.mulSingle_apply]
    split_ifs
    exacts [k, norm_one]

theorem exists_one (H : 𝔅.IsPush U .univ ϑ β e h) (unit : deRhamComplex.Exact (𝔅.X {ν | ‖(ν : K)‖ ≠ 1} V) (dimSubLegCount F N) e) :
    ∃ h', deRhamComplex.Closed (spec _) (dimY F N) h' ∧ deRhamComplex.Closed (InvertibleLocus F N) (dimY F N) h' ∧ deRhamComplex.Exact (InvertibleLocus F N) (dimY F N) (h - h') ∧
      deRhamComplex.NullOn (spec _ \ Pt.comap (prY Λ N) '' 𝔅.X {1} U) h' ∧ deRhamComplex.Exact (𝔅.X {1} U) (dimY F N) (AlexanderSpanierDeRhamCochain.map (prP Λ N) β * e - AlexanderSpanierDeRhamCochain.map (prY Λ N) h') := by
  obtain ⟨g, cl, eq, n, H⟩ := H
  have hA : Radial {ν : Kˣ | ‖(ν : K)‖ ≠ 1} := fun _ m _ e => e.trans_ne m
  have van := fun a b => exact_image hU hA isClosed_univ a b H
  have one := exact_inter hU (H 1) (isClosed_singleton (x := 1))
  rw [Set.inter_eq_right.2 (by simp), Units.val_one, one_smul] at one
  have o₁ := openIn_trans ((𝔅.isCover_one N).openIn (openIn_sheet 𝔅 hU)) 𝔅.openIn_distinctLegsLocus
  have o₂ := openIn_image 𝔅 hU hA
  simp only [above, Set.preimage_univ, Set.inter_univ, image_nonunit 𝔅 hU] at cl eq n van one o₂
  have c := closed_open isSoft_deRham (openIn_image 𝔅 hU .univ) cl n
  have le : Pt.comap (prY Λ N) '' 𝔅.X {1} U ⊆ Pt.comap (prY Λ N) '' 𝔅.X .univ U := Set.image_mono fun _ m => 𝔅.mem_X_nu m trivial
  have c₁ := c.restrict (closedIn_diff (openIn_between o₂ Set.diff_subset (image_invertibleLocus 𝔅 hU)))
  rw [Set.diff_diff_cancel_left le] at c₁
  obtain ⟨h', c', e', n'⟩ := exists_closed isSoft_deRham o₁ c₁
  refine ⟨h', c', closed_open isSoft_deRham openIn_invertibleLocus c' fun x m => n' x ⟨m.1, fun k => m.2 (image_invertibleLocus 𝔅 hU k)⟩, ?_, n', ?_⟩
  · rw [← sub_add_sub_cancel h g h']
    refine eq.add (isSoft_deRham.exact_extend o₂ (exact_congr (van unit (c.restrict (closedIn_diff
      (openIn_between o₁ le fun _ m => (image_invertibleLocus 𝔅 hU m).1)))) (sub_mem c.deg c'.deg) fun x m => ?_) fun x m => ?_)
    · rw [sub_sub_cancel_left]; exact neg_mem (n' x ⟨(image_invertibleLocus 𝔅 hU m.1).1, m.2⟩)
    · exact by_cases (e' x) fun k => sub_mem (n x ⟨m.1, fun l => m.2 ⟨l, k⟩⟩) (n' x ⟨m.1.1, k⟩)
  · rw [← sub_add_sub_cancel _ (AlexanderSpanierDeRhamCochain.map (prY Λ N) g), ← map_sub]
    exact one.add (exact_congr .zero (deg_map _ (sub_mem c.deg c'.deg)) fun x m => sub_mem (AlexanderSpanierDeRhamCochain.null_map (e' _ ⟨x, m, rfl⟩)) (zero_mem _))

end SheetPushforward
end ArtinSoluble.L.BerkovichSpaces
