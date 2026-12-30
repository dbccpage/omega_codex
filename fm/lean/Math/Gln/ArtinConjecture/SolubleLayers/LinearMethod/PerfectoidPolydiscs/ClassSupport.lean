import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DistinguishedClass
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
namespace Lift
open CompactSupportDeRham

theorem exists_cut {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z Z₀ Z₁ : Set (Pt p R)} (c0 : ClosedIn Z₀ Z) (c1 : ClosedIn Z₁ Z) (e : Z \ Z₀ = Z₁) (k : ℤ) :
    ∃ f : Module.End ℂ_[p] (CompactSupportDeRham Z k), ∀ {φ ψ a b}, RepresentsClass₃ φ a → RepresentsClass₃ ψ b → (f a = b ↔ deRhamComplex.Exact Z₀ k ψ ∧ deRhamComplex.Exact Z₁ k (φ - ψ)) := by
  have e' : Z \ Z₁ = Z₀ := by obtain ⟨A, -, rfl⟩ := c0; rw [← e]; simp
  have op {W} (c : ClosedIn W Z) : OpenIn (Z \ W) Z := by obtain ⟨A, h, rfl⟩ := c; exact ⟨_, h.isOpen_compl, by ext; simp⟩
  have o1 : OpenIn Z₁ Z := e ▸ op c0
  have ex {W φ} (d : φ ∈ deRhamComplex.deg k) (h : deRhamComplex.NullOn W φ) : (deRhamComplex : Cx (Pt p R) _).Exact W k φ := ⟨d, 0, Cx.Closed.zero.1, by rwa [map_zero, sub_zero]⟩
  have cut {φ} (h : deRhamComplex.Closed Z k φ) : ∃ ψ, deRhamComplex.Closed Z k ψ ∧ deRhamComplex.NullOn Z₁ (φ - ψ) ∧ deRhamComplex.NullOn (Z \ Z₁) ψ := by
    obtain ⟨ψ, a, b, c⟩ := isSoft_deRham.exists_extend o1 (h.restrict c1).1
    exact ⟨ψ, isSoft_deRham.closed_extend (fun x m => (e.ge m).1) (sub_sub_cancel φ ψ ▸ (h.restrict c1).sub (isSoft_deRham.closed (ex (sub_mem h.deg a.deg) b))) c, b, c⟩
  have inj : LinearMap.ker ((res k c0).prod (res k c1)) = ⊥ := LinearMap.ker_eq_bot'.2 fun a h => by
    have x0 := (a.is_out.res c0).exact_iff.2 (congrArg Prod.fst h)
    have x1 := (a.is_out.res c1).exact_iff.2 (congrArg Prod.snd h)
    obtain ⟨ψ, u, v, w⟩ := cut a.is_out.1
    rw [← a.is_out.exact_iff, ← sub_add_cancel a.out ψ]
    exact (isSoft_deRham.exact_extend (e' ▸ op c1) (x0.sub (ex u.deg (e' ▸ w))) (e ▸ v)).add
      (isSoft_deRham.exact_extend o1 (sub_sub_cancel a.out ψ ▸ x1.sub (ex (sub_mem x0.deg u.deg) v)) w)
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  refine ⟨l ∘ₗ LinearMap.prod 0 (res k c1), fun {φ ψ a b} i j => ?_⟩
  obtain ⟨θ, u, v, w⟩ := cut i.1
  have q : LinearMap.prod 0 (res k c1) a = (res k c0).prod (res k c1) (cls Z k θ) :=
    Prod.ext (((is u).res c0).exact_iff.1 (ex u.deg (e' ▸ w))).symm (((i.res c1).eq_iff ((is u).res c1)).1 (ex (sub_mem i.1.deg u.deg) v))
  rw [(j.res c0).exact_iff, (i.res c1).eq_iff (j.res c1), LinearMap.comp_apply, q, ← LinearMap.comp_apply, hl, LinearMap.id_apply,
    ← (LinearMap.ker_eq_bot.1 inj).eq_iff, ← q]
  exact Prod.ext_iff.trans (eq_comm.and Iff.rfl)

variable {N : ℕ}
theorem Res.can_cut {M B : Type} [AddCommGroup M] [Module ℂ_[p] M] [AddCommGroup B] [Module ℂ_[p] B] {u : Fin N → Fin N → Kˣ} {L}
    (X : Res M B (Delta u L)) {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} (J : Proj ε) {f : Module.End ℂ_[p] M} {g : Module.End ℂ_[p] B}
    (hf : ∀ γ : GG K N, ‖(γ.1⁻¹.det * γ.2.det).1‖ = 1 → ∀ m, f (X.ρ γ m) = X.ρ γ (f m))
    (hg : ∀ t : TT K N, ‖((diag t.1)⁻¹.det * (diag t.2).det).1‖ = 1 → ∀ b, g (X.τ t b) = X.τ t (g b)) (r : ∀ m, g (X.r m) = X.r (f m))
    {b} (h : g b = 0) : f (X.can J b) = 0 := by
  have key {B : Type} [AddCommGroup B] [Module ℂ_[p] B] (τ : Representation ℂ_[p] (TT K N) B) (g : Module.End ℂ_[p] B)
      (hg : ∀ t : TT K N, ‖((diag t.1)⁻¹.det * (diag t.2).det).1‖ = 1 → ∀ b, g (τ t b) = τ t (g b)) (b) :
      g (τ.asAlgebraHom (Delta u L) b) = τ.asAlgebraHom (Delta u L) (g b) := by
    suffices Commute g (τ.asAlgebraHom (Delta u L)) from LinearMap.congr_fun this.eq b
    rw [Delta, map_list_prod, List.map_map]
    refine .list_prod_right _ _ (List.forall_mem_map.2 fun x _ => ?_)
    rw [Function.comp_apply, map_sub, map_smul, Representation.asAlgebraHom_of, map_one]
    exact .sub_right (.smul_right (LinearMap.ext (hg _ (by simp [theta]))) _) (.one_right _)
  obtain ⟨m, e⟩ := X.coker (X.τ.asAlgebraHom (Delta u L) b)
  rw [X.can_apply, X.lift_eq J e, ← J.natural X.smooth X.smooth f fun γ a b => hf γ ?_, key (tor X.ρ) f fun t => hf (inc t),
    X.congr J (m' := 0), map_zero, map_zero]
  · rw [← r, e, key _ _ hg, key _ _ hg, h]; simp only [map_zero]
  · rw [map_inv, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
    exact (congrArg₂ (fun a b : ℝ => a⁻¹ * b) a b).trans (by simp)

variable {F : Model 𝔈 K} {Λ : Legs F} {𝔅 : FarguesFontaineRing Λ} {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ}

variable (𝔅) in
theorem pieces (h : IsCompactApartSubset V) {A : Set Kˣ} (hA : IsClosed A) : ClosedIn (𝔅.X A V) (𝔅.X .univ V) ∧ 𝔅.X .univ V \ 𝔅.X A V = 𝔅.X Aᶜ V := by
  have hV : V ⊆ NonzeroLegsLocus Λ _ := fun _ m => (h.1 m).1
  exact ⟨𝔅.closedIn_X hV hA, by rw [𝔅.X_eq hV A, 𝔅.X_eq hV Aᶜ]; ext; simp⟩

theorem Data.e_unit (D : Data 𝔅 N) (h : IsCompactApartSubset V) (hε : ∀ k, IsLocallyConstant (ε k)) (J : Proj ε) :
    deRhamComplex.Exact (𝔅.X {ν | ‖(ν : K)‖ ≠ 1} V) (dimSubLegCount F N) (D.e V J) := by
  let A : Set Kˣ := {ν | ‖(ν : K)‖ = 1}
  have hA : IsClopen A := by
    simp only [A, ← mem_sphere_zero_iff_norm]
    exact (IsUltrametricDist.isClopen_sphere (0 : K) one_ne_zero).preimage Units.continuous_val
  have st {u : Kˣ} (hu : ‖u.1‖ = 1) : (u * ·) ⁻¹' A = A ∧ (u * ·) ⁻¹' Aᶜ = Aᶜ := by
    simp only [Set.preimage_compl, A, Set.preimage_setOf_eq, Units.val_mul, norm_mul, hu, one_mul, and_self]
  have cB {A} (hA : IsClosed A) : ClosedIn (above (prY Λ N) (𝔅.X A V) (Tri F N)) (𝔅.TriangularPart V) := by
    obtain ⟨C, a, b⟩ := (pieces 𝔅 h hA).1
    exact ⟨C, a, by rw [b]; exact Set.inter_right_comm _ _ _⟩
  obtain ⟨f, hf⟩ := exists_cut (pieces 𝔅 h hA.1).1 (pieces 𝔅 h hA.compl.1).1 (pieces 𝔅 h hA.1).2 (dimSubLegCount F N)
  obtain ⟨g, hg⟩ := exists_cut (cB hA.1) (cB hA.compl.1) (by rw [← (pieces 𝔅 h hA.1).2]; exact (inf_sdiff_distrib_right _ _ _).symm) (dimSubLegCount F N)
  have pX {A} {g g' : GL (Fin N) K} (e : (g.det * g'.det * ·) ⁻¹' A = A) : IsProper (actMatrixFactor Λ g g') (𝔅.X A V) (𝔅.X A V) :=
    .of_bijective (actMatrixFactor_bijective g g') fun z => by rw [𝔅.comap_actMatrixFactor_mem_iff, e]
  have pB {A} {d d' : Fin N → Kˣ} (e : ((diag d).det * (diag d').det * ·) ⁻¹' A = A) :
      IsProper (actMatrixFactor Λ (diag d) (diag d')) (above (prY Λ N) (𝔅.X A V) (Tri F N)) (above (prY Λ N) (𝔅.X A V) (Tri F N)) :=
    .of_bijective (actMatrixFactor_bijective _ _) fun z => by
      rw [above, Set.mem_inter_iff, 𝔅.comap_actMatrixFactor_mem_iff, e, Set.mem_preimage, cc, actMatrixFactor_comp_prY]
      exact and_congr_right fun m => tri_iff d d' _ (mapsTo_comap_prY m.1.1)
  refine sub_zero (D.e V J) ▸ ((hf (D.is_e h J) .zero).1 ((D.X h).can_cut J (g := g) (fun γ u m => ?_) (fun t u m => ?_) (fun m => ?_) ?_)).2
  · have := (hf m.is_out (is_out _)).1 rfl
    rw [hf (D.is_ρ h (is_out _) γ) (D.is_ρ h (is_out _) γ), ← map_sub]
    exact ⟨this.1.map (pX (st u).1), this.2.map (pX (st u).2)⟩
  · have := (hg m.is_out (is_out _)).1 rfl
    rw [← map_inv diag] at u
    rw [hg (D.is_τ h (is_out _) t) (D.is_τ h (is_out _) t), ← map_sub]
    exact ⟨this.1.map (pB (st u).1), this.2.map (pB (st u).2)⟩
  · have := (hf m.is_out (is_out _)).1 rfl
    have c := isClosed_tri.preimage (Pt.continuous_comap (prY Λ N))
    exact (hg (D.is_r h (is_out _)) (D.is_r h (is_out _))).2 ⟨this.1.restrict ⟨_, c, rfl⟩, this.2.restrict ⟨_, c, rfl⟩⟩
  · rw [hg (is_std 𝔅 h hε) .zero, sub_zero]
    refine ⟨.zero, (is_std 𝔅 h hε).1.deg, 0, Cx.Closed.zero.1, ?_⟩
    rw [map_zero, sub_zero]
    have (t : Fin N → Kˣ) (ht : ∏ k, t k ∈ Aᶜ) : torusFn ε t = 0 := by
      by_contra c
      refine ht (show ‖(∏ k, t k).1‖ = 1 from ?_)
      rw [Units.coe_prod, norm_prod]
      exact Finset.prod_eq_one fun k m => by_contra fun n => c (Finset.prod_eq_zero m (if_neg n))
    exact 𝔅.std_null h.1 h.2 (isCc_torusFn hε) this
end ArtinSoluble.L.BerkovichSpaces.Lift
