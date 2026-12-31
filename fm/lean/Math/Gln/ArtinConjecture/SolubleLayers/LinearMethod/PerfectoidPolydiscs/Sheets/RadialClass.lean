import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets.ThinTubes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeRhamCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Polydisc
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PushforwardDefs
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
namespace SheetPushforward
section
variable {R S J : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] [Fintype J] {φ ψ : J → AlexanderSpanierDeRhamCochain p R} {x : Pt p R}

theorem map_coProd (f : R →ₐ[ℂ_[p]] S) (φ : J → AlexanderSpanierDeRhamCochain p R) : AlexanderSpanierDeRhamCochain.map f (AlexanderSpanierDeRhamCochain.prod φ) = AlexanderSpanierDeRhamCochain.prod fun j => AlexanderSpanierDeRhamCochain.map f (φ j) := by
  rw [AlexanderSpanierDeRhamCochain.prod, map_list_prod, List.map_map]; rfl

theorem d_eq (φ : AlexanderSpanierDeRhamCochain p R) : deRhamComplex.d φ = AlexanderSpanierDeRhamCochain.D φ := rfl

theorem prod_null (j) (h : φ j ∈ deRhamComplex.null x) : AlexanderSpanierDeRhamCochain.prod φ ∈ deRhamComplex.null x := by
  obtain ⟨s, t, e⟩ := List.append_of_mem (Finset.mem_toList.2 (Finset.mem_univ j))
  rw [AlexanderSpanierDeRhamCochain.prod, e, List.map_append, List.prod_append]
  exact AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_mul h _)

theorem prod_cocycle {Z} (h : ∀ j, deRhamComplex.Cocycle Z 1 (φ j)) : deRhamComplex.Cocycle Z (Fintype.card J) (AlexanderSpanierDeRhamCochain.prod φ) := by
  rw [AlexanderSpanierDeRhamCochain.prod, Fintype.card, ← Finset.length_toList]
  induction (Finset.univ : Finset J).toList with
  | nil => rw [List.map_nil, List.prod_nil, ← map_one AlexanderSpanierDeRhamCochain.step]; exact AlexanderSpanierDeRhamCochain.const_cocycle 1
  | cons j l ih => simpa [add_comm] using (h j).mul ih

theorem prod_congr {c : J → ℂ_[p]} (h : ∀ j, c j • φ j - ψ j ∈ deRhamComplex.null x) : (∏ j, c j) • AlexanderSpanierDeRhamCochain.prod φ - AlexanderSpanierDeRhamCochain.prod ψ ∈ deRhamComplex.null x := by
  rw [AlexanderSpanierDeRhamCochain.prod, AlexanderSpanierDeRhamCochain.prod, ← Finset.prod_map_toList]
  induction (Finset.univ : Finset J).toList with
  | nil => simp
  | cons j l ih =>
    have := add_mem (AlexanderSpanierDeRhamCochain.mul_null (c j • φ j) ih) (AlexanderSpanierDeRhamCochain.null_mul (h j) (l.map ψ).prod)
    rwa [mul_sub, sub_mul, sub_add_sub_cancel, smul_mul_smul_comm] at this
end

variable {F : Model 𝔈 K} (Λ : Legs F)

structure IsLoop (σ : Emb p K) (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) (r : ℝ) (γ : AlexanderSpanierDeRhamCochain p (Hol Λ.B1.D)) : Prop where
  cocycle : deRhamComplex.Cocycle (spec _) 1 γ
  null : deRhamComplex.NullOn (spec _ \ thin Λ σ {r}) γ
  eigen : ∀ u : Kˣ, ‖(u : K)‖ = 1 → deRhamComplex.NullOn (spec _) ((ϑ u : ℂ_[p]) • AlexanderSpanierDeRhamCochain.map (dilationPullback Λ u) γ - γ)

theorem isLoop (σ) {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} (hϑ : IsLocallyConstant ϑ) : ∀ᶠ r in 𝓝 0, IsLoop Λ σ ϑ r (AlexanderSpanierDeRhamCochain.gamma Λ σ (unitFn ϑ) r) := by
  filter_upwards [tubeFn_in Λ σ hϑ, tubeFn_out Λ σ hϑ] with r hi ho
  rw [gamma_eq]
  have null : deRhamComplex.NullOn (spec _ \ thin Λ σ {r}) (AlexanderSpanierDeRhamCochain.step (tubeFn Λ σ (unitFn ϑ)) * AlexanderSpanierDeRhamCochain.radialCocycle r (lE Λ σ)) := fun x h => (eq_or_ne (x (lE Λ σ)) r).elim
    (fun e => AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_step (ho x h.1 e.le fun k => h.2 (thin_of k e))) _) fun ne => AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne ne)
  have d := AlexanderSpanierDeRhamCochain.deg_step (isTube Λ σ hϑ).finite
  generalize tubeFn Λ σ (unitFn ϑ) = g at *
  have c := AlexanderSpanierDeRhamCochain.cocycle_rim (Z := spec Λ.B1.D) r (lE Λ σ)
  refine ⟨⟨by simpa only [zero_add] using AlexanderSpanierDeRhamCochain.deg_mul d c.deg, fun x h => AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_step _) (c.reg x h), fun x h => ?_⟩, null, fun u hu x h => ?_⟩ <;>
    by_cases m : x ∈ thin Λ σ {r}
  · obtain ⟨v, hv⟩ := hi x (thin_of m (le_of_eq m.2.2))
    have a := hv 1 norm_one
    rw [Units.val_one, actE_one] at a
    rw [d_eq, AlexanderSpanierDeRhamCochain.D_mul d, ← d_eq (AlexanderSpanierDeRhamCochain.radialCocycle _ _)]
    exact add_mem (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_D_step a) _) (AlexanderSpanierDeRhamCochain.null_smul (AlexanderSpanierDeRhamCochain.mul_null _ (c.closed x h)) _)
  · exact isSoft_deRham.d_null _ _ (null x ⟨h, m⟩)
  · obtain ⟨v, hv⟩ := hi x (thin_of m (le_of_eq m.2.2))
    have a := hv 1 norm_one
    rw [Units.val_one, actE_one, Pt.comap_id] at a
    have e : (AlexanderSpanierDeRhamCochain.radialCocycle r (dilationPullback Λ u (lE Λ σ)) : AlexanderSpanierDeRhamCochain p _) = AlexanderSpanierDeRhamCochain.radialCocycle r (lE Λ σ) := by simp only [AlexanderSpanierDeRhamCochain.radialCocycle, val_dilationPullback_ell, hu, one_mul]
    rw [map_mul, AlexanderSpanierDeRhamCochain.map_step, AlexanderSpanierDeRhamCochain.map_radialCocycle, e, ← smul_mul_assoc, ← sub_mul, ← map_smul AlexanderSpanierDeRhamCochain.step, ← map_sub AlexanderSpanierDeRhamCochain.step]
    refine AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_step ?_) _
    filter_upwards [a, (Pt.continuous_comap _).continuousAt.eventually (hv u hu)] with y a b
    simp [a, b, mul_left_comm (ϑ u : ℂ_[p])]
  · refine sub_mem (AlexanderSpanierDeRhamCochain.null_smul (AlexanderSpanierDeRhamCochain.null_map (null _ ⟨mapsTo_comap_actE _ h, fun k => m ?_⟩)) _) (null x ⟨h, m⟩)
    have := comap_dilationPullback_mem_thin (k := (u : K)⁻¹) k (by rw [norm_inv, hu, inv_one])
    rwa [Pt.comap_comap, actE_comp, mul_inv_cancel₀ u.ne_zero, actE_one] at this

section
variable {J : Type} [Fintype J] (σ : J → Emb p K) (u : J → Kˣ) {I I' : J → Set ℝ}

def legOver (j : J) : Hol Λ.B1.D →ₐ[ℂ_[p]] Hol (LegDisc Λ J) := (monomialPullback Λ u⁻¹ 1).comp (legAt Λ j)

def box (I : J → Set ℝ) : Set (Pt p (Hol (LegDisc Λ J))) := {x ∈ spec (LegDisc Λ J) | ∀ j, x.comap (legOver Λ u j) ∈ thin Λ (σ j) (I j)}

theorem monomialPullback_legAt_ell (w j τ) : monomialPullback Λ u w (legAt Λ j (lE Λ τ)) = cEmb τ (u j) • legAt Λ (w j) (lE Λ τ) := by ext; simp [l_smul]

theorem legOver_lE (j τ) : legAt Λ j (lE Λ τ) = cEmb τ (u j) • legOver Λ u j (lE Λ τ) := by
  rw [legOver, AlgHom.comp_apply, monomialPullback_legAt_ell, smul_smul, ← map_mul]; simp

theorem val_legAt (x : Pt p _) (j τ) : x (legAt Λ j (lE Λ τ)) = ‖(u j : K)‖ * x.comap (legOver Λ u j) (lE Λ τ) := by
  rw [legOver_lE Λ u, x.smul, C.Rec.norm_emb]; rfl

theorem monomialPullback_comp_legOver (v : J → Kˣ) (j) : (monomialPullback Λ v 1).comp (legOver Λ u j) = (legOver Λ u j).comp (dilationPullback Λ (v j)) := by
  ext; simp [legOver, smul_comm (v j : K)]

theorem mapsTo_legOver (j) : Set.MapsTo (Pt.comap (legOver Λ u j)) (spec _) (spec _) := (mapsTo_legAt j).comp (mapsTo_comap_actP u⁻¹ 1)

theorem box_mono (h : ∀ j, I j ⊆ I' j) : box Λ σ u I ⊆ box Λ σ u I' := fun _ m => ⟨m.1, fun j => thin_mono (h j) (m.2 j)⟩

theorem comap_inv (x : Pt p _) : (x.comap (monomialPullback Λ u⁻¹ 1)).comap (monomialPullback Λ u 1) = x := by
  rw [Pt.comap_comap, show (monomialPullback Λ u⁻¹ 1).comp (monomialPullback Λ u 1) = .id _ _ by ext; simp]; rfl

theorem isCompact_box (h : ∀ j, IsClosed (I j)) : IsCompact (box Λ σ u I) := by
  obtain ⟨ρ, le, hρ⟩ : ∃ ρ : ℝ, (∀ j, outer Λ (σ j) ≤ ρ) ∧ ρ ∈ Set.Ioo 0 1 := Eventually.exists (f := 𝓝[<] 1) <|
    .and (eventually_all.2 fun j => nhdsWithin_le_nhds (le_mem_nhds (outer_mem Λ _).2)) (Ioo_mem_nhdsLT one_pos)
  convert ((isCompact_ball (LegDisc Λ J) hρ.2).image (Pt.continuous_comap (monomialPullback Λ u 1))).inter_right
    (isClosed_iInter fun j => (isCompact_thin Λ (σ j) (h j)).isClosed.preimage (Pt.continuous_comap (legOver Λ u j)))
  refine Set.ext fun x => ⟨fun m => ⟨⟨_, (mem_ball_iff _ hρ).2 ⟨mapsTo_comap_actP _ _ m.1, fun j => ?_⟩, comap_inv Λ u x⟩, Set.mem_iInter.2 m.2⟩, ?_⟩
  · rw [← legAt_coord]; exact (((mem_ball_iff _ (outer_mem Λ _)).1 (m.2 j).1).2 0).trans (le j)
  · rintro ⟨⟨y, hy, rfl⟩, m⟩
    exact ⟨mapsTo_comap_actP _ _ (Set.mem_biUnion hρ hy), Set.mem_iInter.1 m⟩

theorem openIn_box (h : ∀ j, OpenIn (thin Λ (σ j) (I j)) (spec _)) : OpenIn (box Λ σ u I) (spec _) := by
  choose O o e using h
  refine ⟨_, isOpen_iInter_of_finite fun j => (o j).preimage (Pt.continuous_comap (legOver Λ u j)), Set.ext fun x => and_congr_right fun m => ?_⟩
  simp [e, mapsTo_legOver Λ u _ m]

theorem mapsTo_monomialPullback_box {v : J → Kˣ} (hv : AreUnits v) : Set.MapsTo (Pt.comap (monomialPullback Λ v 1)) (box Λ σ u I) (box Λ σ u I) := fun x m =>
  ⟨mapsTo_comap_actP _ _ m.1, fun j => by rw [Pt.comap_comap, monomialPullback_comp_legOver]; exact comap_dilationPullback_mem_thin (m.2 j) (hv j)⟩

theorem areUnits_inv {v : J → Kˣ} (hv : AreUnits v) : AreUnits v⁻¹ := fun j => by
  rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hv, inv_one]
end

variable {N : ℕ} {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ}

theorem beta_eq (σ u o t) : AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t =
    AlexanderSpanierDeRhamCochain.prod fun j => AlexanderSpanierDeRhamCochain.map (legOver Λ u j) (AlexanderSpanierDeRhamCochain.gamma Λ (σ j) (unitFn (ε j.1 * ϑ)) (t ^ (o j + 1))) := by
  simp only [AlexanderSpanierDeRhamCochain.beta, AlexanderSpanierDeRhamCochain.loops, map_coProd, AlexanderSpanierDeRhamCochain.map_map, legOver]

theorem tendsto_radius (n : ℕ) : Tendsto (fun t : ℝ => t ^ (n + 1)) (𝓝[>] 0) (𝓝 0) :=
  ((continuous_pow _).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds

variable (hε : ∀ k, IsLocallyConstant (ε k)) (hϑ : IsLocallyConstant ϑ) (σ : LegIndex F N → Emb p K) (u : LegIndex F N → Kˣ) (o : LegIndex F N ↪ ℕ)
include hε hϑ

theorem isLoop_all : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, IsLoop Λ (σ j) (ε j.1 * ϑ) (t ^ (o j + 1)) (AlexanderSpanierDeRhamCochain.gamma Λ (σ j) (unitFn (ε j.1 * ϑ)) (t ^ (o j + 1))) :=
  eventually_all.2 fun j => (tendsto_radius (o j)).eventually (isLoop Λ (σ j) (ϑ := ε j.1 * ϑ) ((hε _).mul hϑ))

theorem beta_null : ∀ᶠ t in 𝓝[>] (0 : ℝ), deRhamComplex.NullOn (spec _ \ box Λ σ u fun j => {t ^ (o j + 1)}) (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) := by
  filter_upwards [isLoop_all Λ hε hϑ σ o] with t L x m
  obtain ⟨j, n⟩ := not_forall.1 (not_and.1 m.2 m.1)
  rw [beta_eq]
  exact prod_null j (AlexanderSpanierDeRhamCochain.null_map ((L j).null _ ⟨mapsTo_legOver Λ u j m.1, n⟩))

theorem beta_eigen : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v, AreUnits v → deRhamComplex.NullOn (spec _)
    ((∏ j, ((ε j.1 * ϑ) (v j) : ℂ_[p])) • AlexanderSpanierDeRhamCochain.map (monomialPullback Λ v 1) (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) - AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) := by
  filter_upwards [isLoop_all Λ hε hϑ σ o] with t L v hv x m
  rw [beta_eq, map_coProd]
  refine prod_congr fun j => ?_
  rw [AlexanderSpanierDeRhamCochain.map_map, monomialPullback_comp_legOver, ← AlexanderSpanierDeRhamCochain.map_map, ← map_smul, ← map_sub]
  exact AlexanderSpanierDeRhamCochain.null_map ((L j).eigen _ (hv j) _ (mapsTo_legOver Λ u j m))

theorem isLegSheet : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsEigenclassSheet (box Λ σ u fun j => .Ioo (t ^ (o j + 1) / 2) (2 * t ^ (o j + 1)))
    (box Λ σ u fun j => .Icc (t ^ (o j + 1) / 2) (2 * t ^ (o j + 1))) ε ϑ (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) := by
  have T : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_radius 0).const_mul 2
  filter_upwards [isLoop_all Λ hε hϑ σ o, beta_null Λ hε hϑ σ u o, beta_eigen Λ hε hϑ σ u o, T.eventually (thin_sep Λ),
    T.eventually (eventually_all.2 (openIn_thin Λ)), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t L null eig sep op ⟨t0, t1⟩
  have le (n : ℕ) : 2 * t ^ (n + 1) ≤ 2 * t := by linarith [pow_le_of_le_one t0.le (by linarith) n.add_one_ne_zero]
  have far {m n : ℕ} (h : t ^ m / 2 ≤ 2 * t ^ n) : n ≤ m := not_lt.1 fun l => by
    have := pow_le_pow_of_le_one t0.le (by linarith) l
    rw [pow_succ] at this
    nlinarith [pow_pos t0 m]
  set V := box Λ σ u fun j => .Icc (t ^ (o j + 1) / 2) (2 * t ^ (o j + 1))
  set U := box Λ σ u fun j => .Ioo (t ^ (o j + 1) / 2) (2 * t ^ (o j + 1))
  have UV : U ⊆ V := box_mono Λ σ u fun _ => Set.Ioo_subset_Icc_self
  have SU : (box Λ σ u fun j => {t ^ (o j + 1)}) ⊆ U := box_mono Λ σ u fun j => by
    have := pow_pos t0 (o j + 1)
    exact Set.singleton_subset_iff.2 ⟨by linarith, by linarith⟩
  have u0 (j) : ‖(u j : K)‖ ≠ 0 := norm_ne_zero_iff.2 (u j).ne_zero
  have key {x y} (hx : x ∈ V) (hy : y ∈ V) (i j) (a : ℝ) (h : ∀ τ, x (legAt Λ i (lE Λ τ)) = a * y (legAt Λ j (lE Λ τ))) : i = j ∧ a = 1 := by
    have h' (τ) : x.comap (legOver Λ u i) (lE Λ τ) = a * ‖(u j : K)‖ / ‖(u i : K)‖ * y.comap (legOver Λ u j) (lE Λ τ) := by
      rw [div_mul_eq_mul_div, mul_assoc, ← val_legAt, ← h, val_legAt Λ u, mul_div_cancel_left₀ _ (u0 i)]
    have ⟨b, c⟩ := (hx.2 i).2.2
    have ⟨b', c'⟩ := (hy.2 j).2.2
    obtain ⟨s, e⟩ := sep _ _ _ (thin_of (hx.2 i) (c.trans (le _))) _ (thin_of (hy.2 j) (c'.trans (le _))) _ h'
    rw [h', e, one_mul, s] at b c
    obtain rfl : i = j := o.injective (Nat.succ_injective ((far (b'.trans c)).antisymm (far (b.trans c'))))
    exact ⟨rfl, by rwa [mul_div_cancel_right₀ _ (u0 i)] at e⟩
  have reg (x) (hx : x ∈ V) (j τ) : x (legAt Λ j (lE Λ τ)) ≠ 0 := by
    rw [val_legAt Λ u]
    refine mul_ne_zero (u0 j) (ne_of_gt ?_)
    rcases eq_or_ne τ (σ j) with rfl | ne
    exacts [lt_of_lt_of_le (by positivity) (hx.2 j).2.2.1, (norm_l_pos ne).trans_eq ((hx.2 j).2.1 τ ne).symm]
  have c : deRhamComplex.Cocycle (spec _) (Fintype.card (LegIndex F N)) (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) := by
    rw [beta_eq]; exact prod_cocycle fun j => (L j).cocycle.map (mapsTo_legOver Λ u j)
  refine ⟨hϑ, openIn_box Λ σ u fun j => op _ _ (fun _ h => h.2.le.trans (le _)) isOpen_Ioo, UV,
    fun x hx => ⟨⟨hx.1, fun j z => ?_⟩, fun i j ne v z => ?_⟩, isCompact_box Λ σ u fun _ => isClosed_Icc,
    fun v hv => (mapsTo_monomialPullback_box Λ σ u hv).image_subset.antisymm fun x m => ⟨_, mapsTo_monomialPullback_box Λ σ u (areUnits_inv hv) m, comap_inv Λ v x⟩, reg,
    fun v w x m => ⟨fun h => ?_, fun h => h.2 ▸ mapsTo_monomialPullback_box Λ σ u h.1 m⟩,
    ⟨⟨c.deg, fun x m => c.reg x m.1, _, SU, isCompact_box Λ σ u fun _ => isClosed_singleton, fun x m => null x ⟨m.1.1, m.2⟩⟩, fun x m => c.closed x m.1⟩,
    fun x m => null x ⟨m.1, fun k => m.2 (SU k)⟩,
    fun v hv => ⟨sub_mem (AlexanderSpanierDeRhamCochain.deg_smul (c.map (mapsTo_comap_actP v 1)).deg _) c.deg, 0, Cx.Closed.zero.toChain, fun x m => ?_⟩⟩
  · exact reg x hx j (σ j) (lE_of_coord hx.1 z _)
  · exact ne (key hx hx i j _ (lE_of_gap hx.1 z)).1
  · have (j : LegIndex F N) := key (UV h) (UV m) j (w j) ‖(v j : K)‖ fun τ => by rw [Pt.comap_apply, monomialPullback_legAt_ell, x.smul, C.Rec.norm_emb]
    exact ⟨fun j => (this j).2, Equiv.ext fun j => (this j).1.symm⟩
  · rw [map_zero, sub_zero]; exact eig v hv x m.1

end SheetPushforward
end ArtinSoluble.L.BerkovichSpaces
