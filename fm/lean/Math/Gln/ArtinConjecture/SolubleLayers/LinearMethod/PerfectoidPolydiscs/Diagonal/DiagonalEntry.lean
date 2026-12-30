import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.OpenMapping
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.TriangularClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.ExtensionAndSorting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets.ThinTubes
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
open C.Rec Loc SheetPushforward
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}

section
variable {J : Type} [Fintype J] (σ : J → Emb p K) (χ : Kˣ →ₜ* ℂ_[p]ˣ)
variable (Λ) in
def tubes (r : ℝ) : Set (Pt p (Hol (LegDisc Λ J))) := {q ∈ spec _ | ∀ i, leg i q ∈ thin Λ (σ i) (.Iic r)}
def rho (q : Pt p (Hol (LegDisc Λ J))) (i : J) : ℝ := leg i q (lE Λ (σ i))
def tf (q : Pt p (Hol (LegDisc Λ J))) : ℂ_[p] := ∏ i, tubeFn Λ (σ i) (unitFn χ) (leg i q)
theorem continuous_rho (i) : Continuous fun q => rho (Λ := Λ) σ q i := (Pt.continuous_val _).comp (continuous_leg i)

theorem isCompact_tubes (r) : IsCompact (tubes Λ σ r) := by
  obtain ⟨ρ, h, hρ⟩ := ((eventually_all.2 fun i => Ioo_mem_nhdsLT (outer_mem Λ (σ i)).2).and (Ioo_mem_nhdsLT one_pos)).exists
  convert (isCompact_ball (LegDisc Λ J) hρ.2).inter_right (isClosed_iInter fun i =>
    (isCompact_thin Λ (σ i) (isClosed_Iic (a := r))).isClosed.preimage (continuous_leg i))
  ext q
  rw [Set.mem_inter_iff, mem_ball_iff _ hρ, Set.mem_iInter]
  exact ⟨fun k => ⟨⟨k.1, fun i => by simpa [leg] using (BerkovichPoints.coord_le (k.2 i).1 0).trans (h i).1.le⟩, k.2⟩, fun k => ⟨k.1.1, k.2⟩⟩

variable {σ} {r r' : ℝ} {q : Pt p (Hol (LegDisc Λ J))} {u : J → Kˣ} {w : Equiv.Perm J}
theorem rho_le (h : q ∈ tubes Λ σ r) (i) : rho σ q i ≤ r := (h.2 i).2.2
theorem tubes_of (h : q ∈ tubes Λ σ r) (le : ∀ i, rho σ q i ≤ r') : q ∈ tubes Λ σ r' := ⟨h.1, fun i => thin_of (h.2 i) (le i)⟩
theorem tubes_mono (le : r ≤ r') : tubes Λ σ r ⊆ tubes Λ σ r' := fun _ h => tubes_of h fun i => (rho_le h i).trans le
theorem tubes_ne (h : q ∈ tubes Λ σ r) (i) : ∃ τ, leg i q (lE Λ τ) ≠ 0 :=
  (exists_other F (σ i)).imp fun τ ne => ((h.2 i).2.1 τ ne).trans_ne (norm_l_pos ne).ne'
theorem tubes_act (h : q ∈ tubes Λ σ r) (hu : AreUnits u) (hw : ∀ i, σ (w i) = σ i) : q.comap (monomialPullback Λ u w) ∈ tubes Λ σ r :=
  ⟨mapsTo_comap_actP _ _ h.1, fun i => by rw [leg_act, ← hw i]; exact comap_dilationPullback_mem_thin (h.2 _) (hu i)⟩
theorem rho_act (hu : AreUnits u) (hw : ∀ i, σ (w i) = σ i) : rho σ (q.comap (monomialPullback Λ u w)) = rho σ q ∘ w := by
  ext i; simp only [rho, leg_act, Pt.comap_apply, val_dilationPullback_ell, hu i, one_mul, Function.comp, hw]

variable (Λ σ) {χ} in
theorem tf_comap_actP (hχ : IsLocallyConstant χ) : ∀ᶠ r in 𝓝[>] 0, ∀ q ∈ tubes Λ σ r, (∀ᶠ q' in 𝓝 q, tf σ χ q' = tf σ χ q) ∧
    ∀ u (w : Equiv.Perm J), AreUnits u → (∀ i, σ (w i) = σ i) → tf σ χ (q.comap (monomialPullback Λ u w)) = (χ (∏ i, u i) : ℂ_[p])⁻¹ * tf σ χ q := by
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 fun i => tubeFn_in Λ (σ i) hχ)] with r hr q hq
  choose v hv using fun i => hr i _ (hq.2 i)
  have : ∀ᶠ q' in 𝓝 q, tf σ χ q' = ∏ i, (χ (v i) : ℂ_[p])⁻¹ := by
    have h := fun i => hv i 1 (by simp)
    simp only [Units.val_one, actE_one, Pt.comap_id, one_mul] at h
    exact (eventually_all.2 fun i => ((continuous_leg i).tendsto q).eventually (h i)).mono fun _ h => Finset.prod_congr rfl fun i _ => h i
  rw [this.self_of_nhds]
  refine ⟨this, fun u w hu hw => ?_⟩
  rw [← Equiv.prod_comp w fun i => (χ (v i) : ℂ_[p])⁻¹, map_prod, Units.coe_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [leg_act, ← hw i, (hv _ _ (hu i)).self_of_nhds, map_mul, Units.val_mul, mul_inv]
end

variable {σ : Fin F.a → Emb p K} {χ : Kˣ →ₜ* ℂ_[p]ˣ} {r : ℝ} {u : Fin F.a → Kˣ} {o : Fin F.a → ℕ}
variable (Λ σ) in
def base : Fin F.a → 𝔈.X := Λ.prod fun i => Λ.t (σ i)
variable (Λ σ u) in
def core : Pt p (Hol (LegDisc Λ (Fin F.a))) := cpt _ fun i => (u i : K) • Λ.t (σ i)
theorem mu_core : mu (core Λ σ u) = orb F (base Λ σ) (∏ i, u i : Kˣ) := by rw [core, mu_cpt, prod_smul, Units.coe_prod]; rfl
theorem core_mem (hu : AreUnits u) : core Λ σ u ∈ tubes Λ σ 0 :=
  ⟨cpt_mem _ _, fun i => by rw [core, leg_cpt]; exact cpt_thin (hu i) Set.self_mem_Iic⟩
theorem exists_prod {v : Kˣ} (h : ‖(v : K)‖ = 1) : ∃ u : Fin F.a → Kˣ, AreUnits u ∧ ∏ i, u i = v :=
  ⟨Pi.mulSingle 0 v, fun i => by rw [Pi.mulSingle_apply]; split_ifs; exacts [h, norm_one], by simp⟩
theorem norm_units (hu : AreUnits u) : ‖((∏ i, u i : Kˣ) : K)‖ = 1 := by
  rw [Units.coe_prod, norm_prod]; exact Finset.prod_eq_one fun i _ => hu i

theorem exists_core {q} (h : q ∈ tubes Λ σ 0) : ∃ u, AreUnits u ∧ core Λ σ u = q := by
  choose k hk using fun i => exists_cpt (thin_spec (h.2 i)) ((rho_le h i).antisymm (Pt.nonneg _ _))
  have n (i) : ‖k i‖ = 1 := unit_of_cpt ((hk i).symm ▸ h.2 i)
  refine ⟨fun i => (isUnit_of (n i)).unit, n, ?_⟩
  obtain ⟨Ω, φ, rfl⟩ := q.exists_geo
  let ψ := (Algebra.ofId ℂ_[p] Ω).comp (Hol.ev (LegDisc Λ _) fun i => k i • Λ.t (σ i))
  have e : cpt _ (fun i => k i • Λ.t (σ i)) = Pt.of ψ := by ext; simp [ψ, cpt]
  refine e.trans (congrArg _ (BerkovichPoints.hom_ext h.1 (e ▸ cpt_mem _ _) fun i a => ?_).symm)
  simpa [leg, cpt, sub_eq_zero, ψ] using! (DFunLike.congr_fun (hk i) (Hol.coord _ 0 a - algebraMap ℂ_[p] _ (Λ.B1.D.T (k i • Λ.t (σ i)) 0 a))).symm

variable (Λ σ o) in
structure IsRad (s : Fin F.a → Pt p (Hol (EntryDisc F)) → ℝ) : Prop where
  cont : ∀ i, Continuous (s i)
  eq : ∀ᶠ r in 𝓝[>] 0, ∀ q ∈ tubes Λ σ r, ∀ i, s i (mu q) = sort σ o (rho σ q) i

variable (Λ σ o χ) in
structure IsBlock (g : Pt p (Hol (EntryDisc F)) → ℂ_[p]) (s : Fin F.a → Pt p (Hol (EntryDisc F)) → ℝ) : Prop extends IsRad Λ σ o s where
  bump : Bump (base Λ σ) χ g s
  val : ∀ᶠ r in 𝓝[>] 0, ∀ q ∈ tubes Λ σ r, ∀ᶠ x in 𝓝 (mu q), g x = tf σ χ q
  lift : ∀ x ∈ spec _, x ∈ tsupport g → ∃ r, ∃ q ∈ tubes Λ σ r, mu q = x ∧ rho σ q = (s · x) ∧ Sorted σ o (s · x)

variable (Λ) in
theorem exists_isRad_inj (ho : o.Injective) (hσ : σ.Injective) :
    ∃ c : Fin F.a → ℝ, (∀ i, 0 < c i) ∧ IsRad Λ σ o fun i x => x (lA F (σ i)) / c i := by
  have pos (i) : 0 < ‖Λ.c (σ i)‖ * ∏ j ∈ {i}ᶜ, ‖Λ.l (σ i) (Λ.t (σ j))‖ :=
    mul_pos (norm_pos_iff.2 (Λ.c_ne _)) (Finset.prod_pos fun j hj => norm_l_pos (hσ.ne (by simpa [eq_comm] using hj)))
  refine ⟨_, pos, fun _ => by fun_prop, .of_forall fun r q hq i => ?_⟩
  rw [Sorted.eq ho fun i j e _ => hσ e ▸ le_rfl, div_eq_iff (pos i).ne', mu_l, Fintype.prod_eq_mul_prod_compl i, mul_left_comm,
    Finset.prod_congr rfl fun j hj => (hq.2 j).2.1 (σ i) (hσ.ne (by simpa [eq_comm] using hj))]
  rfl

include 𝔅
theorem orb_nhds (hr : 0 < r) {v : Kˣ} (hv : ‖(v : K)‖ = 1) : ∀ᶠ x in 𝓝 (orb F (base Λ σ) v), x ∈ spec _ → x ∈ mu '' tubes Λ σ r := by
  obtain ⟨u, hu, rfl⟩ := exists_prod (F := F) hv
  have m := core_mem (Λ := Λ) (σ := σ) hu
  rw [← mu_core]
  refine mu_open 𝔅 m.1 (tubes_ne m) ?_
  filter_upwards [eventually_all.2 fun i => ((continuous_leg i).tendsto' (core Λ σ u) _ (leg_cpt _ _)).eventually (thin_nhds (hu i)),
    eventually_all.2 fun i => ((continuous_rho σ i).tendsto _).eventually_le_const ((rho_le m i).trans_lt hr)] with q a b hq
  exact ⟨hq, fun i => thin_of (a i (mapsTo_legAt i hq)) (b i)⟩

variable (σ) in
theorem tubes_fibre : ∀ᶠ r in 𝓝[>] 0, ∀ q ∈ tubes Λ σ r, ∀ q' ∈ tubes Λ σ r, mu q = mu q' →
    ∃ u w, ∏ i, u i = 1 ∧ q.comap (monomialPullback Λ u w) = q' ∧ (∀ i, σ (w i) = σ i) ∧ AreUnits u := by
  filter_upwards [nhdsWithin_le_nhds (thin_sep Λ)] with r hr q h q' h' e
  obtain ⟨u, w, hu, rfl⟩ := mu_fibre 𝔅 h'.1 (tubes_ne h') h.1 e
  have := fun i => hr _ _ _ (h'.2 i) _ (h.2 (w i)) ‖(u i : K)‖ fun τ => by rw [leg_act, Pt.comap_apply, val_dilationPullback_ell]
  exact ⟨u, w, hu, rfl, fun i => (this i).1.symm, fun i => (this i).2⟩

variable (σ) in
theorem exists_isRad (ho : o.Injective) : ∃ s, IsRad Λ σ o s := by
  have : Nonempty (Pt p (Hol (LegDisc Λ (Fin F.a)))) := ⟨cpt _ 0⟩
  obtain ⟨r, hr, pos⟩ := ((tubes_fibre 𝔅 σ).and self_mem_nhdsWithin).exists
  choose s c e using fun i => exists_descend_real (isCompact_tubes σ r) continuous_mu
    ((continuous_sort (σ := σ) ho i).comp (continuous_pi (continuous_rho (Λ := Λ) σ))) fun q h q' h' e => by
      obtain ⟨u, w, -, rfl, hw, hu⟩ := hr q h q' h' e
      show _ = sort σ o (rho σ _) i
      rw [rho_act hu hw, sort_comp ho hw]; rfl
  exact ⟨s, c, by filter_upwards [Ioc_mem_nhdsGT pos] with r' h q hq i using e i q (tubes_mono h.2 hq)⟩

theorem IsRad.exists_isBlock {s} (hs : IsRad Λ σ o s) (hχ : IsLocallyConstant χ) : ∃ g, IsBlock Λ σ χ o g s := by
  have : Nonempty (Pt p (Hol (LegDisc Λ (Fin F.a)))) := ⟨cpt _ 0⟩
  obtain ⟨r, fib, act, rad, pos⟩ := ((tubes_fibre 𝔅 σ).and ((tf_comap_actP Λ σ hχ).and (hs.eq.and self_mem_nhdsWithin))).exists
  have cT := isCompact_tubes (Λ := Λ) σ
  have cW := fun r => (cT r).image continuous_mu
  have fin : (Set.range (tf (Λ := Λ) σ χ)).Finite := ((Set.Finite.pi fun i => (isTube Λ (σ i) hχ).finite).image (∏ k, · k)).subset <| by
    rintro _ ⟨q, rfl⟩; exact ⟨fun i => tubeFn Λ (σ i) (unitFn χ) (leg i q), by simp, rfl⟩
  obtain ⟨g₀, r₀, c₀, e₀⟩ := exists_descend (cT r) continuous_mu (h := tf σ χ)
    (fun q hq => (Filter.EventuallyEq.continuousAt (act q hq).1).continuousWithinAt) fun q h q' h' e => by
      obtain ⟨u, w, e1, rfl, hw, hu⟩ := fib q h q' h' e
      rw [(act q h).2 u w hu hw, e1]; simp
  obtain ⟨g, r₁, e₁⟩ := exists_extend (cW r).isLindelof g₀ fun x hx => by
    filter_upwards [c₀ x hx ((fin.diff (t := {g₀ x})).isClosed.compl_mem_nhds (by simp))] with y hy
    exact not_not.1 fun n => hy ⟨r₀ ⟨y, rfl⟩, n⟩
  obtain ⟨O, hO, le, cl⟩ := (cW 0).exists_isOpen_closure_subset (U := {x | x ∈ spec _ → x ∈ mu '' tubes Λ σ r}) (mem_nhdsSet_iff_forall.2 <| by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, hu, rfl⟩ := exists_core hq
    rw [mu_core]; exact orb_nhds 𝔅 pos (norm_units hu))
  have val (q) (hq : q ∈ tubes Λ σ r) (m : mu q ∈ O) : ∀ᶠ x in 𝓝 (mu q), O.indicator g x = tf σ χ q := by
    filter_upwards [hO.mem_nhds m, e₁ _ ⟨q, hq, rfl⟩] with x a b
    rw [Set.indicator_of_mem a, b, e₀ q hq]
  have lift : ∀ x ∈ mu '' tubes Λ σ r, ∃ q ∈ tubes Λ σ r, mu q = x ∧ rho σ q = (s · x) ∧ Sorted σ o (s · x) := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨w, hw, e⟩ := sort_eq σ o (rho σ q)
    have hu : AreUnits (1 : Fin F.a → Kˣ) := fun _ => norm_one
    simp only [rad q hq]
    exact ⟨_, tubes_act hq hu hw, mu_act (by simp) w, (rho_act hu hw).trans e.symm, sorted_sort _ _ _⟩
  have sub : tsupport (O.indicator g) ⊆ _ := (closure_mono Set.support_indicator_subset).trans cl
  refine ⟨O.indicator g, hs, ⟨?_, (fin.insert 0).subset ?_, hs.cont, fun v hv => ?_, fun v hv => ?_, fun {Q} h => ?_⟩, ?_,
    fun x hx m => ⟨r, lift x (sub m hx)⟩⟩
  · obtain ⟨ρ, hρ, h⟩ := BerkovichPoints.exists_radius (cW 0) (Set.image_subset_iff.2 fun q hq => mu_spec hq.1)
    refine ⟨ρ, hρ.2, fun v hv => h _ ?_⟩
    obtain ⟨u, hu, rfl⟩ := exists_prod (F := F) hv
    exact ⟨_, core_mem hu, mu_core⟩
  · rintro _ ⟨x, rfl⟩
    exact (Set.indicator_eq_zero_or_self O g x).imp id fun e => r₀ (r₁ ⟨x, e.symm⟩)
  · obtain ⟨u, hu, rfl⟩ := exists_prod (F := F) hv
    rw [← mu_core]
    refine (val _ (tubes_mono pos.le (core_mem hu)) (le ⟨_, core_mem hu, rfl⟩)).mono fun x e => e.trans ?_
    rw [map_prod, Units.coe_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [core, leg_cpt, (tubeFn_near Λ _ hχ _).self_of_nhds, ext0, Units.val_injective.extend_apply, unitFn, if_pos (hu i)]
  · filter_upwards [orb_nhds 𝔅 pos hv] with x h hx n τ
    obtain ⟨q, hq, rfl, e, -⟩ := lift x (h hx)
    rw [mu_l]
    refine (mul_pos (norm_pos_iff.2 (Λ.c_ne _)) (Finset.prod_pos fun i _ => ?_)).ne'
    rcases eq_or_ne τ (σ i) with rfl | ne
    exacts [(n i).trans_eq (congrFun e i).symm, (norm_l_pos ne).trans_eq ((hq.2 i).2.1 τ ne).symm]
  · refine (shrink (cW r) hs.cont (P := Q) fun x hx z => ?_).mono fun _ h x hx m => h x (sub m hx)
    obtain ⟨q, hq, rfl, e, -⟩ := lift x hx
    obtain ⟨u, hu, rfl⟩ := exists_core (tubes_of hq (e ▸ z))
    rw [mu_core]; exact h _ (norm_units hu)
  · filter_upwards [Ioc_mem_nhdsGT pos, shrink (cT r) (continuous_rho σ) (P := (mu · ∈ O)) fun q hq z =>
      (hO.preimage continuous_mu).mem_nhds (le ⟨q, tubes_of hq z, rfl⟩)] with r' a b q hq
    exact val q (tubes_mono a.2 hq) (b q (tubes_mono a.2 hq) (rho_le hq))
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
