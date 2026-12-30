import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.StandardPiece
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.DiagonalEntry
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
open C.Rec Loc SheetPushforward Wall
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}

section
variable {R S ι : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] [Fintype ι]
theorem map_coprod (f : R →ₐ[ℂ_[p]] S) (φ : ι → AlexanderSpanierDeRhamCochain p R) : AlexanderSpanierDeRhamCochain.map f (AlexanderSpanierDeRhamCochain.prod φ) = AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.map f (φ i) := by
  rw [AlexanderSpanierDeRhamCochain.prod, map_list_prod, List.map_map]; rfl

theorem exact_of_radii {Z C : Set (Pt p R)} {f f' : ι → Pt p R → ℝ} {r : ι → ℝ} {κ φ ψ : AlexanderSpanierDeRhamCochain p R} {l : ℤ}
    (hf : ∀ j, Continuous (f j)) (hf' : ∀ j, Continuous (f' j)) (hC : C ⊆ Z) (hκ : deRhamComplex.Closed C l κ) (d : φ - ψ ∈ deRhamComplex.deg (Fintype.card ι + l))
    (n : ∀ x ∈ Z, germ x φ ≠ 0 → x ∈ C) (n' : ∀ x ∈ Z, germ x ψ ≠ 0 → x ∈ C)
    (e : ∀ x ∈ C, germ x φ = germ x (walls f r * κ)) (e' : ∀ x ∈ C, germ x ψ = germ x (walls f' r * κ))
    (h : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, y ∈ Z → (∀ j, f' j y = f j y) ∧ ((∀ j, f j y = r j) → y ∈ C)) : deRhamComplex.Exact Z (Fintype.card ι + l) (φ - ψ) := by
  obtain ⟨O, hO, le, h⟩ := eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 h)
  have z (x) (hx : x ∈ Z) (m : x ∉ C) : germ x (φ - ψ) = 0 := by rw [map_sub, not_imp_comm.1 (n x hx) m, not_imp_comm.1 (n' x hx) m, sub_self]
  have E := walls_move (r := r) (r' := r) (Set.subset_inter hC le) hκ hf hf' fun x hx k => (h x hx.2 hx.1).2 fun j => by
    have := k j
    rw [(h x hx.2 hx.1).1, or_self, or_self] at this
    exact this.2.antisymm this.1
  refine isSoft_deRham.exact_extend ⟨O, hO, rfl⟩ ?_ fun x hx => germ_eq_zero.1 (z x hx.1 fun m => hx.2 ⟨hx.1, le m⟩)
  have := (exact_of_germ (Z := Z ∩ O) d E.deg fun x hx => by
    by_cases m : x ∈ C
    · rw [map_sub, map_sub, e x m, e' x m]
    · obtain ⟨j, hj⟩ := not_forall.1 (mt (h x hx.2 hx.1).2 m)
      rw [z x hx.1 m, map_sub, map_mul, map_mul, walls_zero hf j hj, walls_zero hf' j ((h x hx.2 hx.1).1 j ▸ hj), sub_self]).add E
  rwa [sub_add_cancel] at this
end

variable {ε χ : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} {σ : LegIndex F N → Emb p K} {o : LegIndex F N ↪ ℕ}
  {g : Fin N → Pt p (Hol (EntryDisc F)) → ℂ_[p]} {s : Fin N → Fin F.a → Pt p (Hol (EntryDisc F)) → ℝ}
variable (Λ σ) in
def circles (r : LegIndex F N → ℝ) : Set (Pt p (Hol (LegDisc Λ (LegIndex F N)))) := {y ∈ spec _ | ∀ j, leg j y ∈ thin Λ (σ j) {r j}}

theorem supp_legs (H : ∀ k, IsBlock Λ (fun i => σ (k, i)) (χ k) (fun i => o (k, i)) (g k) (s k)) {r x} (hx : x ∈ spec _)
    (n : germ x (walls (diagonalRadius s) r * amp g) ≠ 0) : HasLegs 𝔅 (circles Λ σ r) x := by
  rw [map_mul] at n
  choose b q hq e ρ _ using fun k => (H k).lift _ (mapsTo_entry k k hx) (dia_mem_tsupport_of_germ_ne_zero (right_ne_zero_of_mul n) k)
  refine hasLegs 𝔅 (fun k => (hq k).1) (fun k => tubes_ne (hq k)) e fun y hy l => ⟨hy, fun j => l j ▸ thin_of ((hq j.1).2 j.2) ?_⟩
  exact (congrFun (ρ j.1) j.2).trans (not_imp_comm.1 (walls_zero (continuous_diagonalRadius fun k => (H k).bump) j) (left_ne_zero_of_mul n))

theorem on_std (hχ : ∀ k, IsLocallyConstant (χ k)) (H : ∀ k, IsBlock Λ (fun i => σ (k, i)) (χ k) (fun i => o (k, i)) (g k) (s k)) :
    ∀ᶠ b in 𝓝[>] 0, ∀ k, ∀ z ∈ spec _, z.comap (prP Λ N) ∈ tubes Λ σ b → ∀ t, AreUnits t → 𝔅.IsStd t z →
      (∀ i, s k i (diagonalEntry₂ k (z.comap (prY Λ N))) = sort (fun i => σ (k, i)) (fun i => o (k, i)) (fun i => rho σ (z.comap (prP Λ N)) (k, i)) i) ∧
      ∀ᶠ z' in 𝓝 z, g k (diagonalEntry₂ k (z'.comap (prY Λ N))) = (χ k (t k) : ℂ_[p])⁻¹ * ∏ i, tubeFn Λ (σ (k, i)) (unitFn (χ k)) (leg (k, i) (z.comap (prP Λ N))) := by
  refine eventually_all.2 fun k => ?_
  filter_upwards [(H k).eq, (H k).val, tf_comap_actP Λ (fun i => σ (k, i)) (hχ k)] with b h1 h2 h3 z hz m t ht st
  obtain ⟨u, hu, e⟩ := exists_prod (F := F) (ht k)
  have m₀ : blk k (z.comap (prP Λ N)) ∈ tubes Λ (fun i => σ (k, i)) b := ⟨blk_spec k m.1, fun i => by rw [leg_blk]; exact m.2 _⟩
  have m₁ := tubes_act (w := 1) m₀ hu fun _ => rfl
  specialize h1 _ m₁; specialize h2 _ m₁
  rw [entry_std hz st e] at h1 h2
  rw [(h3 _ m₀).2 u 1 hu fun _ => rfl, e] at h2
  rw [rho_act (w := 1) hu fun _ => rfl] at h1
  simp only [tf, Function.comp_def, rho, leg_blk, Equiv.Perm.one_apply] at h1 h2
  exact ⟨h1, (((Pt.continuous_comap _).comp (Pt.continuous_comap _)).tendsto z).eventually h2⟩

set_option maxHeartbeats 800000 in
theorem on_sheet (hχ : ∀ k, IsLocallyConstant (ε k * ϑ)) (H : ∀ k, IsBlock Λ (fun i => σ (k, i)) (ε k * ϑ) (fun i => o (k, i)) (g k) (s k)) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ r : LegIndex F N → ℝ, (∀ j, r j ∈ Set.Ioo 0 b) → (∀ i j, o j < o i → r i < r j) →
    let β := AlexanderSpanierDeRhamCochain.prod fun j => AlexanderSpanierDeRhamCochain.map (legAt Λ j) (AlexanderSpanierDeRhamCochain.gamma Λ (σ j) (unitFn (ε j.1 * ϑ)) (r j))
    ∀ U V, IsEigenclassSheet U V ε ϑ β → circles Λ σ r ⊆ U → ∀ f, 𝔅.IsStdFn V (torusFn ε) f →
    let e := AlexanderSpanierDeRhamCochain.step f * AlexanderSpanierDeRhamCochain.map (prY Λ N) (AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N)
    deRhamComplex.Closed (𝔅.TriangularPart V) (dimSubLegCount F N) e → ∀ c : ℂ_[p]ˣ, ClosedIn (𝔅.X (ϑ ⁻¹' {c}) U) (𝔅.X .univ U) →
    deRhamComplex.Exact (above (prY Λ N) (𝔅.X (ϑ ⁻¹' {c}) U) (Tri F N)) (dimY F N)
      (AlexanderSpanierDeRhamCochain.map (prP Λ N) β * e - (c : ℂ_[p]) • AlexanderSpanierDeRhamCochain.map (prY Λ N) (walls (diagonalRadius s) r * amp g)) := by
  obtain ⟨B, hB⟩ := exists_hasCls fun k => (H k).bump
  filter_upwards [hB, on_std 𝔅 hχ H, nhdsWithin_le_nhds (eventually_all.2 fun j => tubeFn_in Λ (σ j) (hχ j.1)),
    nhdsWithin_le_nhds (eventually_all.2 fun j => tubeFn_out Λ (σ j) (hχ j.1)),
    nhdsWithin_le_nhds (eventually_all.2 fun j => openIn_thin Λ (σ j))] with b hB std tin tout op
  intro r hr lt β U V hU le f hf e he c ⟨W, hW, eW⟩
  set Z := above (prY Λ N) (𝔅.X (ϑ ⁻¹' {c}) U) (Tri F N)
  have cl (j) : Continuous fun z : Pt p _ => leg j (z.comap (prP Λ N)) := by fun_prop
  have cρ (j) : Continuous fun z : Pt p _ => rho σ (z.comap (prP Λ N)) j := (Pt.continuous_val _).comp (cl j)
  have sub : Z ⊆ 𝔅.TriangularPart V := fun z ⟨⟨a, ν, _, d⟩, t⟩ => ⟨⟨⟨a.1, hU.le a.2⟩, ν, trivial, d⟩, t⟩
  have fc {z} (hz : z ∈ Z) : ∀ᶠ z' in 𝓝 z, f z' = f z := (hf.2 z (sub hz)).self_of_nhds ▸ hf.2 z (sub hz)
  have ft {z t} (hz : z ∈ Z) (st : 𝔅.IsStd t z) : f z = torusFn ε t := by
    rw [(hf.2 z (sub hz)).self_of_nhds]; simp only [(param_std (hU.le.trans hU.apart) hz st).2, finsum_cond_eq_left]
  have tu (t) : torusFn ε t ≠ 0 ↔ AreUnits t := Finset.prod_ne_zero_iff.trans
    ⟨fun h k => not_not.1 fun n => h k (Finset.mem_univ k) (if_neg n), fun h k _ => by rw [unitFn, if_pos (h k)]; simp⟩
  have fn {z} (hz : z ∈ Z) (n : f z ≠ 0) : ∃ t, AreUnits t ∧ 𝔅.IsStd t z := by
    obtain ⟨t, a, b⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := {t | 𝔅.IsStd t z}) ((hf.2 z (sub hz)).self_of_nhds ▸ n)
    exact ⟨t, (tu t).1 b, a⟩
  let T (j : LegIndex F N) (z : Pt p (Hol (MatrixLegDisc Λ N))) := tubeFn Λ (σ j) (unitFn (ε j.1 * ϑ)) (leg j (z.comap (prP Λ N)))
  let C := {z ∈ Z | f z ≠ 0 ∧ ∀ j, leg j (z.comap (prP Λ N)) ∈ thin Λ (σ j) {r j}}
  have low {z} (hz : z ∈ C) (j) : leg j (z.comap (prP Λ N)) ∈ thin Λ (σ j) (.Iio b) := thin_mono (Set.singleton_subset_iff.2 (Set.mem_Iio.2 (hr j).2)) (hz.2.2 j)
  have Tc {z} (hz : z ∈ C) (j) : ∀ᶠ z' in 𝓝 z, T j z' = T j z := by
    obtain ⟨v, h⟩ := tin j _ (thin_mono Set.Iio_subset_Iic_self (low hz j))
    specialize h 1 norm_one
    rw [Units.val_one, actE_one, Pt.comap_id] at h
    exact (((cl j).tendsto z).eventually h).mono fun _ e => e.trans h.self_of_nhds.symm
  have Tp {z} (hz : z ∈ C) : ∀ᶠ z' in 𝓝 z, ∏ j, T j z' = ∏ j, T j z := (eventually_all.2 (Tc hz)).mono fun _ h => Finset.prod_congr rfl fun j _ => h j
  have eβ : AlexanderSpanierDeRhamCochain.map (prP Λ N) β = AlexanderSpanierDeRhamCochain.prod fun j => AlexanderSpanierDeRhamCochain.step (T j) * AlexanderSpanierDeRhamCochain.radialCocycle (r j) (prP Λ N (legAt Λ j (lE Λ (σ j)))) := by
    simp only [β, map_coprod, gamma_eq, map_mul, AlexanderSpanierDeRhamCochain.map_step, AlexanderSpanierDeRhamCochain.map_radialCocycle]; rfl
  rw [← dim_add]
  refine exact_of_radii (C := C) (r := r) (κ := AlexanderSpanierDeRhamCochain.step (fun z => ∏ j, T j z) * e) (f' := fun j z => diagonalRadius s j (z.comap (prY Λ N))) cρ
    (fun j => (continuous_diagonalRadius (fun k => (H k).bump) j).comp (Pt.continuous_comap _)) (Set.sep_subset _ _) ?_ ?_
    (fun z hz n => ?_) (fun z hz n => ?_) (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_
  · rw [← zero_add (dimSubLegCount F N)]
    refine (step_cocycle (((Set.Finite.pi fun j => (isTube Λ (σ j) (hχ j.1)).finite).image (∏ k, · k)).subset ?_) fun z hz => ⟨_, Tp hz⟩).mul_closed
      (he.restrict ⟨_, hW.inter ((isClosed_tsupport f).inter (isClosed_iInter fun j =>
        (isCompact_thin Λ (σ j) (isClosed_singleton (x := r j))).isClosed.preimage (cl j))), Set.ext fun z => ⟨fun h => ?_, fun ⟨h, w, n, m⟩ => ?_⟩⟩)
    · rintro _ ⟨z, rfl⟩; exact ⟨(T · z), fun j _ => ⟨_, rfl⟩, rfl⟩
    · exact ⟨sub h.1, (eW.subset h.1.1).2, subset_tsupport _ h.2.1, Set.mem_iInter.2 h.2.2⟩
    · have hz : z ∈ Z := ⟨eW.superset ⟨⟨⟨h.1.1.1, le ⟨mapsTo_comap_prP h.1.1.1, Set.mem_iInter.1 m⟩⟩, h.1.2⟩, w⟩, h.2⟩
      exact ⟨hz, fun k => notMem_tsupport_iff_eventuallyEq.2 ((fc hz).mono fun _ e => e.trans k) n, Set.mem_iInter.1 m⟩
  · exact sub_mem (AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_map hU.closed.deg) he.deg)
      (smul_deg (AlexanderSpanierDeRhamCochain.deg_map (by rw [dim_add]; exact (hB r fun j => ⟨(hr j).1, (hr j).2.le⟩).1.deg)) _)
  · rw [map_mul, eβ] at n
    refine ⟨hz, fun k => right_ne_zero_of_mul n (by rw [map_mul, germ_const (fc hz), k, zero_smul, zero_mul]), fun j => ?_⟩
    have n := mt (list_zero (j := j) (by simp)) (left_ne_zero_of_mul n)
    rw [map_mul] at n
    have ρ := not_not.1 fun k => right_ne_zero_of_mul n (germ_eq_zero.2 (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne k))
    refine thin_of (I := .univ) (not_not.1 fun k => left_ne_zero_of_mul n ?_) ρ
    rw [germ_const (g := T j) (((cl j).tendsto z).eventually (tout j _ (mapsTo_legAt j (mapsTo_comap_prP hz.1.1.1)) (ρ.trans_le (hr j).2.le) k)), zero_smul]
  · obtain ⟨u, hu, st, y, hy, E⟩ := (supp_legs 𝔅 H (r := r) (mapsTo_comap_prY hz.1.1.1) fun k => n (by
      rw [map_smul, germ_eq_zero.2 (AlexanderSpanierDeRhamCochain.null_map (germ_eq_zero.1 k)), smul_zero])).std le hU hz
    refine ⟨hz, ft hz st ▸ (tu _).2 fun k => ?_, fun j => by rw [← E, leg_act]; exact comap_dilationPullback_mem_thin (hy.2 j) (hu j)⟩
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_eq_one]; exact norm_units fun i => hu (k, i)
  · rw [map_mul, eβ, germ_prod _ _ fun j _ => ⟨_, Tc hz j⟩, mul_assoc, ← map_mul, ← map_mul]; rfl
  · obtain ⟨t, ht, st⟩ := fn hz.1 hz.2.1
    have G := (eventually_all.2 fun k => (std k z hz.1.1.1.1 ⟨mapsTo_comap_prP hz.1.1.1.1, fun j => thin_mono Set.Iio_subset_Iic_self (low hz j)⟩ t ht st).2).mono
      fun _ h => Finset.prod_congr (s₁ := .univ) rfl fun k _ => h k
    have hc : ϑ (∏ k, t k) = c := (param_std (hU.le.trans hU.apart) hz.1 st).1
    simp only [amp, e, map_smul, map_mul, AlexanderSpanierDeRhamCochain.map_step, map_walls, Function.comp_def]
    rw [germ_const G, germ_const (Tp hz), germ_const (fc hz.1)]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]
    congr 1
    rw [← hc, ft hz.1 st, map_prod, Units.coe_prod, Fintype.prod_prod_type, torusFn, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [unitFn, if_pos (ht k), ContinuousMonoidHom.mul_apply, Units.val_mul]
    simp only [T]; field_simp
  · have srt : ∀ᶠ z' in 𝓝 z, ∀ i j, o j < o i → rho σ (z'.comap (prP Λ N)) i < rho σ (z'.comap (prP Λ N)) j := by
      simp only [eventually_all]
      exact fun i j l => ((cρ i).tendsto z).eventually_lt ((cρ j).tendsto z) ((Eq.trans_lt (hz.2.2 i).2.2 (lt i j l)).trans_eq (Eq.symm (hz.2.2 j).2.2))
    choose O hO eO using fun j => op j _ Set.Iio_subset_Iic_self isOpen_Iio
    filter_upwards [fc hz.1, srt, eventually_all.2 fun j => ((hO j).preimage (cl j)).eventually_mem ((eO j).subset (low hz j)).2] with z' f' srt m hz'
    obtain ⟨t, ht, st⟩ := fn hz' (f'.trans_ne hz.2.1)
    have sp := mapsTo_comap_prP hz'.1.1.1
    have m : z'.comap (prP Λ N) ∈ tubes Λ σ b := ⟨sp, fun j => thin_mono Set.Iio_subset_Iic_self ((eO j).superset ⟨mapsTo_legAt j sp, m j⟩)⟩
    exact ⟨fun j => ((std j.1 z' hz'.1.1.1 m t ht st).1 j.2).trans
      (congrFun (Sorted.eq (o.injective.comp (Prod.mk_right_injective _)) fun _ _ _ l => (srt _ _ l).le) j.2),
      fun k => ⟨hz', f'.trans_ne hz.2.1, fun j => thin_of (m.2 j) (k j)⟩⟩
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
