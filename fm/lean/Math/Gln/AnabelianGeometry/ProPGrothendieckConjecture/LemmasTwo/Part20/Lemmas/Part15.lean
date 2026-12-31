import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups MvPowerSeries ProPGrothendieck.IR Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped MvPowerSeries.WithPiTopology
section
variable {Q R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {O : Subgroup Q} {χ : O →* R}
theorem mem_boundingCocycles_of_smul_mem [IsDomain R] {d : R} (d0 : d ≠ 0) {𝓐 : Set (Subgroup Q)} {v : O → R} (hv : v ∈ ContinuousTwistedCocycles χ) (h : d • v ∈ MemberwiseBoundingCocycles χ 𝓐) : v ∈ MemberwiseBoundingCocycles χ 𝓐 :=
  mem_memberwiseBoundingCocycles_iff.2 ⟨hv, fun A m y z hy hz => by
    have := (mem_memberwiseBoundingCocycles_iff.1 h).2 A m y z hy hz
    have e : coboundaryDefect χ (d • v) (y, z) = d * coboundaryDefect χ v (y, z) := by simp only [coboundaryDefect, Pi.smul_apply, smul_eq_mul]; ring
    exact (mul_eq_zero.1 (e ▸ this)).resolve_left d0⟩
theorem mem_boundingCocycles_of_coboundaryDefect_eq_zero {𝓐 : Set (Subgroup Q)} {v : O → R} (hv : v ∈ ContinuousTwistedCocycles χ) (h : ∀ q, coboundaryDefect χ v q = 0) : v ∈ MemberwiseBoundingCocycles χ 𝓐 := mem_memberwiseBoundingCocycles_iff.2 ⟨hv, fun _ _ _ _ _ _ => h _⟩
theorem mem_boundingCocycles_layerVertexGroups {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) {D : Subgroup Q} (DO : D ≤ O) {z : O → R} (hD : z ∈ MemberwiseBoundingCocycles χ {D}) (hV : z ∈ MemberwiseBoundingCocycles χ (OtherVertexGroups G O D)) : z ∈ MemberwiseBoundingCocycles χ (LayerVertexGroups G O) :=
  mem_memberwiseBoundingCocycles_iff.2 ⟨(mem_memberwiseBoundingCocycles_iff.1 hD).1, fun A hA y y' hy hy' => by
    by_cases c : ∀ q ∈ O, A ≠ D.map (MulAut.conj q).toMonoidHom
    · exact (mem_memberwiseBoundingCocycles_iff.1 hV).2 A ⟨hA, c⟩ y y' hy hy'
    · push Not at c
      obtain ⟨q, hq, rfl⟩ := c
      obtain ⟨d1, h1, e1⟩ := hy
      obtain ⟨d2, h2, e2⟩ := hy'
      have a1 : y = ⟨q, hq⟩ * ⟨d1, DO h1⟩ * ⟨q, hq⟩⁻¹ := Subtype.ext e1.symm
      have a2 : y' = ⟨q, hq⟩ * ⟨d2, DO h2⟩ * ⟨q, hq⟩⁻¹ := Subtype.ext e2.symm
      rw [a1, a2, coboundaryDefect_conj (mem_memberwiseBoundingCocycles_iff.1 hD).1, (mem_memberwiseBoundingCocycles_iff.1 hD).2 D rfl _ _ h1 h2, mul_zero]⟩
theorem boundingCocycles_subgroupFamilyImage_congr {E : Type} [Group E] {α : E →* MulAut Q} {e : E} (g : preservesAndLiftsToRing α χ e) {𝓐 𝓐' : Set (Subgroup Q)} (h : MemberwiseBoundingCocycles χ 𝓐 = MemberwiseBoundingCocycles χ 𝓐') : MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) 𝓐) = MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) 𝓐') :=
  (boundingCocycles_subgroupFamilyImage_mono g h.le).antisymm (boundingCocycles_subgroupFamilyImage_mono g h.ge)
end
variable {p : ℕ} [Fact p.Prime]
theorem eval_prod_character_sub_one_ne_zero {Q : Type} [Group Q] {O : Subgroup Q} {h : ℕ} {χ : O →* SurfacePowerSeriesRing p h} (S : Finset O) {l : O →* Multiplicative ℤ_[p]} (n : ∀ y ∈ S, (l y).toAdd ≠ 0) :
    ∀ᶠ m in atTop, ∀ (θ : ℂ_[p]) (ψ : O →* ℂ_[p]) (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]), IsPrimitiveRoot θ (p ^ m) → (∀ y, ψ y = θ ^ (l y).toAdd.appr m) → ev.toMonoidHom.comp χ = ψ → ev (∏ y ∈ S, (χ y - 1)) ≠ 0 := by
  filter_upwards [(eventually_all_finset S).2 fun y hy => eventually_not_prime_pow_dvd (n y hy)] with m hm θ ψ ev hθ hψ hev
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.2 fun y hy => ?_
  rw [map_sub, map_one, sub_ne_zero, show ev (χ y) = ψ y from DFunLike.congr_fun hev y, hψ]
  exact (primitiveRoot_pow_appr_eq_one_iff₂ hθ _).not.2 (hm y hy)
theorem open_subgroup_preserves_two_families (mv : CutAlongEdges) (k2 : K2) : K3 := by
  intro p _ Y k G k0 gd rg O h x χ uv rk D hD E _ _ _ α cα inn ba
  have p2 := Y.odd
  have hQ : ProP p Y.Q := fun N hN _ => Y.pro ⟨N, hN⟩
  obtain ⟨S, hS, Hd⟩ := mv p Y k G k0 gd rg O h x χ uv rk D hD
  obtain ⟨mva, mvb⟩ := Hd _ rfl
  obtain ⟨b, b0, K⟩ := k2 p Y k G k0 gd rg O h x χ uv rk D hD E α cα inn ba
  obtain ⟨l₀, n, c0, H⟩ := ba
  have ca : ∀ e, Continuous (α e) := fun e => cα.comp (continuous_const.prodMk continuous_id)
  have DO : D ≤ O := by
    obtain ⟨v, g, rfl⟩ := hD
    exact inf_le_left
  have e0 : ∀ {v : O → SurfacePowerSeriesRing p h}, v ∈ ContinuousTwistedCocycles χ → v ∈ MemberwiseBoundingCocycles χ (∅ : Set (Subgroup Y.Q)) := fun hv => mem_memberwiseBoundingCocycles_iff.2 ⟨hv, fun A m => (Set.notMem_empty A m).elim⟩
  have nS : ∀ l : O →* Multiplicative ℤ_[p], Continuous l → (∀ y, (p : ℤ_[p]) ^ n ∣ (l y).toAdd - (l₀ y).toAdd) → ∀ y ∈ S, (l y).toAdd ≠ 0 := fun l cl bl y hy o => by
    obtain ⟨i, g, hg⟩ := (hS y hy).2
    exact (hS y hy).1 ((H l cl bl).1 i g y hg (Multiplicative.toAdd.injective o))
  have dne := fun l cl bl => eval_prod_character_sub_one_ne_zero (χ := χ) S (nS l cl bl)
  have d0 : (∏ y ∈ S, (χ y - 1)) ≠ 0 := fun o => one_ne_zero (series_eq_zero_of_eval_eq_zero_on_ball p2 hQ uv l₀ n c0 1 fun l cl bl => by
    filter_upwards [dne l cl bl] with m hm θ ψ ev hθ hψ _ hev
    exact absurd (by rw [o, map_zero]) (hm θ ψ ev hθ hψ hev))
  have baseD : splitsUpToFactor χ ∅ {D} (OtherVertexGroups G O D) := ⟨_, d0, fun w hw => by
    obtain ⟨a, ha, hb⟩ := mva w (mem_memberwiseBoundingCocycles_iff.1 hw).1
    exact ⟨a, ⟨ha, e0 (mem_memberwiseBoundingCocycles_iff.1 ha).1⟩, hb, e0 (mem_memberwiseBoundingCocycles_iff.1 hb).1⟩⟩
  have baseZ : meetInCoboundaries χ {D} (OtherVertexGroups G O D) := fun w hw q => series_eq_zero_of_eval_eq_zero_on_ball p2 hQ uv l₀ n c0 _ fun l cl bl => by
    filter_upwards [dne l cl bl] with m hm θ ψ ev hθ hψ cev hev
    rw [← coboundaryDefect_ringHom_comp]
    exact coboundaryDefect_eq_zero_of_mem_coboundaries (mvb ℂ_[p] ev cev (hm θ ψ ev hθ hψ hev) (mem_boundingCocycles_layerVertexGroups G DO (ringHom_comp_mem_boundingCocycles ev cev hw.1) (ringHom_comp_mem_boundingCocycles ev cev hw.2))) q
  obtain ⟨U, iU, hU⟩ := exists_open_subgroup_pow_dvd_padic_hom_sub hQ uv α cα n
  have gU : ∀ e ∈ U, preservesAndLiftsToRing α χ e := fun e he => preservesAndLiftsToRing_of_mapsTo p2 hQ uv α ca (hU e he).1 (hU e he).2.1
  have C : ∀ e ∈ U, splitsUpToFactor χ {D} (subgroupFamilyImage (α e) {D}) (subgroupFamilyImage (α e) (OtherVertexGroups G O D)) ∧ splitsUpToFactor χ (OtherVertexGroups G O D) (subgroupFamilyImage (α e) {D}) (subgroupFamilyImage (α e) (OtherVertexGroups G O D)) := by
    intro e he
    obtain ⟨cM, ccM, sM, hM, key⟩ := eval_comp_parts_mem_coboundaries p2 hQ uv G mva K (gU e he)
    have tD := splitsUpToFactor_subgroupFamilyImage (gU e he) baseD
    rw [show subgroupFamilyImage (α e) (∅ : Set (Subgroup Y.Q)) = ∅ from Set.image_empty _] at tD
    obtain ⟨δ, δ0, Hδ⟩ := tD
    have core : ∀ w ∈ ContinuousTwistedCocycles χ, ∀ a' ∈ MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) {D}), δ • w - a' ∈ MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) (OtherVertexGroups G O D)) →
        (w ∈ MemberwiseBoundingCocycles χ (OtherVertexGroups G O D) → δ • w - a' ∈ MemberwiseBoundingCocycles χ (OtherVertexGroups G O D)) ∧ (w ∈ MemberwiseBoundingCocycles χ {D} → δ • w - a' ∈ MemberwiseBoundingCocycles χ {D}) := by
      intro w hw a' ha' hb'
      obtain ⟨a'', ha'', hb''⟩ := mva (δ • w - a') (mem_memberwiseBoundingCocycles_iff.1 hb').1
      have mem : ∀ l : O →* Multiplicative ℤ_[p], Continuous l → (∀ y, (p : ℤ_[p]) ^ n ∣ (l y).toAdd - (l₀ y).toAdd) → ∀ᶠ m in atTop, ∀ (θ : ℂ_[p]) (ψ : O →* ℂ_[p]) (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]),
          IsPrimitiveRoot θ (p ^ m) → (∀ y, ψ y = θ ^ (l y).toAdd.appr m) → Continuous ev → ev.toMonoidHom.comp χ = ψ →
          (w ∈ MemberwiseBoundingCocycles χ (OtherVertexGroups G O D) → ∀ q, ev (coboundaryDefect χ a'' q) = 0) ∧ (w ∈ MemberwiseBoundingCocycles χ {D} → ∀ q, ev (coboundaryDefect χ ((∏ y ∈ S, (χ y - 1)) • (δ • w - a') - a'') q) = 0) := by
        intro l cl bl
        have bl' : ∀ y, (p : ℤ_[p]) ^ n ∣ ((l.comp cM) y).toAdd - (l₀ y).toAdd := fun y => by
          have := dvd_add ((hU e he).2.2 l cl y (cM y) (hM y)) (bl y)
          rwa [sub_add_sub_cancel] at this
        filter_upwards [(H l cl bl).2 b b0, (H (l.comp cM) (cl.comp ccM) bl').2 b b0, dne (l.comp cM) (cl.comp ccM) bl'] with m h1 h2 h3 θ ψ ev hθ hψ cev hev
        by_cases n1 : ψ.comp cM = 1
        · have ψ1 : ∀ y, ψ y = 1 := fun y => by
            obtain ⟨y', rfl⟩ := sM y
            exact DFunLike.congr_fun n1 y'
          exact ⟨fun _ q => by rw [← coboundaryDefect_ringHom_comp, hev]; simp [coboundaryDefect, ψ1], fun _ q => by rw [← coboundaryDefect_ringHom_comp, hev]; simp [coboundaryDefect, ψ1]⟩
        · have t := key ev ψ cev hev (h1 θ ψ hθ hψ) (h2 θ (ψ.comp cM) hθ fun y => hψ (cM y)) n1 (fun ev' _ e' => h3 θ _ ev' hθ (fun y => hψ (cM y)) e') w a' (δ • w - a') a'' _ δ hw ha' hb'
            (add_sub_cancel _ _).symm ha'' hb'' (add_sub_cancel _ _).symm
          exact ⟨fun hV q => by rw [← coboundaryDefect_ringHom_comp, hev]; exact coboundaryDefect_eq_zero_of_mem_coboundaries (t.1 hV) q, fun hD' q => by rw [← coboundaryDefect_ringHom_comp, hev]; exact coboundaryDefect_eq_zero_of_mem_coboundaries (t.2 hD') q⟩
      refine ⟨fun hV => ?_, fun hD' => ?_⟩
      · have r0 : ∀ q, coboundaryDefect χ a'' q = 0 := fun q => series_eq_zero_of_eval_eq_zero_on_ball p2 hQ uv l₀ n c0 _ fun l cl bl => (mem l cl bl).mono fun m hm θ ψ ev a1 a2 a3 a4 => (hm θ ψ ev a1 a2 a3 a4).1 hV q
        have := smul_add_smul_mem_boundingCocycles 1 1 (mem_boundingCocycles_of_coboundaryDefect_eq_zero (𝓐 := OtherVertexGroups G O D) (mem_memberwiseBoundingCocycles_iff.1 ha'').1 r0) hb''
        rw [one_smul, one_smul, add_sub_cancel] at this
        exact mem_boundingCocycles_of_smul_mem d0 (mem_memberwiseBoundingCocycles_iff.1 hb').1 this
      · have r0 : ∀ q, coboundaryDefect χ _ q = 0 := fun q => series_eq_zero_of_eval_eq_zero_on_ball p2 hQ uv l₀ n c0 _ fun l cl bl => (mem l cl bl).mono fun m hm θ ψ ev a1 a2 a3 a4 => (hm θ ψ ev a1 a2 a3 a4).2 hD' q
        have := smul_add_smul_mem_boundingCocycles 1 1 ha'' (mem_boundingCocycles_of_coboundaryDefect_eq_zero (𝓐 := {D}) (mem_memberwiseBoundingCocycles_iff.1 hb'').1 r0)
        rw [one_smul, one_smul, add_sub_cancel] at this
        exact mem_boundingCocycles_of_smul_mem d0 (mem_memberwiseBoundingCocycles_iff.1 hb').1 this
    have fin : ∀ {𝓧 : Set (Subgroup Y.Q)} {w a' : O → SurfacePowerSeriesRing p h}, w ∈ MemberwiseBoundingCocycles χ 𝓧 → δ • w - a' ∈ MemberwiseBoundingCocycles χ 𝓧 → a' ∈ MemberwiseBoundingCocycles χ 𝓧 := fun hw hB => by
      have := smul_add_smul_mem_boundingCocycles δ (-1) hw hB
      rwa [neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel] at this
    refine ⟨⟨δ, δ0, fun w hw => ?_⟩, ⟨δ, δ0, fun w hw => ?_⟩⟩
    · obtain ⟨a', ha', hb'⟩ := Hδ w (e0 (mem_memberwiseBoundingCocycles_iff.1 hw).1)
      have B := (core w (mem_memberwiseBoundingCocycles_iff.1 hw).1 a' ha'.1 hb'.1).2 hw
      exact ⟨a', ⟨ha'.1, fin hw B⟩, hb'.1, B⟩
    · obtain ⟨a', ha', hb'⟩ := Hδ w (e0 (mem_memberwiseBoundingCocycles_iff.1 hw).1)
      have B := (core w (mem_memberwiseBoundingCocycles_iff.1 hw).1 a' ha'.1 hb'.1).1 hw
      exact ⟨a', ⟨ha'.1, fin hw B⟩, hb'.1, B⟩
  obtain ⟨ρ, fd⟩ := exists_coboundaryDefect_eq_sum p2 hQ uv
  have mm : ∀ (i j : E) (𝓐 : Set (Subgroup Y.Q)), subgroupFamilyImage (α i) (subgroupFamilyImage (α (i⁻¹ * j)) 𝓐) = subgroupFamilyImage (α j) 𝓐 := fun i j 𝓐 => by rw [← subgroupFamilyImage_mul, ← map_mul, mul_inv_cancel_left]
  have fin := finite_range_boundingCocycles_of_compatible χ ρ (fun w i => w (x i)) fd (fun i : U => subgroupFamilyImage (α i) {D}) (fun i : U => subgroupFamilyImage (α i) (OtherVertexGroups G O D)) (fun i => meetInCoboundaries_subgroupFamilyImage (gU i i.2) baseZ)
    (fun i => by
      have := splitsUpToFactor_subgroupFamilyImage (gU i i.2) baseD
      rwa [show subgroupFamilyImage (α i) (∅ : Set (Subgroup Y.Q)) = ∅ from Set.image_empty _] at this)
    (fun i j => by
      have := splitsUpToFactor_subgroupFamilyImage (gU i i.2) (C ((i : E)⁻¹ * (j : E)) (U.mul_mem (U.inv_mem i.2) j.2)).1
      rwa [mm, mm] at this)
    (fun i j => by
      have := splitsUpToFactor_subgroupFamilyImage (gU i i.2) (C ((i : E)⁻¹ * (j : E)) (U.mul_mem (U.inv_mem i.2) j.2)).2
      rwa [mm, mm] at this)
  have i1 : ∀ (e : E) (𝓐 : Set (Subgroup Y.Q)), subgroupFamilyImage (α e⁻¹) (subgroupFamilyImage (α e) 𝓐) = 𝓐 := fun e 𝓐 => by rw [← subgroupFamilyImage_mul, ← map_mul, inv_mul_cancel, map_one, subgroupFamilyImage_one]
  let S₀ : Subgroup E :=
    { carrier := {e | e ∈ U ∧ MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) {D}) = MemberwiseBoundingCocycles χ {D} ∧ MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) (OtherVertexGroups G O D)) = MemberwiseBoundingCocycles χ (OtherVertexGroups G O D)}
      mul_mem' := fun {a c} ha hc => ⟨U.mul_mem ha.1 hc.1, by rw [map_mul, subgroupFamilyImage_mul, boundingCocycles_subgroupFamilyImage_congr (gU a ha.1) hc.2.1, ha.2.1], by rw [map_mul, subgroupFamilyImage_mul, boundingCocycles_subgroupFamilyImage_congr (gU a ha.1) hc.2.2, ha.2.2]⟩
      one_mem' := ⟨U.one_mem, by rw [map_one, subgroupFamilyImage_one], by rw [map_one, subgroupFamilyImage_one]⟩
      inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by rw [← boundingCocycles_subgroupFamilyImage_congr (gU _ (U.inv_mem ha.1)) ha.2.1, i1], by rw [← boundingCocycles_subgroupFamilyImage_congr (gU _ (U.inv_mem ha.1)) ha.2.2, i1]⟩ }
  refine ⟨S₀, index_ne_zero_of_finite_image U S₀ (fun e he => he.1) iU (fun e => (MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) {D}), MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) (OtherVertexGroups G O D)))) (fin.subset ?_) ?_, fun e he => ⟨preserves_boundingCocycles_of_subset_image ca he.2.1.ge, preserves_boundingCocycles_of_subset_image ca he.2.2.ge⟩⟩
  · rintro _ ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩
  · intro a ha c hc e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    have gi := gU _ (U.inv_mem hc)
    exact ⟨U.mul_mem (U.inv_mem hc) ha, by rw [map_mul, subgroupFamilyImage_mul, boundingCocycles_subgroupFamilyImage_congr gi e1, i1], by rw [map_mul, subgroupFamilyImage_mul, boundingCocycles_subgroupFamilyImage_congr gi e2, i1]⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
