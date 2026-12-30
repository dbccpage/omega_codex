import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LayerExistence.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open scoped Pointwise
theorem nf_cm {Q Q' : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q'] (k : Q →* Q') (h : Continuous k) {x z : Q} (hz : z ∈ Cyc x) : k z ∈ Cyc (k x) :=
  map_mem_closure h hz fun a ha => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    exact Subgroup.mem_zpowers_iff.2 ⟨m, (map_zpow k x m).symm⟩
theorem padicLine_mem_procyclic_closure {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (ζ : Multiplicative ℤ_[p] →ₜ* Q) (t) : ζ t ∈ Cyc (ζ (ofAdd 1)) :=
  PadicInt.denseRange_natCast.induction_on (p := fun s => ζ (ofAdd s) ∈ Cyc (ζ (ofAdd 1))) (toAdd t)
    ((Subgroup.isClosed_topologicalClosure _).preimage (ζ.continuous_toFun.comp continuous_ofAdd)) fun m => by
      have : ζ (ofAdd (m : ℤ_[p])) = ζ (ofAdd 1) ^ m := by rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
      rw [this]
      exact pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) m
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {X : Mx (cy p K Ω) 0 r P E} {κ : E →* AbsoluteGenusZero.CuspidalAut X.S}
theorem nf_k1 (κ : E →* AbsoluteGenusZero.CuspidalAut X.S) (O : Subgroup P) : AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses (κ 1) O := by
  rw [map_one]
  exact ⟨O.map_id, fun a => ⟨1, O.one_mem, (one_smul P a).symm⟩⟩
theorem nf_mv (ka : AbsoluteGenusZero.IsCuspidalConjugationAction X κ) {ι : Ω →+* PadicAlgCl p} {x : P} (h : ClassPreservedAt X ι x) (e : E) (u : P) : ClassPreservedAt X (ι.comp (RingHomClass.toRingHom (X.π e)⁻¹)) (u * (κ e).1.1 x * u⁻¹) := by
  have t : Tendsto (fun w : E × padicAbsGaloisGroup p => (e⁻¹ * w.1 * e, w.2)) (𝓝 1) (𝓝 1) :=
    Continuous.tendsto' (((continuous_const.mul continuous_fst).mul continuous_const).prodMk continuous_snd) _ _ (by simp)
  filter_upwards [t.eventually h] with w hw m
  obtain ⟨q, v, hv, ev⟩ := hw fun y => by
    have := m (X.π e y)
    simpa using this
  have ev' : X.j v = e⁻¹ * w.1 * e * X.j x * (e⁻¹ * w.1 * e)⁻¹ := ev
  refine ⟨(κ w.1).1.1 u * (κ e).1.1 q * u⁻¹, (κ w.1).1.1 u * (κ e).1.1 v * ((κ w.1).1.1 u)⁻¹, ?_, ?_⟩
  · have := nf_cm ((MulAut.conj ((κ w.1).1.1 u)).toMonoidHom.comp (κ e).1.1.toMonoidHom) ((continuous_const.mul (κ e).2.1).mul continuous_const) hv
    convert this using 2
    simp [mul_assoc]
  · show X.j _ = w.1 * X.j _ * w.1⁻¹
    simp only [map_mul, map_inv, (ka.1 _).1, ev']
    group
variable {D : Type} [Group D] [TopologicalSpace D] [Pf D] {l : ℕ} (Y : LeafData₃ X.S l D) {O : Subgroup P} (ρ : O →* D)
theorem nf_st (iO : ∀ d, Y.i d ∈ O) (ri : ∀ (x) (y : O), y = Y.i x → ρ y = x)
    (H : ∀ β : AbsoluteGenusZero.CuspidalAut X.S, AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses β O → ∃ σ : D → D, IsConj (Y.T.c Y.z (ofAdd β.1.2.1.1)) (σ (Y.T.c Y.z (ofAdd 1))) ∧ ∀ x y : O, y = β.1.1 x → ρ y = σ (ρ x))
    (γ : AbsoluteGenusZero.CuspidalAut X.S) (k : AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses γ O) : ∃ (m : γ.1.1 (Y.i (Y.T.c Y.z (ofAdd 1))) ∈ O) (c : D), ρ ⟨_, m⟩ = c * Y.T.c Y.z (ofAdd γ.1.2.1.1) * c⁻¹ := by
  obtain ⟨σ, cj, hσ⟩ := H γ k
  obtain ⟨c, hc⟩ := isConj_iff.1 cj
  have m : γ.1.1 (Y.i (Y.T.c Y.z (ofAdd 1))) ∈ O := k.1 ▸ ⟨_, iO _, rfl⟩
  exact ⟨m, c, by rw [hσ ⟨_, iO _⟩ ⟨_, m⟩ rfl, ri _ ⟨_, iO _⟩ rfl, hc]⟩
theorem nf_lo (sh : ShrinkingClaim) (ka : AbsoluteGenusZero.IsCuspidalConjugationAction X κ) (ly : AbsoluteGenusZero.IsLayer₂ X.S O) (iO : ∀ d, Y.i d ∈ O) (ri : ∀ (x) (y : O), y = Y.i x → ρ y = x)
    (H : ∀ β : AbsoluteGenusZero.CuspidalAut X.S, AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses β O → ∃ σ : D → D, IsConj (Y.T.c Y.z (ofAdd β.1.2.1.1)) (σ (Y.T.c Y.z (ofAdd 1))) ∧ ∀ x y : O, y = β.1.1 x → ρ y = σ (ρ x))
    {ι : Ω →+* PadicAlgCl p} {𝓙 : Set (Set D)} (lc : IsLocalCurveAction X ι 𝓙 Y.i) : ∀ᶠ w in 𝓝 (1 : E × padicAbsGaloisGroup p), w ∈ PairsOverPlace X.π.toMonoidHom ι →
      ∃ q, w.1 * X.j (Y.i (Y.T.c Y.z (ofAdd 1))) * w.1⁻¹ = X.j (q * Y.i (Y.T.c Y.z (ofAdd (cy p K Ω (X.π w.1) : ℤ_[p]))) * q⁻¹) := by
  obtain ⟨N, κN, cN, sN, oN, -, aN, -⟩ := lc
  have : Pf (E × padicAbsGaloisGroup p) := {}
  let A : Subgroup (E × padicAbsGaloisGroup p) := (MonoidHom.snd E (padicAbsGaloisGroup p)).ker
  have cA : IsClosed (A : Set (E × padicAbsGaloisGroup p)) := isClosed_singleton.preimage continuous_snd
  have V : {w : E × padicAbsGaloisGroup p | AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses (κ w.1) O} ∈ 𝓝 1 := ((ka.2 O ly).preimage continuous_fst).mem_nhds (nf_k1 κ O)
  have AN : (A : Set (E × padicAbsGaloisGroup p)) * N ∈ 𝓝 1 := mem_of_superset ((oN.preimage continuous_snd).mem_nhds ⟨1, N.one_mem, rfl⟩) fun w ⟨ν, hν, e⟩ =>
    Set.mem_mul.2 ⟨w * ν⁻¹, show (w * ν⁻¹).2 = 1 by simp [e], ν, hν, by group⟩
  filter_upwards [sh _ N A _ cN cA inferInstance V AN] with w hw m
  obtain ⟨a, ⟨ha, -⟩, ν, ⟨hν, kν⟩, rfl⟩ := Set.mem_mul.1 hw
  have a2 : a.2 = 1 := ha
  have pa : X.π a.1 = 1 := AlgEquiv.ext fun y => ι.injective (by
    obtain ⟨y', rfl⟩ := (X.π ν.1).surjective y
    have h1 : ι (X.π a.1 (X.π ν.1 y')) = ν.2 (ι y') := by simpa [a2] using m y'
    exact h1.trans (sN hν y').symm)
  obtain ⟨q₀, hq⟩ := (X.ex a.1).1 pa
  obtain ⟨mm, c, hc⟩ := nf_st Y ρ iO ri H (κ ν.1) kν
  have e1 : (κ ν.1).1.1 (Y.i (Y.T.c Y.z (ofAdd 1))) = Y.i (κN ⟨ν, hν⟩ (Y.T.c Y.z (ofAdd 1))) := X.inj (by rw [(ka.1 _).1, aN])
  have e2 : κN ⟨ν, hν⟩ (Y.T.c Y.z (ofAdd 1)) = c * Y.T.c Y.z (ofAdd (κ ν.1).1.2.1.1) * c⁻¹ := by
    rw [← hc]
    exact (ri _ ⟨_, mm⟩ e1).symm
  have χ : cy p K Ω (X.π (a * ν).1) = (κ ν.1).1.2.1 := by
    rw [(ka.1 _).2]
    show cy p K Ω (X.π (a.1 * ν.1)) = _
    rw [map_mul, pa, one_mul]
  refine ⟨q₀ * Y.i c, ?_⟩
  rw [χ]
  calc (a * ν).1 * X.j (Y.i (Y.T.c Y.z (ofAdd 1))) * (a * ν).1⁻¹ = a.1 * (ν.1 * X.j (Y.i (Y.T.c Y.z (ofAdd 1))) * ν.1⁻¹) * a.1⁻¹ := by
        show a.1 * ν.1 * _ * (a.1 * ν.1)⁻¹ = _
        group
    _ = X.j q₀ * X.j (Y.i (c * Y.T.c Y.z (ofAdd (κ ν.1).1.2.1.1) * c⁻¹)) * (X.j q₀)⁻¹ := by rw [← aN ⟨ν, hν⟩, e2, hq]
    _ = _ := by simp [mul_assoc]
theorem classPreservedAt_leaf_mark {ι : Ω →+* PadicAlgCl p} (h : ∀ᶠ w in 𝓝 (1 : E × padicAbsGaloisGroup p), w ∈ PairsOverPlace X.π.toMonoidHom ι →
      ∃ q, w.1 * X.j (Y.i (Y.T.c Y.z (ofAdd 1))) * w.1⁻¹ = X.j (q * Y.i (Y.T.c Y.z (ofAdd (cy p K Ω (X.π w.1) : ℤ_[p]))) * q⁻¹)) : ClassPreservedAt X ι (Y.i (Y.T.c Y.z (ofAdd 1))) := by
  filter_upwards [h] with w hw m
  obtain ⟨q, e⟩ := hw m
  exact ⟨q, _, nf_cm ((MulAut.conj q).toMonoidHom.comp Y.i.toMonoidHom) ((continuous_const.mul Y.i.continuous_toFun).mul continuous_const) (padicLine_mem_procyclic_closure (Y.T.c Y.z) _), e.symm⟩
theorem nf_gl (ka : AbsoluteGenusZero.IsCuspidalConjugationAction X κ) (iO : ∀ d, Y.i d ∈ O) (ri : ∀ (x) (y : O), y = Y.i x → ρ y = x)
    (H : ∀ β : AbsoluteGenusZero.CuspidalAut X.S, AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses β O → ∃ σ : D → D, IsConj (Y.T.c Y.z (ofAdd β.1.2.1.1)) (σ (Y.T.c Y.z (ofAdd 1))) ∧ ∀ x y : O, y = β.1.1 x → ρ y = σ (ρ x))
    {e : E} (k : AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses (κ e) O) {q : P} (mq : q ∈ O) {d' : D} (h : q * Y.i (Y.T.c Y.z (ofAdd 1)) * q⁻¹ = (κ e⁻¹).1.1 (Y.i d')) :
    ∃ g, e * X.j (Y.i (Y.T.c Y.z (ofAdd 1))) * e⁻¹ = X.j (g * Y.i (Y.T.c Y.z (ofAdd (cy p K Ω (X.π e) : ℤ_[p]))) * g⁻¹) := by
  obtain ⟨mm, c, hc⟩ := nf_st Y ρ iO ri H (κ e) k
  have gi : ∀ x, (κ e).1.1 ((κ e⁻¹).1.1 x) = x := fun x =>
    congrArg (fun b : AbsoluteGenusZero.CuspidalAut X.S => b.1.1 x) (show κ e * κ e⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
  have h2 : (κ e).1.1 q * (κ e).1.1 (Y.i (Y.T.c Y.z (ofAdd 1))) * ((κ e).1.1 q)⁻¹ = Y.i d' := by rw [← map_inv, ← map_mul, ← map_mul, h, gi]
  have mg : (κ e).1.1 q ∈ O := k.1 ▸ ⟨_, mq, rfl⟩
  have e3 : d' = ρ ⟨_, mg⟩ * (c * Y.T.c Y.z (ofAdd (κ e).1.2.1.1) * c⁻¹) * (ρ ⟨_, mg⟩)⁻¹ := by
    rw [← hc, ← map_inv, ← map_mul, ← map_mul]
    exact (ri d' _ h2).symm
  refine ⟨((κ e).1.1 q)⁻¹ * Y.i (ρ ⟨_, mg⟩ * c), ?_⟩
  have e4 : (κ e).1.1 (Y.i (Y.T.c Y.z (ofAdd 1))) = ((κ e).1.1 q)⁻¹ * Y.i d' * (κ e).1.1 q := by
    rw [← h2]
    group
  rw [← (ka.1 e).1, ← (ka.1 e).2, e4, e3]
  simp [mul_assoc]
end
theorem nf_of (sh : ShrinkingClaim) (rg : RetractionAndMarks) (rm : QuotientMarking) (rt : RetractionClaim) (nj : CuspLikeOnePlaceToAll) (ms : LeafPreserved) (en : NodeOnCompletedLayer) (pl : NoNodeOverBase) : NoLeafExists := by
  intro p _ n l K Ω P E D _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y O ι p2 hA lc z0 lx
  obtain ⟨κ, ka⟩ := AbsoluteGenusZero.cuspidalActionExists_of_layersGenusZero AbsoluteGenusZero.layersGenusZero_holds p n K Ω P E X p2
  obtain ⟨ly, iO, -, -, d, -, -, od, -⟩ := id hA
  obtain ⟨ρ, hR, -⟩ := rg p n P X.S (l + 1) D Y O hA d od
  have nd := rt p n (l + 1) K Ω P E D X Y O ι p2 hA lc d ρ od hR
  have H : ∀ β : AbsoluteGenusZero.CuspidalAut X.S, AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses β O → ∃ σ : D → D, IsConj (Y.T.c Y.z (ofAdd β.1.2.1.1)) (σ (Y.T.c Y.z (ofAdd 1))) ∧ ∀ x y : O, y = β.1.1 x → ρ y = σ (ρ x) := fun β k =>
    let ⟨σ, _, a, b⟩ := (rm p n P X.S (l + 1) D Y O hA d ρ od hR nd).2 β k
    ⟨σ, a, b⟩
  have ke := classPreservedAt_leaf_mark Y (nf_lo Y ρ sh ka ly iO hR.2.1 H lc)
  obtain ⟨O', y, hy, f, hf, ne⟩ := en p n P X.S (l + 1) D Y O hA
  refine ne (pl p 0 (n + 2) K Ω P E X p2 (by omega) lx (Y.i.comp (Y.T.c Y.z)) O' y hy ?_ f hf)
  have o1 : ∀ᶠ e in 𝓝 (1 : E), AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses (κ e) O := (ka.2 O ly).mem_nhds (nf_k1 κ O)
  filter_upwards [o1, (continuous_inv.tendsto' (1 : E) 1 inv_one).eventually o1] with e k1 k2
  obtain ⟨q, mq, hq⟩ := ms p n P X.S l D Y O hA (κ e⁻¹) k2 fun N' aN y my cj => by
    obtain ⟨c, hc⟩ := isConj_iff.1 cj
    have := nf_mv ka ke e⁻¹ c⁻¹
    rw [← hc, show c⁻¹ * (c * y * c⁻¹) * c⁻¹⁻¹ = y by group] at this
    exact nj p n (l + 1) K Ω P E D X Y N' ι p2 aN lc z0 lx _ y my this
  obtain ⟨d', hd⟩ := hq (Y.T.c Y.z (ofAdd 1))
  rw [hy]
  exact nf_gl Y ρ ka iO hR.2.1 H k1 mq hd
end ProPGrothendieck.MotivicMarkedExtensions
