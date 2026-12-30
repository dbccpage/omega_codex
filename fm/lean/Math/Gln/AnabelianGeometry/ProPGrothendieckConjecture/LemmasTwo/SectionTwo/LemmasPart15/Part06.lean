import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part06.Lemmas

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)

theorem senTheoryCharts_holds₂ : FifthTripodClaim := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ _ g' n' D E' _ _ _ _ _ _ k O X' r _ sq ι wi
  obtain ⟨oO, rc, rs, R, m, mc, ms, jR, mj, mπ⟩ := sq
  obtain ⟨κ, hκ, wg⟩ := wi
  have nrm : ∀ (e : E') (q : D), ∃ q', X'.j q' = e * X'.j q * e⁻¹ := fun e q =>
    (X'.ex _).1 (by simp [(X'.ex _).2 ⟨q, rfl⟩])
  choose κ' hκ' using nrm
  refine ⟨κ', hκ', ?_⟩
  intro U f fc
  let O' : OpenSubgroup P := ⟨(U.toSubgroup.comap r).map O.subtype, by
    have := oO.isOpenEmbedding_subtypeVal.isOpenMap _ (U.isOpen.preimage rc)
    exact this⟩
  have hO : ∀ u : O', ∃ h : u.1 ∈ O, r ⟨u.1, h⟩ ∈ U := by
    rintro ⟨_, y, hy, rfl⟩; exact ⟨y.2, hy⟩
  let ρ : O' → U := fun u => ⟨r ⟨u.1, (hO u).1⟩, (hO u).2⟩
  have ρc : Continuous ρ := (rc.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have ρm : ∀ u v, ρ (u * v) = ρ u * ρ v := fun u v => Subtype.ext (map_mul r ⟨u.1, (hO u).1⟩ ⟨v.1, (hO v).1⟩)
  have ρs : Surjective ρ := fun y => by
    obtain ⟨x, hx⟩ := rs y.1
    exact ⟨⟨x.1, x, by simp [hx], rfl⟩, Subtype.ext hx⟩
  have : CompactSpace O' := isCompact_iff_compactSpace.1 O'.isClosed.isCompact
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  have jm : ∀ u : O', ∃ h : X.j u.1 ∈ R, m ⟨X.j u.1, h⟩ = X'.j (ρ u).1 := fun u =>
    ⟨(jR _).2 (hO u).1, mj ⟨u.1, (hO u).1⟩ ⟨_, (jR _).2 (hO u).1⟩ rfl⟩
  have mρ : ∀ (e : R) (u v : O'), X.j v.1 = e.1⁻¹ * X.j u.1 * e.1 →
      X'.j (ρ v).1 = (m e)⁻¹ * X'.j (ρ u).1 * m e := fun e u v h => by
    obtain ⟨h1, e1⟩ := jm u
    obtain ⟨h2, e2⟩ := jm v
    rw [← e1, ← e2, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg m (Subtype.ext h)
  let I := {a : (E × padicAbsGaloisGroup p) × (O' → O') // a.1 ∈ PairsOverPlace X.π.toMonoidHom ι ∧ a.1.1 ∈ R ∧
    ∀ v : O', X.j v = a.1.1 * X.j (a.2 v) * a.1.1⁻¹}
  let W : Submodule ℂ_[p] (O' → ℂ_[p]) := ⟨⟨⟨{ψ | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧
      ∀ u v, ρ u = ρ v → ψ u = ψ v}, fun a b => ⟨a.1.add b.1, fun u v => by simp [a.2.1, b.2.1, add_add_add_comm],
    fun u v e => congrArg₂ (· + ·) (a.2.2 u v e) (b.2.2 u v e)⟩⟩, continuous_zero, by simp, by simp⟩,
    fun s _ a => ⟨a.1.const_smul s, fun u v => by simp [a.2.1, mul_add], fun u v e => congrArg (s • ·) (a.2.2 u v e)⟩⟩
  have iv : ∀ (a : I) v, X.j (a.1.2 v) = a.1.1.1⁻¹ * X.j v * a.1.1.1 := fun a v => by
    simp [a.2.2.2 v, mul_assoc]
  have ac : ∀ a : I, Continuous a.1.2 := fun a => continuous_induced_rng.2
    ((X.j.continuous.isClosedEmbedding X.inj).isInducing.continuous_iff.2
      (Continuous.congr (by fun_prop) fun v => (iv a v).symm))
  have am : ∀ (a : I) u v, a.1.2 (u * v) = a.1.2 u * a.1.2 v := fun a u v =>
    Subtype.ext (X.inj (by simp [iv, mul_assoc]))
  have aρ : ∀ (a : I) u v, ρ u = ρ v → ρ (a.1.2 u) = ρ (a.1.2 v) := fun a u v e =>
    Subtype.ext (X'.inj (by rw [mρ ⟨_, a.2.2.1⟩ u _ (iv a u), mρ ⟨_, a.2.2.1⟩ v _ (iv a v), e]))
  let ρh : O' →* U := MonoidHom.mk' ρ ρm
  have key := ProPGrothendieck.GrothendieckReductions.T.mem_span_eigenvectors_inter (comap (fun a : I => a.1.1) (𝓝 1)) (fun a => galoisExtendCompletion a.1.1.2)
    (fun a => ⟨⟨fun ψ => galoisExtendCompletion a.1.1.2 ∘ ψ ∘ a.1.2, fun _ _ => funext fun _ => map_add (galoisExtendCompletion a.1.1.2) _ _⟩,
      fun _ _ => funext fun _ => map_mul (galoisExtendCompletion a.1.1.2) _ _⟩)
    (fun a (m : {m : ℕ // m ≤ 1}) => zC p (padicCyclotomicChar a.1.1.2 : ℤ_[p]ˣ) ^ m.1)
    (fun a m => pow_ne_zero _ ((padicCyclotomicChar a.1.1.2).isUnit.map (zC p)).ne_zero) W
    (f := fun u => (f (ρ u)).toAdd)
    (fun a ψ k => ⟨(galoisExtendCompletion_continuous a.1.1.2).comp (k.1.comp (ac a)),
      fun u v => (congrArg (fun x => galoisExtendCompletion a.1.1.2 (ψ x)) (am a u v)).trans
        ((congrArg _ (k.2.1 (a.1.2 u) (a.1.2 v))).trans (map_add _ _ _)),
      fun u v e => congrArg (galoisExtendCompletion a.1.1.2) (k.2.2 _ _ (aρ a u v e))⟩)
    ⟨continuous_toAdd.comp (fc.comp ρc), fun u v => (congrArg (fun t => (f t).toAdd) (ρm u v)).trans (by rw [map_mul, toAdd_mul]),
      fun _ _ e => congrArg (fun t => (f t).toAdd) e⟩
    (span_mono (by
      exact fun ψ ⟨_, _, m, l, ev⟩ => ⟨⟨m, l⟩, (tendsto_comap.eventually ev).mono fun a o =>
        funext fun v => o a.2.1 (a.1.2 v) v (X.inj ((a.2.2.2 v).trans (hκ _ _).symm))⟩)
      (wg O' (f.comp ρh) (fc.comp ρc)))
  obtain ⟨s, hs⟩ := ρs.hasRightInverse
  rw [show (fun u => (f u).toAdd) = LinearMap.funLeft ℂ_[p] ℂ_[p] s (fun u => (f (ρ u)).toAdd) from
    funext fun y => congrArg (fun t => (f t).toAdd) (hs y).symm]
  refine (span_le (p := (span _ _).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] s))).2 (fun ψ k => ?_) key
  obtain ⟨⟨b1, b2, b3⟩, m', k⟩ := k
  refine subset_span ⟨(ρc.isClosedMap.isQuotientMap ρc ρs).continuous_iff.2 (b1.congr fun u => b3 _ _ (hs _).symm),
    fun u v => (b3 _ _ (by rw [ρm, hs, hs, hs])).trans (b2 (s u) (s v)), m'.1, m'.2, ?_⟩
  obtain ⟨B, B1, B2⟩ := (X.j.continuous.isClosedEmbedding X.inj).isInducing.isOpen_iff.1 O'.isOpen
  have nb : ∀ᶠ e in 𝓝 (1 : E), ∀ v ∈ (O' : Set P), e⁻¹ * X.j v * e ∈ B :=
    O'.isClosed.isCompact.eventually_forall_of_forall_eventually fun v o =>
      Continuous.tendsto' (f := fun z : E × P => z.1⁻¹ * X.j z.2 * z.1) (by fun_prop) (1, v) _ (by simp)
        (B1.mem_nhds (B2.ge o))
  obtain ⟨N1, hN1, N2, hN2, hN⟩ := mem_nhds_prod_iff.1
    (show _ ∈ 𝓝 ((1 : E), (1 : padicAbsGaloisGroup p)) from eventually_comap.1 k)
  have : IsTopologicalGroup R := inferInstanceAs (IsTopologicalGroup R.toSubgroup)
  have mo : IsOpenMap m :=
    (MonoidHom.isOpenQuotientMap_of_isQuotientMap (mc.isClosedMap.isQuotientMap mc ms)).isOpenMap
  have hA : m '' (Subtype.val ⁻¹' (N1 ∩ {e | ∀ v ∈ (O' : Set P), e⁻¹ * X.j v * e ∈ B})) ∈ 𝓝 (1 : E') := by
    have h1 := mo.image_mem_nhds (x := 1) (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (show N1 ∩ {e | ∀ v ∈ (O' : Set P), e⁻¹ * X.j v * e ∈ B} ∈ 𝓝 ((1 : R) : E) from inter_mem hN1 nb))
    rwa [map_one] at h1
  filter_upwards [show _ ∈ 𝓝 (1 : E' × padicAbsGaloisGroup p) from prod_mem_nhds hA hN2]
  rintro ⟨_, τ⟩ ⟨⟨e, ⟨o1, o2⟩, rfl⟩, hτ⟩ hPi x y q
  choose κ0 hκ0 using fun v : O' => (X.ex (e.1⁻¹ * X.j v * e.1)).1 (by simp [(X.ex _).2 ⟨v.1, rfl⟩])
  let a : I := ⟨((e.1, τ), fun v => ⟨κ0 v, B2.le (show X.j (κ0 v) ∈ B from hκ0 v ▸ o2 _ v.2)⟩),
    fun z => (congrArg ι (mπ e z).symm).trans (hPi z), e.2, fun v => by simp [hκ0, mul_assoc]⟩
  refine (congrFun (hN (show ((e.1, τ) : E × padicAbsGaloisGroup p) ∈ N1 ×ˢ N2 from ⟨o1, hτ⟩) a rfl) (s y)).trans
    (congrArg (fun t => zC p (padicCyclotomicChar τ : ℤ_[p]ˣ) ^ m'.1 * τ • t) (b3 _ _ (Subtype.ext (X'.inj ?_))))
  rw [mρ e (s y) _ (iv a (s y)), hs, hs, q, hκ']
  simp [mul_assoc]

end ProPGrothendieck.MotivicMarkedExtensions.G
