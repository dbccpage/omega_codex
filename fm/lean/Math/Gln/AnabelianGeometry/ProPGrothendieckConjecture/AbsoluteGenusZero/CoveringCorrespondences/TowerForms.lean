import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CyclotomicTwistForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CoveringGroupConjugation

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi)
theorem hf_of (v0 : V0) : WeightOneMapsAreForms := by
  intro p _ F _ _ _ k u y π d m V _ _ ι g h ⟨i1, _, i2⟩ h3
  have hC := h.2.2.1
  have := hC.2.2.2.1
  have := h.alg
  have := compactSpace_Ge (Qb p)⟮u, y⟯
  have := isGalois_of_isAlgClosed_of_charZero (Qb p)⟮u, y⟯
  have lf := ((v0 p F k u y).2 π d m h).1
  let σ0 := RingEquiv.ofBijective _ (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Qb p) (K := algebraicClosure (Qb p) F))
  obtain ⟨S, q, q1, q2, q3⟩ := exists_surface_quotient_maxProPUnramifiedKernel hC h.1 ⟨σ0.symm.toRingHom⟩ ι i1 (fun v => let ⟨a, b, _, e⟩ := (i2 _).1 ⟨v, rfl⟩; e ▸ sub_mem b.2 a.2) h3
  obtain ⟨T, ε', f, e1, e2, e3⟩ := SurfaceActionLimitTower.GeometricIsomorphismCriterion.t1_tw S σ0 hC ⟨q1, q2, q3.ge, q3 ▸ normal_map_Nu _ _ _⟩ q3
  let ε : T.KK →ₐ[Qb p] F := ⟨ε', e1⟩
  have rg : ∀ z ∈ (Qb p)⟮u, y⟯, z ∈ Set.range ε' := fun z o => (e3 z).2 fun s _ => s.1.commutes ⟨z, o⟩
  have fx' : ∀ z, (∀ a, T.af a z = z) ↔ ε' z ∈ (Qb p)⟮u, y⟯ := fun z => ⟨fun o => by
      obtain ⟨c, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (Qb p)⟮u, y⟯) (ε' z)).2 fun s => (e2 ⟨s, algEquiv_mem_geometricGroup_of_isAlgClosed _ s⟩ z).symm.trans (congrArg ε' (o _))
      exact e ▸ c.2, fun o a => by
      obtain ⟨s, rfl⟩ := q2 a
      exact ε'.injective ((e2 s z).trans (s.1.commutes ⟨_, o⟩))⟩
  obtain ⟨u0, hu⟩ := rg u (subset_adjoin _ _ (.inl rfl))
  obtain ⟨y0, hy⟩ := rg y (subset_adjoin _ _ (.inr rfl))
  obtain ⟨G1, ρ, r, W, ω, go, ov, hW, bj, nt⟩ := hf_tw S T f y0 ((fx' u0).2 (hu ▸ subset_adjoin _ _ (.inl rfl))) fun a => h.tr (hu ▸ a.algHom ε)
  choose c c1 c2 c3 c4 c5 using h.cj
  have kr : ∀ (γ : GaloisGroupOverLine k u) z, γ.symm (ε' z) ∈ Set.range ε' := fun γ z => (e3 _).2 fun s o => by
    have := c3 γ⁻¹ s (ε' z)
    rw [(e3 _).1 ⟨z, rfl⟩ _ (q3.ge (c4 _ s (q3.le o)))] at this
    exact this.symm
  choose τ hτ using fun γ : GaloisGroupOverLine k u => SurfaceActionLimitTower.GeometricIsomorphismCriterion.t1_aut ε' γ.toRingEquiv (kr γ⁻¹) (kr γ)
  choose κ k1 k2 using fun γ => CurveSurfaceGroup.as_lift q (q.comp (c γ)) q1 q2 (q1.comp (c1 γ)) fun s o => q3.ge (c4 γ s (q3.le o))
  have ta : ∀ γ a z, τ γ (T.af (κ γ a) z) = T.af a (τ γ z) := fun γ a z => by
    obtain ⟨s, rfl⟩ := q2 a
    exact ε'.injective (by rw [k2, hτ, MonoidHom.comp_apply, e2, e2, hτ]; exact c3 γ s _)
  have key : ∀ w : S.Q → ℂ_[p], (∀ a b, w (a * b) = w a + w b) → ∀ (γ : GaloisGroupOverLine k u) (σ : G1), π γ = σ → γ y = y →
      (CarriesFunctionTo γ (fun v => chi p (π γ) * π γ • (w ∘ q) v) (w ∘ q) ↔ ∀ v, w (ρ σ v) = chi p σ * σ.1 • w v) := fun w ad γ σ e o => by
    obtain ⟨a, -, ha⟩ := ((ga_holds₂ (Qb p) S.Q T).2.1 ⊤ isOpen_univ).2.2 ((τ γ)⁻¹ * r σ) fun z o' => by
      have l : (Qb p)⟮u, y⟯ ≤ (((τ γ).toRingHom.eqLocusField (r σ).toRingHom).map ε').toIntermediateField fun x =>
          ⟨algebraMap _ _ x, ε'.injective ((hτ γ _).trans (((congrArg γ (e1 x)).trans (h.2.2.2.1 γ x)).trans (e ▸ ((congrArg ε' ((ov σ).1.1 x)).trans (e1 _)).symm))), e1 x⟩ :=
        adjoin_le_iff.2 (Set.pair_subset ⟨u0, ε'.injective ((hτ γ _).trans (((congrArg γ hu).trans (coveringGroup_apply_coordinate γ)).trans ((congrArg ε' (ov σ).2.1).trans hu).symm)), hu⟩
          ⟨y0, ε'.injective ((hτ γ _).trans (((congrArg γ hy).trans o).trans ((congrArg ε' (ov σ).2.2).trans hy).symm)), hy⟩)
      obtain ⟨z', a, b⟩ := l ((fx' z).1 fun a => ((ga_holds₂ (Qb p) S.Q T).1 ⊤ z).1 o' a trivial)
      obtain rfl := ε'.injective b
      exact (τ γ).symm_apply_eq.2 (Eq.symm a)
    have ha : ∀ z, r σ z = τ γ (T.af a z) := fun z => (τ γ).symm_apply_eq.1 (DFunLike.congr_fun ha z)
    have cj : ∀ v, w (κ γ (ρ σ v)) = w v := fun v => add_right_cancel (b := w a) (by
      rw [← ad, add_comm, ← ad]
      refine congrArg w (T.inj (RingEquiv.ext fun z => (τ γ).injective ?_))
      rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, ta, ← ha, ← ha, (ov σ).1.2.1])
    rw [c5, e, funext_iff]
    refine ⟨fun b v => ?_, fun b s => ?_⟩
    · obtain ⟨s, t⟩ := q2 (ρ σ v)
      rw [← cj v, ← t, k2]
      exact b s
    · obtain ⟨v, t⟩ := (ρ σ).surjective (q s)
      have := b v
      rwa [← cj v, t, k2] at this
  have dic : ∀ w, w ∈ W ↔ w ∘ q ∈ WeightOneMaps y π := fun w => (hW w).trans ⟨fun ⟨a, b, U, o, t⟩ => ⟨⟨a.comp q1, fun x x' => (congrArg w (map_mul q x x')).trans (b _ _), fun x n =>
      (congrArg w (q3.ge n)).trans (by simpa using b 1 1)⟩, by
      filter_upwards [eventually_algEquiv_apply_eq₂ (1 : GaloisGroupOverLine k u) y, ((o.inter go).preimage h.cont).mem_nhds (show π 1 ∈ (U : Set _) ∩ G1 from map_one π ▸ ⟨U.one_mem, G1.one_mem⟩)] with γ e n
      exact (key w b γ ⟨_, n.2⟩ rfl e).2 (t _ n.1)⟩, fun ⟨⟨a, b, _⟩, n⟩ => by
      have ad : ∀ x x', w (x * x') = w x + w x' := q2.forall₂.2 fun x x' => (congrArg w (map_mul q x x').symm).trans (b x x')
      obtain ⟨U, o, t⟩ := h.opn (fun σ e => (lf σ e).imp fun _ => And.left) (n.and (eventually_algEquiv_apply_eq₂ (1 : GaloisGroupOverLine k u) y))
      exact ⟨(q1.isClosedMap.isQuotientMap q1 q2).continuous_iff.2 a, ad, U, o, fun σ s => let ⟨γ, a, e⟩ := t σ s; (key w ad γ σ e a.2).1 a.1⟩⟩
  have dn : ∀ w ∈ WeightOneMaps y π, ∃ w' ∈ W, w = w' ∘ q := fun w o => by
    obtain ⟨l, -, e⟩ := CurveSurfaceGroup.as_lift q (.mk' (fun s => Multiplicative.ofAdd (w s)) o.1.2.1) q1 q2 (continuous_ofAdd.comp o.1.1) fun s n => o.1.2.2 s (q3.le n)
    have e : w = (fun a => (l a).toAdd) ∘ q := funext fun s => (e s).symm
    exact ⟨_, (dic _).2 (e ▸ o), e⟩
  have iv : ∀ w : S.Q → ℂ_[p], (w ∘ q) ∘ Function.surjInv q2 = w := fun w => funext fun a => congrArg w (Function.surjInv_eq q2 a)
  have up := hf_up ε (fun z => by
    choose j hj using fun x : (Qb p)⟮u, y⟯ => rg x x.2
    let j' : (Qb p)⟮u, y⟯ →+* T.KK := ⟨⟨⟨j, ε'.injective (by simp [hj])⟩, fun a b => ε'.injective (by simp [hj])⟩, ε'.injective (by simp [hj]), fun a b => ε'.injective (by simp [hj])⟩
    obtain ⟨P, a, b⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := (Qb p)⟮u, y⟯) z).isIntegral
    exact ⟨P.map j', a.map _, by rw [Polynomial.eval₂_map, show ε.toRingHom.comp j' = algebraMap _ F from RingHom.ext hj, b]⟩) u0
  rw [show ε u0 = u from hu] at up
  refine ⟨fun w => ε (ω (w ∘ Function.surjInv q2)), ⟨fun w o => ?_, fun w o w' o' e => ?_, fun z o => ?_⟩, fun w o => ?_⟩
  · obtain ⟨w, a, rfl⟩ := dn w o
    simp only [iv]
    exact ⟨(fx' _).1 (bj.1 a).1, (up _).2 (bj.1 a).2⟩
  · obtain ⟨w, a, rfl⟩ := dn w o
    obtain ⟨w', a', rfl⟩ := dn w' o'
    simp only [iv] at e
    rw [bj.2.1 a a' (ε'.injective e)]
  · obtain ⟨z, rfl⟩ := rg z o.1
    obtain ⟨w, a, rfl⟩ := bj.2.2 ⟨(fx' z).2 o.1, (up z).1 o.2⟩
    exact ⟨_, (dic w).1 a, by simp only [iv]; rfl⟩
  · obtain ⟨w, a, rfl⟩ := dn w o
    refine ⟨fun x => ⟨(dic _).1 ((nt w a).1 x).1, ?_⟩, fun b e => ?_⟩
    · simp only [show x • w ∘ q = (x • w) ∘ q from rfl, iv, ((nt w a).1 x).2, map_smul]
    have t : (w ∘ κ b) ∘ q = (w ∘ q) ∘ c b := funext fun s => congrArg w (k2 b s)
    have n : (w ∘ κ b) ∘ q ∈ WeightOneMaps y π := t ▸ ⟨⟨o.1.1.comp (c1 b), fun x x' => (congrArg (w ∘ q) (map_mul _ x x')).trans (o.1.2.1 _ _), fun x n => o.1.2.2 _ (c4 b x n)⟩, by
      have : Filter.Tendsto (fun γ : GaloisGroupOverLine k u => b⁻¹ * γ * b) (nhds 1) (nhds 1) := ((continuous_const.mul continuous_id).mul continuous_const).tendsto' 1 1 (by simp)
      refine (this.eventually o.2).mono fun γ n s s' l => ?_
      rw [map_mul, map_mul, map_inv, e, inv_one, one_mul, mul_one] at n
      exact n (c b s) (c b s') fun z => b.injective (by simp [c3, l])⟩
    refine ⟨_, n, (c5 b _ _ _).2 t, ?_⟩
    simp only [iv]
    rw [(nt w a).2 { τ b with commutes' := fun x => ε'.injective ((hτ b _).trans (((congrArg b (e1 x)).trans (h.2.2.2.1 b x)).trans (e ▸ (e1 x).symm))) } (κ b) (k1 b) (ta b)
      (ε'.injective ((hτ b _).trans (((congrArg b hu).trans (coveringGroup_apply_coordinate b)).trans hu.symm))) ((dic _).2 n)]
    exact hτ b _
end ProPGrothendieck.AbsoluteGenusZero.N
