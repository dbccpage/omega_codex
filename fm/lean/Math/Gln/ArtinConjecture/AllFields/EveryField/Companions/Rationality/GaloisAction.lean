import Gln.ArtinConjecture.AllFields.EveryField.Companions.Rationality.Holomorphy
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Tilt.FixedFields
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.Companions₂.OrderRationality
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve Model)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers Pole)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {M : Model 𝔈 K} {𝒯 : Torus K} {t : Bool}
  {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ} {𝒱 : ArtinSoluble.L.Loc.Weight N} {I : Type}

open ArtinSoluble.L.Loc ArtinSoluble.L.Vec An.ClassicalWeights
open ArtinSoluble.C.Rec (CompletedUnramifiedField)
variable {f f' : GL (Fin N) K → Z2 p}

theorem IsRow.value (h : IsRow M t m 𝒱 f) (V : Vectors M 𝒱) {L : Type} [NormedField L] [CompleteSpace L] (τ : ℂ_[p] →+* L) (iso : ∀ a, ‖τ a‖ = ‖a‖) :
    ∀ᶠ y in Vec.far 𝔈 K ×ˢ 𝒯.E.near L, ∀ χ : Chars 𝒯.G ℂ_[p], 𝒯.S.Lifts χ y.1.χ → (∀ g, (y.2 g).1 = τ (χ g)) → (∀ σ ∈ cmType K t, 1 - 𝒱.low ≤ integerWeights y.1.χ σ) →
      ∀ α, τ (dilate (y.1.n / 2 : ℕ) (OrderRationality.vec (C := cp p) M t f · χ) α) = τ (V.u t 1 y.1.n y.1.χ) * 𝒯.E.val (τ.comp inc) (V.a 𝒯.S _ t ⟨f, h.mem⟩ α) y.2 := by
  let _ : NormedAlgebra ℂ_[p] L := { τ.toAlgebra with norm_smul_le := fun a b => (norm_mul (τ a) b).le.trans (by rw [iso]) }
  obtain ⟨Φ, n, eq⟩ := (show HasNebentypus₂ M 𝒱 1 ⟨f, h.mem⟩ from hasNebentypus_iff.2 h.neb).coef (ι := inc) fun _ => rfl
  rw [MonoidHom.comp_one] at n
  have P : IsPoint (τ.comp inc) := by simpa only [IsPoint, RingHom.comp_apply, iso] using isPoint_inc (p := p)
  filter_upwards [((Vec.eventually_far (𝔈 := 𝔈) (K := K) (P := fun x => IsAlg x.χ)).2 fun _ => ⟨0, fun _ _ k => k.isAlg⟩).prod_inl _,
    eventually_inf_principal.1 ((V.isVectors 𝒯.S _).value t ⟨f, h.mem⟩ L _ P (fun _ => rfl) 1 Unit 1 (fun _ => Φ) (fun _ => n.cc) (fun _ => n.eq)
      fun k => by rw [Fintype.sum_unique, ← eq]; exact (mul_one (τ _)).symm)] with y alg val χ l e w α
  have := val (fun u h => (e _).trans (congrArg τ (l u h))) ⟨alg, fun i => by linarith [w (M.emb (t, i)) (by simp [cmType])]⟩ α
  rw [Fintype.sum_unique, ← (T1.coef (F := M) alg w n.cc α).2, ← eq] at this
  refine .trans (congrArg τ ?_) ((mul_one (τ _)).symm.trans this)
  refine congrArg (fun φ : _ → ℂ_[p] => dilate _ (An.tt M t φ) α) (funext fun g => ?_)
  by_cases z : f g = 0
  · simp [quo, z]
  · rw [quo, l _ (supp_lat h.mem z).2]; rfl

variable (K) in
structure Aut where
  σ : ℂ_[p] ≃+* ℂ_[p]
  g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p
  iso : ∀ a, ‖σ a‖ = ‖a‖
  coe : ∀ a : PadicAlgCl p, σ a = g a
  fix : ∀ a ∈ CompletedUnramifiedField p K, σ a = a

theorem emb_mem (σ : Emb p K) (x) : embIn ℂ_[p] σ x ∈ CompletedUnramifiedField p K := subset_closure (Subring.subset_closure (.inl ⟨(IsScalarTower.toAlgHom ℚ_[p] _ _).comp σ, x, rfl⟩))

open PadicHodge in
theorem mem_wf {z : ℂ_[p]} (h : ∀ s : Aut K, s.σ z = z) : z ∈ CompletedUnramifiedField p K := by
  let F : Subfield ℂ_[p] := ⟨CompletedUnramifiedField p K, fun _ => ArtinSoluble.C.Rec.inv_mem_Wf⟩
  let E := (F.comap (algebraMap (PadicAlgCl p) ℂ_[p])).toIntermediateField (K := ℚ_[p]) fun x => emb_mem K.val (algebraMap _ _ x)
  have c (g) : Continuous (σC (p := p) g) := (AddMonoidHomClass.isometry_of_norm _ (norm_σC g)).continuous
  have k (g) (m : g ∈ E.fixingSubgroup) : σC g z = z := by
    refine h ⟨.ofBijective (σC g) ⟨RingHom.injective _, fun x => ⟨σC g⁻¹ x, ?_⟩⟩, g, norm_σC g, σC_coe g, ?_⟩
    · exact UniformSpace.Completion.ext' ((c g).comp (c g⁻¹)) continuous_id (by simp [σC_coe]) x
    refine Subring.topologicalClosure_minimal _ (t := (σC g).eqLocus (.id _)) (Subring.closure_le.2 fun x k => ?_) (isClosed_eq (c g) continuous_id)
    have int : IsIntegral (PadicAlgCl p) x := by
      obtain ⟨τ, a, rfl⟩ | ⟨n, n0, e⟩ := k
      · exact ((IsIntegral.of_finite ℚ_[p] a).map τ).tower_top
      · exact IsAlgebraic.isIntegral ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero _ n0.ne' (Fact.out : p.Prime).one_lt, by simp [e]⟩
    obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one (PadicAlgCl p) x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible int))
    exact (σC_coe g a).trans (congrArg _ (m ⟨a, Subring.le_topologicalClosure _ (Subring.subset_closure k)⟩))
  refine (Subring.isClosed_topologicalClosure _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨r, h0, hr⟩ := exists_pos_mul_lt hε ((p : ℝ) ^ p)
  obtain ⟨b, hb, hz⟩ := axC E.fixingSubgroup z r h0 fun g hg => by simpa [k g hg] using h0.le
  exact ⟨b, (InfiniteGalois.fixedField_fixingSubgroup E).le fun g => hb g g.2, by rw [dist_eq_norm]; exact hz.trans_lt hr⟩

namespace Aut
variable (s : Aut K) {G : Type} [CommGroup G] [TopologicalSpace G]
theorem cont : Continuous s.σ := (AddMonoidHomClass.isometry_of_norm _ s.iso).continuous
def act (χ : G →ₜ* ℂ_[p]ˣ) : G →ₜ* ℂ_[p]ˣ := .comp ⟨Units.map s.σ.toMonoidHom, Continuous.units_map _ s.cont⟩ χ
theorem val (χ : G →ₜ* ℂ_[p]ˣ) (g) : (s.act χ g).1 = s.σ (χ g) := rfl
theorem sub_one (a) : ‖s.σ a - 1‖ = ‖a - 1‖ := by rw [← s.iso (a - 1), map_sub, map_one]
theorem wt_act {χ : Kˣ →ₜ* ℂ_[p]ˣ} {τ : Emb p K} {k : ℤ} (h : L.wt χ τ = k) : L.wt (s.act χ) τ = k := by
  rw [← map_intCast s.σ.toRingHom, ← h]
  refine .trans (congrArg _ (AlgHom.ext fun x => ?_)) (wt_map_gal χ s.σ.toRingHom s.cont s.g s.coe (η := s.act χ) (fun _ => rfl) τ)
  exact (algebraMap _ ℂ_[p]).injective ((s.fix _ (emb_mem τ x)).symm.trans (s.coe (τ x)))

variable (𝔈) in
theorem far : ∃ c, Tendsto (fun x : Vec.Pt K => ⟨x.n, c * x.η, s.act x.χ⟩) (Vec.far 𝔈 K) (Vec.far 𝔈 K) := by
  obtain ⟨c, e⟩ : ∃ c : ℤ_[p]ˣ, ∀ a, s.g (Blk.Tilt.ee 𝔈.toRoots a) = Blk.Tilt.ee 𝔈.toRoots (c.1 * a) := ⟨_, Blk.Tilt.gal_rootOfUnityChar _ _⟩
  refine ⟨c, tendsto_iff_eventually.2 fun P h => Vec.eventually_far.2 fun j => (Vec.eventually_far.1 h j).imp fun n h x l k => ?_⟩
  have w : integerWeights (s.act x.χ) = integerWeights x.χ := funext fun σ => integerWeights_eq_of_wt_eq (s.wt_act (k.isAlg σ))
  refine h _ l ⟨k.even, fun σ => (s.wt_act (k.isAlg σ)).trans (by rw [w]), fun u m => ?_, fun u m => (s.sub_one _).trans_lt (k.pro u m)⟩
  refine .trans ?_ ((congrArg s.σ (k.sm_eq u m)).trans ((s.coe _).trans (congrArg _ ((e _).trans (congrArg (Blk.Tilt.ee 𝔈.toRoots) (by push_cast; ring))))))
  change (s.act x.χ u / algHom (integerWeights (s.act x.χ)) u).1 = s.σ (x.χ u / algHom _ u).1
  simp only [Units.val_div_eq_div_val, w, val, map_div₀, algHom_apply, map_prod, map_zpow₀, s.fix _ (emb_mem _ _)]

theorem hol {φ : Chars 𝒯.G ℂ_[p] → ℂ_[p]} (h : An.HolOn (𝒯.hyp t (cp p) m) φ) : An.HolOn (𝒯.hyp t (cp p) m) fun χ => s.σ.symm (φ (s.act χ)) := fun U le a ε pos => by
  obtain ⟨b, k⟩ := h (s.act '' U) (Set.image_subset_iff.2 fun χ m σ o => s.wt_act (χ := χ.comp 𝒯.S.π) (le m σ o))
    ⟨by simpa only [Set.forall_mem_image, val, s.iso] using a.bdd, by simpa only [Set.forall_mem_image, val, s.sub_one] using a.equi⟩ ε pos
  refine ⟨b.mapRange s.σ.symm (map_zero _), fun χ m => le_of_eq_of_le ?_ (k _ ⟨χ, m, rfl⟩)⟩
  rw [← s.iso, Chars.poly, Finsupp.sum_mapRange_index fun _ => smul_zero _]
  simp [Chars.poly, Finsupp.sum, val]

theorem cross (h : IsRow M t m 𝒱 f) (h' : IsRow M t m 𝒱 f') (α β) : ∀ χ ∈ 𝒯.hyp t (cp p) m,
    s.σ.symm (OrderRationality.vec (C := cp p) M t f α (s.act χ)) * OrderRationality.vec M t f' β χ = OrderRationality.vec M t f α χ * s.σ.symm (OrderRationality.vec (C := cp p) M t f' β (s.act χ)) := by
  obtain ⟨V⟩ := Vec.nonempty_vectors Fact.out M 𝒱
  obtain ⟨c, T⟩ := s.far 𝔈
  replace T := T.prodMap (tendsto_id (x := 𝒯.E.near ℂ_[p]))
  have iso (a) : ‖s.σ.symm.toRingHom a‖ = ‖a‖ := by rw [← s.iso]; simp
  have fix : s.σ.symm.toRingHom.comp inc = inc := RingHom.ext fun z => s.σ.symm_apply_eq.2 (s.fix _ (emb_mem K.val (ofUnramifiedQuadraticIntegers M z))).symm
  refine Torus.eqOn_of_far (𝔈 := 𝔈) ((s.hol (h.hol α)).mul (h'.hol β)) ((h.hol α).mul (s.hol (h'.hol β))) <|
    .filter_mono ((Torus.far_le h.pos).trans inf_le_left) (eventually_inf_principal.2 (eventually_inf_principal.2 ?_))
  filter_upwards [h.value V (.id _) fun _ => rfl, h'.value V (.id _) fun _ => rfl, T.eventually (h.value V _ iso), T.eventually (h'.value V _ iso),
    ((Vec.eventually_far (𝔈 := 𝔈) (K := K) (P := fun x => IsAlg x.χ)).2 fun _ => ⟨0, fun _ _ k => k.isAlg⟩).prod_inl _] with ⟨x, χ⟩ a a' b b' alg l w
  have l' : 𝒯.S.Lifts (s.act χ) (s.act x.χ) := fun u m => congrArg s.σ (l u m)
  have w' (σ m) := (w.2 σ m).trans (integerWeights_eq_of_wt_eq (s.wt_act (alg σ))).ge
  have su (n : ℤ) : Function.Surjective (scalePole (p := p) (ι := M.Idx N) n) := by
    exact GroupRingFactorisation.scalePole_surj n
  obtain ⟨α, rfl⟩ := su (-(2 * (x.n / 2 : ℕ))) α
  obtain ⟨β, rfl⟩ := su (-(2 * (x.n / 2 : ℕ))) β
  have e (g) : (χ g).1 = s.σ.symm (s.act χ g) := (s.σ.symm_apply_apply _).symm
  refine (congrArg₂ _ (b _ l' e w' α) (a' χ l (fun _ => rfl) w.2 β)).trans (.trans ?_ (congrArg₂ _ (a χ l (fun _ => rfl) w.2 α) (b' _ l' e w' β)).symm)
  simp only [fix, RingHom.id_comp, Prod.map, id]
  ring
end Aut

theorem ratio_mem' (h : IsRow M t m 𝒱 f) (h' : IsRow M t m 𝒱 f') {χ} (mem : χ ∈ 𝒯.hyp t (cp p) m) (rat : ∀ g, (χ g).1 ∈ CompletedUnramifiedIntegers p K) (α β) :
    OrderRationality.vec M t f α χ / OrderRationality.vec M t f' β χ ∈ CompletedUnramifiedField p K := mem_wf fun s => by
  have e := s.cross h h' α β χ mem
  rw [show s.act χ = χ from DFunLike.ext _ _ fun g => Units.ext (s.fix _ (rat g).1)] at e
  by_cases z : OrderRationality.vec M t f' β χ = 0
  · rw [z, div_zero, map_zero]
  rwa [eq_comm, ← s.σ.symm_apply_eq, map_div₀, div_eq_div_iff ((map_ne_zero _).2 z) z]

end ArtinAllFields.EF.Companions₂.OrderRationality
