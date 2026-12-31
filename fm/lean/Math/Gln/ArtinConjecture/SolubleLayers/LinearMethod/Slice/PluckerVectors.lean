import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SpecialisationCompactness
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}
  {K : Type} [Field K]

def graphVec (c : K) (G : Matrix ι ι K) : (ι → ι ⊕ ι) → K := c • pluckerVector₂ (Matrix.fromRows 1 G)

theorem SliceMainTheorem.graphVec_eq (c : K) (G : Matrix ι ι K) : graphVec c G = c • pluckerVector₂ (frame ∅ G) := by
  rw [graphVec]; congr 2 <;> ext (i | i) j <;> simp

theorem graphVec_sel_eq_mul_pminor (c : K) (G : Matrix ι ι K) (J) : graphVec c G (sel J) = c * pminor G J := by
  rw [SliceMainTheorem.graphVec_eq, ← pluckerVector₂_frame_empty]; rfl

theorem mem_space_graphVec {c : K} (h : c ≠ 0) (G : Matrix ι ι K) (v) : v ∈ space (graphVec c G) ↔ v ∘ .inr = G.mulVec (v ∘ .inl) := by
  rw [SliceMainTheorem.graphVec_eq, space_smul_pluckerVector₂ (a := sel ∅) h.isUnit (by rw [pluckerVector₂_frame_self]; simp), colSpan_frame, Charts.mem_graph, chartCoordinate_empty, complementCoordinate_empty]

theorem finrank_flag {c : Bool → K} (h : ∀ t, c t ≠ 0) (P : G.Pair ι K) :
    Module.finrank K (LagrangianBundles.flag (fun t => graphVec (c t) (P t)) true) = Fintype.card ι + (G.diff P).rank := by
  let f (t) := (Matrix.fromRows 1 (P t) : Matrix (ι ⊕ ι) ι K).mulVecLin
  have ap (t x) : f t x = Sum.elim x ((P t).mulVec x) := by simp [f]
  have i (t) : Injective (f t) := LeftInverse.injective (g := (· ∘ .inl)) fun x => by simp [ap]
  have e (t) : space (graphVec (c t) (P t)) = LinearMap.range (f t) := Submodule.ext fun v => (mem_space_graphVec (h t) _ v).trans
    ⟨fun h => ⟨v ∘ .inl, by simp [ap, ← h]⟩, by rintro ⟨x, rfl⟩; simp [ap]⟩
  have k : (LinearMap.range (f false)).comap (f true) = LinearMap.ker (G.diff P).mulVecLin := by
    ext; simp [ap, Sum.elim_eq_iff, G.diff, sub_eq_zero, Matrix.sub_mulVec]
  have a := (LinearMap.range (f true)).finrank_sup_add_finrank_inf_eq (LinearMap.range (f false))
  have b := (G.diff P).mulVecLin.finrank_range_add_finrank_ker
  rw [← Submodule.map_comap_eq, ← (Submodule.equivMapOfInjective _ (i _) _).finrank_eq, k] at a
  simp only [LinearMap.finrank_range_of_inj (i _), Module.finrank_pi] at a b
  rw [LagrangianBundles.flag, e, e, Matrix.rank]; omega

theorem exists_graphVec {w : (ι → ι ⊕ ι) → K} (h : IsPluckerVector w) (n : w (sel ∅) ≠ 0) : ∃ G, w = graphVec (w (sel ∅)) G := 
  ⟨_, (h.eq_smul_chart n.isUnit).trans (SliceMainTheorem.graphVec_eq _ _).symm⟩

def lifts (F : LagrangianBundles.Forms D.toR K) (P : Ker D.toR K) : LagrangianBundles.Lifts D.toR K := fun L Q t => graphVec (F.lay L Q t ∅) (L.on Q (P t L))

theorem SliceMainTheorem.rank_le {P : Ker D.toR K} {L : D.Layer} (s : G.Can.Shape P L Q) : (G.diff fun t => L.on Q (P t L)).rank ≤ L.r :=
  (Charts.rank_le_iff _ _).2 fun a b => s.rank _ a b (by simp)

theorem solves_lifts {F : LagrangianBundles.Forms D.toR K} {P : Ker D.toR K} {L : D.Layer} {lam : ℤ_[p]ˣ} (s : G.Can.Shape P L Q)
    (lay : ∀ t J, F.lay L Q t J = F.lay L Q t ∅ * pminor (L.on Q (P t L)) J)
    (blk : L.Abelian → ∀ t (η : L.Gal →* K), ∃ c, ∀ J, ∑ g, F.blk L Q t J g * η g ^ LagrangianBundles.expOf lam L = c * pminor (L.block Q (P t L) η) J) :
    LagrangianBundles.Solves L Q F lam (lifts F P) := by
  let w : LagrangianBundles.Lifts D.toR K := fun L Q t => graphVec 1 (L.on Q (P t L))
  suffices h : LagrangianBundles.Solves L Q ⟨fun L Q t J => w L Q t (sel J), F.blk⟩ lam w by
    have le (L Q t) : space (lifts F P L Q t) ≤ space (w L Q t) := by simpa only [w, lifts, graphVec, one_smul] using LagrangianBundles.TorusRestriction.smul_le _ _
    have ge {L Q t} (n : lifts F P L Q t ≠ 0) : space (w L Q t) ≤ space (lifts F P L Q t) :=
      (LagrangianBundles.TorusRestriction.smul_le _ _).trans (LagrangianBundles.TorusRestriction.space_smul (left_ne_zero_of_smul n) _).ge
    exact ⟨⟨fun t => (isPlucker_pluckerVector₂ _).smul _, fun t J => (graphVec_sel_eq_mul_pminor ..).trans (lay t J).symm,
      (Submodule.finrank_mono (sup_le_sup (le L Q _) (le L Q _))).trans h.rank⟩, fun t u a v b => h.iso t u (le _ _ _ a) v (le _ _ _ b),
      fun t g a => congrArg (F.lay L Q t ∅ * ·) (mul_left_cancel₀ one_ne_zero (h.inv t g a)),
      fun t B k n v m => ge n (h.pull t B k (smul_ne_zero one_ne_zero (right_ne_zero_of_smul n)) v (le _ _ _ m)),
      fun t Q' k n J v m z => ge n (h.drop t Q' k (smul_ne_zero one_ne_zero (right_ne_zero_of_smul n))
        (J.imp fun _ n => mul_ne_zero one_ne_zero (right_ne_zero_of_mul n)) v (le _ _ _ m) z), fun ab t η v m => h.block ab t η v fun j => le _ _ _ (m j)⟩
  have m {L Q t v} : v ∈ space (w L Q t) ↔ ∀ z : L.Places Q, v (.inr z) = ∑ x : L.Places Q, P t L (z.1, z.2) (x.1, x.2) * v (.inl x) :=
    (mem_space_graphVec one_ne_zero _ v).trans funext_iff
  refine ⟨⟨fun t => (isPlucker_pluckerVector₂ _).smul _, fun _ _ => rfl, (finrank_flag (fun _ => one_ne_zero) _).trans_le (Nat.add_le_add_left (SliceMainTheorem.rank_le s) _)⟩,
    fun t u a v b => (s.skew t).form_eq_zero (fun _ => by simp) (mem_graph'.2 (m.1 a)) (mem_graph'.2 (m.1 b)), fun t g a => ?_,
    fun t B k _ v h => m.2 fun z => (m.1 h _).trans ?_, fun t Q' k _ _ v h n => m.2 fun z => (m.1 h _).trans ?_, fun ab t η v h J J' => ?_⟩
  · refine congrArg ((1 : K) * ·) (Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ((Equiv.refl Q).prodCongr (.mulLeft g⁻¹)) _))
    ext i j
    change Matrix.fromRows 1 _ (LagrangianBundles.two _ (a (LagrangianBundles.galMulPlaces g⁻¹ i))) j = Matrix.fromRows 1 _ (a (LagrangianBundles.galMulPlaces g⁻¹ i)) (LagrangianBundles.galMulPlaces g⁻¹ j)
    rcases a (LagrangianBundles.galMulPlaces g⁻¹ i) with x | x
    · simp [Matrix.one_apply, Prod.ext_iff, eq_inv_mul_iff_mul_eq]
    · simpa using s.inv t _ x.1.2 _ j.1.2 g x.2 (g⁻¹ * j.2)
  · simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => (Finset.sum_congr rfl fun g _ => ?_).trans (Finset.sum_fiberwise _ (R.Setting.Layer.res k) _)
    exact (congrArg (· * _) (s.push t B k _ z.1.2 _ q.2 z.2 g)).trans ((Finset.sum_mul ..).trans (Finset.sum_congr rfl (by simp +contextual)))
  · refine (Fintype.sum_of_injective (LagrangianBundles.placesInclusion k) (fun a b => by simp [Prod.ext_iff]) _ _ (fun x e => ?_) fun _ => by rfl).symm
    rw [n x fun m => e ⟨(⟨_, m⟩, x.2), rfl⟩, mul_zero]
  obtain ⟨c, hc⟩ := blk ab t η
  have : (Matrix.of fun k j => LagrangianBundles.project (.id K) η (v j) k) = frame ∅ (L.block Q (P t L) η) * Matrix.of fun q j => LagrangianBundles.project (.id K) η (v j) (.inl q) := by
    ext (q | q) j
    · simp [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.of_apply, frame_empty_inr, R.Setting.Layer.block, LagrangianBundles.project, RingHom.id_apply, Sum.map_inr, Sum.map_inl, m.1 (h j),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_))
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv ((Equiv.inv _).trans (.mulRight a)) _ _ fun g => ?_
    rw [← s.inv t q q.2 r r.2 g⁻¹ g a, inv_mul_cancel, show η g⁻¹ = η (g⁻¹ * a) * η a⁻¹ by rw [← map_mul, mul_inv_cancel_right]]
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]; ring
  simp only [this, pluckerVector₂_mul, RingHom.id_apply, hc, Pi.smul_apply, pluckerVector₂_frame_empty, smul_eq_mul]; ring

end ArtinSoluble.L.SliceTheory
