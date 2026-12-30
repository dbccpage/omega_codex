import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Lines
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.KidaCongruence
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.SkewKernelRigidity
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenMatrix
noncomputable section
namespace ArtinSoluble.R.Red
open Setting Matrix Lines Charts
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A R κ : Type} [CommRing A] [CommRing R] [Algebra A R]
  {S S₁ : Set (Place p)} {L : D.Layer} {Q : Finset D.Probe} {t : Bool}

section
variable (X : Slice D) (S₁ R) [Algebra (IwasawaAlgebraOfT X S₁) R]

def θR : D.W →* R := (algebraMap (IwasawaAlgebraOfT X S₁) R).toMonoidHom.comp ((Units.coeHom _).comp (D.θtw X.toSliceRing (D.T S₁)))

variable {S₁} [IsFiniteZpModule p (D.T S₁)]

theorem isTw_base (hS : IsLevel D.K S₁) (hq : ∀ q : D.Probe, q.w ∉ S₁) :
    IsTw (IwasawaAlgebraOfT X S₁) ((TwistedRepOverT X S₁).base R) S₁ (θR R S₁ X) := by
  have e : ∀ g, TwistedRepOverT X S₁ g = Iwasawa.of X.Λbar (D.toT S₁ g) • D.V (D.θtw X.toSliceRing (D.T S₁)) g := fun _ => rfl
  refine ⟨(isRep_VT_of_pPlaces_subset X hS.pPlaces_subset).base R, hS, hq, fun g i j => ?_, fun g hg => ?_, fun q => ?_⟩
  · simp only [MatRep.map_apply, map_apply, e, Matrix.smul_apply, V_cK_eq_V_inv_neg, toT_cK_eq_inv, map_inv (D.toT S₁)]
  · rw [MatRep.map_apply, e, D.map_N _ hg, V_N _ _ hg, MonoidHom.map_one, one_smul]
    exact (algebraMap _ R).mapMatrix.map_one
  · rw [MatRep.map_apply, e, q.toT_eq_one_of_mem_decomposition (hq q) q.isDeep.isFrob.mem_D, V_K1 _ _ q.φ_mem_K1, MonoidHom.map_one, one_smul]
    exact diagonal_map (RingHom.map_zero _)

theorem simpleFor (hp : pPlaces p ⊆ S₁) {y : D.Pt X.toSliceRing} (hs : ∀ q ∈ Q, D.Simple y q)
    (hR : ∀ a, Iwasawa.push X.Λbar (D.TorusToGamma hp) a ∉ y.asIdeal → IsUnit (algebraMap (IwasawaAlgebraOfT X S₁) R a)) :
    SimpleFor (θR R S₁ X) Q := by
  intro q hq j hj
  have := hR ((D.θtw X.toSliceRing (D.T S₁) (D.ξ j q.φ)).1 - 1) (by simpa [θtw] using simple_iff.1 (hs q hq) j hj)
  rwa [RingHom.map_sub, RingHom.map_one] at this
end

theorem IsTw.twist {ρ : MatRep D.GK (ZMod p) R} {θ} (h : IsTw A ρ S₁ θ) (hL : L.IsAnticyclotomic₂) (η : L.Gal →* Rˣ)
    (k : S₁ ⊆ S) (hS : IsLevel D.K S) (good : ∀ w ∈ S \ S₁, D.Good w)
    (unr : ∀ g ∈ inertiaOff _ S, η (L.toGal g) = 1) : IsTw A (ρ.twist (η.comp L.toGal)) S θ where
  rep := (h.rep.mono k).twist (.of_isLocallyConstant ((isLocallyConstant_toGal L).comp fun a => (η a : R))) unr
  level := hS
  notMem q hq := q.not_good (good _ ⟨hq, h.notMem q⟩)
  polar g i j := by
    simp only [MatRep.twist_apply, Matrix.smul_apply, h.polar, MonoidHom.comp_apply, ← Layer.cGal_toGal, hL.cGal_eq,
      map_inv L.toGal]
  map_N g hg := by simp [h.map_N g hg, L.toGal_eq_one.2 (L.N_le hg)]
  map_φ q := by simp [h.map_φ, (L.toGal_eq_one (g := q.φK)).2 ((q.split_iff L).1 (q.split_of_isAnticyclotomic hL))]

variable (A S t L Q) (ρ : MatRep D.GK (ZMod p) R)

abbrev greenK : Matrix Q Q R := ρ.green A S (S \ (D.side t).P) (marksK Q) (baseFieldRows R Q)

abbrev greenL : Matrix (L.Places Q) (L.Places Q) R :=
  (up L ρ).green A S (S \ (D.side t).P) (marksL L Q) (layerRows L Q ρ)

def kernel (z w : D.Probe × L.Gal) : R :=
  greenL A S L {z.1, w.1} t ρ (⟨z.1, by simp⟩, z.2) (⟨w.1, by simp⟩, w.2)

variable {A S t L Q ρ} [CA.IsCNL A]

theorem IsTw.kernel_eq {θ} (h : IsTw A ρ S θ) (hQ : L.Splits Q) (hs : SimpleFor θ Q)
    (hΞ : IsUnit ((up L ρ).SelmerDeterminant A (D.side t) S)) (q r : Q) (a b : L.Gal) :
    kernel A S L t ρ (q, a) (r, b) = greenL A S L Q t ρ (q, a) (r, b) :=
  congrFun₂ ((h.lined_over_layer t hQ hs).green_comp hΞ (L.placesEmb (Q := {q.1, r.1}) (by simp [Finset.insert_subset_iff]))) _ _

variable [Field κ] [Algebra A κ]

theorem IsTw.shapiro [Algebra κ R] [IsScalarTower A κ R] {ρ : MatRep D.GK (ZMod p) κ} {θ θ'} (h : IsTw A ρ S₁ θ)
    {η : L.Gal →* Rˣ} {ρ' : MatRep D.GK (ZMod p) R} (e : ρ.base R = ρ') (h' : IsTw A (ρ'.twist (η.comp L.toGal)) S θ')
    (k : S₁ ⊆ S) (hQ : L.Splits Q) (hs : SimpleFor θ Q) (hs' : SimpleFor θ' Q)
    (hΞ : IsUnit ((up L ρ).SelmerDeterminant A (D.side t) S₁)) (hΞ' : IsUnit ((ρ'.twist (η.comp L.toGal)).SelmerDeterminant A (D.side t) S))
    (q r : Q) (a : L.Gal) :
    ∑ b, kernel A S₁ L t ρ (q, a) (r, a * b) • (η b : R) = greenK A S Q t (ρ'.twist (η.comp L.toGal)) q r := by
  subst e
  have rows : (fun q => algebraMap κ R ∘ baseFieldRows κ Q q) = baseFieldRows R Q := by ext q j; simp [Pi.single_apply]
  have := (h.above hQ).block_eq (A := A) (η := η.comp L.toGal) (S' := S) (Z' := S \ (D.side t).P)
    (G := greenK A S Q t ((ρ.base R).twist (η.comp L.toGal)))
    (fun x hx => by simp [L.toGal_eq_one.2 hx]) h.rep.unr (Set.diff_subset_diff_left k)
    (Set.diff_subset_diff_right ((D.side t).P_subset.trans h.level.pPlaces_subset))
    (by rw [rows]; exact (h'.linedK t hQ hs').lineSpace_eq_green hΞ') ((h.lined_over_layer t hQ hs).lineSpace_eq_green hΞ) (q, a) r
  simp only [Fintype.sum_prod_type_right, Finset.sum_ite_eq', Finset.mem_univ, if_true, MonoidHom.comp_apply,
    Layer.toGal_lift] at this
  rw [← Equiv.sum_comp (Equiv.mulLeft a)] at this
  rw [← (η a).mul_right_inj, this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [h.kernel_eq hQ hs hΞ]; simp

theorem IsTw.rich_greenKernel {ρ : MatRep D.GK (ZMod p) κ} {θ} (h : IsTw A ρ S θ) (hs : ∀ Q, SimpleFor θ Q)
    (hΞ : IsUnit (ρ.SelmerDeterminant A (D.side t) S)) {X : SliceRing p D.d} (near : D.Near (⊥ : D.Pt X) ρ) {F : D.Probe → D.Probe → κ}
    (hF : ∀ Q, L.Splits Q → ∀ q r : Q, F q r = greenK A S Q t ρ q r) : AltRigid.HasNonvanishingRows L.Splits F := by
  intro Q hQ n a ha
  have hl := h.linedK t hQ (hs Q)
  have ex : ∀ i, ∃ k ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes D.K (marksK Q)) (S \ (D.side t).P),
      ∀ r : Q, sf D.K (marksK Q) (baseFieldRows κ Q) k (.inl r) = a i r := fun i => by
    have := frame_mulVec_mem ∅ (greenK A S Q t ρ) fun r => a i r
    rw [← hl.lineSpace_eq_green hΞ] at this
    obtain ⟨k, hk, e⟩ := this
    exact ⟨k, hk, fun r => by rw [e]; exact congrFun (frame_mulVec_comp_chartCoordinate ∅ _ _) r⟩
  choose k hk hka using ex
  obtain ⟨x, 𝓕, gen, -⟩ := (memOpenSet_bot (D := D) (X := X)).exists_generic
  obtain ⟨q, split, new, det⟩ := gen.exists ((gen.split L).and ((gen.notMem (isPrimeSet_primes _ (marksK Q))).and
    (Filter.eventually_all.2 fun i => gen.detectK memOpenSet_bot near (h.level.toIsPrimeSet.union (isPrimeSet_primes _ _))
      (Submodule.mem_inf.1 (hk i)).1 (by
        rintro ⟨v, hv⟩
        obtain ⟨r, hr, ne⟩ := ha i
        exact ne (by rw [← hka i ⟨r, hr⟩, ← hv, hl.sf_coboundary_eq_zero]; rfl)))))
  have new' : ∀ r ∈ Q, q.w ∉ r.w.prime D.K := fun r hr e => new (Set.mem_iUnion.2 ⟨⟨r, hr⟩, e⟩)
  have hq : q ∉ Q := fun e => new' q e (Place.mem_prime_self _ _)
  have hQ' : L.Splits (insert q Q) := by
    refine ⟨?_, by simpa [split] using hQ.split⟩
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨⟨fun _ => trivial, fun r hr e => (new' r hr (Place.prime_eq_of_mem e ▸ Place.mem_prime_self _ _)).elim⟩,
      fun r hr => ⟨fun e => (new' r hr e).elim, hQ.distinct r hr⟩⟩
  refine ⟨q, hq, hQ', fun i => ?_⟩
  have mem : sf D.K (marksK (insert q Q)) (baseFieldRows κ _) (k i) ∈ graph ∅ (greenK A S (insert q Q) t ρ) := by
    rw [← (h.linedK t hQ' (hs _)).lineSpace_eq_green hΞ]
    have sub : primes D.K (marksK Q) ⊆ primes D.K (marksK (insert q Q)) :=
      Set.iUnion_mono' fun r : Q => ⟨⟨r, Finset.mem_insert_of_mem r.2⟩, subset_rfl⟩
    obtain ⟨k1, k2⟩ := Submodule.mem_inf.1 (hk i)
    exact Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨MatRep.cocycles_mono (Set.union_subset_union_right S sub) k1, k2⟩)
  have e := mem_graph'.1 mem ⟨q, Finset.mem_insert_self _ _⟩
  simp only [complementCoordinate_empty, chartCoordinate_empty, sf_inl_eq_dotProduct, sf_inr_eq_dotProduct, single_one_dotProduct, inK_frobenius, inK_tau, ← hF _ hQ'] at e hka
  rw [Finset.sum_coe_sort (insert q Q) fun r => F q r * k i r.τK 0, Finset.sum_insert hq,
    (hk i).1.unr q.τK ⟨q.w, fun e => e.elim (h.notMem q) new, q.isDeep.isTau.1.1⟩, Pi.zero_apply, mul_zero, zero_add] at e
  exact fun z => det i (e.trans ((Finset.sum_congr rfl fun r hr => by rw [hka i ⟨r, hr⟩]).trans z))

end ArtinSoluble.R.Red
