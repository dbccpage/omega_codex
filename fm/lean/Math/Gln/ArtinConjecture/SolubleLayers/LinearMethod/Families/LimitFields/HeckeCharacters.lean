import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.TateWeightFormula
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HodgeTateWeights
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
noncomputable section
namespace ArtinSoluble.L.Fam.Hecke
open Filter Topology NumberField
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] (B : Z.Base p)

theorem isChar_of {H : Subgroup (PadicAbsoluteGaloisGroup₂ p)} {μ : PadicAbsoluteGaloisGroup₂ p → (Qp p)ˣ} {f : H → ℂ_[p]} (c : Continuous f) (m : ∀ a b, f (a * b) = f a * f b)
    (e : ∀ s : H, algebraMap (Qp p) ℂ_[p] (μ s) = f s) : P.IsChar H μ ∧ ∃ φ : H →ₜ* (Qp p)ˣ, ∀ s, φ s = μ s := by
  have c : Continuous fun s : H => μ s := ((algebraMap_isometry (Qp p) ℂ_[p]).isEmbedding.comp Units.isEmbedding_val₀).continuous_iff.2
    (c.congr fun s => (e s).symm)
  have m : ∀ a b : H, μ (a * b : H) = μ a * μ b := fun a b => Units.ext ((algebraMap (Qp p) ℂ_[p]).injective (by
    rw [Units.val_mul, map_mul, e, e, e, m]))
  exact ⟨⟨fun a ha b hb => m ⟨a, ha⟩ ⟨b, hb⟩, continuousOn_iff_continuous_restrict.2 (Units.continuous_val.comp c)⟩, ⟨.mk' _ m, c⟩, fun _ => rfl⟩

set_option maxHeartbeats 600000 in
open ArtinSoluble.C.Rec.ClassFieldTheory₂ in
theorem wt_onUnits (φ : K.fixingSubgroup →ₜ* ℂ_[p]ˣ) {μ : PadicAbsoluteGaloisGroup₂ p → (Qp p)ˣ} (e : ∀ s : K.fixingSubgroup, algebraMap (Qp p) ℂ_[p] (μ s) = φ s)
    {k : PadicAbsoluteGaloisGroup₂ p → ℤ} (w : ∀ s, P.wt μ s = k s) (s : PadicAbsoluteGaloisGroup₂ p) : wt (onUnits φ) (s.toAlgHom.comp K.val) = k s := by
  obtain ⟨h, ψ, hψ⟩ := isChar_of (f := fun s => φ s) (Units.continuous_val.comp φ.continuous) (by simp) e
  obtain ⟨X⟩ : Nonempty (ArtinSoluble.C.Rec.Model K) := inferInstance
  obtain ⟨c, hc, -⟩ := X.tate_weight_formula h
  obtain ⟨l, rfl⟩ := (Function.factorsThrough_iff (f := ArtinSoluble.C.Rec.emb K) k).1 fun a b q => Int.cast_injective (α := Qp p) (by
    rw [← w, ← w, hc, hc, show embeddingOfGalois K a = embeddingOfGalois K b from toEmb.injective q])
  have := (X.eventually_eq_algebraicCharacterUnits_iff h (r := onUnits ψ) (k := l) fun g a m =>
    (onUnits_eq ψ ((ClassFieldTheory₃.Model.artin_eq_iff ⟨X.x, X.e, X.emb, X.eq⟩).2 (X.mem_R.1 m))).trans (hψ g)).2 w
  have q : ArtinSoluble.C.Rec.emb K s = toEmb (embeddingOfGalois K s) := rfl
  rw [Function.comp_apply, q]
  refine (wt_eq_int_iff (onUnits φ) fun τ => l (toEmb τ)).2 (this.mono fun u q => ?_) (embeddingOfGalois K s)
  refine .trans ?_ (congrArg _ (algebraicCharacterUnits_val l u))
  rw [← q, onUnits_apply, onUnits_apply, hψ, e]

theorem wt_of_isAlg {G : Subgroup GQ} {χ : GQ → ℂ_[p]} {k : GQ → ℤ} (h : ArtinSoluble.C.IsAlg B G χ k) (g : GQ) (φ : K.fixingSubgroup →ₜ* ℂ_[p]ˣ)
    {n : ℕ} (n0 : 0 < n) (e : ∀ s : K.fixingSubgroup, B.loc g s ∈ G → χ (B.loc g s) ^ n = (φ s : ℂ_[p]) ^ n) (s : PadicAbsoluteGaloisGroup₂ p) :
    wt (onUnits φ) (s.toAlgHom.comp K.val) = k (g * B.loc g s) := by
  obtain ⟨μ, hμ, w⟩ := h.wt
  let H := G.comap (B.locHom g).toMonoidHom
  have o : IsOpen (H : Set (PadicAbsoluteGaloisGroup₂ p)) := (Z.PadicHeckeCharacter.isAlg_iff.1 h).1.preimage (B.locHom g).continuous
  have := H.quotient_finite_of_isOpen o
  have : ∀ s (m : s ∈ K.fixingSubgroup), ∃ u : (Qp p)ˣ, algebraMap (Qp p) ℂ_[p] u = φ ⟨s, m⟩ := fun s m => by
    obtain ⟨N, N0, -, hN⟩ := H.exists_pow_mem_of_index_ne_zero H.index_ne_zero_of_finite s
    have i : IsIntegral (Qp p) (φ ⟨s, m⟩ : ℂ_[p]) := .of_pow N0 (.of_pow n0 (by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, ← e ((⟨s, m⟩ : K.fixingSubgroup) ^ N) hN, ← hμ _ (by exact hN)]; exact (isIntegral_algebraMap (R := Qp p) (A := ℂ_[p])).pow n))
    obtain ⟨a, q⟩ := minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i))
    exact ⟨.mk0 a fun z => (φ _).ne_zero (q.symm.trans (by rw [z, map_zero])), q⟩
  choose! ν hν using this
  obtain ⟨α, rfl, av, -⟩ := h
  have c1 := (isChar_of (μ := ν) (f := fun s => φ s) (Units.continuous_val.comp φ.continuous) (by simp) fun s => hν s s.2).1
  have c2 := (isChar_of (H := H) (μ := μ ∘ B.loc g) (f := fun s => χ (B.locHom g s))
    (av.char.cont.comp_continuous ((B.locHom g).continuous.comp continuous_subtype_val) (·.2))
    (fun a b => by rw [Subgroup.coe_mul, map_mul]; exact av.char.mul _ a.2 _ b.2) fun s => hμ _ s.2).1
  refine wt_onUnits φ (μ := ν) (fun s => hν s s.2) (k := fun s => k (g * B.loc g s))
    (fun s => mul_left_cancel₀ (a := ((n : ℤ) : Qp p)) (by simpa using n0.ne') ?_) s
  rw [← w, ← P.wt_zpow K.fixingSubgroup_isOpen c1, ← P.wt_zpow o c2]
  refine P.wt_congr (H := K.fixingSubgroup ⊓ H) (K.fixingSubgroup_isOpen.inter o) fun s m => Units.ext ((algebraMap (Qp p) ℂ_[p]).injective ?_)
  simp only [zpow_natCast, Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
  rw [hν s m.1, ← e ⟨s, m.1⟩ m.2, ← hμ _ (by exact m.2)]; rfl

section
open ArtinSoluble.C.Zeta (grp pl ord)
variable {A : Type} [CommGroup A] [TopologicalSpace A] (F : IntermediateField ℚ Qb) [NumberField F] {χ : GQ → A}

theorem exists_symbol {g : GQ} (hK : ∀ s, s ∈ K.fixingSubgroup ↔ B.loc g s ∈ grp F) {x : Fˣ} {u : Kˣ} (h : B.emb g x.1 = u.1) :
    ∃ s : K.fixingSubgroup, artin K u = QuotientGroup.mk s ∧ B.loc g s = ArtinSoluble.C.Zeta.art F (B.inducedPlace g) x := by
  obtain ⟨d, m⟩ := (ArtinSoluble.C.Zeta.isArt F).mem (B.inducedPlace g) x
  obtain ⟨s, q⟩ := (B.mem_D_inducedPlace g).1 d
  obtain ⟨e, E⟩ := ClassFieldsTheory.LT.exists_emb (y := ArtinSoluble.C.Zeta.ArtinReciprocity.pt F (B.inducedPlace g)) (B.ind_inducedPlace g)
  let X : ClassFieldTheory₃.Model K (B.emb g) := ⟨_, e, E, Subgroup.ext fun s => by
    rw [hK, LarsenPink.mem_localGaloisSubgroup_iff (B.ind_inducedPlace g), ← B.loc_eq_res]; rfl⟩
  refine ⟨⟨s, (hK s).2 (q ▸ m)⟩, X.artin_eq_iff.2 ⟨_, q.symm.trans (congrFun (B.loc_eq_res g) s), ?_⟩, q⟩
  exact (congrArg (e ∘ Units.val) (ArtinSoluble.C.Zeta.ArtinReciprocity.localReciprocity_lift F (B.inducedPlace g) x)).trans ((E.2.2 x.1).trans h)

theorem apply_loc_art [T2Space A] {S} (c : Z.IsChar (grp F) S χ) {g : GQ} (hK : ∀ s, s ∈ K.fixingSubgroup ↔ B.loc g s ∈ grp F) {x : Fˣ} {u : Kˣ}
    (h : B.emb g x.1 = u.1) : χ (B.loc g (art K u)) = χ (ArtinSoluble.C.Zeta.art F (B.inducedPlace g) x) := by
  obtain ⟨s, a, e⟩ := exists_symbol B F hK h
  rw [← e]
  exact onUnits_eq ⟨.mk' (fun s => χ (B.locHom g s)) fun a b => by rw [Subgroup.coe_mul, map_mul]; exact c.mul _ ((hK _).1 a.2) _ ((hK _).1 b.2),
    by exact c.cont.comp_continuous (f := fun s : K.fixingSubgroup => B.locHom g s) ((B.locHom g).continuous.comp continuous_subtype_val) fun s => (hK _).1 s.2⟩ a

def primeUnit₄ (K : PField p) : Kˣ := .mk0 p (Nat.cast_ne_zero.2 hp.out.ne_zero)

theorem totallyComplex (le : grp F ≤ B.E) : IsTotallyComplex F := ⟨fun w => InfinitePlace.isComplex_iff.2 fun r => by
  obtain ⟨g, e⟩ := ArtinSoluble.C.Zeta.emb_onto F w.embedding
  refine B.imaginary ?_
  simpa [mul_assoc] using (Subgroup.normal_of_index_eq_two B.index).conj_mem _ (@le (g⁻¹ * Qb.conj * g) fun x => g.symm_apply_eq.2
    (Qb.toC.injective (DFunLike.congr_fun ((Z.PadicHeckeCharacter.emb_conj g).symm.trans (ComplexEmbedding.isReal_iff.1 (e ▸ r))) x))) g⟩

theorem prod_loc_artin_eq_one [Finite A] [DiscreteTopology A] {G : Subgroup GQ} (o : IsOpen (G : Set GQ)) (le : G ≤ B.E) (c : Z.IsChar G {v | v.char = p} χ)
    {ι : Type} [Fintype ι] (K : ι → PField p) [∀ i, FiniteDimensional ℚ_[p] (K i)] (g : ι → GQ)
    (hK : ∀ i s, s ∈ (K i).fixingSubgroup ↔ B.loc (g i) s ∈ G) (sur : ∀ w : QPlace, w.char = p → ∃ i, w ∈ Z.primeOf G (B.inducedPlace (g i)))
    (inj : ∀ i j, B.inducedPlace (g j) ∈ Z.primeOf G (B.inducedPlace (g i)) → i = j) (fin : Z.IsFinitePlaceSet G {v | v.char = p}) :
    ∏ i, χ (B.loc (g i) (art (K i) (primeUnit₄ _))) = 1 := by
  classical
  obtain ⟨F, _, rfl⟩ := ArtinSoluble.C.Zeta.exists_field o
  have := totallyComplex B F le
  obtain ⟨r, hr⟩ := ((ArtinSoluble.C.Zeta.isArt F).recip A).glob _ χ fin c
  let x : Fˣ := .mk0 p (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have pe : ∀ {v w}, pl F v = pl F w ↔ w ∈ Z.primeOf (grp F) v := by intro v w; rw [ArtinSoluble.C.Zeta.place_eq_iff_exists_smul]; rfl
  rw [← r.prod x, finprod_eq_prod_of_mulSupport_subset (s := Finset.univ.image fun i => pl F (B.inducedPlace (g i))),
    Finset.prod_image fun i _ j _ e => inj i j (pe.1 e)]
  · exact Finset.prod_congr rfl fun i _ => (apply_loc_art B F c (hK i) (by simp [x, primeUnit₄])).trans (hr _ x)
  intro v n
  obtain ⟨w, m, rfl⟩ : v ∈ pl F '' {v | v.char = p} := by
    by_contra h
    obtain ⟨w, rfl⟩ := ArtinSoluble.C.Zeta.place_surjective_of_field (F := F) v
    have : (pl F w).valuation F p = 1 := by
      rw [← map_natCast (algebraMap (𝓞 F) F), IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
      refine fun m => h ⟨w, (Nat.prime_dvd_prime_iff_eq w.char_prime hp.out).1 ((w.natCast_mem_iff p).1 ?_), rfl⟩
      exact (congrArg (· ∈ w.ideal) (map_natCast _ p)).mp (Ideal.mem_comap.1 m)
    exact n (by simp [r.unr _ h, ord, x, this])
  simpa [pe] using sur w m
end

end ArtinSoluble.L.Fam.Hecke
