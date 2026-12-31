import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Arc
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Level
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Restriction
import Gln.ArtinConjecture.AllFields.GaloisPoints.TameGenerators
import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev} (σ : Site Th n A S)
namespace GramDeterminants
variable {B : Type} [CommRing B]

scoped instance normal : ((pKer S).subgroupOf F.G).Normal := ⟨fun _ h g => conj_mem_pKer g.2 h⟩
variable (S) in
def toG := QuotientGroup.mk' ((pKer S).subgroupOf F.G)
theorem toG_eq_iff_mem_pKer {g h : F.G} : toG S g = toG S h ↔ (g : 𝔾 p)⁻¹ * h ∈ pKer S := QuotientGroup.eq

theorem y_congr {g h : F.G} (e : toG S g = toG S h) : (σ.𝒜.P.x g).y = (σ.𝒜.P.x h).y := by
  have := congrArg El.y (σ.isLocPt.mul g (g⁻¹ * h))
  rwa [groupMul_y_eq_algebraMul, y_of_pKer σ.isLocPt (g := g⁻¹ * h) (toG_eq_iff_mem_pKer.1 e), orderMul_one, mul_inv_cancel_left, eq_comm] at this

theorem map_flat (f : R →+* B) (t : Fin (n + 1) → R) (y) : (flat t y).map f = flat (f ∘ t) (y.map f) := by
  rw [flat, map_toMat, Function.comp_update, map_one, flat]

def IsRep (f : σ.𝒜.A →+* R) (x : ConeRepresentation (n + 1) F.G R) : Prop := ∀ g, (x g).m = (flat σ.𝒜.P.t (σ.𝒜.P.x g).y).map f

theorem exists_rep (f : σ.𝒜.A →+* R) (h : f (σ.𝒜.P.t (.last n)) = 0) : ∃ x, IsRep σ f x := by
  obtain ⟨φ, e⟩ := exists_flat σ.𝒜.P.t rfl
  exact ⟨⟨⟨fun g => Cone.map f h (φ (Ot.of _ (σ.𝒜.P.x g).y)), by simp [σ.isLocPt.one]⟩, fun g h => by simp [σ.isLocPt.mul]⟩,
    fun g => by simp [e]⟩

theorem der_prod {ι : Type} (ξ : Derivation ℤ R R) (s : Finset ι) (f : ι → R) (h : ∀ i, ξ (f i) = 0) : ξ (∏ i ∈ s, f i) = 0 :=
  Finset.prod_induction f (ξ · = 0) (fun a b x y => by simp [x, y]) (by simp) fun i _ => h i

theorem der_flat (ξ : Derivation ℤ R R) {t : Fin (n + 1) → R} (h : ∀ j, j ≠ .last n → ξ (t j) = 0) (y : Mat (n + 1) R) (i l) :
    ξ (flat t y i l) = flat t (y.map ξ) i l := by
  have : ξ (wt (Function.update t (.last n) 1) i l) = 0 := der_prod ξ _ _ fun j => by
    rw [Function.update_apply]; split_ifs <;> simp [*]
  simp [flat, toMat_apply, this]

def fac (i l : Fin (n + 2)) : σ.𝒜.A := wt (Function.update σ.𝒜.P.t (.last n) 1) i l

theorem fac_notMem (i l) : fac σ i l ∉ σ.ideal p := by
  have := σ.isPrime (c := p) (.inl rfl)
  rw [← Ideal.mem_primeCompl_iff, fac, wt]
  refine prod_mem fun j _ => ?_
  rw [Function.update_apply]; split_ifs with _ h
  exacts [one_mem _, by obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 h; exact σ.notMem_ideal.2.2.2 k, one_mem _]

theorem t_mem : σ.𝒜.P.t (.last n) ∈ σ.ideal c := Ideal.subset_span (by simp)
theorem c_mem : (c : σ.𝒜.A) ∈ σ.ideal c := Ideal.subset_span (by simp)
theorem ideal_le {J : Ideal σ.𝒜.A} (a : (c : σ.𝒜.A) ∈ J) (b : σ.𝒜.P.t (.last n) ∈ J) : σ.ideal c ≤ J :=
  Ideal.span_le.2 (Set.pair_subset a b)
theorem ideal_le_p (hc : c = p ∨ c = 0) : σ.ideal c ≤ σ.ideal p :=
  ideal_le σ (by rcases hc with h | h <;> simp [h, c_mem]) (t_mem σ)

structure Quo (c : ℕ) : Type 1 where
  {B : Type}
  [ring : CommRing B]
  [dom : IsDomain B]
  π : σ.𝒜.A →+* B
  hc : c = p ∨ c = 0
  surj : Function.Surjective π
  ker : ∀ {s}, π s = 0 ↔ s ∈ σ.ideal c
  x : ConeRepresentation (n + 1) F.G B
  rep : IsRep σ π x
attribute [instance] Quo.ring Quo.dom

theorem nonempty_quo (hc : c = p ∨ c = 0) : Nonempty (Quo σ c) :=
  have := σ.isPrime hc
  let ⟨x, h⟩ := exists_rep σ (Ideal.Quotient.mk (σ.ideal c)) (Ideal.Quotient.eq_zero_iff_mem.2 (t_mem σ))
  ⟨⟨_, hc, Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_mem, x, h⟩⟩

variable {σ}

theorem IsRep.push {f : σ.𝒜.A →+* R} {f' : σ.𝒜.A →+* B} {x x'} (h : IsRep σ f x) (h' : IsRep σ f' x') (g : R →+* B)
    (e : ∀ s, g (f s) = f' s) : x.push g = x' := by ext a; simp [h a, h' a, e]

theorem IsRep.congr {f : σ.𝒜.A →+* R} {x} (r : IsRep σ f x) {g h : F.G} (e : toG S g = toG S h) : x g = x h := by
  ext1; rw [r, r, y_congr σ e]

theorem Quo.lift (V : Quo σ c) (f : σ.𝒜.A →+* R) (h : σ.ideal c ≤ RingHom.ker f) : ∃ g : V.B →+* R, ∀ s, g (V.π s) = f s :=
  ⟨V.π.liftOfSurjective V.surj ⟨f, fun _ a => h (V.ker.1 a)⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩

def Quo.tame (V : Quo σ c) : Fields V.B where
  S.carrier := {ξ | (∀ j, ξ (V.π (σ.𝒜.P.t j)) = 0) ∧
    ∀ v, Wild v → ∀ g ∈ Dec v, ∀ a ∈ (σ.𝒜.P.trivialityIdeal g).map V.π, ξ a ∈ (σ.𝒜.P.trivialityIdeal g).map V.π}
  S.zero_mem' := by simp
  S.add_mem' a b := ⟨fun j => by simp [a.1, b.1], fun v w g d x m => add_mem (a.2 v w g d x m) (b.2 v w g d x m)⟩
  S.smul_mem' r _ a := ⟨fun j => by simp [a.1], fun v w g d x m => Ideal.mul_mem_left _ r (a.2 v w g d x m)⟩
  lie_mem _ a _ b := ⟨fun j => by simp [Derivation.commutator_apply, a.1, b.1],
    fun v w g d x m => sub_mem (a.2 v w g d _ (b.2 v w g d x m)) (b.2 v w g d _ (a.2 v w g d x m))⟩

theorem Quo.entry (V : Quo σ c) (g i l) : (V.x g).m i l = V.π (fac σ i l) * V.π ((σ.𝒜.P.x g).y i l) := by
  rw [V.rep, ← map_mul]; rfl

theorem Quo.der_entry (V : Quo σ c) {ξ} (h : ξ ∈ V.tame.S) (g i l) :
    ξ ((V.x g).m i l) = V.π (fac σ i l) * ξ (V.π ((σ.𝒜.P.x g).y i l)) := by
  rw [V.rep, map_flat, der_flat ξ (t := V.π ∘ σ.𝒜.P.t) fun j _ => h.1 j, fac, map_wt, Function.comp_update, map_one]; rfl

theorem dies_map_eq_map_dies (P : GPt F n R) (f : R →+* B) (g) : (P.map f).trivialityIdeal g = (P.trivialityIdeal g).map f := by
  have this (i k) : f (((P.x g).y - 1) i k) = (((P.map f).x g).y - 1) i k := by simp [Matrix.one_apply]
  rw [GPt.trivialityIdeal, GPt.trivialityIdeal, Ideal.map_span]; congr 1; ext r
  exact ⟨fun ⟨i, k, e⟩ => ⟨_, ⟨i, k, rfl⟩, (this i k).trans e⟩, by rintro ⟨_, ⟨i, k, rfl⟩, rfl⟩; exact ⟨i, k, (this i k).symm⟩⟩

theorem Quo.exists_tame (V : Quo σ c) {ξ} (h : (upt (n + 1) (.std F A) S).IsTame ξ) :
    ∃ ξ' ∈ V.tame.S, ∀ a, ξ' (V.π (σ.𝒜.ι a)) = V.π (σ.𝒜.ι (ξ a)) := by
  obtain ⟨η, e⟩ := σ.exists_extend ξ
  have t (j) : η (σ.𝒜.P.t j) = 0 := (e _).trans (by rw [h.t, map_zero])
  obtain ⟨ξ', e'⟩ : ∃ ξ' : Derivation ℤ V.B V.B, ∀ s, ξ' (V.π s) = V.π (η s) :=
    ⟨_, Derivation.liftOfSurjective_apply (f := V.π.toIntAlgHom) V.surj (d := η) fun s hs => by
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 (V.ker.1 hs)
      exact V.ker.2 (Ideal.mem_span_pair.2 ⟨η a, η b, by simp [t, mul_comm]⟩)⟩
  refine ⟨ξ', ⟨fun j => by rw [e', t, map_zero], fun v w g d => ?_⟩, fun a => by rw [e', e]⟩
  rw [Base.P, dies_map_eq_map_dies, Ideal.map_map]
  intro a ha
  induction ha using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨a, m, rfl⟩ := m
    rw [RingHom.comp_apply, e', e]; exact Ideal.mem_map_of_mem (V.π.comp σ.𝒜.ι) (h.mapsTrivialityIdeal v w g d a m)
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul r _ m a => rw [smul_eq_mul, ξ'.leibniz]; exact add_mem (Ideal.mul_mem_left _ _ a) (Ideal.mul_mem_right _ _ m)

variable (σ) in
theorem exists_letters (H : Hyp Th n) {L : Type} [Fintype L] (g : L → F.G) :
    ∃ (T : F.Lev) (τ : Site Th n A T) (ℓ : L → F.G) (δ : τ.𝒜.A), Dom n A S T ∧ (∀ a, toG S (ℓ a) = toG S (g a)) ∧
      (∀ {c} (V : Quo τ c), EisensteinLadder.Indep V.tame V.x ℓ (V.π δ)) ∧
      ∀ π : τ.𝒜.A →+* σ.𝒜.A, IsLocalHom π → τ.𝒜.P.map π = σ.𝒜.P → π δ ∉ σ.ideal p := by
  classical
  have r := σ.Γ.ready
  obtain ⟨U, l, -, d, h⟩ := later_of_eventually r.deep (r.toClean.eventually_letters g) _ Filter.univ_mem
  obtain ⟨T, l', -, dom, r'⟩ := exists_level_dom r l d (fun V _ d => EisensteinLadder.exists_larger_level_ready_std r.base d) _ Filter.univ_mem
  obtain ⟨u, ξ, hu, tame, det⟩ := h T l' r'.deep dom.le
  obtain ⟨τ⟩ := Site.nonempty (A := A) H r'
  set M := Matrix.of fun a c : L × Full (n + 1) => ξ a (((upt _ (.std F A) T).x (g c.1 * u c.1)).y c.2.1 c.2.2)
  let N := τ.𝒜.ι.mapMatrix M * .diagonal fun c : L × Full (n + 1) => fac τ c.2.1 c.2.2
  refine ⟨T, τ, fun a => g a * u a, N.det, dom, fun a => ?_, fun V Y => ?_, fun π _ e => ?_⟩
  · rw [map_mul, mul_eq_left]
    exact (QuotientGroup.eq_one_iff _).2 ((Subgroup.closure_le ((pKer S).subgroupOf F.G) (k := inertiaOff F.G S.set)).2 (fun x ⟨w, a, b⟩ => inertia_le_pKer a ⟨b, x.2⟩) (hu a))
  · choose η m e using fun a => V.exists_tame (tame a)
    have key (a c) : η a (full V.x (g c.1 * u c.1) c.2) = V.π.mapMatrix N a c := by
      rw [full, V.der_entry (m a), mul_comm]
      simp only [N, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_diagonal]
      rw [map_mul]; congr 1; exact e a _
    let v := Matrix.vecMul (fun c : L × Full (n + 1) => Y c.1 c.2) (V.π.mapMatrix N).adjugate
    refine ⟨∑ a, v a • η a, sum_mem fun a _ => Submodule.smul_mem _ _ (m a), fun a c => ?_⟩
    have : Matrix.vecMul v (V.π.mapMatrix N) (a, c) = V.π N.det * Y a c := by
      rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one, V.π.map_det]; rfl
    rw [← this, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun b _ => congrArg (v b * ·) (key b (a, c))
  · have loc {S : F.Lev} (σ : Site Th n A S) : IsLocalHom σ.𝒜.ι := ((local_hom_TFAE σ.𝒜.ι).out 1 3).2 (by
      rw [← ringJacobson_eq_maximalIdeal (Y _ _ S)]; exact σ.𝒜.max.le)
    have := loc σ; have := loc τ
    have k : π.comp τ.𝒜.ι = σ.𝒜.ι.comp (Gal.lower _ _ dom.le) := Y.hom_ext (e.trans (by rw [Base.P, ← universalPoint_map_lower _ _ dom.le]; rfl))
    have := σ.isPrime (c := p) (.inl rfl)
    rw [Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, ← RingHom.map_det]
    refine (σ.ideal p).primeCompl.mul_mem (fun h => det ?_) (prod_mem fun c _ => ?_)
    · let _ := σ.𝒜.ι.toAlgebra
      have : Module.Flat (Y (n + 1) (.std F A) S) σ.𝒜.A := σ.𝒜.flat
      have : IsLocalHom (algebraMap (Y (n + 1) (.std F A) S) σ.𝒜.A) := loc σ
      have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y (n + 1) (.std F A) S) (B := σ.𝒜.A)
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := σ.𝒜.A) (I0 _ _ S)]
      rw [← RingHom.comp_apply, k] at h
      refine ideal_le σ (J := σ.𝒜.AugmentationIdealModP) ?_ (Ideal.mem_map_of_mem _ (Ideal.subset_span (.inr ⟨_, rfl⟩))) h
      rw [← map_natCast σ.𝒜.ι]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span (.inl rfl))
    · rw [fac, map_wt, Function.comp_update, map_one, show π ∘ τ.𝒜.P.t = _ from congrArg GPt.t e]
      exact fac_notMem σ _ _

end GramDeterminants
end ArtinAllFields.EisensteinLadder
