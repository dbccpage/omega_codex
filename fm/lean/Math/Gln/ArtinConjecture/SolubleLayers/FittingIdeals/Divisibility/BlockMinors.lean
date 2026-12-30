import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Specialisation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.LayerDensity
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.ModulesOfGraphs
namespace ArtinSoluble.R.Divides
open Setting Iwasawa Charts Bundle IsLocalRing

theorem pair_eq_zero {R P G E : Type} [CommRing R] [Group G] [AddCommGroup E] [Module R E] {u : R}
    {W : Bundle u P G} {B N Q T m} (h : W.SplitOn B N Q T) (hE : Lives u m T E) {x : Q ⊕ Q → G →₀ R}
    (hx : ∀ w ∈ W.lat Q m, IsFn N (Q.disjSum Q) w →
      u ^ m ∣ ∑ i : Q ⊕ Q, Finsupp.linearCombination R (w (Sum.map (↑) (↑) i)) (x i))
    {v : P ⊕ P → G → E} (hv : W.Mem N Q v) :
    ∑ i : Q ⊕ Q, Finsupp.linearCombination R (v (Sum.map (↑) (↑) i)) (x i) = 0 := by
  have := h.finiteIndex
  let _ := Fintype.ofFinite (G ⧸ N)
  obtain ⟨t, ht, π, hπ⟩ := h.out m
  obtain ⟨l, hl⟩ : ∃ l : (P ⊕ P → G → E) →ₗ[R] E,
      ∀ v, l v = ∑ i : Q ⊕ Q, Finsupp.linearCombination R (v (Sum.map (↑) (↑) i)) (x i) :=
    ⟨∑ i, ∑ g ∈ (x i).support, x i g • (LinearMap.proj (φ := fun _ => E) g).comp
      (LinearMap.proj (φ := fun _ : P ⊕ P => G → E) (i.map (↑) (↑))), fun w => by
        simp [Finsupp.linearCombination_apply, Finsupp.sum]⟩
  apply (hE.bij t ht).1
  simp only [← hl, smul_zero]
  rw [← map_smul, ← hπ.op_eq hE.kill hv, op_apply, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨c, hc⟩ := hx _ (hπ.mem (delta R a)) (hπ.isFn _)
  rw [← hE.kill (c • v a.1 a.2.out), ← mul_smul, ← hc, hl]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, tens_apply, smul_assoc]

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} [IsFiniteZpModule p (Cl D.K.toSubgroup S)]
  {L : D.Layer} {Q : Finset D.Probe} {t b : Bool} {U : OpenSubgroup (Cl D.K.toSubgroup S)}
  {R O : Type} [CommRing R] [CommRing O]

theorem eta_eq_one (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) {g : D.GK} (hg : ↑g ∈ L.U) : eta O b U g = 1 := by
  rw [eta_apply, levelChar_eq_one U (hU g hg)]
  cases b <;> simp [(D.mem_Kω.1 (L.le_Kω hg)).2]

theorem eta_congr (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) {g h : D.GK} (e : L.toGal g = L.toGal h) :
    eta O b U g = eta O b U h := by
  rw [← mul_inv_cancel_left g h, map_mul, eta_eq_one hU (g := g⁻¹ * h) (L.toGal_eq.1 e), mul_one]

def ofRows (x : Q → Q ⊕ Q → L.Gal → O) : Matrix Q (L.Places Q ⊕ L.Places Q) O :=
  .of fun k => Sum.elim (fun z => x k (.inl z.1) z.2) fun z => x k (.inr z.1) z.2

variable (L) in
noncomputable def atLayer [Algebra R O] (c : O) (x : Q → Q ⊕ Q → D.GK →₀ R) :=
  ofRows fun k i g => c * algebraMap R O ((x k i).mapDomain L.toGal g)

variable (S b) in
theorem exists_measure [Algebra R O] (c : O) (x : Q → Q ⊕ Q → D.GK →₀ R) (I : Finset Q) :
    ∃ z : Iwasawa O (Cl D.K.toSubgroup S), ∀ (L : D.Layer) (U : OpenSubgroup (Cl D.K.toSubgroup S)),
      (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) → proj U z = minor b U (atLayer L c x) I := by
  have key : ∀ x : D.GK →₀ R, ∃ z : Iwasawa O (Cl D.K.toSubgroup S), ∀ (L : D.Layer)
      (U : OpenSubgroup (Cl D.K.toSubgroup S)), (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) →
      proj U z = ∑ g, algebraMap O _ (c * algebraMap R O (x.mapDomain L.toGal g)) * eta O b U (L.lift g) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨z + w, fun L U h => by
        simp only [map_add, hz L U h, hw L U h, Finsupp.mapDomain_add, Finsupp.add_apply, mul_add, add_mul,
          Finset.sum_add_distrib]⟩
    | single g a =>
      refine ⟨algebraMap O _ (c * algebraMap R O a) * (of O (toCl _ S g) * (D.branch (Iwasawa O (Cl D.K.toSubgroup S)) b g).1),
        fun L U h => ?_⟩
      rw [Finsupp.mapDomain_single, Finset.sum_eq_single_of_mem (L.toGal g) (Finset.mem_univ _)
        (fun g' _ hg => by simp [hg.symm]), Finsupp.single_eq_same, eta_congr h (L.toGal_lift _),
        map_mul (proj U), AlgHom.commutes, map_mul (proj U), eta_apply, ← D.map_branch (proj (A := O) U).toRingHom]
      rfl
  choose z hz using key
  refine ⟨complementaryMinor (.of fun k i => z (x k i)) (sel I), fun L U h => (map_complementaryMinor (proj U).toRingHom _ _).trans ?_⟩
  rw [minor]
  congr 1
  funext k i
  cases i <;> exact hz _ L U h

theorem atLayer_mul [Algebra R O] (c : O) {x : Q → Q ⊕ Q → D.GK →₀ R} {J} {A : Matrix (L.Places Q) (L.Places Q) O}
    (h : ∀ k, ∀ v ∈ graph J A, ∑ i : Q ⊕ Q, Finsupp.linearCombination R (L.ofFin Q v (Sum.map (↑) (↑) i)) (x k i) = 0) :
    atLayer L c x * Charts.frame J A = 0 := by
  ext k j
  have h1 := congrArg (c * ·) (h k _ (frame_mulVec_mem J A (Pi.single j 1)))
  have h2 : ∀ (v : L.Places Q ⊕ L.Places Q → O) (i : Q ⊕ Q),
      Finsupp.linearCombination R (L.ofFin Q v (Sum.map (↑) (↑) i)) (x k i) =
        ∑ g, (x k i).mapDomain L.toGal g • v (i.map (·, g) (·, g)) := fun v i => by
    rw [← linearCombination_comp_eq]
    cases i <;> simp [Layer.ofFin]
  simp only [h2] at h1
  simpa [Matrix.mul_apply, atLayer, ofRows, Fintype.sum_prod_type, mul_add, Finset.mul_sum, Algebra.smul_def,
    mul_assoc] using h1

variable {X : Slice D} [X.Principal]

variable (X t b Q) in
def IsFraction (hS : pPlaces p ⊆ S) (I : Finset Q) (d e : Iwasawa X.Λ (Cl D.K.toSubgroup S)) : Prop :=
  ∀ (B : Type) [CommRing B] (f : Iwasawa X.Λ (Cl D.K.toSubgroup S) →+* B),
    (∀ r, mapCoeff _ (Ideal.Quotient.mk X.𝔓) (Iwasawa.push X.Λ (D.clToΓ hS) r) ≠ 0 → IsUnit (f r)) →
    ∃ K, (X.sys t b).IsKurihara S (fun q : Q => q.1.toMarked) f K ∧ f d = f e * K I

theorem exists_artinian {A B : Type} [CommRing A] [CommRing B] [IsDomain B] (r : Reduction A B) (hp : r.u ∣ p)
    {m : ℕ} (hm : 0 < m) :
    ∃ (O : Type) (_ : CommRing O) (_ : Algebra A O) (_ : IsArtinianRing O) (_ : IsLocalRing O) (_ : PComplete p O)
      (φ : r.O ⊥ →+* O), Function.Surjective φ ∧ (∀ a, φ (algebraMap A _ a) = algebraMap A O a) ∧
      ∀ z, φ z = 0 ↔ r.uO ⊥ ^ m ∣ z := by
  have : Nontrivial (r.O ⊥ ⧸ Ideal.span {r.uO ⊥ ^ m}) := Ideal.Quotient.nontrivial_iff.2
    (Ideal.span_singleton_ne_top (Ideal.pow_mem_of_mem _ (r.uO_mem_maximalIdeal ⊥) m hm))
  refine ⟨r.O ⊥ ⧸ Ideal.span {r.uO ⊥ ^ m}, inferInstance, inferInstance, ?_,
    .of_surjective' _ Ideal.Quotient.mk_surjective, .of_isNilpotent ⟨m, ?_⟩, Ideal.Quotient.mk _,
    Ideal.Quotient.mk_surjective, fun _ => rfl, Ideal.Quotient.eq_zero_iff_dvd _⟩
  · exact isArtinian_of_tower (r.O ⊥) (isFiniteLength_iff_isNoetherian_isArtinian.1
      (isFiniteLength_quotient_span_singleton _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (r.localCompletion_uO_ne_zero ⊥))))).2
  · exact (Ideal.Quotient.eq_zero_iff_dvd _ ((p : r.O ⊥) ^ m)).2
      (pow_dvd_pow_of_dvd (by simpa using map_dvd (algebraMap A (r.O ⊥)) hp) m)

variable {C : X.Graphs} (hlam : C.M.lam = 1) (hS : D.IsLarge S) (hc : D.CStable S) (ch : C.mods.Charted ⊤ Q ⊥)
  (hcl : ∀ q ∈ Q, toCl _ S q.φK = 1) {I : Finset Q} {d e : Iwasawa X.Λ (Cl D.K.toSubgroup S)}
  (hd : IsFraction Q t b X hS.pPlaces_subset I d e) (hL : Inside S L) (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U)
  {m : ℕ} [Fintype (D.GK ⧸ L.sub)] {x : Q → Q ⊕ Q → D.GK ⧸ L.sub → Iwasawa X.Λ D.Γ}
  (hx : ∀ k, Annihilates (C.mods.W (some t)) L.sub Q m (x k))

variable (C) in
theorem surjective_res {φ : X.O (⊥ : D.Pt X.toSliceRing) →+* O} (hs : Function.Surjective φ)
    (hk : ∀ z, φ z = 0 ↔ (X.reduction D.Γ).uO ⊥ ^ m ∣ z) : Function.Surjective (φ.comp (C.res ⊥)) := by
  refine hs.forall.2 fun z => ?_
  obtain ⟨a, s, h1, h2⟩ := (X.reduction D.Γ).approx ⊥ m z
  have h3 : Function.Surjective (Iwasawa.push X.Λ C.toΓ) := push_surjective (p := p) (Tor.map_surjective _)
  obtain ⟨a, rfl⟩ := h3 a
  obtain ⟨s, rfl⟩ := h3 s
  obtain ⟨v, hv⟩ := ((X.reduction (D.T C.S₀)).isUnit_algebraMap (X.inflate C.toΓ ⊥) (s := s)
    (by simpa [push_mapCoeff] using h1)).exists_right_inv
  refine ⟨algebraMap _ _ a * v, ?_⟩
  rw [← hk, map_sub, sub_eq_zero, map_mul] at h2
  replace hv := congrArg (φ.comp (C.res ⊥)) hv
  simp only [RingHom.comp_apply, map_mul, map_one, SliceRing.pushO_algebraMap] at hv ⊢
  rw [← h2, mul_assoc, hv, mul_one]

theorem pComplete_O {A B : Type} [CommRing A] [CommRing B] (r : Reduction A B) (y) (hp : r.u ∣ p) :
    PComplete p (r.O y) :=
  ⟨CA.isAdicComplete_of_le (I := Ideal.span {r.uO y}) (Ideal.span_singleton_le_span_singleton.2 (by
    simpa using map_dvd (algebraMap A (r.O y)) hp)) (Submodule.fg_span_singleton _)⟩

theorem map_spec_self {A B ι : Type} [CommRing A] [CommRing B] (r : Reduction A B) {y} (h : y ≤ y)
    (M : Matrix ι ι (r.O y)) : M.map (r.spec h) = M := funext₂ fun _ _ => r.spec_self _

theorem spec_comp {A B : Type} [CommRing A] [CommRing B] [IsDomain B] (r : Reduction A B) {x y} (h : x ≤ y) :
    Function.Injective (r.spec h).toRingHom ∧ (r.spec h).toRingHom.comp (algebraMap A _) = algebraMap A _ :=
  ⟨r.spec_injective h, (r.spec h).comp_algebraMap⟩

section
variable [Algebra (Iwasawa X.Λ D.Γ) O] (φ : X.O (⊥ : D.Pt X.toSliceRing) →+* O)
  (hφ : ∀ a, φ (algebraMap (Iwasawa X.Λ D.Γ) _ a) = algebraMap _ O a)
include hφ
omit [Fintype (D.GK ⧸ L.sub)]

theorem isUnit_of_gauss (r : Iwasawa X.Λ D.Γ) (hr : mapCoeff _ (Ideal.Quotient.mk X.𝔓) r ≠ 0) :
    IsUnit (algebraMap _ O r) := by
  rw [← hφ]
  exact ((X.reduction D.Γ).isUnit_algebraMap ⊥ (by simpa using hr)).map φ

include ch in
theorem mem_of_graph (hu : algebraMap _ O (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u ^ m) = 0) (hM : L.Safe)
    (hQ : L.Splits Q) {J A} (hA : C.𝓛 t L Q = graph J A) {v} (hv : v ∈ graph J (A.map φ)) :
    (C.mods.W (some t)).Mem L.sub Q (L.ofFin Q v) :=
  (ch.mem_iff_graph φ hφ (m := m) (by rwa [← map_pow]) (Cube.mem_layers_bot.2 ⟨le_top, hQ⟩) hM
    (J := J) (A := A) (by rw [map_spec_self]; exact hA) _).2 ⟨Layer.isFn_ofFin v, by rwa [Layer.toFin_ofFin]⟩

include hlam ch hcl hd hL hU in
theorem minor_safe [Nontrivial O] [PComplete p O] (hπ : Function.Surjective (φ.comp (C.res ⊥))) (hM : L.Safe)
    (hQ : L.Splits Q) : ∃ J A, C.𝓛 t L Q = graph J A ∧
      ∀ Y : Matrix Q (L.Places Q ⊕ L.Places Q) O, Y * Charts.frame J (A.map φ) = 0 →
        tw (D.clToΓ hS.pPlaces_subset) (.id _) U (algebraMap _ O) d * minor b U Y ∅ =
        tw (D.clToΓ hS.pPlaces_subset) (.id _) U (algebraMap _ O) (e * X.Θ t b S) * minor b U Y I := by
  obtain ⟨J₀, hJ₀⟩ := ch.unit t
  obtain ⟨J, hJ⟩ := (C.mods.chartAt_bot ch.safeAt hJ₀ subset_rfl le_top hQ hM).2
  obtain ⟨A, hA, hA'⟩ := C.exists_lift hM hQ hJ
  obtain ⟨K, hK, hdK⟩ := hd _ (tw (D.clToΓ hS.pPlaces_subset) (.id _) U (algebraMap _ O))
    fun r hr => isUnit_tw _ _ _ _ (isUnit_of_gauss φ hφ _ hr)
  have : PComplete p (C.InflatedPointRing ⊥) := pComplete_O _ _ (by
    simpa using map_dvd (algebraMap X.Λ (Iwasawa X.Λ (D.T C.S₀))) X.u_dvd_p)
  have : IsLocalHom (φ.comp (C.res ⊥)) := .of_surjective _ hπ
  refine ⟨J, _, hA', fun Y hY => ?_⟩
  rw [Matrix.map_map, ← RingHom.coe_comp] at hY
  rw [hdK, map_mul, mul_assoc, mul_assoc, minor_specialise t b hU hM hL.abelian hQ C.laws C.M hlam
    C.large.toIsGoodModulus hS.toIsGoodModulus hcl (e' := algebraMap _ (C.InflatedPointRing ⊥)) (i := C.incl ⊥)
    (spec_comp _ _).1 hπ (spec_comp _ _).2 (RingHom.ext fun a => ?_) (isUnit_of_gauss φ hφ) hA hY hK I]
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, SliceRing.pushO_algebraMap, hφ,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
end

include hlam hc ch hcl hd hL hU hx

theorem minor_identity [Algebra (Iwasawa X.Λ D.Γ) O] [IsArtinianRing O] [IsLocalRing O] [PComplete p O]
    (φ : X.O (⊥ : D.Pt X.toSliceRing) →+* O) (hs : Function.Surjective φ)
    (hφ : ∀ a, φ (algebraMap (Iwasawa X.Λ D.Γ) _ a) = algebraMap _ O a)
    (hk : ∀ z, φ z = 0 ↔ (X.reduction D.Γ).uO ⊥ ^ m ∣ z) :
    tw (D.clToΓ hS.pPlaces_subset) (.id _) U (algebraMap _ O) d * minor b U ((ofRows (L := L) x).map (algebraMap _ O)) ∅ =
    tw (D.clToΓ hS.pPlaces_subset) (.id _) U (algebraMap _ O) (e * X.Θ t b S) *
      minor b U ((ofRows (L := L) x).map (algebraMap _ O)) I := by
  have hu : algebraMap _ O (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u ^ m) = 0 := by
    rw [← hφ, hk, map_pow]; exact dvd_rfl
  have hψ := isUnit_of_gauss φ hφ
  have hsp : ∀ {L : D.Layer}, Inside S L → L.Splits Q := fun h =>
    h.splits ch.safeAt.splits fun q hq => (cl_coe q.φK).trans (hcl q hq)
  obtain ⟨L', hL', dense⟩ := exists_safe_bound
    ((algebraMap (Iwasawa X.Λ D.Γ) O).comp ((algebraMap X.Λ _).comp (algebraMap ℤ_[p] X.Λ))) hS hc hS.tame U
  have sp := ch.splitOn (some t) (Cube.mem_layers_bot.2 ⟨le_top, hsp (hL.inf hL')⟩)
  obtain ⟨s, hs', lift⟩ := exists_lift_row (N := L.sub) sp (fun _ h => h.1) (fun _ h => L.le_Kω h) m
  choose x' h1 h2 using fun k => lift _ (hx k)
  obtain ⟨c, hc⟩ := (hψ s hs').exists_left_inv
  have h3 : (ofRows (L := L) x).map (algebraMap _ O) = atLayer L c x' := by
    have : ∀ k i g, algebraMap _ O (x k i g) =
        c * algebraMap _ O ((x' k i).mapDomain ((↑) : D.GK → D.GK ⧸ L.sub) g) := fun k i g => by
      have := map_dvd (algebraMap _ O) (h2 k i g)
      rw [hu, zero_dvd_iff, map_sub, sub_eq_zero] at this
      rw [this, map_mul, ← mul_assoc, hc, one_mul]
    ext k (z | z) <;> exact this _ _ _
  choose z hz using exists_measure S b c x'
  rw [h3, ← hz ∅ L U hU, ← hz I L U hU, tw_apply, tw_apply, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  refine dense _ fun M V hle hM hV => ?_
  rw [map_sub, sub_eq_zero, map_mul (proj V), map_mul (proj V), hz _ M V hV, hz _ M V hV, ← tw_apply, ← tw_apply]
  have hin := hL'.mono hle
  obtain ⟨J, A, hA, h⟩ := minor_safe hlam hS ch hcl hd hin hV φ hφ (surjective_res C hs hk) hM (hsp hin)
  exact h _ (atLayer_mul c fun k v hv => pair_eq_zero sp (.of_algebra O hu hψ) (h1 k)
    ((mem_of_graph ch φ hφ hu hM (hsp hin) hA hv).mono le_rfl fun _ h => hle h.2))

theorem mul_det_mem (hm : 0 < m) :
    proj U (shear X.Λ (D.clToΓ hS.pPlaces_subset) d) *
        (Matrix.of fun i j => ∑ g, x i (.inr j) g • eta (Iwasawa X.Λ D.Γ) b U g.out).det ∈
      Ideal.span {proj U (shear X.Λ (D.clToΓ hS.pPlaces_subset) (X.Θ t b S)),
        algebraMap _ _ (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u ^ m)} := by
  obtain ⟨O, _, _, _, _, _, φ, hs, hφ, hk⟩ := exists_artinian (X.reduction D.Γ) ch.safeAt.site.dvd hm
  have h1 := minor_identity hlam hS hc ch hcl hd hL hU hx φ hs hφ hk
  simp only [tw_apply, push_id, proj_mapCoeff, ← map_minor] at h1
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub] at h1
  have h2 : ∀ z : Level (Iwasawa X.Λ D.Γ) U, MonoidAlgebra.mapRingHom _ (algebraMap _ O) z = 0 →
      ∃ w, z = (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u ^ m) • w := fun z hz => by
    have : ∀ g, (X.reduction D.Γ).u ^ m ∣ z.coeff g := fun g => by
      rw [← (X.reduction D.Γ).pow_dvd_algebraMap_iff' ⊥, ← hk, hφ]
      simpa using congr(($hz).coeff g)
    choose w hw using this
    exact ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm w), MonoidAlgebra.ext (Finsupp.ext hw)⟩
  obtain ⟨w, hw⟩ := h2 _ h1
  have h3 : (Matrix.of fun i j => ∑ g, x i (.inr j) g • eta (Iwasawa X.Λ D.Γ) b U g.out).det =
      minor b U (ofRows (L := L) x) ∅ := by
    rw [minor, complementaryMinor_empty]
    refine congrArg _ (funext₂ fun i j => Fintype.sum_equiv (ι := D.GK ⧸ L.sub) (κ := L.Gal) (Equiv.refl _) _ _ fun g => ?_)
    rw [Algebra.smul_def, eta_congr hU (g := g.out) (h := L.lift g) (g.out_eq.trans (L.toGal_lift g).symm)]
    rfl
  rw [h3, Ideal.mem_span_pair]
  rw [map_mul, map_mul, Algebra.smul_def] at hw
  exact ⟨proj U (shear X.Λ (D.clToΓ hS.pPlaces_subset) e) * minor b U (ofRows (L := L) x) I, w, by
    linear_combination -hw⟩

end ArtinSoluble.R.Divides
