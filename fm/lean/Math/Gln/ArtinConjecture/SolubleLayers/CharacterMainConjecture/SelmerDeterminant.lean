import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TaylorCoefficients
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.Defs

noncomputable section
namespace ArtinSoluble.C
open Iwasawa Expansion MatRep Lines System IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S T : Set (Place p)} {W A R κ ι : Type} [CommRing W]
  [CommRing A] [CommRing R] [Field κ]

def IsSys {K : Subgroup (𝔾 p)} (F : ∀ T, Iwasawa W (Cl K T)) : Prop :=
  ∀ T, IsLevel K T → ∀ w ∉ T, ∀ φ : K, w.IsFrob K φ →
    Associated (lower K W Set.subset_union_left (F (T ∪ w.prime K))) ((1 - of W (toCl K T φ)) * F T)

omit [Fact p.Prime] in
@[simp] theorem map_toCl {K L : Subgroup (𝔾 p)} (hL : L ≤ K) (h : S ⊆ T) (g : L) :
    Cl.map hL h (toCl L T g) = toCl K S (Subgroup.inclusion hL g) := by
  rw [← cl_coe, Cl.map_cl _ _ g.2, cl_of_mem (hL g.2)]; rfl

@[simp] theorem inclusion_self {G : Type} [Group G] {K : Subgroup G} (h : K ≤ K) (g : K) : Subgroup.inclusion h g = g := rfl

def testGroup (K : LimitField p) (T : Set (Place p)) : Subgroup K.toSubgroup :=
  ((toCl K.toSubgroup T).toMonoidHom.prod ((eps p).toMonoidHom.comp K.toSubgroup.subtype)).ker

theorem mem_testGroup {g : K.toSubgroup} : g ∈ testGroup K T ↔ toCl _ T g = 1 ∧ eps p g = 1 := Prod.ext_iff

theorem isDeepCoset (hT : IsLevel K T) : IsDeepCoset T (testGroup K T) 1 where
  ramKer_le x hx := mem_testGroup.2 ⟨by rw [← cl_coe]; exact cl_eq_one_of_mem_ramKer hx,
    (ramKer_le_iff (L := epsKer p) hT.stable (isClosed_eq (eps p).continuous continuous_const)).2
      (fun w hw g hg => Place.eps_eq_one_of_mem_I (fun h => hw (hT.pPlaces_subset h)) hg.1) hx⟩
  eps_H _ h := (mem_testGroup.1 h).2
  eps_g := by simp

theorem toCl_test {q : Marked p} (h : q ∈ coset (testGroup K T) 1) : toCl K.toSubgroup T (inK _ q.φ) = 1 := by
  obtain ⟨γ, hγ, e⟩ := h
  rw [e, inK_coe, mul_one]; exact (mem_testGroup.1 hγ).1

section rankOne
variable {G : Type} [Group G]

theorem lin_eq (ρ : MatRep G Unit κ) (g : G) (v) : ρ.lin g v = ρ g () () • v := by
  ext; simp [Matrix.mulVec]

theorem sah_testGroup_of_ne_one (ρ : MatRep K.toSubgroup Unit κ) (h : ∀ g, toCl K.toSubgroup T g = 1 → eps p g = 1 → ρ g () () = 1) {z}
    (hz : ρ z () () ≠ 1) : Density.SahLemmaHypotheses ρ.lin (testGroup K T) where
  normal := MonoidHom.normal_ker _
  trivial g hg := LinearMap.ext fun v => by rw [lin_eq, h g (mem_testGroup.1 hg).1 (mem_testGroup.1 hg).2]; simp
  span_eq_top := eq_top_iff.2 fun f _ => by
    have : f = f (Pi.single () 1) () • ρ.lin 1 := by ext; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  central := ⟨z, fun g => by simp [mem_testGroup], by
    convert (sub_ne_zero.2 hz).isUnit.map (algebraMap κ (Module.End κ (Unit → κ)))
    exact LinearMap.ext fun v => by rw [LinearMap.sub_apply, lin_eq]; simp⟩

theorem distinct {ρ : ι → MatRep G Unit κ} (h : ∀ i j, (∀ g, ρ i g () () = ρ j g () ()) → i = j) :
    Density.Distinct fun i => (ρ i).lin := fun i j f hf => h i j fun g => by
  have := hf g 1
  simp only [lin_eq, map_smul] at this
  exact smul_left_injective κ (by simp) this

omit [Fact p.Prime] in
theorem localInv_eq_bot {ρ : MatRep K.toSubgroup Unit κ} {w : Place p} (h : ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ρ g () () ≠ 1) :
    localInv ρ.lin w = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => by
  obtain ⟨g, hg, h⟩ := h
  have := hv g (Place.mem_D.1 hg)
  rw [lin_eq] at this
  by_contra h0
  exact h (smul_left_injective κ h0 (by simpa using this))

theorem isLineMat_one (a b : Matrix Unit Unit R) : IsLineMat a b 1 (a () () - 1) (1 - b () ()) :=
  ⟨by ext; simp [Matrix.vecMul], by ext; simp [Matrix.vecMul], 1, by simp, by
    convert isUnit_one (M := Matrix Unit Unit R); ext; simp; ring⟩

theorem tate_ofChar [Algebra A κ] (χ : K.toSubgroup →* κˣ) (g) :
    (ofChar χ).tate A g () () = epsChar K.toSubgroup A κ g / χ g := by
  simp [tate_apply, div_eq_mul_inv]

end rankOne

variable [CA.IsCNL W] [PComplete p W] [CA.IsCNL A]

instance isCompleteNoetherianLocal_iwasawa₃ {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p A] : CA.IsCNL (Iwasawa A G) := {}

variable (W) in
theorem isRep_universalChar (hT : IsLevel K T) : (ofChar (universalChar W K.toSubgroup T)).IsRep (Iwasawa W (Cl K.toSubgroup T)) T := by
  convert isRep_univRep (IsRep.one (ι := Unit) (PComplete.mem_maximalIdeal p W)) hT using 1
  ext; simp

theorem selIdeal_eq [Algebra A R] (hK : K ≤ E.E) (hT : IsLevel K T) (j : Iwasawa W (Cl K.toSubgroup T) →+* A) (hj : IsLocalHom j)
    {ρ : MatRep K.toSubgroup Unit R} (h : ∀ g, ρ g () () = algebraMap A R (j (of W (toCl _ T g)))) :
    ρ.IsRep A T ∧ ρ.selmerDetIdeal A T (T \ E.P) = Ideal.span {algebraMap A R (j (xi W E K T))} := by
  have := zpFinite hT
  obtain rfl : ρ = (ofChar (universalChar W K.toSubgroup T)).map ((algebraMap A R).comp j) := by ext; simp [h]
  refine ⟨((isRep_universalChar W hT).localHom j).base R, ?_⟩
  rw [(isRep_universalChar W hT).selmerDetIdeal_map (.xi hK hT) j _ fun _ => rfl, ← (isRep_universalChar W hT).span_selDet (.xi hK hT),
    Ideal.map_span, Set.image_singleton]; rfl

omit [Fact p.Prime] [CA.IsCNL W] in
theorem local_push {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p G]
    (φ : G →ₜ* H) : IsLocalHom (push W φ).toRingHom := ⟨(isLocalHom_push (A := W) φ).1⟩

variable (W) in
theorem isSys_xi (hp : p ≠ 2) (hK : K ≤ E.E) : IsSys (xi W E K) := by
  intro T hT w hw φ hφ
  have hT' := hT.union (w.isPrimeSet_prime K)
  have := zpFinite hT
  have := zpFinite hT'
  obtain ⟨hr, e⟩ := selIdeal_eq hK hT' (lower K.toSubgroup W (Set.subset_union_left (s := T))).toRingHom (local_push _)
    (ρ := ofChar (universalChar W K.toSubgroup T)) (by simp)
  rw [← hr.span_selDet (.xi hK hT'), Selmer.span_Xi_insert hp hK hT (isRep_universalChar W hT) hw hφ] at e
  simpa [xi] using Fitting.associated_of_span_eq e.symm

variable [Fintype ι] [DecidableEq ι] {Q : ι → Marked p} {χ : K.toSubgroup →* κˣ}

def lineForm (Q : ι → Marked p) (c : Finset ι → Iwasawa W (Cl K.toSubgroup T)) : Iwasawa W (Cl K.toSubgroup T) :=
  form c (fun i => of W (toCl _ T (inK _ (Q i).τ)) - 1) fun i => 1 - of W (toCl _ T (inK _ (Q i).φ))

theorem xi_expansion [Algebra A κ] (hp : p ≠ 2) (hl : (ofChar χ).Lined A E S (S \ E.P) Q 1) (hT : IsLevel K T)
    (k : S ∪ primes K Q ⊆ T) (un : ∀ w ∈ T \ (S ∪ primes K Q), ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ χ φ ≠ 1)
    (j : Iwasawa W (Cl K.toSubgroup T) →+* A) (hj : IsLocalHom j) (h : ∀ g, algebraMap A κ (j (of W (toCl _ T g))) = χ g) :
    ∃ u ≠ 0, ∃ c, xi W E K T = lineForm Q c ∧
      ∀ J, algebraMap A κ (j (c J)) = u * (ofChar χ).galVec A S (S \ E.P) Q 1 (Charts.sel J) := by
  have := zpFinite hT
  have hS := hl.bal.level
  set U := T \ (S ∪ primes K Q) with hU
  have pU : IsPrimeSet K U := hT.toIsPrimeSet.diff (hS.union (isPrimeSet_primes _ Q)).stable
  have hb := balanced_union hl.bal pU fun w hw h => hw.2 (.inl h)
  have e1 : S ∪ U ∪ primes K Q = T := by rw [Set.union_right_comm, Set.union_diff_cancel k]
  have e2 : S \ E.P ∪ U ∪ primes K Q = T \ E.P := by
    ext w
    have a : w ∈ E.P → w ∈ S := fun h => hS.pPlaces_subset (E.P_subset h)
    have b : w ∈ primes K Q → w ∉ S := hl.new.disjoint hS.stable
    have c := @k w
    simp only [hU, Set.mem_union, Set.mem_diff] at c ⊢
    clear * - a b c; tauto
  have hQ : IsNew K (S ∪ U) Q := ⟨hl.new.deep, fun i h => h.elim (hl.new.not_mem i)
    fun h => h.2 (.inr (hl.new.isReps.mem i)), hl.new.inj⟩
  have hr := (isRep_universalChar W hT).mono e1.ge
  obtain ⟨M, hM⟩ := exists_isGalMat (ℓ := 1) hp hb hr hQ fun i => isLineMat_one _ _
  have e := hM.selIdeal_eq hb hr hQ fun i => isLineMat_one _ _
  rw [e1, e2, ← (isRep_universalChar W hT).span_selDet (.xi hl.bal.le hT)] at e
  obtain ⟨u, hu⟩ := Fitting.associated_of_span_eq e.symm
  have hl' : (ofChar χ).Lined A E (S ∪ U) (S \ E.P ∪ U) Q 1 := { hl with bal := hb, rep := hl.rep.mono Set.subset_union_left, new := hQ }
  have t1 : ∀ i, χ (inK _ (Q i).τ) = 1 := fun i => by
    simpa using congrFun₂ (hl.rep.unr _ (τ_mem_inertiaOff (hl.new.deep i) (hl.new.not_mem i))) () ()
  have t2 : ∀ i, χ (inK _ (Q i).φ) = 1 := fun i => by simpa [Matrix.vecMul] using congrFun (hl.line i).vecMul_φ ()
  obtain ⟨u1, h1⟩ := hl'.galVec_eq (M := M.map ((algebraMap A κ).comp j)) (by
    convert hM.map hb hr ((algebraMap A κ).comp j) j (fun _ => rfl) using 1 <;> ext <;> simp [h, t1, t2])
  obtain ⟨n, v, hv⟩ := pU.exists_reps
  choose φ hφ hne using fun i => un _ (hv.mem i)
  obtain ⟨u2, h2⟩ := hl.galVec_union pU.stable hv (fun i => (hv.mem i).2) hφ
  refine ⟨algebraMap A κ (j u) * (u2 / u1) * ∏ i, (1 - ofChar χ (φ i)).det, ?_, fun J => u * M.vec (Charts.sel J), ?_, fun J => ?_⟩
  · exact mul_ne_zero (mul_ne_zero ((u.isUnit.map j).map _).ne_zero (by simp))
      (Finset.prod_ne_zero_iff.2 fun i _ => by simpa [sub_eq_zero, eq_comm (a := (1 : κ))] using hne i)
  · refine hu.symm.trans ?_
    rw [lineForm, ← mul_form, GalMat.form_eq, mul_comm]
    simp [form, mono]
  · have := (h1 (Charts.sel J)).symm.trans (h2 _)
    rw [GalMat.vec_map, RingHom.comp_apply] at this
    rw [map_mul, map_mul]; field_simp
    linear_combination algebraMap A κ (j u) * this

theorem xi_expansion' [Algebra W κ] (hp : p ≠ 2) (hl : (ofChar χ).Lined W E S (S \ E.P) Q 1) (hT : IsLevel K T)
    (k : S ∪ primes K Q ⊆ T) (un : ∀ w ∈ T \ (S ∪ primes K Q), ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ χ φ ≠ 1)
    (f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] κ) (h : ∀ g, f (of W (toCl _ T g)) = χ g) :
    ∃ u ≠ 0, ∃ c, xi W E K T = lineForm Q c ∧ ∀ J, f (c J) = u * (ofChar χ).galVec W S (S \ E.P) Q 1 (Charts.sel J) := by
  have := zpFinite hT
  let _ := f.toRingHom.toAlgebra
  have hf : ∀ a, RingHom.id κ (algebraMap W κ a) = algebraMap (Iwasawa W (Cl K.toSubgroup T)) κ (algebraMap W _ a) :=
    fun a => (f.commutes a).symm
  obtain ⟨u, hu, c, e, hc⟩ := xi_expansion (χ := χ) hp (hl.map _ _ hf) hT k un (RingHom.id _) inferInstance h
  obtain ⟨v, hv⟩ := hl.galVec_map _ _ hf
  exact ⟨u * v, by simpa, c, e, fun J => (hc J).trans (by rw [mul_assoc]; exact congrArg _ (hv _))⟩

variable [Algebra ℤ_[p] W] [Algebra W R]

theorem lead_euler {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (f : Iwasawa W G →ₐ[W] R) (l : Dir p G) {g : G}
    (h : f (of W g) = 1) : Lead 1 (ser f l (1 - of W g)) (-algebraMap W R (algebraMap ℤ_[p] W (l g).toAdd)) := by
  obtain ⟨b, hb, e⟩ := lead_bin (W := W) (R := R) (l g)
  exact ⟨-b, by rw [mul_neg, ← hb]; simp [h], by simp [e]⟩

theorem lead_lineForm (hT : IsLevel K T) (f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] R)
    (h1 : ∀ i, f (of W (toCl _ T (inK _ (Q i).τ))) = 1) (h2 : ∀ i, f (of W (toCl _ T (inK _ (Q i).φ))) = 1) (c) (l : Dir p _) :
    Lead (Fintype.card ι) (ser f l (lineForm Q c)) (form (fun J => f (c J))
      (fun i => algebraMap W R (algebraMap ℤ_[p] W (l (toCl _ T (inK _ (Q i).τ))).toAdd))
      fun i => -algebraMap W R (algebraMap ℤ_[p] W (l (toCl _ T (inK _ (Q i).φ))).toAdd)) :=
  have := zpFinite hT
  (HasExpansion.of_eq f.toRingHom rfl).lead (ser f l) (constantCoeff_ser f l)
    (fun i => by simpa [h1] using lead_bin _) fun i => lead_euler f l (h2 i)

end ArtinSoluble.C
