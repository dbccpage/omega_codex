import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.RelaxedComplex
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerVectors.Multilinearity
noncomputable section
namespace ArtinSoluble.L.Rep
open Matrix Lines IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν R} {ℓ : ι → ν → R}
  {R' : Type} [CommRing R'] {r n : ℕ} {e : Fin (2 * half K ν) → Chain K R ν}

def GModel.delta (M : LModel A W S Q) (ℓ : ι → ν → R) (e : Fin (2 * half K ν) → Chain K R ν) :
    ((Fin (half K ν) ↪o Fin (2 * half K ν)) → R) →ₗ[R] Finset ι → R :=
  Fintype.linearCombination R fun I => M.num Q ℓ (e ∘ I)

theorem map_mem_cycles {c} (h : c ∈ cycles W) (f : R →+* R') : Chain.map f c ∈ cycles (W.map f) := by
  induction h using Submodule.span_induction with
  | mem c h => exact Submodule.subset_span (Exists.imp (fun _ h => ⟨h.1, Vec.isCycle_ringHom h.2 f⟩) h)
  | zero => simp [Chain.map]
  | add _ _ _ _ a b => convert add_mem a b; ext; simp [Chain.map]
  | smul t _ _ a => convert Submodule.smul_mem _ (f t) a; ext; simp [Chain.map]

theorem Indep.map {c : κ → Chain K R ν} (h : Indep A W c) {A' : Type} [CommRing A'] [CA.IsCNL A'] [Algebra A' R'] (j : A →+* A')
    [IsLocalHom j] (f : R →+* R') (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) :
    Indep A' (W.map f) (Chain.map f ∘ c) := by
  obtain ⟨v, a, b, d⟩ := h
  refine ⟨v, fun i => ⟨(a i).1, Vec.isCycle_ringHom (a i).2 f⟩, b, fun i => ?_⟩
  obtain ⟨h, hh, d⟩ := d i
  refine ⟨fun g => f ∘ h g, ?_, fun t ht => ?_⟩
  · algebraize [j, f, f.comp (algebraMap A R)]
    have : IsScalarTower A A' R' := .of_algebraMap_eq hf
    have k := IsContCocycle.map hh (π' := ((W.map f).loc (v i)).lin) ((IsScalarTower.toAlgHom A R R').toLinearMap.compLeft ν)
      fun g x => funext (f.map_mulVec _ _)
    exact ⟨k.mul, k.cont.extend (IsCont.jacobson_le j), k.unr⟩
  · rw [Function.comp_apply, Chain.map, Finsupp.sum_mapRange_index (by simp)]
    simpa only [map_finsuppSum, RingHom.map_dotProduct, apply_ite f, _root_.map_one, _root_.map_zero] using congrArg f (d t ht)

theorem Vec.half_pos [Nonempty ν] (h : TotallyComplex K.toSubgroup) : 0 < half K ν :=
  mul_pos Fintype.card_pos (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (Selmer.two_dvd_index h)) two_pos)

variable (A W) in
def HasNoResidualInvariantsAboveP [IsLocalRing R] : Prop :=
  ∀ w ∈ pPlaces p, localInv (W.base (ResidueField R)).lin w = ⊥ ∧ localInv ((W.base (ResidueField R)).tate A).lin w = ⊥

theorem Regular.hasNoResidualInvariants_of_regular {W : MatRep K.toSubgroup ν k} (h : Regular A W S) : HasNoResidualInvariantsAboveP A W := fun w hw => by
  rw [MatRep.tate_base]
  exact (h.inv w (h.level.pPlaces_subset hw)).imp (Vec.inv_map _) (Vec.inv_map _)

section
variable [IsLocalRing R] (hS : Tame K S) (hW : W.IsRep A S) (hp : HasNoResidualInvariantsAboveP A W)
include hS hW hp

theorem exists_indep : ∃ e : Fin (2 * half K ν) → Chain K R ν, Indep A W e := Vec.exists_basis hS.complex hW hp

theorem Indep.exists_coord (he : Indep A W e) {c} (hc : c ∈ cycles W) : ∃ a : _ → R,
    ∀ (E : Type) [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower A R E] T, ∀ h ∈ W.Z1 A T E,
      ((c - ∑ i, a i • e i).sum fun g b => ∑ j, b j • h g j) = 0 := by
  suffices ∃ a : _ → R, ∀ (E : Type) [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower A R E] T, ∀ h ∈ W.Z1 A T E,
      Vec.val R h c = ∑ i, a i • Vec.val R h (e i) from
    this.imp fun a H E _ _ _ _ T h hh => show Vec.val R h _ = 0 by simp [H E T h hh]
  induction hc using Submodule.span_induction with
  | mem c h =>
    obtain ⟨w, hw, hc⟩ := h
    obtain ⟨U, hU⟩ := Vec.exists_formula hS.complex hW hp he hw
    exact ⟨Vec.row U c, fun E _ _ _ _ T h hh => (hU E _ h hh).elim fun y => Vec.val_cycle hc U y _⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨a, x⟩ := a
    obtain ⟨b, y⟩ := b
    exact ⟨a + b, fun E _ _ _ _ T h hh => by simp [x E T h hh, y E T h hh, add_smul, Finset.sum_add_distrib]⟩
  | smul t _ _ a => exact a.elim fun a x => ⟨t • a, fun E _ _ _ _ T h hh => by simp [x E T h hh, Finset.smul_sum, smul_smul]⟩

theorem Indep.trivialOn (he : Indep A W e) {E : Type} [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower A R E] {h}
    (hh : h ∈ W.Z1 A T E) (h0 : ∀ i, ((e i).sum fun g b => ∑ j, b j • h g j) = 0) :
    h ∈ ArtinSoluble.trivialOn (W.tensor E) (pPlaces p) := fun w hw => by
  obtain ⟨U, hU⟩ := Vec.exists_formula hS.complex hW hp he hw
  simpa only [show (fun i => Vec.val R h (e i)) = 0 from funext h0, Vec.moduleMulVec_zero, add_zero] using hU E _ h hh

theorem Vec.exists_num_eq_delta_pluckerVector (he : Indep A W e) (M : LModel A W S Q) {c} (hc : ∀ k, c k ∈ cycles W) : ∃ a, M.num Q ℓ c = M.delta ℓ e (plucker₂ a) := by
  choose a ha using fun k => he.exists_coord hS hW hp (hc k)
  refine ⟨of a, Eq.trans (funext fun J => det_congr (stable_tame hS.level) M fun E _ _ _ _ h hh => ?_) (num_sum M e _)⟩
  rintro (k | i)
  · exact ha k E _ h hh
  · simp

theorem Vec.exists_delta_smul_pluckerVector_eq (he : Indep A W e) (hQ : IsNew K S Q) (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0)
    (M : LModel A W S Q) {d} (hd : d ∈ forms A W S Q ℓ) : ∃ (t : R) (a : _), M.delta ℓ e (t • plucker₂ a) = d := by
  obtain ⟨M', c, hc, rfl⟩ := hd
  obtain ⟨t, ht⟩ := PluckerModels.unique_num (stable_tame hS.level) hW hQ hℓ M' M
  obtain ⟨a, ha⟩ := exists_num_eq_delta_pluckerVector (ℓ := ℓ) hS hW hp he M hc
  exact ⟨t, a, by rw [_root_.map_smul, ← ha]; exact (funext (ht c hc)).symm⟩

theorem Vec.span_forms (he : Indep A W e) (hQ : IsNew K S Q) (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0)
    (M : LModel A W S Q) : Submodule.span R (forms A W S Q ℓ) = LinearMap.range (M.delta ℓ e) := by
  refine le_antisymm (Submodule.span_le.2 fun d hd => ?_) ?_
  · obtain ⟨t, a, h⟩ := exists_delta_smul_pluckerVector_eq hS hW hp he hQ hℓ M hd
    exact ⟨_, h⟩
  · rw [GModel.delta, Fintype.range_linearCombination]
    exact Submodule.span_mono (Set.range_subset_iff.2 fun I => ⟨M, _, fun k => indep_mem he (I k), rfl⟩)

theorem Indep.forms_eq [Nonempty ν] (he : Indep A W e) (hQ : IsNew K S Q) (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0)
    (M : LModel A W S Q) : forms A W S Q ℓ = M.delta ℓ e '' .range plucker₂ ∧
      Submodule.span R (forms A W S Q ℓ) = LinearMap.range (M.delta ℓ e) := by
  refine ⟨subset_antisymm (fun d hd => ?_) ?_, Vec.span_forms hS hW hp he hQ hℓ M⟩
  · obtain ⟨t, a, h⟩ := Vec.exists_delta_smul_pluckerVector_eq hS hW hp he hQ hℓ M hd
    exact ⟨_, (Vec.exists_smul_pluckerVector_eq (Vec.half_pos hS.complex) t a).imp fun _ => Eq.symm, h⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨M, _, fun k => sum_mem fun i _ => Submodule.smul_mem _ (a k i) (Vec.indep_mem he i), (Vec.num_sum M e a).symm⟩
end

variable {W : MatRep K.toSubgroup ν k} {ℓ : ι → ν → k} (h : Regular A W S) (hQ : IsNew K S Q)
  (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0)
include h hQ hℓ

theorem Vec.injective_iff (M : LModel A W S Q) {e} (he : Indep A W e) : Function.Injective (M.delta ℓ e) ↔
    Fintype.card (Fin (half K ν) ↪o Fin (2 * half K ν)) = (forms A W S Q ℓ).finrank k := by
  rw [Set.finrank, span_forms h.toTame h.rep h.hasNoResidualInvariants_of_regular he hQ hℓ M, GModel.delta, ← linearIndependent_iff_injective_fintypeLinearCombination,
    linearIndependent_iff_card_eq_finrank_span, Fintype.range_linearCombination, Set.finrank]

theorem Vec.separates_iff_finrank : Separates A W S Q ℓ ↔
    Fintype.card (Fin (half K ν) ↪o Fin (2 * half K ν)) = (forms A W S Q ℓ).finrank k := by
  obtain ⟨M⟩ := nonempty_lModel h.toTame hQ h.rep hℓ
  obtain ⟨e, he⟩ := exists_indep h.toTame h.rep h.hasNoResidualInvariants_of_regular
  exact ⟨fun s => (injective_iff h hQ hℓ M he).1 (s M e he).fintypeLinearCombination_injective,
    fun s M e he => linearIndependent_iff_injective_fintypeLinearCombination.2 ((injective_iff h hQ hℓ M he).2 s)⟩

theorem Regular.separates_iff (M : LModel A W S Q) {e} (he : Indep A W e) :
    Separates A W S Q ℓ ↔ Function.Injective (M.delta ℓ e) := 
  (Vec.separates_iff_finrank h hQ hℓ).trans (Vec.injective_iff h hQ hℓ M he).symm

theorem Regular.separates_of_comp (e : κ ↪ ι) (hs : Separates A W S (Q ∘ e) (ℓ ∘ e)) : Separates A W S Q ℓ := fun M c hc => by
  obtain ⟨M', H⟩ := PluckerModels.exists_comp (Vec.stable_tame h.level) h.rep hQ hℓ e M
  refine .of_comp (LinearMap.funLeft k k (Finset.map e)) ?_
  convert hs M' c hc using 1
  exact funext₂ fun _ _ => (H _ _).symm

theorem Regular.forms_congr [Nonempty ν] {A' k' : Type} [CommRing A'] [CA.IsCNL A'] [Field k'] [Algebra A' k'] (j : A →+* A') [IsLocalHom j]
    (f : k →+* k') (hf : ∀ a, f (algebraMap A k a) = algebraMap A' k' (j a)) {W' : MatRep K.toSubgroup ν k'}
    (ht : ∀ g, (W' g).trace = f (W g).trace) {ℓ' : ι → ν → k'} (hℓ' : ∀ i, IsLineMat 1 (W' (inK K (Q i).φ)) (ℓ' i) 0 0) :
    Regular A' W' S ∧ (Separates A' W' S Q ℓ' ↔ Separates A W S Q ℓ) ∧
      ∀ d, (Separates A W S Q ℓ → f ∘ d ∈ forms A' W' S Q ℓ' → d ∈ forms A W S Q ℓ) ∧
        (d ∈ forms A W S Q ℓ → f ∘ d ∈ forms A' W' S Q ℓ') := by
  have h₁ := Vec.regular_map j h f hf
  obtain ⟨P, hP, E⟩ := (Vec.irreducible h.spans f).conj (r' := W') fun g => (ht g).trans (AddMonoidHom.map_trace f (W g))
  have h' := Vec.regular_conj h₁ hP E
  have ℓ₁ (i) : IsLineMat 1 (W.map f (inK K (Q i).φ)) (f ∘ ℓ i) 0 0 := by simpa using (hℓ i).map f
  obtain ⟨M⟩ := nonempty_lModel h.toTame hQ h.rep hℓ
  obtain ⟨e, he⟩ := exists_indep h.toTame h.rep h.hasNoResidualInvariants_of_regular
  obtain ⟨M₁, hM⟩ := M.exists_map (h.level.union (isPrimeSet_primes _ Q)) (Vec.stable_tame h.level) (fun _ a => .inl a.1)
    (h.rep.mono Set.subset_union_left) j f hf
  have e₁ := he.map j f hf
  rw [Vec.separates_iff_finrank h' hQ hℓ', Vec.forms_conj h.level hP E ℓ₁ hℓ', ← Vec.injective_iff h₁ hQ ℓ₁ M₁ e₁, h.separates_iff hQ hℓ M he,
    (he.forms_eq h.toTame h.rep h.hasNoResidualInvariants_of_regular hQ hℓ M).1, (e₁.forms_eq h.toTame h₁.rep h₁.hasNoResidualInvariants_of_regular hQ ℓ₁ M₁).1]
  have num (c) : M₁.num Q (fun i => f ∘ ℓ i) (Chain.map f ∘ c) = f ∘ M.num Q ℓ c := funext fun J =>
    Eq.trans (congrArg M₁.det (by funext i; cases i <;> simp [Chain.map])) (hM _)
  have del (v) : M₁.delta (fun i => f ∘ ℓ i) (Chain.map f ∘ e) (f ∘ v) = f ∘ M.delta ℓ e v := by
    ext; simp [GModel.delta, Fintype.linearCombination_apply, Function.comp_assoc, num]
  algebraize [f]
  have inj : Function.Injective (M₁.delta (fun i => f ∘ ℓ i) (Chain.map f ∘ e)) ↔ Function.Injective (M.delta ℓ e) := by
    simp only [GModel.delta, ← linearIndependent_iff_injective_fintypeLinearCombination, Function.comp_assoc, num]
    exact linearIndependent_algebraMap_comp_iff (R := k) (S := k')
  refine ⟨h', inj, fun d => ⟨?_, ?_⟩⟩
  · rintro s ⟨_, ⟨a, rfl⟩, ha⟩
    obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := k'))
    have lin (x y) : π (x * f y) = π x * y := by rw [mul_comm, mul_comm _ y]; exact π.map_smul y x
    have hd : M.delta ℓ e (π ∘ plucker₂ a) = d := funext fun J => by
      simpa [GModel.delta, Fintype.linearCombination_apply, Function.comp_assoc, num, lin,
        show ∀ y, π (f y) = y by simpa [hπ] using lin 1] using congr(π ($ha J))
    have : f ∘ π ∘ plucker₂ a = plucker₂ a := inj.2 s (by rw [del, hd, ha])
    have pure : IsPure (π ∘ plucker₂ a) := .of_map (f := f) (by rw [this]; exact isPure_pluckerVector a) f.injective
    exact ⟨_, (pure.exists_eq (Vec.half_pos h.complex) (or_iff_not_imp_left.2 fun n =>
      (Function.ne_iff.1 n).imp fun _ => Ne.isUnit)).imp fun _ => Eq.symm, hd⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a.map f, Vec.pluckerVector_map f a⟩, del _⟩

end ArtinSoluble.L.Rep
