import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.FullSupport.CosetCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.FullSupport.HomotopyRetract
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch
open ArtinSoluble.L.Op (integ Chain)

section integ
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem integ_add (ch : Chain K N) (c c' : List (GL (Fin N) K) → GA K N → A) :
    integ ch (fun t b => c t b + c' t b) = integ ch c + integ ch c' := by
  simp only [ArtinSoluble.L.Op.integ, smul_add, Finsupp.sum_add]

theorem integ_map (ch : Chain K N) (c : List (GL (Fin N) K) → GA K N → A) (f : A →+ B) :
    integ ch (fun t b => f (c t b)) = f (integ ch c) := by
  simp only [ArtinSoluble.L.Op.integ, map_finsuppSum, map_zsmul]

theorem integ_smul {R : Type} [CommRing R] [Module R A] (ch : Chain K N) (c : List (GL (Fin N) K) → GA K N → A) (r : R) :
    integ ch (fun t b => r • c t b) = r • integ ch c :=
  integ_map ch c (DistribSMul.toAddMonoidHom A r)

theorem integ_mapDomain (ch : Chain K N) (g : List (GL (Fin N) K) × GA K N → List (GL (Fin N) K) × GA K N)
    (c : List (GL (Fin N) K) → GA K N → A) : integ (ch.mapDomain g) c = integ ch (fun t b => c (g (t, b)).1 (g (t, b)).2) := by
  simp only [ArtinSoluble.L.Op.integ]
  exact Finsupp.sum_mapDomain_index (h := fun (x : List (GL (Fin N) K) × GA K N) (n : ℤ) => n • c x.1 x.2) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem integ_congr (ch : Chain K N) {c c' : List (GL (Fin N) K) → GA K N → A} (h : ∀ x ∈ ch.support, c x.1 x.2 = c' x.1 x.2) :
    integ ch c = integ ch c' := by
  simp only [ArtinSoluble.L.Op.integ]
  exact Finsupp.sum_congr fun x m => by rw [h x m]

theorem integ_mem {σ : Type} [SetLike σ A] [AddSubgroupClass σ A] {S' : σ} (ch : Chain K N) {c : List (GL (Fin N) K) → GA K N → A}
    (h : ∀ x ∈ ch.support, c x.1 x.2 ∈ S') : integ ch c ∈ S' := by
  simp only [ArtinSoluble.L.Op.integ, Finsupp.sum]
  exact sum_mem fun x m => zsmul_mem (h x m) _

theorem integ_zero_c (ch : Chain K N) : integ ch (fun _ _ => (0 : A)) = 0 := by simp [ArtinSoluble.L.Op.integ]

end integ

section main
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) (S : Set (Pl K)) {J : Subgroup (GA K N)}
  {R : Type} [CommRing R] (V : Rep.{0} R J) (Hd : List (GL (Fin N) K) → GA K N → Chain K N)

abbrev Ψs : Sys R (GeneralLinearOver K N) (GeneralLinearOver K N) (GA K N → V) := generalLinearListSystem X (coef S (cong p K N) (typedJ S J V))

def cc (f : GA K N → V) (y : GA K N) : List (GL (Fin N) K) → GA K N → (Ψs X S V).Ch :=
  fun t b => (Ψs X S V).of t (tr (lev p S J) (X.nat b) y f)

def HomotopyValueAtCoset (s : List (GL (Fin N) K)) (f : GA K N → V) (y : GA K N) : (Ψs X S V).Ch := integ (Hd s (X.nat y)) (cc X S V f y)

def eta (s : List (GL (Fin N) K)) (f : GA K N → V) : (Ψs X S V).Ch := ∑ᶠ q : GA K N ⧸ lev p S J, HomotopyValueAtCoset X S V Hd s f q.out

variable {X S V Hd}

omit [Fact p.Prime] in
theorem emb_eq (γ : GeneralLinearOver K N) : X.emb γ = X.nat (ArtinGalois.Z.iK K N γ) := rfl

omit [Fact p.Prime] in
theorem nat_globalEmbedding_mul (γ : GeneralLinearOver K N) (b : GA K N) : X.nat (ArtinGalois.Z.iK K N γ * b) = X.emb γ * X.nat b := by
  rw [map_mul, emb_eq]

omit [Fact p.Prime] in
theorem nat_emb (γ : GeneralLinearOver K N) (y : GA K N) : X.nat (X.emb γ * y) = ArtinGalois.Z.iK K N γ * X.nat y := by
  rw [map_mul, emb_eq, X.nat_nat]

theorem valid_Ψs : (Ψs X S V).Valid :=
  valid_gsys_of_valid_univ X _ (X.valid_sys (S := S) (A := Set.univ) (U := cong p K N) (π := typedJ S J V))

theorem Zc_eq_zero_of_notMem_cosets {s : List (GL (Fin N) K)} {f : GA K N → V} {y : GA K N} (hy : (y : GA K N ⧸ lev p S J) ∉ cosets (lev p S J) f) :
    HomotopyValueAtCoset X S V Hd s f y = 0 := by
  have : ∀ t b, cc X S V f y t b = 0 := by
    intro t b
    have e : tr (lev p S J) (X.nat b) y f = 0 := tr_eq_zero _ fun a m => by
      by_contra ne; exact hy ⟨a, ne, (QuotientGroup.eq.2 m).symm⟩
    simp only [cc, e]
    exact (Ψs X S V).of_eq_zero (.inr (.inr (zero_mem _)))
  rw [HomotopyValueAtCoset, show cc X S V f y = fun _ _ => 0 from funext fun t => funext fun b => this t b, integ_zero_c]

theorem Zc_mul_right_of_mem_lev (heqv : ∀ (γ : GL (Fin N) K) (s : List (GL (Fin N) K)) (a u : GA K N), u ∈ (lev p S J).comap X.nat →
      Hd (s.map (γ * ·)) (ArtinGalois.Z.iK K N γ * a * u) = (Hd s a).mapDomain fun x => (x.1.map (γ * ·), ArtinGalois.Z.iK K N γ * x.2 * u))
    (s : List (GL (Fin N) K)) (f : GA K N → V) (y : GA K N) {l : GA K N} (hl : l ∈ lev p S J) :
    HomotopyValueAtCoset X S V Hd s f (y * l) = HomotopyValueAtCoset X S V Hd s f y := by
  have hu : X.nat l ∈ (lev p S J).comap X.nat := Subgroup.mem_comap.2 (by rw [X.nat_nat]; exact hl)
  have e := heqv 1 s (X.nat y) (X.nat l) hu
  simp only [one_mul, List.map_id', map_one] at e
  simp only [HomotopyValueAtCoset, map_mul, e, integ_mapDomain]
  refine integ_congr _ fun x _ => ?_
  simp only [cc, map_mul, X.nat_nat, tr_right _ _ _ hl]

theorem Zc_eq_of_mk_eq (heqv : ∀ (γ : GL (Fin N) K) (s : List (GL (Fin N) K)) (a u : GA K N), u ∈ (lev p S J).comap X.nat →
      Hd (s.map (γ * ·)) (ArtinGalois.Z.iK K N γ * a * u) = (Hd s a).mapDomain fun x => (x.1.map (γ * ·), ArtinGalois.Z.iK K N γ * x.2 * u))
    (s : List (GL (Fin N) K)) (f : GA K N → V) {y y' : GA K N} (e : (y : GA K N ⧸ lev p S J) = y') :
    HomotopyValueAtCoset X S V Hd s f y' = HomotopyValueAtCoset X S V Hd s f y := by
  have m := QuotientGroup.eq.1 e
  have : y' = y * (y⁻¹ * y') := by group
  rw [this, Zc_mul_right_of_mem_lev heqv _ _ _ m]

variable (h : IsCompactOpenSubgroupAt S J)
include h

theorem Zc_equivariant (heqv : ∀ (γ : GL (Fin N) K) (s : List (GL (Fin N) K)) (a u : GA K N), u ∈ (lev p S J).comap X.nat →
      Hd (s.map (γ * ·)) (ArtinGalois.Z.iK K N γ * a * u) = (Hd s a).mapDomain fun x => (x.1.map (γ * ·), ArtinGalois.Z.iK K N γ * x.2 * u))
    (s : List (GL (Fin N) K)) {f : GA K N → V} (hf : f ∈ coef S (cong p K N) (typedJ S J V)) (γ : GeneralLinearOver K N) (y : GA K N) :
    HomotopyValueAtCoset X S V Hd (s.map (γ * ·)) ((Ψs X S V).ρ γ f) (X.emb γ * y) = HomotopyValueAtCoset X S V Hd s f y := by
  have e := heqv γ s (X.nat y) 1 (one_mem _)
  simp only [mul_one] at e
  simp only [HomotopyValueAtCoset, nat_emb, e, integ_mapDomain]
  refine integ_congr _ fun x _ => ?_
  simp only [cc, nat_globalEmbedding_mul]
  change (Ψs X S V).of _ (tr (lev p S J) (X.emb γ * X.nat x.2) (X.emb γ * y) (fun a => f ((X.emb γ)⁻¹ * a))) = _
  rw [tr_eqv]
  exact valid_Ψs.of_act γ (tr_mem h V hf _ _)

omit h in
theorem eta_eq (s : List (GL (Fin N) K)) (f : GA K N → V) {Q : Finset (GA K N ⧸ lev p S J)} (hQ : cosets (lev p S J) f ⊆ Q) :
    eta X S V Hd s f = ∑ q ∈ Q, HomotopyValueAtCoset X S V Hd s f q.out := by
  refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
  by_contra m
  exact hq (Zc_eq_zero_of_notMem_cosets (by rw [QuotientGroup.out_eq']; exact fun c => m (hQ c)))

theorem eta_inv (heqv : ∀ (γ : GL (Fin N) K) (s : List (GL (Fin N) K)) (a u : GA K N), u ∈ (lev p S J).comap X.nat →
      Hd (s.map (γ * ·)) (ArtinGalois.Z.iK K N γ * a * u) = (Hd s a).mapDomain fun x => (x.1.map (γ * ·), ArtinGalois.Z.iK K N γ * x.2 * u))
    (s : List (GL (Fin N) K)) {f : GA K N → V} (hf : f ∈ coef S (cong p K N) (typedJ S J V)) (γ : GeneralLinearOver K N) :
    eta X S V Hd (s.map (γ * ·)) ((Ψs X S V).ρ γ f) = eta X S V Hd s f := by
  let e : (GA K N ⧸ lev p S J) ≃ (GA K N ⧸ lev p S J) := MulAction.toPerm (X.emb γ)
  rw [eta, ← finsum_comp_equiv e]
  refine finsum_congr fun q => ?_
  have m : ((X.emb γ * q.out : GA K N) : GA K N ⧸ lev p S J) = (e q).out := by
    rw [QuotientGroup.out_eq', show e q = X.emb γ • q from rfl]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
  rw [Zc_eq_of_mk_eq heqv _ _ m, Zc_equivariant h heqv s hf]

theorem cc_add {f g : GA K N → V} (hf : f ∈ coef S (cong p K N) (typedJ S J V)) (hg : g ∈ coef S (cong p K N) (typedJ S J V))
    (y : GA K N) (t : List (GL (Fin N) K)) (b : GA K N) : cc X S V (f + g) y t b = cc X S V f y t b + cc X S V g y t b := by
  simp only [cc, tr_add]
  exact ((Ψs X S V).isCo_of.lin t).add _ (tr_mem h V hf _ _) _ (tr_mem h V hg _ _)

theorem cc_smul {f : GA K N → V} (hf : f ∈ coef S (cong p K N) (typedJ S J V)) (r : R)
    (y : GA K N) (t : List (GL (Fin N) K)) (b : GA K N) : cc X S V (r • f) y t b = r • cc X S V f y t b := by
  simp only [cc, tr_smul]
  exact ((Ψs X S V).isCo_of.lin t).smul r _ (tr_mem h V hf _ _)

theorem eta_add (s : List (GL (Fin N) K)) {f g : GA K N → V} (hf : f ∈ coef S (cong p K N) (typedJ S J V))
    (hg : g ∈ coef S (cong p K N) (typedJ S J V)) : eta X S V Hd s (f + g) = eta X S V Hd s f + eta X S V Hd s g := by
  let Q := ((finite_cosets_of_mem_coef h V hf).union (finite_cosets_of_mem_coef h V hg)).toFinset
  have hQ : cosets (lev p S J) f ∪ cosets (lev p S J) g ⊆ Q := by simp [Q]
  rw [eta_eq s f (Set.subset_union_left.trans hQ), eta_eq s g (Set.subset_union_right.trans hQ), eta_eq s (f + g), ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [HomotopyValueAtCoset]
    rw [← integ_add]
    exact integ_congr _ fun x _ => cc_add h hf hg _ _ _
  · rintro q ⟨a, ha, rfl⟩
    refine hQ ?_
    by_cases e : f a = 0
    · right; exact ⟨a, by simpa [e] using ha, rfl⟩
    · left; exact ⟨a, e, rfl⟩

theorem eta_smul (s : List (GL (Fin N) K)) {f : GA K N → V} (hf : f ∈ coef S (cong p K N) (typedJ S J V)) (r : R) :
    eta X S V Hd s (r • f) = r • eta X S V Hd s f := by
  let Q := (finite_cosets_of_mem_coef h V hf).toFinset
  have hQ : cosets (lev p S J) f ⊆ Q := by simp [Q]
  rw [eta_eq s f hQ, eta_eq s (r • f), Finset.smul_sum]
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [HomotopyValueAtCoset]
    rw [← integ_smul]
    exact integ_congr _ fun x _ => cc_smul h hf r _ _ _
  · rintro q ⟨a, ha, rfl⟩
    refine hQ ⟨a, fun e => ha (by simp [e]), rfl⟩

theorem isCo_eta (heqv : ∀ (γ : GL (Fin N) K) (s : List (GL (Fin N) K)) (a u : GA K N), u ∈ (lev p S J).comap X.nat →
      Hd (s.map (γ * ·)) (ArtinGalois.Z.iK K N γ * a * u) = (Hd s a).mapDomain fun x => (x.1.map (γ * ·), ArtinGalois.Z.iK K N γ * x.2 * u)) (hnil : Hd [] = 0) : (Ψs X S V).IsCo (eta X S V Hd) where
  nil f := by
    have : ∀ y, HomotopyValueAtCoset X S V Hd [] f y = 0 := fun y => by simp [HomotopyValueAtCoset, hnil, ArtinSoluble.L.Op.integ]
    simp [eta, this]
  lin s := ⟨fun a ha b hb => eta_add h s ha hb, fun r a ha => eta_smul h s ha r⟩
  null s a _ ha := by
    have e : a = 0 := ha
    subst e
    have : ∀ y, HomotopyValueAtCoset X S V Hd s (0 : GA K N → V) y = 0 := fun y => Zc_eq_zero_of_notMem_cosets (by rintro ⟨b, hb, -⟩; exact hb rfl)
    simp [eta, this]
  inv γ s a ha _ := eta_inv h heqv s ha γ

omit h in
theorem of_sum (s : List (GL (Fin N) K)) {ι : Type} (Q : Finset ι) (g : ι → GA K N → V)
    (hg : ∀ i ∈ Q, g i ∈ coef S (cong p K N) (typedJ S J V)) :
    (Ψs X S V).of s (∑ i ∈ Q, g i) = ∑ i ∈ Q, (Ψs X S V).of s (g i) := by
  induction Q using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ((Ψs X S V).isCo_of.lin s).zero
  | insert a Q ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ((Ψs X S V).isCo_of.lin s).add _ (hg a (by simp)) _
      (sum_mem fun i m => hg i (by simp [m])), ih fun i m => hg i (by simp [m])]

end main

section dom
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {S : Set (Pl K)} {J : Subgroup (GA K N)}
  {R : Type} [CommRing R] (V : Rep.{0} R J)

theorem dom_Ψs [IsNoetherianRing R] [Module.Finite R V] (h : IsCompactOpenSubgroupAt S J) (neat : IsNeatAtPlaces X S J) : Dom R (Ψs X S V).Ch := by
  have := X.totallyComplex
  obtain ⟨T, P, Hd, hnil, hlen, heqv, hP, hid⟩ := (isNeat_comap_lev X h neat).exists_dominate
  have v : (Ψs X S V).Valid := valid_Ψs
  have co := isCo_eta (X := X) (V := V) h heqv hnil
  let φ : (y : List (GL (Fin N) K) × GA K N) → ↥(coef S (cong p K N) (typedJ S J V) ⊓ onCoset (lev p S J) (X.nat y.2)) →ₗ[R] (Ψs X S V).Ch :=
    fun y => { toFun := fun g => (Ψs X S V).of y.1 g.1
               map_add' := fun g g' => ((Ψs X S V).isCo_of.lin y.1).add _ g.2.1 _ g'.2.1
               map_smul' := fun r g => ((Ψs X S V).isCo_of.lin y.1).smul r _ g.2.1 }
  let F : Submodule R (Ψs X S V).Ch := T.sup fun y => LinearMap.range (φ y)
  refine ⟨(Ψs X S V).desc (eta X S V Hd), F, ?_, ?_, ?_⟩
  · refine Submodule.fg_finset_sup T _ fun y _ => ?_
    have := finite_onCoset (p := p) h V (X.nat y.2)
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  · intro n x hx
    refine (Ψs X S V).mem_of_deg ((Ψs X S V).desc (eta X S V Hd)) (S := DifferentialGrading.X (n + 1)) (fun s a ha l => ?_) hx
    rw [co.desc_of ha, eta_eq s a (Q := (finite_cosets_of_mem_coef h V ha).toFinset) (by simp)]
    refine sum_mem fun q _ => integ_mem _ fun x m => (Ψs X S V).of_mem ?_
    rw [hlen _ _ x m]; push_cast; omega
  · intro x
    induction x using Sys.Ch.ind' with
    | zero => simp
    | add x y a b =>
      have e : x + y - d ((Ψs X S V).desc (eta X S V Hd) (x + y)) - (Ψs X S V).desc (eta X S V Hd) (d (x + y)) =
          (x - d ((Ψs X S V).desc (eta X S V Hd) x) - (Ψs X S V).desc (eta X S V Hd) (d x)) +
          (y - d ((Ψs X S V).desc (eta X S V Hd) y) - (Ψs X S V).desc (eta X S V Hd) (d y)) := by
        simp only [map_add]; abel
      rw [e]; exact add_mem a b
    | of s _ f hf =>
      let Q := (finite_cosets_of_mem_coef h V hf).toFinset
      have hQ : cosets (lev p S J) f ⊆ Q := by simp [Q]
      have e1 : (Ψs X S V).of s f = ∑ q ∈ Q, (Ψs X S V).of s (tr (lev p S J) q.out q.out f) := by
        conv_lhs => rw [← sum_tr (lev p S J) f hQ]
        exact of_sum s Q _ fun q _ => tr_mem h V hf _ _
      have hdZ : ∀ (t : List (GL (Fin N) K)) (y : GA K N), d (HomotopyValueAtCoset X S V Hd t f y) = integ (Hd t (X.nat y)) (cob (cc X S V f y)) := by
        intro t y
        rw [HomotopyValueAtCoset, ← integ_map _ _ (DifferentialGrading.d (M := (Ψs X S V).Ch))]
        refine integ_congr _ fun z _ => ?_
        simp only [cc]
        rw [v.d_of (tr_mem h V hf _ _), ArtinSoluble.Z.K.cob_apply]
        rfl
      have e2 : d ((Ψs X S V).desc (eta X S V Hd) ((Ψs X S V).of s f)) =
          ∑ q ∈ Q, integ (Hd s (X.nat q.out)) (cob (cc X S V f q.out)) := by
        rw [co.desc_of hf, eta_eq s f hQ, map_sum]
        exact Finset.sum_congr rfl fun q _ => hdZ s q.out
      have e3 : (Ψs X S V).desc (eta X S V Hd) (d ((Ψs X S V).of s f)) =
          ∑ q ∈ Q, cob (fun t => HomotopyValueAtCoset X S V Hd t f q.out) s := by
        rw [v.d_of hf, ArtinSoluble.Z.K.map_cob]
        rw [← ArtinSoluble.Z.K.cob_sum]
        refine ArtinSoluble.Z.K.cob_congr fun t _ _ => ?_
        rw [co.desc_of (show f ∈ (Ψs X S V).sub t from hf), eta_eq t f hQ]
      have e4 : ∀ q ∈ Q, (Ψs X S V).of s (tr (lev p S J) q.out q.out f) =
          integ (P s (X.nat q.out)) (cc X S V f q.out) + integ (Hd s (X.nat q.out)) (cob (cc X S V f q.out)) +
            cob (fun t => HomotopyValueAtCoset X S V Hd t f q.out) s := by
        intro q _
        have := hid (Ψs X S V).Ch (cc X S V f q.out) (funext fun b => (Ψs X S V).of_eq_zero (.inl rfl)) s (X.nat q.out)
        rw [ArtinSoluble.Z.K.cob_apply] at this
        simp only [cc, X.nat_nat] at this
        exact this
      have e5 : (Ψs X S V).of s f - d ((Ψs X S V).desc (eta X S V Hd) ((Ψs X S V).of s f)) -
          (Ψs X S V).desc (eta X S V Hd) (d ((Ψs X S V).of s f)) = ∑ q ∈ Q, integ (P s (X.nat q.out)) (cc X S V f q.out) := by
        rw [e2, e3, e1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q m => ?_
        rw [e4 q m]; abel
      rw [e5]
      refine sum_mem fun q _ => integ_mem _ fun x m => ?_
      obtain ⟨z, hz, γ, u, hu, rfl⟩ := hP s _ x m
      have hu' : X.nat u ∈ lev p S J := hu
      set g' := tr (lev p S J) (X.nat (ArtinGalois.Z.iK K N γ * z.2 * u)) q.out f with hg'
      have mg' : g' ∈ coef S (cong p K N) (typedJ S J V) := tr_mem h V hf _ _
      have mg'' : (Ψs X S V).ρ γ⁻¹ g' ∈ coef S (cong p K N) (typedJ S J V) := v.sub_act γ⁻¹ [] g' mg'
      have back : (Ψs X S V).ρ γ ((Ψs X S V).ρ γ⁻¹ g') = g' := by rw [← v.ρ_mul, mul_inv_cancel, v.ρ_one]
      have co' : (Ψs X S V).ρ γ⁻¹ g' ∈ onCoset (R := R) (lev p S J) (X.nat z.2) := by
        intro a ha
        by_contra ne
        have m2 := tr_support (lev p S J) ne
        apply ha
        have e6 : (X.nat (ArtinGalois.Z.iK K N γ * z.2 * u))⁻¹ * ((X.emb γ⁻¹)⁻¹ * a) = (X.nat u)⁻¹ * ((X.nat z.2)⁻¹ * a) := by
          rw [map_mul, nat_globalEmbedding_mul, map_inv]; group
        rw [e6] at m2
        simpa using (lev p S J).mul_mem hu' m2
      change cc X S V f q.out _ _ ∈ F
      simp only [cc]
      rw [← hg', ← back]
      change (Ψs X S V).of (z.1.map ((Ψs X S V).act γ)) ((Ψs X S V).ρ γ ((Ψs X S V).ρ γ⁻¹ g')) ∈ F
      rw [v.of_act γ mg'']
      exact (Finset.le_sup (f := fun y => LinearMap.range (φ y)) hz) ⟨⟨_, mg'', co'⟩, rfl⟩

end dom

end ArtinAllFieldsProofs.NeatLevelResolution
