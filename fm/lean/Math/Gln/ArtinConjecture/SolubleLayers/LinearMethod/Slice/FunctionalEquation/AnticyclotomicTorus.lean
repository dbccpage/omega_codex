import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Symmetry
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceFunctionalEquation
open Function KuriharaNumbers
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O ι σ : Type} [CommRing O] [Fintype ι] [DecidableEq ι] [Fintype σ]
  {L L' : LimitField p} [D.B.Over L.toSubgroup] [D.B.Over L'.toSubgroup] {S S' : KuriharaLevel D.K} {T : KuriharaLevel L} {T' : KuriharaLevel L'} {Z Z' : Set (Place p)} {g u : 𝔾 p}

theorem cl_inv (H : Subgroup (𝔾 p)) (g) : cl H Z g⁻¹ = (cl H Z g)⁻¹ := by
  by_cases h : g ∈ H
  · rw [cl_of_mem h, cl_of_mem (inv_mem h), ← map_inv]; rfl
  · simp [cl, h]

theorem cl_all {H : Subgroup (𝔾 p)} {P : Cl H Z → Prop} (h : ∀ g ∈ H, P (cl H Z g)) : ∀ a, P a :=
  (toCl_surjective _ _).forall.2 fun g => cl_coe g ▸ h g g.2

variable (D Z) in
def tt (g : 𝔾 p) : D.T Z := D.classGroupToMinusQuotient Z (cl D.K.toSubgroup Z g)

theorem tt_eq (h : g ∈ D.K.toSubgroup) : tt D Z g = D.toT Z ⟨g, h⟩ := congrArg (D.classGroupToMinusQuotient Z) (cl_of_mem h)
theorem tt_inv (g) : tt D Z g⁻¹ = (tt D Z g)⁻¹ := by rw [tt, cl_inv, map_inv, tt]
theorem tt_conj (h : g ∈ D.K.toSubgroup) (u) : tt D Z (g * u * g⁻¹) = tt D Z u := congrArg (D.classGroupToMinusQuotient Z) (System.cl_conj h u)
theorem tt_c (h : g ∈ D.K.toSubgroup) : tt D Z (D.c * g * D.c⁻¹) = (tt D Z g)⁻¹ := by
  rw [tt_eq h, ← D.toT_cK_eq_inv]; exact tt_eq _

theorem exists_anti (st : IsStable D.Kc Z) (F : Cl D.K.toSubgroup Z →ₜ* Multiplicative ℤ_[p]) : ∃ l : D.T Z →ₜ* Multiplicative ℤ_[p],
    ∀ g ∈ D.K.toSubgroup, l (tt D Z g) = F (cl _ Z g) / F (cl _ Z (D.c * g * D.c⁻¹)) := by
  obtain ⟨a, ha⟩ : ∃ a : D.GK →ₜ* Multiplicative ℤ_[p], ∀ g, a g = F (cl _ Z g) / F (cl _ Z (D.c * g * D.c⁻¹)) :=
    ⟨F.comp (toCl _ _) * ((F.comp (toCl _ _)).comp D.cK)⁻¹, fun g => by rw [← D.coe_conj_complexConjugation, cl_coe, cl_coe, div_eq_mul_inv]; rfl⟩
  refine (BaseAux.descend (D.toT Z) toTor_surjective a fun g e => toTor_eq_one.1 e (fun g => (a g).toAdd)
    ⟨a.continuous, map_mul a, fun w n g m => (?_ : a g = 1), fun g h e => (?_ : a h = (a g)⁻¹)⟩).imp fun l e g m => by rw [tt_eq m, e, ha]
  · rw [ha, cl_eq_one_of_mem_I n m, cl_eq_one_of_mem_I (mt (st.smul_mem_iff D.conjugation_mem_conjugationFixedField).1 n) (Place.conj_mem_I_smul.2 m), div_self']
  · rw [ha, ha, e, inv_div, ← System.cl_conj (D.N_le_K D.c_sq) g.1]; simp only [mul_assoc, mul_inv_rev]

scoped instance (S : KuriharaLevel D.K) : IsFiniteZpModule p (D.T S.S) := D.zpFinite_T S.level.1

scoped instance (S : KuriharaLevel D.K) : D.B.HasEll (L := D.K) (D.toT S.S) :=
  D.B.hasEll_mk ((⊥ : LagrangianBundles.Lev D).edge.ℓ.comp (D.TorusToGamma S.level.2)) (⊥ : LagrangianBundles.Lev D).hasEll.ellOn_apply

abbrev ed (S : KuriharaLevel D.K) : Edge p (D.T S.S) := D.B.edge (L := D.K) (D.toT S.S)

def hom (le : L ≤ D.K) (h : S.S ⊆ T.S) : Cl L.toSubgroup T.S →ₜ* D.T S.S := (D.classGroupToMinusQuotient S.S).comp (Cl.map le h)

section
variable (le : L ≤ D.K) (h : S.S ⊆ T.S)

theorem hom_cl (m : g ∈ L.toSubgroup) : hom le h (cl _ _ g) = tt D S.S g := congrArg (D.classGroupToMinusQuotient S.S) (Cl.map_cl _ _ m)

theorem isHom : (Fam.edge D.B L T.S).IsHom (ed S) (hom le h) :=
  Lead.isHom_of D.B le _ fun _ _ g _ => by rw [← cl_coe, hom_cl _ _ g.2, tt_eq]

variable (X) in
def pr : Rg D.B X.Λ T →+* (ed S).𝔸 X.Λ := Edge.map (isHom le h) (.id X.Λ)

abbrev tw (j : (ed S).𝔸 X.Λ →+* O) : BoundaryTwist D.B L X.Λ O := ⟨T, j.comp (pr X le h)⟩

theorem pr_down_eq_pr_trans (l : L' ≤ L) (k : T.S ⊆ T'.S) (r) : pr X le h (Fam.down D.B l k (.id X.Λ) r) = pr X (l.trans le) (h.trans k) r :=
  Lead.map_map _ _ _ (cl_all fun _ m => (congrArg _ (Cl.map_cl _ _ m)).trans ((hom_cl le h (l m)).trans (hom_cl _ _ m).symm)) r

theorem proj_map_conj_inv (hL : ∀ g ∈ L.toSubgroup, D.c * g * D.c⁻¹ ∈ L.toSubgroup) (hT : ∀ w, D.c • w ∈ T.S → w ∈ T.S) (r) :
    pr X le h (Edge.map (Fam.isHom_conj_inv D.B D.c hL hT) (.id X.Λ) r) = pr X le h r :=
  Lead.map_map _ _ _ (cl_all fun g m => show hom le h (Cl.conj D.c hL hT _)⁻¹ = _ by
    rw [map_inv, Cl.conj_cl _ _ m, hom_cl _ _ m, hom_cl _ _ (hL g m), tt_c (le m), inv_inv]) r

variable (j : (ed S).𝔸 X.Λ →+* O)

theorem tw_raise {U : KuriharaLevel L} (k : T ≤ U) : (tw le h j).raise k = tw le (h.trans (BoundaryExpansions.sub k)) j :=
  congrArg (BoundaryTwist.mk U) (RingHom.ext fun r => congrArg j (pr_down_eq_pr_trans le h le_rfl _ r))

theorem tw_res (l : L' ≤ L) : (tw le h j).res l = tw (T := T.res l) (l.trans le) h j :=
  congrArg (BoundaryTwist.mk _) (RingHom.ext fun r => congrArg j (pr_down_eq_pr_trans le h l _ r))

theorem twistCharacter_eq_iwasawa_of (m : g ∈ L.toSubgroup) : (tw le h j).ch g = j (algebraMap _ _ (Iwasawa.of X.Λ (tt D S.S g))) :=
  congrArg j ((Edge.map_algebraMap ..).trans (by rw [Iwasawa.mapCoeff_of, Iwasawa.push_of, hom_cl le h m]))

theorem tw_coef (a) : (tw le h j).coef a = j (algebraMap _ _ (algebraMap X.Λ (Iwasawa X.Λ (D.T S.S)) a)) :=
  congrArg j ((Edge.map_algebraMap ..).trans (by rw [Iwasawa.mapCoeff_algebraMap, AlgHom.commutes]; rfl))

theorem deform {U : KuriharaLevel L} (l : S.S ⊆ S'.S) (k : T ≤ U) (h' : S'.S ⊆ U.S) {g : ι → 𝔾 p} (m : ∀ i, g i ∈ L.toSubgroup)
    (free : IsFreeFamily p fun i => tt D S'.S (g i)) (b : ι → O) : ∃ J : (ed S').𝔸 X.Λ →+* PowerSeries O,
    (∀ r, ((tw le h' J).f r).constantCoeff = (tw le h j).f (lower k r)) ∧ (∀ a, (tw le h' J).coef a = .C ((tw le h j).coef a)) ∧
      ∀ i, (tw le h' J).ch (g i) = .C ((tw le h j).ch (g i)) * (1 + .C (b i) * .X) := by
  have ρ : (ed S').IsHom (ed S) (Tor.map _ D.c l) := Lead.isHom_of D.B le_rfl _ fun _ _ _ _ => rfl
  have e {g} (m : g ∈ L.toSubgroup) : Tor.map _ D.c l (tt D S'.S g) = tt D S.S g := by rw [tt_eq (le m), tt_eq (le m)]; rfl
  obtain ⟨J, J1, J2, J3⟩ := Sym.deform free (j.comp (Edge.map ρ (.id X.Λ))) b
  refine ⟨J, fun r => (J1 _).trans (congrArg j (.trans ?_ (pr_down_eq_pr_trans le h le_rfl (BoundaryExpansions.sub k) r).symm)), fun a => ?_, fun i => ?_⟩
  · exact Lead.map_map _ _ _ (cl_all fun _ m => by rw [hom_cl _ _ m, hom_cl _ _ m, e m]) r
  · rw [tw_coef, tw_coef, J2, RingHom.comp_apply, Edge.map_algebraMap, Iwasawa.mapCoeff_algebraMap, AlgHom.commutes]; rfl
  · rw [twistCharacter_eq_iwasawa_of _ _ _ (m i), twistCharacter_eq_iwasawa_of _ _ _ (m i), J3, RingHom.comp_apply, Edge.map_algebraMap, Iwasawa.mapCoeff_of, Iwasawa.push_of, e (m i)]

end

theorem isArc {x : BoundaryTwist D.B L X.Λ O} {F : BoundaryTwist D.B L X.Λ (PowerSeries O)} {Q : ι → Marked p} {a b : ι → O} (le : x.T ≤ F.T)
    (k : ∀ r, (F.f r).constantCoeff = x.f (lower le r)) (c : ∀ c, F.coef c = .C (x.coef c)) (m : ∀ i, (Q i).w ∈ F.T.S)
    (t : ∀ i, (F.ch (Q i).τ).coeff 1 = x.ch (Q i).τ * a i) (f : ∀ i, (F.ch (Q i).φ).coeff 1 = -(x.ch (Q i).φ * b i)) : x.IsArc F Q a b :=
  ⟨le, m, k, fun r => (k _).trans (congrArg x.f (BoundaryExpansions.lower_alg le r)), c, t, f⟩

def lv (S : LagrangianBundles.Lev D) : KuriharaLevel D.K := ⟨S.S, S.level⟩

theorem anti_iff {x : Pt X O} : x.Anti ↔ ∃ (S : LagrangianBundles.Lev D) (h : (lv S).S ⊆ x.T.lv.S) (j : _ →+* O), x.f = j.comp (pr X le_rfl h) := .rfl

theorem exists_deep_sliceModulus (S : LagrangianBundles.Lev D) (h : S.S ⊆ Z) (r : D.R ⊆ Z) :
    ∃ T : SliceModulus D, (lv S).S ⊆ T.lv.S ∧ T.S ⊆ Z ∧ ∀ w ∈ T.S, w ∉ pPlaces p → w.IsDeep D.K :=
  ⟨⟨⟨_, S.level.union (D.R_primeSet.mono D.K_le_F)⟩, Set.subset_union_right, fun w => Or.imp (S.cStable w) (D.R_primeSet.stable _ D.c_mem_F w),
    fun w m n => m.elim (S.good w · n |>.1) D.R_good⟩, Set.subset_union_left, Set.union_subset h r, fun w m n => m.elim (S.good w · n |>.2) (D.R_deep w)⟩

theorem prime_eq_union_prime_conj (w : Place p) : w.prime D.Kc = w.prime D.K ∪ (D.c • w).prime D.K := by
  refine subset_antisymm ?_ (Set.union_subset (fun _ => G.Fld.up D.setting_le_conjugationFixedField) fun _ m => G.Fld.tr (G.Fld.up D.setting_le_conjugationFixedField m) ⟨_, D.conjugation_mem_conjugationFixedField, rfl⟩)
  rintro _ ⟨g, m, rfl⟩
  exact (D.mem_Kc.1 m).imp (⟨g, ·, rfl⟩) fun m => ⟨_, D.conj_mem_K D.c_mem_F m, by simp [mul_smul]⟩

variable (D Z) in
structure Fine : Prop where
  ps : IsPrimeSet D.Kc Z
  good : ∀ w ∈ Z, D.Good w ∧ w.IsDeep D.K

theorem good_prime {w v : Place p} (a : D.Good w) (b : w.IsDeep D.K) (m : v ∈ w.prime D.Kc) : D.Good v ∧ v.IsDeep D.K := by
  obtain ⟨g, m, rfl⟩ := m
  exact ⟨(D.good_smul (D.basicData_Kc_le_F m)).2 a, b.conj (G.Fld.nm_of_mem_Kc₂ m)⟩

theorem fine_pairs {z : σ → Marked p} (a : ∀ i, D.Good (z i).w) (b : ∀ i, (z i).IsDeep D.K) : Fine D (⋃ i, (pairs D z i).w.prime D.K) := by
  rw [show ⋃ i, (pairs D z i).w.prime D.K = ⋃ i, (z i).w.prime D.Kc by simp only [prime_eq_union_prime_conj, Set.iUnion_sum, Set.iUnion_union_distrib]; rfl]
  exact ⟨System.isPrimeSet_iUnion _, fun w m => let ⟨i, m⟩ := Set.mem_iUnion.1 m; good_prime (a i) (b i).deep m⟩

def Fine.md (h : Fine D Z) (T : SliceModulus D) : SliceModulus D := ⟨⟨_, T.lv.level.union (h.1.mono D.setting_le_conjugationFixedField)⟩, fun _ m => .inl (T.R_subset m),
  fun w => Or.imp (T.cStable w) (h.1.stable _ D.conjugation_mem_conjugationFixedField w), fun w m n => m.elim (T.good w · n) (h.2 w · |>.1)⟩

def Fine.lev (h : Fine D Z) (T : LagrangianBundles.Lev D) : LagrangianBundles.Lev D := ⟨_, T.level.union (h.1.mono D.setting_le_conjugationFixedField),
  fun w => Or.imp (T.cStable w) (h.1.stable _ D.conjugation_mem_conjugationFixedField w), fun w m n => m.elim (T.good w · n) (h.2 w)⟩

theorem mem_primes {κ : Type} {H : Subgroup (𝔾 p)} (Q : κ → Marked p) (i) : (Q i).w ∈ ⋃ i, (Q i).w.prime H := Set.mem_iUnion.2 ⟨i, Place.mem_prime_self ..⟩

end ArtinSoluble.L.SliceTheory.SliceFunctionalEquation
