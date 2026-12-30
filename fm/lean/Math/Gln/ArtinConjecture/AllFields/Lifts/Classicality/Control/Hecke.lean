import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.Levels
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationStatement
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
open Top Top.InductionDescent₂ MonoidAlgebra MulAction
variable {K O : Type} [Field K] [NumberField K] [CommRing O] {N b : ℕ} {v : Pl K}

theorem invTranspose_mem_maxCompact {k : GL (Fin N) (Fv K v)} (h : k ∈ Loc.maxCompact _ _) : it k ∈ Loc.maxCompact _ _ :=
  Loc.mem_maxCompact.2 fun i j => (Loc.mem_maxCompact.1 h j i).symm

theorem invTranspose_invTranspose₁₁ (x : GL (Fin N) (Fv K v)) : it (it x) = x := rfl

theorem inv_it_dg_mul_tk_mem_maxCompact (i : Fin N) : (it (dg v i))⁻¹ * UnitaryTraceFormula.tk v N (i + 1) ∈ Loc.maxCompact (Fin N) (Fv K v) := by
  have u := Classical.epsilon_spec (Loc.exists_isUniformizer v)
  have e := le_antisymm (((SymplecticTransfer.norm_lt_one_iff ..).1 u.1).trans (SymplecticTransfer.norm_unif v).ge) (u.2 _ ((SymplecticTransfer.norm_lt_one_iff ..).2 (SymplecticTransfer.norm_unif v).le))
  rw [dg, map_inv, it_diag_eq_inv, inv_inv, show UnitaryTraceFormula.tk v N (i + 1) = Loc.diag fun j : Fin N => SymplecticTransfer.unif v ^ (if j.1 < i + 1 then 1 else 0 : ℤ) from Units.ext rfl,
    ← map_inv, ← map_mul, Loc.mem_maxCompact, ← map_inv, val_diag, val_diag]
  intro j l
  obtain rfl | ne := eq_or_ne j l
  · by_cases h : j ≤ i <;> simp [Loc.onSet, Nat.lt_succ_iff, h, e]
  · simp [ne]

theorem symm_reps {G : Type} [Group G] {U : Subgroup G} (it : G →* G) (it_it : ∀ x, it (it x) = x) (it_mem : ∀ {k}, k ∈ U → it k ∈ U)
    (finite_orb : ∀ x : G ⧸ U, (orbit U x).Finite) {d d' : G} (hd : it d = d⁻¹) (hd' : (it d)⁻¹ * d' ∈ U) : ∃ r : G ⧸ U → G, ∀ {M : Type} [AddCommGroup M] (F : G → M),
    (∀ x, ∀ k ∈ U, F (x * k) = F x) → hs U d F = ∑ x ∈ (finite_orb d).toFinset, F (r x) ∧ hs U d' F = ∑ x ∈ (finite_orb d).toFinset, F (r x)⁻¹ := by
  have ex (x) (m : x ∈ (finite_orb d).toFinset) : ∃ r, QuotientGroup.mk r = x ∧ it r = r⁻¹ := by
    obtain ⟨k, rfl⟩ := (Set.Finite.mem_toFinset _).1 m
    exact ⟨k * d * (it k.1)⁻¹, QuotientGroup.mk_mul_of_mem _ (inv_mem (it_mem k.2)), by simp [hd, it_it, mul_assoc]⟩
  choose! r hr sy using ex
  refine ⟨r, fun {M} _ F hF => ⟨?_, ?_⟩⟩
  · exact (finsum_mem_eq_finite_toFinset_sum _ (finite_orb _)).trans (Finset.sum_congr rfl fun x m => by rw [← out_inv hF (r x), hr x m])
  obtain ⟨φ, hφ⟩ : ∃ φ : G ⧸ U → G ⧸ U, ∀ x, φ (QuotientGroup.mk x) = QuotientGroup.mk (it x) :=
    ⟨fun x => QuotientGroup.mk (it x.out), fun x => QuotientGroup.eq.2 (by simpa using it_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk x))))⟩
  have inv : ∀ x, φ (φ x) = x := QuotientGroup.forall_mk.2 (by simp [hφ, it_it])
  have orb {g x} (m : x ∈ (finite_orb (QuotientGroup.mk g)).toFinset) : φ x ∈ (finite_orb (QuotientGroup.mk (it g))).toFinset := by
    obtain ⟨k, rfl⟩ := (Set.Finite.mem_toFinset _).1 m
    exact (Set.Finite.mem_toFinset _).2 ⟨⟨_, it_mem k.2⟩, ((hφ (k * g)).trans (congrArg _ (it.map_mul ..))).symm⟩
  rw [hs, ← QuotientGroup.eq.2 hd', finsum_mem_eq_finite_toFinset_sum _ (finite_orb _)]
  exact (Finset.sum_nbij' φ φ (fun _ => orb) (fun _ m => it_it d ▸ orb m) (fun _ _ => inv _) (fun _ _ => inv _) fun x m => by
    rw [← sy x m, ← out_inv hF, ← hφ, hr x m]).symm

variable (v) in
theorem exists_reps (i : Fin N) : ∃ r : _ → GL (Fin N) (Fv K v), ∀ {M : Type} [AddCommGroup M] (F : GL (Fin N) (Fv K v) → M),
    (∀ x, ∀ k ∈ Loc.maxCompact _ _, F (x * k) = F x) → hs (Loc.maxCompact _ _) (dg v i) F = ∑ x ∈ cosets v i, F (r x) ∧
      hs (Loc.maxCompact _ _) (UnitaryTraceFormula.tk v N (i + 1)) F = ∑ x ∈ cosets v i, F (r x)⁻¹ := by
  exact symm_reps (U := Loc.maxCompact (Fin N) (Fv K v)) (d := dg v i) (it (F := Fv K v) (N := N)) (invTranspose_invTranspose₁₁ (v := v) (N := N)) (invTranspose_mem_maxCompact (v := v) (N := N))
    (finite_orb (v := v) (N := N)) (by rw [dg, map_inv, it_diag_eq_inv]) (inv_it_dg_mul_tk_mem_maxCompact i)

section
variable {G : Type} [Group G] {J : Subgroup G}

theorem cos (g : G) {k} (h : k ∈ J) : (ArithmeticGroupCohomology.Level.triv O J).ideal.mkQ (single (g * k) 1) = (ArithmeticGroupCohomology.Level.triv O J).ideal.mkQ (single g 1) := by
  have : single k 1 - 1 ∈ (ArithmeticGroupCohomology.Level.triv O J).ideal := Ideal.subset_span ⟨⟨k, h⟩, rfl⟩
  exact (Submodule.Quotient.eq _).2 (by simpa [mul_sub] using Ideal.mul_mem_left _ (single g 1) this)

theorem mem_hecke {x} (h : ∀ k ∈ J, (ArithmeticGroupCohomology.Level.triv O J).ideal.mkQ (single k 1 * x) = (ArithmeticGroupCohomology.Level.triv O J).ideal.mkQ x) : x ∈ (ArithmeticGroupCohomology.Level.triv O J).hecke :=
  (Ideal.span_le (I := Submodule.comap (LinearMap.toSpanSingleton _ _ x) (ArithmeticGroupCohomology.Level.triv O J).ideal)).2 (Set.range_subset_iff.2 fun k => by
    change (single k.1 1 - 1) * x ∈ (ArithmeticGroupCohomology.Level.triv O J).ideal
    rw [sub_mul, one_mul]; exact (Submodule.Quotient.eq _).1 (h k k.2))

def tr (ι : O →+* ℂ) : MonoidAlgebra O G →+ MonoidAlgebra ℂ G := .mk' (fun x => mapRingHom G ι (IntegralWeightHeckeData.tr x)) (by simp [IntegralWeightHeckeData.tr, mapDomain_add])

theorem tr_single (ι : O →+* ℂ) (g : G) (a) : tr ι (single g a) = single g⁻¹ (ι a) := by simp [tr, IntegralWeightHeckeData.tr]

theorem tr_mul (ι : O →+* ℂ) (x y : MonoidAlgebra O G) : tr ι (x * y) = tr ι y * tr ι x := by
  induction x using MonoidAlgebra.induction_linear with
  | single g a => induction y using MonoidAlgebra.induction_linear <;> simp [*, tr_single, mul_add, add_mul, mul_comm a]
  | _ => simp [*, mul_add, add_mul]
end

structure Stands (c : Chr K N O) (P : Pl K → Prop) (ι : O →+* ℂ) (a : (ArithmeticGroupCohomology.Level.triv ℂ (Lev N b c.S)).Act (MvPolynomial ({v // v ∉ c.S} × Fin N) ℂ))
    (T : MvPolynomial ({v // v ∉ c.S} × Fin N) O) (x : MonoidAlgebra O (GLa K N)) : Prop where
  off : ∀ h ∈ x.coeff.support, ∀ w ∈ c.S, localComponentGL w h = 1
  mem : x ∈ (ArithmeticGroupCohomology.Level.triv O (Off N b c.S P)).hecke
  eq : ∀ (M : Type) [AddCommGroup M] [Module O M] (f : c.ind M), (act (T.rename fun x => (x.1.1, x.2)) f).1 = ArithmeticGroupCohomology.transl M x f.1
  dual : a.op (T.map ι) - tr ι x ∈ (ArithmeticGroupCohomology.Level.triv ℂ (Lev N b c.S)).ideal

variable {c : Chr K N O} {P : Pl K → Prop} {ι : O →+* ℂ} {a : (ArithmeticGroupCohomology.Level.triv ℂ (Lev N b c.S)).Act (MvPolynomial ({v // v ∉ c.S} × Fin N) ℂ)}

theorem Stands.const (r : O) : Stands c P ι a (.C r) (algebraMap _ _ r) :=
  ⟨fun h m w _ => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset m), map_one], algebraMap_mem _ r,
    fun M _ _ f => by rw [MvPolynomial.rename_C, act_C, AlgHom.commutes]; rfl, by simpa [tr_single] using a.alg (ι r)⟩

theorem Stands.add {s t x y} (h : Stands c P ι a s x) (k : Stands c P ι a t y) : Stands c P ι a (s + t) (x + y) := by
  refine ⟨fun g m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (h.1 g) (k.1 g), add_mem h.2 k.2, fun M _ _ f => by simp [act_add, h.3, k.3], ?_⟩
  have := add_mem (a.add (s.map ι) (t.map ι)) (add_mem h.4 k.4)
  rwa [sub_add_sub_comm _ (tr ι x), sub_add_sub_cancel, ← map_add, ← map_add] at this

theorem Stands.mul {s t x y} (h : Stands c P ι a s x) (k : Stands c P ι a t y) : Stands c P ι a (s * t) (x * y) := by
  refine ⟨fun g m w hw => ?_, mul_mem h.2 k.2, fun M _ _ f => by simp [act_mul, h.3, k.3], ?_⟩
  · obtain ⟨u, hu, z, hz, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset x y m)
    rw [map_mul, h.1 u hu w hw, k.1 z hz w hw, one_mul]
  have := add_mem (a.mul (t.map ι) (s.map ι)) (add_mem (a.mem (s.map ι) _ k.4) (Ideal.mul_mem_left _ (tr ι y) h.4))
  rwa [sub_mul, mul_sub, sub_add_sub_cancel, sub_add_sub_cancel, ← tr_mul, ← map_mul, mul_comm t] at this

theorem loc_mem {J : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w))} {k} (h : k ∈ J v) : localToAdelicGL v k ∈ ArithmeticGroupCohomology.prodGL J := Subgroup.mem_iInf.2 fun w => by
  obtain rfl | ne := eq_or_ne w v
  exacts [by simpa [cmp_loc] using h, by simp [cmp_loc_ne ne]]

variable (sph : ∀ x : {v // v ∉ c.S} × Fin N,
  a.op (.X x) - ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin N)) (UnitaryTraceFormula.tk x.1.1 N (x.2 + 1)) ∈ (ArithmeticGroupCohomology.Level.triv ℂ (Lev N b c.S)).ideal)
include sph

theorem stands_X (le : ∀ w, P w → w ∈ c.S) (hv : v ∉ c.S) (i) : ∃ x, Stands c P ι a (.X (⟨v, hv⟩, i)) x := by
  obtain ⟨r, H⟩ := exists_reps v i
  refine ⟨∑ x ∈ cosets v i, single (localToAdelicGL v (r x)) 1, fun h m w hw => ?_, mem_hecke fun k m => ?_, fun M _ _ f => funext fun g => ?_, ?_⟩
  · rw [coeff_sum] at m
    obtain ⟨x, -, m⟩ := Finsupp.mem_support_finsetSum _ m
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset m), cmp_loc_ne (ne_of_mem_of_not_mem hw hv)]
  · have np := mt (le v) hv
    have mem {k} (h : k ∈ Loc.maxCompact _ _) : localToAdelicGL v k ∈ Off N b c.S P := loc_mem (by rwa [if_neg np, lev_off hv])
    have kv := (lev_off hv).le ((mem_split.1 m v).2 np)
    let F (x) := (ArithmeticGroupCohomology.Level.triv O (Off N b c.S P)).ideal.mkQ (single (localToAdelicGL v x) 1)
    have hF (x k) (h : k ∈ Loc.maxCompact _ _) : F (x * k) = F x := by simp only [F, map_mul, cos _ (mem h)]
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Eq.trans ?_ (H F hF).1
    rw [← hs_left hF _ kv, (H _ fun x k h => by rw [← mul_assoc, hF _ k h]).1]
    refine Finset.sum_congr rfl fun x _ => Eq.trans ?_ (cos _ (mul_mem m (inv_mem (mem kv))))
    rw [← comm_loc (y := k * _) (by simp [cmp_loc]), (localToAdelicGL v).map_mul, mul_assoc, inv_mul_cancel_left, single_mul_single, one_mul]
  · rw [MvPolynomial.rename_X, act_X, if_neg hv, hecke_eq_hs, (H _ (slice_inv f.2 hv g)).1]
    simp [ArithmeticGroupCohomology.transl]
  rw [MvPolynomial.map_X, ← Submodule.Quotient.eq, (Submodule.Quotient.eq _).2 (sph _)]
  have := (H (fun x => (ArithmeticGroupCohomology.Level.triv ℂ (Lev N b c.S)).ideal.mkQ (single (localToAdelicGL v x) 1)) fun x k h => by
    rw [(localToAdelicGL v).map_mul]; exact cos _ (loc_mem ((lev_off hv).ge h))).2
  rw [hs, finsum_mem_eq_finite_toFinset_sum _ (finite_orb _)] at this
  rw [integralGL_eq_maxCompact, ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ (finite_orb _)]
  simpa only [← Submodule.mkQ_apply, map_sum, tr_single, map_one, map_inv] using this

variable (ι) in
theorem exists_stands (le : ∀ w, P w → w ∈ c.S) : ∃ op : MvPolynomial ({v // v ∉ c.S} × Fin N) O →ₗ[O] MonoidAlgebra O (GLa K N), ∀ T, Stands c P ι a T (op T) := by
  have ex (T) : ∃ x, Stands c P ι a T x := by
    induction T using MvPolynomial.induction_on with
    | C r => exact ⟨_, .const r⟩
    | add s t h k => exact ⟨_, h.choose_spec.add k.choose_spec⟩
    | mul_X s x h => exact ⟨_, h.choose_spec.mul (stands_X sph le x.1.2 x.2).choose_spec⟩
  choose x hx using ex
  have e := MvPolynomial.basisMonomials ({v // v ∉ c.S} × Fin N) O
  refine ⟨e.constr O fun d => x (e d), fun T => ?_⟩
  induction e.mem_span T using Submodule.span_induction with
  | mem _ m => obtain ⟨d, rfl⟩ := m; rw [e.constr_basis]; exact hx _
  | zero => simpa only [map_zero] using Stands.const (a := a) (ι := ι) (P := P) 0
  | add _ _ _ _ h k => rw [map_add]; exact h.add k
  | smul r _ _ h => rw [map_smul, Algebra.smul_def, Algebra.smul_def]; exact (Stands.const r).mul h

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
