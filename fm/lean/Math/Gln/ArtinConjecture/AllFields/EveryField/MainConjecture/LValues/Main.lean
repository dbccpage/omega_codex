import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues.Euler
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues.Integers
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
set_option linter.unusedSectionVars false
open scoped TensorProduct
namespace ArtinAllFields.EF.MC.Val
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function Filter Iwasawa
variable {p : ℕ} [hp : Fact p.Prime] {A C D G : Type} [CommRing A] [CommRing C] [CommRing D] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

def rs (a : A →+* C) (c : G → C) (U : OpenSubgroup G) (θ : Iwasawa A G) : C := (proj U θ).coeff.sum fun q x => a x * c q.out

theorem map_riemannSum (f : C →+* D) {a : A →+* C} {c : G → C} {b : A →+* D} {d : G → D} (ha : ∀ x, f (a x) = b x) (hc : ∀ g, f (c g) = d g) (U θ) :
    f (rs a c U θ) = rs b d U θ := by simp [rs, map_finsuppSum, ha, hc]

theorem level_eq (a : A →+* C) (c : G →* Cˣ) (U h θ) : evalLevel a c U h (proj U θ) = rs a (fun g => c g) U θ := by
  rw [rs]
  induction proj U θ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y a b => simp [a, b, Finsupp.sum_add_index', add_mul]
  | single q x => simpa using evalLevel_single a c U h q.out x

include p in
theorem evFin_eq (χ : G →* ℂˣ) {U : OpenSubgroup G} (h : ∀ g ∈ U, χ g = 1) (θ : Iwasawa A G) :
    evFin χ θ = rs Algebra.TensorProduct.includeRight.toRingHom (fun g => algebraMap ℂ _ (χ g)) U θ := by
  have o : IsOpen (χ.ker : Set G) := Subgroup.isOpen_mono (H₁ := U.toSubgroup) h U.isOpen
  have := evalLevel_proj Algebra.TensorProduct.includeRight.toRingHom ((Units.map (algebraMap ℂ (ℂ ⊗[ℤ] A)).toMonoidHom).comp χ) ⟨_, o⟩ U
    (fun g (m : χ g = 1) => by simp [m]) (fun g m => by simp [h g m]) θ
  replace this := ((level_eq ..).symm.trans this).trans (level_eq ..)
  rw [evFin, dif_pos o]
  refine ((Finsupp.sum_mapDomain_index (by simp) (by simp [TensorProduct.tmul_add])).trans (Finsupp.sum_congr fun q _ => ?_)).trans this
  have e : QuotientGroup.kerLift χ q = χ q.out := congrArg (QuotientGroup.kerLift χ) q.out_eq.symm
  rw [e]; simp

theorem pow_eq_one {χ : G →* ℂˣ} (h : IsOfFinOrder χ) : ∀ᶠ e : ℕ in atTop, ∀ g, χ g ^ p ^ e = 1 := by
  obtain ⟨n, pos, h⟩ := h.exists_pow_eq_one
  obtain ⟨k, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (Nat.cast_ne_zero.2 pos.ne') (PadicInt.irreducible_p (p := p))
  filter_upwards [eventually_ge_atTop k] with e le g
  obtain ⟨u, hu⟩ := a.dvd.trans (pow_dvd_pow _ le)
  obtain ⟨f, rfl⟩ := IsFiniteZpModule.exists_zpow g
  rw [← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one, Nat.cast_pow, hu, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, map_pow]
  exact DFunLike.congr_fun h _

section
open Polynomial
theorem exists_cyc (m : ℕ) [NeZero m] : ∃ (Z : Type) (_ : CommRing Z) (z : Z) (j : Z →+* ℂ), Injective j ∧ IsPrimitiveRoot (j z) m ∧
    ∀ (O : Type) [CommRing O] [IsDomain O] (y : O), IsPrimitiveRoot y m → ∃ τ : Z →+* O, τ z = y := by
  have ex (O : Type) [CommRing O] [IsDomain O] (y : O) (h : IsPrimitiveRoot y m) : ∃ τ : AdjoinRoot (cyclotomic m ℤ) →+* O, τ (.root _) = y :=
    ⟨AdjoinRoot.lift (Int.castRingHom O) y (by rw [← eval_map, map_cyclotomic]; exact h.isRoot_cyclotomic (NeZero.pos m)), AdjoinRoot.lift_root _⟩
  obtain ⟨z, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ m
  obtain ⟨j, e⟩ := ex ℂ z h
  refine ⟨_, _, _, j, (injective_iff_map_eq_zero j).2 (AdjoinRoot.mk_surjective.forall.2 fun f k => AdjoinRoot.mk_eq_zero.2 ?_), e.symm ▸ h, ex⟩
  rw [cyclotomic_eq_minpoly h (NeZero.pos m)]
  exact minpoly.isIntegrallyClosed_dvd (h.isIntegral (NeZero.pos m))
    ((RingHom.congr_fun (Polynomial.ringHom_ext (f := (aeval z).toRingHom) (g := j.comp (AdjoinRoot.mk _)) (by simp) (by simp [e])) f).trans k)

theorem cyc_dvd [IsDomain C] [IsDomain D] {a : A →+* D} (ia : Injective a) {c : C →+* D} (ic : Injective c) {m : ℕ} [NeZero m] {z : C} (hz : IsPrimitiveRoot z m)
    {f : A[X]} (h : ∀ y, IsPrimitiveRoot y m → eval₂RingHom a (c y) f = 0) : cyclotomic m A ∣ f := by
  have k := hz.map_of_injective ic
  rw [← map_dvd_map a ia (cyclotomic.monic ..), map_cyclotomic, cyclotomic_eq_prod_X_sub_primitiveRoots k]
  by_cases n : f.map a = 0; simp [n]
  refine (Multiset.prod_X_sub_C_dvd_iff_le_roots n _).2 (Finset.val_le_iff_val_subset.2 fun y hy => (mem_roots n).2 ?_)
  obtain ⟨i, -, co, rfl⟩ := k.isPrimitiveRoot_iff.1 (isPrimitiveRoot_of_mem_primitiveRoots hy)
  simpa [eval_map] using h _ (hz.pow_of_coprime i co)
end

variable {R : Type} [CommRing R] [IsCNL R] [PComplete p R]

def One (χ : G →* Rˣ) : Prop := ∀ g, residue R (χ g) = 1

theorem One.small {χ : G →* Rˣ} (h : One χ) : Pt.Small p χ :=
  ⟨maximalIdeal R, inferInstance, PComplete.mem_maximalIdeal p R, fun g => Ideal.Quotient.eq.1 (h g)⟩

theorem One.map [IsCNL A] {χ : G →* Rˣ} (h : One χ) (f : R →+* A) [IsLocalHom f] : One ((Units.map f.toMonoidHom).comp χ) :=
  fun g => (congrArg (ResidueField.map f) (h g)).trans (map_one _)

theorem evAt_lim {ψ χ : G →* Rˣ} (a : One ψ) {U : OpenSubgroup G} (h : ∀ g ∈ U, χ g = 1) (θ : 𝔸 R G) (n : ℕ) : ∀ᶠ k : ℕ in atTop,
    Ideal.Quotient.mk (maximalIdeal (𝕆 R) ^ n) (evAt (ψ ^ p ^ k * χ) θ) = Ideal.Quotient.mk _ (rs (.id _) (fun g => algebraMap R _ (χ g)) U θ) := by
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p R))
  have b : One χ := fun g => (IsFiniteZpModule.exists_pow_mem U).elim fun e m => (iterateFrobenius (ResidueField R) p e).injective (by
    simpa [iterateFrobenius_def] using congrArg (residue R ·.1) (h _ (m g)))
  have : IsLocalHom (algebraMap R (𝕆 R)) := ((local_hom_TFAE (algebraMap R (𝕆 R))).out 1 3).2 𝕆.maximalIdeal_eq.ge
  have pm := PComplete.mem_maximalIdeal p (𝕆 R)
  have ct {χ : G →* Rˣ} (h : One χ) := AdicCont.of_sub_one_mem (χ := (Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp χ) pm fun g => Ideal.Quotient.eq.1 (h.map _ g)
  have e : evAt χ θ = rs (.id _) (fun g => algebraMap R _ (χ g)) U θ := by
    rw [evAt, Pt.ofChr_eq_eval _ _ pm (ct b), eval_eq_evalLevel _ _ _ _ U fun g m => by simp [h g m], level_eq]; rfl
  obtain ⟨V, hV⟩ := ct a n
  obtain ⟨l, hl⟩ := IsFiniteZpModule.exists_pow_mem V
  filter_upwards [eventually_ge_atTop l] with k le
  generalize maximalIdeal (𝕆 R) ^ n = I at hV ⊢
  obtain s | _ := subsingleton_or_nontrivial (𝕆 R ⧸ I); exact s.elim _ _
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := I))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  have : PComplete p (𝕆 R ⧸ I) := .of_mem (maximalIdeal _) (map_nonunit (Ideal.Quotient.mk I) _ pm)
  have m {χ : G →* Rˣ} (h : One χ) := RingHom.congr_fun (Pt.ofChr_map (ι := .id (𝕆 R)) (g := Ideal.Quotient.mk I) (h.map (algebraMap R (𝕆 R))).small ((h.map _).map _).small) θ
  simp only [Pt.map_apply] at m
  rw [← e, evAt, evAt, m b, m fun g => by simp [a g, b g]]
  congr 2; ext g
  have := Ideal.Quotient.eq.2 (hV _ (hl (g ^ p ^ (k - l))))
  rw [← pow_mul, pow_sub_mul_pow p le] at this
  simp at this; simp [this]

variable {E : ImagQuad p} {K : Fld E} {S : K.Lev} {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {X : Set (Place p)} {B : ArtinSoluble.L.Base p}

theorem map_ind {F : Fld E} (f : C →+* D) (φ : F.G → C) (g) : f (ind K φ g) = ind K (fun g => f (φ g)) g := by
  simp only [ind, finsum_eq_sum_of_fintype, map_sum, apply_dite f, map_zero]

theorem has_res {F : Fld E} (le : F ≤ K) {ψ : K.G →* Rˣ} (h : S.Has ψ) : (S.above le).Has (ψ.comp (Fld.res le).toMonoidHom) := fun g m => by
  have := Cl.map_cl (K := K.G) (L := F.G) (S := S.set) le subset_rfl g.2
  rw [cl_of_mem g.2, cl_of_mem (le g.2), show toCl F.G S.set g = 1 from (QuotientGroup.eq_one_iff _).2 m, map_one] at this
  exact h _ ((QuotientGroup.eq_one_iff _).1 this.symm)

variable {F : J → Fld E} (le : ∀ j, F j ≤ K)

variable (X) in
def Rel (m : ℕ) (c : Bool → ∀ j, (S.above (le j)).LevelClassGroup →* C) : Prop := (∀ b j g, c b j g ^ m = 1) ∧
  (∀ b j, ∀ w ∈ X, ∀ g : (F j).G, ↑g ∈ w.D → c b j ((S.above (le j)).toCl g) = c false j ((S.above (le j)).toCl g)) ∧
  ∀ b g, ∑ j, ind K (fun g => c b j ((S.above (le j)).toCl g)) g = ∑ j, ind K (fun g => c false j ((S.above (le j)).toCl g)) g

variable {le} in
theorem Rel.map {m} {c : Bool → ∀ j, (S.above (le j)).LevelClassGroup →* C} (h : Rel X le m c) (f : C →+* D) : Rel X le m fun b j => (f : C →* D).comp (c b j) :=
  ⟨fun b j g => by simpa using congrArg f (h.1 b j g), fun b j w m g d => congrArg f (h.2.1 b j w m g d), fun b g => by simpa [map_ind] using congrArg f (h.2.2 b g)⟩

variable (unr : ∀ j, UnramOutside K.G (F j).G S.set) [κ : Ints p R] {x : MatRep K.G ι R} (hx : ∀ g ∈ inertiaOff K.G S.set, x g = 1) {ψ₀ : K.G →* Rˣ} (has : S.Has ψ₀)
include unr hx has

theorem prod_evAt {e : ℕ} {c : Bool → ∀ j, (S.above (le j)).LevelClassGroup →* R} (h : Rel X le (p ^ e) c) {ψ : ∀ j, (S.above (le j)).LevelClassGroup →* Rˣ} {θ : ∀ j, 𝔸 R (S.above (le j)).LevelClassGroup}
    (val : ∀ j, ValuesAt B X _ (x.pull (Fld.res (le j)).toMonoidHom) (θ j) (ψ j * (c false j).toHomUnits))
    (hψ : ∀ j g, ψ j ((S.above (le j)).toCl g) = ψ₀ (Fld.res (le j) g)) :
    ∏ j, evAt (ψ j * (c true j).toHomUnits) (θ j) = ∏ j, evAt (ψ j * (c false j).toHomUnits) (θ j) := by
  have := κ.inj.isDomain
  choose l l0 C val using val
  replace val (b j) := val j ((c b j).toHomUnits / (c false j).toHomUnits)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ e, NeZero.pos _, MonoidHom.ext fun g => by simp [div_pow, div_eq_one]; ext; simp [h.1]⟩)
    ⟨fun w m g d => div_eq_one.2 (Units.ext (h.2.1 b j w m g d)), nofun⟩
  have can (b j) : ψ j * (c false j).toHomUnits * ((c b j).toHomUnits / (c false j).toHomUnits) = ψ j * (c b j).toHomUnits := by ext1; simp
  simp only [can] at val
  obtain ⟨ζ, hζ, far⟩ := exists_far p
  apply mul_left_cancel₀ (Finset.prod_ne_zero_iff (s := .univ).2 fun j _ => l0 j)
  simp only [← Finset.prod_mul_distrib]
  refine Takes.ext far (takes_prod far (fun j => (val true j).1) .univ) (takes_prod far (fun j => (val false j).1) .univ) ?_
  filter_upwards [eventually_all.2 fun b => eventually_all.2 fun j => (val b j).2, near far one_pos 0] with n H lt
  choose P L cv hP eq using fun b j => H b j _ (hζ n)
  refine (Fintype.prod_congr _ _ (eq true)).trans (.trans ?_ (Fintype.prod_congr _ _ (eq false)).symm)
  clear eq H val
  simp only [Finset.prod_mul_distrib, ← map_prod]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => congrArg B.ι (inv_injective ?_))
  simp only [← Finset.prod_inv_distrib]
  obtain ⟨f, hf, -⟩ := exists_hom R lt.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MatRep K.G ι ℂ_[p], ∀ g, ρ g = (f (onePow R (unitLog₂ (K.ε g))) * κ.e (ψ₀ g)) • (x g).map κ.e :=
    ⟨(x.map κ.e).twist ((Units.map f.toMonoidHom).comp ((onePow R).comp (unitLog₂.comp K.ε)) * (Units.map κ.e.toMonoidHom).comp ψ₀), fun _ => rfl⟩
  refine prod_eq (e := B.ι) (ρ := ρ) (L := fun b j => (L b j)⁻¹) (fun g m => ?_) le unr (h.map κ.e).2.2
    fun b j => ⟨P b j, (cv b j (Finset.prod_ne_zero_iff.1 ne j (by simp))).2, fun v => ?_⟩
  · have k : g ∈ clKer K.G S.set := let ⟨_, a, b⟩ := m; (QuotientGroup.eq_one_iff _).1 (toCl_inertia a b)
    rw [hρ, hx g m, has g k, S.has_ε g k]; simp
  · rw [hP, hρ, smul_smul, MonoidHom.mul_apply, hψ, Units.val_mul, map_mul, ← mul_assoc, mul_comm, ← hf]; rfl

theorem prod_evFin (one : ∀ g, (ψ₀ g).1 - 1 ∈ maximalIdeal R) {S₁ : ∀ j, (F j).Lev} (md : ∀ j, Mod (S₁ j) (S.above (le j))) {θ : ∀ j, Sys (F j) R}
    (val : ∀ j, HasValues B (ψ₀.comp (Fld.res (le j)).toMonoidHom) X (S₁ j) (x.pull (Fld.res (le j)).toMonoidHom) (θ j))
    (e : ℕ) (χ : Bool → ∀ j, (S.above (le j)).LevelClassGroup →* ℂˣ) (h : Rel X le (p ^ e) fun b j => (Units.coeHom ℂ).comp (χ b j)) :
    ∏ j, evFin (χ true j) (θ j _) = ∏ j, evFin (χ false j) (θ j _) := by
  obtain ⟨Z, _, z, σ, inj, hz, lift⟩ := exists_cyc (p ^ e)
  choose N _ hN using fun b j g => hz.eq_pow_of_pow_eq_one (ξ := (χ b j g).1) (h.1 b j g)
  obtain ⟨c, hc⟩ : ∃ c : Bool → ∀ j, (S.above (le j)).LevelClassGroup →* Z, ∀ b j g, c b j g = z ^ N b j g :=
    ⟨fun b j => ⟨⟨fun g => z ^ N b j g, inj (by simp [hN])⟩, fun _ _ => inj (by simp [hN])⟩, fun _ _ _ => rfl⟩
  have σc (b j g) : σ (c b j g) = χ b j g := by rw [hc, map_pow, hN]
  have rel : Rel X le (p ^ e) c := by simp only [Rel, ← inj.eq_iff, map_pow, map_one, map_sum, map_ind, σc]; exact h
  obtain ⟨U, hU⟩ : ∃ U : ∀ j, OpenSubgroup (S.above (le j)).LevelClassGroup, ∀ b j, ∀ g ∈ U j, χ b j g = 1 :=
    ⟨fun j => ⟨_, IsFiniteZpModule.isOpen_range_pow _ e⟩, by rintro b j _ ⟨g, rfl⟩; ext; simpa using h.1 b j g⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Bool → Polynomial (𝕆 R), ∀ (C : Type) [CommRing C] (a : 𝕆 R →+* C) y b,
      Polynomial.eval₂RingHom a y (Q b) = ∏ j, rs a (fun g => y ^ N b j g) (U j) (θ j _) :=
    ⟨fun b => ∏ j, rs Polynomial.C (fun g => .X ^ N b j g) (U j) (θ j _), fun C _ a y b =>
      (map_prod ..).trans (Fintype.prod_congr _ _ fun j => map_riemannSum _ (by simp) (by simp) _ _)⟩
  suffices d : Polynomial.cyclotomic (p ^ e) _ ∣ Q true - Q false by
    have := map_dvd (Polynomial.eval₂RingHom Algebra.TensorProduct.includeRight.toRingHom (algebraMap ℂ (ℂ ⊗[ℤ] 𝕆 R) (σ z))) d
    rw [map_sub, hQ, hQ, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map, Polynomial.map_cyclotomic, Polynomial.cyclotomic.eval_apply,
      hz.isRoot_cyclotomic (NeZero.pos _), map_zero, zero_dvd_iff, sub_eq_zero] at this
    simpa only [evFin_eq _ (hU _ _), ← map_pow (algebraMap ℂ (ℂ ⊗[ℤ] 𝕆 R)), hN] using this
  choose m m0 val using fun j => val j _ (md j)
  have : NeZero (∏ j, m j) := ⟨Finset.prod_ne_zero_iff.2 fun j _ => m0 j⟩
  obtain ⟨O, _, _, _, o, i, _, ei, r, hr⟩ := exists_ext p R ((∏ j, m j) * p ^ e)
  have := o.inj.isDomain
  have ii : Injective i := .of_comp (f := o.e) (by rw [← RingHom.coe_comp, ei]; exact κ.inj)
  refine cyc_dvd (a := 𝕆.map i) (c := algebraMap O _) (fun a b e => 𝕆.ext fun k => ii (by rw [← 𝕆.coeff_map, e, 𝕆.coeff_map]))
    (fun a b e => by have := congrArg (𝕆.coeff 0) e; simp only [← 𝕆.of_C, 𝕆.coeff_of] at this; simpa using this) (hr.pow (NeZero.pos _) rfl) fun y hy => ?_
  obtain ⟨τ, rfl⟩ := lift O y hy
  rw [map_sub, hQ, hQ, sub_eq_zero, IsHausdorff.eq_iff_smodEq (I := maximalIdeal (𝕆 O))]
  intro n
  rw [smul_eq_mul, Ideal.mul_top, SModEq.idealQuotientMk]
  have ds (j) := Fld.Lev.desc_toCl (S := S.above (le j)) (has_res (le j) has)
  have triv (j) : One ((S.above (le j)).desc (ψ₀.comp (Fld.res (le j)).toMonoidHom)) := (toCl_surjective _ _).forall.2 fun g =>
    (congrArg (residue R ·.1) (ds j g)).trans (Ideal.Quotient.eq.2 (one _))
  obtain ⟨k, v, lim⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually (eventually_all.2 val)).and
    (eventually_all.2 fun b => eventually_all.2 fun j => evAt_lim ((triv j).map i) (U := U j) (χ := ((τ : Z →* O).comp (c b j)).toHomUnits)
      (fun g m => Units.ext (by simp [show c b j g = 1 from inj (by simp [σc, hU b j g m])])) (measureRingMap i (θ j _)) n)).exists
  have key := congrArg (Ideal.Quotient.mk (maximalIdeal (𝕆 O) ^ n)) (prod_evAt le unr (x := x.map i) (ψ₀ := (Units.map i.toMonoidHom).comp ψ₀ ^ p ^ k)
    (fun g m => by simp [hx g m]) (fun g m => by simp [has g m]) (rel.map τ)
    (fun j => v j O i ei (Dvd.elim_left ((Finset.dvd_prod_of_mem m (Finset.mem_univ j)).mul_right (p ^ e)) fun _ e => ⟨_, hr.pow (NeZero.pos _) e⟩) _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ e, NeZero.pos _, MonoidHom.ext fun g => Units.ext ((rel.map τ).1 false j g)⟩))
    fun j g => by rw [MonoidHom.pow_apply, MonoidHom.comp_apply, ds]; rfl)
  have am (j) (c : (S.above (le j)).LevelClassGroup → 𝕆 O) (θ) : rs (.id _) c (U j) (measureRingMap i θ) = rs (𝕆.map i) c (U j) θ := Finsupp.sum_mapRange_index (hf := map_zero _) (by simp)
  simp only [map_prod, lim, am] at key ⊢
  simpa [hc] using key

end ArtinAllFields.EF.MC.Val
