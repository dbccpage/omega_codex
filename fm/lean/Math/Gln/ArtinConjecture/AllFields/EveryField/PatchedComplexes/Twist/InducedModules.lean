import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Twist.Representations
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Twist.Operators
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
import Gln.ArtinConjecture.AllFields.IwahoriLevel.IwahoriSubgroup
noncomputable section
open scoped ArtinAllFields.Cx.Lc Classical
namespace ArtinAllFields.EF.Sh.ChartTwist
open CategoryTheory _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {K R ι : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) {S : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ}

variable (N S χ) in
def th : GA K N →* Rˣ := χ.comp (X.cls.comp (part S))

theorem th_apply (a) : th N X S χ a = χ (part S (X.cls a)) := by simp only [th, MonoidHom.comp_apply, Lc.cls_part]

theorem th_smooth (sm : IsLocallyConstant χ) : IsLocallyConstant (th N X S χ) := sm.comp_continuous (f := fun a => X.cls (part S a)) (by fun_prop)

theorem th_mul {T} (le : T ⊆ S) (a) : th N X T χ a * th N X (S \ T) χ a = th N X S χ a := by
  simp only [th_apply, ← map_mul]
  exact congrArg χ (Lc.idele_ext fun v => by by_cases h : v ∈ T <;> simp [h, @le v])

section
variable [Algebra ℤ_[p] R] {δ δ' : Fin N → (Af K)ˣ →* Rˣ} (sm : IsLocallyConstant χ) (e : ∀ i a, δ i (part S a) = χ (part S a) * δ' i (part S a))

include e in
theorem wt_inv (t) : (X.wt S δ t)⁻¹ = χ (part S (∏ i, t i)) * (X.wt S δ' t)⁻¹ := by
  simp only [Side.wt, MonoidHom.finset_prod_apply, ← Finset.prod_inv_distrib, MonoidHom.comp_apply, MonoidHom.inv_apply, inv_inv, MonoidHom.mul_apply, e,
    map_prod, ← Finset.prod_mul_distrib, mul_assoc, Pi.evalMonoidHom_apply]

def principalSeriesTwistIso : TwistedIso (th N X S χ) (ps X S δ) (ps X S δ') := inducedTwistIso (th_smooth X sm) (fun g _ r => exists_congr fun t => and_congr_right fun h => by
  rw [wt_inv X e, ← BorelIwasawa.cls_tri X h]
  simp only [Lc.cls_part, part_part, Set.inter_self, th_apply, Units.val_mul, Units.mul_right_inj]) _

def parabolicComplexTwist {B : Blk N M K} (z : ∀ a, χ (part B.V a) = 1) (π : RepCochainComplex R (GA K M)) : TwistedComplexIso (th N X S χ) ((onComplexes (par X S δ B)).obj π) ((onComplexes (par X S δ' B)).obj π) :=
  inducedComplexTwist (th_smooth X sm) (fun g k r => exists_congr fun t => and_congr_right fun h => by
    have off (a) : χ (part S (part B.Vᶜ a)) = χ (part S a) := by
      rw [← part_mul_compl B.V (part S a), map_mul, z, one_mul, part_part, part_part, Set.inter_comm]
    rw [wt_inv X e, ← off, map_prod _ t, ← BorelIwasawa.cls_tri X (Par.tri_off h (compl_compl _).ge), Lc.cls_part, off]
    simp only [Lc.cls_part, part_part, Set.inter_self, th_apply, Units.val_mul, mul_assoc, Units.mul_right_inj]) _
end

theorem det_mem_of_mem_iwahori {F : Type} [NormedField F] [IsUltrametricDist F] {U : Subgroup Fˣ} (t : Loc.IsTame U) {g} (m : g ∈ Loc.iwahoriSubgroupWithDiagonal (Fin N) U) : g.det ∈ U := by
  obtain ⟨o, d⟩ := (Loc.IwahoriGroup₂.mem_iw' t).1 m
  choose u m e using d
  obtain ⟨v, m, e⟩ := Loc.IwahoriGroup₂.mem_tame_of_norm_sub_lt_one t ⟨∏ i, u i, prod_mem fun i _ => m i, by simp [e]⟩ (Loc.IwahoriGroup₂.det_near o)
  exact (Units.ext e : g.det = v) ▸ m

theorem exists_chart [Fintype ι] [IsSt p R] {g : ι → Gen K} {η η' : ι → Polynomial R} {I I'} (h : IsChart p g η I) (h' : IsChart p g η' I')
    (ord : ∀ j a, χ a ^ p ^ depth p (g j).w = 1) (e : ∀ j, (1 + η j).comp (.C (χ (g j).ϖ : R) * (.X + 1) - 1) = .C (χ (g j).τ : R) * (1 + η' j)) :
    ∃ a : TwistedIso (th N X (.range fun j => (g j).w) χ) (chart p N g η) (chart p N g η'),
      ∀ j (i : Fin N), a.IntertwinesUpToScalar (χ (g j).ϖ ^ (i.1 + 1) : Rˣ) (chartT p N g η j i) (chartT p N g η' j i) := by
  set Q := Set.range fun j => (g j).w
  have det (a) : th N X Q χ a = χ (part Q a.det) := (th_apply X a).trans <| congrArg χ <| Lc.idele_ext fun v => by
    rw [Lc.evalUnits_part, Lc.evalUnits_part]
    split_ifs with m
    swap; rfl
    obtain ⟨j, rfl⟩ := m
    obtain ⟨_, _, -, -, q⟩ := X.quad
    simp [q, (h.valid j).tame]
  generalize th N X Q χ = θ at det ⊢
  have on {j} {a : (Af K)ˣ} (k : part {(g j).w} a = a) : part Q a = a := by rw [← k, part_part, Set.inter_singleton_of_mem (Set.mem_range_self j)]
  have le : iwQ p N g ≤ θ.ker := fun a m => by
    rw [MonoidHom.mem_ker, det, ← FixedFieldPlaces.prod_part _ (Set.finite_range _), map_prod]
    refine Finset.prod_eq_one fun v k => ?_
    obtain ⟨j, rfl⟩ := (Set.Finite.mem_toFinset _).1 k
    obtain ⟨u, -, q⟩ := det_mem_of_mem_iwahori (g := Lc.evG (g j).w a)
      (Loc.isTame_powUnits (e := p ^ depth p (g j).w) (g j).w ((pow_dvd_pow p (Nat.div_le_self _ 2)).trans pow_padicValNat_dvd)) (Subgroup.mem_iInf.1 m j)
    obtain ⟨u, rfl⟩ := StageFunctoriality.evalUnits_surjective _ u
    rw [← ord j (part {(g j).w} u), ← map_pow]
    refine congrArg χ (Lc.idele_ext fun v => ?_)
    obtain rfl | n := eq_or_ne v (g j).w
    · simp [← q]
    · simp [n]
  obtain ⟨a, ha : ∀ x, a.IntertwinesUpToScalar (θ x) (hk N R _ x) (hk N R _ x)⟩ := exists_perm le
  have T {j x} (k : part {(g j).w} x = x) (i) : a.IntertwinesUpToScalar (χ x) (iwQDiagHeckeOperator p N R g i x) (iwQDiagHeckeOperator p N R g i x) := by
    have := ha (Cx.diag (Pi.mulSingle i x))
    rwa [det, Lc.det_diag, Fintype.prod_pi_mulSingle', on k] at this
  have m : a.Match (chartRel p N g η) (chartRel p N g η') := .iUnion fun j => .iUnion fun i => ((T (h.valid j).ϖ_at i).chart (T (h.valid j).τ_at i) (e j)).range
  have w : a.Match (weylRel p N g) (weylRel p N g) := .iUnion fun j => .iUnion fun s => .iUnion fun ⟨σ, q⟩ => by
    have sq : s.det ^ 2 = 1 := Units.ext (by rcases Int.units_eq_one_or σ.sign with k | k <;> simp [q, k])
    have : θ (part {(g j).w} s) = 1 := by
      rw [det, Lc.det_part]
      exact (pow_eq_one_iff_of_coprime (((Nat.coprime_primes Fact.out Nat.prime_two).2 X.odd).pow_left _)).1 ⟨ord j _, by rw [← map_pow, ← map_pow, ← map_pow, sq]; simp⟩
    have := ((ha (part {(g j).w} s)).sub (s := 1) (s' := 1) (by simp [this])).range
    rwa [one_smul] at this
  obtain ⟨b, hb⟩ := (m.union w).quo
  refine ⟨b, fun j i => (Submodule.Quotient.mk_surjective _).forall.2 fun x => ?_⟩
  rw [h.chartT_mk X.odd, hb, hb, h'.chartT_mk X.odd, ← Submodule.Quotient.mk_smul, map_sum, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s k => ?_)
  rw [ha, det, Lc.det_diag, Fintype.prod_ite_mem, Finset.prod_const, (Finset.mem_powersetCard.1 k).2, map_pow, map_pow, on (h.valid j).ϖ_at]

open Ch ExactFreeChains
variable {X} {A : Set (Pos K)} (hA : X.IsSupp S A) {V V' : Rep.{0} R (GA K N)}

abbrev cf (V : Rep.{0} R (GA K N)) : X.Coef N R S := ⟨V, indSub (idRel N R S) V, A, hA⟩

theorem TwistedIso.rel (a : TwistedIso (th N X S χ) V V') (c : IsClassFn S χ) : Rel χ (cf hA V) (cf hA V') a.e.toLinearMap :=
  ⟨c, rfl, fun _ => ind_mem (θ := th N X S χ) (th_smooth X c.smooth) a.e.toLinearMap 1 (by simp) fun b m v => (one_smul _ _).trans <| (a.eqv _ v).trans <| by
    rw [← m.1, th_apply, th_apply, Lc.cls_part, part_part, Set.inter_self, LinearEquiv.coe_coe]⟩

def Rel.iso {C C' : X.Coef N R S} {w : C.W ≃ₗ[R] C'.W} (r : Rel χ C C' w) (r' : Rel χ⁻¹ C' C w.symm) : (dg C).cx ≅ (dg C').cx :=
  ⟨IsDifferentialGraded.toHom _ _ (tm χ C C' w), IsDifferentialGraded.toHom _ _ (tm χ⁻¹ C' C w.symm),
    by rw [← IsDifferentialGraded.toHom_comp _ _ _ r.isTw.isHom r'.isTw.isHom, r.inv r' (inv_mul_cancel χ) w.left_inv, IsDifferentialGraded.toHom_id],
    by rw [← IsDifferentialGraded.toHom_comp _ _ _ r'.isTw.isHom r.isTw.isHom, r'.inv r (mul_inv_cancel χ) w.right_inv, IsDifferentialGraded.toHom_id]⟩

def TwistedIso.iso (a : TwistedIso (th N X S χ) V V') (c : IsClassFn S χ) : functionChainComplex X S (indSub (idRel N R S) V) A ≅ functionChainComplex X S (indSub (idRel N R S) V') A :=
  (a.rel hA c).iso (TwistedIso.rel (χ := χ⁻¹) hA a.symm (classFn_inv c))

theorem TwistedIso.iso_op (a : TwistedIso (th N X S χ) V V') (c) {Z Z' : Oper N R X S} (h : Conj χ Z Z') : Z.on _ A ≫ (a.iso hA c).hom = (a.iso hA c).hom ≫ Z'.on _ A := by
  have r := a.rel hA c
  have := congrArg ((dg _).toHom (dg _)) (h _ _ _ r)
  rw [IsDifferentialGraded.toHom_comp _ (dg _) _ (Z.isHom_zero_operator_ch _) r.isTw.isHom, IsDifferentialGraded.toHom_comp _ (dg _) _ r.isTw.isHom (Z'.isHom_zero_operator_ch _), Z.toHom_chainMap, Z'.toHom_chainMap] at this
  rwa [Oper.on, Oper.on, dif_pos hA, dif_pos hA]

theorem TwistedIso.iso_nat (a : TwistedIso (th N X S χ) V V') {U U'} (b : TwistedIso (th N X S χ) U U') (c) {f : V ⟶ U} {f' : V' ⟶ U'} (h : ∀ v, b.e (f.hom v) = f'.hom (a.e v)) :
    (a.iso hA c).hom ≫ chMap X S _ f' le_rfl = chMap X S _ f le_rfl ≫ (b.iso hA c).hom := by
  have r := a.rel hA c
  have t := b.rel hA c
  have k := isMap_sysOf X S (idRel N R S) f (le_refl A)
  have k' := isMap_sysOf X S (idRel N R S) f' (le_refl A)
  refine (IsDifferentialGraded.toHom_comp _ _ _ r.isTw.isHom (isHom_sysOf X S _ f' le_rfl)).symm.trans
    (.trans (congrArg _ (Sys.hom_ext fun s n y m => ?_)) (IsDifferentialGraded.toHom_comp _ _ _ (isHom_sysOf X S _ f le_rfl) t.isTw.isHom))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, r.of m, k.map_of (s := s) m, t.of (k.sub s n y m), k'.map_of (s := s) (r.sub m)]
  exact congrArg _ (funext fun _ => by simp [h])

theorem exists_tot {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive] {V V' : CochainComplex 𝒞 ℤ}
    (a : ∀ i, Φ.obj (V.X i) ≅ Φ.obj (V'.X i)) (h : ∀ i j, (a i).hom ≫ Φ.map (V'.d i j) = Φ.map (V.d i j) ≫ (a j).hom) :
    ∃ e : (tot Φ).obj V ≅ (tot Φ).obj V', ∀ T T' : Φ ⟶ Φ, (∀ i, T.app _ ≫ (a i).hom = (a i).hom ≫ T'.app _) → (totMap T).app V ≫ e.hom = e.hom ≫ (totMap T').app V' :=
  let e : (onComplexes Φ).obj V ≅ (onComplexes Φ).obj V' := HomologicalComplex.Hom.isoOfComponents a fun i j _ => h i j
  let F := HomologicalComplex₂.totalFunctor (ModuleCat.{0} R) (.up ℤ) (.up ℤ) (.up ℤ)
  ⟨F.mapIso e, fun T T' k => ((CommSq.mk (f := (NatTrans.mapHomologicalComplex T _).app V) (g := e.hom) (h := e.hom)
    (i := (NatTrans.mapHomologicalComplex T' _).app V') (HomologicalComplex.hom_ext _ _ k)).map F).w⟩

include hA in
theorem TwistedComplexIso.chains {V V' : RepCochainComplex R (GA K N)} (a : TwistedComplexIso (th N X S χ) V V') (c : IsClassFn S χ) :
    ∃ e : (tot (chains X S (idRel N R S) A)).obj V ⟶ (tot (chains X S (idRel N R S) A)).obj V', IsIso e ∧
      ∀ Z Z' : Oper N R X S, Conj χ Z Z' → (totMap (Z.nat _ A)).app V ≫ e = e ≫ (totMap (Z'.nat _ A)).app V' := by
  obtain ⟨e, h⟩ := exists_tot (Sh.chains X S (idRel N R S) A) (V := V) (V' := V') (fun i => (a.t i).iso hA c) fun i j => (a.t i).iso_nat hA _ c (a.d i j)
  exact ⟨e.hom, e.isIso_hom, fun Z Z' k => h _ _ fun i => (a.t i).iso_op hA c k⟩

end ArtinAllFields.EF.Sh.ChartTwist
