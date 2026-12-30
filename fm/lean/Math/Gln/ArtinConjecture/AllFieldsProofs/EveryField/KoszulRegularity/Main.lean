import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.DiamondQuotientRegular
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.DiscriminantCombination
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.NegativeCohomology
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.KoszulAnnihilators
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
open CategoryTheory ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFieldsProofs.DiamondOperatorTwists ArtinAllFieldsProofs.ChartPrincipalSeriesMap Finset Function

theorem atPlace_part {K : Type} [Field K] [NumberField K] {N : ℕ} (T : Set (Pl K)) (v : Pl K) (x : GA K N) :
    atPlace₂ v (part T x) = if v ∈ T then atPlace₂ v x else 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show ev v ((part T x).val i j) = _
  rw [part, MonoidHom.comp_apply, MonoidHom.inl_apply, val_mix, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, ArtinSoluble.Z.K.Ad.ev_idem]
  by_cases h : v ∈ T
  · simp [h]
  · simp [h, Matrix.one_apply, apply_ite]

section cat
variable {R G : Type} [CommRing R] [Group G]

theorem gen_stable (V : Rep.{0} R G) (A : Set V) (a : G) {x : V} (hx : x ∈ gen V A) : V.ρ a x ∈ gen V A := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    exact Submodule.subset_span (Set.mem_iUnion.2 ⟨a * b, y, hy, by rw [map_mul]; rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem mem_gen (V : Rep.{0} R G) {A : Set V} {x : V} (hx : x ∈ A) : x ∈ gen V A :=
  Submodule.subset_span (Set.mem_iUnion.2 ⟨1, x, hx, by rw [map_one]; rfl⟩)

def down {V : Rep.{0} R G} (f : V →ₗ[R] V) (A B : Set V) (eq : ∀ a v, f (V.ρ a v) = V.ρ a (f v))
    (hm : ∀ x ∈ A, f x ∈ gen V B) : quo V A ⟶ quo V B :=
  Rep.ofHom ⟨Submodule.mapQ (gen V A) (gen V B) f (Submodule.span_le.2 fun x hx => by
      obtain ⟨b, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
      show f _ ∈ gen V B
      rw [eq]
      exact gen_stable V B b (hm y hy)),
    fun a => Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk (eq a v))⟩

theorem down_mk {V : Rep.{0} R G} (f : V →ₗ[R] V) (A B : Set V) (eq : ∀ a v, f (V.ρ a v) = V.ρ a (f v))
    (hm : ∀ x ∈ A, f x ∈ gen V B) (x : V) : (down f A B eq hm).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl

theorem lin_eq {V V' : Rep.{0} R G} {f : V → V'} (φ : V ⟶ V') (e : ∀ x, φ.hom x = f x) : lin V V' f = φ := by
  have ex : ∃ ψ : V ⟶ V', ⇑ψ.hom = f := ⟨φ, funext e⟩
  rw [lin, dif_pos ex]
  exact ext_ap fun x => (congrFun ex.choose_spec x).trans (e x).symm

theorem hecke_hom_apply_eq_localHecke {K : Type} [Field K] [NumberField K] {N : ℕ} (J : Subgroup (GA K N)) (a : GA K N) (c : perm R J) :
    (hk N R J a).hom c = Loc.hk R J J a c := by
  have ex : ∃ ψ : perm R J ⟶ perm R J, ⇑ψ.hom = ⇑(Loc.hk R J J a) :=
    ⟨Rep.ofHom ⟨Loc.hk R J J a, fun x => LinearMap.ext fun f => Loc.hecke_mapDomain_smul J J a x f⟩, rfl⟩
  rw [hk, lin, dif_pos ex]
  exact congrFun ex.choose_spec c

theorem mem_span_quo {κ : Type} (V : Rep.{0} R G) (A : Set V) (t : Finset κ) (f : κ → (V →ₗ[R] V)) (u : κ → (quo V A ⟶ quo V A))
    (e : ∀ b x, (u b).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f b x)) (x : V) :
    (Submodule.Quotient.mk x : quo V A) ∈ Submodule.span R (⋃ b ∈ t, Set.range (u b).hom) ↔
      x ∈ gen V A ⊔ ⨆ b ∈ t, LinearMap.range (f b) := by
  have hm : Submodule.span R (⋃ b ∈ t, Set.range (u b).hom) = Submodule.map (gen V A).mkQ (⨆ b ∈ t, LinearMap.range (f b)) := by
    refine le_antisymm (Submodule.span_le.2 fun y hy => ?_) ?_
    · obtain ⟨b, hb, y, rfl⟩ := Set.mem_iUnion₂.1 hy
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨_, Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb ⟨y, rfl⟩), (e b y).symm⟩
    · simp only [Submodule.map_iSup]
      refine iSup_le fun b => iSup_le fun hb => ?_
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨b, hb, Submodule.Quotient.mk y, e b y⟩)
  rw [hm, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, eq⟩
    rw [← sub_sub_cancel w x]
    exact sub_mem (Submodule.mem_sup_right hw) (Submodule.mem_sup_left ((Submodule.Quotient.eq _).1 eq))
  · intro hx
    obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨w, hw, (Submodule.Quotient.eq _).2 (by simpa using neg_mem hr)⟩

def repEndToLinearEnd (P : Rep.{0} R G) : End P →ₐ[R] Module.End R P where
  toFun f := f.hom.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := LinearMap.ext fun x => rfl

end cat

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
variable {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}
variable (p N g η) in
abbrev chartWeylRelations : Submodule R (ChartLevelModule p N R g) := gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g)

def toLaurentPolynomial : MvPolynomial (ι × Fin N) R →ₐ[R] TorusLaurentRing N R (ι := ι) :=
  MvPolynomial.aeval fun q => AddMonoidAlgebra.single (Pi.single q 1) 1

variable (h : IsChart p g η I)
include h

theorem alg_eqv (b : Tor (K := K) N R) (a : GA K N) (v : perm R (iwQ p N g)) :
    alg h b ((perm R (iwQ p N g)).ρ a v) = (perm R (iwQ p N g)).ρ a (alg h b v) := by
  suffices c : ∀ ρ' : Module.End R (ChartLevelModule p N R g), (∀ t, Commute (alg h (MonoidAlgebra.of R _ t)) ρ') → Commute (alg h b) ρ' from
    LinearMap.congr_fun (c ((perm R (iwQ p N g)).ρ a) fun t => LinearMap.ext fun w => by
      rw [alg_of]; exact Loc.hecke_mapDomain_smul _ _ _ a w).eq v
  intro ρ' hρ
  induction b using MonoidAlgebra.induction_on with
  | of t => exact hρ t
  | add x y hx hy => rw [map_add]; exact hx.add_left hy
  | smul r x hx => rw [map_smul]; exact hx.smul_left r

theorem W_eqv (σ : ι → Equiv.Perm (Fin N)) (a : GA K N) (v : perm R (iwQ p N g)) :
    W p N R g h.1 σ ((perm R (iwQ p N g)).ρ a v) = (perm R (iwQ p N g)).ρ a (W p N R g h.1 σ v) :=
  Loc.hecke_mapDomain_smul _ _ _ a v

theorem chartRel_eq : (chartRel p N g η : Set (perm R (iwQ p N g))) = ⋃ q : ι × Fin N, Set.range (alg h (DD N R g q - TwistedDiamondValue N g η q)) := by
  have key : ∀ (j : ι) (i : Fin N), repEndToLinearEnd (perm R (iwQ p N g))
      (iwQDiagHeckeOperator p N R g i (g j).τ - 1 - Polynomial.aeval (iwQDiagHeckeOperator p N R g i (g j).ϖ - 1) (η j)) = alg h (DD N R g (j, i) - TwistedDiamondValue N g η (j, i)) := by
    intro j i
    have e : ∀ a, repEndToLinearEnd (perm R (iwQ p N g)) (iwQDiagHeckeOperator p N R g i a) = alg h (MonoidAlgebra.of R _ (Pi.mulSingle i a)) := fun a => by
      rw [alg_of]
      exact LinearMap.ext fun x => hecke_hom_apply_eq_localHecke _ _ x
    rw [map_sub, map_sub, map_one, ← Polynomial.aeval_algHom_apply, map_sub, map_one, e, e, TwistedDiamondValue, map_sub, map_add, map_one,
      ← Polynomial.aeval_algHom_apply, map_sub, map_one, sub_add_eq_sub_sub]
    rfl
  rw [chartRel]
  ext x
  constructor
  · intro hx
    obtain ⟨j, hx⟩ := Set.mem_iUnion.1 hx
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨(j, i), y, (LinearMap.congr_fun (key j i) y).symm⟩
  · intro hx
    obtain ⟨⟨j, i⟩, y, rfl⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨i, y, LinearMap.congr_fun (key j i) y⟩⟩

theorem gen_chartRel : gen (perm R (iwQ p N g)) (chartRel p N g η) = diamondRelations h := by
  rw [chartRel_eq h]
  refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (iSup_le fun q => ?_)
  · obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨q, v, rfl⟩ := Set.mem_iUnion.1 hy
    have c : ∀ z : ChartLevelModule p N R g, z ∈ LinearMap.range (alg h (DD N R g q - TwistedDiamondValue N g η q)) → z ∈ diamondRelations h := fun z hz =>
      Submodule.mem_iSup_of_mem q hz
    exact c _ ⟨_, alg_eqv h _ a v⟩
  · rintro _ ⟨v, rfl⟩
    exact mem_gen _ (Set.mem_iUnion.2 ⟨q, v, rfl⟩)

theorem diamondRelations_le_chartWeylRelations : diamondRelations h ≤ chartWeylRelations p N g η := by
  rw [← gen_chartRel h]
  refine Submodule.span_le.2 fun x hx => ?_
  obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
  exact gen_stable _ _ a (mem_gen _ (Or.inl hy))

theorem hecke_permMatrix_eq_weylOperator (j : ι) (s : GA K N) (σ : Equiv.Perm (Fin N)) (e : s.val = σ.permMatrix (Af K)) (x : ChartLevelModule p N R g) :
    (hk N R (iwQ p N g) (part {(g j).w} s)).hom x = W p N R g h.1 (Pi.mulSingle j σ) x := by
  refine (hecke_hom_apply_eq_localHecke _ _ x).trans (LinearMap.congr_fun (L_congr h.1 fun k => ?_) x)
  rw [atPlace_part, localComponent_wx_eq_perm_inv]
  obtain rfl | ne := eq_or_ne k j
  · rw [if_pos (show wp g k ∈ ({(g k).w} : Set (Pl K)) from rfl), Pi.mulSingle_eq_same]
    refine Units.ext (Matrix.ext fun a b => ?_)
    show ev _ (s.val a b) = if a = σ⁻¹ b then 1 else 0
    rw [e, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite (ev _), map_one, map_zero]
    simp [Equiv.toPEquiv_apply, Equiv.eq_symm_apply]
  · rw [if_neg (show wp g k ∉ ({(g j).w} : Set (Pl K)) from fun c => ne (h.1 c)), Pi.mulSingle_eq_of_ne ne, inv_one, map_one]

theorem hk1_weyl (j : ι) (s : GA K N) (σ : Equiv.Perm (Fin N)) (e : s.val = σ.permMatrix (Af K)) (x : ChartLevelModule p N R g) :
    (hk N R (iwQ p N g) (part {(g j).w} s) - 1).hom x = (W p N R g h.1 (Pi.mulSingle j σ) x - x : ChartLevelModule p N R g) :=
  congrArg (fun z : ChartLevelModule p N R g => z - x) (hecke_permMatrix_eq_weylOperator h j s σ e x)

theorem W_one_apply (x : ChartLevelModule p N R g) : W p N R g h.1 1 x = x := by
  have : W p N R g h.1 1 = 1 := by
    rw [W, L_congr h.1 (y := 1) fun j => by rw [localComponent_wx_eq_perm_inv, Pi.one_apply, inv_one, map_one, map_one]]
    exact Loc.hecke_eq_one_of_mem (one_mem _)
  rw [this]; rfl

theorem W_sub_mem (σ : ι → Equiv.Perm (Fin N)) (x : ChartLevelModule p N R g) : W p N R g h.1 σ x - x ∈ chartWeylRelations p N g η := by
  suffices key : ∀ S : Finset ι, ∀ σ : ι → Equiv.Perm (Fin N), (∀ j ∉ S, σ j = 1) → ∀ x : ChartLevelModule p N R g,
      W p N R g h.1 σ x - x ∈ chartWeylRelations p N g η from key univ σ (fun j hj => absurd (mem_univ j) hj) x
  intro S
  induction S using Finset.induction with
  | empty =>
    intro σ hσ x
    obtain rfl : σ = 1 := funext fun j => hσ j (notMem_empty j)
    rw [W_one_apply h x, sub_self]
    exact zero_mem _
  | insert a S _ ih =>
    intro σ hσ x
    have e : σ = Pi.mulSingle a (σ a) * Function.update σ a 1 := funext fun j => by
      rcases eq_or_ne j a with rfl | hj <;> simp [*]
    have hr : ∀ j ∉ S, Function.update σ a 1 j = 1 := fun j hj => by
      rcases eq_or_ne j a with rfl | hne
      · simp
      · rw [Function.update_of_ne hne]; exact hσ j (by simp [hne, hj])
    rw [e, W_mul h, Module.End.mul_apply, ← sub_add_sub_cancel _ (W p N R g h.1 (Function.update σ a 1) x) x]
    refine add_mem ?_ (ih _ hr x)
    let s : GA K N := ⟨(σ a).permMatrix (Af K), (σ a)⁻¹.permMatrix (Af K),
      by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
      by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
    exact mem_gen (perm R (iwQ p N g)) (Or.inr (Set.mem_iUnion₂.2 ⟨a, s, Set.mem_iUnion.2
      ⟨⟨σ a, rfl⟩, W p N R g h.1 (Function.update σ a 1) x, hk1_weyl h a s (σ a) rfl _⟩⟩))

def opP : MvPolynomial (ι × Fin N) R →ₐ[R] Module.End R (ChartLevelModule p N R g) := (laurentAction h).comp toLaurentPolynomial

theorem weyl_semiconjBy_polyOperator_rename (σ : ι → Equiv.Perm (Fin N)) (P : MvPolynomial (ι × Fin N) R) :
    SemiconjBy (W p N R g h.1 σ) (opP h P) (opP h (MvPolynomial.rename (fun q : ι × Fin N => (q.1, σ q.1 q.2)) P)) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (Algebra.commutes r (W p N R g h.1 σ)).symm
  | add P Q hP hQ => simpa only [map_add] using hP.add_right hQ
  | mul_X P q hP =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.rename_X]
    refine hP.mul_right ?_
    simp only [opP, toLaurentPolynomial, AlgHom.comp_apply, MvPolynomial.aeval_X, laurentAction_single]
    exact weyl_semiconjBy_torusGenerator h σ q

theorem polyOperator_mem_diamondRelations (P : MvPolynomial (ι × Fin N) R) {x : ChartLevelModule p N R g} (hx : x ∈ diamondRelations h) : opP h P x ∈ diamondRelations h := by
  have : diamondRelations h ≤ (diamondRelations h).comap (opP h P) := iSup_le fun q => by
    rintro _ ⟨v, rfl⟩
    refine Submodule.mem_iSup_of_mem q ⟨opP h P v, ?_⟩
    show alg h _ (alg h _ v) = alg h _ (alg h _ v)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
  exact this hx

theorem polyOperator_equivariant (P : MvPolynomial (ι × Fin N) R) (a : GA K N) (v : perm R (iwQ p N g)) :
    opP h P ((perm R (iwQ p N g)).ρ a v) = (perm R (iwQ p N g)).ρ a (opP h P v) := alg_eqv h _ a v

def onZ (P : MvPolynomial (ι × Fin N) R) :
    quo (perm R (iwQ p N g)) (chartRel p N g η) ⟶ quo (perm R (iwQ p N g)) (chartRel p N g η) :=
  down (opP h P) _ _ (polyOperator_equivariant h P) fun x hx => by
    have := mem_gen (perm R (iwQ p N g)) hx
    rw [gen_chartRel h] at this ⊢
    exact polyOperator_mem_diamondRelations h P this

def onC (t : MvPolynomial (ι × Fin N) R) : chart p N g η ⟶ chart p N g η :=
  down (opP h (MvPolynomial.aeval (es' R) t)) _ _ (polyOperator_equivariant h _) fun x hx => by
    rcases hx with hx | hx
    · have := mem_gen (perm R (iwQ p N g)) hx
      rw [gen_chartRel h] at this
      exact diamondRelations_le_chartWeylRelations h (polyOperator_mem_diamondRelations h _ this)
    · obtain ⟨j, s, hs⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨⟨σ, e⟩, y, rfl⟩ := Set.mem_iUnion.1 hs
      have c : MvPolynomial.rename (fun q : ι × Fin N => (q.1, (Pi.mulSingle j σ : ι → Equiv.Perm (Fin N)) q.1 q.2))
          (MvPolynomial.aeval (es' R) t) = MvPolynomial.aeval (es' R) t := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        simp only [rename_es']
      have k1 : ∀ y : ChartLevelModule p N R g, opP h (MvPolynomial.aeval (es' R) t) (W p N R g h.1 (Pi.mulSingle j σ) y - y) ∈ chartWeylRelations p N g η := fun y => by
        have := LinearMap.congr_fun (weyl_semiconjBy_polyOperator_rename h (Pi.mulSingle j σ) (MvPolynomial.aeval (es' R) t)).eq y
        rw [c, Module.End.mul_apply, Module.End.mul_apply] at this
        rw [map_sub, ← this]
        exact W_sub_mem h _ _
      exact (congrArg (fun z : ChartLevelModule p N R g => opP h (MvPolynomial.aeval (es' R) t) z ∈ chartWeylRelations p N g η) (hk1_weyl h j s σ e y)).mpr (k1 y)

theorem symmetricQuotientOperator_mk (t : MvPolynomial (ι × Fin N) R) (x : ChartLevelModule p N R g) :
    (onC h t).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (opP h (MvPolynomial.aeval (es' R) t) x) := rfl

theorem polyQuotientOperator_mk (P : MvPolynomial (ι × Fin N) R) (x : ChartLevelModule p N R g) :
    (onZ h P).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (opP h P x) := rfl

theorem chartT_eq (j : ι) (i : Fin N) : chartT p N g η j i = onC h (MvPolynomial.X (j, i)) := by
  refine lin_eq _ fun x => ?_
  conv_lhs => rw [← Quotient.out_eq x]
  refine (symmetricQuotientOperator_mk h _ _).trans (congrArg Submodule.Quotient.mk ?_)
  show opP h _ _ = _
  rw [MvPolynomial.aeval_X, es', esym, map_sum]
  refine (LinearMap.sum_apply _ _ _).trans (sum_congr rfl fun S _ => ?_)
  rw [opP, AlgHom.comp_apply, map_prod, laurentAction, AlgHom.comp_apply, map_prod]
  simp only [toLaurentPolynomial, MvPolynomial.aeval_X, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, xpow_single_eq_xx]
  rw [← map_prod, alg_of]
  refine Eq.trans ?_ (hecke_hom_apply_eq_localHecke _ _ _).symm
  refine LinearMap.congr_fun (congrArg (L p N R g) (congrArg _ (funext fun k => ?_))) _
  simp [xx, Finset.prod_apply, Pi.mulSingle_apply]

theorem main (v : ι → Fin N → R) (δ : Fin N → (Af K)ˣ →* Rˣ) (hv : ∀ j i, (δ i (g j).ϖ : R) = v j i)
    (l : List (ι × Fin N)) (hn : l.Nodup) (hl : ∀ a, a ∈ l) (i : ℤ) (hi : i + 1 < 0) :
    Kill (disc v) ((Kos.cones l).obj (Kos.of (one.obj (chart p N g η)) fun a => one.map (chartKoszulOperator g η δ a))).C i := by
  let s : ι × Fin N → R := fun a => esym (v a.1) a.2
  let y : ι × Fin N → MvPolynomial (ι × Fin N) R := fun a => MvPolynomial.X a - MvPolynomial.C (s a)
  have hU : ∀ a, chartKoszulOperator g η δ a = onC h (y a) := fun a => by
    refine ext_ap fun z => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [chartKoszulOperator, chartT_eq h, sub_ap, smul_ap, id_ap]
    have : ∀ z : ChartLevelModule p N R g, Submodule.Quotient.mk (p := chartWeylRelations p N g η) (opP h (MvPolynomial.aeval (es' R) (MvPolynomial.X a)) z) -
        s a • Submodule.Quotient.mk (p := chartWeylRelations p N g η) z = Submodule.Quotient.mk (p := chartWeylRelations p N g η) (opP h (MvPolynomial.aeval (es' R) (y a)) z) := fun z => by
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
      refine congrArg _ ?_
      simp only [y, map_sub, MvPolynomial.aeval_C, AlgHom.commutes, LinearMap.sub_apply, Module.algebraMap_end_apply]
      rfl
    simp only [hv]
    exact this z
  have commC : ∀ t t', onC h t ≫ onC h t' = onC h t' ≫ onC h t := fun t t' => ext_ap fun z => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    refine congrArg Submodule.Quotient.mk (LinearMap.congr_fun (?_ : opP (N := N) h _ * opP (N := N) h _ = opP (N := N) h _ * opP (N := N) h _) z)
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]
  let UZ : ι × Fin N → (quo (perm R (iwQ p N g)) (chartRel p N g η) ⟶ quo (perm R (iwQ p N g)) (chartRel p N g η)) :=
    fun a => onZ h (es' R a - MvPolynomial.C (s a))
  have commZ : ∀ a b, UZ a ≫ UZ b = UZ b ≫ UZ a := fun a b => ext_ap fun z => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [UZ, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    refine congrArg Submodule.Quotient.mk (LinearMap.congr_fun (?_ : opP (N := N) h _ * opP (N := N) h _ = opP (N := N) h _ * opP (N := N) h _) z)
    rw [← map_mul, ← map_mul, mul_comm]
  have eU : ∀ a, opP h (es' R a - MvPolynomial.C (s a)) = laurentAction h (lu s a) := fun a => by
    rw [opP, AlgHom.comp_apply, lu, map_sub, es', ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    refine congrArg _ (congrArg (· - _) ?_)
    show toLaurentPolynomial.toRingHom (esym (fun i => MvPolynomial.X (a.1, i)) a.2) = _
    rw [map_esym]
    simp [toLaurentPolynomial]
  have exZ : Kill 1 ((Kos.cones l).obj (Kos.of (one.obj (quo (perm R (iwQ p N g)) (chartRel p N g η))) fun a => one.map (UZ a))).C i := by
    obtain ⟨l0, n0, a0, reg⟩ := exists_order_regular_chartLevelModule h s
    have hp : l.Perm l0.reverse := (List.perm_ext_iff_of_nodup hn (List.nodup_reverse.2 n0)).2 (by simp [hl, a0])
    obtain ⟨φ⟩ := PatchedBaseChange.cones_perm (𝒞 := Rep.{0} R (GA K N)) hp
    refine Kill.of_iso (φ.app _) (kill_ordered_one UZ commZ _ (fun pre k post e z hz => ?_) i hi)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have e' : l0 = pre.reverse ++ k :: post.reverse := by
      rw [← List.reverse_reverse l0, e]; simp
    have inv : ∀ (F : Finset (ι × Fin N)) (w : ChartLevelModule p N R g), (Submodule.Quotient.mk w : quo (perm R (iwQ p N g)) (chartRel p N g η)) ∈
        Submodule.span R (⋃ b ∈ F, Set.range (UZ b).hom) ↔ w ∈ span' h s F := by
      intro F w
      rw [span', ← gen_chartRel h]
      exact mem_span_quo (perm R (iwQ p N g)) _ _ (fun b => laurentAction h (lu s b)) UZ (fun b x => by rw [← eU]; rfl) w
    refine (inv _ z).2 ?_
    have hz' := (inv _ (opP h (es' R k - MvPolynomial.C (s k)) z)).1 hz
    rw [eU] at hz'
    have hF : ∀ F F' : Finset (ι × Fin N), (∀ b, b ∈ F ↔ b ∈ F') → ∀ w, w ∈ span' h s F → w ∈ span' h s F' :=
      fun F F' e w hw => Finset.ext e ▸ hw
    exact hF _ _ (fun b => by simp) z (reg pre.reverse k post.reverse e' z (hF _ _ (fun b => by simp) _ hz'))
  obtain ⟨t, ht⟩ := exists_coeff v
  have W_sd : ∀ σ τ : ι → Equiv.Perm (Fin N), SemiconjBy (W p N R g h.1 σ) (opP h (sd v τ)) (opP h (sd v (σ * τ))) := fun σ τ =>
    rename_sd v σ τ ▸ weyl_semiconjBy_polyOperator_rename h σ (sd v τ)
  let SW : Module.End R (ChartLevelModule p N R g) := ∑ σ, W p N R g h.1 σ
  have SW_sym : ∀ t', SW * opP h (MvPolynomial.aeval (es' R) t') = opP h (MvPolynomial.aeval (es' R) t') * SW := fun t' => by
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun σ _ => (weyl_semiconjBy_polyOperator_rename h σ _).eq.trans ?_
    congr 2
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [rename_es']
  let nW : chart p N g η ⟶ quo (perm R (iwQ p N g)) (chartRel p N g η) :=
    down SW _ _ (fun a x => LinearMap.congr_fun ((Commute.sum_left _ (fun σ => W p N R g h.1 σ) ((perm R (iwQ p N g)).ρ a : Module.End R (ChartLevelModule p N R g))
      (fun σ _ => LinearMap.ext fun w => W_eqv h σ a w)).eq) x) fun x hx => by
      rcases hx with hx | hx
      · rw [chartRel_eq h] at hx
        obtain ⟨q, y, rfl⟩ := Set.mem_iUnion.1 hx
        rw [gen_chartRel h]
        show (∑ σ, W p N R g h.1 σ) _ ∈ _
        rw [LinearMap.sum_apply]
        refine sum_mem fun σ _ => Submodule.mem_iSup_of_mem (q.1, σ q.1 q.2) ⟨W p N R g h.1 σ y, ?_⟩
        rw [map_sub, map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply]
        exact LinearMap.congr_fun ((weyl_semiconjBy_diamond h σ q).sub_right (weyl_semiconjBy_twistedDiamondValue h σ q)).eq.symm y
      · obtain ⟨j, s', hs⟩ := Set.mem_iUnion₂.1 hx
        obtain ⟨⟨σ, e⟩, y, rfl⟩ := Set.mem_iUnion.1 hs
        have : SW * W p N R g h.1 (Pi.mulSingle j σ) = SW := by
          simp only [SW, sum_mul, ← W_mul h]
          exact Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle j σ : ι → Equiv.Perm (Fin N))) (W p N R g h.1)
        have k1 : ∀ y : ChartLevelModule p N R g, SW (W p N R g h.1 (Pi.mulSingle j σ) y - y) ∈ diamondRelations h := fun y => by
          rw [map_sub, ← Module.End.mul_apply, this, sub_self]
          exact zero_mem _
        rw [gen_chartRel h]
        exact (congrArg (fun z : ChartLevelModule p N R g => SW z ∈ diamondRelations h) (hk1_weyl h j s' σ e y)).mpr (k1 y)
  let rd : quo (perm R (iwQ p N g)) (chartRel p N g η) ⟶ chart p N g η :=
    down (opP h (sd v 1)) _ _ (polyOperator_equivariant h _) fun x hx => by
      have := mem_gen (perm R (iwQ p N g)) hx
      rw [gen_chartRel h] at this
      exact diamondRelations_le_chartWeylRelations h (polyOperator_mem_diamondRelations h _ this)
  have fac : nW ≫ rd = disc v • 𝟙 (chart p N g η) + ∑ a, onC h (t a) ≫ chartKoszulOperator g η δ a := ext_ap fun z => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [add_ap, smul_ap, id_ap, sum_ap]
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hU]
    show Submodule.Quotient.mk (p := chartWeylRelations p N g η) (opP h (sd v 1) (SW x)) = _
    have hD : ∀ x : ChartLevelModule p N R g, opP h (∑ σ, sd v σ) x = disc v • x + ∑ a, opP h (MvPolynomial.aeval (es' R) (y a)) (opP h (MvPolynomial.aeval (es' R) (t a)) x) := fun x => by
      rw [ht, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
      refine congrArg _ (sum_congr rfl fun a _ => ?_)
      simp only [y, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, s]
      rw [← map_sub, mul_comm, map_mul, Module.End.mul_apply]
    have hS : ∀ x : ChartLevelModule p N R g, Submodule.Quotient.mk (p := chartWeylRelations p N g η) (opP h (sd v 1) (SW x)) = Submodule.Quotient.mk (opP h (∑ σ, sd v σ) x) := fun x => by
      rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
        ← Equiv.sum_comp (Equiv.inv (ι → Equiv.Perm (Fin N))) (fun σ => opP h (sd v σ) x)]
      rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_sum, map_sum]
      refine sum_congr rfl fun σ _ => ?_
      have := LinearMap.congr_fun (W_sd σ σ⁻¹).eq x
      rw [mul_inv_cancel, Module.End.mul_apply, Module.End.mul_apply] at this
      rw [← this, Equiv.inv_apply]
      exact (Submodule.Quotient.eq _).2 (W_sub_mem h σ _)
    refine (hS x).trans ?_
    refine (congrArg (Submodule.Quotient.mk (p := chartWeylRelations p N g η)) (hD x)).trans ?_
    have fin : ∀ x : ChartLevelModule p N R g, (chartWeylRelations p N g η).mkQ (disc v • x + ∑ a, opP h (MvPolynomial.aeval (es' R) (y a)) (opP h (MvPolynomial.aeval (es' R) (t a)) x)) =
        disc v • Submodule.Quotient.mk (p := chartWeylRelations p N g η) x +
          ∑ a, Submodule.Quotient.mk (p := chartWeylRelations p N g η) (opP h (MvPolynomial.aeval (es' R) (y a)) (opP h (MvPolynomial.aeval (es' R) (t a)) x)) :=
      fun x => by rw [map_add, map_smul, map_sum]; rfl
    exact fin x
  have hofU : ∀ {V : Rep.{0} R (GA K N)} (U : ι × Fin N → (V ⟶ V)), (∀ a b, U a ≫ U b = U b ≫ U a) →
      (Kos.of (one.obj V) fun a => one.map (U a)).U = fun a => one.map (U a) := fun U c => by
    simp only [Kos.of]
    rw [if_pos fun a b => by rw [← Functor.map_comp, ← Functor.map_comp, c]]
  have commK : ∀ a b, chartKoszulOperator g η δ a ≫ chartKoszulOperator g η δ b = chartKoszulOperator g η δ b ≫ chartKoszulOperator g η δ a := fun a b => by rw [hU, hU, commC]
  refine kill_of_factor (n := ⟨one.map nW, fun a => ?_⟩) (r := ⟨one.map rd, fun a => ?_⟩) (d := disc v)
    (T := fun a => ⟨one.map (onC h (t a)), fun b => ?_⟩) hl ?_ exZ
  · rw [hofU _ commK, hofU _ commZ]
    show one.map _ ≫ one.map _ = one.map _ ≫ one.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ (ext_ap fun z => ?_)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [hU, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, UZ, symmetricQuotientOperator_mk]
    refine congrArg Submodule.Quotient.mk ?_
    have := LinearMap.congr_fun (SW_sym (y a)) x
    simp only [y, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Module.End.mul_apply] at this ⊢
    first | exact this | exact this.symm
  · rw [hofU _ commK, hofU _ commZ]
    show one.map _ ≫ one.map _ = one.map _ ≫ one.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ (ext_ap fun z => ?_)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [hU, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, UZ, polyQuotientOperator_mk]
    refine congrArg Submodule.Quotient.mk ?_
    refine LinearMap.congr_fun (?_ : opP (N := N) h _ * opP (N := N) h _ = opP (N := N) h _ * opP (N := N) h _) x
    rw [show MvPolynomial.aeval (es' R) (y a) = es' R a - MvPolynomial.C (s a) by simp [y, MvPolynomial.algebraMap_eq],
      ← map_mul, ← map_mul, mul_comm]
  · rw [hofU _ commK]
    show one.map _ ≫ one.map _ = one.map _ ≫ one.map _
    rw [← Functor.map_comp, ← Functor.map_comp, hU, commC]
  · show one.map nW ≫ one.map rd = _
    rw [← Functor.map_comp, fac]
    refine Eq.trans ?_ (congrArg _ (sum_congr rfl fun a _ => congrArg (one.map (onC h (t a)) ≫ ·) (congrFun (hofU _ commK) a).symm))
    refine HomologicalComplex.from_single_hom_ext ?_
    simp [one, HomologicalComplex.single_map_f_self]
    rfl

end ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
