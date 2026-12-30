import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Shapiro
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Gal.ArtinFormalism
open Matrix Lines
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {A R B O ι σ n m G : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] [CommGroup σ] [Fintype n] [DecidableEq n] [CommRing O] [IsDomain O] [CommRing B]

theorem groupDet_domain {χ : σ → σ →* O} (hχ : Function.Injective χ) (M : n → n → σ → O) :
    (of fun x y : n × σ => M x.1 y.1 (x.2⁻¹ * y.2)).det = ∏ j, (of fun a b => ∑ g, M a b g * χ j g).det := by
  have hE : (of fun g j => χ j g).det ≠ 0 := fun h => by
    obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2 h
    exact hv (funext (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom σ O).comp χ hχ) v
      (funext fun g => by simpa [mulVec, dotProduct, mul_comm] using congrFun e g)))
  refine mul_right_cancel₀ (b := ((1 : Matrix n n O) ⊗ₖ of fun g j => χ j g).det) (by simp [det_kronecker, hE]) ?_
  rw [← det_blockDiagonal, ← det_mul, mul_comm, ← det_mul]
  congr 1; ext ⟨a, g⟩ ⟨b, j⟩
  suffices ∑ x, M a b (g⁻¹ * x) * χ j x = χ j g * ∑ x, M a b x * χ j x by
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, blockDiagonal_apply]
  rw [← Equiv.sum_comp (.mulLeft g), Finset.mul_sum]
  simp [mul_left_comm (χ j g)]

theorem groupDet {χ : σ → σ →* O} (hχ : Function.Injective χ) (φ : O →+* R) (M : n → n → σ → R) :
    (of fun x y : n × σ => M x.1 y.1 (x.2⁻¹ * y.2)).det = ∏ j, (of fun a b => ∑ g, M a b g * φ (χ j g)).det := by
  have := congrArg (MvPolynomial.eval₂Hom φ fun x : n × n × σ => M x.1 x.2.1 x.2.2)
    (groupDet_domain (χ := fun j => MvPolynomial.C.toMonoidHom.comp (χ j))
      (fun i j h => hχ (MonoidHom.ext fun g => MvPolynomial.C_injective _ _ (DFunLike.congr_fun h g))) fun a b g => MvPolynomial.X (a, b, g))
  simp only [map_prod, RingHom.map_det] at this
  convert this using 2
  · ext; simp
  · congr 1; ext; simp

theorem app_det (f : B →+* R) (D : Matrix n (n ⊕ ι) B) (u : G → n ⊕ ι → B) (c : ι → G →₀ R) :
    app (f ∘ fun g => (fromRows D (of fun i => u (g i))).det) c = (fromRows (D.map f) (of fun i j => val (c i) fun g => f (u g j))).det := by
  let F := (detRowAlternating (R := R) (n := n ⊕ ι)).toMultilinearMap.currySum (D.map f)
  have : (fun i j => val (c i) fun g => f (u g j)) = fun i => ∑ g ∈ (c i).support, c i g • (f ∘ u g) := by
    ext; simp [val, Finsupp.linearCombination_apply, Finsupp.sum]
  refine .symm ((congrArg F this).trans ((F.map_sum_finset _ _).trans (Finset.sum_congr rfl fun g _ => ?_)))
  rw [F.map_smul_univ, Function.comp_apply, f.map_det, RingHom.mapMatrix_apply, fromRows_map]; rfl

theorem det_congr {D : Matrix n (n ⊕ ι) R} {U V : Matrix ι (n ⊕ ι) R}
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M] (x : _ → M), mvec D x = 0 → ∀ i, mvec U x i = mvec V x i) :
    (fromRows D U).det = (fromRows D V).det := by
  have := h _ _ (RowCoker.rel D)
  simp only [RowCoker.matVec_gen, Submodule.mkQ_apply, Submodule.Quotient.eq, ← range_vecMulLinear] at this
  choose Y hY using this
  have e : of Y * D = U - V := funext hY
  rw [show fromRows D U = fromBlocks (1 : Matrix n n R) 0 (of Y) (1 : Matrix ι ι R) * fromRows D V by simp [fromBlocks_mul_fromRows, e], det_mul]
  simp

variable {K L : LimitField p} {S Z : Set (Place p)} {z : Place p} [Algebra R B] [Algebra A B] [IsScalarTower A R B]
  (reg : B →ₐ[R] Matrix σ σ R) {ρ : MatRep K.toSubgroup Unit R} {W : MatRep K.toSubgroup Unit B} {π : K.toSubgroup →* σ} {t : σ → K.toSubgroup}

theorem tensor_one [Group G] {M : Type} [AddCommGroup M] [Module R M] (r : MatRep G Unit R) (g) (x : Unit → M) :
    r.tensor M g x = r g () () • x := by ext; simp [mvec]

variable (ht : IsCosetReps K.toSubgroup L fun j => t j) (hπ : ∀ g, π g = 1 ↔ g.1 ∈ L.toSubgroup) (πt : ∀ j, π (t j) = j)
  (hW : ∀ g a b, reg (W g () ()) a b = if a * π g = b then ρ g () () else 0) (hS : IsStable K S) (hZ : IsStable K Z) (hu : UnramOutside K L S)
include hπ πt hW hS hZ hu

theorem shapiro {D : Matrix m n B} {u} (P : Presents (W.H1 A S Z) D u) (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] :
    letI ker := {x : n × σ → M | mvec (of fun (i : m × σ) j => reg (D i.1 j.1) i.2 j.2) x = 0}
    letI U := fun a s => of fun i (j : n × σ) => reg (u s i j.1) a j.2
    Set.BijOn (fun x s => mvec (U 1 s) x) ker ((ρ.res ht.le).H1 A S Z M) ∧
      ∀ x ∈ ker, ∀ (g : K.toSubgroup) v w, mvec (U 1 (g • v, g • w)) x = ρ g () () • mvec (U (π g) (v, w)) x := by
  obtain ⟨_, sm⟩ : ∃ _ : Module B (σ → M), ∀ (β : B) (x : σ → M), β • x = mvec (reg β) x := by
    let _ : SMul B (σ → M) := ⟨fun β => mvec (reg β)⟩
    have sm (β : B) (x : σ → M) : β • x = mvec (reg β) x := rfl
    exact ⟨.ofMinimalAxioms (fun β => map_add (matVecLin M (reg β))) (fun _ _ _ => by ext; simp [sm, mvec, add_smul, Finset.sum_add_distrib])
      (by simp [sm, matVec_mul]) (by simp [sm]), sm⟩
  have : IsScalarTower A B (σ → M) := .of_algebraMap_smul fun a x => by
    rw [sm, IsScalarTower.algebraMap_apply A R B, reg.commutes]; ext; simp [mvec, algebraMap_matrix_apply]
  have mv {m : Type} (E : Matrix m n B) (x : n × σ → M) (i a) : mvec E x.curry i a = ∑ j : n × σ, reg (E i j.1) a j.2 • x j := by
    simp [mvec, sm, Fintype.sum_prod_type]
  have act (g x i a) : W.tensor (σ → M) g x i a = ρ g () () • x i (a * π g) := by
    rw [tensor_one, Pi.smul_apply, sm]; simp [mvec, hW]
  have eqv {b} (hb : b ∈ W.H1 A S Z (σ → M)) (g : K.toSubgroup) (v w i) : b (g • v, g • w) i 1 = ρ g () () • b (v, w) i (π g) := by
    rw [IsSymbol.equiv hb, act, one_mul]
  have mul (g h) : ρ g () () * ρ h () () = ρ (g * h) () () := by simp [mul_apply]
  have b1 : Set.BijOn Function.curry {x : n × σ → M | mvec (of fun (i : m × σ) j => reg (D i.1 j.1) i.2 j.2) x = 0} {x | mvec D x = 0} :=
    (Equiv.curry n σ M).bijOn fun x => by simp only [Set.mem_setOf, funext_iff, Equiv.curry_apply, mv, Prod.forall]; rfl
  refine ⟨((?_ : Set.BijOn (fun (b : _ → Unit → σ → M) s i => b s i 1) _ _).comp ((P (σ → M)).comp b1)).congr fun x _ => funext₂ fun s i => mv ..,
    fun x hx g v w => funext fun i => by have := eqv (((P (σ → M)).comp b1).mapsTo hx) g v w i; simp only [Function.comp_apply, mv] at this; exact this⟩
  refine ⟨fun b (hb : IsSymbol _ _ _ _ b) => ?_, fun b hb b' hb' e => ?_, fun b (hb : IsSymbol _ _ _ _ b) => ?_⟩
  · let inc := Subgroup.inclusion ht.le
    let e (x : Unit → σ → M) (i) := x i 1
    exact ⟨fun v w h => congrArg e (hb.zero v w h), fun _ a _ b _ c => congrArg e (hb.add _ a _ b _ c),
      fun l v w => funext fun i => (eqv hb (inc l) v w i).trans (by rw [tensor_one, (hπ _).2 l.2]; rfl),
      fun v a l hl => congrArg e (hb.unr v a (inc l) hl),
      fun v a => .pi fun i => (((hb.cont v a).comp (f := inc) (continuous_inclusion ht.le)).apply i).apply 1⟩
  · ext ⟨v, w⟩ i a
    simpa only [eqv hb, eqv hb', smul_smul, mul, inv_mul_cancel, map_one, one_apply_eq, one_smul, πt] using
      congrArg (ρ (t a)⁻¹ () () • ·) (congrFun₂ e (t a • v, t a • w) i)
  have hz (g : K.toSubgroup) (v) : g • v ∈ Z ↔ v ∈ Z := hZ.smul_mem_iff g.2
  let F : Place p × Place p → Unit → σ → M := fun s i a => ρ (t a)⁻¹ () () • b (t a • s.1, t a • s.2) i
  have hF (g s i) : F s i (π g) = ρ g⁻¹ () () • b (g • s.1, g • s.2) i := by
    have : b ((t (π g) * g⁻¹) • g • s.1, (t (π g) * g⁻¹) • g • s.2) = ρ (t (π g) * g⁻¹) () () • _ :=
      (hb.equiv ⟨_, (hπ (t (π g) * g⁻¹)).1 (by simp [πt])⟩ (g • s.1) (g • s.2)).trans (tensor_one ..)
    simp only [smul_smul, inv_mul_cancel_right] at this
    simp only [F, this, Pi.smul_apply, smul_smul, mul, inv_mul_cancel_left]
  refine ⟨F, ⟨fun v w h => funext₂ fun i a => ?_, fun _ h1 _ h2 _ h3 => funext₂ fun i a => ?_, fun g v w => funext₂ fun i a => ?_,
    fun v h g hg => funext₂ fun i a => ?_, fun v h => .pi fun i => .pi fun a => ?_⟩, funext₂ fun s i => by simpa using hF 1 s i⟩
  · simp [F, hb.zero (t a • v) (t a • w) (by simpa only [hz] using h)]
  · simp [F, ← hb.add _ ((hz (t a) _).2 h1) _ ((hz (t a) _).2 h2) _ ((hz (t a) _).2 h3)]
  · rw [act, ← πt a, ← map_mul, hF, hF]; simp only [smul_smul, mul, _root_.mul_inv_rev, mul_inv_cancel_left]
  · obtain ⟨l, hl, e⟩ := Selmer.conj_inertia hS hu hg (inv_mem (t a).2)
    have := hb.unr _ ((hz (t a) _).2 h) l hl
    simp only [Subgroup.smul_def] at this
    simp [F, Subgroup.smul_def, e, mul_smul, this]
  · refine ((((Selmer.isCont_glue (A := A) ht (fun g => b (t a • v, g • v)) fun k hk => ?_).comp (f := (t a * ·)) (by fun_prop)).apply i).map
      ((LinearMap.lsmul R M (ρ (t a)⁻¹ () ())).restrictScalars A)).congr fun g => by simp [F, Subgroup.smul_def, mul_smul]
    refine ((IsCont.const (b (t a • v, k • v))).add (hb.cont _ (hZ k hk v h))).congr fun l => ?_
    rw [mul_smul]
    exact hb.add _ ((hz _ _).2 h) _ (hZ k hk v h) _ (hZ _ (ht.le l.2) _ (hZ k hk v h))

theorem core (hz : z ∈ Z) (circ : ∀ β a b, reg β 1 (a⁻¹ * b) = reg β a b) {χ : σ → σ →* O} (hχ : Function.Injective χ) (φ : O →+* R)
    (ψ : σ → B →+* R) (hψ : ∀ j β, ψ j β = ∑ g, reg β 1 g * φ (χ j g)) {Δ : (ι → 𝔾 p) → B} (h : IsGal A W S Z z Δ) :
    ∃ Δ' : (ι × σ → 𝔾 p) → R, IsGal A (K := L) (ρ.res ht.le) S Z z Δ' ∧ ∀ (R' : Type) [CommRing R'] (f : R →+* R') (c : ι → 𝔾 p →₀ R'),
      (∀ i, IsCycle (K := L) ((ρ.res ht.le).map f) ⊤ (c i)) →
      app (f ∘ Δ') (fun x => (c x.1).mapDomain fun g => (t x.2).1 * g * (t x.2).1⁻¹) =
        f (∏ x : ι × σ, ρ (t x.2) () ()) * ∏ j, app (f.comp (ψ j) ∘ Δ) c := by
  obtain ⟨n, _, _, D, u, P, hΔ⟩ := h
  obtain rfl := funext hΔ
  have sh := shapiro reg ht hπ πt hW hS hZ hu P
  let e := (Equiv.sumProdDistrib n ι σ).symm
  let U (a s) := of fun i (j : (n ⊕ ι) × σ) => reg (u s i j.1) a j.2
  let D' := of fun (i : n × σ) (j : (n ⊕ ι) × σ) => reg (D i.1 j.1) i.2 j.2
  have P' : Presents ((ρ.res ht.le).H1 A S Z) D' (U 1) := fun M _ _ _ _ => (sh M).1
  refine ⟨_, ⟨n × σ, inferInstance, inferInstance, _, _, P'.reindex (.refl _) e, fun _ => rfl⟩, fun R' _ f c hc => ?_⟩
  simp only [app_det _ D fun g => u (z, inK K.toSubgroup g • z) ()]
  rw [app_det f (D'.submatrix (Equiv.refl _) e) fun g => (U 1 (z, inK L.toSubgroup g • z)).submatrix id e ()]
  refine ((det_congr (n := n × σ) (ι := ι × σ)
    (V := of fun x j => f (ρ (t x.2) () ()) * val (c x.1) fun g => f (U x.2 (z, inK K.toSubgroup g • z) () (e j))) ?_).trans ?_)
  · rintro M _ _ x hx ⟨i, a⟩
    let _ := Module.compHom M f
    let _ := Module.compHom M (algebraMap A R)
    have : IsScalarTower A R M := .of_algebraMap_smul fun _ _ => rfl
    have mv {m : Type} (E : Matrix m _ R) (i) : mvec E (x ∘ e.symm) i = ∑ j, f (E i (e j)) • x j := by
      rw [mvec, ← e.sum_comp]; simp only [Function.comp_apply, e.symm_apply_apply]; rfl
    have k : mvec D' (x ∘ e.symm) = 0 := funext fun i => (mv D' i).trans (congrFun hx i)
    let b (a s) := mvec (U a s) (x ∘ e.symm)
    have hb : IsSymbol A ((ρ.res ht.le).tensor M) (inertiaOff L.toSubgroup S) Z (b 1) := (P' M).mapsTo (x := x ∘ e.symm) k
    have eqv : ∀ (g : K.toSubgroup) v w, b 1 (g • v, g • w) = ρ g () () • b (π g) (v, w) := (sh M).2 (x ∘ e.symm) k
    have lin (a) (s : 𝔾 p → _) : ∑ j, (val (c i) fun g => f (U a (s g) () (e j))) • x j = ∑ g ∈ (c i).support, c i g • b a (s g) () := by
      simp only [b, mv, val, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, Finset.smul_sum, smul_assoc]
      exact Finset.sum_comm
    clear_value b
    simp only [mvec, of_apply, submatrix_apply, id, mul_smul, ← Finset.smul_sum, val, Finsupp.linearCombination_mapDomain, Function.comp_def] at lin ⊢
    rw [lin, lin, eq_comm, ← sub_eq_zero, ← zero_smul R' (b 1 (z, t a • z) ()), ← (hc i).zero]
    simp only [evalChainOnCocycle, val, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    replace hg : g ∈ L.toSubgroup := ((hc i).mem g hg).2
    lift g to K.toSubgroup using ht.le hg
    have mz (g : K.toSubgroup) : g • z ∈ Z := hZ _ g.2 _ hz
    have h1 := hb.add _ hz _ (mz (t a * g * (t a)⁻¹)) _ (mz (t a * g))
    have h2 := eqv (t a * g * (t a)⁻¹) z (t a • z)
    have r : ρ (t a * g * (t a)⁻¹) () () = ρ g () () := by
      rw [show ρ (t a * g * (t a)⁻¹) () () = ρ ((t a)⁻¹ * (t a * g)) () () by simp [-inv_mul_cancel_left, mul_apply, mul_comm], inv_mul_cancel_left]
    rw [smul_smul, inv_mul_cancel_right, r, show π (t a * g * (t a)⁻¹) = 1 by simp [(hπ g).2 hg]] at h2
    rw [h2, ← hb.add _ hz _ (mz (t a)) _ (mz (t a * g)), mul_smul (t a) g, eqv, πt, ← eq_sub_iff_add_eq] at h1
    rw [show inK L.toSubgroup ((t a).1 * g * (t a).1⁻¹) • z = (t a * g * (t a)⁻¹) • z from
      congrArg (· • z) (inK_of_mem ((hπ (t a * g * (t a)⁻¹)).1 (by simp [(hπ g).2 hg]))), h1, inK_of_mem g.2, inK_of_mem hg,
      show cobd ((ρ.res ht.le).map f).lin 1 ⟨g, hg⟩ () = f (ρ g () ()) - 1 from
        (by simp [mulVec, dotProduct] : ((ρ g).map f *ᵥ 1) () - 1 = _)]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, show ∀ (r : R) (y : M), r • y = f r • y from fun _ _ => rfl]
    module
  let N : n ⊕ ι → n ⊕ ι → σ → R' := Sum.elim (fun a b g => f (reg (D a b) 1 g))
    fun i b g => val (c i) fun x => f (reg (u (z, inK K.toSubgroup x • z) () b) 1 g)
  have := det_mul_column (Sum.elim (fun _ => 1) fun x => f (ρ (t x.2) () ())) ((of fun x y : _ × σ => N x.1 y.1 (x.2⁻¹ * y.2)).submatrix e e)
  rw [det_submatrix_equiv_self, groupDet hχ (f.comp φ)] at this
  refine (congrArg det ?_).trans (this.trans (congrArg₂ _ (by simp) (Finset.prod_congr rfl fun j _ => congrArg det ?_)))
  · ext (⟨a, g⟩ | ⟨a, g⟩) b <;> simp [N, e, D', U, circ]
  · ext (a | a) b <;> simp [N, hψ, val, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
end ArtinSoluble.C.Gal.ArtinFormalism
