import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.AdelicLevel
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Norms
open NumberField Matrix Chevalley Module
open scoped TensorProduct Nat
variable {ι n F K R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field F] [Field K] [CommRing R] [CommRing S] {l : ℕ}

def Separates (z z' : ι → Rˣ) : Prop := ∀ a b, G.wt a ≠ G.wt b → IsUnit ((char (G.wt a) z').1 - char (G.wt b) z)

def IsSplit (θ : R →+* R) (γ : G.points R) : Prop := ∃ z, Separates G z z ∧ (∀ i, θ (z i) = z i) ∧ ∃ k, SemiconjBy k (toral G z) γ

theorem commute_toral (y z : ι → Rˣ) : Commute (toral G y) (toral G z) := (Commute.all y z).map _

variable {G} {z z' : ι → Rˣ}

theorem Separates.map (h : Separates G z z') (f : R →+* S) : Separates G (fun i => Units.map (f : R →* S) (z i)) fun i => Units.map (f : R →* S) (z' i) :=
  fun a b ne => by simpa [← map_char] using (h a b ne).map f

theorem Separates.exists_toral (h : Separates G z z') {g} (e : SemiconjBy g (toral G z) (toral G z')) : ∃ y, toral G y = g := by
  have mem (ν) : g.1 ∈ G.P R ν := (G.mem_P_iff ν).2 ⟨G.points_le_scheme g.2, fun a b lt => (h a b fun e => by simp [e] at lt).mul_right_eq_zero.1 <| by
    have : (g.1.1 * (G.torus z).1) a b = ((G.torus z').1 * g.1.1) a b := congr($(e.eq).1 a b)
    rw [coe_torus, coe_torus, mul_diagonal, diagonal_mul] at this
    linear_combination -this⟩
  obtain ⟨u, m, y, e⟩ := (G.mem_P _ C.isRegular_reg).1 (mem _)
  obtain rfl := G.eq_one_of_mem (-C.reg) (by rwa [neg_neg]) ((mul_mem_cancel_right (G.torus_mem_P _ y)).1 (e ▸ mem _))
  exact ⟨y, Subtype.ext (e.trans (one_mul _)).symm⟩

theorem Separates.descend [Algebra F K] {z : ι → Fˣ} (h : Separates G z z) {γ k}
    (e : SemiconjBy k (G.mapPoints (algebraMap F K) (toral G z)) (G.mapPoints (algebraMap F K) γ)) : ∃ k, SemiconjBy k (toral G z) γ := by
  obtain ⟨w, unit⟩ := G.exists_minor_field k.2
  obtain ⟨u, mu, t, p, mp, eq⟩ := G.gauss C.isRegular_reg (G.points_le_scheme (mul_mem (G.lift_mem w) k.2)) unit
  let W : G.points F := ⟨_, G.lift_mem w⟩
  obtain ⟨k, p, mp, eq, e⟩ : ∃ k p, p ∈ G.U K C.reg ∧ k.1 = u * p ∧
      SemiconjBy k (G.mapPoints (algebraMap F K) (toral G z)) (G.mapPoints (algebraMap F K) (W * γ * W⁻¹)) :=
    ⟨G.mapPoints (algebraMap F K) W * k * (toral G t)⁻¹, _, G.conj_mem_U _ (G.torus_mem_P _ t) mp,
      show GeneralLinearGroup.map _ (G.lift w) * k.1 * (G.torus t)⁻¹ = _ by rw [map_lift, eq]; simp only [mul_assoc],
      (((SemiconjBy.conj_mk W γ).map _).mul_left e).mul_left (by rw [map_toral]; exact (commute_toral ..).inv_left)⟩
  have same {R : Type} [CommRing R] [Algebra F R] (f g : K →ₐ[F] R) : G.mapPoints f.toRingHom k = G.mapPoints g.toRingHom k := by
    have s (f : K →ₐ[F] R) := e.map (G.mapPoints f.toRingHom)
    simp only [show ∀ (f : K →ₐ[F] R) x, G.mapPoints f.toRingHom (G.mapPoints (algebraMap F K) x) = G.mapPoints (algebraMap F R) x from
      fun f _ => ext_entries fun _ _ => f.commutes _, map_toral G (algebraMap F R)] at s
    obtain ⟨y, e⟩ := (h.map _).exists_toral ((s f).inv_symm_left.mul_left (s g))
    have E : G.torus y = (GeneralLinearGroup.map f.toRingHom k.1)⁻¹ * .map g.toRingHom k.1 := congr($(e).1)
    have U {ν u} (m : u ∈ G.U K ν) (f : K →ₐ[F] R) := G.map_mem_U ν f.toRingHom m
    rw [eq, map_mul, map_mul] at E
    have := G.eq_one_of_mem C.reg (mul_mem (inv_mem (U mu f)) (U mu g)) <| by
      convert mul_mem (mul_mem (G.U_le_P _ (U mp f)) (G.torus_mem_P _ y)) (inv_mem (G.U_le_P _ (U mp g))) using 1
      rw [E]; group
    rw [← inv_mul_eq_one, ← e]
    refine Subtype.ext (G.eq_one_of_mem (-C.reg) (g := G.torus y) ?_ (G.torus_mem_P _ y))
    rw [E, inv_mul_eq_one.1 this, neg_neg, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact mul_mem (inv_mem (U mp f)) (U mp g)
  have inj := (algebraMap F K).injective
  obtain ⟨k, rfl⟩ := exists_mapPoints inj (g := k) fun a b => by
    obtain ⟨r, one⟩ := Projective.exists_dual_eq_one F (one_ne_zero' K)
    have : k.1 a b ⊗ₜ[F] (1 : K) = 1 ⊗ₜ k.1 a b := congr($(same Algebra.TensorProduct.includeLeft (Algebra.TensorProduct.includeRight (R := F) (A := K))).1 a b)
    exact ⟨r (k.1 a b), by simpa [one, Algebra.smul_def] using congr(TensorProduct.lid F K (LinearMap.rTensor K r $this))⟩
  exact ⟨W⁻¹ * k, (SemiconjBy.conj_mk W γ).inv_symm_left.mul_left (e.of_map (mapPoints_injective inj))⟩

theorem IsSplit.exists_field [NumberField F] [Algebra F K] {θ : F →+* F} {Θ : K →+* K} (comm : ∀ x, Θ (algebraMap F K x) = algebraMap F K (θ x)) (order : ∀ x, Θ^[l] x = x)
    {γ} (h : IsSplit G Θ (G.mapPoints (algebraMap F K) γ)) : ∃ (Ω : Type) (_ : Field Ω) (_ : NumberField Ω) (_ : Algebra F Ω) (_ : IsGalois F Ω) (θ' : Ω →+* Ω),
    finrank F Ω ∣ (Fintype.card n)! ∧ θ'.comp (algebraMap F Ω) = (algebraMap F Ω).comp θ ∧ θ' ^ l = 1 ∧ (∀ τ : Gal(Ω/F), Commute θ' τ) ∧
      IsSplit G θ' (G.mapPoints (algebraMap F Ω) γ) := by
  classical
  obtain ⟨z, sep, fix, k, e⟩ := h
  let P := γ.1.1.charpoly
  have eq : P.map (algebraMap F K) = ∏ a, (.X - .C (char (G.wt a) z).1) := by
    rw [← charpoly_map, ← charpoly_diagonal, show γ.1.1.map (algebraMap F K) = k.1.1 * (G.torus z).1 * k.1⁻¹.1 from congr($(eq_mul_inv_of_mul_eq e.eq.symm).1.1),
      charpoly_mul_comm, Units.inv_mul_cancel_left, coe_torus]
  have roots (x) : x ∈ P.rootSet K ↔ ∃ a, x = char (G.wt a) z := by
    simp [(show P.Monic from charpoly_monic _).mem_rootSet, ← Polynomial.eval_map_algebraMap, eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have fixed (x) (m : x ∈ P.rootSet K) : Θ x = x := by obtain ⟨a, rfl⟩ := (roots x).1 m; simp [char, fix]
  obtain ⟨Ω, _, sub, stable⟩ : ∃ Ω : IntermediateField F K, P.IsSplittingField F Ω ∧ P.rootSet K ⊆ Ω ∧ Ω.toSubfield ≤ Ω.toSubfield.comap Θ :=
    ⟨_, IntermediateField.adjoin_rootSet_isSplittingField (eq ▸ .prod fun _ _ => .X_sub_C _), IntermediateField.subset_adjoin _ _,
      IntermediateField.adjoin_le_subfield _ _ (fun _ ⟨x, e⟩ => Subfield.mem_comap.2 (Subfield.subset_closure (.inl ⟨_, e ▸ (comm x).symm⟩)))
        fun x m => Subfield.mem_comap.2 (Subfield.subset_closure (.inr ((fixed x m).symm ▸ m)))⟩
  have := Polynomial.IsSplittingField.finiteDimensional Ω P
  have : IsGalois F Ω := { to_normal := .of_isSplittingField P }
  let θ' : Ω →+* Ω := Θ.restrict _ _ stable
  have ext {f g : Ω →+* Ω} (p : ∀ x, f (algebraMap F Ω x) = g (algebraMap F Ω x)) (q : ∀ x : P.rootSet Ω, f x = g x) : f = g :=
    RingHom.eq_of_eqOn_set_dense ((Algebra.adjoin_eq_ring_closure _).symm.trans congr($(Polynomial.IsSplittingField.adjoin_rootSet Ω P).toSubring))
      (.union (Set.forall_mem_range.2 p) fun x m => q ⟨x, m⟩)
  have comm' (x) : θ' (algebraMap F Ω x) = algebraMap F Ω (θ x) := Subtype.ext (comm x)
  have fixed' (x : P.rootSet Ω) : θ' x = x := Subtype.ext (fixed _ (Polynomial.rootSet_mapsTo Ω.val x.2))
  choose y hy using fun i => char_single z i ▸ G.char_mem (Units.map (algebraMap Ω K : Ω →* K)).range
    (fun a => ⟨.mk0 ⟨_, sub ((roots _).2 ⟨a, rfl⟩)⟩ fun e => Units.ne_zero _ congr($(e).1), Units.ext rfl⟩) (Pi.single i 1)
  obtain rfl := funext hy
  have sep' : Separates G y y := fun a b ne => .of_map (algebraMap Ω K) _ (by simpa [← map_char] using sep a b ne)
  refine ⟨Ω, inferInstance, .of_module_finite F Ω, inferInstance, this, θ', ?_, RingHom.ext comm',
    RingHom.ext fun x => Subtype.ext ((Function.Semiconj.iterate_right (f := Subtype.val) (ga := θ') (fun _ => rfl) l x).trans (order _)),
    fun τ => ext (by simp [comm']) fun x => (fixed' (τ • x)).trans congr(τ $(fixed' x)).symm, y, sep', fun i => Subtype.ext (fix i),
    sep'.descend (k := k) (by rwa [map_toral])⟩
  rw [← IsGalois.card_aut_eq_finrank]
  refine (Subgroup.card_dvd_of_injective (MulAction.toPermHom Gal(Ω/F) (P.rootSet Ω)) fun σ τ e =>
    AlgEquiv.ext (RingHom.congr_fun (ext (f := σ) (g := τ) (by simp) fun x => congr(($e x).1)))).trans ?_
  rw [Nat.card_perm]
  exact Nat.factorial_dvd_factorial ((P.ncard_rootSet_le Ω).trans_eq (charpoly_natDegree_eq_dim _))

end ArthurParameters.Change.Norms
