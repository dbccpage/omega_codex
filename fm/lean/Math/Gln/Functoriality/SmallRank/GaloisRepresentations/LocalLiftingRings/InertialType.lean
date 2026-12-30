import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Steinberg

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting GaloisComparison IsLocalRing Polynomial

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {H : Subgroup G} {ρb : Rep n (kl l)}
  {Z : Set (Rep n (Ol l))}

noncomputable def ev (σ : Rep n (Ol l)) : RegularFunctionAlgebra H ρb →+* Ql l :=
  (Pi.evalRingHom (fun _ => Ql l) σ).comp (RegularFunctionAlgebra H ρb).val.toRingHom
@[simp] lemma ev_alg (σ : Rep n (Ol l)) (c : Ql l) : ev σ (algebraMap _ (RegularFunctionAlgebra H ρb) c) = c := rfl
lemma Irred.or (h : Irred H ρb Z) (f g : RegularFunctionAlgebra H ρb) (e : ∀ σ ∈ Z, ev σ f * ev σ g = 0) :
    (∀ σ ∈ Z, ev σ f = 0) ∨ ∀ σ ∈ Z, ev σ g = 0 := h _ _ f.2 g.2 e
noncomputable def mat (ρb : Rep n (kl l)) {g : G} (hg : g ∈ H) : Matrix (Fin n) (Fin n) (RegularFunctionAlgebra H ρb) :=
  fun i j => ⟨_, Reg.entry hg i j⟩
lemma mat_ev {g : G} (hg : g ∈ H) (σ) :
    (ev σ).mapMatrix (mat ρb hg) = (gen σ g).val := rfl
lemma Irred.zero (h : Irred H ρb Z) {σ₀} (h0 : σ₀ ∈ Z) (f g : RegularFunctionAlgebra H ρb)
    (e : ∀ σ ∈ Z, ev σ f * ev σ g = 0) (f0 : ev σ₀ f ≠ 0) : ∀ σ ∈ Z, ev σ g = 0 :=
  (h _ _ f.2 g.2 e).resolve_left fun z => f0 (z _ h0)
lemma Irred.const (h : Irred H ρb Z) (f : RegularFunctionAlgebra H ρb) {V : Set (Ql l)} (hV : V.Finite)
    (e : ∀ σ ∈ Z, ev σ f ∈ V) : ∀ σ ∈ Z, ∀ σ' ∈ Z, ev σ f = ev σ' f := by
  classical
  intro σ₀ h0
  have : ∀ W : Finset (Ql l), (∀ σ ∈ Z, ∏ v ∈ W, (ev σ f - v) = 0) → ∃ v, ∀ σ ∈ Z, ev σ f = v :=
    fun W => by
      induction W using Finset.induction_on with
      | empty => intro z; simpa using z _ h0
      | insert v W hv ih =>
        intro z
        rcases h.or (f - algebraMap (Ql l) _ v) (∏ v ∈ W, (f - algebraMap (Ql l) _ v)) (fun σ x => by
          have := z σ x
          rw [Finset.prod_insert hv] at this
          simpa using this) with t | t
        · exact ⟨v, fun σ x => by simpa [sub_eq_zero] using t σ x⟩
        · exact ih fun σ x => by simpa using t σ x
  obtain ⟨v, hv⟩ := this hV.toFinset fun σ x =>
    Finset.prod_eq_zero (hV.mem_toFinset.2 (e σ x)) (sub_self _)
  exact fun σ x => (hv _ h0).trans (hv _ x).symm

lemma conj_mul_pow_inv_mem_inertia {k : Fld} {P : Ideal Zb} {g τ : G} (hg : g ∈ loc k P) (hτ : τ ∈ Ine P ⊓ Gal k) (a : ℕ) :
    g * τ * g⁻¹ * (τ ^ a)⁻¹ ∈ Ine P ⊓ Gal k := by
  refine mul_mem ⟨mem_Ine.2 fun x => ?_, (Gal k).mul_mem (mul_mem hg.2 hτ.2) ((Gal k).inv_mem hg.2)⟩
    (inv_mem (pow_mem hτ a))
  have := (smul_mem_iff_of_Dec hg.1 _).2 (mem_Ine.1 hτ.1 (g⁻¹ • x))
  simpa [smul_sub, mul_smul] using this
lemma mem_loc_of_mem_inertia_inf_gal {k : Fld} {P : Ideal Zb} {τ : G} (hτ : τ ∈ Ine P ⊓ Gal k) : τ ∈ loc k P :=
  ⟨Ine_le_Dec P hτ.1, hτ.2⟩
lemma frob_loc {k : Fld} {P : Ideal Zb} (fd : FiniteDimensional ℚ k) (hP : P.IsMaximal) {φ : G}
    (h : IsFrob k P φ) : φ ∈ loc k P := have := nf k; ⟨frob_Dec h, h.1⟩

def Kop {A : Type} [CommRing A] (Φ Y : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) A :=
  Matrix.kroneckerMap (· * ·) Φ (1 : Matrix _ _ A) - Matrix.kroneckerMap (· * ·) (1 : Matrix _ _ A) Yᵀ
lemma Kop_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (Φ Y : Matrix (Fin n) (Fin n) A) :
    f.mapMatrix (Kop Φ Y) = Kop (f.mapMatrix Φ) (f.mapMatrix Y) := by
  ext i j; simp [Kop, Matrix.one_apply, apply_ite f]
lemma Kop_vec {A : Type} [CommRing A] (Φ Y X : Matrix (Fin n) (Fin n) A) :
    Kop Φ Y *ᵥ (fun p => X p.1 p.2) = fun p => (Φ * X - X * Y) p.1 p.2 := by
  funext p
  simp [Kop, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, Matrix.one_apply,
    Matrix.mul_apply, mul_comm, mul_sub]

theorem triv (tm : T.Tm) : T.Triv := by
  intro l n _ k P ρ ρ' fd hP hl h1 ⟨Z, z1, _, z3, z4, z5⟩ τ hτ
  have := nf k
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have φ1 := frob_loc fd hP hφ
  have rel := fun σ (x : σ ∈ Z) => tame_rel (b := 0) tm hP hl (z1 x).1 φ1 hφ.2 hτ (by
    have m := mem_loc_of_mem_inertia_inf_gal (conj_mul_pow_inv_mem_inertia φ1 hτ (qq k P))
    rw [pow_zero, pow_one]
    exact ((z1 x).2 _ m).trans (((z1 z5).2 _ m).symm.trans (by rw [red, h1 _ m, map_one])))
  let Y := fun σ : Rep n (Ol l) => (∑ i ∈ Finset.range (qq k P), (gen σ τ).val ^ i) * (gen σ φ).val
  have kd : ∀ σ, ev σ (Kop (mat (red ρ) φ1) ((∑ i ∈ Finset.range (qq k P),
      mat _ (mem_loc_of_mem_inertia_inf_gal hτ) ^ i) * mat _ φ1)).det = (Kop (gen σ φ).val (Y σ)).det := fun σ => by
    rw [RingHom.map_det, Kop_map, map_mul, map_sum]
    simp only [map_pow, mat_ev, Y]
  have e1 : ∀ σ i j, ev σ ((mat (red ρ) (mem_loc_of_mem_inertia_inf_gal hτ) - 1) i j) = ((gen σ τ).val - 1) i j :=
    fun σ i j => by
      rw [← mat_ev (ρb := red ρ) (mem_loc_of_mem_inertia_inf_gal hτ), ← map_one (ev σ).mapMatrix, ← map_sub]; rfl
  refine Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_))
  refine (e1 ρ i j).symm.trans (z3.zero z5 _ _ (fun σ x => ?_) ((kd ρ').trans_ne ?_) ρ z4)
  · rw [kd, e1]
    by_contra c
    have z : Kop (gen σ φ).val (Y σ) *ᵥ (fun p => ((gen σ τ).val - 1) p.1 p.2) = 0 := by
      rw [Kop_vec, ← mul_assoc, mul_geom_sum, mul_sub, rel σ x, sub_mul]
      funext p; simp [qq]
    exact right_ne_zero_of_mul c
      (congrFun (Matrix.eq_zero_of_mulVec_eq_zero (left_ne_zero_of_mul c) z) (i, j))
  · have : Kop (gen ρ' φ).val (Y ρ') = (1 - qq k P : Ql l) • 1 := by
      simp only [Y, gen, h1 _ φ1, h1 _ (mem_loc_of_mem_inertia_inf_gal hτ), map_one, Units.val_one, one_pow, mul_one,
        Finset.sum_const, Finset.card_range, Kop, ← Nat.cast_smul_eq_nsmul (Ql l), Matrix.transpose_smul,
        Matrix.transpose_one, sub_smul, one_smul]
      congr 1
      · exact Matrix.one_kronecker_one
      · exact (Matrix.kronecker_smul _ _ _).trans (congrArg _ Matrix.one_kronecker_one)
    rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
    refine pow_ne_zero _ (sub_ne_zero.2 ?_)
    have := ST.two_le_residueCard_of_isMaximal fd hP
    exact_mod_cast (by omega)

lemma root_fin {K : Type} [Field K] [IsAlgClosed K] {q : ℕ} (hq : 2 ≤ q) (e : ℕ) (he : 0 < e) :
    ∃ W : Finset K, ∀ (M Φ : GL (Fin n) K), Φ.val * (M ^ e).val = (M ^ e).val ^ q * Φ.val →
      ∀ β, M.val.charpoly.IsRoot β → β ∈ W := by
  classical
  refine ⟨(Finset.range (n + 1) ×ˢ Finset.range (n + 1)).biUnion fun p =>
    (X ^ (e * q ^ p.1) - X ^ (e * q ^ p.2) : K[X]).roots.toFinset, fun M Φ h β hβ => ?_⟩
  have s1 : ∀ (A : Matrix (Fin n) (Fin n) K) (c : ℕ) α, A.charpoly.IsRoot α →
      (A ^ c).charpoly.IsRoot (α ^ c) := fun A c α x =>
    Matrix.mem_spectrum_iff_isRoot_charpoly.1
      (spectrum.pow_mem_pow A c (Matrix.mem_spectrum_iff_isRoot_charpoly.2 x))
  have s2 : ((M ^ e).val ^ q).charpoly = (M ^ e).val.charpoly := by
    rw [← charpoly_conj Φ (M ^ e).val, h, mul_assoc, Units.mul_inv, mul_one]
  have s3 : ∀ i : ℕ, (M ^ e).val.charpoly.IsRoot (β ^ (e * q ^ i)) := fun i => by
    induction i with
    | zero => simpa using s1 _ e β hβ
    | succ i ih => rw [pow_succ, ← mul_assoc, pow_mul, ← s2]; exact s1 _ q _ ih
  obtain ⟨i, hi, j, hj, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 1)) (t := (M ^ e).val.charpoly.roots.toFinset)
    (f := fun i => β ^ (e * q ^ i)) (by
      have := (Multiset.toFinset_card_le _).trans (card_roots' (M ^ e).val.charpoly)
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
      simp; omega)
    fun i _ => by simpa using ⟨(Matrix.charpoly_monic _).ne_zero, s3 i⟩
  refine Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, ?_⟩
  simp only [Multiset.mem_toFinset, mem_roots', IsRoot.def, eval_sub, eval_pow, eval_X]
  refine ⟨fun z => ne ?_, sub_eq_zero.2 eq⟩
  have := congrArg natDegree (sub_eq_zero.1 z)
  simp only [natDegree_X_pow] at this
  exact Nat.pow_right_injective hq (Nat.eq_of_mul_eq_mul_left he this)

lemma charpoly_inertia_eq_on_irreducible (tm : T.Tm) {k : Fld} {P : Ideal Zb} {ρ : Rep n (Ol l)} (fd : FiniteDimensional ℚ k)
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (r : IsRep (loc k P) ρ)
    (z1 : Z ⊆ Lifts (loc k P) (red ρ)) (z3 : Irred (loc k P) (red ρ) Z) {τ : G}
    (hτ : τ ∈ Ine P ⊓ Gal k) : ∀ σ ∈ Z, ∀ σ' ∈ Z, (gen σ τ).val.charpoly = (gen σ' τ).val.charpoly := by
  classical
  obtain ⟨N, f, hN⟩ := loc_ker r
  have f' := fd_sup fd f
  have := nf (k ⊔ N)
  obtain ⟨φ, hφ⟩ := exists_frob (k ⊔ N) P
  have φ1 := frob_loc f' hP hφ
  have : Finite (G ⧸ Gal (k ⊔ N)) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal _)
  have : (Gal (k ⊔ N)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨e, e0, -, he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := Gal (k ⊔ N))) τ
  have m : loc (k ⊔ N) P ≤ loc k P := loc_mono le_sup_left
  have t : τ ^ e ∈ Ine P ⊓ Gal (k ⊔ N) := ⟨pow_mem hτ.1 e, he⟩
  obtain ⟨W, hW⟩ := root_fin (n := n) (K := Ql l) (ST.two_le_residueCard_of_isMaximal f' hP) e e0
  intro σ x σ' x'
  ext i
  have cv : ∀ σ, ev σ ((mat (red ρ) (mem_loc_of_mem_inertia_inf_gal hτ)).charpoly.coeff i) = (gen σ τ).val.charpoly.coeff i :=
    fun σ => by
      rw [← mat_ev (ρb := red ρ) (mem_loc_of_mem_inertia_inf_gal hτ), RingHom.mapMatrix_apply, Matrix.charpoly_map, coeff_map]
  rw [← cv, ← cv]
  refine z3.const _ ((Set.finite_Iic (n • W.val)).image
    fun s : Multiset (Ql l) => (s.map fun a => X - C a).prod.coeff i) (fun σ x => ?_) σ x σ' x'
  have rel := tame_rel (b := 0) tm hP hl ((z1 x).1.mono m) φ1 hφ.2 t (by
    have c := mem_loc_of_mem_inertia_inf_gal (conj_mul_pow_inv_mem_inertia φ1 t (qq (k ⊔ N) P))
    rw [pow_zero, pow_one]
    exact ((z1 x).2 _ (m c)).trans (hN _ (m c) (Gal_sup_le_right c.2)))
  rw [(z1 x).1.1.gen.pow (mem_loc_of_mem_inertia_inf_gal hτ)] at rel
  have sp := IsAlgClosed.splits (gen σ τ).val.charpoly
  refine ⟨(gen σ τ).val.charpoly.roots, Multiset.le_iff_count.2 fun a => ?_, ?_⟩
  · by_cases ha : a ∈ (gen σ τ).val.charpoly.roots
    · have := hW _ _ rel a (isRoot_of_mem_roots ha)
      rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem W.nodup this, mul_one]
      simpa using (Multiset.count_le_card a _).trans (card_roots' (gen σ τ).val.charpoly)
    · simp [Multiset.count_eq_zero.2 ha]
  · rw [cv]
    exact congrArg (coeff · i) (sp.eq_prod_roots_of_monic (Matrix.charpoly_monic _)).symm

theorem st (tm : T.Tm) : T.LocalLiftingAuxiliaryStatement := by
  intro l n _ k P R ρ φ fd hP hl hφ ⟨Z, z1, _, z3, z4, z5⟩ h1 ⟨τ, hτ, h2⟩
  have cp : ∀ τ ∈ Ine P ⊓ Gal k, ∀ σ ∈ Z, (gen σ τ).val.charpoly = (X - 1) ^ n := fun τ t σ x =>
    (charpoly_inertia_eq_on_irreducible tm fd hP hl (z1 z4).1 z1 z3 t σ x ρ z5).trans (charpoly_unip (h1 τ t))
  refine ⟨fun τ t => cp τ t R z4, ?_⟩
  have φ1 := frob_loc fd hP hφ
  have n0 : Nonempty (Fin n) := by
    by_contra c
    rw [not_nonempty_iff] at c
    exact h2 (Subsingleton.elim _ _)
  have rel := fun σ (x : σ ∈ Z) => tame_rel (b := n) tm hP hl (z1 x).1 φ1 hφ.2 hτ (by
    have m := conj_mul_pow_inv_mem_inertia φ1 hτ (qq k P)
    have c : (σ (φ * τ * φ⁻¹ * (τ ^ qq k P)⁻¹)).val.charpoly = (X - 1) ^ n :=
      map_injective (algebraMap (Ol l) (Ql l)) Subtype.val_injective (by
        rw [← Matrix.charpoly_map]; exact (cp _ m σ x).trans (by simp))
    have c' := Matrix.aeval_self_charpoly (red σ (φ * τ * φ⁻¹ * (τ ^ qq k P)⁻¹)).val
    rw [red, Matrix.GeneralLinearGroup.val_map_apply, Matrix.charpoly_map, c] at c'
    simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one, map_pow, map_sub,
      aeval_X, map_one] at c'
    have : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (residue (Ol l))]; exact res_zero (by simpa using norm_natCast_lt_one_and_ne_zero.1))
    refine Units.ext (sub_eq_zero.1 ?_)
    have := sub_pow_char_pow_of_commute l n (Commute.one_right
      (red σ (φ * τ * φ⁻¹ * (τ ^ qq k P)⁻¹)).val)
    rw [one_pow] at this
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact this.symm.trans (pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le c'))
  obtain ⟨i, j, hij⟩ : ∃ i j, (((gen ρ τ).val - 1) ^ (n - 1)) i j ≠ 0 := by
    by_contra c
    push Not at c
    exact h2 (Matrix.ext c)
  let s : Ql l := ∑ i : Fin n, (qq k P : Ql l) ^ (i : ℕ)
  have q2 := ST.two_le_residueCard_of_isMaximal fd hP
  have s0 : s ≠ 0 := by
    have : (∑ i : Fin n, qq k P ^ (i : ℕ)) ≠ 0 :=
      (Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty).ne'
    simp only [s]
    exact_mod_cast this
  let Ψ := mat (red R) (inv_mem φ1)
  have e1 : ∀ σ, ev σ (((mat (red R) (mem_loc_of_mem_inertia_inf_gal hτ) - 1) ^ (n - 1)) i j) =
      (((gen σ τ).val - 1) ^ (n - 1)) i j := fun σ => by
    rw [← mat_ev (ρb := red R) (mem_loc_of_mem_inertia_inf_gal hτ), ← map_one (ev σ : RegularFunctionAlgebra _ (red R) →+* Ql l).mapMatrix, ← map_sub,
      ← map_pow]; rfl
  have e2 : ∀ σ c, ev σ ((Ψ.charpoly - ∏ i : Fin n, (X - C (Ψ.trace *
      algebraMap (Ql l) _ (s⁻¹ * (qq k P : Ql l) ^ (i : ℕ))))).coeff c) = ((gen σ φ⁻¹).val.charpoly -
      ∏ i : Fin n, (X - C ((gen σ φ⁻¹).val.trace * s⁻¹ * (qq k P : Ql l) ^ (i : ℕ)))).coeff c :=
    fun σ c => by
      rw [← mat_ev (ρb := red R) (inv_mem φ1), RingHom.mapMatrix_apply, Matrix.charpoly_map, ← AddMonoidHom.map_trace]
      refine (coeff_map (ev σ : RegularFunctionAlgebra _ (red R) →+* Ql l) c).symm.trans (congrArg (coeff · c) ?_)
      simp [Polynomial.map_prod, mul_assoc, Ψ]
  have key : (gen R φ⁻¹).val.charpoly =
      ∏ i : Fin n, (X - C ((gen R φ⁻¹).val.trace * s⁻¹ * (qq k P : Ql l) ^ (i : ℕ))) := by
    refine sub_eq_zero.1 (Polynomial.ext fun c => ?_)
    rw [← e2, coeff_zero]
    refine z3.zero z5 _ _ (fun σ x => ?_) ((e1 ρ).trans_ne hij) R z4
    rw [e1, e2, mul_eq_zero, or_iff_not_imp_left]
    intro ne
    have nil := Matrix.aeval_self_charpoly (gen σ τ).val
    rw [cp τ hτ σ x] at nil
    obtain ⟨a, ha⟩ := st_charpoly q2 (gen σ φ) ⟨n, by simpa using nil⟩
      (fun z => ne (by rw [z]; rfl)) (rel σ x)
    rw [← (z1 x).1.1.gen.inv φ1] at ha
    have tr : (gen σ φ⁻¹).val.trace = a * s := by
      rw [Matrix.trace_eq_neg_charpoly_nextCoeff, ha, prod_X_sub_C_nextCoeff, neg_neg, Finset.mul_sum]
    rw [tr, mul_inv_cancel_right₀ s0, ha, sub_self, coeff_zero]
  refine ⟨_, fun z => ?_, key⟩
  have : (gen R φ⁻¹).val.charpoly.IsRoot 0 := by
    rw [key, z]; simpa [eval_prod] using (Fin.pos_iff_nonempty.2 n0).ne'
  obtain ⟨v, v0, hv⟩ := eig_of_root this
  exact v0 (by
    have := congrArg ((gen R φ⁻¹)⁻¹.val *ᵥ ·) hv
    simpa [Matrix.mulVec_mulVec] using this)

end LocalLiftingRing
