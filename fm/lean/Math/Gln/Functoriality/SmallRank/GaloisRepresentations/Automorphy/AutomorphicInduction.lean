import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.InducedRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CyclicCharacter
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m n l : ℕ} [Fact l.Prime]
theorem ForAlmostAllPrimes₂.smul {p : Ideal Zb → Prop} (h : ForAlmostAllPrimes₂ p) (g : G) : ForAlmostAllPrimes₂ fun P => p (g • P) :=
  h.imp fun _ h P hP o => h _ (max_smul g hP) fun q hq hp m => o q hq hp
    (Same.nat (k := ⊥) ⟨g⁻¹, Gal_bot _, (inv_smul_smul g P).symm⟩ m)
theorem ForAlmostAllPrimes₂.all {I : Type} (s : Finset I) {p : I → Ideal Zb → Prop} (h : ∀ i, ForAlmostAllPrimes₂ (p i)) :
    ForAlmostAllPrimes₂ fun P => ∀ i ∈ s, p i P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun _ _ _ => by simp⟩
  | insert a s _ ih => exact ((h a).and ih).mono fun _ _ h => by simpa using h
def Rot (m : ℕ) (T : Multiset ℂ) : Prop := ∀ ζ : ℂ, ζ ^ m = 1 → T.map (· * ζ) = T
theorem rot_of (hm : m.Prime) {T : Multiset ℂ} {z : ℂ} (h1 : z ^ m = 1) (h2 : z ≠ 1) (h : T.map (· * z) = T) :
    Rot m T := fun ζ hζ => by
  have : NeZero m := ⟨hm.ne_zero⟩
  have : Fact m.Prime := ⟨hm⟩
  have p := IsPrimitiveRoot.orderOf z
  rw [orderOf_eq_prime h1 h2] at p
  obtain ⟨i, -, rfl⟩ := p.eq_pow_of_pow_eq_one hζ
  clear hζ
  induction i with
  | zero => simp
  | succ i ih => conv_rhs => rw [← h, ← ih, Multiset.map_map]
                 simp [pow_succ, mul_assoc]
theorem rot_uniq (hm : 0 < m) {T T' : Multiset ℂ} (r : Rot m T) (r' : Rot m T') (h0 : 0 ∉ T) (h0' : 0 ∉ T')
    (e : T.map (· ^ m) = T'.map (· ^ m)) : T = T' := by
  have key : ∀ T : Multiset ℂ, Rot m T → ∀ a, a ≠ 0 → (T.map (· ^ m)).count (a ^ m) = m * T.count a :=
    fun T r a ha => by
    have c := (Complex.isPrimitiveRoot_exp m hm.ne').card_nthRootsFinset
    have f : T.filter (fun b => a ^ m = b ^ m) =
        ∑ ζ ∈ Polynomial.nthRootsFinset m (1 : ℂ), T.filter (· = a * ζ) := by
      ext b
      rw [Multiset.count_sum', Multiset.count_filter]
      simp only [Multiset.count_filter]
      have e : ∀ ζ, b = a * ζ ↔ b / a = ζ := fun ζ => by rw [div_eq_iff ha, mul_comm]
      simp only [e, Finset.sum_ite_eq, Polynomial.mem_nthRootsFinset hm, div_pow, div_eq_one_iff_eq (pow_ne_zero m ha),
        eq_comm (a := a ^ m)]
    rw [Multiset.count_map, f, Multiset.card_sum, Finset.sum_congr rfl (g := fun _ => T.count a) fun ζ hζ => ?_,
      Finset.sum_const, c, smul_eq_mul]
    have hz := (Polynomial.mem_nthRootsFinset hm 1).1 hζ
    have z0 : ζ ≠ 0 := by rintro rfl; simp [hm.ne'] at hz
    rw [← Multiset.count_map_eq_count' (· * ζ) T (mul_left_injective₀ z0) a, r ζ hz, Multiset.count_eq_card_filter_eq]
    simp only [eq_comm]
  ext a
  by_cases ha : a = 0
  · rw [ha, Multiset.count_eq_zero.2 h0, Multiset.count_eq_zero.2 h0']
  · exact Nat.eq_of_mul_eq_mul_left hm (by rw [← key T r a ha, ← key T' r' a ha, e])
def Stab (m : ℕ) (L M : Fld) (t : Ideal Zb → Multiset ℂ) : Prop :=
  ForAlmostAllPrimes₂ fun P => ∀ φ, IsFrob L P φ → φ ∉ Gal M → Rot m (t P)
theorem frob_inv (W : WeilDeligneTheory.T.Weil) (X : Pt) : IsFrob X.k X.P (Phi X.k X.P)⁻¹ :=
  ((W.ker X _ (inv_mem (W.phi X).1)).2).1 (by
    have := W.mul X _ (W.phi X).1 _ (inv_mem (W.phi X).1)
    rw [mul_inv_cancel, ((W.ker X 1 (one_mem _)).1).2 (one_mem _), (W.phi X).2.1] at this
    omega)
theorem deg_pow (W : WeilDeligneTheory.T.Weil) (X : Pt) {g} (hg : g ∈ X.W) (j : ℕ) : deg X.k X.P (g ^ j) = j * deg X.k X.P g := by
  induction j with
  | zero => simpa using ((W.ker X 1 (one_mem _)).1).2 (one_mem _)
  | succ j ih => rw [pow_succ, W.mul X _ (pow_mem hg j) _ hg, ih]; push_cast; ring
theorem stab_uniq (W : WeilDeligneTheory.T.Weil) (hm : m.Prime) {L M : Fld} (fL : FiniteDimensional ℚ L)
    (fM : FiniteDimensional ℚ M) (le : L ≤ M) (hp : ∀ g ∈ Gal L, g ^ m ∈ Gal M) {t t'} (s : Stab m L M t)
    (s' : Stab m L M t') (h0 : ForAlmostAllPrimes₂ fun P => 0 ∉ t P ∧ 0 ∉ t' P)
    (e : ForAlmostAllPrimes₂ fun P => (t P).map (· ^ relativeResidueDegree₂ L M P) = (t' P).map (· ^ relativeResidueDegree₂ L M P)) : ForAlmostAllPrimes₂ fun P => t P = t' P := by
  refine (((s.and s').and h0).and e).mono fun P hP h => ?_
  let X := ptP L fL P hP
  let Y := ptP M fM P hP
  have fr := frob_inv W X
  have m1 : (Phi X.k X.P)⁻¹ ∈ X.W := inv_mem (W.phi X).1
  have d1 := ((W.ker X _ m1).2).2 fr
  obtain ⟨e1, f, -, e2, e3, -⟩ := W.sub X Y ⟨le, rfl⟩
  have hf : relativeResidueDegree₂ L M P = f := by
    rw [relativeResidueDegree₂, show GaloisComparison.qq M P = GaloisComparison.qq L P ^ f from e2, Nat.log_pow (show 1 < GaloisComparison.qq L P from (W.phi X).2.2.1)]
  have dv : ∀ j : ℕ, (Phi X.k X.P)⁻¹ ^ j ∈ Gal M → f ∣ j := fun j hj => by
    have := e3 ((Phi X.k X.P)⁻¹ ^ j) (e1.ge ⟨pow_mem m1 j, hj⟩)
    rw [deg_pow W X m1, d1, mul_one] at this
    exact Int.natCast_dvd_natCast.1 ⟨_, this⟩
  have e := h.2
  rw [hf] at e
  rcases (Nat.dvd_prime hm).1 (dv m (hp _ fr.1)) with rfl | rfl
  · simpa using e
  · have n : (Phi X.k X.P)⁻¹ ∉ Gal M := fun c => hm.one_lt.ne' (Nat.dvd_one.1 (dv 1 (by simpa using c)))
    exact rot_uniq hm.pos (h.1.1.1 _ fr n) (h.1.1.2 _ fr n) h.1.2.1 h.1.2.2 e
theorem stab_of (hm : m.Prime) {L M : Fld} {χ : Gal L →* ℂˣ} (k : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal M)
    (hp : ∀ g ∈ Gal L, g ^ m ∈ Gal M) {t : Ideal Zb → Multiset ℂ}
    (h : ForAlmostAllPrimes₂ fun P => ∀ φ : Gal L, IsFrob L P φ → t P = (t P).map (· * (χ φ⁻¹ : ℂ))) : Stab m L M t :=
  h.mono fun P _ h φ hφ n => rot_of hm (z := χ (⟨φ, hφ.1⟩ : Gal L)⁻¹) (by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, (k _).2 (hp _ (inv_mem hφ.1)), Units.val_one])
    (fun e => n (inv_mem_iff.1 ((k _).1 (Units.ext e)))) (h ⟨φ, hφ.1⟩ hφ).symm
theorem fr_bd {d : ℕ} {k : Fld} {ι : Ql l ≃+* ℂ} {ρ : Fin d → Rep n (Ql l)} {t : Fin d → Ideal Zb → Multiset ℂ}
    (h : ∀ i, HasFr k ι (ρ i) (t i)) {R : Rep (n * d) (Ql l)} (e : ∀ g ∈ Gal k, (R g).val =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal fun i => (ρ i g).val)) :
    HasFr k ι R fun P => ∑ i, t i P := by
  refine (ForAlmostAllPrimes₂.all Finset.univ h).mono fun P _ h => ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
  · have : (fun i => (ρ i g).val) = 1 := funext fun i => by rw [(h i (by simp)).1 g hg]; rfl
    rw [e g hg.2, this, Matrix.blockDiagonal_one]; simp
  · rw [e _ (inv_mem hφ.1), Matrix.charpoly_reindex, ← Matrix.charpoly_map]
    refine Polynomial.funext fun z => ?_
    have : scalar _ z - (Matrix.blockDiagonal fun i => (ρ i φ⁻¹).val).map ι.toRingHom =
        Matrix.blockDiagonal fun i => scalar _ z - (ρ i φ⁻¹).val.map ι.toRingHom := by
      ext ⟨a, i⟩ ⟨b, j⟩
      by_cases x : i = j <;> simp [Matrix.blockDiagonal_apply, Matrix.diagonal_apply, x]
    rw [Matrix.eval_charpoly, this, Matrix.det_blockDiagonal]
    simp only [← Matrix.eval_charpoly, Matrix.charpoly_map, fun i => (h i (Finset.mem_univ i)).2 φ hφ]
    rw [← Polynomial.eval_prod]
    congr 1
    simp only [polyOf]
    rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m n l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
def emb (k : Fld) (j : Qb →+* ℂ) (g : G) : k →+* ℂ := (j.comp (g : Qb →+* Qb)).comp (algebraMap k Qb)
theorem multiset_map_finset_sum {I α β : Type} (s : Finset I) (T : I → Multiset α) (f : α → β) :
    (∑ i ∈ s, T i).map f = ∑ i ∈ s, (T i).map f := map_sum (Multiset.mapAddMonoidHom f) T s
theorem cyc_pow (c : TensorProductLifting.Cyc m F F' E₀ σ) : ∀ g ∈ Gal (F ⊔ E₀), g ^ m ∈ Gal (F' ⊔ E₀) := fun g hg => by
  obtain ⟨ξ, h1, h2, -⟩ := c.hom
  have a := Gal_sup_le_left hg
  refine mem_Gal_sup.2 ⟨(h2 _ (pow_mem a m)).1 ?_, pow_mem (Gal_sup_le_right hg) m⟩
  rw [h1.pow a, ← ofAdd_toAdd (ξ g), ← ofAdd_nsmul]; simp
theorem cyc_s (hm : 1 < m) (c : TensorProductLifting.Cyc m F F' E₀ σ) (j : Fin m) :
    (σ j)⁻¹ * σ ⟨1, hm⟩ ^ j.val ∈ Gal (F' ⊔ E₀) := by
  obtain ⟨ξ, h1, h2, h3⟩ := c.hom
  have a := fun i => Gal_sup_le_left (c.mem i)
  refine mem_Gal_sup.2 ⟨(h2 _ (mul_mem (inv_mem (a _)) (pow_mem (a _) _))).1 ?_,
    mul_mem (inv_mem (Gal_sup_le_right (c.mem _))) (pow_mem (Gal_sup_le_right (c.mem _)) _)⟩
  rw [h1 _ (inv_mem (a _)) _ (pow_mem (a _) _), h1.inv (a _), h1.pow (a _), h3, h3, ← ofAdd_nsmul]; simp
theorem mem_gal_iff_conj_mem_of_cyclic (c : TensorProductLifting.Cyc m F F' E₀ σ) (hE : ImaginaryQuadratic E₀) {a : G} (ha : a ∈ Gal (F ⊔ E₀)) (g : G) :
    g ∈ Gal (F' ⊔ E₀) ↔ a * g * a⁻¹ ∈ Gal (F' ⊔ E₀) :=
  ⟨fun h => by simpa using c.conjugation₂ hE (inv_mem ha) h, fun h => by simpa [mul_assoc] using c.conjugation₂ hE ha h⟩
theorem frob_conj (S : T.SatRes) {k : Fld} (fd : FiniteDimensional ℚ k) {s : G}
    (hs : ∀ g, g ∈ Gal k ↔ s * g * s⁻¹ ∈ Gal k) {P : Ideal Zb} (hP : P.IsMaximal) {φ} (h : IsFrob k P φ) :
    IsFrob k (s • P) (s * φ * s⁻¹) := by
  have q : GaloisComparison.qq k (s • P) = GaloisComparison.qq k P :=
    (S.2.1 (ptP k fd P hP) (ptP k fd _ (max_smul s hP)) s 0 rfl hs (by simp [Unr])).2
  refine ⟨(hs φ).1 h.1, fun x => ?_⟩
  rw [show Nat.card _ = _ from q, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, smul_smul, mul_assoc, smul_pow', GaloisComparison.qq] using h.2 (s⁻¹ • x)
variable (X : Ctx) (S : T.SatRes)
include X
theorem sat_inv (π : FC n) {g : G} (hg : g ∈ Gal π.k) : ForAlmostAllPrimes₂ fun P => π.sat (g • P) = π.sat P := by
  have := (X.K.satOps n π.k π.fd π.π).2.2.1 g (RingEquiv.refl _) fun a => (hg a).symm
  rw [((X.B.conj _ _ _ n).2 π.π).unique (isConj_cuspConj X.B _ _) (isConj_refl _)] at this
  exact this.mono fun _ _ h => h.symm
theorem sat_pol (hF : TR F) (hE : ImaginaryQuadratic E₀) {π : FC n} (hn : 0 < n) (hk : π.k = F ⊔ E₀) (h : π.IsRegularAlgebraicConjSelfDualCM) {s : G}
    (hs : s ∈ Gal F) (hs' : s ∉ Gal E₀) : ForAlmostAllPrimes₂ fun Q => π.sat (s • Q) =
      (π.sat Q).map fun α => α⁻¹ * (GaloisComparison.qq (F ⊔ E₀) Q : ℂ) ^ ((n : ℤ) - 1) := by
  obtain ⟨_, _, cm, -, -, -, -, hc⟩ := X.K.cmf F E₀ hF hE
  obtain ⟨k, fd, π⟩ := π
  obtain rfl : k = F ⊔ E₀ := hk
  have T := X.K.satOps n _ fd π
  refine (T.1.and (T.2.2.1 s (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv (hc s hs hs'))).mono fun Q _ e => ?_
  rw [← e.2, show π.cj _ = π.dual from h.2.2, e.1, ← Nat.cast_pred hn, zpow_natCast]
include S
theorem residueCard_smul {k : Fld} (fd : FiniteDimensional ℚ k) {s : G} (hs : ∀ g, g ∈ Gal k ↔ s * g * s⁻¹ ∈ Gal k)
    {P : Ideal Zb} (hP : P.IsMaximal) : GaloisComparison.qq k (s • P) = GaloisComparison.qq k P :=
  (S.2.1 (ptP k fd P hP) (ptP k fd _ (max_smul s hP)) s 0 rfl hs (by simp [Unr])).2
theorem automorphicInduction_satake_infinitesimal (hm : m.Prime) (hm2 : Odd m) (hn : Odd n) (hF : TR F) (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc m F F' E₀ σ)
    {π : FC n} (hk : π.k = F' ⊔ E₀) (h : π.IsRegularAlgebraicConjSelfDualCM)
    (reg : ∀ j : Qb →+* ℂ, (∑ i : Fin m, π.π.inf (emb π.k j (σ i))).Nodup) :
    ∃ π' : FC (n * m), π'.k = F ⊔ E₀ ∧ π'.IsRegularAlgebraicConjSelfDualCM ∧ Stab m (F ⊔ E₀) (F' ⊔ E₀) π'.sat ∧
      (ForAlmostAllPrimes₂ fun P => (π'.sat P).map (· ^ relativeResidueDegree₂ (F ⊔ E₀) (F' ⊔ E₀) P) = ∑ i : Fin m,
        (π.sat ((σ i)⁻¹ • P)).map (· * (GaloisComparison.qq (F' ⊔ E₀) P : ℂ) ^ ((n * m - n) / 2))) ∧
      ∀ j : Qb →+* ℂ, π'.π.inf (emb π'.k j 1) = ∑ i : Fin m, π.π.inf (emb π.k j (σ i)) := by
  obtain ⟨fL, _, _, cx, ⟨cc, hcc⟩, -, -, -⟩ := X.K.cmf F E₀ hF hE
  obtain ⟨-, -, -, cx', -⟩ := X.K.cmf F' E₀ c.tr hE
  obtain ⟨k, fM, π⟩ := π
  obtain rfl : k = F' ⊔ E₀ := hk
  have : NumberField ↥(F' ⊔ E₀) := { to_finiteDimensional := fM }
  set s := σ ⟨1, hm.one_lt⟩
  obtain ⟨ξ, x1, x2, x3⟩ := c.hom
  obtain ⟨τ, η, C⟩ := X.cyc (F ⊔ E₀) (F' ⊔ E₀) m ξ s hm c.le (x1.mono Gal_sup_le_left) (fun g hg => by
    rw [x2 g (Gal_sup_le_left hg), mem_Gal_sup, and_iff_left (Gal_sup_le_right hg)]) (c.mem _) (by simp [s, x3])
  have τp : ∀ (i : ℕ) a, ((τ ^ i : _ ≃+* _) a : Qb) = (s ^ i) a := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => intro a; rw [pow_succ, pow_succ, RingAut.mul_apply, ih, C.res]; rfl
  have ee : ∀ (j : Qb →+* ℂ) (i : Fin m), (emb _ j 1).comp (τ ^ i.val : _ ≃+* _).toRingHom = emb (F' ⊔ E₀) j (σ i) :=
    fun j i => RingHom.ext fun a => congrArg j ((τp i a).trans (by
      conv_lhs => rw [← mul_inv_cancel_left (σ i) (s ^ i.val)]
      exact congrArg (σ i) (cyc_s hm.one_lt c i a)))
  have W := X.K.wtOps
  have card : ∀ φ, (π.inf φ).card = n := fun φ => by rw [((W _ n π).1 φ).1, pz, Multiset.card_map, ((W _ n π).1 φ).2.1]
  have ne : π.cj τ ≠ π := fun e => by
    obtain ⟨j⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom⟩
    have e1 := ((W _ n π).1 (emb _ j 1)).2.2.2.2.2 τ
    have e2 := ee j ⟨1, hm.one_lt⟩
    have e3 := ee j ⟨0, hm.pos⟩
    rw [pow_one] at e2
    rw [e, e2, show emb _ j 1 = _ from e3] at e1
    have r := reg j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hm.pos⟩), ← Finset.add_sum_erase _ _
      (a := ⟨1, hm.one_lt⟩) (by simp), ((W _ n π).1 _).1, ((W _ n π).1 (emb _ j s)).1, e1, ← add_assoc] at r
    have := (Multiset.nodup_add.1 (Multiset.nodup_add.1 r).1).2.2
    rw [disjoint_self, ← ((W _ n π).1 _).1] at this
    exact hn.pos.ne' ((card _).symm.trans (by rw [this]; rfl))
  obtain ⟨π', A, tw⟩ := (X.G.ac _ _ m s τ η C hm).2.2 n π hn.pos ne
  have inf : ∀ j : Qb →+* ℂ, π'.inf (emb _ j 1) = ∑ i : Fin m, π.inf (emb _ j (σ i)) := fun j => by
    rw [((W _ _ π').1 _).1, show emb (F ⊔ E₀) j 1 = (emb _ j 1).comp (incl C.le) from rfl, A.2.1,
      Finset.sum_range (fun i => π.parameterAtEmbedding _), pz, ← Multiset.coe_mapAddMonoidHom, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ee, ((W _ n π).1 _).1]; rfl
  obtain ⟨κ, hκ⟩ : ∃ κ, n * m = n + 2 * κ := by
    obtain ⟨a, rfl⟩ := hm2; exact ⟨n * a, by ring⟩
  have hκ' : (n * m - n) / 2 = κ := by omega
  have ra : π'.IsRegularAlgebraic := (W _ _ π').2.2.2.1.2 fun φ => by
    obtain ⟨j, rfl⟩ := exists_ext _ φ
    choose M _ hM using (W _ n π).2.2.2.1.1 h.2.1
    have e : π'.inf (emb _ j 1) = ((∑ i : Fin m, M (emb _ j (σ i))).map fun z : ℤ => z - κ).map
        fun z : ℤ => (z : ℂ) + (((n * m : ℕ) : ℂ) - 1) / 2 := by
      rw [inf, Multiset.map_map, ← Multiset.coe_mapAddMonoidHom, map_sum]
      refine Finset.sum_congr rfl fun i _ => (hM _).trans (Multiset.map_congr rfl fun z _ => ?_)
      simp only [Function.comp, hκ]; push_cast; ring
    exact ⟨_, Multiset.Nodup.of_map _ (e ▸ (inf j).symm ▸ reg j), e⟩
  let ρ : FC (n * m) := ⟨_, fL, π'⟩
  let ρ₁ : FC n := ⟨_, fM, π⟩
  obtain ⟨χ, kχ, aχ⟩ := C.eta
  have st : Stab m (F ⊔ E₀) (F' ⊔ E₀) ρ.sat := stab_of hm kχ (cyc_pow c) (by
    have := (X.K.satOps _ _ fL π').2.2.2.1 χ η _ fM (fun g hg => (kχ g).2 hg) aχ
    rwa [tw] at this)
  have pw : ForAlmostAllPrimes₂ fun P => (ρ.sat P).map (· ^ relativeResidueDegree₂ (F ⊔ E₀) (F' ⊔ E₀) P) = ∑ i : Fin m,
      (ρ₁.sat ((σ i)⁻¹ • P)).map (· * (GaloisComparison.qq (F' ⊔ E₀) P : ℂ) ^ κ) := by
    refine (((X.K.satGal.1 _ ρ).and (ForAlmostAllPrimes₂.all Finset.univ fun i : Fin m =>
      ((X.K.satGal.1 _ ρ₁).smul (s ^ i.val)⁻¹).and ((sat_inv X ρ₁ (inv_mem (cyc_s hm.one_lt c i))).smul (σ i)⁻¹)))).mono
      fun P hP u => ?_
    have hQ : ∀ j : ℕ, ((s ^ j)⁻¹ • P).IsMaximal := fun j => max_smul _ hP
    have e := congrArg sat (A.1 P hP hQ)
    have q0 : (GaloisComparison.qq (F' ⊔ E₀) P : ℂ) ≠ 0 := by
      have := (X.W.weil.phi (ptP _ fM P hP)).2.2.1; exact Nat.cast_ne_zero.2 (by omega : (ptP _ fM P hP).q ≠ 0)
    replace e := (S.1 (ptk _ P hP) (ptk (F' ⊔ E₀) P hP) _ ⟨C.le, rfl⟩
      ((sph_iff X.K ρ P hP).1 (u.1 hP).1)).2.symm.trans e
    rw [Finset.sum_range] at e
    replace e := e.trans (map_sum (Multiset.mapAddMonoidHom _) _ _)
    rw [FC.sat, dif_pos hP, twistedParam_eq_shift X.K, sat_shift' X.W.weil, Multiset.map_map]
    simp only [Function.comp_def, mul_pow]
    generalize hc : (((GaloisComparison.qq (ρ.pt P hP).k (ρ.pt P hP).P : ℕ) : ℂ) ^ (_ : ℂ)) ^ _ = c₀
    refine (Multiset.map_map (· * c₀) (· ^ relativeResidueDegree₂ (F ⊔ E₀) (F' ⊔ E₀) P) _).symm.trans
      ((congrArg (Multiset.map (· * c₀)) e).trans ?_)
    rw [multiset_map_finset_sum, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    have nm := mem_gal_iff_conj_mem_of_cyclic c hE (pow_mem (c.mem ⟨1, hm.one_lt⟩) i)
    have v := S.2.1 (ptk _ _ (hQ i)) (ptk _ P hP) (s ^ i.val) _ (smul_inv_smul _ _).symm nm
      ((sph_iff X.K ρ₁ _ (hQ i)).1 ((u.2 i (by simp)).1 (hQ i)).1)
    have w := (u.2 i (by simp)).2
    rw [smul_smul, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_right] at w
    rw [← w, FC.sat, dif_pos (hQ i), twistedParam_eq_shift X.K, sat_shift' X.W.weil, Multiset.map_map]
    refine (congrArg (Multiset.map _) v.1).trans (Multiset.map_congr rfl fun z _ => ?_)
    have q1 : GaloisComparison.qq (F' ⊔ E₀) ((s ^ i.val)⁻¹ • P) = GaloisComparison.qq (F' ⊔ E₀) P := v.2.symm
    simp only [Function.comp, mul_assoc]
    congr 1
    show (((GaloisComparison.qq (F ⊔ E₀) P : ℕ) : ℂ) ^ _) ^ _ = ((GaloisComparison.qq (F' ⊔ E₀) ((s ^ i.val)⁻¹ • P) : ℕ) : ℂ) ^ _ * _
    rw [q1, ← Complex.cpow_nat_mul, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ q0,
      residueCard_eq_pow_residueDegree₂ X.K X.W.weil fL fM C.le hP, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, hκ]
    congr 1; push_cast; ring
  refine ⟨ρ, rfl, ?_, st, hκ' ▸ pw, inf⟩
  obtain ⟨c1, c2, c3⟩ := cx cc hcc
  have nL := conj_gal X.K hF hE c1
  have nM := conj_gal X.K c.tr hE (cx' cc hcc).1
  refine racsdc_of_sat X.K hF hE (Nat.mul_pos hn.pos hm.pos) rfl ra c1 c2 (stab_uniq X.W.weil hm fL fM c.le
    (cyc_pow c) ?_ ?_ ?_ ?_)
  · exact (st.smul cc).mono fun P hP e φ hφ n => e _ (frob_conj S fL nL hP hφ) fun x => n ((nM φ).2 x)
  · exact st.mono fun P _ e φ hφ n ζ hζ => by
      beta_reduce
      conv_rhs => rw [← e φ hφ n ζ⁻¹ (by simp [hζ])]
      simp [mul_assoc, mul_comm, mul_left_comm]
  · refine ((X.K.satGal.1 _ ρ).and ((X.K.satGal.1 _ ρ).smul cc)).mono fun P hP e =>
      ⟨fun h => (e.2 (max_smul _ hP)).2.2.2 0 h rfl, fun h => ?_⟩
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 h
    have := (X.W.weil.phi (ptP _ fL P hP)).2.2.1
    exact mul_ne_zero (inv_ne_zero ((e.1 hP).2.2.2 a ha)) (zpow_ne_zero _
      (Nat.cast_ne_zero.2 (by omega : (ptP _ fL P hP).q ≠ 0))) h0
  · have mem : ∀ i, (σ i)⁻¹ * cc * σ i ∈ Gal F' ∧ (σ i)⁻¹ * cc * σ i ∉ Gal E₀ := fun i =>
      ⟨TensorProductLifting.Cyc.conj c (c.coset_rep_mem_gal_base i) (cx' cc hcc).1, fun x => c2 (by
        simpa [mul_assoc] using mul_mem (mul_mem (c.coset_rep_mem_gal_imaginaryQuadratic i) x) (inv_mem (c.coset_rep_mem_gal_imaginaryQuadratic i)))⟩
    refine ((pw.and (pw.smul cc)).and (ForAlmostAllPrimes₂.all Finset.univ fun i : Fin m =>
      (sat_pol X c.tr hE (π := ρ₁) hn.pos rfl h (mem i).1 (mem i).2).smul (σ i)⁻¹)).mono fun P hP e => ?_
    have q0 : (GaloisComparison.qq (F' ⊔ E₀) P : ℂ) ≠ 0 := by
      have := (X.W.weil.phi (ptP _ fM P hP)).2.2.1; exact Nat.cast_ne_zero.2 (by omega : (ptP _ fM P hP).q ≠ 0)
    have f : relativeResidueDegree₂ (F ⊔ E₀) (F' ⊔ E₀) (cc • P) = relativeResidueDegree₂ (F ⊔ E₀) (F' ⊔ E₀) P := by
      rw [relativeResidueDegree₂, relativeResidueDegree₂, residueCard_smul X S fL nL hP, residueCard_smul X S fM nM hP]
    have e1 := e.1.2
    rw [f] at e1
    have e2 := congrArg (Multiset.map fun α => α⁻¹ * (GaloisComparison.qq (F' ⊔ E₀) P : ℂ) ^ (((n * m : ℕ) : ℤ) - 1)) e.1.1
    rw [Multiset.map_map, multiset_map_finset_sum] at e2
    rw [e1, Multiset.map_map]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (e2.symm.trans (Multiset.map_congr rfl fun z _ => ?_))
    · have w := e.2 i (by simp)
      rw [smul_smul, mul_inv_cancel_right, ← smul_smul] at w
      rw [w, residueCard_smul X S fM nM hP, residueCard_smul X S fM (mem_gal_iff_conj_mem_of_cyclic c hE (inv_mem (c.mem i))) hP]
      simp only [Multiset.map_map, Function.comp, hκ]
      refine Multiset.map_congr rfl fun z _ => ?_
      rw [mul_inv, mul_assoc, mul_assoc, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ q0, ← zpow_add₀ q0]
      congr 2; push_cast; ring
    · simp only [Function.comp, mul_pow, inv_pow, residueCard_eq_pow_residueDegree₂ X.K X.W.weil fL fM C.le hP, Nat.cast_pow]
      rw [← zpow_natCast (_ ^ _), ← _root_.zpow_mul, ← zpow_natCast (GaloisComparison.qq _ _ : ℂ), ← _root_.zpow_mul, mul_comm (relativeResidueDegree₂ _ _ _ : ℤ)]
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m n l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
theorem frob_phi (W : WeilDeligneTheory.T.Weil) {k : Fld} (fd : FiniteDimensional ℚ k) {P} (hP : P.IsMaximal) {φ : G}
    (hφ : IsFrob k P φ) : Phi k P ∈ Gal k ∧ φ * Phi k P ∈ LocalInertiaGroup k P := by
  let X := ptP k fd P hP
  have p := W.phi X
  have m1 : φ ∈ X.W := Subgroup.subset_closure hφ
  exact ⟨((W.le X).2 p.1).2, ((W.ker X _ (mul_mem m1 p.1)).1).1 (by
    rw [W.mul X _ m1 _ p.1, ((W.ker X φ m1).2).2 hφ, p.2.1]; rfl)⟩
theorem exists_fr (W : WeilDeligneTheory.T.Weil) {k : Fld} (fd : FiniteDimensional ℚ k) (ι : Ql l ≃+* ℂ) {R : Rep n (Ql l)}
    (h : IsHom (Gal k) R) (u : ForAlmostAllPrimes₂ fun P => Unram k P R) : ∃ t, HasFr k ι R t ∧ ∀ P, 0 ∉ t P := by
  refine ⟨fun P => ((R (Phi k P)).val.map ι.toRingHom).charpoly.roots, u.mono fun P hP u => ⟨u, fun φ hφ => ?_⟩,
    fun P h0 => ?_⟩
  · let X := ptP k fd P hP
    have p := W.phi X
    have m1 : φ ∈ X.W := Subgroup.subset_closure hφ
    have := u _ (((W.ker X _ (mul_mem m1 p.1)).1).1 (by rw [W.mul X _ m1 _ p.1, ((W.ker X φ m1).2).2 hφ, p.2.1]; rfl))
    rw [h _ hφ.1 _ ((W.le X).2 p.1).2] at this
    rw [h.inv hφ.1, inv_eq_of_mul_eq_one_right this, ← Matrix.charpoly_map]
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
      IsAlgClosed.card_roots_eq_natDegree).symm
  · have := Polynomial.isRoot_of_mem_roots h0
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det] at this
    simp at this
    exact (Matrix.isUnits_det_units (R (Phi k P))).ne_zero this
theorem chi_frob (W : WeilDeligneTheory.T.Weil) {k M : Fld} (fd : FiniteDimensional ℚ k) {χ : Gal k →* ℂˣ}
    (h : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal M) {P} (hP : P.IsMaximal) (i : Ine P ≤ Gal M) {φ : Gal k}
    (hφ : IsFrob k P φ) : subgroupExtendByZero₃ (fun g => (χ g : ℂ)) (Phi k P) = χ φ⁻¹ := by
  obtain ⟨g1, g2⟩ := frob_phi W fd hP hφ
  have := (h (φ * ⟨_, g1⟩)).2 (by rw [Subgroup.coe_mul]; exact i g2.1)
  rw [map_mul] at this
  have e : χ φ⁻¹ = χ ⟨_, g1⟩ := (map_inv χ φ).trans (inv_eq_of_mul_eq_one_right this)
  exact (dif_pos g1).trans (congrArg Units.val e.symm)
theorem induced_val_eq_blockDiagonal {A : Type} [CommRing A] (c : TensorProductLifting.Cyc m F F' E₀ σ) {r : Rep n A} {R : Rep (n * m) A}
    (h : IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ r R) {g} (hg : g ∈ Gal (F' ⊔ E₀)) : (R g).val = Matrix.reindex
      finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal fun i => (r ((σ i)⁻¹ * g * (σ i)⁻¹⁻¹)).val) := by
  ext x y
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [h g (gal_anti c.le hg), c.diag hg]
  by_cases e : i = j
  · subst e; simp
  · simp [Matrix.blockDiagonal_apply, e, Ne.symm e]
variable (X : Ctx) (S : T.SatRes)
include X
theorem exists_chi (hm : m.Prime) (hF : TR F) (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc m F F' E₀ σ) :
    ∃ χ : Gal (F ⊔ E₀) →* ℂˣ, ∀ g, χ g = 1 ↔ (g : G) ∈ Gal (F' ⊔ E₀) := by
  obtain ⟨_, _, -⟩ := X.K.cmf F E₀ hF hE
  obtain ⟨_, _, -⟩ := X.K.cmf F' E₀ c.tr hE
  obtain ⟨ξ, x1, x2, x3⟩ := c.hom
  obtain ⟨τ, η, C⟩ := X.cyc (F ⊔ E₀) (F' ⊔ E₀) m ξ (σ ⟨1, hm.one_lt⟩) hm c.le (x1.mono Gal_sup_le_left)
    (fun g hg => by rw [x2 g (Gal_sup_le_left hg), mem_Gal_sup, and_iff_left (Gal_sup_le_right hg)])
    (c.mem _) (by simp [x3])
  exact C.eta.imp fun _ h => h.1
theorem fr_ind (hm : m.Prime) (hF : TR F) (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc m F F' E₀ σ) {ι : Ql l ≃+* ℂ}
    {r : Rep n (Ql l)} {R : Rep (n * m) (Ql l)} (hr : IsRepQ (Gal (F' ⊔ E₀)) r) (hR : IsRepQ (Gal (F ⊔ E₀)) R)
    (h : IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ r R) {t₁ t} (f : HasFr (F' ⊔ E₀) ι r t₁) (st : Stab m (F ⊔ E₀) (F' ⊔ E₀) t)
    (h0 : ForAlmostAllPrimes₂ fun P => 0 ∉ t P)
    (pw : ForAlmostAllPrimes₂ fun P => (t P).map (· ^ relativeResidueDegree₂ (F ⊔ E₀) (F' ⊔ E₀) P) = ∑ i, t₁ ((σ i)⁻¹ • P)) :
    HasFr (F ⊔ E₀) ι R t := by
  have fL := fd_sup hF.1 hE.fd
  have fM := fd_sup c.tr.1 hE.fd
  have b := fr_bd (fun i => (X.K.fr n l _ ι _ _ fM hr f).2.2.2.2.2.1 (σ i)⁻¹ (mem_gal_iff_conj_mem_of_cyclic c hE (inv_mem (c.mem i))))
    fun g hg => induced_val_eq_blockDiagonal c h hg
  obtain ⟨t', f', z0⟩ := exists_fr X.W.weil fL ι hR.1 ((ForAlmostAllPrimes₂.and b (ae_Ine_le_gal fM)).mono fun P _ e g hg =>
    e.1.1 g ⟨hg.1, e.2 hg.1⟩)
  have F1 := X.K.fr _ l _ ι _ _ fL hR f'
  obtain ⟨χ, k⟩ := exists_chi X hm hF hE c
  have T := characterTwist_spec fM ι (fun g hg => (k g).2 hg) hR
  let D : (Fin m → ℂˣ) → Matrix (Fin (n * m)) (Fin (n * m)) (Ql l) := fun z =>
    diagonal fun x => ι.symm (z (finProdFinEquiv.symm x).2)
  have hD : ∀ z, D z * D z⁻¹ = 1 := fun z => by simp [D, ← map_mul]
  let z : Fin m → ℂˣ := fun i => χ ⟨σ i, c.mem i⟩
  have iso : Iso (Gal (F ⊔ E₀)) R (twF ι R χ) := ⟨⟨D z, D z⁻¹, hD z, hD z⁻¹⟩, fun g hg => Units.ext (by
    rw [characterTwist_val _ _ _ hg]
    show _ = D z * (R g).val * D z⁻¹
    ext x y
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp only [D, diagonal_mul, mul_diagonal, Equiv.symm_apply_apply, Matrix.smul_apply, h g hg, smul_eq_mul]
    split_ifs with e
    · have := (k (⟨σ i, c.mem i⟩⁻¹ * ⟨g, hg⟩ * ⟨σ j, c.mem j⟩)).2
        (by rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]; exact e)
      rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at this
      rw [mul_right_comm, ← map_mul, ← Units.val_mul, Pi.inv_apply, show z i = _ from this, mul_inv_cancel_right]
    · simp)⟩
  have f2 : HasFr (F ⊔ E₀) ι (twF ι R χ) fun P => (t' P).map (· * subgroupExtendByZero₃ (fun g => (χ g : ℂ)) (Phi (F ⊔ E₀) P)) :=
    T.2.2.2 t' _ f' ((ae_Ine_le_gal fM).mono fun P hP i φ hφ => by rw [chi_frob X.W.weil fL k hP i hφ])
  have f3 := (X.K.fr _ l _ ι _ _ fL T.1 (F1.1 _ iso)).2.2.1 _ f2
  have st' : Stab m (F ⊔ E₀) (F' ⊔ E₀) t' := stab_of hm k (cyc_pow c)
    ((f3.and (ae_Ine_le_gal fM)).mono fun P hP e φ hφ => by rw [← chi_frob X.W.weil fL k hP e.2 hφ]; exact e.1)
  refine F1.2.1 _ (stab_uniq X.W.weil hm fL fM c.le (cyc_pow c) st' st (h0.mono fun P _ h => ⟨z0 P, h⟩) ?_)
  exact (((X.K.fr _ l _ ι _ _ fM (hR.mono (gal_anti c.le)) (F1.2.2.2.1 _ c.le fM)).2.2.1 _ b).and pw).mono
    fun _ _ e => e.1.trans e.2.symm
theorem iso_twE_neg_and_hasFr {k : Fld} {π : FC n} (hn : 0 < n) (hk : π.k = k) (p : π.Pol) {ι : Ql l ≃+* ℂ} {r : Rep n (Ql l)}
    (κ : ℕ) (e : Iso (Gal k) (twE r κ) (gen (π.r l ι))) : Iso (Gal k) r (twE (gen (π.r l ι)) (-κ)) ∧
      HasFr k ι r fun P => (π.sat P).map (· * (GaloisComparison.qq k P : ℂ) ^ κ) := by
  subst hk
  have g := isGal X.P hn (.inl p) l ι
  have i : Iso (Gal π.k) r (twE (gen (π.r l ι)) (-κ)) := e.imp fun Y h x hx => Units.ext (by
    rw [cyclotomicTwist_val₃, h x hx, Units.val_mul, Units.val_mul, cyclotomicTwist_val₃, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← zpow_add₀ (eps_ne x), neg_add_cancel, zpow_zero, one_smul]; rfl)
  have t := (X.K.fr n l _ ι _ _ π.fd (isRep_genericFibre g.rep) (g.fr X.K)).2.2.2.2.1 (-κ)
  exact ⟨i, by simpa using (X.K.fr n l _ ι _ _ π.fd t.1 t.2.2).1 _ i.symm⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m n l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
def ShiftedWeightMultiset {k : Type} [Field k] (a : (k →+* ℂ) → Fin n → ℤ) (τ : k →+* ℂ) : Multiset ℤ :=
  Finset.univ.val.map fun i : Fin n => a τ i + ((n : ℤ) - 1 - i)
theorem infinitesimalCharacter_eq_of_weight {k : Type} [Field k] [NumberField k] {π : Cusp k (Fin n)} {a} (w : π.Wt a) (τ) :
    π.inf τ = (ShiftedWeightMultiset a τ).map fun h : ℤ => -(h : ℂ) + ((n : ℂ) - 1) / 2 := by
  rw [(w τ).2, ShiftedWeightMultiset, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => by simp [rhoB]; ring
theorem nodup_inf {I k : Type} [Fintype I] [Field k] [NumberField k] {π : Cusp k (Fin n)} {a} (w : π.Wt a)
    {τ : I → k →+* ℂ} (h : (∑ i, ShiftedWeightMultiset a (τ i)).Nodup) : (∑ i, π.inf (τ i)).Nodup := by
  simp only [infinitesimalCharacter_eq_of_weight w, ← multiset_map_finset_sum]
  exact h.map fun x y e => by simpa using e
variable (X : Ctx)
include X
theorem HH_emb_mul_eq_or_reflect (hF : TR F) (hE : ImaginaryQuadratic E₀) {π : FC n} (hk : π.k = F ⊔ E₀) (h : π.IsRegularAlgebraicConjSelfDualCM) {a} (w : π.π.Wt a)
    (j : Qb →+* ℂ) (g : G) {u : G} (hu : u ∈ Gal F) :
    (u ∈ Gal E₀ → ShiftedWeightMultiset a (emb π.k j (g * u)) = ShiftedWeightMultiset a (emb π.k j g)) ∧
    (u ∉ Gal E₀ → ShiftedWeightMultiset a (emb π.k j (g * u)) = (ShiftedWeightMultiset a (emb π.k j g)).map ((n : ℤ) - 1 - ·)) := by
  obtain ⟨_, _, _, -, -, -, -, hc⟩ := X.K.cmf F E₀ hF hE
  obtain ⟨k, fd, π⟩ := π
  obtain rfl : k = F ⊔ E₀ := hk
  obtain ⟨cm, h⟩ := h
  refine ⟨fun x => congrArg _ (RingHom.ext fun y => congrArg (fun z => j (g z)) (mem_Gal_sup.2 ⟨hu, x⟩ y)),
    fun x => ?_⟩
  have e : (emb _ j (g * u)).comp (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv.symm.toRingHom = emb _ j g :=
    RingHom.ext fun y => congrArg (fun z => j (g z)) ((hc u hu x _).symm.trans
      (congrArg Subtype.val ((IsCMField.complexConj ↥(F ⊔ E₀)).apply_symm_apply y)))
  have := wt_sym X.K h w (emb _ j (g * u))
  rw [e] at this
  simp only [ShiftedWeightMultiset, Multiset.map_map]
  conv_lhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  have := i.2
  simp [*, Fin.val_rev]; omega
theorem nodup_sum_HH_of_nodup_mul (hm : 0 < m) (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc m F F' E₀ σ) {π : FC n} (hk : π.k = F' ⊔ E₀)
    (h : π.IsRegularAlgebraicConjSelfDualCM) {a} (w : π.π.Wt a) (j : Qb →+* ℂ) {g : G} (hg : g ∈ Gal F)
    (r : (∑ i, ShiftedWeightMultiset a (emb π.k j (g * σ i))).Nodup) : (∑ i, ShiftedWeightMultiset a (emb π.k j (σ i))).Nodup := by
  obtain ⟨p, hp⟩ := c.perm hm hg
  rw [← Equiv.sum_comp p] at r
  have e : ∀ i, g * σ (p i) = σ i * ((σ i)⁻¹ * g * σ (p i)) := fun i => by group
  have H := fun i => HH_emb_mul_eq_or_reflect X c.tr hE hk h w j (σ i) ((hp i _).2 rfl)
  have mem : ∀ i, (σ i)⁻¹ * g * σ (p i) ∈ Gal E₀ ↔ g ∈ Gal E₀ := fun i => by
    rw [mul_mem_cancel_right (c.coset_rep_mem_gal_imaginaryQuadratic _), mul_mem_cancel_left (inv_mem (c.coset_rep_mem_gal_imaginaryQuadratic _))]
  by_cases x : g ∈ Gal E₀
  · rwa [Finset.sum_congr rfl fun i _ => by rw [e, (H i).1 ((mem i).2 x)]] at r
  · rw [Finset.sum_congr rfl fun i _ => by rw [e, (H i).2 fun y => x ((mem i).1 y)], ← multiset_map_finset_sum] at r
    exact r.of_map _
omit X in
theorem bd_val {d : ℕ} {A : Type} [CommRing A] (ρ : Fin d → Rep n A) (g : G) : (bd ρ g).val =
    Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal fun i => (ρ i g).val) := by
  refine toGL_val ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
  rw [Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  exact IsUnit.prod_univ_iff.2 fun i => Matrix.isUnits_det_units _
theorem ai (S : T.SatRes) (F F' E₀ : Fld) (σ) (l : ℕ) [Fact l.Prime] (ι) (R w : Rep m (Ol l)) (θ) (hm : m.Prime)
    (h2 : m ≠ 2) (hF : TR F) (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc m F F' E₀ σ) (a : World.Adm F E₀ R)
    (ch : TensorProductLifting.Ch (automorphicGaloisModel m) F' E₀ θ) (hw : TensorProductLifting.IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w)
    (irr : Irr (Gal (F ⊔ E₀)) (gen (TensorProductLifting.tens R w))) (au : (ext m).autE l ι F' E₀ (TensorProductLifting.tw R θ))
    (reg : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' k a b, P'.IsMaximal ∧ Same F P' P ∧
      F ⊔ E₀ ≤ k ∧ FiniteDimensional ℚ k ∧ IsRep (loc k P') (TensorProductLifting.dg a) ∧ IsRep (loc k P') (TensorProductLifting.dg b) ∧
      PadicHodge.cris m l k P' (TensorProductLifting.dg a) ∧ PadicHodge.cris m l k P' (TensorProductLifting.dg b) ∧
      LocalLiftingRing.simB phD (m * m) l k P' (TensorProductLifting.tens R w) (TensorProductLifting.tens (TensorProductLifting.dg a) (TensorProductLifting.dg b)) ∧
      ∀ g ∈ Dec P', Function.Injective fun x : Fin m × Fin m => PadicHodge.hw l P' (a x.1) g + PadicHodge.hw l P' (b x.2) g) :
    (automorphicGaloisModel (m * m)).Auto F E₀ l ι (TensorProductLifting.tens R w) := by
  have od := hm.odd_of_ne_two h2
  have fM := fd_sup c.tr.1 hE.fd
  obtain ⟨π, hk, p, e⟩ := au
  have rc := racsdc_of_pol X.K c.tr hE hk p
  obtain ⟨A, wA⟩ := rc.2.1
  obtain ⟨i1, f1⟩ := iso_twE_neg_and_hasFr X hm.pos hk p _ e
  obtain ⟨w', w1, w2, w3⟩ := TensorProductLifting.indEx m _ l F F' E₀ σ θ od hF hE c ch
  have ww := hw.ext w1 fun _ _ => rfl
  have rw' : IsRep (Gal (F ⊔ E₀)) w := TensorProductLifting.IsRep.congr w2 ww
  have rT := TensorProductLifting.IsRep.tens a.1 rw'
  have rθ : IsRep (Gal (F' ⊔ E₀)) (TensorProductLifting.tw R θ) := rep_tw (a.1.mono (gal_anti c.le)) (TensorProductLifting.isRep_diagonalCharacters_iff.1 ch.rep ⟨0, hm.pos⟩)
  obtain ⟨Y, hY⟩ := proj_formula c.mem a.1.1 hw
  have hY' : IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ (gen (TensorProductLifting.tw R θ)) (gen fun g => Y * TensorProductLifting.tens R w g * Y⁻¹) :=
    fun g hg a i b j => by
    show algebraMap _ _ ((Y * TensorProductLifting.tens R w g * Y⁻¹).val _ _) = _
    rw [hY g hg]; split_ifs <;> simp [gen]
  have iY : Iso (Gal (F ⊔ E₀)) (gen (TensorProductLifting.tens R w)) (gen fun g => Y * TensorProductLifting.tens R w g * Y⁻¹) :=
    Iso.gen ⟨Y, fun _ _ => rfl⟩
  have rY : IsRep (Gal (F ⊔ E₀)) fun g => Y * TensorProductLifting.tens R w g * Y⁻¹ := LocalLiftingRing.isRep_conjRep₂ rT Y
  obtain ⟨π', hk', rc', st, pw, -⟩ := automorphicInduction_satake_infinitesimal X S hm od od hF hE c hk rc fun j => nodup_inf wA (by
    obtain ⟨P, hP, hl, ind⟩ := X.Q.emb' l (ι.symm.toRingHom.comp j)
    obtain ⟨P', k, a', b', hP', ⟨g, hg, rfl⟩, le, fk, -, -, ca, cb, sim, inj⟩ := reg P hP hl
    have hl' : (l : Zb) ∈ P' := Same.nat (k := ⊥) ⟨g⁻¹, Gal_bot _, (inv_smul_smul g P').symm⟩ hl
    refine nodup_sum_HH_of_nodup_mul X hm.pos hE c hk rc wA j hg ?_
    have ind' : PadicHodge.Ind ((ι.symm.toRingHom.comp j).comp (g : Qb →+* Qb)) P' := fun x => by
      rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), ind]; rfl
    obtain ⟨g₀, hg₀, e₀⟩ := (X.Q.emb l P' _ hP' hl').1 ind'
    obtain ⟨-, -, -, -, M, d1, d2, -⟩ := sim.2.2.2.2.2 hl'
    obtain ⟨Ma, da⟩ := X.Q.cris_dR m l _ _ _ ca
    obtain ⟨Mb, db⟩ := X.Q.cris_dR m l _ _ _ cb
    have u1 := (X.Q.deRhamWeightsUnique _ l _ _ _ _ _ d2 (X.Q.deRhamTensor₂ m m l _ _ _ _ _ _ _ (fun _ => rfl) da db) _ ind').1
    have nd : (M ((ι.symm.toRingHom.comp j).comp (g : Qb →+* Qb))).Nodup := by
      rw [u1, e₀, X.Q.hw m l _ _ _ _ da g₀ hg₀, X.Q.hw m l _ _ _ _ db g₀ hg₀]
      have := Finset.univ.nodup.map (inj g₀ hg₀)
      rw [← Finset.univ_product_univ, Finset.product_val] at this
      replace this : (Multiset.map _ (Finset.univ.val.bind fun a => Finset.univ.val.map (Prod.mk a))).Nodup := this
      rw [Multiset.map_bind] at this
      rw [Multiset.bind_map]
      simpa only [Multiset.map_map, Function.comp_def] using this
    have fk' := fd_sup fk fM
    have dθ : ∀ i, PadicHodge.deRhamWithHodgeTateWeights m l (F' ⊔ E₀) P' (fun x => TensorProductLifting.tw R θ ((σ i)⁻¹ * x * (σ i)⁻¹⁻¹)) _ := fun i =>
      X.Q.deRhamConj m l _ P' _ _ (σ i)⁻¹ (mem_gal_iff_conj_mem_of_cyclic c hE (inv_mem (c.mem i))) (X.Q.deRhamRestrict m l π.k _ _ _ _ _ _ hk.le fM
        (rθ.mono inf_le_right) (i1.mono inf_le_right) ((isGal X.P hm.pos (.inl p) l ι).dR A wA _ (max_smul _ hP')
          (Same.nat (k := ⊥) ⟨_, Gal_bot _, rfl⟩ hl')))
    have ds := X.Q.deRhamDirectSum m m l _ _ _ _ hm.pos dθ
    have lo : loc (k ⊔ (F' ⊔ E₀)) P' ≤ Gal (F' ⊔ E₀) := inf_le_right.trans (gal_anti le_sup_right)
    have r' := rT.mono (lo.trans (gal_anti c.le))
    have d3 := X.Q.deRhamRestrict _ l _ (k ⊔ (F' ⊔ E₀)) P' _ _ _ 0 le_sup_right fk' r' (by
      rw [cyclotomicTwist_zero]
      refine (iY.mono (lo.trans (gal_anti c.le))).trans (TensorProductLifting.Iso.of_eq fun x hx => Units.ext ?_)
      rw [induced_val_eq_blockDiagonal c hY' (lo hx)]
      ext y z
      simp [gen, bd_val, Matrix.blockDiagonal_apply]
      split_ifs <;> simp) ds
    have d4 := X.Q.deRhamRestrict _ l _ (k ⊔ (F' ⊔ E₀)) P' _ _ _ 0 le_sup_left fk' r' (by rw [cyclotomicTwist_zero]; exact .refl _ _) d1
    have u2 := (X.Q.deRhamWeightsUnique _ l _ _ _ _ _ d4 d3 _ ind').1
    simp only [sub_zero, Multiset.map_id', ← multiset_map_finset_sum] at u2
    rw [u2] at nd
    convert nd.of_map _ using 2 with i
    unfold ShiftedWeightMultiset htOf
    have : emb π.k j (g * σ i) = ι.toRingHom.comp ((((ι.symm.toRingHom.comp j).comp (g : Qb →+* Qb)).comp
        ((σ i)⁻¹⁻¹ : G)).comp (algebraMap π.k Qb)) := RingHom.ext fun x => by simp [emb]
    rw [this])
  have f2 := fr_ind X hm hF hE c (isRep_genericFibre rθ) (isRep_genericFibre rY) hY' f1 st ((X.K.satGal.1 _ π').mono fun P hP h h0 =>
    (h hP).2.2.2 0 h0 rfl) (pw.mono fun P hP e => e.trans (Finset.sum_congr rfl fun i _ => by
      rw [residueCard_smul X S fM (mem_gal_iff_conj_mem_of_cyclic c hE (inv_mem (c.mem i))) hP]))
  have f3 := (X.K.fr _ l _ ι _ _ (hk' ▸ π'.fd) (isRep_genericFibre rY) f2).1 _ iY.symm
  exact (auto_iff X.K hF hE).2 ⟨π', hk', .inl rc', hk' ▸ iso_r X.K X.P (Nat.mul_pos hm.pos hm.pos) (.inl (.inl rc'))
    (hk' ▸ isRep_genericFibre rT) (hk' ▸ semisimple_of_irreducible₈ irr) (hk' ▸ f3)⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
def ix (x : Fin (1 * m)) : Fin m := (finProdFinEquiv.symm x).2
theorem index_injective : Function.Injective (ix (m := m)) := fun x y h =>
  finProdFinEquiv.symm.injective (Prod.ext (Subsingleton.elim _ _) h)
theorem ix_finProdFinEquiv (a : Fin 1) (i : Fin m) : ix (finProdFinEquiv (a, i)) = i := by simp [ix]
theorem gl_one_mul_val (a b : GL (Fin 1) (Ql l)) : (a * b).val 0 0 = a.val 0 0 * b.val 0 0 := by simp [Matrix.mul_apply]
theorem generalLinear_one_entry_ne_zero (a : GL (Fin 1) (Ql l)) : a.val 0 0 ≠ 0 := by simpa using (Matrix.isUnits_det_units a).ne_zero
theorem IsIndN.app {L M : Fld} {r : Rep 1 (Ql l)} {R : Rep (1 * m) (Ql l)} (h : IsIndN L M σ r R) {g} (hg : g ∈ Gal L)
    (x y) : (R g).val x y = if (σ (ix x))⁻¹ * g * σ (ix y) ∈ Gal M then
      (r ((σ (ix x))⁻¹ * g * σ (ix y))).val 0 0 else 0 := by
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [h g hg, ix_finProdFinEquiv, ix_finProdFinEquiv, Subsingleton.elim a 0, Subsingleton.elim b 0]
theorem ind_ex (hm : 0 < m) (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc m F F' E₀ σ) {r : Rep 1 (Ql l)}
    (hr : IsRepQ (Gal (F' ⊔ E₀)) r) : ∃ R, IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ r R ∧ IsRepQ (Gal (F ⊔ E₀)) R := by
  let A : G → Matrix (Fin (1 * m)) (Fin (1 * m)) (Ql l) := fun g => Matrix.of fun x y =>
    if (σ (ix x))⁻¹ * g * σ (ix y) ∈ Gal (F' ⊔ E₀) then (r ((σ (ix x))⁻¹ * g * σ (ix y))).val 0 0 else 0
  have mul : ∀ g ∈ Gal (F ⊔ E₀), ∀ h, A (g * h) = A g * A h := fun g hg h => by
    obtain ⟨π, hπ⟩ := c.exists_perm_conj_mem_gal_iff hm hg
    ext i k : 2
    have p := (hπ (ix i) _).2 rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single (finProdFinEquiv (0, π (ix i))) (fun j _ hj => by
      simp only [A, Matrix.of_apply]
      rw [if_neg (by rw [hπ]; exact fun e => hj (index_injective (by rw [ix_finProdFinEquiv, e]))), zero_mul]) (by simp)]
    simp only [A, Matrix.of_apply, ix_finProdFinEquiv, if_pos p]
    have e : (σ (ix i))⁻¹ * (g * h) * σ (ix k) =
        ((σ (ix i))⁻¹ * g * σ (π (ix i))) * ((σ (π (ix i)))⁻¹ * h * σ (ix k)) := by group
    rw [e]
    simp only [mul_mem_cancel_left p]
    split_ifs with x
    · rw [hr.1 _ p _ x, gl_one_mul_val]
    · simp
  have one : A 1 = 1 := by
    ext i j : 2
    simp only [A, Matrix.of_apply, c.diag (one_mem _), Matrix.one_apply, index_injective.eq_iff]
    by_cases h : i = j
    · subst h; simp [hr.1.one]
    · simp [h, Ne.symm h]
  have v : ∀ g ∈ Gal (F ⊔ E₀), (toGL (A g)).val = A g := fun g hg => toGL_val
    ⟨⟨A g, A g⁻¹, by rw [← mul g hg, mul_inv_cancel, one], by rw [← mul _ (inv_mem hg), inv_mul_cancel, one]⟩, rfl⟩
  have fM : FiniteDimensional ℚ ↥(F' ⊔ E₀) := fd_sup c.tr.1 hE.fd
  refine ⟨fun g => toGL (A g), fun g hg a i b j => ?_, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [v g hg, Subsingleton.elim a 0, Subsingleton.elim b 0]; simp only [A, Matrix.of_apply, ix_finProdFinEquiv]
  · rw [Units.val_mul, v _ ha, v _ hb, v _ (mul_mem ha hb), mul a ha]
  · refine ContinuousOn.congr (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun g₀ _ =>
      ContinuousAt.continuousWithinAt ?_) v
    have cc : Continuous fun g : G => (σ (ix i))⁻¹ * g * σ (ix j) := by fun_prop
    by_cases h : (σ (ix i))⁻¹ * g₀ * σ (ix j) ∈ Gal (F' ⊔ E₀)
    · have n := (isOpen_Gal (F' ⊔ E₀)).mem_nhds h
      refine (ContinuousAt.comp (f := fun g : G => (σ (ix i))⁻¹ * g * σ (ix j))
        ((continuousOn_pi.1 (continuousOn_pi.1 hr.2 0) 0).continuousAt n) cc.continuousAt).congr ?_
      filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
      exact (if_pos hg).symm
    · have n := (isClosed_Gal (F' ⊔ E₀)).isOpen_compl.mem_nhds h
      refine (continuousAt_const (y := (0 : Ql l))).congr ?_
      filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
      exact (if_neg hg).symm
theorem ind_iso {L M L₁ M₁ : Fld} {σ' : Fin m → G} {r : Rep 1 (Ql l)} {R R₁ : Rep (1 * m) (Ql l)}
    (hr : IsHom (Gal M) r) (h : IsIndN L M σ r R) (h₁ : IsIndN L₁ M₁ σ' r R₁) (le : L ≤ L₁)
    (hσ : ∀ i, σ' i ∈ Gal L₁ ∧ (σ' i)⁻¹ * σ i ∈ Gal M) (hM : ∀ g ∈ Gal L₁, g ∈ Gal M₁ ↔ g ∈ Gal M) :
    Iso (Gal L₁) R R₁ := by
  let d : Fin (1 * m) → Ql l := fun x => (r ((σ' (ix x))⁻¹ * σ (ix x))).val 0 0
  have hd : ∀ x, d x ≠ 0 := fun x => generalLinear_one_entry_ne_zero _
  refine ⟨⟨diagonal d, diagonal d⁻¹, by simp [hd], by simp [hd]⟩, fun g hg => Units.ext ?_⟩
  show _ = diagonal d * (R g).val * diagonal d⁻¹
  ext x y
  have e : (σ' (ix x))⁻¹ * g * σ' (ix y) =
      ((σ' (ix x))⁻¹ * σ (ix x)) * ((σ (ix x))⁻¹ * g * σ (ix y)) * ((σ' (ix y))⁻¹ * σ (ix y))⁻¹ := by group
  rw [mul_diagonal, diagonal_mul, h.app (gal_anti le hg), h₁.app hg,
    hM _ (mul_mem (mul_mem (inv_mem (hσ _).1) hg) (hσ _).1), e, mul_mem_cancel_right (inv_mem (hσ _).2),
    mul_mem_cancel_left (hσ _).2]
  split_ifs with c
  · rw [hr _ (mul_mem (hσ _).2 c) _ (inv_mem (hσ _).2), hr _ (hσ _).2 _ c, gl_one_mul_val, gl_one_mul_val, hr.inv (hσ _).2]
    congr 1
    exact eq_inv_of_mul_eq_one_right (by rw [← gl_one_mul_val, mul_inv_cancel]; rfl)
  · simp
theorem ind_irr (hm : 0 < m) (c : TensorProductLifting.Cyc m F F' E₀ σ) {r : Rep 1 (Ql l)} {R : Rep (1 * m) (Ql l)}
    (h : IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ r R) {H : Subgroup G} (hH : H ≤ Gal (F ⊔ E₀))
    (tr : ∀ i k, ∃ g ∈ H, (σ i)⁻¹ * g * σ k ∈ Gal (F' ⊔ E₀))
    (ds : ∀ i k, i ≠ k → ∃ g ∈ H, g ∈ Gal (F' ⊔ E₀) ∧
      (r ((σ i)⁻¹ * g * σ i)).val 0 0 ≠ (r ((σ k)⁻¹ * g * σ k)).val 0 0) : Irr H R := fun V hV => by
  have row : ∀ g ∈ H, ∀ x y, (σ (ix x))⁻¹ * g * σ (ix y) ∈ Gal (F' ⊔ E₀) → ∀ v : Fin (1 * m) → Ql l,
      ((R g).val *ᵥ v) x = (r ((σ (ix x))⁻¹ * g * σ (ix y))).val 0 0 * v y := fun g hg x y e v => by
    obtain ⟨π, hπ⟩ := c.exists_perm_conj_mem_gal_iff hm (hH hg)
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single y (fun k _ hk => by
      rw [h.app (hH hg), if_neg (by rw [hπ, ← (hπ _ _).1 e]; exact index_injective.ne hk), zero_mul]) (by simp),
      h.app (hH hg), if_pos e]
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨v, ⟨v1, v2⟩, mn⟩ := exists_minimalFor_of_wellFoundedLT (fun v => v ∈ V ∧ v ≠ 0)
    (fun v => Finset.univ.filter fun x => v x ≠ 0) (Submodule.exists_mem_ne_zero_of_ne_bot h0)
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 v2
  have sg : ∀ y, y ≠ x₀ → v y = 0 := fun y hy => by
    by_contra hv
    obtain ⟨g, g1, g2, g3⟩ := ds (ix x₀) (ix y) (index_injective.ne hy.symm)
    have e : ∀ z, ((R g).val *ᵥ v - (r ((σ (ix y))⁻¹ * g * σ (ix y))).val 0 0 • v) z =
        ((r ((σ (ix z))⁻¹ * g * σ (ix z))).val 0 0 - (r ((σ (ix y))⁻¹ * g * σ (ix y))).val 0 0) * v z := fun z => by
      rw [Pi.sub_apply, row g g1 z z ((c.diag g2 _ _).2 rfl), Pi.smul_apply, smul_eq_mul, sub_mul]
    have := mn (j := (R g).val *ᵥ v - (r ((σ (ix y))⁻¹ * g * σ (ix y))).val 0 0 • v) ⟨V.sub_mem (hV g g1 v v1) (V.smul_mem _ v1), Function.ne_iff.2 ⟨x₀, by
      rw [e]; exact mul_ne_zero (sub_ne_zero.2 g3) hx⟩⟩ (fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e] at hz ⊢; exact right_ne_zero_of_mul hz)
      (x := y) (by simpa using hv)
    simp only [Finset.mem_filter, e] at this; simp at this
  have e1 : ∀ y, (Pi.single y 1 : Fin (1 * m) → Ql l) ∈ V := fun y => by
    obtain ⟨g, g1, g2⟩ := tr (ix y) (ix x₀)
    obtain ⟨π, hπ⟩ := c.exists_perm_conj_mem_gal_iff hm (hH g1)
    convert V.smul_mem ((r ((σ (ix y))⁻¹ * g * σ (ix x₀))).val 0 0 * v x₀)⁻¹ (hV g g1 v v1) using 1
    ext z
    by_cases e : z = y
    · subst e; rw [Pi.smul_apply, row g g1 z x₀ g2, smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero (generalLinear_one_entry_ne_zero _) hx)]; simp
    · rw [Pi.single_eq_of_ne e, Pi.smul_apply, row g g1 z (finProdFinEquiv (0, π (ix z))) (by rw [ix_finProdFinEquiv, hπ]),
        sg _ fun q => e (index_injective (π.injective (((hπ _ _).1 g2).symm.trans ((congrArg ix q).symm.trans (ix_finProdFinEquiv _ _))).symm))]; simp
  refine eq_top_iff.2 fun y _ => ?_
  rw [pi_eq_sum_univ' y]
  exact V.sum_mem fun k _ => V.smul_mem _ (e1 k)
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
theorem exists_g {k : Fld} {j j' : Qb →+* ℂ} (h : j'.comp (algebraMap k Qb) = j.comp (algebraMap k Qb)) :
    ∃ g ∈ Gal k, ∀ x, j (g x) = j' x := by
  obtain ⟨s, hs⟩ := aut_ext j j'
  let _ := j.toAlgebra
  let c : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f := s) (by simp)
  have e : ∀ x, j (c.restrictNormal Qb x) = j' x := fun x => (AlgEquiv.restrictNormal_commutes c Qb x).trans (hs x)
  exact ⟨_, fun x => j.injective ((e x).trans (RingHom.congr_fun h x)), e⟩
theorem exists_wt (K : GaloisRepresentationFacts) (hm : Odd m) (hE : ImaginaryQuadratic E₀) (hF : TR F) (c : TensorProductLifting.Cyc m F F' E₀ σ) :
    ∃ a : (↥(F' ⊔ E₀) →+* ℂ) → ℤ, (∀ τ, a ((starRingEnd ℂ).comp τ) = -a τ) ∧ ∀ j : Qb →+* ℂ,
      (Finset.univ.val.map fun i => a (emb _ j (σ i))) =
        Finset.univ.val.map fun i : Fin m => (i.val : ℤ) - (m / 2 : ℕ) := by
  obtain ⟨-, -, -, cx, -, h2, -⟩ := K.cmf F E₀ hF hE
  obtain ⟨-, -, -, cx', -⟩ := K.cmf F' E₀ c.tr hE
  obtain ⟨ξ, x1, x2, x3⟩ := c.hom
  have : NeZero m := ⟨hm.pos.ne'⟩
  choose J hJ using exists_ext F (L := ℂ)
  let f : G → ℤ := fun g => (if g ∈ Gal E₀ then 1 else -1) * (((ξ g).toAdd.val : ℤ) - (m / 2 : ℕ))
  let φ : (↥(F' ⊔ E₀) →+* ℂ) → (F →+* ℂ) := fun τ =>
    τ.comp (IntermediateField.inclusion (c.sol.1.trans le_sup_left)).toRingHom
  have ex : ∀ τ, ∃ g ∈ Gal F, emb _ (J (φ τ)) g = τ := fun τ => by
    obtain ⟨j, rfl⟩ := exists_ext _ τ
    obtain ⟨g, hg, e⟩ := exists_g (k := F) (j := J (φ (j.comp (algebraMap _ Qb)))) (j' := j) (hJ _).symm
    exact ⟨g, hg, RingHom.ext fun x => e x⟩
  choose γ γ1 γ2 using ex
  have wd : ∀ τ, ∀ g ∈ Gal F, emb _ (J (φ τ)) g = τ → f (γ τ) = f g := fun τ g hg e => by
    have mm : g⁻¹ * γ τ ∈ Gal (F' ⊔ E₀) := fun x => by
      have := (J (φ τ)).injective (RingHom.congr_fun ((γ2 τ).trans e.symm) x)
      exact (congrArg g.symm this).trans (g.symm_apply_apply _)
    have e1 := (x2 _ (mul_mem (inv_mem hg) (γ1 τ))).2 (Gal_sup_le_left mm)
    rw [x1 _ (inv_mem hg) _ (γ1 τ), x1.inv hg, inv_mul_eq_one] at e1
    have e2 : γ τ ∈ Gal E₀ ↔ g ∈ Gal E₀ := by
      rw [← mul_inv_cancel_left g (γ τ), mul_mem_cancel_right (Gal_sup_le_right mm)]
    simp only [f, e1, e2]
  have flip : ∀ u ∈ Gal F, ∀ g ∈ Gal F, u ∉ Gal E₀ → (u * g ∈ Gal E₀ ↔ g ∉ Gal E₀) := fun u hu g hg n =>
    ⟨fun a b => n ((mul_mem_cancel_right b).1 a), h2 u hu g hg n⟩
  refine ⟨fun τ => f (γ τ), fun τ => ?_, fun j => ?_⟩
  · obtain ⟨u, hu⟩ := exists_complexConj_of_embedding (J (φ τ))
    have u1 := cx u ⟨_, hu⟩
    have e : φ ((starRingEnd ℂ).comp τ) = φ τ := RingHom.ext fun x => by
      have h1 := RingHom.congr_fun (hJ (φ τ)) x
      have := hu x
      rw [show u x = x from u1.1 x] at this
      exact (congrArg (starRingEnd ℂ) h1.symm).trans (this.symm.trans h1)
    beta_reduce
    rw [wd _ _ (mul_mem u1.1 (γ1 τ)) (by
      rw [e]; exact RingHom.ext fun x => (hu _).trans (congrArg _ (RingHom.congr_fun (γ2 τ) x)))]
    simp only [f, flip u u1.1 _ (γ1 τ) u1.2.1, x1 _ u1.1 _ (γ1 τ), (x2 u u1.1).2 (cx' u ⟨_, hu⟩).1, one_mul]
    split_ifs <;> simp
  · obtain ⟨g, hg, e⟩ := exists_g (hJ (j.comp (algebraMap F Qb))).symm
    have e1 : ∀ i, f (γ (emb _ j (σ i))) = f (g * σ i) := fun i => wd _ _ (mul_mem hg (c.coset_rep_mem_gal_base i)) (by
      rw [show φ (emb _ j (σ i)) = j.comp (algebraMap F Qb) from RingHom.ext fun x => congrArg j (c.coset_rep_mem_gal_base i x)]
      exact RingHom.ext fun x => e _)
    let p : Fin m ≃ ZMod m := Equiv.ofBijective (fun i => (i.val : ZMod m)) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b h => Fin.ext (by simpa [ZMod.val_cast_of_lt a.2, ZMod.val_cast_of_lt b.2] using congrArg ZMod.val h),
        by simp⟩)
    have pv : ∀ z, ((p.symm z).val : ℤ) = z.val := fun z => by
      conv_rhs => rw [← p.apply_symm_apply z]
      exact congrArg _ (ZMod.val_cast_of_lt (p.symm z).2).symm
    let q := (p.trans (Equiv.addLeft (ξ g).toAdd)).trans p.symm
    have e2 : ∀ i, f (g * σ i) = (if g ∈ Gal E₀ then 1 else -1) * (((q i).val : ℤ) - (m / 2 : ℕ)) := fun i => by
      simp only [f, mul_mem_cancel_right (c.coset_rep_mem_gal_imaginaryQuadratic i), x1 _ hg _ (c.coset_rep_mem_gal_base i), x3, q, Equiv.trans_apply, pv]; rfl
    simp only [e1, e2]
    refine (Multiset.map_map (fun i : Fin m => (if g ∈ Gal E₀ then (1 : ℤ) else -1) * ((i.val : ℤ) - (m / 2 : ℕ))) q
      _).symm.trans ?_
    rw [Multiset.map_univ_val_equiv]
    split_ifs
    · simp
    · conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      obtain ⟨k, rfl⟩ := hm
      have := i.2
      simp [Fin.val_rev]; omega
variable (X : Ctx) (S : T.SatRes)
include X S
theorem automorphicInduction_character_galoisRep (hm : m.Prime) (od : Odd m) (hF : TR F) (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc m F F' E₀ σ) {ψ : FC 1}
    (hk : ψ.k = F' ⊔ E₀) (rc : ψ.IsRegularAlgebraicConjSelfDualCM) {a : (ψ.k →+* ℂ) → ℤ} (w : ψ.π.Wt fun τ _ => a τ) (ha : ∀ j : Qb →+* ℂ,
      (Finset.univ.val.map fun i => a (emb _ j (σ i))) = Finset.univ.val.map fun i : Fin m => (i.val : ℤ) - (m / 2 : ℕ)) :
    ∃ π : FC (1 * m), π.k = F ⊔ E₀ ∧ π.IsRegularAlgebraicConjSelfDualCM ∧ π.π.Wt 0 ∧ ∀ (l : ℕ) [Fact l.Prime] ι (r : Rep 1 (Ql l)) R,
      IsRepQ (Gal (F' ⊔ E₀)) r → Iso (Gal (F' ⊔ E₀)) (twE r ((1 * m - 1) / 2 : ℕ)) (gen (ψ.r l ι)) →
      IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ r R → IsRepQ (Gal (F ⊔ E₀)) R → IsSemisimpleOn₂ (Gal (F ⊔ E₀)) R →
      Iso (Gal (F ⊔ E₀)) R (gen (π.r l ι)) := by
  have e : ∀ j : Qb →+* ℂ, ∑ i : Fin m, ψ.π.inf (emb ψ.k j (σ i)) =
      (Finset.univ.val.map fun i : Fin m => (i.val : ℤ) - (m / 2 : ℕ)).map fun z : ℤ => -(z : ℂ) := fun j => by
    rw [← ha j, Multiset.map_map, Finset.sum_congr rfl fun i _ => (w _).2]
    simp only [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton]
    rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Multiset.map (_ ∘ _) _), Multiset.map_map]
    simp [rhoB]
  obtain ⟨π, hk', rc', st, pw, inf⟩ := automorphicInduction_satake_infinitesimal X S hm od odd_one hF hE c hk rc fun j => by
    rw [e]
    exact (Finset.univ.nodup.map fun x y h => Fin.ext (by omega)).map fun x y h => by simpa using h
  refine ⟨π, hk', rc', fun τ => ⟨antitone_const, ?_⟩, fun l _ ι r R hr i h hR ss => ?_⟩
  · obtain ⟨j, rfl⟩ := exists_ext _ τ
    refine (inf j).trans ((e j).trans ?_)
    rw [Multiset.map_map, ← Multiset.map_univ_val_equiv (((finCongr (Nat.one_mul m))).trans Fin.revPerm),
      Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    obtain ⟨k, rfl⟩ := od
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : i.val ≤ 2 * k := by have := i.2; omega
    simp [rhoB, Fin.val_rev, h1, Nat.cast_sub h2]; ring
  · have fM := fd_sup c.tr.1 hE.fd
    have f1 := (iso_twE_neg_and_hasFr X one_pos hk (.inl rc) _ i).2
    have f2 := fr_ind X hm hF hE c hr hR h f1 st ((X.K.satGal.1 _ π).mono fun P hP h h0 =>
      (h hP).2.2.2 0 h0 rfl) (pw.mono fun P hP e => e.trans (Finset.sum_congr rfl fun i _ => by
        rw [residueCard_smul X S fM (mem_gal_iff_conj_mem_of_cyclic c hE (inv_mem (c.mem i))) hP]))
    exact hk' ▸ iso_r X.K X.P (Nat.mul_pos one_pos hm.pos) (.inl (.inl rc')) (hk' ▸ hR) (hk' ▸ ss) (hk' ▸ f2)
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G}
def Seed {m : ℕ} (W : AutomorphyLiftingStatement.World m) (F E₀ N : Fld) : Prop :=
  ∃ (M : Fld) (π₀ : W.Cusp), FiniteDimensional ℚ M ∧ GalOver (F ⊔ E₀) M ∧ LinearlyDisjointFromGalois (F ⊔ E₀) N M ∧
    W.RC F E₀ π₀ ∧ W.w0 π₀ ∧ ∀ (l : ℕ) [Fact l.Prime] ι,
    (∀ N' : Fld, FiniteDimensional ℚ N' → F ⊔ E₀ ≤ N' → LinearlyDisjointFromGalois (F ⊔ E₀) N' M →
      Irr (Gal N') (gen (W.r π₀ l ι))) ∧
    ∀ F' : Fld, TR F' → F ≤ F' → LinearlyDisjointFromGalois (F ⊔ E₀) (F' ⊔ E₀) M → W.Auto F' E₀ l ι (W.r π₀ l ι)
theorem cyclotomicTwist_neg_cancel₂ {n : ℕ} (R : Rep n (Ql l)) (a : ℤ) : twE (twE R (-a)) a = R := funext fun g => Units.ext (by
  rw [cyclotomicTwist_val₃, cyclotomicTwist_val₃, smul_smul, ← zpow_add₀ (eps_ne g), add_neg_cancel, zpow_zero, one_smul])
theorem cyc_up (c : TensorProductLifting.Cyc m F F' E₀ σ) {F₁ : Fld} (h : TR F₁) (le : F ≤ F₁) {σ' : Fin m → G}
    (hσ : ∀ i, σ' i ∈ Gal (F₁ ⊔ E₀) ∧ (σ' i)⁻¹ * σ i ∈ Gal (F' ⊔ E₀)) : TensorProductLifting.Cyc m F₁ (F₁ ⊔ F') E₀ σ' := by
  obtain ⟨ξ, x1, x2, x3⟩ := c.hom
  have s := solStep_sup h.1 c.sol
  rw [sup_eq_left.2 le] at s
  refine ⟨s, h.sup c.tr, fun j => (hσ j).1, ξ, x1.mono (gal_anti le), fun g hg => ?_, fun j => ?_⟩
  · rw [x2 g (gal_anti le hg), mem_Gal_sup, and_iff_right hg]
  · have a := gal_anti le (Gal_sup_le_left (hσ j).1)
    have := (x2 _ (mul_mem (inv_mem a) (c.coset_rep_mem_gal_base j))).2 (Gal_sup_le_left (hσ j).2)
    rw [x1 _ (inv_mem a) _ (c.coset_rep_mem_gal_base j), x1.inv a, inv_mul_eq_one] at this
    rw [this, x3]
variable (X : Ctx) (S : T.SatRes)
include X S
theorem char_ne (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc m F F' E₀ σ) {ψ : FC 1} (hk : ψ.k = F' ⊔ E₀) (rc : ψ.IsRegularAlgebraicConjSelfDualCM)
    {a : (ψ.k →+* ℂ) → ℤ} (w : ψ.π.Wt fun τ _ => a τ) (ι : Ql l ≃+* ℂ) {i k : Fin m}
    (ne : ∀ j, a (emb _ j (σ i)) ≠ a (emb _ j (σ k))) {N : Fld} (fN : FiniteDimensional ℚ N) (le : F' ⊔ E₀ ≤ N) :
    ∃ g ∈ Gal N, gen (ψ.r l ι) ((σ i)⁻¹ * g * σ i) ≠ gen (ψ.r l ι) ((σ k)⁻¹ * g * σ k) := by
  by_contra h
  push Not at h
  obtain ⟨j⟩ : Nonempty (Qb →+* Ql l) := ⟨(IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql l)).toRingHom⟩
  obtain ⟨P, hP, hl, ind⟩ := X.Q.emb' l j
  have g := isGal X.P one_pos (.inl (.inl rc)) l ι
  have d : ∀ i, PadicHodge.deRhamWithHodgeTateWeights 1 l ψ.k P (fun x => ψ.r l ι ((σ i)⁻¹ * x * (σ i)⁻¹⁻¹)) _ := fun i =>
    X.Q.deRhamConj 1 l _ P _ _ (σ i)⁻¹ (hk ▸ mem_gal_iff_conj_mem_of_cyclic c hE (inv_mem (c.mem i)))
      (g.dR _ w _ (max_smul _ hP) (Same.nat (k := ⊥) ⟨_, Gal_bot _, rfl⟩ hl))
  have r := (d k).1.2.2.2.mono (inf_le_inf_left (Dec P) (gal_anti (hk ▸ le : ψ.k ≤ N)))
  have d1 := X.Q.deRhamRestrict 1 l _ N P _ _ _ 0 (hk ▸ le) fN r (by
    rw [cyclotomicTwist_zero]; exact TensorProductLifting.Iso.of_eq fun x hx => by simpa [gen] using (h x hx.2).symm) (d i)
  have d2 := X.Q.deRhamRestrict 1 l _ N P _ _ _ 0 (hk ▸ le) fN r (by rw [cyclotomicTwist_zero]; exact .refl _ _) (d k)
  have := (X.Q.deRhamWeightsUnique 1 l _ _ _ _ _ d1 d2 j ind).1
  simp [htOf] at this
  exact ne (ι.toRingHom.comp j) this
theorem seed1 (H : T.HeckeCM) (Nm : T.Norm) (pt : PoitouTate) (hm : m.Prime) (h2 : m ≠ 2) (F E₀ N : Fld)
    (hF : TR F) (hE : ImaginaryQuadratic E₀) (fN : FiniteDimensional ℚ N) (le : F ⊔ E₀ ≤ N) : Seed (automorphicGaloisModel (1 * m)) F E₀ N := by
  have od := hm.odd_of_ne_two h2
  obtain ⟨F', σ, c, hσ, -⟩ := TensorProductLifting.cycEx X.W.cheb pt m F E₀ N ∅ hm h2 hF hE fN (le_sup_left.trans le)
  obtain ⟨fM, _, cm, -⟩ := X.K.cmf F' E₀ c.tr hE
  obtain ⟨a, a1, a2⟩ := exists_wt X.K od hE hF c
  obtain ⟨ψ, -, rc, w, -⟩ := H _ fM a a1
  let Ψ : FC 1 := ⟨_, fM, ψ.cusp⟩
  have rc' : Ψ.IsRegularAlgebraicConjSelfDualCM := ⟨cm, rc⟩
  obtain ⟨π, hk, rπ, w0, iso⟩ := automorphicInduction_character_galoisRep X S hm od hF hE c (ψ := Ψ) rfl rc' w a2
  refine ⟨_, ⟨π, rπ.2.1⟩, fM, ⟨c.le, fun g hg h hh => (mem_gal_iff_conj_mem_of_cyclic c hE hg h).1 hh⟩, fun g hg =>
    (c.rep hm.pos hg).elim fun j h => ⟨_, hσ j, h⟩, (rc_iff X.K).2 ⟨hF, hE, hk, rπ⟩, w0, fun l _ ι => ?_⟩
  have g := isGal X.P one_pos (.inl (.inl rc')) l ι
  set κ : ℕ := (1 * m - 1) / 2
  have T := (X.K.fr 1 l _ ι _ _ fM (isRep_genericFibre g.rep) (g.fr X.K)).2.2.2.2.1 (-κ)
  set r := twE (gen (Ψ.r l ι)) (-κ)
  obtain ⟨R, hR, rR⟩ := ind_ex hm.pos hE c T.1
  have irr : ∀ N' : Fld, FiniteDimensional ℚ N' → F ⊔ E₀ ≤ N' → LinearlyDisjointFromGalois (F ⊔ E₀) N' (F' ⊔ E₀) → Irr (Gal N') R :=
    fun N' f l' d => ind_irr hm.pos c hR (gal_anti l') (fun i k => by
      obtain ⟨h, h1, h2⟩ := d _ (mul_mem (c.mem i) (inv_mem (c.mem k)))
      refine ⟨h, h1, ?_⟩
      have := c.conjugation₂ hE (c.mem k) (inv_mem h2)
      convert this using 1; group) fun i k ne => by
      obtain ⟨x, x1, x2⟩ := char_ne X S hE c (ψ := Ψ) rfl rc' w ι (i := i) (k := k) (fun j e => ne (by
        have nd : (Finset.univ.val.map fun i => a (emb _ j (σ i))).Nodup :=
          a2 j ▸ Finset.univ.nodup.map fun x y h => Fin.ext (by omega)
        exact Multiset.inj_on_of_nodup_map nd i (by simp) k (by simp) e)) (fd_sup f fM) le_sup_right
      refine ⟨x, Gal_sup_le_left x1, Gal_sup_le_right x1, fun e => x2 (Units.ext ?_)⟩
      have ec : ∀ s : G, eps l (s⁻¹ * x * s) = eps l x := fun s => by
        rw [GaloisComparison.eps_mul, GaloisComparison.eps_mul, mul_right_comm, ← GaloisComparison.eps_mul, inv_mul_cancel, GaloisComparison.eps_one, one_mul]
      simp only [r, cyclotomicTwist_val₃, ec, Matrix.smul_apply, smul_eq_mul] at e
      ext u v
      rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
      exact mul_left_cancel₀ (zpow_ne_zero _ (eps_ne x)) e
  have i0 := irr _ (hk ▸ π.fd) le_rfl fun g hg => ⟨g, hg, by simp⟩
  have e0 := iso l ι r R T.1 (by rw [cyclotomicTwist_neg_cancel₂]; exact .refl _ _) hR rR (semisimple_of_irreducible₈ i0)
  refine ⟨fun N' f l' d => (irr N' f l' d).iso (e0.mono (gal_anti l')), fun F₁ t1 l1 d => ?_⟩
  choose σ' s1 s2 using fun j => d _ (c.mem j)
  have c₁ := cyc_up c t1 l1 fun i => ⟨s1 i, s2 i⟩
  obtain ⟨fM₁, _, cm₁, -⟩ := X.K.cmf _ E₀ c₁.tr hE
  have lM : F' ⊔ E₀ ≤ F₁ ⊔ F' ⊔ E₀ := sup_le_sup_right le_sup_right _
  have lL : F ⊔ E₀ ≤ F₁ ⊔ E₀ := sup_le_sup_right l1 _
  obtain ⟨ψ₁, sb⟩ := Nm _ _ lM ψ
  let Ψ₁ : FC 1 := ⟨_, fM₁, ψ₁.cusp⟩
  have w₁ : ψ₁.cusp.Wt _ := weight_of_embeddingParam_eq X.K _ (fun τ => congrArg pz (sb.2.1 τ)) w
  have wb : WBC Ψ Ψ₁ := weakBaseChange_of_strongBaseChange lM sb
  have r₁ := (isRep_genericFibre g.rep).mono (gal_anti lM)
  have f₁ : HasFr (F₁ ⊔ F' ⊔ E₀) ι (gen (Ψ.r l ι)) Ψ₁.sat := by
    have f := (X.K.fr 1 l _ ι _ _ fM (isRep_genericFibre g.rep) (g.fr X.K)).2.2.2.1 _ lM fM₁
    exact (X.K.fr 1 l _ ι _ _ fM₁ r₁ f).2.1 _ ((((X.K.satOps 1 _ fM ψ.cusp).2.2.2.2.2 Ψ₁).1 wb).2.mono
      fun _ _ e => e.symm)
  have rc₁ : Ψ₁.IsRegularAlgebraicConjSelfDualCM := by
    obtain ⟨s, hs, hs'⟩ := exists_cc c₁.tr hE
    obtain ⟨Y, hY⟩ := (X.K.pol 1 l F' E₀ _ c.tr hE g.rep.1).1 (g.pol.1 (.inl rc')) s (Gal_sup_le_right hs) hs'
    exact racsdc_of_sat X.K c₁.tr hE one_pos rfl ⟨_, w₁⟩ hs hs' (fr_pol X.K fM₁ r₁ f₁ (conj_gal X.K c₁.tr hE hs) _ Y
      fun x hx => by simpa using hY x (gal_anti lM hx))
  obtain ⟨π₁, hk₁, rπ₁, -, iso₁⟩ := automorphicInduction_character_galoisRep X S hm od t1 hE c₁ (ψ := Ψ₁) rfl rc₁ w₁ fun j => by
    rw [← a2 j]
    refine Multiset.map_congr rfl fun i _ => congrArg a (RingHom.ext fun x => congrArg j ?_)
    exact ((congrArg (σ' i) (s2 i x)).symm.trans ((σ' i).apply_symm_apply _))
  obtain ⟨R₁, hR₁, rR₁⟩ := ind_ex hm.pos hE c₁ (T.1.mono (gal_anti lM))
  have e1 := ind_iso T.1.1 hR hR₁ lL (fun i => ⟨s1 i, s2 i⟩) fun x hx => by
    simp only [mem_Gal_sup] at hx ⊢; tauto
  have i1 := (irr _ (fd_sup t1.1 hE.fd) lL d).iso e1
  have e2 := iso₁ l ι r R₁ (T.1.mono (gal_anti lM)) (by
    rw [cyclotomicTwist_neg_cancel₂]
    exact iso_r X.K X.P (π := Ψ₁) one_pos (.inl (.inl rc₁)) r₁ (X.K.cliff 1 l _ _ _ fM₁ lM (isRep_genericFibre g.rep).1 g.ss) f₁)
    hR₁ rR₁ (semisimple_of_irreducible₈ i1)
  exact (auto_iff X.K t1 hE).2 ⟨π₁, hk₁, .inl rπ₁, ((e0.mono (gal_anti lL)).symm.trans e1).trans e2⟩
theorem seed (H : T.HeckeCM) (Nm : T.Norm) (pt : PoitouTate) (hm : m.Prime) (h2 : m ≠ 2) (F E₀ N : Fld)
    (hF : TR F) (hE : ImaginaryQuadratic E₀) (fN : FiniteDimensional ℚ N) (le : F ⊔ E₀ ≤ N) : Seed (automorphicGaloisModel m) F E₀ N := by
  have := seed1 X S H Nm pt hm h2 F E₀ N hF hE fN le
  rwa [Nat.one_mul] at this
end AutomorphicRepresentationsGL
end
end
