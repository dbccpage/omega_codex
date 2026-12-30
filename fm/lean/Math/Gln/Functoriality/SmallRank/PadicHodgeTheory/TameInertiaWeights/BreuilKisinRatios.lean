import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.InertiaOnTilt
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.SesquilinearForm

open scoped Matrix TensorProduct NNReal
open PadicHodge PadicHodge.T AutomorphyLiftingStatement Matrix Topology

namespace LarsenPink.TameInertiaTriangularForm
variable {p : ℕ} [Fact p.Prime]

theorem root_iff {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (μ : k) :
    M.charpoly.IsRoot μ ↔ (M - μ • 1).det = 0 := by
  rw [Polynomial.IsRoot, eval_charpoly, ← neg_sub, det_neg, smul_one_eq_diagonal]; simp

section
variable {n : ℕ} {R R' S A k : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing A] [CommRing k]
theorem M1 (f : R →+* S) {A B : Matrix (Fin n) (Fin n) R} {x : R} (h : A * B = x • 1) :
    (B.map f)ᵀ * (A.map f)ᵀ = f x • 1 := by
  rw [← transpose_mul, ← Matrix.map_mul, h]
  ext a b; simp [one_apply, eq_comm]; split_ifs <;> simp
theorem M2 (T T' : R →+* S) (fr : S →+* S) (φ : R →+* R) (w : R' →+* R) (h : ∀ x, fr (T x) = T' (φ x))
    {Y : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin n) R'} (e : Y.map φ = Y * B.map w) :
    (Y.map T)ᵀ.map fr = (B.map (T'.comp w))ᵀ * (Y.map T')ᵀ := by
  have := congrArg (fun M => (M.map T')ᵀ) e
  simp only [Matrix.map_mul, transpose_mul] at this
  exact (Matrix.ext fun a b => h _).trans this
theorem M3 (T : R →+* S) (g : S →+* S) (σ : R →+* R) (j : A →+* R) (r : A →+* k) (c : k →+* S)
    (h : ∀ x, g (T x) = T (σ x)) (h' : ∀ x, T (j x) = c (r x)) {Y : Matrix (Fin n) (Fin n) R}
    {ρ : GL (Fin n) A} (e : ρ.val.map j * Y.map σ = Y) :
    (Y.map T)ᵀ.map g = (Y.map T)ᵀ * (ρ⁻¹.val.map r)ᵀ.map c := by
  have := congrArg (fun M => ((ρ⁻¹.val.map j * M).map T)ᵀ) e
  simp only [← mul_assoc, ← Matrix.map_mul, Units.inv_mul] at this
  simp only [Matrix.map_one _ (map_zero _) (map_one _), one_mul, Matrix.map_mul, transpose_mul] at this
  refine (Matrix.ext fun a b => h _).trans (this.trans ?_)
  congr 1; ext a b; exact h' _
end

theorem loc1 (hE : EmertonGeeBreuilKisinModules p) (F : TiltProperties p) {n h e : ℕ} {K E : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (OE E)} {π : Qp p}
    {g : Γ p} (hK : FiniteDimensional ℚ_[p] K) (hE' : FiniteDimensional ℚ_[p] E)
    (hKE : ∀ γ : Γ p, ∀ a ∈ K, γ a ∈ E)
    (cr : Crys K.fixingSubgroup fun g => GeneralLinearGroup.map (OE E).val.toRingHom (ρ g))
    (ht : ∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace K.fixingSubgroup
      (fun g => GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)) γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h)
    (hπ : IsUnif K π) (he : ‖π‖ ^ e = ‖(p : Qp p)‖) (hb : n * (e * h) + 1 < p)
    (hg : g ∈ K.fixingSubgroup) (a : Inert g)
    (gen : ∀ N : ℕ, N.Coprime p → ∀ z : Qp p, z ^ N = π → IsPrimitiveRoot (g z / z) N)
    {u : Fl p} (u1 : (u.untilt : ℂ_[p]) = π) (u2 : σF g u = u) {μ μ' : kl p}
    (h1 : (((ρ g)⁻¹.val.map (integersToResidueClosure E))ᵀ).charpoly.IsRoot μ)
    (h2 : (((ρ g)⁻¹.val.map (integersToResidueClosure E))ᵀ).charpoly.IsRoot μ') {c₀ : ℕ} (c0 : 0 < c₀) (c1 : c₀ ≤ n)
    (e' : μ ^ c₀ = μ' ^ c₀) : μ = μ' := by
  obtain ⟨Y, 𝒜, ℬ, y1, y2, y3, y4⟩ := hE n h K E ρ π u (ep p) hK hE' hKE cr ht hπ u1 F.ep.1 F.ep.2
  obtain ⟨U, y4, y5⟩ := y4 g hg
  have z : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (M : Matrix (Fin n) (Fin n) S),
      M * (1 + x • (0 : Matrix (Fin n) (Fin n) R)).map f = M := fun f x M => by simp
  rw [y5 u2] at y4
  replace y4 := y4.trans (z (coeffTensorMap _ ainfToWittTilt).toRingHom _ _)
  obtain ⟨c⟩ := exists_c F
  let ι := algebraMap (Fl p) (Cfl p)
  choose T hT using fun i : ℕ => exists_T (c.comp ((iterateFrobenius (kl p) p i).comp (integersToResidueClosure E)))
  simp only [RingHom.comp_apply, iterateFrobenius_def] at hT
  choose N N1 N2 using T5 hT
  have nu : aC F (ι u) = ‖π‖ := by rw [aC_alg, nF, u1, PadicComplex.norm_extends]
  let _ : NormedField (Cfl p) := (aC F).toNormedField
  have : IsUltrametricDist (Cfl p) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (aC_add F)
  let S : ℕ → OE E ⊗[ℤ_[p]] Ainf p →+* Cfl p := fun i => (T (i + 1)).comp (coeffTensorMap _ ainfToWittTilt).toRingHom
  let Z : ℕ → GL (Fin n) (Cfl p) := fun i => GeneralLinearGroup.mkOfDetNeZero (Y.val.map (T i))ᵀ (by
    rw [det_transpose]; exact (GeneralLinearGroup.map (T i) Y).det_ne_zero)
  have Zv : ∀ i, (Z i).val = (Y.val.map (T i))ᵀ := fun _ => rfl
  refine core1 (l := p) (u := ι u) (n₀ := e * h) c (c_one F c) (fun x hx => ?_) GaloisComparison.fin_order_kl
    ((aC F).pos_iff.1 (nu ▸ norm_pos_iff.2 hπ.2.1)) (nu.trans_lt hπ.2.2.1) Z
    (N₀ := ∏ ab : Fin n × Fin n, N (Y.val ab.1 ab.2)) (Finset.prod_pos fun _ _ => N1 _)
    (fun i => Units.ext ?_) (fun i => (𝒜.map (S i))ᵀ) (fun i => (ℬ.map (S i))ᵀ)
    (fun i => S i (1 ⊗ₜ (xi p ^ h))) (fun i => ?_) (fun i a b => T6 F (hT _) (by simp)
      ((aC_alg F u).symm.trans_lt (nu.trans_lt hπ.2.2.1)) _ (y1 b a))
    (fun i a b => T4 F (hT _) _) (fun i => ?_) (fun i => ?_) (σL g) (aC_σ F g) (c_fix F c a) (by rw [σL_alg, u2]) _ ?_
    (fun y N c z y0 x b d => gen_L F a hπ.2.1 gen y0 x (nu ▸ b) d) hb h1 h2 c0 c1 e'
  · obtain ⟨y, rfl⟩ := aC_int F hx
    obtain ⟨a, f, b, d⟩ := F.pi0 y
    obtain ⟨β, hβ⟩ := c_mem c _ f b d
    exact ⟨β, by rw [hβ, ← map_sub]; exact (aC_alg F _).trans_lt a⟩
  · ext a b
    obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem (fun ab : Fin n × Fin n => N (Y.val ab.1 ab.2))
      (Finset.mem_univ (b, a))
    rw [Zv, Zv, hj]; exact N2 _ _ _
  · exact M2 (T i) (T (i + 1)) _ (coeffTensorMap _ φW).toRingHom (coeffTensorMap _ ainfToWittTilt).toRingHom
      (T1 (hT i) (hT (i + 1)) fun a => by rw [pow_succ, pow_mul]) y2
  · exact M1 (S i) y3
  · change aC F (T _ (coeffTensorMap _ ainfToWittTilt _)) = aC F _ ^ _
    have : (xi p ^ h).coeff 0 = (-pb p) ^ h := by
      rw [← WittVector.constantCoeff_apply, map_pow, xi, map_sub, map_natCast]; simp
    rw [T3 (hT _), this, nu, pow_mul, he]
    simp only [map_one, one_pow, one_mul, map_pow]
    rw [aC_alg, F.neg, nF, F.pb, ← PadicComplex.norm_extends]; simp
  · exact M3 (T 0) _ (coeffTensorMap _ (σW g)).toRingHom (algebraMap _ _) (integersToResidueClosure E) c (T2 F (hT 0) a)
      (fun x => (hT 0 x 1).trans (by simp)) y4

theorem locRatio (hE : EmertonGeeBreuilKisinModules p) (F : TiltProperties p) : LocRatio p := by
  intro n h e K E ρ π g hK hE' hKE cr ht hπ he hb hg a gen μ μ' h1 h2 c c0 c1 e'
  have gπ : g π = π := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg π hπ.1
  obtain ⟨g', u, u1, u2, cl⟩ := limit g gπ hπ.2.2.1.le
  have val : ∀ x, ∃ n, (g ^ p ^ n) x = g' x := fun x => cl _ ((clopen_val x _).mem_nhds rfl)
  have hg' : g' ∈ K.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
    obtain ⟨n, hn⟩ := val x
    rw [← hn]; exact fix_pow ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx) _
  have a' : Inert g' := fun x hx => by
    obtain ⟨n, hn⟩ := val x
    rw [← hn]; exact Inert.pow a _ x hx
  have gen' : ∀ N : ℕ, N.Coprime p → ∀ z : Qp p, z ^ N = π → IsPrimitiveRoot (g' z / z) N := by
    intro N hN z hz
    obtain ⟨j, hj⟩ := val z
    have pr := gen N hN z hz
    have N0 : N ≠ 0 := by rintro rfl; exact (Fact.out : p.Prime).ne_one (by simpa using hN)
    have z0 : z ≠ 0 := by rintro rfl; exact hπ.2.1 (by rw [← hz, zero_pow N0])
    have : ∀ i : ℕ, (g ^ i) z = (g z / z) ^ i * z := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, Inert.fix a hN pr.pow_eq_one,
          pow_succ, mul_assoc, div_mul_cancel₀ _ z0]
    rw [← hj, this, mul_div_cancel_right₀ _ z0]
    exact pr.pow_of_coprime _ (hN.symm.pow_left j)
  let r : Γ p → GL (Fin n) (kl p) := fun δ => GeneralLinearGroup.map (integersToResidueClosure E) (ρ δ)
  have mul : ∀ x ∈ K.fixingSubgroup, ∀ y ∈ K.fixingSubgroup, ρ (x * y) = ρ x * ρ y := fun x a y b =>
    Units.ext (Matrix.map_injective (f := (OE E).val.toRingHom) Subtype.val_injective (by
      have := congrArg Units.val (cr.1.2.1 x a y b)
      rwa [← map_mul] at this))
  have pw : ∀ i : ℕ, r (g ^ (i + 1)) = r g ^ (i + 1) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ g, pow_succ (r g), ← ih]; simp only [r, mul _ (pow_mem hg _) _ hg, map_mul]
  obtain ⟨j, hj⟩ : ∃ j, r (g ^ p ^ j) = r g' := by
    have ct := cr.1.2.2.continuousAt (cr.1.1.mem_nhds hg')
    refine (cl {δ | ∀ a b, ‖((ρ δ).val a b : Qp p) - (ρ g').val a b‖ < 1} ?_).imp fun j hj => ?_
    · refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
      have := ((continuous_apply_apply a b).continuousAt.comp ct).eventually (Metric.ball_mem_nhds _ one_pos)
      exact this.mono fun δ x => by rwa [dist_eq_norm] at x
    · ext a b
      refine sub_eq_zero.1 ((map_sub (integersToResidueClosure E) _ _).symm.trans ?_)
      exact res_zero (hj a b)
  have key : ∀ ν : kl p, ((ρ g).val.map (integersToResidueClosure E)).charpoly.IsRoot ν → ν ≠ 0 ∧
      (((ρ g')⁻¹.val.map (integersToResidueClosure E))ᵀ).charpoly.IsRoot (ν ^ p ^ j)⁻¹ := fun ν x => by
    rw [root_iff] at x
    have ν0 : ν ≠ 0 := by rintro rfl; exact (r g).det_ne_zero (by
      rw [zero_smul, sub_zero] at x; exact x)
    refine ⟨ν0, ?_⟩
    have : D.IsMatrixEigenvalue (r g') (Units.mk0 ν ν0 ^ p ^ j) := by
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
      rw [← hj, hi, pw]
      obtain ⟨Q, hQ⟩ := ((Commute.one_right (r g).val).smul_right ν).sub_dvd_pow_sub_pow (i + 1)
      rw [_root_.smul_pow, one_pow] at hQ
      exact (congrArg det hQ).trans (by rw [det_mul]; exact mul_eq_zero_of_left x _)
    rw [charpoly_transpose, root_iff]
    have := this.inv
    rw [← map_inv, D.IsMatrixEigenvalue, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at this
    exact this
  have := loc1 hE F hK hE' hKE cr ht hπ he hb hg' a' gen' u1 u2 (key _ h1).2 (key _ h2).2 c0 c1 (by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm, pow_mul, pow_mul, e'])
  exact (iterateFrobenius (kl p) p j).injective (inv_injective this)

end LarsenPink.TameInertiaTriangularForm
