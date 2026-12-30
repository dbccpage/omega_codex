import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.RowModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.EfAuto.S1OffLatP
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble.L ArtinSoluble.L.Loc ArtinAllFields.Cx

section entries
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R]

def bR {L : PField p} [FiniteDimensional ℚ_[p] L] (𝒲 : Emb p L → Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R) :
    Module.Basis (∀ σ, (𝒲 σ).d) R (LocalMonoidModule.rows' 𝒲 k j).M := Pi.basisFun R _

theorem bR_eq_pi_single {L : PField p} [FiniteDimensional ℚ_[p] L] (𝒲 : Emb p L → Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R)
    (c : ∀ σ, (𝒲 σ).d) : bR 𝒲 k j c = Pi.single c 1 := Pi.basisFun_apply R _ c

theorem bR_repr_apply_eq_self {L : PField p} [FiniteDimensional ℚ_[p] L] (𝒲 : Emb p L → Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R)
    (y : (LocalMonoidModule.rows' 𝒲 k j).M) (a : ∀ σ, (𝒲 σ).d) : (bR 𝒲 k j).repr y a = y a := Pi.basisFun_repr R _ y a

theorem bR_repr_action_eq_epsO_mul_rho {L : PField p} [FiniteDimensional ℚ_[p] L] (𝒲 : Emb p L → Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R)
    (x : GL (Fin N) L) (a c : ∀ σ, (𝒲 σ).d) :
    (bR 𝒲 k j).repr ((LocalMonoidModule.rows' 𝒲 k j).A x (bR 𝒲 k j c)) a = j (normUnitPart (x.val.det ^ k)) * j (rho' 𝒲 x c a) := by
  rw [bR_eq_pi_single, bR_repr_apply_eq_self]
  change (j (normUnitPart (x.val.det ^ k)) • Matrix.vecMul (Pi.single c 1) ((rho' 𝒲 x).map j)) a = _
  rw [Matrix.single_one_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.map_apply]

def bA {L : PField p} [FiniteDimensional ℚ_[p] L] (𝒱 : Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R) :
    Module.Basis (Emb p L → 𝒱.d) R (LocalMonoidModule.rows 𝒱 k j).M := Pi.basisFun R _

theorem bA_repr_action_eq_epsO_mul_rho {L : PField p} [FiniteDimensional ℚ_[p] L] (𝒱 : Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R)
    (x : GL (Fin N) L) (a c : Emb p L → 𝒱.d) :
    (bA 𝒱 k j).repr ((LocalMonoidModule.rows 𝒱 k j).A x (bA 𝒱 k j c)) a = j (normUnitPart (x.val.det ^ k)) * j (rho' (fun _ => 𝒱) x c a) := by
  rw [show bA 𝒱 k j c = Pi.single c 1 from Pi.basisFun_apply R _ c,
    show ∀ y : (LocalMonoidModule.rows 𝒱 k j).M, (bA 𝒱 k j).repr y a = y a from fun y => Pi.basisFun_repr R _ y a]
  change (j (normUnitPart (x.val.det ^ k)) • Matrix.vecMul (Pi.single c 1) ((rho' (fun _ => 𝒱) x).map j)) a = _
  rw [Matrix.single_one_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.map_apply]

def rowModuleRepBasis (V : Places p K) (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N) (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) :
    Module.Basis (∀ u, ∀ σ, (𝒲 u σ).d) R (V.rep fun u => LocalMonoidModule.rows' (𝒲 u) (k u) (j u)) :=
  Basis.piTensorProduct fun u => bR (𝒲 u) (k u) (j u)

theorem rowModuleRepBasis_repr (V : Places p K) (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N) (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R)
    (g : V.J N) (a c : ∀ u, ∀ σ, (𝒲 u σ).d) :
    (rowModuleRepBasis V 𝒲 k j).repr ((V.rep fun u => LocalMonoidModule.rows' (𝒲 u) (k u) (j u)).ρ g (rowModuleRepBasis V 𝒲 k j c)) a =
      ∏ u, j u (normUnitPart ((V.loc u g.1⁻¹).val.det ^ k u)) * j u (rho' (𝒲 u) (V.loc u g.1⁻¹) (c u) (a u)) := by
  rw [rep_apply_of (act_rows' V 𝒲 k j), rowModuleRepBasis, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  exact Finset.prod_congr rfl fun u _ => bR_repr_action_eq_epsO_mul_rho (𝒲 u) (k u) (j u) _ (a u) (c u)

def algebraicModuleRepBasis (V : Places p K) (𝒱 : Weight N) (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) :
    Module.Basis (∀ u, Emb p (V.𝒦 u) → 𝒱.d) R (V.rep (V.alg 𝒱 k j)) :=
  Basis.piTensorProduct fun u => bA 𝒱 (k u) (j u)

theorem algebraicModuleRepBasis_repr (V : Places p K) (𝒱 : Weight N) (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R)
    (g : V.J N) (a c : ∀ u, Emb p (V.𝒦 u) → 𝒱.d) :
    (algebraicModuleRepBasis V 𝒱 k j).repr ((V.rep (V.alg 𝒱 k j)).ρ g (algebraicModuleRepBasis V 𝒱 k j c)) a =
      ∏ u, j u (normUnitPart ((V.loc u g.1⁻¹).val.det ^ k u)) * j u (rho' (fun _ => 𝒱) (V.loc u g.1⁻¹) (c u) (a u)) := by
  rw [rep_apply_of (act_alg V 𝒱 k j), algebraicModuleRepBasis, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  exact Finset.prod_congr rfl fun u _ => bA_repr_action_eq_epsO_mul_rho 𝒱 (k u) (j u) _ (a u) (c u)
end entries

section iota
variable {p N : ℕ} [Fact p.Prime] {L : PField p} [FiniteDimensional ℚ_[p] L]

theorem eps_iota (ι : PadicAlgCl p ≃+* ℂ) (j : NormalClosureIntegers L →+* ℂ) (hj : ∀ a, j a = ι a) {x : GL (Fin N) L} (hx : x ∈ iwahoriSubgroup₈ L N)
    (k : ℤ) : j (normUnitPart (x.val.det ^ k)) = ∏ τ : Emb p L, ι (τ x.val.det) ^ k := by
  rw [hj, normUnitPart_eq_prod_of_norm_eq_one (by rw [norm_zpow, show ‖x.val.det‖ = 1 from (mem_iwahori_iff₆.1 hx).1.2, one_zpow]), map_prod]
  exact Finset.prod_congr rfl fun τ _ => by rw [map_zpow₀, map_zpow₀]

theorem coe_rho_entry (𝒲 : Emb p L → Weight N) {x : GL (Fin N) L} (int : x ∈ intg L N) (σ : Emb p L) (c a : ∀ σ, (𝒲 σ).d) :
    (((𝒲 σ).ρ (x.val.map (integralEmbedding σ)) (c σ) (a σ) : NormalClosureIntegers L) : PadicAlgCl p) =
      MvPolynomial.eval₂ (Int.castRingHom (PadicAlgCl p)) (fun ij : Fin N × Fin N => σ (x ij.1 ij.2)) ((𝒲 σ).poly (c σ) (a σ)) := by
  change (NormalClosureIntegers L).subtype (evalMat (x.val.map (integralEmbedding σ)) ((𝒲 σ).poly (c σ) (a σ))) = _
  rw [evalMat, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
  congr 1
  funext ij
  exact coe_integralEmbedding σ (mem_integral_iff_norm_le_one.1 int ij.1 ij.2)

theorem rho'_iota (ι : PadicAlgCl p ≃+* ℂ) (j : NormalClosureIntegers L →+* ℂ) (hj : ∀ a, j a = ι a) (𝒲 : Emb p L → Weight N)
    {x : GL (Fin N) L} (int : x ∈ intg L N) (c a : ∀ σ, (𝒲 σ).d) :
    j (rho' 𝒲 x c a) = ∏ σ, MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij : Fin N × Fin N => ι (σ (x ij.1 ij.2)))
      ((𝒲 σ).poly (c σ) (a σ)) := by
  rw [hj]
  simp only [rho', Matrix.of_apply]
  rw [show (((∏ σ, (𝒲 σ).ρ (x.val.map (integralEmbedding σ)) (c σ) (a σ) : NormalClosureIntegers L)) : PadicAlgCl p) =
      ∏ σ, (((𝒲 σ).ρ (x.val.map (integralEmbedding σ)) (c σ) (a σ) : NormalClosureIntegers L) : PadicAlgCl p) from map_prod (NormalClosureIntegers L).subtype _ _, map_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [coe_rho_entry 𝒲 int σ c a]
  exact (MvPolynomial.hom_eval₂ _ _ (ι : PadicAlgCl p →+* ℂ) _).trans
    (congrArg (fun f => MvPolynomial.eval₂ f (fun ij : Fin N × Fin N => ι (σ (x ij.1 ij.2))) ((𝒲 σ).poly (c σ) (a σ)))
      (RingHom.ext_int _ _))
end iota

theorem eval₂_smul_homog {τ S : Type} [CommRing S] {φ : MvPolynomial τ ℤ} {n : ℕ} (hφ : φ.IsHomogeneous n)
    (f : ℤ →+* S) (c : S) (y : τ → S) :
    MvPolynomial.eval₂ f (fun i => c * y i) φ = c ^ n * MvPolynomial.eval₂ f y φ := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have := hφ (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_one] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem inv_val_eq {A : Type} [CommRing A] {n : ℕ} (g : GL (Fin n) A) : (g⁻¹).val = (g⁻¹).val.det • g.val.adjugate := by
  have h1 : g.val.adjugate * g.val = g.val.det • 1 := Matrix.adjugate_mul _
  have h2 : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h3 : (g⁻¹).val.det * g.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  calc (g⁻¹).val = ((g⁻¹).val.det * g.val.det) • (g⁻¹).val := by rw [h3, one_smul]
    _ = (g⁻¹).val.det • ((g.val.det • 1) * (g⁻¹).val) := by rw [smul_mul_assoc, one_mul, mul_smul]
    _ = (g⁻¹).val.det • g.val.adjugate := by rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_one]

theorem det_inv_map {A F : Type} [CommRing A] [Field F] {n : ℕ} (s : A →+* F) (g : GL (Fin n) A) :
    s (g⁻¹).val.det = (s g.val.det)⁻¹ := by
  have h3 : (g⁻¹).val.det * g.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, h3, map_one])

section LocalInverse₂
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K]

theorem loc_inv_entry (V : Places p K) (u : V.ι) (σ : Emb p (V.𝒦 u)) (g : GA K N) (i j : Fin N) :
    σ ((V.loc u g⁻¹).val i j) = (σ (V.π u g.val.det))⁻¹ * σ (V.π u (g.val.adjugate i j)) := by
  have e : (V.loc u g⁻¹).val i j = V.π u ((g⁻¹).val i j) := rfl
  rw [e, inv_val_eq g, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul]
  congr 1
  exact det_inv_map ((σ : V.𝒦 u →+* PadicAlgCl p).comp (V.π u)) g

theorem loc_inv_det (V : Places p K) (u : V.ι) (σ : Emb p (V.𝒦 u)) (g : GA K N) :
    σ (V.loc u g⁻¹).val.det = (σ (V.π u g.val.det))⁻¹ := by
  have e : (V.loc u g⁻¹).val.det = V.π u (g⁻¹).val.det := (RingHom.map_det (V.π u) _).symm
  rw [e]
  exact det_inv_map ((σ : V.𝒦 u →+* PadicAlgCl p).comp (V.π u)) g

theorem factor_iota (V : Places p K) (u : V.ι) (𝒲 : Emb p (V.𝒦 u) → Weight N) (k : ℤ) (ι : PadicAlgCl p ≃+* ℂ)
    (j : NormalClosureIntegers (V.𝒦 u) →+* ℂ) (hj : ∀ a, j a = ι a) (g : GA K N) (hg : V.loc u g⁻¹ ∈ iwahoriSubgroup₈ _ N) (c a : ∀ σ, (𝒲 σ).d) :
    j (normUnitPart ((V.loc u g⁻¹).val.det ^ k)) * j (rho' 𝒲 (V.loc u g⁻¹) c a) =
      (∏ τ : Emb p (V.𝒦 u), ι (τ (V.π u g.val.det)) ^ (-k)) *
        ∏ σ, (ι (σ (V.π u g.val.det)))⁻¹ ^ (∑ i, (𝒲 σ).hw i) *
          MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij : Fin N × Fin N => ι (σ (V.π u (g.val.adjugate ij.1 ij.2))))
            ((𝒲 σ).poly (c σ) (a σ)) := by
  rw [eps_iota ι j hj hg, rho'_iota ι j hj 𝒲 (mon_le (iwahori_le_monoid hg)) c a]
  congr 1
  · refine Finset.prod_congr rfl fun τ _ => ?_
    rw [loc_inv_det, map_inv₀, inv_zpow']
  · refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [loc_inv_entry, map_mul, map_inv₀]
    exact eval₂_smul_homog ((𝒲 σ).homog (c σ) (a σ)) _ _ _
end LocalInverse₂

section polys
def variableMatrix {m N : ℕ} (i : Fin m) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin m × Fin N × Fin N) ℂ) :=
  Matrix.of fun a b => MvPolynomial.X (i, a, b)

theorem eval_variableMatrix_det {m N : ℕ} {A : Type} [CommRing A] (s : Fin m → A →+* ℂ) (g : Matrix (Fin N) (Fin N) A) (i : Fin m) :
    MvPolynomial.eval (fun z : Fin m × Fin N × Fin N => s z.1 (g z.2.1 z.2.2)) (variableMatrix i).det = s i g.det := by
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  simp [variableMatrix]

theorem eval_variableMatrix_adj {m N : ℕ} {A : Type} [CommRing A] (s : Fin m → A →+* ℂ) (g : Matrix (Fin N) (Fin N) A) (i : Fin m)
    (a b : Fin N) :
    MvPolynomial.eval (fun z : Fin m × Fin N × Fin N => s z.1 (g z.2.1 z.2.2)) ((variableMatrix i).adjugate a b) = s i (g.adjugate a b) := by
  have h1 := congrFun₂ (RingHom.map_adjugate (MvPolynomial.eval (fun z : Fin m × Fin N × Fin N => s z.1 (g z.2.1 z.2.2))) (variableMatrix i)) a b
  have h2 := congrFun₂ (RingHom.map_adjugate (s i) g) a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h1 h2
  rw [h1, h2]
  congr 1
  ext a b
  simp [variableMatrix]
end polys

section tensEntry
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R]

def tensorRepBasis (V₁ V₂ : Places p K) (𝒲 : ∀ u, Emb p (V₁.𝒦 u) → Weight N) (k₁ : V₁.ι → ℤ) (j₁ : ∀ u, NormalClosureIntegers (V₁.𝒦 u) →+* R)
    (𝒱 : Weight N) (k₂ : V₂.ι → ℤ) (j₂ : ∀ u, NormalClosureIntegers (V₂.𝒦 u) →+* R) :
    Module.Basis ((∀ u, ∀ σ, (𝒲 u σ).d) × (∀ u, Emb p (V₂.𝒦 u) → 𝒱.d)) R
      (tens (T₁ := V₁.set) (T₂ := V₂.set) (V₁.rep fun u => LocalMonoidModule.rows' (𝒲 u) (k₁ u) (j₁ u)) (V₂.rep (V₂.alg 𝒱 k₂ j₂))) :=
  (rowModuleRepBasis V₁ 𝒲 k₁ j₁).tensorProduct (algebraicModuleRepBasis V₂ 𝒱 k₂ j₂)

theorem tensorRepBasis_repr (V₁ V₂ : Places p K) (𝒲 : ∀ u, Emb p (V₁.𝒦 u) → Weight N) (k₁ : V₁.ι → ℤ)
    (j₁ : ∀ u, NormalClosureIntegers (V₁.𝒦 u) →+* R) (𝒱 : Weight N) (k₂ : V₂.ι → ℤ) (j₂ : ∀ u, NormalClosureIntegers (V₂.𝒦 u) →+* R)
    (g : grp V₁.set V₂.set (V₁.J N) (V₂.J N)) (a c : (∀ u, ∀ σ, (𝒲 u σ).d) × (∀ u, Emb p (V₂.𝒦 u) → 𝒱.d)) :
    (tensorRepBasis V₁ V₂ 𝒲 k₁ j₁ 𝒱 k₂ j₂).repr ((tens (T₁ := V₁.set) (T₂ := V₂.set) (V₁.rep fun u => LocalMonoidModule.rows' (𝒲 u) (k₁ u) (j₁ u))
      (V₂.rep (V₂.alg 𝒱 k₂ j₂))).ρ g (tensorRepBasis V₁ V₂ 𝒲 k₁ j₁ 𝒱 k₂ j₂ c)) a =
      (algebraicModuleRepBasis V₂ 𝒱 k₂ j₂).repr ((V₂.rep (V₂.alg 𝒱 k₂ j₂)).ρ (p₂ g) (algebraicModuleRepBasis V₂ 𝒱 k₂ j₂ c.2)) a.2 *
        (rowModuleRepBasis V₁ 𝒲 k₁ j₁).repr ((V₁.rep fun u => LocalMonoidModule.rows' (𝒲 u) (k₁ u) (j₁ u)).ρ (p₁ g) (rowModuleRepBasis V₁ 𝒲 k₁ j₁ c.1)) a.1 := by
  unfold tensorRepBasis
  erw [Module.Basis.tensorProduct_apply', tens_ρ, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
end tensEntry

section partG
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K]

theorem pi_part (V : Places p K) (T : Set (Pl K)) (u : V.ι) (hu : V.pl u ∈ T) (g : GA K N) :
    (part T g).val.map (V.π u) = g.val.map (V.π u) :=
  congrArg Units.val (show V.loc u (part T g) = V.loc u g by rw [Places.loc_part, if_pos hu])

theorem pi_det_part (V : Places p K) (T : Set (Pl K)) (u : V.ι) (hu : V.pl u ∈ T) (g : GA K N) :
    V.π u (part T g).val.det = V.π u g.val.det := by
  rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, pi_part V T u hu g]

theorem pi_adj_part (V : Places p K) (T : Set (Pl K)) (u : V.ι) (hu : V.pl u ∈ T) (g : GA K N) (i j : Fin N) :
    V.π u ((part T g).val.adjugate i j) = V.π u (g.val.adjugate i j) := by
  have h1 := congrFun₂ (RingHom.map_adjugate (V.π u) (part T g).val) i j
  have h2 := congrFun₂ (RingHom.map_adjugate (V.π u) g.val) i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h1 h2
  rw [h1, h2, pi_part V T u hu g]

theorem loc_inv_mem (V : Places p K) (g : V.J N) (u : V.ι) : V.loc u g.1⁻¹ ∈ iwahoriSubgroup₈ _ N := by
  rw [map_inv]; exact inv_mem (V.loc_J g u)
end partG

section factorG
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K]

theorem s_ne_zero (V : Places p K) (u : V.ι) (τ : Emb p (V.𝒦 u)) (ι : PadicAlgCl p ≃+* ℂ) (G : GA K N) :
    ι (τ (V.π u G.val.det)) ≠ 0 := by
  have h : IsUnit G.val.det := (Matrix.isUnit_iff_isUnit_det _).1 G.isUnit
  exact (((h.map (V.π u)).map τ).map ι).ne_zero

theorem factor_G (V : Places p K) (T : Set (Pl K)) (u : V.ι) (hu : V.pl u ∈ T) (𝒲 : Emb p (V.𝒦 u) → Weight N) (k : ℤ)
    (ι : PadicAlgCl p ≃+* ℂ) (j : NormalClosureIntegers (V.𝒦 u) →+* ℂ) (hj : ∀ a, j a = ι a) (G : GA K N)
    (hg : V.loc u (part T G)⁻¹ ∈ iwahoriSubgroup₈ _ N) (c a : ∀ σ, (𝒲 σ).d) :
    j (normUnitPart ((V.loc u (part T G)⁻¹).val.det ^ k)) * j (rho' 𝒲 (V.loc u (part T G)⁻¹) c a) =
      ∏ τ : Emb p (V.𝒦 u), ι (τ (V.π u G.val.det)) ^ (-(k + ((∑ i, (𝒲 τ).hw i : ℕ) : ℤ))) *
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij : Fin N × Fin N => ι (τ (V.π u (G.val.adjugate ij.1 ij.2))))
          ((𝒲 τ).poly (c τ) (a τ)) := by
  rw [factor_iota V u 𝒲 k ι j hj (part T G) hg c a]
  simp only [pi_det_part V T u hu G, pi_adj_part V T u hu G]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hs := s_ne_zero V u τ ι G
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hs, neg_add]
end factorG

theorem eval_eval₂_int {σ' τ : Type} (ev : σ' → ℂ) (f : τ → MvPolynomial σ' ℂ) (φ : MvPolynomial τ ℤ) :
    MvPolynomial.eval ev (MvPolynomial.eval₂ (Int.castRingHom _) f φ) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => MvPolynomial.eval ev (f i)) φ := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem combine (s Q : ℂ) (hs : s ≠ 0) (e : ℤ) (K : ℕ) (hK : e ≤ K) :
    s ^ (-e) * Q * s ^ K = s ^ (K - e).toNat * Q := by
  rw [mul_right_comm, ← zpow_natCast s K, ← zpow_add₀ hs, ← zpow_natCast s (K - e).toNat,
    Int.toNat_of_nonneg (by omega), neg_add_eq_sub]

section main
variable {p : ℕ} [Fact p.Prime]

theorem algAt {D : Setting p} (𝔫 : Sh.Num D.K) [NeZero D.N] (V₁ V₂ : Places p 𝔫.K)
    (𝒲 : ∀ u, Emb p (V₁.𝒦 u) → Weight D.N) (k₁ : V₁.ι → ℤ) (𝒱 : Weight D.N) (k₂ : V₂.ι → ℤ)
    (ι : PadicAlgCl p ≃+* ℂ) (j₁ : ∀ u, NormalClosureIntegers (V₁.𝒦 u) →+* ℂ) (j₂ : ∀ u, NormalClosureIntegers (V₂.𝒦 u) →+* ℂ)
    (hj₁ : ∀ u a, j₁ u a = ι a) (hj₂ : ∀ u a, j₂ u a = ι a) :
    ArtinAllFieldsProofs.EfAuto.AlgAt 𝔫 ι (grp V₁.set V₂.set (V₁.J D.N) (V₂.J D.N))
      (tens (V₁.rep fun u => LocalMonoidModule.rows' (𝒲 u) (k₁ u) (j₁ u)) (V₂.rep (V₂.alg 𝒱 k₂ j₂))) := by
  classical
  let Sig := (Σ u : V₁.ι, Emb p (V₁.𝒦 u)) ⊕ (Σ u : V₂.ι, Emb p (V₂.𝒦 u))
  let sig : Sig → (ArtinSoluble.Z.K.Af 𝔫.K →+* PadicAlgCl p) :=
    Sum.elim (fun x => (x.2 : V₁.𝒦 x.1 →+* PadicAlgCl p).comp (V₁.π x.1))
      (fun x => (x.2 : V₂.𝒦 x.1 →+* PadicAlgCl p).comp (V₂.π x.1))
  let e : Sig → ℤ := Sum.elim (fun x => k₁ x.1 + ((∑ i, (𝒲 x.1 x.2).hw i : ℕ) : ℤ))
    (fun x => k₂ x.1 + ((∑ i, 𝒱.hw i : ℕ) : ℤ))
  let K : ℕ := ∑ x, (e x).toNat
  have hK (x : Sig) : e x ≤ K := (Int.self_le_toNat (e x)).trans (by
    exact_mod_cast Finset.single_le_sum (f := fun x => (e x).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
  let eS := Fintype.equivFin Sig
  let b0 := tensorRepBasis V₁ V₂ 𝒲 k₁ j₁ 𝒱 k₂ j₂
  let eI := Fintype.equivFin ((∀ u, ∀ σ, (𝒲 u σ).d) × (∀ u, Emb p (V₂.𝒦 u) → 𝒱.d))
  refine ⟨Module.Finite.of_basis b0, Fintype.card Sig, _, K, fun i => sig (eS.symm i), b0.reindex eI,
    fun a c => ∏ x : Sig, (variableMatrix (N := D.N) (eS x)).det ^ (K - e x).toNat *
      Sum.elim (fun y : Σ u : V₁.ι, Emb p (V₁.𝒦 u) => MvPolynomial.eval₂ (Int.castRingHom _)
          (fun ij : Fin D.N × Fin D.N => (variableMatrix (eS (Sum.inl y))).adjugate ij.1 ij.2) ((𝒲 y.1 y.2).poly ((eI.symm c).1 y.1 y.2) ((eI.symm a).1 y.1 y.2)))
        (fun y : Σ u : V₂.ι, Emb p (V₂.𝒦 u) => MvPolynomial.eval₂ (Int.castRingHom _)
          (fun ij : Fin D.N × Fin D.N => (variableMatrix (eS (Sum.inr y))).adjugate ij.1 ij.2) (𝒱.poly ((eI.symm c).2 y.1 y.2) ((eI.symm a).2 y.1 y.2))) x,
    fun i => ?_, fun G a c => ?_⟩
  · have key : ∀ x : Sig, Continuous (sig x) := by
      rintro (x | x)
      · exact (x.2.toLinearMap.continuous_of_finiteDimensional).comp (V₁.cont x.1)
      · exact (x.2.toLinearMap.continuous_of_finiteDimensional).comp (V₂.cont x.1)
    exact key _
  · have hd (x : Sig) : MvPolynomial.eval (fun z : Fin (Fintype.card Sig) × Fin D.N × Fin D.N => ι (sig (eS.symm z.1) (G.1.val z.2.1 z.2.2)))
        (variableMatrix (N := D.N) (eS x)).det = ι (sig x G.1.val.det) := by
      simpa using eval_variableMatrix_det (fun i => (ι : PadicAlgCl p →+* ℂ).comp (sig (eS.symm i))) G.1.val (eS x)
    have ha (x : Sig) (i j : Fin D.N) : MvPolynomial.eval (fun z : Fin (Fintype.card Sig) × Fin D.N × Fin D.N => ι (sig (eS.symm z.1) (G.1.val z.2.1 z.2.2)))
        ((variableMatrix (N := D.N) (eS x)).adjugate i j) = ι (sig x (G.1.val.adjugate i j)) := by
      simpa using eval_variableMatrix_adj (fun i => (ι : PadicAlgCl p →+* ℂ).comp (sig (eS.symm i))) G.1.val (eS x) i j
    rw [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
    rw [tensorRepBasis_repr V₁ V₂ 𝒲 k₁ j₁ 𝒱 k₂ j₂ G (eI.symm a) (eI.symm c), algebraicModuleRepBasis_repr, rowModuleRepBasis_repr]
    simp only [coe_p₁, coe_p₂]
    rw [Finset.prod_congr rfl fun u _ => factor_G V₂ V₂.set u ⟨u, rfl⟩ (fun _ => 𝒱) (k₂ u) ι (j₂ u) (hj₂ u) G.1 (loc_inv_mem V₂ (p₂ G) u) _ _,
      Finset.prod_congr rfl fun u _ => factor_G V₁ V₁.set u ⟨u, rfl⟩ (𝒲 u) (k₁ u) ι (j₁ u) (hj₁ u) G.1 (loc_inv_mem V₁ (p₁ G) u) _ _]
    rw [Equiv.prod_comp eS.symm (fun x => ι (sig x G.1.val.det))]
    let t : Sig → ℂ := Sum.elim
      (fun y => ι (y.2 (V₁.π y.1 G.1.val.det)) ^ (-(k₁ y.1 + ((∑ i, (𝒲 y.1 y.2).hw i : ℕ) : ℤ))) *
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij : Fin D.N × Fin D.N => ι (y.2 (V₁.π y.1 (G.1.val.adjugate ij.1 ij.2))))
          ((𝒲 y.1 y.2).poly ((eI.symm c).1 y.1 y.2) ((eI.symm a).1 y.1 y.2)))
      (fun y => ι (y.2 (V₂.π y.1 G.1.val.det)) ^ (-(k₂ y.1 + ((∑ i, 𝒱.hw i : ℕ) : ℤ))) *
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij : Fin D.N × Fin D.N => ι (y.2 (V₂.π y.1 (G.1.val.adjugate ij.1 ij.2))))
          (𝒱.poly ((eI.symm c).2 y.1 y.2) ((eI.symm a).2 y.1 y.2)))
    have hr (x : Sig) : MvPolynomial.eval (fun z : Fin (Fintype.card Sig) × Fin D.N × Fin D.N => ι (sig (eS.symm z.1) (G.1.val z.2.1 z.2.2)))
        ((variableMatrix (N := D.N) (eS x)).det ^ (K - e x).toNat *
          Sum.elim (fun y : Σ u : V₁.ι, Emb p (V₁.𝒦 u) => MvPolynomial.eval₂ (Int.castRingHom _)
              (fun ij : Fin D.N × Fin D.N => (variableMatrix (eS (Sum.inl y))).adjugate ij.1 ij.2) ((𝒲 y.1 y.2).poly ((eI.symm c).1 y.1 y.2) ((eI.symm a).1 y.1 y.2)))
            (fun y : Σ u : V₂.ι, Emb p (V₂.𝒦 u) => MvPolynomial.eval₂ (Int.castRingHom _)
              (fun ij : Fin D.N × Fin D.N => (variableMatrix (eS (Sum.inr y))).adjugate ij.1 ij.2) (𝒱.poly ((eI.symm c).2 y.1 y.2) ((eI.symm a).2 y.1 y.2))) x) =
        t x * ι (sig x G.1.val.det) ^ K := by
      rcases x with ⟨u, τ⟩ | ⟨u, τ⟩
      · simp only [map_mul, map_pow, hd, Sum.elim_inl, eval_eval₂_int, ha]
        exact (combine _ _ (s_ne_zero V₁ u τ ι G.1) (e (Sum.inl ⟨u, τ⟩)) K (hK _)).symm
      · simp only [map_mul, map_pow, hd, Sum.elim_inr, eval_eval₂_int, ha]
        exact (combine _ _ (s_ne_zero V₂ u τ ι G.1) (e (Sum.inr ⟨u, τ⟩)) K (hK _)).symm
    rw [map_prod, Finset.prod_congr rfl fun x _ => hr x, Finset.prod_mul_distrib, Finset.prod_pow,
      Fintype.prod_sum_type t, Fintype.prod_sigma, Fintype.prod_sigma]
    simp only [t, Sum.elim_inl, Sum.elim_inr]
    ring
end main

end ArtinAllFieldsProofs.EfAuto.S1OffLatP
