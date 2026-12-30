import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.LocalEigenvalues
import Gln.Functoriality.Statements.Assembly.LocalGlobal.WeilDeligneOperations
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLift
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.FactorisationConductorStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredients
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.SatakeParameters
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.FrobeniusEigenvalues
import Gln.Functoriality.Statements.Assembly.LocalGlobal.InductionUniqueness
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.TransferUniqueness
section
open Matrix Polynomial Finset
open scoped Classical
noncomputable section
namespace CompletedLFunctionTheory.FrobeniusEigenvalues
open LocalCorrespondence LocalCorrespondence.LF
open TransferCuspidality.R.LocalFrobeniusEigenvalues (EigAt)
variable {x : LocalCorrespondence.LF} {n l : ℕ}

theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := rfl
theorem deg_inv (a : x.W) : deg a⁻¹ = - deg a := rfl

theorem rho_one {V : WD x n} (h : V.Unr) {w : x.W} (hw : deg w = 0) : V.ρ w = 1 := by
  refine Matrix.mulVec_injective (funext fun a => ?_)
  have m : a ∈ V.inv := by rw [h.2]; trivial
  have e := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m w) hw
  have e2 : (V.ρ w - 1) *ᵥ a = 0 := e
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at e2
  rw [e2, Matrix.one_mulVec]

theorem eq_of_span {S : Set (Fin l → ℂ)} (hS : Submodule.span ℂ S = ⊤) {A B : LocalCorrespondence.Mat l} (h : ∀ a ∈ S, A *ᵥ a = B *ᵥ a) : A = B := by
  have : A.mulVecLin = B.mulVecLin := LinearMap.ext_on hS fun a ha => h a ha
  exact Matrix.mulVec_injective (funext fun a => LinearMap.congr_fun this a)

theorem unr_of (U : WD x l) {S : Set (Fin l → ℂ)} (hS : Submodule.span ℂ S = ⊤) (hN : ∀ a ∈ S, U.N *ᵥ a = 0)
    (hρ : ∀ w : x.W, deg w = 0 → ∀ a ∈ S, U.ρ w *ᵥ a = a) : U.Unr := by
  refine ⟨eq_of_span hS fun a ha => by rw [hN a ha, Matrix.zero_mulVec], ?_⟩
  refine eq_top_iff.2 fun a _ => ?_
  refine (Submodule.mem_iInf _).2 fun w => (Submodule.mem_iInf _).2 fun hw => ?_
  have : U.ρ w = 1 := eq_of_span hS fun a ha => by rw [hρ w hw a ha, Matrix.one_mulVec]
  show (U.ρ w - 1) *ᵥ a = 0
  rw [this, sub_self, Matrix.zero_mulVec]

theorem roots_basis {M ι : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [Module.Free ℂ M] [Fintype ι]
    (T : M →ₗ[ℂ] M) (b : Module.Basis ι ℂ M) (c : ι → ℂ) (h : ∀ i, T (b i) = c i • b i) :
    T.charpoly.roots = Finset.univ.val.map c := by
  have e : LinearMap.toMatrix b b T = diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply, h j, map_smul, Module.Basis.repr_self]
    by_cases q : i = j
    · subst q; simp
    · simp [q]
  have d : (diagonal c).charpoly = ∏ i, (X - C (c i)) := by
    have m : charmatrix (diagonal c) = diagonal fun i => X - C (c i) := by
      ext i j
      by_cases q : i = j
      · subst q; simp
      · simp [q]
    rw [Matrix.charpoly, m, det_diagonal]
  rw [← LinearMap.charpoly_toMatrix T b, e, d]
  have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map c)
  rw [Multiset.map_map] at this
  exact this

theorem roots_span {ι : Type} [Fintype ι] (g : LocalCorrespondence.Mat l) (u : ι → Fin l → ℂ) (c : ι → ℂ) (hc : Fintype.card ι = l)
    (hs : Submodule.span ℂ (Set.range u) = ⊤) (h : ∀ i, g *ᵥ u i = c i • u i) : g.charpoly.roots = Finset.univ.val.map c := by
  let b := basisOfTopLeSpanOfCardEqFinrank u hs.ge (by simpa using hc)
  have := roots_basis g.toLin' b c fun i => by simpa [b] using h i
  rwa [Matrix.charpoly_toLin'] at this

theorem exists_eigenbasis_of_isSemisimple₂ (g : LocalCorrespondence.Mat n) (h : Module.End.IsSemisimple g.mulVecLin) :
    ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (μ : Fin n → ℂ), ∀ i, g *ᵥ b i = μ i • b i := by
  have top : ⨆ μ, Module.End.eigenspace g.mulVecLin μ = ⊤ := by
    have := Module.End.iSup_maxGenEigenspace_eq_top g.mulVecLin
    simpa [h.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using this
  let s : Set (Fin n → ℂ) := {v | ∃ μ : ℂ, g.mulVecLin v = μ • v}
  have hs : ⊤ ≤ Submodule.span ℂ s := by
    rw [← top]
    exact iSup_le fun μ v hv => Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.1 hv⟩
  let b0 := Module.Basis.ofSpan hs
  let b := b0.reindex (b0.indexEquiv (Pi.basisFun ℂ (Fin n)))
  have hb : ∀ i, ∃ μ : ℂ, g.mulVecLin (b i) = μ • b i := fun i => by
    have : b i ∈ s := Module.Basis.ofSpan_subset hs ⟨(b0.indexEquiv (Pi.basisFun ℂ (Fin n))).symm i, by simp [b, b0]⟩
    exact this
  choose μ hμ using hb
  exact ⟨b, μ, hμ⟩

theorem rootsB {g : LocalCorrespondence.Mat n} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {μ : Fin n → ℂ} (h : ∀ i, g *ᵥ b i = μ i • b i) :
    g.charpoly.roots = Finset.univ.val.map μ :=
  roots_span g b μ (by simp) b.span_eq h

def cS {ι : Type} (c : ι → ℂ) : Sym2 ι → ℂ := Sym2.lift ⟨fun i j => c i * c j, fun _ _ => mul_comm _ _⟩

theorem sym2_list {ι : Type} (c : ι → ℂ) (L : List ι) :
    ((L.sym2 : List (Sym2 ι)) : Multiset (Sym2 ι)).map (cS c) = CyclicBaseChange.sym2 ((L : Multiset ι).map c) := by
  induction L with
  | nil => simp [CyclicBaseChange.sym2, CyclicBaseChange.exteriorSquareProducts, List.sym2, Multiset.powersetCard_zero_right]
  | cons a L ih =>
    have e : CyclicBaseChange.sym2 (((a :: L : List ι) : Multiset ι).map c) =
        (c a * c a) ::ₘ ((L : Multiset ι).map fun y => c a * c y) + CyclicBaseChange.sym2 ((L : Multiset ι).map c) := by
      rw [← Multiset.cons_coe, Multiset.map_cons]
      simp only [CyclicBaseChange.sym2, CyclicBaseChange.exteriorSquareProducts, Multiset.map_cons, Multiset.powersetCard_cons, Multiset.map_add, Multiset.map_map,
        Multiset.powersetCard_one, Function.comp_def, Multiset.prod_cons, Multiset.prod_singleton, sq]
      rw [Multiset.cons_add, Multiset.cons_add]
      congr 1
      abel
    rw [e, ← ih]
    simp only [List.sym2, List.map_cons, ← Multiset.coe_add, Multiset.map_add, Multiset.map_coe, List.map_map, Function.comp_def]
    simp [cS, Multiset.cons_coe]

theorem sym2_univ (c : Fin n → ℂ) : (Finset.univ : Finset (Sym2 (Fin n))).val.map (cS c) = CyclicBaseChange.sym2 (Finset.univ.val.map c) := by
  have e : (Finset.univ : Finset (Sym2 (Fin n))).val = (Finset.univ : Finset (Fin n)).val.sym2 := by
    rw [← Finset.sym2_univ]; rfl
  rw [e]
  obtain ⟨L, hL⟩ := Quot.exists_rep (Finset.univ : Finset (Fin n)).val
  rw [← hL]
  exact sym2_list c L

theorem eigenvalues_symmetricSquare (V : WD x n) (U : WD x l) (h : CompletedLFunctionResults.IsSymSquareWeilDeligne V U) (m : Multiset ℂ) (e : EigAt V m) : EigAt U (CyclicBaseChange.sym2 m) := by
  obtain ⟨hl, t, ts, ht⟩ := h
  refine ⟨unr_of U ts ?_ ?_, fun Φ hΦ => ?_⟩
  · rintro _ ⟨a, b, rfl⟩
    rw [(ht a b).2.1, e.1.1]
    simp
  · rintro w hw _ ⟨a, b, rfl⟩
    rw [(ht a b).2.2 w, rho_one e.1 hw]
    simp
  · obtain ⟨b, μ, hb⟩ := exists_eigenbasis_of_isSemisimple₂ (V.ρ Φ) (V.ss Φ)
    have hm : Finset.univ.val.map μ = m := (rootsB hb).symm.trans (e.2 Φ hΦ)
    subst hm
    rw [← sym2_univ]
    let u : Sym2 (Fin n) → Fin l → ℂ := Sym2.lift ⟨fun i j => t (b i) (b j), fun i j => (ht _ _).1⟩
    refine roots_span _ u _ (by rw [Sym2.card, Fintype.card_fin, hl]) ?_ fun z => ?_
    · refine eq_top_iff.2 (ts.ge.trans (Submodule.span_le.2 ?_))
      rintro _ ⟨a, a', rfl⟩
      have ha : a = ∑ i, b.repr a i • b i := (b.sum_repr a).symm
      have ha' : a' = ∑ i, b.repr a' i • b i := (b.sum_repr a').symm
      rw [ha, ha']
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (f := u) s(j, i))))
    · induction z using Sym2.ind with
      | _ i j =>
        show U.ρ Φ *ᵥ t (b i) (b j) = (μ i * μ j) • t (b i) (b j)
        rw [(ht _ _).2.2 Φ, hb, hb]
        simp [smul_smul, mul_comm]

end CompletedLFunctionTheory.FrobeniusEigenvalues
end
end
section
open Matrix Polynomial Finset
open scoped Classical
noncomputable section
namespace CompletedLFunctionTheory.FrobeniusEigenvalues
open LocalCorrespondence LocalCorrespondence.LF TotallyRealAndCMFunctoriality WeilDeligneDictionary.WeilDeligneSymmetricPower WeilDeligneDictionary.WeilDeligneOperationsUnique
open TransferCuspidality.R.LocalFrobeniusEigenvalues (EigAt)
variable {x : LocalCorrespondence.LF} {n l k : ℕ}

theorem eig_iso {V U : WD x n} (h : V.Iso U) {c : Multiset ℂ} (e : EigAt V c) : EigAt U c := by
  obtain ⟨X, hN, hρ⟩ := h
  have key : ∀ A B : LocalCorrespondence.Mat n, A * X.val = X.val * B → A = X.val * B * (X⁻¹).val := fun A B q => by
    rw [← q, mul_assoc, Units.mul_inv, mul_one]
  have h0 : U.N = 0 := by
    rw [key _ _ hN, e.1.1]; simp
  have h1 : ∀ w : x.W, deg w = 0 → U.ρ w = 1 := fun w hw => by
    rw [key _ _ (hρ w), rho_one e.1 hw, mul_one, Units.mul_inv]
  refine ⟨unr_of U Submodule.span_univ (fun a _ => by rw [h0, Matrix.zero_mulVec])
    (fun w hw a _ => by rw [h1 w hw, Matrix.one_mulVec]), fun Φ hΦ => ?_⟩
  rw [key _ _ (hρ Φ), Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  exact e.2 Φ hΦ

theorem roots_diag (μ : Fin l → ℂ) : (diagonal μ).charpoly.roots = Finset.univ.val.map μ := by
  refine roots_span _ (Pi.basisFun ℂ (Fin l)) μ (by simp) ?_ fun i => ?_
  · simp
  · ext j
    by_cases q : j = i
    · subst q; simp [Matrix.mulVec_diagonal]
    · simp [Matrix.mulVec_diagonal, q]

theorem roots_conj {P Q : LocalCorrespondence.Mat l} (h : Q * P = 1) (μ : Fin l → ℂ) : (P * diagonal μ * Q).charpoly.roots = Finset.univ.val.map μ := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.mul_assoc Q, ← mul_assoc Q, h, one_mul, roots_diag]

theorem range_map (m : ℕ) (g : ℕ → ℂ) : (Multiset.range m).map g = Finset.univ.val.map fun j : Fin m => g j := by
  have e : (Finset.univ : Finset (Fin m)).val.map Fin.val = Multiset.range m :=
    (Multiset.Nodup.ext (Multiset.Nodup.map Fin.val_injective Finset.univ.nodup) (Multiset.nodup_range m)).2 fun a => by
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Multiset.mem_range]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  rw [← e, Multiset.map_map]
  rfl

theorem rev_map (g : ℕ → ℂ) : (Multiset.range (k + 1)).map (fun j => g (k - j)) = (Multiset.range (k + 1)).map g := by
  rw [range_map, range_map]
  have e := Multiset.map_univ_val_equiv (Fin.revPerm (n := k + 1))
  conv_rhs => rw [← e]
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
  congr 1
  omega

theorem pair_cases {a b c d : ℂ} (h : ({a, b} : Multiset ℂ) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [Multiset.insert_eq_cons, Multiset.cons_eq_cons, Multiset.singleton_inj] at h
  rcases h with h | ⟨-, cs, h1, h2⟩
  · exact .inl h
  · have c0 : cs = 0 := Multiset.card_eq_zero.1 (by simpa using (congrArg Multiset.card h1).symm)
    subst c0
    exact .inr ⟨(Multiset.singleton_inj.1 h2).symm, Multiset.singleton_inj.1 h1⟩

theorem symAt (V : WD x 2) (U : WD x (k + 1)) (h : V.IsSym k U) (a b : ℂ) (e : EigAt V {a, b}) :
    EigAt U ((Multiset.range (k + 1)).map fun j => a ^ (k - j) * b ^ j) := by
  refine eig_iso (iso_sym h) ⟨unr_of _ Submodule.span_univ (fun c _ => ?_) (fun w hw c _ => ?_), fun Φ hΦ => ?_⟩
  · have z : symPowerDerivation k (0 : LocalCorrespondence.Mat 2) = 0 := by
      ext i j
      simp [symPowerDerivation]
    rw [symPowerWeilDeligne_monodromy, e.1.1, z, Matrix.zero_mulVec]
  · rw [symPowerWeilDeligne_rho, rho_one e.1 hw, symPowerMatrix_one, Matrix.one_mulVec]
  · obtain ⟨P, Q, μ, h1, h2, hg⟩ := diag2 (V.ρ Φ) (V.ss Φ)
    have r := e.2 Φ hΦ
    rw [hg, roots_conj h2] at r
    have r2 : ({μ 0, μ 1} : Multiset ℂ) = {a, b} := r
    have a2 : symPowerMatrix k Q * symPowerMatrix k P = 1 := by rw [← symPowerMatrix_mul, h2, symPowerMatrix_one]
    rw [symPowerWeilDeligne_rho, hg, symPowerMatrix_mul, symPowerMatrix_mul, symPowerMatrix_diagonal, roots_conj a2]
    rcases pair_cases r2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (range_map (k + 1) fun j => μ 0 ^ (k - j) * μ 1 ^ j).symm
    · refine (range_map (k + 1) fun j => μ 0 ^ (k - j) * μ 1 ^ j).symm.trans
        ((rev_map fun j => μ 0 ^ (k - j) * μ 1 ^ j).symm.trans (Multiset.map_congr rfl fun j hj => ?_))
      have hj' : j ≤ k := Nat.lt_succ_iff.1 (Multiset.mem_range.1 hj)
      rw [Nat.sub_sub_self hj', mul_comm]

theorem pairs_univ (μ : Fin n → ℂ) : CyclicBaseChange.pairs (· / ·) (Finset.univ.val.map μ) (Finset.univ.val.map μ) =
    (Finset.univ : Finset (Fin n × Fin n)).val.map fun p => μ p.1 / μ p.2 := by
  rw [← Finset.univ_product_univ, Finset.product_val]
  show _ = (((Finset.univ : Finset (Fin n)).val).bind fun a => (Finset.univ : Finset (Fin n)).val.map (Prod.mk a)).map _
  rw [Multiset.map_bind]
  simp [CyclicBaseChange.pairs, Multiset.bind_map, Function.comp_def]

theorem adjRoots (A Ai : LocalCorrespondence.Mat n) (hA : A * Ai = 1) (hA' : Ai * A = 1) (hn : 0 < n) (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (μ : Fin n → ℂ)
    (hb : ∀ i, A *ᵥ b i = μ i • b i) (j : (Fin l → ℂ) →ₗ[ℂ] LocalCorrespondence.Mat n) (ji : Function.Injective j)
    (jr : ∀ X, X ∈ LinearMap.range j ↔ X.trace = 0) (g : LocalCorrespondence.Mat l) (jg : ∀ a, j (g *ᵥ a) * A = A * j a) :
    g.charpoly.roots = (CyclicBaseChange.pairs (· / ·) (Finset.univ.val.map μ) (Finset.univ.val.map μ)).erase 1 := by
  let E := Pi.basisFun ℂ (Fin n)
  let P : LocalCorrespondence.Mat n := E.toMatrix b
  let Q : LocalCorrespondence.Mat n := b.toMatrix E
  have h1 : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip E b
  have h2 : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b E
  have h3 : A * P = P * diagonal μ := by
    ext i j
    have e := congrFun (hb j) i
    simp only [Pi.smul_apply, smul_eq_mul] at e
    have e2 : ∀ i j, P i j = b j i := fun i j => by simp [P, E, Module.Basis.toMatrix_apply]
    rw [mul_diagonal, e2, mul_comm, ← e]
    simp only [Matrix.mul_apply, mulVec, dotProduct, e2]
  have h4 : Q * A = diagonal μ * Q := by
    calc Q * A = Q * A * (P * Q) := by rw [h1, mul_one]
      _ = Q * (A * P) * Q := by simp only [mul_assoc]
      _ = diagonal μ * Q := by rw [h3, ← mul_assoc Q, h2, one_mul]
  have hμ : ∀ i, μ i ≠ 0 := fun i q => by
    have e : diagonal μ * (Q * Ai * P) = 1 := by
      rw [← mul_assoc, ← mul_assoc, ← h4, mul_assoc Q, hA, mul_one, h2]
    have := congrFun (congrFun e i) i
    simp [q] at this
  have h5 : Ai * P = P * diagonal μ⁻¹ := by
    have d : diagonal μ * diagonal μ⁻¹ = (1 : LocalCorrespondence.Mat n) := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg _ (funext fun i => mul_inv_cancel₀ (hμ i))
    calc Ai * P = Ai * P * (diagonal μ * diagonal μ⁻¹) := by rw [d, mul_one]
      _ = Ai * (P * diagonal μ) * diagonal μ⁻¹ := by simp only [mul_assoc]
      _ = P * diagonal μ⁻¹ := by rw [← h3, ← mul_assoc, hA', one_mul]
  let J : ((Fin l → ℂ) × ℂ) →ₗ[ℂ] LocalCorrespondence.Mat n :=
    (LinearMap.mulLeft ℂ Q) ∘ₗ (LinearMap.mulRight ℂ P) ∘ₗ (j.coprod (LinearMap.toSpanSingleton ℂ _ 1))
  have Jd : ∀ a z, J (a, z) = Q * ((j a + z • 1) * P) := fun a z => by
    simp [J, LinearMap.toSpanSingleton_apply]
  have tj : ∀ a, (j a).trace = 0 := fun a => (jr _).1 ⟨a, rfl⟩
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have back : ∀ Y : LocalCorrespondence.Mat n, P * (Q * (Y * P)) * Q = Y := fun Y => by
    calc P * (Q * (Y * P)) * Q = (P * Q) * Y * (P * Q) := by simp only [mul_assoc]
      _ = Y := by rw [h1, one_mul, mul_one]
  have inj : Function.Injective J := (injective_iff_map_eq_zero J).2 fun ⟨a, z⟩ q => by
    rw [Jd] at q
    have y : j a + z • (1 : LocalCorrespondence.Mat n) = 0 := by
      rw [← back (j a + z • 1), q]
      simp
    have t := congrArg Matrix.trace y
    simp only [trace_add, tj, trace_smul, trace_one, Fintype.card_fin, zero_add, trace_zero, smul_eq_mul, mul_eq_zero, n0, or_false] at t
    subst t
    have : j a = 0 := by simpa using y
    have : a = 0 := ji (by rw [this, map_zero])
    simp [this]
  have surj : Function.Surjective J := fun X => by
    obtain ⟨a, ha⟩ := (jr (P * X * Q - ((P * X * Q).trace / n) • 1)).2 (by
      simp only [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp
      ring)
    refine ⟨(a, (P * X * Q).trace / n), ?_⟩
    rw [Jd, ha, sub_add_cancel]
    calc Q * (P * X * Q * P) = (Q * P) * X * (Q * P) := by simp only [mul_assoc]
      _ = X := by rw [h2, one_mul, mul_one]
  let Je := LinearEquiv.ofBijective J ⟨inj, surj⟩
  let T : ((Fin l → ℂ) × ℂ) →ₗ[ℂ] ((Fin l → ℂ) × ℂ) := g.toLin'.prodMap 1
  have key : ∀ y, J (T y) = diagonal μ * J y * diagonal μ⁻¹ := fun ⟨a, z⟩ => by
    have e : j (g *ᵥ a) = A * j a * Ai := by
      rw [← jg a, mul_assoc, hA, mul_one]
    have T1 : T (a, z) = (g *ᵥ a, z) := by simp [T]
    rw [T1, Jd, Jd, e]
    have e2 : A * (j a + z • 1) * Ai = A * j a * Ai + z • 1 := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hA]
    calc Q * ((A * j a * Ai + z • 1) * P) = Q * (A * (j a + z • 1) * Ai) * P := by rw [e2]; simp only [mul_assoc]
      _ = (Q * A) * (j a + z • 1) * (Ai * P) := by simp only [mul_assoc]
      _ = (diagonal μ * Q) * (j a + z • 1) * (P * diagonal μ⁻¹) := by rw [h4, h5]
      _ = _ := by simp only [mul_assoc]
  let B := (Matrix.stdBasis ℂ (Fin n) (Fin n)).map Je.symm
  have hT : ∀ p : Fin n × Fin n, T (B p) = (μ p.1 / μ p.2) • B p := fun p => by
    apply inj
    have e : J (B p) = Matrix.stdBasis ℂ (Fin n) (Fin n) p := Je.apply_symm_apply _
    rw [key, map_smul, e]
    obtain ⟨p1, p2⟩ := p
    rw [Matrix.stdBasis_eq_single]
    ext r s
    by_cases q : r = p1 ∧ s = p2
    · obtain ⟨rfl, rfl⟩ := q
      simp [mul_diagonal, div_eq_mul_inv]
    · have z : (Matrix.single p1 p2 (1 : ℂ)) r s = 0 := by
        rw [Matrix.single_apply, if_neg fun w => q ⟨w.1.symm, w.2.symm⟩]
      rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, z]
      simp
  have r := roots_basis T B _ hT
  have cp : T.charpoly = g.charpoly * (X - C 1) := by
    rw [LinearMap.charpoly_prodMap, Matrix.charpoly_toLin', LinearMap.charpoly_one]
    simp
  rw [cp, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic g).ne_zero (X_sub_C_ne_zero 1)), roots_X_sub_C] at r
  rw [pairs_univ, ← r, Multiset.add_comm, Multiset.singleton_add, Multiset.erase_cons_head]

theorem adjAt (V : WD x n) (U : WD x l) (h : CompletedLFunctionResults.IsAdjointWeilDeligne V U) (hn : 0 < n) (m : Multiset ℂ) (e : EigAt V m) :
    EigAt U ((CyclicBaseChange.pairs (· / ·) m m).erase 1) := by
  obtain ⟨j, ji, jr, jc⟩ := h
  refine ⟨unr_of U Submodule.span_univ (fun a _ => ji ?_) (fun w hw a _ => ji ?_), fun Φ hΦ => ?_⟩
  · rw [(jc a).1, e.1.1, map_zero]; simp
  · have := (jc a).2 w
    rwa [rho_one e.1 hw, mul_one, one_mul] at this
  · obtain ⟨b, μ, hb⟩ := exists_eigenbasis_of_isSemisimple₂ (V.ρ Φ) (V.ss Φ)
    have hm : Finset.univ.val.map μ = m := (rootsB hb).symm.trans (e.2 Φ hΦ)
    subst hm
    exact adjRoots (V.ρ Φ) (V.ρ Φ⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one]) hn b μ hb j ji jr _
      fun a => (jc a).2 Φ

end CompletedLFunctionTheory.FrobeniusEigenvalues
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open RamanujanSelberg (satR)
open AdmissibleField.In (IndFin ResFin)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsRepresentationOfModelCuspForm AutomorphicHypotheses)
open WeilDeligneDictionary (FinPar ptOf)
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults
open LocalCorrespondence (lf)
open SymmetricPowerDeduction.Loc (parameterDim)
namespace FrobeniusEigenvalues
section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem famFin (kit : AutomorphicHypotheses) (σ : k ≃+* K) (χ : Fam K n) :
    ∃ χ₀ : TotallyRealAndCMFunctoriality.Fam k, ∀ v, FinPar σ v (χ.fin v) (χ₀.fin (plE σ v)) := by
  have h : ∀ u : AdelicSymplecticBasics.Pl k, ∃ p : WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u), ∀ (v : RamanujanSelberg.Pl K) (e : plE σ v = u), FinPar σ v (χ.fin v) (e.symm ▸ p : WeilDeligneTheory.Par (WeilDeligneTheory.ptV k (plE σ v))) := fun u => by
    obtain ⟨v, rfl⟩ := (plE σ).surjective u
    obtain ⟨p, hp⟩ := ((kit.df.ex k K σ v n).2 (χ.fin v)).1
    refine ⟨p, fun v' e => ?_⟩
    obtain rfl := (plE σ).injective e
    exact hp
  choose p hp using h
  exact ⟨⟨p, fun _ => 0, fun _ => 0⟩, fun v => hp _ v rfl⟩

theorem sat_frob (σ : k ≃+* K) {χ : Fam K n} {χ₀ : TotallyRealAndCMFunctoriality.Fam k} (h : ∀ v, FinPar σ v (χ.fin v) (χ₀.fin (plE σ v)))
    {b : RamanujanSelberg.Pl K → Multiset ℂ} (hb : HasFrobeniusEigenvalues χ b) : IsSatakeFrobeniusEigenvalueFamily σ χ₀ b :=
  hb.mono fun v p => (TransferCuspidality.R.LocalFrobeniusEigenvalues.eigAt σ v _ _ (h v) (b v)).1 p

theorem frob_sat (σ : k ≃+* K) {χ : Fam K n} {χ₀ : TotallyRealAndCMFunctoriality.Fam k} (h : ∀ v, FinPar σ v (χ.fin v) (χ₀.fin (plE σ v)))
    {b : RamanujanSelberg.Pl K → Multiset ℂ} (hb : IsSatakeFrobeniusEigenvalueFamily σ χ₀ b) : HasFrobeniusEigenvalues χ b :=
  hb.mono fun v p => (TransferCuspidality.R.LocalFrobeniusEigenvalues.eigAt σ v _ _ (h v) (b v)).2 p
end
section
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

theorem exists_automorphic_frobenius_of_formal (kit : AutomorphicHypotheses) (xk : TransferCuspidality.CuspidalityInputs) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] (n : ℕ) (ψ : Fam F n)
    (hf : AutomorphicRepresentation.Formal rec ψ {0}) : ∃ b, HasFrobeniusEigenvalues ψ b ∧ TransferCuspidality.Aut b := by
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  obtain ⟨r, m, ρ', x, ⟨hS, hE⟩, hx⟩ := hf
  have hc : ∀ i, (ρ' i).Cuspidal := by
    obtain ⟨φ, h, -⟩ := hS
    exact fun i => (h i).1
  have hu : ∀ i, (ρ' i).Unitary := fun i => TransferCuspidality.R.ParameterFrobeniusEigenvalues.unitary_of_exponent_zero _ (by have := hE i; rwa [show x i = 0 from hx i] at this)
  choose π L using fun i => (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ (m i)).1 (ρ' i) (hc i)
  have S := (AutomorphicRepComparison.formalSumModelLifting_holds kit a ε rec hL k F σ).2.2 n ψ r m ρ' π L hS
  have cm := (AutomorphicRepComparison.unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion kit xk.jacquetShalikaCriterion₂).1
  have hs : ∀ i, IsSatakeFrobeniusEigenvalueFamily σ (famC (π i)) fun v => satR (π i) (plE σ v) := fun i =>
    AutomorphicRepComparison.TransferCuspidality₂.sat_of cm hL σ (L i) ⟨(L i).cusp, hu i, CompletedLFunctionTheory.MatchedContragredients.sats (L i)⟩
  have hb : IsSatakeFrobeniusEigenvalueFamily σ (sumParameterFamily fun i => famC (π i)) (∑ i, fun v => satR (π i) (plE σ v)) := by
    filter_upwards [Filter.eventually_all.2 hs] with v h
    refine ⟨(TransferCuspidality.R.LocalEigenvalueOperations.unrSum _).2 fun i => (h i).1, ?_⟩
    rw [Finset.sum_apply]
    show SymmetricPowerDeduction.Loc.sat (∑ i, (famC (π i)).fin (plE σ v)) = _
    rw [TransferCuspidality.R.LocalEigenvalueOperations.satSum]
    exact Finset.sum_congr rfl fun i _ => (h i).2
  have hI : IsSumOfCuspidalParameters (sumParameterFamily fun i => famC (π i)) n {0} :=
    ⟨r, m, π, fun _ => 0, S.1, fun i => ⟨(hc i).1, AutomorphicRepComparison.TransferCuspidality₂.exp_zero (L i) (hu i), rfl⟩, rfl⟩
  exact ⟨_, frob_sat σ S.2.1 hb, ((cm a ε rec hL k F σ).2 _ n _ hI hb).1⟩

variable {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem frobenius_restriction_baseChange (kit : AutomorphicHypotheses) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) {n : ℕ}
    (φ : Fam F n) (ψ : Fam K n) (b : RamanujanSelberg.Pl F → Multiset ℂ) (hb : HasFrobeniusEigenvalues φ b) (hr : φ.Res ψ) : HasFrobeniusEigenvalues ψ (TransferCuspidality.bc K b) := by
  obtain ⟨φ₀, hφ⟩ := famFin kit s φ
  choose u hu using Cv.under_ex (K := K) h s σ c
  have hF : ResFin h φ₀ (Cv.restrictedFamily h u φ₀) := fun v w o => by
    obtain rfl := Cv.over_uniq o (hu w)
    rfl
  have hd : ∀ v, parameterDim (φ₀.fin v) = n := fun v => by
    obtain ⟨v, rfl⟩ := (plE s).surjective v
    exact (((kit.df.ex f F s v n).2 (φ.fin v)).2 _ (hφ v)).1
  have hψ : ∀ w, FinPar σ w (ψ.fin w) ((Cv.restrictedFamily h u φ₀).fin (plE σ w)) := fun w => by
    obtain ⟨U, hU⟩ := (kit.df.ex k K σ w n).1 _
      (((kit.df.dim.2.2 f k F K h s σ c).2 _ (plE σ w) _ (hu _)).trans (hd _))
    obtain ⟨e, he⟩ := (kit.df.ext F K).1 w
    have R := kit.df.res f k F K h s σ c φ₀.fin (Cv.restrictedFamily h u φ₀).fin hF _ w e n (φ.fin _) U he (hφ _) hU
    have I := AutomorphicRepComparison.TransferUniqueness₂.fin_res e (WeilDeligneDictionary.imExists _ _ e) (V₁ := φ.fin _) ⟨1, by simp, by simp⟩ R (hr.1 _ w e he)
    exact (((kit.df.ex k K σ w n).2 U).2 _ hU).2.2 _ |>.2 I
  exact frob_sat σ hψ ((AutomorphicRepComparison.satakeInductionBaseChange_holds f k F K h s σ c).2 _ _ b hF (sat_frob s hφ hb))

theorem frobenius_induction_automorphicInduction (kit : AutomorphicHypotheses) (cv : InducedFamilyParameterComparison) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) {n : ℕ} (π : Rep K n) (φ : Fam K n) (ψ : Fam F (n * Module.finrank F K))
    (b : RamanujanSelberg.Pl K → Multiset ℂ) (hc : π.Cuspidal) (hr : π.Rec rec φ) (hb : HasFrobeniusEigenvalues φ b) (hi : φ.Ind ψ) : HasFrobeniusEigenvalues ψ (TransferCuspidality.automorphicInductionSatake F b) := by
  obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ n).1 π hc
  have hφ := (L.rc φ).1 hr
  obtain ⟨ψ₀, fψ, hI, -⟩ := (cv f k F K h s σ c).1 n φ _ ψ hφ hi
  exact frob_sat s fψ.1 ((AutomorphicRepComparison.satakeInductionBaseChange_holds f k F K h s σ c).1 _ _ b hI (sat_frob σ hφ.1 hb))
end
end FrobeniusEigenvalues
theorem frobeniusOperationsReduction_holds : FrobeniusOperationsReduction := by
  intro kit xk sl dd cv a ε rec hL F _ _
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  refine ⟨fun n π φ b hr hs => hs.mono fun v p => ?_, fun n ψ hf => FrobeniusEigenvalues.exists_automorphic_frobenius_of_formal kit xk hL F n ψ hf,
    fun j φ ψ α β hf hs => hf.mono fun v p => FrobeniusEigenvalues.symAt (φ.fin v) (ψ.fin v) (hs.1 v) _ _ p,
    fun n φ b hb => ⟨fun n' φ' b' ψ hb' ht => (hb.and hb').mono fun v p =>
        TransferCuspidality.R.LocalEigenvalueOperations.tenAt kit σ v _ _ _ (ht.1 v) _ _ p.1 p.2,
      fun l ψ hn ha => hb.mono fun v p => FrobeniusEigenvalues.adjAt _ _ (ha.1 v) hn _ p,
      fun l ψ hs => hb.mono fun v p => FrobeniusEigenvalues.eigenvalues_symmetricSquare _ _ (hs.1 v) _ p⟩,
    fun K _ _ _ n => ?_⟩
  · have S := sl a ε rec hL F n π φ hr.1 v
    exact ⟨S.1.2 ⟨_, p⟩, S.2 _ p⟩
  · obtain ⟨f, k', _, _, h, s, σ', c⟩ := AutomorphicRepComparison.models.2.1 F K
    exact ⟨fun φ ψ b hb hr => FrobeniusEigenvalues.frobenius_restriction_baseChange kit h s σ' c φ ψ b hb hr,
      fun π φ ψ b hc hr hb hi => FrobeniusEigenvalues.frobenius_induction_automorphicInduction kit cv hL h s σ' c π φ ψ b hc hr hb hi⟩
end CompletedLFunctionTheory
end
end
