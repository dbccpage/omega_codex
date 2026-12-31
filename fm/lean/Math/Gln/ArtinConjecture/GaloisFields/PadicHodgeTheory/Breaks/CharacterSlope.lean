import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.RankOneSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.b1_b11
open PadicHodge
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

def ch (ψ : Γ p → (Qp p)ˣ) : LRep p 1 := dgL fun _ : Fin 1 => ψ

def uv (χ : LRep p 1) (g : Γ p) : (Qp p)ˣ := Matrix.GeneralLinearGroup.det (χ g)

theorem coe_uv_eq_entry (χ : LRep p 1) (g : Γ p) : (uv χ g : Qp p) = (χ g).val 0 0 := by
  simp [uv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique]

theorem character_val_apply (ψ : Γ p → (Qp p)ˣ) (g : Γ p) (i j : Fin 1) : (ch ψ g).val i j = ψ g := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [ch, dgL]

theorem ch_uv_eq_self (χ : LRep p 1) : ch (uv χ) = χ := by
  funext g; ext i j
  rw [character_val_apply, coe_uv_eq_entry, Subsingleton.elim i 0, Subsingleton.elim j 0]

theorem isWeilDeligne_congr₂ {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} {r N} (h : IsWeilDeligneRepOf H ρ r N)
    (e : ∀ g ∈ H, ρ' g = ρ g) : IsWeilDeligneRepOf H ρ' r N := by
  have := ((local_admissibility_laws p).res n H H ρ ρ' 1 1 h.1.1 (fun g hg => by simpa using hg)
    (fun g hg => by simpa using e g hg)).2.2.2.2 r N h
  simpa using this

theorem act_character_apply_zero_zero (ψ : Γ p → (Qp p)ˣ) (g : Γ p) (W : Matrix (Fin 1) (Fin 1) (Qp p ⊗[ℤ_[p]] Bst p)) :
    act σS (ch ψ) g W 0 0 = algebraMap (Qp p) _ (ψ g) * algClosureTensorMap (σS g) (W 0 0) := by
  simp [act, Matrix.mul_apply, ch, dgL]

theorem wd_diag {d : ℕ} {H : Subgroup (Γ p)} (ψ : Fin d → Γ p → (Qp p)ˣ)
    (r : Fin d → Γ p → Matrix (Fin 1) (Fin 1) (Qp p)) (hr : ∀ k, IsWeilDeligneRepOf H (ch (ψ k)) (r k) 0)
    (hrep : IsRepL H (dgL ψ)) : IsWeilDeligneRepOf H (dgL ψ) (fun g => Matrix.diagonal fun k => r k g 0 0) 0 := by
  choose H' W hop hle hinv hN hfr using fun k => (hr k).2
  let w : Fin d → (Qp p ⊗[ℤ_[p]] Bst p)ˣ := fun k => Matrix.GeneralLinearGroup.det (W k)
  have hw : ∀ k, (w k : Qp p ⊗[ℤ_[p]] Bst p) = (W k).val 0 0 := fun k => by
    simp [w, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique]
  have e1 : ∀ k, ∀ g ∈ H' k, algebraMap (Qp p) _ (ψ k g) * algClosureTensorMap (σS g) (w k : Qp p ⊗[ℤ_[p]] Bst p) = w k :=
    fun k g hg => by rw [hw, ← act_character_apply_zero_zero]; exact congrFun (congrFun (hinv k g hg) 0) 0
  have e2 : ∀ k, BstMonodromy.baseChange (Qp p) (w k : Qp p ⊗[ℤ_[p]] Bst p) = 0 := fun k => by
    have := congrFun (congrFun (hN k) 0) 0
    simpa [hw] using this
  have z : ∀ b, (⇑(algClosureTensorMap (R := ℤ_[p]) (B := Bst p) φS))^[b] (0 : Qp p ⊗[ℤ_[p]] Bst p) = 0 := fun b => Function.iterate_fixed (map_zero _) b
  have e3 : ∀ k, ∀ g ∈ H, ∀ a b, Deg g a b →
      (⇑(algClosureTensorMap (R := ℤ_[p]) (B := Bst p) φS))^[b] (algebraMap (Qp p) _ (ψ k g) * algClosureTensorMap (σS g) (w k : Qp p ⊗[ℤ_[p]] Bst p)) =
        (⇑(algClosureTensorMap (R := ℤ_[p]) (B := Bst p) φS))^[a] (w k) * algebraMap (Qp p) _ (r k g 0 0) := fun k g hg a b hd => by
    have := congrFun (congrFun (hfr k g hg a b hd) 0) 0
    rw [Matrix.map_apply, act_character_apply_zero_zero, ← hw] at this
    simpa [Matrix.mul_apply, hw] using this
  let WW : GL (Fin d) (Qp p ⊗[ℤ_[p]] Bst p) :=
    ⟨Matrix.diagonal fun k => (w k : _), Matrix.diagonal fun k => ((w k)⁻¹ : (Qp p ⊗[ℤ_[p]] Bst p)ˣ),
      by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
  have ad : ∀ g, act σS (dgL ψ) g WW.val =
      Matrix.diagonal fun k => algebraMap (Qp p) _ (ψ k g) * algClosureTensorMap (σS g) (w k : Qp p ⊗[ℤ_[p]] Bst p) := fun g => by
    simp [act, WW, dgL, Matrix.diagonal_map, Matrix.diagonal_mul_diagonal]
  refine ⟨hrep, H ⊓ ⨅ k, H' k, WW, ?_, inf_le_left, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hrep.1.inter (isOpen_iInter_of_finite fun k => hop k)
  · intro g hg
    rw [ad]
    have hg' : ∀ k, g ∈ H' k := fun k => (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hg).2) k
    exact congrArg Matrix.diagonal (funext fun k => e1 k g (hg' k))
  · simp only [WW, Matrix.map_zero, map_zero, Matrix.mul_zero]
    rw [Matrix.diagonal_map (map_zero _)]
    simp [e2]
  · intro g hg a b hd
    rw [ad, Matrix.diagonal_map (z b)]
    simp only [WW]
    rw [Matrix.diagonal_map (z a), Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun k => e3 k g hg a b hd)

theorem roots_eq {d : ℕ} {H : Subgroup (Γ p)} (ψ : Fin d → Γ p → (Qp p)ˣ)
    (r₀ : Fin d → Γ p → Matrix (Fin 1) (Fin 1) (Qp p)) (hr₀ : ∀ k, IsWeilDeligneRepOf H (ch (ψ k)) (r₀ k) 0)
    (hrep : IsRepL H (dgL ψ)) {r : Γ p → Matrix (Fin d) (Fin d) (Qp p)} {N : Matrix (Fin d) (Fin d) (Qp p)}
    (h : IsWeilDeligneRepOf H (dgL ψ) r N) {γ : Γ p} (hγ : γ ∈ H) {a b : ℕ} (hd : Deg γ a b) :
    (r γ).charpoly.roots = Finset.univ.val.map fun k => r₀ k γ 0 0 := by
  obtain ⟨Y, -, hY⟩ := SemistableCompatibility.weilDeligne_unique_up_to_conjugacy d H (dgL ψ) _ 0 r N (wd_diag ψ r₀ hr₀ hrep) h
  have e := hY γ hγ ⟨a, b, hd⟩
  have : r γ = Y.val * (Matrix.diagonal fun k => r₀ k γ 0 0) * Y⁻¹.val := by
    rw [← e, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [this, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Y.inv_mul, Matrix.one_mul, Matrix.charpoly_diagonal,
    Finset.prod_eq_multiset_prod]
  rw [show (Finset.univ.val.map fun k => Polynomial.X - Polynomial.C (r₀ k γ 0 0)) =
    (Finset.univ.val.map fun k => r₀ k γ 0 0).map fun x => Polynomial.X - Polynomial.C x by
      rw [Multiset.map_map]; rfl]
  exact Polynomial.roots_multiset_prod_X_sub_C _

theorem norm_p : ‖((p : ℕ) : Qp p)‖ = (p : ℝ)⁻¹ := by
  rw [show ((p : ℕ) : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) by simp, PadicAlgCl.norm_extends,
    Padic.norm_p]

theorem fin_one_matrix_pow_apply₂ (A : Matrix (Fin 1) (Fin 1) (Qp p)) (k : ℕ) : (A ^ k) 0 0 = A 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem r_pow {H : Subgroup (Γ p)} {ρ : LRep p 1} {r : Γ p → Matrix (Fin 1) (Fin 1) (Qp p)} {N}
    (hr : IsWeilDeligneRepOf H ρ r N) {γ : Γ p} (hγ : γ ∈ H) {f : ℕ} (hd : Deg γ 0 f) (k : ℕ) :
    r (γ ^ (k + 1)) = r γ ^ (k + 1) := by
  obtain ⟨-, -, hmul, -⟩ := SemistableCompatibility.wd_str 1 H ρ r N hr
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ γ, hmul _ (H.pow_mem hγ _) _ hγ ⟨_, _, PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd _⟩ ⟨_, _, hd⟩, ih, ← pow_succ]

theorem slope_one {H H₀ : Subgroup (Γ p)} (hH₀ : IsOpen (H₀ : Set (Γ p))) (hle : H₀ ≤ H)
    (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (hK : K.fixingSubgroup = H₀)
    (ψ : Γ p → (Qp p)ˣ) (r : Γ p → Matrix (Fin 1) (Fin 1) (Qp p)) (hr : IsWeilDeligneRepOf H (ch ψ) r 0)
    (hc : Crys H₀ (ch ψ)) (a : (K →ₐ[ℚ_[p]] Qp p) → ℤ)
    (ha : ∀ γ : Γ p, HasHT H₀ (ch ψ) γ {a (γ.toAlgHom.comp K.val)})
    {γ : Γ p} (hγ : γ ∈ H) {f : ℕ} (hf : 0 < f) (hd : Deg γ 0 f) :
    Real.logb p ‖r γ 0 0‖ / f = -(∑ τ, (a τ : ℝ)) / Module.finrank ℚ_[p] K := by
  have : Finite (Γ p ⧸ H₀) := Subgroup.quotient_finite_of_isOpen H₀ hH₀
  have : H₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨M, hM0, -, hM⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := H₀)
    Subgroup.FiniteIndex.index_ne_zero γ
  have hdM : Deg (γ ^ M) 0 (f * M) := by simpa using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd M
  have hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H₀ (f * M) := ⟨Nat.mul_pos hf hM0, fun x hx h1 => by
    have := hdM x h1; rw [hx _ hM] at this; simpa using this⟩
  have hr0 : IsWeilDeligneRepOf H₀ (ch ψ) r 0 := by
    have := ((local_admissibility_laws p).res 1 H H₀ (ch ψ) (ch ψ) 1 1 hH₀ (fun g hg => by simpa using hle hg)
      (fun g hg => by simp)).2.2.2.2 r 0 hr
    simpa using this
  have hFm := (EichlerShimuraIwahori.laws_holds p).wd 1 H₀ (ch ψ) (f * M) r 0 (γ ^ M) hRD hc hr0 hM hdM
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  rw [r_pow hr hγ hd k] at hFm
  set x := r γ 0 0 with hx
  have hsc : r γ ^ (k + 1) = Matrix.scalar (Fin 1) (x ^ (k + 1)) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, fin_one_matrix_pow_apply₂]; simp [hx]
  rw [hsc] at hFm
  subst hK
  have hS := EichlerShimuraIwahori.slope1T p K (ch ψ) (f * (k + 1)) (x ^ (k + 1)) a hRD hc hFm ha
  have hu : IsUnit (r γ) := (SemistableCompatibility.wd_str 1 _ (ch ψ) r 0 hr).2.1 γ hγ ⟨0, f, hd⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have := hu.map (Matrix.detMonoidHom (n := Fin 1) (R := Qp p))
    simp [Matrix.det_unique, ← hx, h0] at this
  have hD : (0 : ℝ) < Module.finrank ℚ_[p] K := by exact_mod_cast Module.finrank_pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl := congrArg (Real.logb p) hS
  rw [norm_pow, ← pow_mul, Real.logb_pow, norm_p] at hl
  simp only [Real.logb] at hl ⊢
  rw [Real.log_zpow, Real.log_inv] at hl
  have hL : 0 < Real.log p := Real.log_pos hp1
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set y := Real.log ‖x‖ / Real.log p with hy
  set S : ℝ := ∑ τ, (a τ : ℝ) with hSdef
  have h2 : ((k : ℝ) + 1) * (Module.finrank ℚ_[p] K : ℝ) * y = -((f : ℝ) * ((k : ℝ) + 1) * S) := by
    have e : ((↑(f * (k + 1)) * ∑ τ, a τ : ℤ) : ℝ) = (f : ℝ) * ((k : ℝ) + 1) * S := by
      push_cast; rfl
    rw [e] at hl
    push_cast at hl
    rw [hl]; field_simp
  rw [div_eq_div_iff hf'.ne' hD.ne']
  exact mul_left_cancel₀ hk.ne' (by linear_combination h2)
end ArtinGaloisProofs.b1_b11
