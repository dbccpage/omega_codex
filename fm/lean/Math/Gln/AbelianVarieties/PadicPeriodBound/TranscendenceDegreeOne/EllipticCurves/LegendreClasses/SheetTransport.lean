import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.GaloisRepresentations.DeckOrbit.DeckInGalois
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.GaloisFromTowers
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
section
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {F : Type} [Field F] {s t u : Fn n → F}
abbrev cz (N : ℕ) (m : Fin (g + g) → ℤ) : Fin (g + g) → ZMod N := fun i => (m i : ZMod N)
theorem intCast_zmod_vector_surjective [NeZero N] (w : Fin (g + g) → ZMod N) : ∃ m, cz N m = w := ⟨fun i => ((w i).val : ℤ), funext fun i => by simp [cz]⟩
def TRel (Φ : Raw K₀ n g) (s t : Fn n → F) (N : ℕ) (A : Mx g (ZMod N)) : Prop :=
  ∀ m m', (∃ c, ∀ i, s (Φ.Y N m i) = c * t (Φ.Y N m' i)) ↔ cz N m' = A *ᵥ cz N m
abbrev tY (X : Tow Φ K N) (m : Fin (g + g) → ℤ) (i : Φ.ι) : X.S := ⟨_, X.fibreDerivative_mem m i 0⟩
theorem torsionRelated_of_tower [Φ.InvertsTwo] [NeZero N] (X : Tow Φ K N) (ψ : X.S →+* F) (σ : X.G) (hs : ∀ m i, s (Φ.Y N m i) = ψ (σ.1 (tY X m i)))
    (ht : ∀ m i, t (Φ.Y N m i) = ψ (tY X m i)) : TRel Φ s t N (X.r σ) := fun m m' => by
  have hze : ψ ⟨_, X.rootOfUnity_mem₃⟩ ≠ 0 := fun h0 => by
    have h1 : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ N = 1 := Subtype.ext (funext fun τ => exp_one_div_pow_eq_one (NeZero.ne N))
    have := congrArg ψ h1
    rw [map_pow, map_one, h0, zero_pow (NeZero.ne N)] at this
    exact zero_ne_one this
  refine ⟨fun ⟨c, hc⟩ => ?_, fun hm => ?_⟩
  · obtain ⟨m'', e''⟩ := intCast_zmod_vector_surjective (X.r σ *ᵥ cz N m)
    obtain ⟨e, he⟩ := X.law σ m m'' e''
    rw [← e'']
    refine funext fun i => (((X.sep F ψ).2.2 m'').2 m' (c / ψ ⟨_, X.rootOfUnity_mem₃⟩ ^ e) (fun i => ?_) i).symm
    have h1 := hc i
    rw [hs, ht, he i 0, map_mul, map_pow] at h1
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hze), ← h1, mul_comm]
  · obtain ⟨e, he⟩ := X.law σ m m' hm
    exact ⟨ψ ⟨_, X.rootOfUnity_mem₃⟩ ^ e, fun i => by rw [hs, ht, he i 0, map_mul, map_pow]⟩
variable [hl : Fact l.Prime]
instance instNeZeroNatHPow_abelianVarieties (ν : ℕ) : NeZero (l ^ ν) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
theorem TRel.eq {γ : Mx g ℤ_[l]} {ν A} (h : TRel Φ s t (l ^ ν) A) (S : Φ.Sends s t γ) : γ.map (PadicInt.toZModPow ν) = A :=
  zmod_matrix_eq_of_mulVec_imp _ _ fun m m' e => (h m m').1 (S ν m m' e)
theorem exists_padic_matrix_of_torsionRelated (hA : ∀ ν, ∃ A, TRel Φ s t (l ^ ν) A) : ∃ γ : Mx g ℤ_[l], Φ.Sends s t γ := by
  choose A hA using hA
  have hc : ∀ i j ν, ZMod.castHom (pow_dvd_pow l ν.le_succ) (ZMod (l ^ ν)) (A (ν + 1) i j) = A ν i j := by
    intro i j ν
    let e : Fin (g + g) → ℤ := fun k => if k = j then 1 else 0
    let w : Fin (g + g) → ZMod (l ^ (ν + 1)) := A (ν + 1) *ᵥ cz _ e
    let m' : Fin (g + g) → ℤ := fun k => ((w k).val : ℤ)
    have h1 : cz _ (fun k => (l : ℤ) * m' k) = A (ν + 1) *ᵥ cz _ (fun k => (l : ℤ) * e k) := by
      rw [show cz (l ^ (ν + 1)) (fun k => (l : ℤ) * e k) = (l : ZMod (l ^ (ν + 1))) • cz _ e from funext fun k => by simp [cz], Matrix.mulVec_smul]
      funext k
      simp [m', w, cz]
    have h2 := (hA (ν + 1) _ _).2 h1
    simp only [torsionThetaValue_pow_succ_mul hl.out.ne_zero] at h2
    have h3 := congr_fun ((hA ν e m').1 h2) i
    simp only [m', w, e, cz, Int.cast_natCast] at h3
    rw [ZMod.castHom_apply, ← ZMod.natCast_val]
    simpa [Matrix.mulVec, dotProduct, Int.cast_ite, cz] using h3
  choose γ hγ using fun i j => zmod_lim (fun ν => A ν i j) (hc i j)
  refine ⟨Matrix.of γ, fun a m m' hm => (hA a m m').2 (hm.trans ?_)⟩
  congr 1; ext i j; simp [hγ]
theorem sends_mul {γ γ' : Mx g ℤ_[l]} (a : Φ.Sends s t γ) (b : Φ.Sends t u γ') : Φ.Sends s u (γ' * γ) := fun ν m m' e => by
  obtain ⟨w, hw⟩ := intCast_zmod_vector_surjective (γ.map (PadicInt.toZModPow ν) *ᵥ cz _ m)
  obtain ⟨c, hc⟩ := a ν m w hw
  obtain ⟨c', hc'⟩ := b ν w m' (by rw [e, Matrix.map_mul, ← mulVec_mulVec]; exact congrArg _ hw.symm)
  exact ⟨c * c', fun i => by rw [hc, hc', mul_assoc]⟩
end

theorem fam₃ : Φ₃.Fam 3 := sigma_fibre _ 3 (by norm_num) (by decide) (thetaFamily_raw_moving (by norm_num))
theorem finiteDimensional_gaussianRationals : FiniteDimensional ℚ BaseSubfield₂ := IntermediateField.adjoin.finiteDimensional (IsIntegral.of_pow (n := 4) (by norm_num) (by rw [I_pow_four]; exact isIntegral_one))
theorem std₃ : Std Φ₃ BaseSubfield₂ 3 := ⟨fam₃, le_rfl, finiteDimensional_gaussianRationals⟩
instance : Φ₃.InvertsTwo := std₃.invertsTwo
def tw (ν : ℕ) : Tow Φ₃ BaseSubfield₂ (3 ^ ν) := (tow_gen std₃ ν).choose
variable {N : ℕ} (X : Tow Φ₃ BaseSubfield₂ N) {F : Type} [Field F] {τ τ' : Pt}
def evT (j : ℂ →+* F) (h : τ ∈ Φ₃.T) : X.S →+* F := (j.comp (Pi.evalRingHom (fun _ : Φ₃.T => ℂ) ⟨τ, h⟩)).comp X.S.subtype
theorem torsion_coordinate_eq_tower_eval (j : ℂ →+* F) (h : τ ∈ Φ₃.T) (m i) : j (Φ₃.Y N m i τ) = evT X j h (tY X m i) := congrArg j (congrFun (derivZero_eq_raw_Y N m i) ⟨τ, h⟩).symm
theorem torsionRelated_self (j : ℂ →+* F) (h : τ ∈ Φ₃.T) (ν) : TRel Φ₃ (fun G => j (G τ)) (fun G => j (G τ)) (3 ^ ν) 1 :=
  map_one (tw ν).r ▸ torsionRelated_of_tower (tw ν) (evT _ j h) 1 (torsion_coordinate_eq_tower_eval _ j h) (torsion_coordinate_eq_tower_eval _ j h)
theorem Y_nz (h : τ ∈ Φ₃.T) (ν m) : ∃ i, Φ₃.Y (3 ^ ν) m i τ ≠ 0 :=
  (((tw ν).sep ℂ (evT _ (.id _) h)).2.2 m).1.imp fun i e => by rwa [← torsion_coordinate_eq_tower_eval] at e
theorem sigmaFamily_torsion_coordinate_eq (G : SigFam) (m : Fin 2 → ℤ) (i : Fin 4) : (G.raw 3).Y N m i τ = FlatForm (G.s τ) (G.P τ) (G.η τ) i (rq N (8 • m)) := by
  simp only [Raw.Y, Raw.Ψ, SigFam.raw, FlatForm]
  congr 2 <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
theorem levelThree_torsion_coordinate_eq (m : Fin 2 → ℤ) (i : Fin 4) : Φ₃.Y N m i τ = FlatForm (thS (τ 0)) (thP (τ 0)) (thE (τ 0)) i (rq N (8 • m)) := sigmaFamily_torsion_coordinate_eq thFam m i
theorem gal_ex (h : τ ∈ Φ₃.T) (σ : ℂ →+* ℂ) (e : σ (thT (τ 0)) = thT (τ 0)) : ∃ γ : M2 ℤ_[3], Φ₃.Sends (fun F => σ (F τ)) (fun F => F τ) γ := by
  have S := th_sig h
  have ad : AddL σ (thS (τ 0)) := fun i j => by
    obtain ⟨c, hc⟩ := exists_sigma_addition_formula (R := σ.eqLocus (.id _)) ⟨_, e⟩ i j
    exact ⟨fun p => c p, fun p => (c p).2, hc (Subring.subtype _) S⟩
  refine exists_padic_matrix_of_torsionRelated fun ν => ?_
  obtain ⟨U, hU⟩ := S.exists_galois_matrix_torsion ad e (3 ^ ν) (NeZero.ne _)
  refine ⟨U.map (↑), fun m m' => ?_⟩
  have k : ∀ i, σ (Φ₃.Y (3 ^ ν) m i τ) = Φ₃.Y (3 ^ ν) (U *ᵥ m) i τ := fun i => by erw [levelThree_torsion_coordinate_eq, levelThree_torsion_coordinate_eq, hU, one_mul, mulVec_smul]
  simp only [k]
  refine (torsionRelated_self (.id _) h ν (U *ᵥ m) m').trans ?_
  rw [one_mulVec, show cz (g := 1) (3 ^ ν) (U *ᵥ m) = U.map (↑) *ᵥ cz (g := 1) _ m from funext fun i => (Int.castRingHom _).map_mulVec U m i]
theorem reg_eq (φ ψ : X.S →+* F) (c : ∀ c k, φ ⟨cst Φ₃ c, k⟩ = ψ ⟨_, k⟩) (y : ∀ i, φ (X.y i) = ψ (X.y i)) : ∃ σ : X.G, ∀ f, φ f = ψ (σ.1 f) := by
  let A := (φ.eqLocus ψ).map X.S.subtype
  have m : ∀ f : X.S, f.1 ∈ A ↔ φ f = ψ f := fun f => mem_map_sub f
  have P : Pol Φ₃ BaseSubfield₂ ≤ A := pol_ind (fun a k => (m ⟨_, X.le (pol_le (cst_pol k))⟩).2 (c _ _)) fun i => (m (X.y i)).2 (y i)
  obtain ⟨σ, a, b⟩ := (X.sep F ψ).2.1 φ fun f k => (m f).1 (reg_le P A.zero_mem ((m ⟨_, X.le inv_mem_regularFunctions⟩).2 (by
    have u : (⟨_, X.le (pol_le (bd_mem std₃))⟩ : X.S) * ⟨_, X.le inv_mem_regularFunctions⟩ = 1 := Subtype.ext (funext fun τ => mul_inv_cancel₀ (bd_ne fam₃ τ))
    rw [eq_inv_of_mul_eq_one_right ((map_mul φ _ _).symm.trans ((congrArg φ u).trans (map_one φ))),
      eq_inv_of_mul_eq_one_right ((map_mul ψ _ _).symm.trans ((congrArg ψ u).trans (map_one ψ))), (m _).1 (P (bd_mem std₃))]))
    ((m ⟨_, X.le bi_mem⟩).2 (c _ _)) k)
  exact ⟨⟨σ, a⟩, b⟩

variable {p : ℕ} [hp : Fact p.Prime] {j : ℂ →+* ℂ_[p]}
theorem Gd.near {x y : ℂ_[p]} (g : Gd y) (h : ‖x - y‖ < 1) : Gd x := by
  have k : ∀ a b : ℂ_[p], ‖b‖ = 1 → ‖a - b‖ < 1 → ‖a‖ = 1 := fun a b e l => by
    rw [← sub_add_cancel a b, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e]; exact l.ne), e, max_eq_right l.le]
  exact ⟨k _ _ g.1 h, k _ _ g.2 (by rwa [sub_sub_sub_cancel_right])⟩
theorem good₃ (V : ValStmt) (h : τ ∈ Φ₃.T) (p3 : 3 < p) (g : Gd (tj j τ)) : Φ₃.Good j τ := by
  refine ⟨fun d => ?_, fun _ => g.1.le, ?_, 8, (V p j τ h (by omega) g).1⟩
  · rcases (Nat.Prime.dvd_mul hp.out).1 d with d | d <;> have := Nat.le_of_dvd (by norm_num) d <;> omega
  · have : MvPolynomial.aeval (Φ₃.y τ) Φ₃.d = thT (τ 0) * (1 - thT (τ 0)) := (map_mul _ _ _).trans (by erw [map_sub, map_one, MvPolynomial.aeval_X]; rfl)
    rw [this, map_mul, map_sub, map_one, norm_mul, norm_sub_rev]
    exact (congrArg₂ _ g.1 g.2).trans (one_mul 1)
theorem tay_ser (h : τ ∈ Φ₃.T) (f β) : evT X j h (X.D β f) / (∏ i, (β i).factorial : ℕ) = j (MvPowerSeries.coeff β (Φ₃.ser τ (ext Φ₃ f))) := by
  change j (((∏ i, (β i).factorial : ℕ) : ℂ) * _) / _ = _
  rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _))]
theorem tower_transport_eq_val (h : τ ∈ Φ₃.T) (x f) : X.taylorSumAt (evT X j h) x f = Φ₃.val j τ x (ext Φ₃ f) := tsum_congr fun β => by rw [tay_ser]; rfl
theorem val_torsion_coordinate_eq_transport (h : τ ∈ Φ₃.T) (x m i) : Φ₃.val j τ x (Φ₃.Y N m i) = X.taylorSumAt (evT X j h) x (tY X m i) := by rw [tower_transport_eq_val, val_Y fam₃ j h]
theorem ev_le (h : τ ∈ Φ₃.T) (g : Φ₃.Good j τ) (f) : ‖evT X j h f‖ ≤ 1 := pt_norm std₃ j ⟨τ, h⟩ g (X.int _ f.2)
theorem disc_rel [NeZero N] (h : τ ∈ Φ₃.T) (h' : τ' ∈ Φ₃.T) (g : Φ₃.Good j τ) (g' : Φ₃.Good j τ') (d : ‖tj j τ' - tj j τ‖ < 1) : ∃ σ : X.G,
    TRel Φ₃ (Φ₃.val j τ (j ∘ Φ₃.y τ')) (fun G => j (G τ')) N (X.r σ) ∧ (τ' = τ → σ = 1) ∧
      ∀ x, Φ₃.Near j τ' x → TRel Φ₃ (Φ₃.val j τ x) (Φ₃.val j τ' x) N (X.r σ) := by
  obtain ⟨ψ, a1, a2, a3, a4⟩ := X.exists_ringHom_residueDisc_point _ std₃ (ev_le X h g) (j ∘ Φ₃.y τ') fun _ => d
  obtain ⟨σ, e⟩ := reg_eq X ψ (evT X j h') a3 a2
  refine ⟨σ, torsionRelated_of_tower X _ σ (fun m i => by rw [val_torsion_coordinate_eq_transport X h, ← e, (a1 _).1]) (torsion_coordinate_eq_tower_eval X j h'), ?_, fun x hx => ?_⟩
  · rintro rfl
    exact Subtype.ext (X.sep_res _ (ev_le X h g) _ σ.2 fun f => e f ▸ (a1 f).2)
  obtain ⟨ψ', b1, b2, b3, -⟩ := X.exists_ringHom_residueDisc_point ψ std₃ a4 x fun i => by rw [a2]; exact hx i
  obtain ⟨φ', c1, c2, c3, c4⟩ := X.exists_ringHom_residueDisc_point _ std₃ (ev_le X h g) x fun i => near_trans (hx i) d
  obtain ⟨χ, d1, -⟩ := X.exists_ringHom_residueDisc_point _ std₃ (ev_le X h' g') x hx
  have := X.hom_uniq φ' std₃ c4 ψ' (fun f => near_trans (near_trans (b1 f).2 (a1 f).2) (by rw [norm_sub_rev]; exact (c1 f).2))
    (fun c k => by rw [b3, a3, c3]) fun i => by rw [b2, c2]
  refine torsionRelated_of_tower X χ σ (fun m i => ?_) fun m i => by rw [val_torsion_coordinate_eq_transport X h', (d1 _).1]
  rw [val_torsion_coordinate_eq_transport X h, ← (c1 _).1, ← this, (b1 _).1, (d1 _).1]
  refine tsum_congr fun β => ?_
  rw [e, show σ.1 (X.D β (tY X m i)) = X.D β (σ.1 (tY X m i)) from Subtype.ext (X.comm σ β _)]
  simp only [a2]; rfl
theorem res_ex (φ : X.S →+* ℂ_[p]) (h : ∀ f, ‖φ f‖ ≤ 1) : ∃ (k : Type) (_ : Field k) (ρ : X.S →+* k), ∀ f, ρ f = 0 ↔ ‖φ f‖ < 1 := by
  let J : Ideal X.S :=
    { carrier := {f | ‖φ f‖ < 1}
      add_mem' := fun {a b} u v => by
        change ‖φ _‖ < 1
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt u v)
      zero_mem' := by simp
      smul_mem' := fun a b u => by
        change ‖φ (a * b)‖ < 1
        rw [map_mul, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (h a) (norm_nonneg _) u }
  have : J.IsPrime := ⟨(Ideal.ne_top_iff_one J).2 (by change ¬‖φ 1‖ < 1; simp), fun {a b} u => by
    change ‖φ (a * b)‖ < 1 at u
    rw [map_mul, norm_mul] at u
    by_contra k
    obtain ⟨k1, k2⟩ := not_or.1 k
    rw [(h a).antisymm (not_lt.1 k1), (h b).antisymm (not_lt.1 k2)] at u; simp at u⟩
  exact ⟨_, inferInstance, algebraMap _ J.ResidueField, fun f => Ideal.algebraMap_residueField_eq_zero⟩
theorem Y_neg (h : τ ∈ Φ₃.T) (m) (i : Fin 3) : Φ₃.Y N (-m) i.succ τ = Φ₃.Y N m i.succ τ := by
  erw [levelThree_torsion_coordinate_eq, levelThree_torsion_coordinate_eq]; rw [FlatForm, FlatForm, ← (th_sig h).even i]
  congr 2 <;> simp [rq] <;> ring
theorem Y_two (h : τ ∈ Φ₃.T) (m : Fin 2 → ℤ) : Φ₃.Y 3 (2 • m) (0 : Fin 4) τ = 2 * ∏ i : Fin 4, Φ₃.Y 3 m i τ := by
  have a := (th_sig h).W_add (fiL (thP (τ 0)) 3 m) (fiL (thE (τ 0)) 3 m) 0 1 0 1
  have b := fun i => raw_Y_nsmul_eq thFam 3 m 1 i τ
  simp only [one_smul] at b
  refine (raw_Y_nsmul_eq thFam 3 m 2 (0 : Fin 4) τ).trans ?_
  rw [Fin.prod_univ_four]; erw [b, b, b, b]
  rw [show fiW (thS (τ 0)) (fiL (thP (τ 0)) 3 m) (fiL (thE (τ 0)) 3 m) 0 1 = 1 by simp [fiW, (th_sig h).o1], mul_one] at a
  refine a.trans ?_
  simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, thFam]; ring
theorem Y_unit (h : τ ∈ Φ₃.T) (g : Φ₃.Good j τ) {m} (pm : Prim 3 m) (i : Fin 4) : ‖j (Φ₃.Y 3 m i τ)‖ = 1 := by
  let X : Tow Φ₃ BaseSubfield₂ 3 := tw 1
  have le := ev_le X h g
  obtain ⟨k, _, ρ, r⟩ := res_ex X _ le
  by_contra n
  have z : ‖j (Φ₃.Y 3 (2 • m) (0 : Fin 4) τ)‖ < 1 := by
    rw [Y_two h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, map_mul, mul_left_comm, norm_mul]
    refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (lt_of_le_of_ne (torsion_coordinate_eq_tower_eval X j h m i ▸ le _) n) ?_
    have := le (2 * ∏ x ∈ Finset.univ.erase i, tY X m x)
    rw [map_mul, map_prod, map_ofNat] at this
    rw [map_prod, map_ofNat]
    convert this using 4 with x
    exact torsion_coordinate_eq_tower_eval X j h m x
  have := ((X.sep k ρ).2.2 (-(2 • m))).2 (2 • m) 1 fun a => by
    rw [one_mul, ← sub_eq_zero, ← map_sub, r, map_sub, ← torsion_coordinate_eq_tower_eval, ← torsion_coordinate_eq_tower_eval]
    refine Fin.cases (motive := fun a => ‖j (Φ₃.Y 3 (-(2 • m)) a τ) - j (Φ₃.Y 3 (2 • m) a τ)‖ < 1) ?_ (fun a => by rw [Y_neg h]; simp) a
    have : Φ₃.Y 3 (-(2 • m)) (0 : Fin 4) τ = -Φ₃.Y 3 (2 • m) (0 : Fin 4) τ := by
      erw [levelThree_torsion_coordinate_eq, levelThree_torsion_coordinate_eq]; rw [FlatForm, FlatForm, ← mul_neg, ← (th_sig h).odd]
      congr 2 <;> simp [rq] <;> ring
    rw [this, map_neg, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by rw [norm_neg, max_self]; exact z)
  refine pm fun a => ?_
  have : (3 : ℤ) ∣ 2 * m a - -(2 * m a) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (this a)
  omega

theorem sheet_transport_of_transport_values (V : ValStmt) : LegendreTransportLemma := fun τ h => by
  refine ⟨fun a m m' c e s => ?_, gal_ex h, fun p _ j p3 gd => ?_⟩
  · simpa [cz] using (congrFun ((torsionRelated_self (.id _) h a m m').1 ⟨c, e⟩) s).symm
  have g := good₃ V h p3 gd
  refine ⟨⟨by simp, fun ν m m' e => ?_⟩, fun a m => ⟨fun i => ⟨?_, fun d => ?_⟩, ?_, fun pm => Y_unit h g pm⟩, fun τ' h' => ⟨fun d => ?_, fun γ T => ?_⟩⟩
  · obtain ⟨σ, a, b, -⟩ := disc_rel (tw ν) h h g g (by simp)
    refine (a m m').2 (e.trans ?_)
    rw [b rfl, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  · refine fam₃.mem_analyticSubring_of_analyticAt h (((tw a).an _ ((tw a).fibreDerivative_mem m i 0) τ h).congr ?_)
    filter_upwards [fam₃.dom.1.mem_nhds h] with y hy
    rw [derivZero_eq_raw_Y]; exact Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩
  · have := (tw a).tay_int _ std₃ (ev_le _ h g) (tY _ m i) d
    rwa [Tow.tay_coeff, tay_ser, show (tY (tw a) m i).1 = _ from derivZero_eq_raw_Y _ m i, ser_res fam₃ _ h] at this
  · obtain ⟨k, _, ρ, r⟩ := res_ex (tw a) _ (ev_le _ h g)
    exact (((tw a).sep k ρ).2.2 m).1.imp fun i e => by
      rw [torsion_coordinate_eq_tower_eval (tw a) j h]; exact (ev_le _ h g _).antisymm (not_lt.1 (mt (r _).2 e))
  · exact (exists_padic_matrix_of_torsionRelated fun ν => let ⟨_, a, _⟩ := disc_rel (tw ν) h h' g (good₃ V h' p3 (gd.near d)) d; ⟨_, a⟩).imp fun γ S => ⟨d, S⟩
  have R := fun ν => disc_rel (tw ν) h h' g (good₃ V h' p3 (gd.near T.1)) T.1
  refine ⟨?_, fun τ'' _ γ' T' => ⟨near_trans T'.1 T.1, sends_mul (fun ν m m' e => ?_) T'.2⟩⟩
  · obtain ⟨σ, a, -⟩ := R 1
    have u : IsUnit (PadicInt.toZModPow 1 γ.det) := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, a.eq T.2, ← isUnit_iff_isUnit_det]; exact (Group.isUnit σ).map _
    rw [isUnit_iff_isUnit_det]
    by_contra n
    obtain ⟨c, e⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 n)
    rw [e, map_mul, map_natCast] at u
    exact absurd (isUnit_of_mul_isUnit_left u) (by decide)
  · obtain ⟨σ, a, -, b⟩ := R ν
    exact (b _ (fun _ => T'.1) m m').2 (a.eq T.2 ▸ e)

end MumfordTateTateForms.LG.Sd
