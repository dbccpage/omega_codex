import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.MatricesAtOneLevel
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.SmallPowersEnv
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Idempotent

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
theorem core' {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ν Ω : ExponentialSizeIndexSets b} {C : ℝ} {E I I' W Γ t : ExponentialSizeIndexSets b} {m : Mat R I' E} {T : Mat R ((W.mul ν).mul Ω) ((E.mul Γ).mul Ω)}
    {θ : Mat R ((I'.mul Γ).mul Ω) (W.mul Ω)} {q : ∀ j, ν.ι j} {C' : ℝ} (r : ∀ j, I'.ι j ≃ (I.mul t).ι j) (P : ∀ j, I.ι j ≃ I.ι j) {d : ∀ j, t.ι j → ℕ} {d' : ∀ j, W.ι j → ℕ}
    (c : ∀ j, (card (ν.ι j) : ℝ) ≤ C) (h : ∀ j, (equivFin _ (q j) : ℕ) = 0) (l : ∀ᶠ j in (b.U : Filter ℕ), (card (E.ι j) : ℝ) ≤ C' * card (I'.ι j))
    (qT : S.AsymptoticMatrixCondition T) (qθ : S.AsymptoticMatrixCondition θ)
    (e : ∀ᶠ j in (b.U : Filter ℕ), (∀ y w, θ j y w ≠ 0 → d j (r j y.1.1).2 = d' j w.1) ∧
      ∀ y a, ∑ w, θ j y w * T j ((w.1, q j), w.2) a = if y.2 = a.2 then if y.1.2 = a.1.2 then m j y.1.1 a.1.1 else 0 else 0) :
    ∃ Θ : Mat R (I.mul (t.mul (Γ.mul Ω))) (W.mul Ω), S.AsymptoticMatrixCondition Θ ∧ (∀ j y w, Θ j y w ≠ 0 → ∃ y', θ j y' w ≠ 0 ∧ y.1 = P j (r j y'.1.1).1) ∧ ∀ x z' z, Img S m x z' →
      S.gr (ι := I.mul t) (fun j a => d j a.2) 1 (S.op (fun j => mx _ (r j)) z') = S.cp 1 z →
      S.op Θ (S.gr (ι := W.mul Ω) (fun j a => d' j a.1) 1 (componentAtIndex S W ν Ω q (S.op T (S.cp 1 (S.cp 1 x))))) =
        S.cp 1 (S.op (fun j => mx _ (P j)) z) := by
  obtain ⟨ρ, a, a'⟩ := core r P c h l qT qθ e
  refine ⟨_, .mul (.equiv ρ) qθ, fun j y w n => ?_, a'⟩
  obtain ⟨y, rfl⟩ := (ρ j).surjective y
  exact ⟨y, fun k => n (((indexMatrix_mul_apply (ρ j).injective (θ j) w).1 y).trans k), a j y⟩
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MumfordTateTateForms.LU Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
variable {e : BoxSides c.b c.V} {i : Fin n} {x : ℂ_[p]} {H : ℕ → ℕ} {ι κ : ExponentialSizeIndexSets c.b}
theorem quasiInvertible_of_mul_eq_prime_pow (s : ι.Sim κ) {η : ℕ → ℕ} (l : Lil c.b (η ·) (π.r ·)) {t : Mat π.o.O κ ι} {t' : Mat π.o.O ι κ}
    (h : ∀ᶠ j in c.UU, ∀ z z', ∑ y, t' j z y * t j y z' = if z = z' then (p : π.o.O j) ^ η j else 0) : π.w.S.AsymptoticMatrixCondition t' ∧ π.w.S.AsymptoticMatrixCondition t :=
  ((Cx.Pt.nearlyInvertible_small_prime_pow l).nr (.of_eq (h.mono fun j h => Matrix.ext fun z z' => Eq.trans (by rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp) (h z z').symm))).of_mul s
theorem reduction_sum_mul {j} {I : Type} [Fintype I] {f f' : I → ℂ_[p]} (h : ∀ y, f y ∈ PadicFieldIntegerSubring (π.o.k j)) (h' : ∀ y, f' y ∈ PadicFieldIntegerSubring (π.o.k j)) :
    ∑ y, π.o.rd j (f y) * π.o.rd j (f' y) = π.o.rd j (∑ y, f y * f' y) := by
  rw [Pw.placeReduction_sum fun y => mul_mem (h y) (h' y)]; exact Finset.sum_congr rfl fun y _ => (Pw.placeReduction_mul (h y) (h' y)).symm
theorem reduction_eval_mvPolynomial {j} {y : Bool → ℂ_[p]} (h : ∀ s, y s ∈ PadicFieldIntegerSubring (π.o.k j)) (Q : MvPolynomial Bool (𝓞 K)) : Q.eval₂ (π.io.comp (algebraMap _ K)) y ∈ PadicFieldIntegerSubring (π.o.k j) ∧
    Q.eval₂ (π.o.ρ₀ j) (fun s => π.o.rd j (y s)) = π.o.rd j (Q.eval₂ (π.io.comp (algebraMap _ K)) y) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have m : π.io a ∈ PadicFieldIntegerSubring (π.o.k j) := mem_admissible_iff.2 ⟨(π.o.fin j).2.2 _, norm_embedding_integer_le_one₃ π.io a⟩
    simp only [MvPolynomial.eval₂_C]
    exact ⟨m, (π.o.ρ₀_eq j a m).trans ((π.o.ρ_eq j _).trans (Pw.placeReduction_eq_projection m).symm)⟩
  | add P Q a b => simp only [MvPolynomial.eval₂_add]; exact ⟨add_mem a.1 b.1, by rw [a.2, b.2, Pw.placeReduction_add a.1 b.1]⟩
  | mul_X P s a => simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact ⟨mul_mem a.1 (h s), by rw [a.2, Pw.placeReduction_mul a.1 (h s)]⟩
def ψO (π : c.Pt p) (y : Bool → ℂ_[p]) (j : ℕ) : MvPolynomial Bool (𝓞 K) →+* Matrix ((one c.b).ι j) ((one c.b).ι j) (π.o.O j) :=
  (Matrix.scalar _).comp (MvPolynomial.eval₂Hom (π.o.ρ₀ j) fun s => π.o.rd j (y s))
theorem ψO_eq (y j Q) : ψO π y j Q = Q.eval₂ (π.o.ρ₀ j) (fun s => π.o.rd j (y s)) • 1 := (smul_one_eq_diagonal _).symm
theorem ψO_on {y : Bool → ℂ_[p]} {f : MvPolynomial Bool (𝓞 K)} (hx : ∀ j, y false ∈ PadicFieldIntegerSubring (π.o.k j)) (h : ∀ᶠ j in c.UU, ∀ s, y s ∈ PadicFieldIntegerSubring (π.o.k j))
    (z : f.eval₂ (π.io.comp (algebraMap _ K)) y = 0) : (π.w.fixedPlaceWindowReading _ (ψO π y)).IsModuleOnCurveFibre f π.o.ρ₀ fun j => π.o.π j ⟨_, hx j⟩ :=
  ⟨1, h.mono fun j k => ⟨le_rfl, (ψO_eq _ _ _).trans (by rw [(reduction_eval_mvPolynomial k f).2, z, Pw.placeReduction_zero, zero_smul]),
    (ψO_eq _ _ _).trans (by rw [MvPolynomial.eval₂_X, Pw.placeReduction_eq_projection (hx j)]), fun _ => (ψO_eq _ _ _).trans (by rw [MvPolynomial.eval₂_C])⟩⟩
theorem ψO_int {j} {y : Bool → ℂ_[p]} (h : ∀ s, y s ∈ PadicFieldIntegerSubring (π.o.k j)) (Q : MvPolynomial Bool ℤ) : MvPolynomial.aeval y Q ∈ PadicFieldIntegerSubring (π.o.k j) ∧
    ∀ s s', ψO π y j (Q.map (Int.castRingHom _)) s s' = π.o.rd j (MvPolynomial.aeval y Q) := by
  have k := reduction_eval_mvPolynomial h (Q.map (Int.castRingHom _))
  rw [MvPolynomial.eval₂_map _ _ (π.io.comp _), Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ ℂ_[p])] at k
  exact ⟨k.1, fun _ _ => (diagonal_apply_eq _ ()).trans k.2⟩
theorem low_int {Q : MvPolynomial Bool ℤ} {s : ℕ} (h : Low s Q) (r : ℝ) : ((Q.map (Int.castRingHom (𝓞 K))).totalDegree : ℝ) ≤ max r s ∧
    ∀ μ (σ : K →+* ℂ), ‖σ ((Q.map (Int.castRingHom (𝓞 K))).coeff μ)‖ ≤ Real.exp (max r s) := by
  refine ⟨le_max_of_le_right (Nat.cast_le.2 ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans h.1)), fun μ σ => le_trans ?_
    ((pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) s).trans ((Real.exp_one_pow _).le.trans (Real.exp_le_exp.2 (le_max_right _ _))))⟩
  simp only [MvPolynomial.coeff_map, eq_intCast, map_intCast, Complex.norm_intCast]
  exact_mod_cast h.2 μ
theorem inv_pow_le_norm_pow_mul (η : ℕ) {a : ℂ_[p]} (h : ((p : ℝ) ^ η)⁻¹ ≤ ‖a‖) : ((p : ℝ) ^ (η + η))⁻¹ ≤ ‖(p : ℂ_[p]) ^ η * a‖ := by
  rw [norm_mul, norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p, inv_pow, pow_add, mul_inv]
  exact mul_le_mul_of_nonneg_left h (by positivity)
theorem power_mem_aux {U : Subring ℂ_[p]} (η : ℕ) {a : ℂ_[p]} (h : a ∈ U) : (p : ℂ_[p]) ^ η * a ∈ U := U.mul_mem (U.pow_mem (natCast_mem U p) η) h
theorem ev_eq {W ν E Γ Ω : ExponentialSizeIndexSets c.b} (ψ d q) (T : PM (fun _ => 𝓞 K) Bool (W.mul ν) (E.mul Γ)) (u : c.S.X E) :
    (π.w.fixedPlaceWindowReading Ω ψ).ev (.gr d 1 (.pc q (.op T (.leaf (c.S.cp 1 u))))) = π.w.S.gr (ι := W.mul Ω) (fun j a => d j a.1) 1
      (componentAtIndex π.w.S W ν Ω q (π.w.S.op ((π.w.fixedPlaceWindowReading Ω ψ).on T) (π.w.S.cp 1 (π.w.S.cp 1 (π.w.D.red u))))) :=
  congrArg (fun y => π.w.S.gr (ι := W.mul Ω) (fun j a => d j a.1) 1 (componentAtIndex π.w.S W ν Ω q (π.w.S.op ((π.w.fixedPlaceWindowReading Ω ψ).on T) (π.w.S.cp 1 y)))) ((gradingProjectionStatement_holds π.w.D).cp E Γ 1 u)
theorem sum_pick {I A O G R : Type} [Fintype I] [Fintype A] [Fintype O] [Fintype G] [DecidableEq I] [DecidableEq A] [DecidableEq O] [CommRing R] (i : I) (g : A) (m : O) (f : G → R) (F : ((I × A) × O × G) × Unit → R) :
    ∑ w : ((I × A) × O × G) × Unit, (if w.1.1.1 = i ∧ w.1.1.2 = g ∧ w.1.2.1 = m then f w.1.2.2 else 0) * F w = ∑ y, f y * F (((i, g), m, y), ()) := by
  simp [Fintype.sum_prod_type, ite_and]
theorem up_refl {u : c.S.X ((ι.mul c.β).mul e.ix)} (h : Fam e u) : Cx.Up u u := by
  have L := moduleSystemLawsStatement_holds _ _ _ c.S
  have q : c.S.AsymptoticMatrixCondition (upM (ι.mul c.β) e e (blk (fun _ => K) e (Sd1 _ _))) := up_iff.2 (.refl e)
  have o : ∀ᶠ j in c.UU, card ((Sd1 c.b c.V).ix.ι j) = 1 := .of_forall fun _ => card_pi.trans (Finset.prod_eq_one fun _ _ => Fintype.card_fin 1)
  refine ⟨h, Sd1 _ _, q, ?_⟩
  rw [L.cp_one 1 (fun _ _ => ⟨0, one_pos⟩) u o, L.rename_one₂ _ (by exact .of_forall fun _ => rfl), ← L.op_mul _ _ q (.mx (.of_forall fun _ _ _ h => (Prod.mk.inj h).1)
    (.of_eq (o.mono fun j a => by rw [card_prod _ ((Sd1 c.b c.V).ix.ι j), a, mul_one]))), L.op_nr _ _ .one (.of_eq (.of_forall fun j => Matrix.ext fun y z => ?_)), L.op_one]
  rw [mul_indexMatrix_apply, upMatrix_block_apply, one_apply]
  exact if_congr ⟨fun h => h ▸ ⟨rfl, fun _ => rfl⟩, fun h => Prod.ext h.1 (funext fun v => Fin.ext (h.2 v))⟩ rfl rfl
abbrev cI (c : Cx A Φ K l k δ Ax) (T : Type) [Fintype T] [Nonempty T] : ExponentialSizeIndexSets c.b :=
  { ι := fun _ => T, small := ⟨Real.log (card T), (c.H₀_ge.and c.τ_pos).mono fun j a => le_mul_of_one_le_right (Real.log_natCast_nonneg _)
      ((one_le_pow₀ (Nat.one_le_cast.2 a.2)).trans a.1)⟩ }
abbrev DegreeOnePointIndex (c : Cx A Φ K l k δ Ax) : ExponentialSizeIndexSets c.b := { ι := fun j => (c.X j).G, small := c.Gx.small.imp fun _ h => h.mono fun j h => card_congr (c.eG j) ▸ h }
def tI (e : BoxSides c.b c.V) (i : Fin n) : BoxSides c.b (Fin n) := ⟨fun j i' => if i' = i then e.e j (Sum.inl i) else 1, fun j _ => by split_ifs; exacts [e.pos _ _, one_pos],
  e.small.imp fun _ h => h.mono fun j h => le_trans (Real.log_le_log (by simpa using e.pos j _) (by
    simp only [card_pi, Fintype.card_fin, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    exact_mod_cast Finset.single_le_prod' (f := e.e j) (fun v _ => e.pos j v) (Finset.mem_univ _))) h⟩
def dI (t o : BoxSides c.b (Fin n)) (j : ℕ) : (SdMul t o).ix.ι j ≃ o.ix.ι j × t.ix.ι j where
  toFun y := (fun i => (finProdFinEquiv.symm (y i)).2, fun i => (finProdFinEquiv.symm (y i)).1)
  invFun y i := finProdFinEquiv (y.2 i, y.1 i)
  left_inv y := funext fun i => finProdFinEquiv.apply_symm_apply (y i)
  right_inv y := by simp only [Equiv.symm_apply_apply]
theorem row_eq' (Λ : π.Loc) (ι : ExponentialSizeIndexSets c.b) {d : Fin c.d₀} (h : (d : ℕ) = 0) : ∀ᶠ j in c.UU, ∀ s s' y z, Λ.row ι e (s * s') j y z =
    if y.1.1 = z.1.1 then s * (s' * JetRowsData π e Λ.o Λ.a Λ.w j ((y.1.2, Λ.sh j y.2.1, y.2.2), d) (c.eβ j z.1.2, z.2)) else 0 := (row_eq (e := e) Λ).mono fun _ k s s' _ _ =>
  if_congr .rfl ((mul_assoc _ _ _).trans (congrArg (fun r => s * (s' * r)) (k _ _ _ _ d h))) rfl
theorem th_ex {rep L} {Λ₀ : π.Loc} {o t} {Γ : Type} [Group Γ] [Fintype Γ] {res : Au π →* Γ} {ϑ τ} {η : ℕ → ℕ} {κ : ∀ j, (c.X j).G → Γ} {mv : ∀ j, _} {a : ℕ → _} {M B : ∀ j, _} {P : ∀ j, _}
    (h : ∀ᶠ j in c.UU, OLv (ι := ι) e x H rep L Λ₀ o t res ϑ (η j) j (κ j) (mv j) (a j) (M j) (B j) (P j)) (lη : Lil c.b (η ·) (π.r ·)) {Sh : ExponentialSizeIndexSets c.b} {sh : ∀ j, Sh.ι j ↪ (c.X j).G}
    (kk : ∀ᶠ j in c.UU, ∀ σ, σ ∈ Set.range (sh j) ↔ κ j σ = res τ) :
    ∃ θ : Mat π.o.O ((((ι.mul o.ix).mul (Sh.mul Λ₀.a.ix)).mul (cI c Γ)).mul (one c.b)) (((ι.mul Λ₀.a.ix).mul (o.ix.mul (DegreeOnePointIndex c))).mul (one c.b)), π.w.S.AsymptoticMatrixCondition θ ∧
      (∀ j y w, θ j y w ≠ 0 → w.1.1.1 = t j (rep j (sh j y.1.1.2.1)) y.1.1.1.1 ∧ w.1.1.2 = y.1.1.2.2 ∧ w.1.2.1 = y.1.1.1.2) ∧ ∀ j y (F : _ → π.o.O j), ∑ w, θ j y w * F w =
        ∑ s, π.o.rd j (M j s (mv j (sh j y.1.1.2.1) y.1.2)) * F (((t j (rep j (sh j y.1.1.2.1)) y.1.1.1.1, y.1.1.2.2), y.1.1.1.2, s), ()) := by
  let W := (ι.mul Λ₀.a.ix).mul (o.ix.mul (DegreeOnePointIndex c))
  let I' := (((ι.mul o.ix).mul (Sh.mul Λ₀.a.ix)).mul (cI c Γ)).mul (one c.b)
  let pk := fun j (y : I'.ι j) (w : (W.mul (one c.b)).ι j) => w.1.1.1 = t j (rep j (sh j y.1.1.2.1)) y.1.1.1.1 ∧ w.1.1.2 = y.1.1.2.2 ∧ w.1.2.1 = y.1.1.1.2
  let θ : Mat π.o.O I' (W.mul (one c.b)) := fun j y w => if pk j y w then π.o.rd j (M j w.1.2.2 (mv j (sh j y.1.1.2.1) y.1.2)) else 0
  have sp : ∀ j y w, θ j y w ≠ 0 → pk j y w := fun j y w n => by_contra fun k => n (if_neg k)
  have sθ : ∀ j y (F : _ → π.o.O j), ∑ w, θ j y w * F w = ∑ s, π.o.rd j (M j s (mv j (sh j y.1.1.2.1) y.1.2)) *
      F (((t j (rep j (sh j y.1.1.2.1)) y.1.1.1.1, y.1.1.2.2), y.1.1.1.2, s), ()) := fun j y F =>
    sum_pick _ _ _ (fun s => π.o.rd j (M j s (mv j (sh j y.1.1.2.1) y.1.2))) F
  have qθ : π.w.S.AsymptoticMatrixCondition θ := (quasiInvertible_of_mul_eq_prime_pow (t := fun j w y => if pk j y w then π.o.rd j (B j (mv j (sh j y.1.1.2.1) y.1.2) w.1.2.2) else 0) (.of_eq ((h.and kk).mono fun j a => by
      have k := a.1.crd (res τ)
      rw [← Nat.card_congr ((Equiv.ofInjective _ (sh j).2).trans (Equiv.subtypeEquivRight a.2))] at k
      simp only [Nat.card_eq_fintype_card] at k
      simp only [I', W, card_prod, ← k]; ring)) lη ((h.and kk).mono fun j a => by
    rintro ⟨⟨⟨⟨i₁, m⟩, σ, g⟩, s⟩, ⟨⟩⟩ ⟨⟨⟨⟨i', m'⟩, σ', g'⟩, s'⟩, ⟨⟩⟩
    have k := a.1.inv (sh j σ) (sh j σ') s s' (((a.2 _).1 ⟨σ, rfl⟩).trans ((a.2 _).1 ⟨σ', rfl⟩).symm)
    rw [sθ]
    by_cases b : t j (rep j (sh j σ)) i₁ = t j (rep j (sh j σ')) i' ∧ g = g' ∧ m = m'
    · refine (Finset.sum_congr rfl fun y _ => congrArg _ (if_pos b)).trans ((reduction_sum_mul (fun _ => a.1.mem.2.2.1 _ _) fun _ => a.1.mem.2.2.2.1 _ _).trans ((congrArg _ k).trans ?_))
      by_cases d : sh j σ = sh j σ' ∧ s = s'
      · obtain ⟨rfl, rfl⟩ : σ = σ' ∧ s = s' := ⟨(sh j).2 d.1, d.2⟩
        obtain ⟨rfl, rfl, rfl⟩ : i₁ = i' ∧ g = g' ∧ m = m' := ⟨(t j _).injective b.1, b.2⟩
        rw [if_pos d, if_pos rfl, Pw.placeReduction_prime_pow]
      · rw [if_neg d, Pw.placeReduction_zero, if_neg fun k => d (by cases k; exact ⟨rfl, rfl⟩)]
    · rw [if_neg fun k => b (by cases k; exact ⟨rfl, rfl, rfl⟩)]
      exact Finset.sum_eq_zero fun y _ => (congrArg _ (if_neg b)).trans (mul_zero _))).1
  exact ⟨θ, qθ, sp, sθ⟩
theorem degree_one_point_result (F : π.Fre i x H) (td : Algebra.trdeg ℚ π.Kx = 1) (ws : Le' (c := c) 4 1 (π.r ·) → WholeJetLaws π e)
    (wh : ∀ Λ : π.Loc, Λ.Fit e (fun _ => False) → Le' (c := c) 4 1 (π.r ·) → Λ.SidesAgreeExceptOrderOne e (fun _ => False) → ∀ ι u, Fam (ι := ι) e u → Λ.Val u (Λ.bar u))
    (xs : ∀ Λ : π.Loc, Λ.SidesAgreeExceptOrderOne e (· = i) → Le' (c := c) 4 1 (π.r ·) → ∀ ι u, Fam (ι := ι) e u → Λ.Grd u (Λ.bar u))
    (im : Le' (c := c) 4 1 (π.r ·) → ∀ (Λ : π.Loc) ι (a : ℕ → ℂ_[p]) (η : ℕ → ℕ) t, Λ.SidesAgreeExceptOrderOne e (fun _ => False) →
      Lil c.b (η ·) (π.r ·) → (∀ᶠ j in c.UU, a j ∈ PadicFieldIntegerSubring (π.o.k j) ∧ ((p : ℝ) ^ η j)⁻¹ ≤ ‖a j‖ ∧ π.Red (Λ.row ι e (a j) j) (t j)) →
      ∀ u, Fam (ι := ι) e u → Img π.w.S t (π.w.D.red u) (Λ.bar u)) : π.One e i x H := by
  rintro rep L Λ₀ ι t R ⟨G, e', -, ex, -⟩ sm rt he
  have o₁ : ∀ᶠ j in c.UU, Λ₀.o.e j i = 1 := ex.2.mono fun j a => (a.2 i).trans (if_pos rfl)
  let o := SdMul (tI e i) Λ₀.o
  have ho : ∀ᶠ j in c.UU, (∀ u, Λ₀.a.e j u = e.e j (Sum.inr u)) ∧ ∀ i, o.e j i = e.e j (Sum.inl i) := (he.and o₁).mono fun j a => ⟨a.1.1, fun i' => by
    change ite _ _ _ * _ = _
    split_ifs with h
    · rw [h, a.2, mul_one]
    · rw [a.1.2 i' h, one_mul]⟩
  have cE : ∀ᶠ j in c.UU, card (e.ix.ι j) = card (o.ix.ι j) * card (Λ₀.a.ix.ι j) := ho.mono fun j a => by
    simp only [card_pi, Fintype.card_fin, a.1, a.2]; exact Fintype.prod_sum_type (α₁ := Fin n) (α₂ := Ax) _
  have cβ : ∀ j, card (c.β.ι j) = card (c.X j).G * c.d₀ := fun j => by rw [card_congr (c.eβ j), card_prod, Fintype.card_fin]
  obtain ⟨ϑ, f, Γ, _, _, res, η, cu, lη, h⟩ := exists_matrices_at_one_level F td R Λ₀ o t sm rt ho
  have l4 : Le' (c := c) 4 1 (π.r ·) := h.mono fun j a => by rw [Pi.one_apply, one_mul]; beta_reduce; exact_mod_cast a.1
  obtain ⟨κ, h⟩ := Filter.skolem.1 (h.mono fun _ a => a.2)
  obtain ⟨mv, h⟩ := Filter.skolem.1 h
  obtain ⟨a, h⟩ := Filter.skolem.1 h
  obtain ⟨M, h⟩ := Filter.skolem.1 h
  obtain ⟨B, h⟩ := Filter.skolem.1 h
  obtain ⟨P, h⟩ := Filter.skolem.1 h
  obtain ⟨T', hT⟩ : ∃ T' : Au π → ∀ j, Matrix _ _ ℂ_[p], ∀ τ, ∀ᶠ j in c.UU, π.o.PadicMatrixCondition j (T' τ j) ∧ ∀ z z', ∑ y, T' τ j z y * MvPolynomial.aeval (cond · (τ ϑ) x) (P j y z') =
    if z = z' then (p : ℂ_[p]) ^ η j else 0 := Classical.skolem.1 fun τ => Filter.skolem.1 (h.mono fun _ a => a.left τ)
  let z₀ : Fin c.d₀ := ⟨0, (c.eβ 0 (Classical.arbitrary _)).2.pos⟩
  haveI : Nonempty (Fin c.d₀) := ⟨z₀⟩
  let ν := cI c (Γ × Fin c.d₀)
  let q : Γ × Fin c.d₀ := (equivFin _).symm ⟨0, card_pos⟩
  let W := (ι.mul Λ₀.a.ix).mul (o.ix.mul (DegreeOnePointIndex c))
  let E := (ι.mul c.β).mul e.ix
  let eR := fun j => ((Equiv.prodPUnit _).trans ((Equiv.refl _).prodCongr (Equiv.swap q (1, z₀))) : ((W.mul ν).mul (one c.b)).ι j ≃ _)
  let eC := fun j => ((Equiv.prodPUnit _).trans (((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr ((c.eβ j).prodCongr (.refl _)))).prodCongr (.refl Γ)) :
    ((E.mul (cI c Γ)).mul (one c.b)).ι j ≃ _)
  have er : ∀ j y, eR j ((y, q), ()) = (y, 1, z₀) := fun j y => Prod.ext rfl (Equiv.swap_apply_left _ _)
  clear_value eR
  let T : PM (fun _ => 𝓞 K) Bool (W.mul ν) (E.mul (cI c Γ)) := fun j y z => (P j (eR j (y, ())) (eC j (z, ()))).map (Int.castRingHom _)
  refine ⟨f, o.ix.mul (DegreeOnePointIndex c), fun u => .gr (fun j y => lex (dI _ _ j y.2.1).2) 1 (.pc (ν := ν) (fun _ => q) (.op T (.leaf (c.S.cp 1 u)))), (cu 1).1, (cu 1).2.1, ?_⟩
  rintro τ ⟨Sh, sh, o', a', w, ψ₀, N, ⟨C, s₁⟩, s₂, s₃⟩ hx e₁ e₂ e₃ cl
  dsimp only at e₁ e₂ e₃
  subst e₁ e₂ e₃
  set Λ : π.Loc := ⟨Sh, sh, Λ₀.o, Λ₀.a, Λ₀.w, ψ₀, N, ⟨C, s₁⟩, s₂, s₃⟩
  obtain ⟨ψ', s₄, -⟩ := (ws l4).loc Λ o
  let Λ' : π.Loc := { Λ with o := o, ψ := ψ', eq := s₄ }
  have x' : Λ'.SidesAgreeExceptOrderOne e fun _ => False := ⟨G, ho.mono fun j a => ⟨a.1, fun i => (a.2 i).trans (if_neg id).symm⟩⟩
  have xΛ : Λ.SidesAgreeExceptOrderOne e (· = i) := ⟨G, (he.and o₁).mono fun j a => ⟨a.1.1, fun i' => by split_ifs with h; exacts [h ▸ a.2, a.1.2 i' h]⟩⟩
  let ψ := ψO π (cond · (τ ϑ) x)
  have my : ∀ᶠ j in c.UU, ∀ s, cond s (τ ϑ) x ∈ PadicFieldIntegerSubring (π.o.k j) := h.mono fun j a s => by cases s; exacts [hx j, a.mem.1 τ]
  have ev := my.mono fun j a => ψO_int a
  have kk : ∀ᶠ j in c.UU, ∀ σ, σ ∈ Set.range (sh j) ↔ κ j σ = res τ := (h.and cl).mono fun j a σ => (a.2 σ).trans (a.1.cls σ τ).symm
  have qT : π.w.S.AsymptoticMatrixCondition ((π.w.fixedPlaceWindowReading _ ψ).on T) := (quasiInvertible_of_mul_eq_prime_pow (t' := fun j z y => π.o.rd j (T' τ j (eC j z) (eR j y))) (.of_eq (cE.mono fun j a => by
      simp only [E, W, ν, card_prod, cβ, a, Fintype.card_fin]; ring)) lη ((ev.and (hT τ)).mono fun j a z z' => by
    refine (Finset.sum_congr rfl fun y _ => congrArg _ ((a.1 _).2 _ _)).trans ((reduction_sum_mul (fun _ => a.2.1 _ _) fun _ => (a.1 _).1).trans ?_)
    refine (congrArg _ (((eR j).sum_comp fun y => T' τ j (eC j z) y * MvPolynomial.aeval (cond · (τ ϑ) x) (P j y (eC j z'))).trans (a.2.2 _ _))).trans ?_
    by_cases k : z = z' <;> simp [k, Pw.placeReduction_prime_pow])).2
  obtain ⟨θ, qθ, sp, sθ⟩ := th_ex h lη kk
  have rw' := row_eq' (e := e) Λ' ι (d := z₀) rfl
  obtain ⟨Θ, qΘ, hρ, fin⟩ := core' (S := π.w.S) (W := W) (E := E) (ν := ν) (C := card (Γ × Fin c.d₀)) (I := Λ.I ι) (I' := Λ'.I ι) (t := (tI e i).ix) (m := fun j y z => π.o.rd j (Λ'.row ι e (p ^ η j * a j) j y z)) (q := fun _ => q)
    (C' := C * c.d₀) (d := fun _ => lex) (d' := fun j y => lex (dI _ _ j y.2.1).2)
    (fun j => ⟨fun x => (((x.1.1, (dI _ _ j x.1.2).1), x.2), (dI _ _ j x.1.2).2), fun y => ((y.1.1.1, (dI _ _ j).symm (y.1.1.2, y.2)), y.1.2), fun _ => by simp, fun _ => by simp⟩)
    (fun j => ⟨fun y => ((t j (rep j (sh j y.2.1)) y.1.1, y.1.2), y.2), fun y => (((t j (rep j (sh j y.2.1))).symm y.1.1, y.1.2), y.2), fun _ => by simp, fun _ => by simp⟩)
    (fun _ => le_rfl) (fun _ => congrArg Fin.val ((equivFin _).apply_symm_apply _)) ((cE.and s₁).mono fun j k => by
      have : card (ι.ι j) * (card (c.X j).G * c.d₀) * (card (o.ix.ι j) * card (Λ₀.a.ix.ι j)) ≤ C * c.d₀ * (card (ι.ι j) * card (o.ix.ι j) * (card (Sh.ι j) * card (Λ₀.a.ix.ι j))) :=
        le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ k.2))) (le_of_eq (by ring))
      simp only [E, card_prod, cβ, k.1]; exact_mod_cast this) qT qθ ((h.and (kk.and (ev.and rw'))).mono fun j k => ⟨fun y w n => congrArg (fun m => lex (dI _ _ j m).2) (sp j y w n).2.2.symm, fun y z => by
      rw [sθ, if_pos rfl]
      refine (Finset.sum_congr rfl fun s _ => congrArg _ ((k.2.2.1 _).2 _ _)).trans ((reduction_sum_mul (fun _ => k.1.mem.2.2.1 _ _) fun _ => (k.2.2.1 _).1).trans ?_)
      have b := k.1.row τ (sh j y.1.1.2.1) y.1.2 y.1.1.1.1 y.1.1.2.2 y.1.1.1.2 z₀ (eC j z) ((k.2.1 _).1 ⟨_, rfl⟩)
      refine (congrArg (π.o.rd j) ((Finset.sum_congr rfl fun s _ => by rw [er]).trans b)).trans ?_
      rw [k.2.2.2]
      by_cases d : y.1.2 = z.1.2
      · rw [if_pos d]; exact congrArg (π.o.rd j) (if_congr ⟨fun h => h.1.symm, fun h => ⟨h.symm, d.symm⟩⟩ rfl rfl)
      · rw [if_neg d, if_neg fun h => d h.2.symm, Pw.placeReduction_zero]⟩)
  refine ⟨ψ, _, Θ, ψO_on hx my (cu τ).2.2.1, qΘ, .of_forall fun j y z n => ?_, fun u m =>
    ⟨⟨fun _ _ _ _ => rfl, ⟨card (Γ × Fin c.d₀), fun _ => le_rfl⟩, ⟨qT, h.mono fun j k μ => ⟨fun y z => (low_int (k.low _ _) _).1, fun y z => (low_int (k.low _ _) _).2 μ⟩⟩, c.g.hK.cp_mem _ _ _ _ (c.heightBound_admissible H) _ m.2⟩, ?_⟩⟩
  · obtain ⟨y, n, k⟩ := hρ j y z n
    rw [k]
    exact ⟨(sp j y z n).1.symm, fun u => congrArg (fun g : ExponentBox₅ (Λ₀.a.e j) => (g u : ℕ)) (sp j y z n).2.1.symm⟩
  · refine Eq.trans ?_ (fin _ _ _ (im l4 Λ' ι (fun j => p ^ η j * a j) (fun j => η j + η j) _ x' (by simpa [Lil, add_div] using Tendsto.add lη lη)
      ((h.and rw').mono fun j k => ⟨power_mem_aux _ k.1.mem.2.1, inv_pow_le_norm_pow_mul _ k.1.big, fun y z => ⟨?_, Pw.placeReduction_eq_projection _⟩⟩) u m.1)
      (xs Λ xΛ l4 ι u m.1 Λ' (tI e i) (fun _ => .refl _) (dI _ _) e u _ (up_refl m.1) x' (wh Λ' (((ws l4).ex Λ').1 x') l4 x' ι u m.1) (.inr (o₁.mono fun j k i' b => ?_))
        (.of_forall fun j => ⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun y i => congrArg Fin.val (finProdFinEquiv.apply_symm_apply (y i)).symm, fun _ => rfl⟩)))
    · rw [ev_eq]
    · rw [k.2]; split_ifs
      exacts [power_mem_aux _ (k.1.mem.2.2.2.2 _ _), zero_mem _]
    · change ite _ _ _ = _
      split_ifs with d
      exacts [le_antisymm (d ▸ b.trans_eq (d ▸ k)) (e.pos _ _), rfl]
theorem degreeOnePoint_of_wholeJets (a : WholeJetsIsometricOnLow) (b : BranchesFirstProperty) (d : BranchesSecondProperty) (f : WholeJetsAreImages) : BranchesConclusion := fun k A dg s s' => by
  filter_upwards [a k A dg s s', b k A dg s s', d k A dg s s', f k A dg s s'] with C a b d f K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ p _ π e i x H F td
  exact degree_one_point_result F td (b _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ p π e) (fun Λ h l => (a _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ p π e Λ h l).2.1)
    (fun Λ h l ι u m => ((d _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ p π e i Λ h l).val ι u m).1) (f _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ p π e)

end TranscendenceDegreeOne.E
