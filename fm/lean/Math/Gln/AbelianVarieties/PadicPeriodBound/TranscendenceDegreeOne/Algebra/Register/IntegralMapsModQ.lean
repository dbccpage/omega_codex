import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ReadingAtLargePrimes
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.SubstitutionMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.JetsToModules

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial hiding funext
open MumfordTateTateForms.AW Lg
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
theorem boxSum_map_auxiliary {X Y : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {f : X → Y} (h : Iso f) {y : ℕ → X} {z : ℕ → Y} :
    ∀ N, (∀ i < N, f (y i) = z i) → f (boxSum y N) = boxSum z N
  | 0, _ => nrm_eq_zero.1 ((h.nrm_eq _).trans nrm_zero)
  | N + 1, e => (h.box _ _).trans (congrArg₂ _ (boxSum_map_auxiliary h N fun i l => e i (by omega)) (e N (by omega)))
theorem linearIndependent_pi_single_intCast {R σ τ : Type} [CommRing R] [DecidableEq τ] {ρ : σ → τ} (h : ρ.Injective) : LinearIndependent R fun α y => ((Pi.single (ρ α) 1 : τ → ℤ) y : R) := by
  convert (Pi.linearIndependent_single_one τ R).comp ρ h using 2 with α
  ext y; simp [Pi.single_apply]
theorem p_zero {L : Type} [Field L] (v : Plc L) : (v.p.1 : v.k) = 0 := (map_natCast v.ρ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 v.mem)
theorem atom_congr_mod_prime_pow {w} {𝒮 : U.PrimeJetSystems A w} {q t a b} {σ : Type} [Fintype σ] {d} {V V' : σ → NameSampleSpace → ℤ}
    (h : ∀ α, Loc (V α) ∧ Loc (V' α) ∧ ∀ ω, (V α ω : ZMod (q.1 ^ w)) = V' α ω) : zm 𝒮 q t a b d V = zm 𝒮 q t a b d V' :=
  congrArg (fun P : (σ → NameSampleSpace → ZMod (q.1 ^ w)) → Prop => if h : ∃ E, P E then U.zs 𝒮 q t a b d h.choose else 0) (funext fun E => propext
    (and_congr_right fun _ => forall_congr' fun α => and_congr (iff_of_true (h α).1 (h α).2.1) (by simp only [JetTheory.rs, (h α).2.2])))
theorem lift₁ {b : Base} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k) {ι ν : ExponentialSizeIndexSets b}
    {t a : Mat k (ι.mul ν) (ι.mul ν)} {γ : Mat k ι ι} (q : IsQuasiIsomorphism₂ t) (p : IsQuasiIsomorphism₂ γ) (e : ∀ j, t j * γ j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (k j)) = γ j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (k j)) * a j)
    {y y'} (h : IsQuasiIsomorphism₂ a → S.op a (S.cp 1 y) = S.cp 1 y') : S.op t (S.cp 1 (S.op γ y)) = S.cp 1 (S.op γ y') := by
  have p' := p.kron (IsQuasiIsomorphism₂.one (ι := ν))
  have s := (IsQuasiIsomorphism₂.of_mul (funext e ▸ q.mul p') (.refl _)).2
  rw [← operator_kronecker_copies S p, ← operator_kronecker_copies S p, ← h s, ← S.op_mul _ _ q p', ← S.op_mul _ _ p' s, funext e]
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {σ : Type} [Fintype σ] {e e' : c.Fm σ} {f f' : ℕ → σ → NameSampleSpace → ℤ} {ρ : ∀ j, σ → c.LevelRowIndex j} {d : σ → ℕ}
theorem Sm'.sub (h : c.Sm' e f) (P : σ → Prop) : c.Sm' (σ := {α // P α}) (fun j α => e j α.1) fun j α => f j α.1 :=
  ⟨let ⟨b, I, a⟩ := h.1; ⟨fun j α => b j α.1, I, a.mono fun _ ⟨J, a, a'⟩ => ⟨J, fun α => a α.1, a'⟩⟩,
    h.2.mono fun _ a => ⟨a.1.comp _ Subtype.val_injective, fun α => a.2 α.1⟩⟩
theorem loc_ξ {j} {Γ : Type} {g : NameSampleSpace → ℤ} (h : Loc g) (F : ℤ → (c.Co j → ℤ) → Γ) : Loc fun ω => F (g ω) fun s => c.ξ j s ω :=
  (h.pair (JetTheory.Loc.pi fun _ => U.loc_iv _ _)).comp fun y => F y.1 y.2
theorem Ad.lc (h : c.Ad f) : ∀ᶠ j in c.UU, ∀ α, Loc (f j α) := let ⟨b, _, a⟩ := h
  a.mono fun j ⟨J, a, _⟩ α => by simpa [lin] using loc_ξ (c := c) ⟨J, a α⟩ fun y z => y + ∑ s, b j α s * z s
theorem loc_form {j} {g : NameSampleSpace → ℤ} (h : Loc g) (u : c.LevelEntryIndex j → ℤ) (e) : Loc (form j u e + g) := by
  have := loc_ξ (c := c) h fun y z => ∑ x, e x.1 * u x * z x.2 + y
  exact this
theorem tight_register_mod_q (i : c.WindowInRange v) {ι : ExponentialSizeIndexSets c.b} (V : U.IntegerVariableFamily ι σ) : Tight (fun j => A.res (v j).p) fun j s => zq v j d (V j s) := by
  simpa only [zq, U.jetSum_eq_of_coefficients] using U.tight_intJetSum (𝒮 := c.𝒮) (a := fun j => U.cf _ _ (c.a₀ j) (c.sc 4 j) d) i.scale_at_large_prime (fun _ => U.sum_jetCoeff_le_one d) V
theorem nz_congr (i : c.WindowInRange v) (a : c.Ad f) (a' : c.Ad f') (h : ∀ᶠ j in c.UU, ∀ α, (∀ y, (e j α y : ZMod (pw v (2 * k) j)) = e' j α y) ∧
    ∀ ω, (f j α ω : ZMod (pw v (2 * k) j)) = f' j α ω) : nz v d e f = nz v d e' f' := by
  refine congrArg (inv (c.pl v).S ((c.pl v).S.op (κ := WindowMonomialIndex v) fun j => jet v j _)) (Sys.par_congr _ (tight_register_mod_q i _) ?_)
  filter_upwards [a.lc, a'.lc, h] with j a a' h
  refine funext fun s => atom_congr_mod_prime_pow fun α => ⟨loc_form (a α) _ _, loc_form (a' α) _ _, fun ω => ?_⟩
  simp only [form, Pi.add_apply, Int.cast_add, Int.cast_sum, Int.cast_mul, (h α).1, (h α).2]
variable (v) in
abbrev md (j : ℕ) (a : ℤ) : ℤ := a % pw v (2 * k) j
theorem entry_size_le_pow (i : c.WindowInRange v) : ∀ᶠ j in c.UU, ∀ a, |md v j a| ≤ c.Q j ^ (2 * k + 1) := (i.eventually_windowPower_bounds₂ (2 * k)).mono fun j h a =>
  have p : (0 : ℤ) < pw v (2 * k) j := Nat.cast_pos.2 (pow_pos (v j).p.2.pos _)
  (abs_of_nonneg (Int.emod_nonneg _ p.ne')).trans_le ((Int.emod_lt_of_pos _ p).le.trans (by exact_mod_cast h.2.2))
theorem Adm.md (h : c.Adm f) : c.Adm fun j α ω => md v j (f j α ω) := h.imp fun _ h => h.mono fun _ ⟨J, a, a'⟩ => ⟨J, fun α _ _ z => congrArg _ (a α z), a'⟩
theorem ad_lin (h : c.Adm f) (b : ∀ j, σ → c.Co j → ℤ) : c.Ad fun j α => f j α + c.lin j (b j α) := ⟨b, by simpa using h⟩
theorem small_mod_add_linear (i : c.WindowInRange v) (h : c.Adm f) (b : ∀ j, σ → c.Co j → ℤ) (u : ∀ᶠ j in c.UU, LinearIndependent ℤ (e j) ∧ ∀ α y, |e j α y| ≤ c.Q j ^ (2 * k + 1)) :
    c.Sm' e fun j α => (fun ω => md v j (f j α ω)) + c.lin j fun s => md v j (b j α s) := ⟨ad_lin h.md _, by
  filter_upwards [u, entry_size_le_pow i, μ_LP, (((c.J_τ' 1).trans (by simpa using c.τ_Q 1)).const (card 𝒞)).lt] with j u z y q
  have Λ := c.lam_ge
  have p : ∀ i i', i ≤ i' → (c.Q j : ℤ) ^ i ≤ c.Q j ^ i' := fun i i' l => pow_le_pow_right₀ (by omega) l
  simp only [LP, Nat.cast_pow]
  refine ⟨u.1, fun α => ⟨fun y => (u.2 α y).trans (p _ _ (by omega)), fun ω => (abs_add_le _ _).trans (le_trans (add_le_add ((z _).trans (p _ (2 * k + 1 + 4 * c.lam) (by omega)))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ ((c.Q j : ℤ) ^ (2 * k + 1 + 4 * c.lam)) fun s _ => ?_))) ?_)⟩⟩
  · haveI : NeZero (c.μ s.1 j) := ⟨(c.μ_pos _ _).ne'⟩
    have : |c.ξ j s ω| ≤ c.Q j ^ (4 * c.lam) := by
      rw [ξ, iv, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le.trans ((y s.1).2.trans_eq (one_mul _))
    rw [abs_mul]
    exact (mul_le_mul (z _) this (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · refine le_trans ?_ (p (2 * k + 1 + 4 * c.lam + 1) _ (by omega))
    have : (card 𝒞 * c.J j + 1 : ℤ) ≤ c.Q j := by rw [pow_one] at q; exact_mod_cast q
    simp only [Finset.card_univ, card_prod, Fintype.card_fin, nsmul_eq_mul, pow_succ _ (2 * k + 1 + 4 * c.lam)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ c.Q j ^ (2 * k + 1 + 4 * c.lam) by positivity)]⟩
theorem eventually_abs_rowForm_le_pow : ∀ᶠ j in c.UU, ∀ i α y, |c.sg ρ j α y| ≤ c.Q j ^ i := (c.Q_top.eventually_ge_atTop 1).mono fun j q i α y =>
  le_trans (by rw [sg, Pi.single_apply]; split_ifs <;> simp) (one_le_pow₀ (by exact_mod_cast q))
theorem small_rowForm_mod (i : c.WindowInRange v) (h : c.Adm f) (r : ∀ᶠ j in c.UU, (ρ j).Injective) : c.Sm' (c.sg ρ) fun j α ω => md v j (f j α ω) := by
  simpa [show ∀ j, c.lin j (fun _ => 0) = 0 from fun j => funext fun _ => by simp [lin]] using
    small_mod_add_linear (e := c.sg ρ) i h 0 ((r.and eventually_abs_rowForm_le_pow).mono fun _ a => ⟨linearIndependent_pi_single_intCast a.1, a.2 _⟩)
theorem independent_rowForm {p} (r : ∀ᶠ j in c.UU, (ρ j).Injective) : Ind (c := c) p (c.sg ρ) := r.mono fun _ => linearIndependent_pi_single_intCast
theorem eq_reduce_mod_of_admissible (i : c.WindowInRange v) (h : c.Adm f) : nz v d e f = nz v d e fun j α ω => md v j (f j α ω) :=
  nz_congr i h.ad h.md.ad (.of_forall fun _ _ => ⟨fun _ => rfl, fun _ => (ZMod.intCast_mod _ _).symm⟩)
theorem single_vecMul_eq_row₂ {j α} {R τ : Type} [CommRing R] (t : Matrix (c.LevelRowIndex j) τ R) : (fun y => (c.sg ρ j α y : R)) ᵥ* t = t (ρ j α) := by
  ext; simp [sg, vecMul, dotProduct, Pi.single_apply]
abbrev CommutativeCoefficients₂.cast (o : c.CommutativeCoefficients₂ fun _ => ℤ) (R : ℕ → Type) [∀ j, CommRing (R j)] : c.CommutativeCoefficients₂ R := { ν := o.ν, 𝔞 := o.𝔞, r := fun j => (Int.castRingHom _).mapMatrix.comp (o.r j) }
variable (v) in
abbrev gh {j} {R : Type} [CommRing R] (h : c.LevelAffineMap j (Wt v j R)) (r : ℕ) : c.LevelAffineMap j R := Aff.map (WittVector.ghostComponent r) h
abbrev Act (i d : σ → ℕ) (r : ℕ) := {α // i α ≤ r ∧ r < i α + d α}
theorem lift₀ {ι : ExponentialSizeIndexSets c.b} (o : c.CommutativeCoefficients₂ fun _ => ℤ) {t a : Mat o.𝔞 ι ι} {γ : ∀ j (R : Type) [CommRing R], Matrix (ι.ι j) (ι.ι j) R}
    (m : ∀ j R [CommRing R], (γ j ℤ).map (Int.castRingHom R) = γ j R) (e : ∀ j, t j * γ j _ = γ j _ * a j) (p : IsQuasiIsomorphism₂ (ι := ι) (κ := ι) fun j => γ j (c.F.L j))
    (q : IsQuasiIsomorphism₂ ((o.cast (c.pl v).K).on t)) {y y'} (h : IsQuasiIsomorphism₂ ((o.cast c.K.K).on a) → c.K.S.op ((o.cast c.K.K).on a) (c.K.S.cp 1 y) = c.K.S.cp 1 y') :
    (c.pl v).S.op ((o.cast (c.pl v).K).on t) ((c.pl v).S.cp 1 (c.red v (c.K.S.op (fun j => γ j _) y))) = (c.pl v).S.cp 1 (c.red v (c.K.S.op (fun j => γ j _) y')) := by
  have e₀ : ∀ (R : ℕ → Type) [∀ j, CommRing (R j)], (fun j => (o.on t j).map ((↑) : ℤ → R j)) = (o.cast R).on t := fun _ _ => rfl
  have r := int_op (ι := ι.mul o.ν) (κ := ι.mul o.ν) (o.on t) v
  rw [e₀, e₀] at r
  have u := lift₁ c.K.S (r q).1 p (fun j => by
    rw [← m, ← blockSubst_intCast_eq_kronecker ((o.cast c.K.K).r j), m]
    exact (blockSubst_mul _ _ _).symm.trans ((congrArg (thr _) (e j)).trans (blockSubst_mul _ _ _))) h
  have w : ∀ x : c.K.S.X ι, (c.pl v).S.cp (ν := o.ν) 1 (c.red v x) = c.red v (c.K.S.cp 1 x) := fun x => (c.g.toGlobalLocalConeSystem.red_cp v ι o.ν 1 x).symm
  rw [w, w, ← u]
  exact ((r q).2 _).symm
theorem lift (al : Alg v) (g : GhS v e f) (g' : GhS v e' f') {i : σ → ℕ} (u : ∀ α, i α + d α ≤ 2 * k) (o : c.CommutativeCoefficients₂ fun _ => ℤ) (h : ∀ j, c.LevelAffineMap j (Wt v j (o.𝔞 j)))
    (q : IsQuasiIsomorphism₂ ((o.cast (c.pl v).K).on (M := WindowMonomialIndex v) fun j => tauM v j (h j))) (a : IsQuasiIsomorphism₂ ((o.cast c.K.K).on (M := WindowMonomialIndex v) fun j => affM v j (gh v (h j))) → ∀ r < 2 * k,
      c.K.S.op ((o.cast c.K.K).on (M := WindowMonomialIndex v) fun j => affM v j (gh v (h j))) (c.K.S.cp 1 (hon v r (σ := Act i d r) (fun j α => e j α.1) fun j α => f j α.1)) =
        c.K.S.cp 1 (hon v r (σ := Act i d r) (fun j α => e' j α.1) fun j α => f' j α.1)) :
    (c.pl v).S.op ((o.cast (c.pl v).K).on (M := WindowMonomialIndex v) fun j => tauM v j (h j)) ((c.pl v).S.cp 1 (nz v d e f)) = (c.pl v).S.cp 1 (nz v d e' f') := by
  rw [← g.wd i d u, ← g'.wd i d u]
  refine lift₀ o (γ := gamM v) (fun j R _ => gamM_map v j _) (fun j => tauM_gamM v j _) (.unit al.gam) q fun s => ?_
  rw [wd, wd, boxSum_map_auxiliary (c.K.S.cp_iso 1) _ fun _ _ => rfl, boxSum_map_auxiliary (c.K.S.cp_iso 1) _ fun _ _ => rfl]
  exact boxSum_map_auxiliary (c.K.S.op_iso _ s) _ (a s)
theorem tauMatrix_congr_of_dvd {j} {g g' : c.LevelAffineMap j ℤ} (a : ∀ y z, (pw v (2 * k) j : ℤ) ∣ g.a y z - g'.a y z) (b : ∀ y z, (pw v (2 * k) j : ℤ) ∣ g.b y z - g'.b y z) :
    tauM v j (R := (v j).k) (Aff.map (Int.castRingHom _) g) = tauM v j (Aff.map (Int.castRingHom _) g') :=
  have : ∀ s t : ℤ, (pw v (2 * k) j : ℤ) ∣ s - t → (s : Wt v j (v j).k) - t ∈ VI _ _ (2 * k) := fun s t ⟨u, h⟩ => by
    rw [← Int.cast_sub, h]; push_cast; exact Ideal.mul_mem_right _ _ (pow_mem_verschiebungIdeal (p_zero _) (natCast_mem_verschiebungIdeal_one (p_zero _)) _)
  tauM_congr v j (fun _ _ => this _ _ (a _ _)) fun _ _ => this _ _ (b _ _)
theorem exp_ne (r : ℕ) : ∀ᶠ j in c.UU, c.Q j ^ r * c.D₁ j ≠ 0 := ((c.Q_top.eventually_gt_atTop 0).and D₁_pos).mono fun _ a => (mul_pos (pow_pos a.1 _) a.2).ne'
variable (i : c.WindowInRange v) (al : Alg v) (af : c.AllK fun v _ _ r e f => AffS v r e f) (G : ∀ (e : c.Fm σ) f, c.Sm' e f → Ind (c := c) (fun j => (v j).p) e → GhS v e f)
  (r : ∀ᶠ j in c.UU, (ρ j).Injective) (a : c.Adm f) (u : ∀ α, d α ≤ 2 * k)
include i al af G r a u
theorem act_integral_affine_mod_q (g : ∀ j, c.LevelAffineMap j ℤ) (h : ∀ᶠ j in c.UU, ¬((v j).p.1 : ℤ) ∣ (g j).a.det) :
    (c.pl v).S.op (fun j => tauM v j (Aff.map (Int.castRingHom _) (g j))) (nz v d (c.sg ρ) f) =
      nz v d (fun j α => (g j).a (ρ j α)) fun j α => f j α + c.lin j ((g j).b (ρ j α)) := by
  let g' : ∀ j, c.LevelAffineMap j ℤ := fun j => ⟨(g j).a.map (md v j), (g j).b.map (md v j)⟩
  have q : IsQuasiIsomorphism₂ (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => tauM v j (R := (v j).k) (Aff.map (Int.castRingHom _) (g j)) := .unit (h.mono fun j h => by
    obtain ⟨s, t, z⟩ := (((Nat.prime_iff_prime_int.1 (v j).p.2).coprime_iff_not_dvd.2 h).pow_left (m := 2 * k))
    have z : (pw v (2 * k) j : ℤ) ∣ t * (g j).a.det - 1 := ⟨-s, by push_cast; linarith⟩
    refine .of_mul_eq_one_right (tauM v j (Aff.map (Int.castRingHom _) ⟨t • (g j).a.adjugate, -(t • (g j).a.adjugate * (g j).b)⟩)) ?_
    rw [← tauM_mul, ← map_mul, tauMatrix_congr_of_dvd (g' := 1) (fun y y' => ?_) fun y y' => ?_, map_one, tauM_one]
    · rw [Aff.mul_a, Matrix.mul_smul, mul_adjugate, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      exact (z.mul_right ((1 : Matrix _ _ ℤ) y y')).trans (sub_one_mul _ _).dvd
    · rw [Aff.mul_b, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_smul, mul_adjugate, smul_smul, Matrix.smul_mul, Matrix.one_mul]
      exact (z.mul_right ((g j).b y y')).neg_right.trans (Eq.dvd (show _ = -(_ * (g j).b y y') + (g j).b y y' - 0 by ring)))
  have dt : ∀ᶠ j in c.UU, ((g' j).a.map (Int.castRingHom (ZMod (v j).p.1))).det ≠ 0 := h.mono fun j h z => h (by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← z]
    refine ((Int.castRingHom (ZMod (v j).p.1)).map_det (g j).a).trans (congrArg det (Matrix.ext fun y y' => (ZMod.intCast_eq_intCast_iff _ _ _).2 ?_))
    exact ((Int.mod_modEq _ _).symm).of_dvd (by push_cast; exact dvd_pow_self _ (by have := c.pos; omega)))
  have s := small_rowForm_mod i a r
  have s' := small_mod_add_linear (e := fun j α => (g' j).a (ρ j α)) i a (fun j α => (g j).b (ρ j α)) ((dt.and (r.and (entry_size_le_pow i))).mono fun j z =>
    ⟨(linearIndependent_rows_of_det_ne_zero fun o => z.1 (((Int.castRingHom (ZMod (v j).p.1)).map_det (g' j).a).symm.trans (by rw [o, map_zero]))).comp _ z.2.1, fun _ _ => z.2.2 _⟩)
  let o : c.CommutativeCoefficients₂ fun _ => ℤ := { ν := one c.b, 𝔞 := fun _ => ℤ, r := fun _ => scalar _ }
  have z : (o.cast (c.pl v).K).on (M := WindowMonomialIndex v) (fun j => tauM v j (Aff.map (Int.castRingHom _) (g' j))) =
      fun j => tauM v j (R := (v j).k) (Aff.map (Int.castRingHom _) (g j)) ⊗ₖ (1 : Matrix Unit Unit (v j).k) := funext fun j => by
    rw [tauMatrix_congr_of_dvd (g' := g' j) (fun _ _ => (Int.mod_modEq _ _).dvd) fun _ _ => (Int.mod_modEq _ _).dvd,
      show Aff.map (Int.castRingHom (Wt v j (v j).k)) (g' j) = Aff.map (WittVector.map (Int.castRingHom _)) (Aff.map (Int.castRingHom _) (g' j)) from
        Aff.ext (Matrix.ext fun _ _ => (map_intCast (WittVector.map (p := (v j).p.1) (Int.castRingHom (v j).k)) _).symm)
          (Matrix.ext fun _ _ => (map_intCast (WittVector.map (p := (v j).p.1) (Int.castRingHom (v j).k)) _).symm), ← tauM_map]
    exact blockSubst_intCast_eq_kronecker _ _
  have := lift al (G _ _ s (independent_rowForm r)) (G _ _ s' ((dt.and r).mono fun j z => (linearIndependent_rows_of_det_ne_zero z.1).comp _ z.2)) (i := 0) (d := d) (by simpa using u) o
    (fun j => Aff.map (Int.castRingHom _) (g' j))
    (by rw [z]; exact q.kron .one) fun p t l => (af v i _ t l _ _ (s.sub _)).aff _ _ (fun j α => (g' j).b (ρ j α.1)) _ _ (s'.sub _) p ((exp_ne _).mono fun j z α => ⟨rfl, fun y => by
      rw [single_vecMul_eq_row₂, sub_eq_zero.2, zero_pow z]
      cases y <;> exact map_intCast (WittVector.ghostComponent t) _⟩)
  rw [z] at this
  rw [eq_reduce_mod_of_admissible i a, ((c.pl v).S.cp_iso _).1.injective ((operator_kronecker_copies (ν := S.one c.b) (c.pl v).S q 1 _).symm.trans this)]
  exact nz_congr i s'.1 (ad_lin a _) (.of_forall fun j α => ⟨fun _ => ZMod.intCast_mod _ _, fun ω => by
    simp only [lin, Pi.add_apply, Int.cast_add, Int.cast_sum, Int.cast_mul, ZMod.intCast_mod]⟩)
end Rc

end TranscendenceDegreeOne.E
