import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.OnePoint

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open S

theorem S.exists_mvPolynomial_approx_of_level_empty {q n g : ℕ} [Fact q.Prime] {κ v : Type} {Y : Amb q n g κ} {γ : v → Y.A} {m D x} (h : Y.Lv γ m D ∅ x) :
    ∃ P : MP v ℤ, P.totalDegree ≤ D ∧ ‖x - MvPolynomial.aeval γ P‖ ≤ (q : ℝ)⁻¹ ^ m := by
  obtain ⟨P, a, b⟩ := h
  rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval₂_C, ← inv_pow] at b
  exact ⟨_, a 0, b⟩

theorem coreRow_of (hUni : UniRow) (hEx : ExRow) (hHor : HorRow) (hMov : MovRow) (hNat : NatRow) (hMul : MulRow) (hHat : HatRow) (hLift : LiftRow)
    (hDer : DerRow) (hSm : SiegelFamiliesDef5) (hTf : TfRow) (hFld : FldRow) (hDeg : DegRow) (hEnd : EndRow) (hSl : Slow2) : CoreRow := by
  intro K₀ n g Φ Z c l _ hS h J _ z al
  rcases isEmpty_or_nonempty J with _ | ⟨⟨o⟩⟩
  · exact ⟨K₀, hS.fin, fun m => ⟨0, fun q _ j _ _ => ⟨0, 0, by simp, by simp, isEmptyElim⟩⟩⟩
  haveI := Fintype.ofFinite J
  haveI := hS.fin
  choose K' k1 k2 using fun i => hFld _ _ _ Φ Z c l hS h (z i) (al i)
  haveI := fun i => (al i).2
  obtain ⟨K, fd, a1, a2⟩ : ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ (∀ i, Φ.fld (z i) ≤ K) ∧ ∀ i, K' i ≤ K :=
    ⟨(⨆ i, Φ.fld (z i)) ⊔ ⨆ i, K' i, inferInstance, fun i => (le_iSup (fun i => Φ.fld (z i)) i).trans le_sup_left, fun i => (le_iSup K' i).trans le_sup_right⟩
  have k0 : K₀ ≤ K := le_sup_left.trans (a1 o)
  obtain ⟨M₁, m1, s1⟩ := (hSm _ _ _ Φ Z c l hS h K₀ le_rfl hS.fin).1
  obtain ⟨M₂, m2, s2⟩ := (hTf _ _ _ Φ Z c l hS h K₀ le_rfl hS.fin).1
  have m0 := mul_ne_zero m1 m2
  obtain ⟨⟨A, X, m⟩, R, -⟩ := hDer _ _ _ Φ Z c l hS h (IntegersAwayFrom₂ K₀ (M₁ * M₂))
  replace R : X.Rules := R A X m
  have sm := s1 _ m0 (dvd_mul_right _ _) A X m
  choose O' A' X' C₁ m' hO fb using fun i => fibre hDer hSm hTf hEnd hHat hLift hEx hMul hS h (al i) (a1 i) (fun φ a e =>
    ⟨by
      obtain ⟨e, s, H, b1, b2⟩ := (k2 i φ a e).1
      exact ⟨e, s, H, fun t k => ⟨(b1 t k).1, fun d => a2 i ((b1 t k).2.1 d), (b1 t k).2.2⟩, b2⟩, fun s t => a2 i ((k2 i φ a e).2 s t)⟩) m0
  choose C₂ sl using fun i => hSl _ _ _ Φ Z c l hS h (z i) (al i)
  obtain ⟨x₀, hx₀⟩ := tot_onto hS h (al o).1
  let w₀ : Tot Φ Φ.T := ⟨(z o, x₀), (al o).1, hx₀⟩
  have vK := val_mem m (fun c k => k0 (mem_field_of_mem_localizedIntegers₂ k)) w₀ (a1 o)
  obtain ⟨M₃, m3, dn⟩ := den K (ConstantsSubring X) fun c ⟨x, e⟩ => by have := vK x; rwa [e] at this
  obtain ⟨a, ha⟩ := ex_a m
  obtain ⟨d, hd⟩ := ex_d m
  obtain ⟨P, hP⟩ := ex_P m
  haveI := model_baseRing_isNoetherianRing le_rfl m
  refine ⟨K, fd, fun k => ?_⟩
  obtain ⟨C, dg⟩ := hDeg _ _ _ Φ Z c l hS h _ m0 A X (fun b => (cond b a d).1) m sm (fun w => ⟨congrFun ha w, congrFun hd w⟩) k
  refine ⟨(Φ.d.totalDegree + 1) * C + C + ∑ i, (C₁ i + C₂ i) + M₁ * M₂ + M₃ + 3, fun q _ j hq hj => ?_⟩
  have hc : ∀ i, C₁ i + C₂ i ≤ q := fun i => by
    have := Finset.single_le_sum (f := fun i => C₁ i + C₂ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  have gd := fun i => (sl i q j (by have := hc i; omega)).1
  have nd : ¬q ∣ M₁ * M₂ := fun e => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero m0) e; omega
  have nO : ∀ c ∈ (IntegersAwayFrom₂ K₀ (M₁ * M₂) : Set ℂ), ‖j c‖ ≤ 1 := fun c => padic_norm_le_one_of_mem_localizedIntegers j nd
  have vl := val_le m h nO w₀ (al o).1 (gd o)
  have h1 : ∀ c ∈ ConstantsSubring X, ∃ a, zc' q a = j c := fun c ⟨x, e⟩ => by have := exists_padicIntToComplex_eq (hj _ (vK x)) (vl x); rwa [e] at this
  obtain ⟨Λ, _, ρ, b1, b2, h2, D, d1, d2⟩ := place R h1 fun N => dn q j N fun e => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero m3) e; omega
  have nt : Nontrivial Λ := not_subsingleton_iff_nontrivial.1 fun _ => (qi1 (q := q)).not_ge (by
    simpa using norm_le_of_mem_levelIdeal ((j.comp (Pi.evalRingHom _ w₀)).comp (fn X)) vl (fun x c e => (congrArg (‖j ·‖) (congrFun e w₀)).le)
      (((h2 1).2 1).1 ⟨0, Subsingleton.elim _ _⟩))
  obtain ⟨Y, π, e, H, -⟩ := hHat q n g Φ.ι A Λ X 1 ρ (by omega) m.gen R sm (s2 _ m0 (dvd_mul_left _ _) A X m q Fact.out nd) (one_mem _) (by simp) b1 b2 nt
    D (fun ν x _ => d1 ν x) d2
  obtain ⟨F, T', fr, hT, hy, lv⟩ := dg q j Λ ρ Y π e (by omega) (fun c k => hj c (k0 k)) H h2
  obtain ⟨T, rfl⟩ : ∃ T : Mx g Y.X.L, T.map Subtype.val = T' := ⟨of fun s t => ⟨_, hT.2.choose_spec.1 s t⟩, rfl⟩
  choose Q q1 q2 using fun s : _ × _ => exists_mvPolynomial_approx_of_level_empty (lv s.1 s.2)
  have e1 : ((q : ℝ) ^ (k + 1))⁻¹ ≤ (q : ℝ)⁻¹ ^ k := by rw [← inv_pow]; exact pow_le_pow_of_le_one qi0.le qi1.le k.le_succ
  obtain ⟨φ, δ, p1, p2, p3⟩ := deg (j.comp (IntegersAwayFrom₂ K₀ Φ.b).subtype) (ε := ((q : ℝ) ^ (k + 1))⁻¹) (by positivity)
    (by rw [← inv_pow]; exact pow_lt_one₀ qi0.le qi1 k.succ_ne_zero)
    (fun c => (h1 c (ex_b m c.2)).elim fun u hu => by have := exists_nat_approx_padicIntEmbedding u (k + 1); rwa [hu] at this) Φ.d Q q1
  have dl : (Φ.d.totalDegree + 1) * (C * q) ≤ ((Φ.d.totalDegree + 1) * C + C + ∑ i, (C₁ i + C₂ i) + M₁ * M₂ + M₃ + 3) * q := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨of fun s t => φ (s, t), δ, p1.trans dl, fun s t => (p2 _).trans dl, fun i => ?_⟩
  obtain ⟨ρ', Y', π', e', E, T₀, H', f1, f2, f3, f4, f5⟩ := fb i q j (by have := hc i; omega) hj (gd i)
  refine ⟨_, f4, f5, fun x hx => ?_⟩
  obtain ⟨ε, t1, t2, t3, t4, t5⟩ := point hMov hUni hNat hHor hS h (al i).1 (gd i) (hO i) nO m R (m' i) H (hat_et H h m R h1 h2) h2 fr hy hT H' f1 f2 f3 hx
  let ε' := (ε.comp e.toRingHom).comp ρ
  have u1 : ε'.comp P = MvPolynomial.eval₂Hom (j.comp (IntegersAwayFrom₂ K₀ Φ.b).subtype) x := MvPolynomial.ringHom_ext
    (fun c => (t3 _ c ((hP _).trans (funext fun w => MvPolynomial.aeval_C _ c))).trans (MvPolynomial.eval₂Hom_C (j.comp (IntegersAwayFrom₂ K₀ Φ.b).subtype) x c).symm) fun ν => by
      rw [MvPolynomial.eval₂Hom_X', ← t4, ← hat_y H R, RingHom.comp_apply, show P (.X ν) = yL R ν from
        fn_inj ((hP _).trans (funext fun w => (MvPolynomial.aeval_X _ ν).trans ((m.val w).2.2.1 ν).symm))]; rfl
  have u2 : ε' (P Φ.d) = MvPolynomial.eval₂ (j.comp (IntegersAwayFrom₂ K₀ Φ.b).subtype) x Φ.d := DFunLike.congr_fun u1 Φ.d
  have di : P Φ.d * d = 1 := fn_inj (by rw [map_mul, hP, hd, map_one]; exact funext fun w => mul_inv_cancel₀ (h.dom.2.2 _ w.2.1))
  obtain ⟨r1, r2⟩ := p3 x (Φ.val j (z i) x Φ.a) (fun ν => t4 ν ▸ t1 _) (t2 a _ ha ▸ t1 _) (u2 ▸ unit_norm ε' (fun _ => t1 _) (.of_mul_eq_one _ di))
  rw [(Subsingleton.elim _ _ : UniformSpace.Completion.algebra (PadicAlgCl q) ℤ = Ring.toIntAlgebra ℂ_[q])]
  refine ⟨r1, T.map ε, symplectic_similitude_map_transfer Y.X.L.subtype Subtype.val_injective ε (hMul q n n g _ Y Y H.ok H.ok F _ fr hT), t5, fun s t => ⟨t1 _, ?_⟩⟩
  rw [← inv_pow]
  refine tri_le ((r2 (s, t)).trans e1) ?_
  let γ : Fin n ⊕ Bool → Y.X.L := Sum.elim (yL H.ok.rules.1) fun b => e (ρ (cond b a d))
  have g1 : ∀ {B : Type} [CommRing B] (f : Y.X.L →+* B) (p : MP _ ℤ), f (MvPolynomial.aeval γ p) = MvPolynomial.aeval (fun s => f (γ s)) p :=
    fun f p => DFunLike.congr_fun (MvPolynomial.comp_aeval γ f.toIntAlgHom) p
  have g2 : ga x (Φ.val j (z i) x Φ.a) (MvPolynomial.eval₂ (j.comp (IntegersAwayFrom₂ K₀ Φ.b).subtype) x Φ.d)⁻¹ = fun s => ε (γ s) := funext (by
    rintro (ν | _ | _)
    exacts [(t4 ν).symm, inv_eq_of_mul_eq_one_right (by rw [← u2]; exact (map_mul ε' _ d).symm.trans (by rw [di, map_one])), (t2 a _ ha).symm])
  have g3 : (fun s => Y.X.L.subtype (γ s)) = Sum.elim Y.X.y (π ∘ fun b => (cond b a d).1) := funext (by
    rintro (ν | b)
    exacts [rfl, (H.map.1 _).symm])
  rw [g2, ← g1, norm_sub_rev, Matrix.map_apply, ← map_sub]
  refine hom_le H.ok nq.le ε t1 k _ ?_
  have := q2 (s, t)
  rw [← g3, ← g1] at this
  exact this

end MumfordTateTateForms.LG.LevelRing
