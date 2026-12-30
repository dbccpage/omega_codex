import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg Polynomial
open GeneralLinearForms.LanglandsGroupStatements (pol)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂
namespace Recip
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {j : PadicAlgCl ℓ ≃+* ℂ}

theorem charpoly {k : Type} [Field k] (r : GaloisGroup K → GL (Fin d) k) (v : Pl K) : ∃ σ, ∀ f, HasPolynomial r v f → (r σ).val.charpoly = f := by
  obtain ⟨⟨P, p, o⟩, h⟩ := LanglandsGroupStatements.s_abs K v
  exact (h P p o).imp fun σ s f hf => (hf P p o σ).2 s

theorem monic_map {k : Type} [Field k] (e : ℂ →+* k) (a : Multiset ℂ) : (monic a).map e = ((a.map e).map fun z => X - C z).prod := by
  simp [monic, Polynomial.map_multiset_prod]

theorem roots_eq {r : GaloisRep K (PadicAlgCl ℓ) d} {P Q : Shifted K} (σ : ℂ ≃+* ℂ) (m : Matches j r P) (m' : Matches (j.trans σ) r Q) :
    ∀ᶠ v in cofinite, Q.roots v = (P.roots v).map σ := by
  filter_upwards [m, m'] with v h h'
  obtain ⟨s, e⟩ := charpoly r v
  have := congrArg (fun f => f.roots.map (j.trans σ)) ((e _ h').symm.trans (e _ h))
  simp only [monic_map, roots_multiset_prod_X_sub_C] at this
  simpa using this

theorem card_eq {r : GaloisRep K (PadicAlgCl ℓ) d} {P : Shifted K} (m : Matches j r P) : ∀ᶠ v in cofinite, (P.roots v).card = d := by
  filter_upwards [m] with v h
  obtain ⟨s, e⟩ := charpoly r v
  have := congrArg natDegree (e _ h)
  rw [monic_map, natDegree_multiset_prod_X_sub_C_eq_card] at this
  simpa using this.symm

theorem coeff_scale (a : Multiset ℂ) (c : ℂ) (i : ℕ) : (monic (a.map (c * ·))).coeff i = c ^ (a.card - i) * (monic a).coeff i := by
  unfold monic
  by_cases h : i ≤ a.card
  · rw [Multiset.prod_X_sub_C_coeff _ h, Multiset.prod_X_sub_C_coeff _ (by simpa using h), Multiset.card_map, mul_left_comm]
    exact congrArg _ (Multiset.pow_smul_esymm c _ a).symm
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, mul_zero] <;> rw [natDegree_multiset_prod_X_sub_C_eq_card] <;> simpa using h

theorem conj_norm {w : ℂ} {c : ℝ} (i : IsIntegral ℤ w) (h : ∀ z ∈ (minpoly ℚ w).aroots ℂ, ‖z‖ = c) (σ : ℂ ≃+* ℂ) : ‖σ w‖ = c := by
  refine h _ (mem_aroots.2 ⟨minpoly.ne_zero i.tower_top, ?_⟩)
  exact (aeval_algHom_apply σ.toRingHom.toRatAlgHom w _).trans (by rw [minpoly.aeval, map_zero])

variable (lv : CuspidalRepLevelProperties K) (sh : ShiftedIsobaricProperties K)
include lv sh

theorem sat (P : Shifted K) : ∀ᶠ v in cofinite, P.toIsobaricSum₂.HasIsobaricSatakeParameters v (P.roots v) := by
  have : ∀ᶠ v in cofinite, ∀ y ∈ P.toFinset, y.1.conductor v = 0 :=
    (eventually_all_finset _).2 fun y _ => (lv.invariants y.1).unramified.mono fun _ h => h.1
  exact this.mono fun v h => (sh.sat P v _).2 ⟨fun y hy => h y (Multiset.mem_toFinset.2 hy), rfl⟩

theorem isLAlgebraic_isob_roots {P : Shifted K} (h : IsLAlgebraic₂ P) : GeneralLinearForms.Reciprocity.IsLAlgebraicWith P.toIsobaricSum₂ P.roots := ⟨sat lv sh P, fun τ => ⟨_, (sh.inf P τ _).2 rfl, fun z hz => by
  obtain ⟨y, hy, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  exact h y hy τ w hw⟩⟩

omit lv in
theorem exists_shifted_isLAlgebraic {Y : RealIsobaricSum K} {β} (h : GeneralLinearForms.Reciprocity.IsLAlgebraicWith Y β) : ∃ P : Shifted K, IsLAlgebraic₂ P ∧ β =ᶠ[cofinite] P.roots := by
  obtain ⟨P, -, -, -, s, i⟩ := sh.ex Y (h.1.mono fun _ e => ⟨_, e⟩)
  refine ⟨P, fun y hy τ z hz => ?_, h.1.mono fun v e => ((sh.sat P v _).1 (s v _ e)).2.symm⟩
  obtain ⟨l, e, hl⟩ := h.2 τ
  exact hl _ ((sh.inf P τ l).1 (i τ l e) ▸ Multiset.mem_bind.2 ⟨y, hy, Multiset.mem_map_of_mem _ hz⟩)

theorem reciprocity (fo : FormProperties K) (bd : ∀ f : RamanujanSelberg.Form K, f.Bounds) (ri : Riemann K) (B : GeneralLinearForms.Reciprocity.Bijection K j) : MainStatements₂.Reciprocity K j := by
  have irr (d : ℕ) (r : GaloisRep K (PadicAlgCl ℓ) d) (P : Shifted K) (l : IsLAlgebraic₂ P) (m : Matches j r P) : Simple (fun σ => (r σ).val) ↔ P.card = 1 :=
    (sh.size P).1 ▸ B.irreducible d r _ _ (isLAlgebraic_isob_roots lv sh l) m
  have onto (d : ℕ) (r : GaloisRep K (PadicAlgCl ℓ) d) (a : Arithmetic r) : ∃ P : Shifted K, IsLAlgebraic₂ P ∧ Matches j r P := by
    obtain ⟨Y, β, l, -, m⟩ := B.onto d r a
    exact (exists_shifted_isLAlgebraic sh l).imp fun P h => ⟨h.1, m.congr h.2⟩
  refine ⟨fun P l => ?_, fun d r r' P => B.unique d r r' P.roots, irr, fun d r a => ?_, fun m d V i => ?_, fun d r a s => ?_⟩
  · obtain ⟨e, h⟩ := B.isobaric P.toIsobaricSum₂.rank
    obtain ⟨r, hr⟩ := Quot.exists_rep (e (Quot.mk _ ⟨(P.toIsobaricSum₂, P.roots), isLAlgebraic_isob_roots lv sh l, rfl, trivial⟩))
    exact ⟨_, r.1, r.2.1, r.2.2, (h _ r).1 hr.symm⟩
  · obtain ⟨P, h⟩ := onto d r a
    exact ⟨P, h, fun Q k => sh.unique _ _ ((roots_eq (.refl ℂ) h.2 k.2).mono fun v e => by simpa using e)⟩
  · obtain ⟨Y, β, l, -, h⟩ := B.integral m d V i
    refine (exists_shifted_isLAlgebraic sh l).imp fun P k => ⟨k.1, ?_⟩
    filter_upwards [h, k.2] with v h e
    exact e ▸ h
  · obtain ⟨P, l, m⟩ := onto d r a
    obtain ⟨⟨π, x⟩, rfl⟩ := Multiset.card_eq_one.1 ((irr d r P l m).1 s)
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (π.pos.trans_eq (Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ (fo.inf π τ)).symm)
    obtain ⟨k, hk⟩ := l _ (Multiset.mem_singleton_self _) τ z hz
    obtain ⟨n, hn⟩ := (bd π.form).2.2 τ _ (fo.inf π τ) z hz
    obtain rfl : x = -((n - 2 * k : ℤ) : ℝ) / 2 := by
      have := congrArg Complex.re hk
      simp at this
      push_cast; linarith
    obtain ⟨μ, T, Λ, c, -⟩ := ri.completion {π}
    refine ⟨π, _, l, m, μ, T, Λ, c, fun h => Multiset.ext.2 fun u => (c.poles u).trans (ri.standard π u ?_)⟩
    have : Infinite (Pl K) := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
    obtain ⟨v, e, e'⟩ := ((card_eq m).and (sat lv sh _)).exists
    rw [GeneralLinearForms.Reciprocity.card_sat e', (sh.size _).2] at e
    exact h.trans_eq (by simpa using e.symm)

theorem algebraicity (bd : ∀ f : RamanujanSelberg.Form K, f.Bounds) (B : GeneralLinearForms.Reciprocity.Bijection K j) (R : ∀ j : PadicAlgCl ℓ ≃+* ℂ, MainStatements₂.Reciprocity K j)
    (π : CuspidalRep K) (x : ℝ) (l : IsLAlgebraic₂ {(π, x)}) : Algebraicity π x := by
  obtain ⟨α, a, m, ⟨E, hE, w⟩, p⟩ := B.pure _ _ (isLAlgebraic_isob_roots lv sh l) (sh.size _).1
  have nz (v : Pl K) : (q v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (GeneralLinearForms.Reciprocity.q_pos v).ne'
  have nat (v : Pl K) : (q v : ℂ) = v.asIdeal.absNorm := Complex.ofReal_natCast _
  refine ⟨⟨E, hE, ?_⟩, ⟨m.toNat, ?_⟩, fun σ => ?_⟩
  · filter_upwards [w, p] with v w p i
    have h := w.1 i
    rw [p, show pol = monic from rfl, coeff_scale] at h
    rw [← inv_mul_cancel_left₀ (pow_ne_zero _ (zpow_ne_zero m (nz v))) (coeff _ i)]
    exact E.mul_mem (E.inv_mem (E.pow_mem (E.zpow_mem (nat v ▸ natCast_mem E _) m) _)) h
  · filter_upwards [w, p, (lv.invariants π).unramified] with v w p u z hz
    obtain ⟨i, c⟩ := w.2 _ (by rw [p, pol, roots_multiset_prod_X_sub_C]; exact Multiset.mem_map_of_mem _ hz)
    refine ⟨?_, fun σ => ?_⟩
    · have : (q v : ℂ) ^ m.toNat * z = (q v : ℂ) ^ (-m).toNat * ((q v : ℂ) ^ m * z) := by
        rw [← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (nz v)]; congr 2; omega
      rw [this]
      exact ((nat v ▸ isIntegral_natCast _).pow _).mul i
    · have e := (conj_norm i c σ).trans (conj_norm i c (.refl ℂ)).symm
      rw [RingEquiv.refl_apply, map_mul, map_zpow₀, show σ (q v) = q v by rw [nat, map_natCast], norm_mul, norm_mul] at e
      rw [mul_left_cancel₀ (norm_ne_zero_iff.2 (zpow_ne_zero _ (nz v))) e]
      rw [Shifted.roots, Multiset.singleton_bind] at hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_mul, (bd π.form).1 v _ ((lv.sat π v _).2 ⟨u.1, rfl⟩) y hy, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (GeneralLinearForms.Reciprocity.q_pos v).le _)]
  · obtain ⟨d, r, ar, -, mt⟩ := (R j).toGalois _ l
    obtain ⟨Q, ⟨l', m'⟩, -⟩ := (R (j.trans σ)).toAutomorphic d r ar
    obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 (((R _).irreducible d r Q l' m').1 (((R j).irreducible d r _ l mt).2 rfl))
    exact ⟨y, l', roots_eq σ mt m'⟩

end Recip

theorem s_recip : St_recip := by
  intro S ri F _ _
  have B := (GeneralLinearForms.Reciprocity.almostEverywhere S.t F).2
  have R (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) := Recip.reciprocity (S.level F) (S.shift F) (S.form F) (GeneralLinearForms.Reciprocity.bounds S.t) (ri F) ((B ℓ).2 j)
  obtain ⟨j⟩ := (B 2).1
  exact ⟨Recip.algebraicity (S.level F) (S.shift F) (GeneralLinearForms.Reciprocity.bounds S.t) ((B 2).2 j) (R 2), fun ℓ _ => ⟨(B ℓ).1, R ℓ⟩⟩

end GeneralLinearForms.MainStatements₂
