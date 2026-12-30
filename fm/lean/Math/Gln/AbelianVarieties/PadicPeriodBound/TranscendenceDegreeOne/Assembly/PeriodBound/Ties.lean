import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.TiesFromSpanningClasses
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CellsAndAtoms
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.BasePointEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace SP
omit [Fact l.Prime] in
theorem d_le (f : Φ.Fam l) : ∃ D : ℕ, ∀ (K : IntermediateField ℚ ℂ) d, K₀ ≤ K → MumfordTateTateForms.LU.Bas Φ K d → d ≤ D := by
  obtain ⟨P, -, -, m, -, h⟩ := f.etale
  refine ⟨P.natDegree, fun K d le b => not_lt.1 fun lt => ?_⟩
  let ι : IntegersAwayFrom₂ K₀ Φ.b →+* K := (IntegersAwayFrom₂ K₀ Φ.b).subtype.codRestrict K fun x => le (mem_field_of_mem_localizedIntegers₂ x.2)
  have e : ∀ (τ : Φ.T) q, MumfordTateTateForms.LU.yK Φ K (MvPolynomial.map ι q) τ = MvPolynomial.aeval (Φ.y τ) q := fun τ =>
    RingHom.congr_fun (f := ((Pi.evalRingHom _ τ).comp (MumfordTateTateForms.LU.yK Φ K)).comp (MvPolynomial.map ι)) (g := (MvPolynomial.aeval (Φ.y τ)).toRingHom)
      (MvPolynomial.ringHom_ext (fun r => by simp [MumfordTateTateForms.LU.yK]; rfl) fun i => by simp [MumfordTateTateForms.LU.yK]; rfl)
  have := congrFun (b.1 (fun i => MvPolynomial.map ι (P.coeff i)) (funext fun τ => by
    rw [Pi.zero_apply, ← h τ τ.2, Polynomial.eval₂_eq_sum_range' _ lt, Finset.sum_range, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.mul_apply, e]; rfl)) ⟨_, lt⟩
  simp [m.coeff_natDegree] at this
variable {s : c.NodeClassWithJet} {W W' : Set Ax} {m m' h h' H N₁ N₂ : ℕ → ℕ} {N : c.PartialDegreeName c.V c.σU} {e : BoxSides c.b c.V}
def up (r : s.JetGridPresentation W m m' h) (a : W ⊆ W') (b : ∀ᶠ j in c.UU, h j = h' j) : s.JetGridPresentation W' m m' h' :=
  { r with ok := (r.ok.and b).mono fun _ ⟨x, y⟩ => ⟨x.1, y ▸ x.2.1, fun α => ⟨(x.2.2 α).1, fun u q => (x.2.2 α).2.1 u fun z => q (a z), (x.2.2 α).2.2⟩⟩ }
theorem mv_le {r : s.JetGridPresentation W m m' h} {x} {u : X₁ e} {η η' : ℝ} (a : r.ShiftMovesValuesAtMost N x u η) (b : η ≤ η') : r.ShiftMovesValuesAtMost N x u η' :=
  let ⟨t, z, q⟩ := a; ⟨t, z, q.1, q.2.1, q.2.2.trans b⟩
theorem fz_congr (a : ∀ᶠ j in c.UU, N₁ j = N₂ j) : FZ' e N₁ = FZ' e N₂ := congrArg (cn c.S e) (Ca.pt_congr (s := Ca.ut c.toRc) (S := c.K.S)
  (Ca.Ut.Sm.mono (Y := fun j ω (α : c.σU) => c.LetterResidueMap j ((Uz δ).at _ α) ω) (Ca.Ut.sm_card (C := card c.σU * (4 * c.lam : ℕ)) (Ca.log_N.mono fun j a =>
    ⟨(Ca.coordinateVector_isLocal (c := c) j).funOf fun _ _ e => funext fun _ => congrFun e _, by rw [card_fun, ZMod.card, Nat.cast_pow (l ^ _), Real.log_pow, mul_assoc]; gcongr; exact a⟩))
    (.of_forall fun _ _ _ e => funext fun α => by simp only [letterCount₂, congrFun e α])) (a.mono fun j a => by
      simp only [letterCount₂, a]; exact ⟨fun _ _ => id, fun _ _ => id⟩))
theorem cor_congr {y u} (a : ∀ᶠ j in c.UU, N₁ j = N₂ j) (q : Cor N e y H N₁ u) : Cor N e y H N₂ u :=
  { q with nrm := fz_congr (e := e) a ▸ q.nrm, kk := fun t b => q.kk t ((a.and b).mono fun _ x => x.1 ▸ x.2)
           src := fun s W m m' h r η i μ b => q.src s W m m' h r η i μ ((a.and b).mono fun _ x => x.1 ▸ x.2) }
theorem num {Q Q₀ r τ κ s n : ℕ} (a : r ^ 6 ≤ Q) (b : Q₀ ^ 3 ≤ r) (d : κ ^ 2 ≤ Q₀) (e : 2 * (τ ^ 6 + 1) ≤ κ) (f : s ≤ Q₀) (t : n < τ) :
    (Q₀ ≤ Q₀ ∧ Q₀ ≤ Q₀ * τ ∧ (Q₀ * τ) ^ 2 ≤ Q) ∧ (Q₀ ≤ r * τ ∧ r * τ ≤ r * τ ^ 2 ∧ (r * τ ^ 2) ^ 2 ≤ Q) ∧ (Q₀ ^ 3 ≤ r * τ ∧ (r * τ) ^ 5 ≤ Q) ∧ Q₀ ^ 18 ≤ Q ∧
      n * (r * τ) ≤ r * τ ^ 2 ∧ (r * τ + r * τ * κ ^ 2 * s) * τ ^ 4 * τ ≤ Q := by
  have t1 : 1 ≤ τ := by omega
  have k1 : κ ≤ Q₀ := (Nat.le_self_pow two_ne_zero _).trans d
  have q1 : Q₀ ≤ r := (Nat.le_self_pow three_ne_zero _).trans b
  have r1 : 1 ≤ r := by omega
  have tp : ∀ i ≤ 6, τ ^ i ≤ r := fun i h => (Nat.pow_le_pow_right t1 h).trans (by omega)
  have rp : ∀ i ≤ 6, r ^ i ≤ Q := fun i h => (Nat.pow_le_pow_right r1 h).trans a
  have rt : r ≤ r * τ := Nat.le_mul_of_pos_right _ t1
  refine ⟨⟨le_rfl, Nat.le_mul_of_pos_right _ t1, ?_⟩, ⟨q1.trans rt, by gcongr; exact Nat.le_self_pow two_ne_zero _, ?_⟩, ⟨b.trans rt, ?_⟩, ?_, by nlinarith, ?_⟩
  · calc _ = Q₀ ^ 2 * τ ^ 2 := by ring
      _ ≤ r ^ 2 * r := by gcongr; exact tp 2 (by omega)
      _ ≤ _ := rp 3 (by omega)
  · calc _ = r ^ 2 * τ ^ 4 := by ring
      _ ≤ r ^ 2 * r := by gcongr; exact tp 4 (by omega)
      _ ≤ _ := rp 3 (by omega)
  · calc _ = r ^ 5 * τ ^ 5 := by ring
      _ ≤ r ^ 5 * r := by gcongr; exact tp 5 (by omega)
      _ ≤ _ := a
  · calc _ = (Q₀ ^ 3) ^ 6 := by ring
      _ ≤ r ^ 6 := by gcongr
      _ ≤ _ := a
  · calc _ = r * τ ^ 6 * (1 + κ ^ 2 * s) := by ring
      _ ≤ r * τ ^ 6 * (r * r + r * r) := by gcongr; exacts [Nat.mul_pos r1 r1, d.trans q1, f.trans q1]
      _ = r ^ 3 * (2 * τ ^ 6) := by ring
      _ ≤ r ^ 3 * r := by gcongr; omega
      _ ≤ _ := rp 4 (by omega)
end SP
open SP
theorem tiesOfSpanningClasses_of (hV : NodeMovesStatement) (hS : SpanningClassesStatement) (hP : JetGridPresentationStatement) (hM : TiesMapStatement) (hT : TieTransferStatement) (hC : SpanningClassesCorollaryStatement) (hQ : SpanningClassesAuxStatement) (hL : JetsAtNodeToIntervalValues) : TiesOfSpanningClasses := by
  intro K₀ n g l _ Φ f ε ε0
  obtain ⟨C, hM⟩ := hM
  obtain ⟨D, hD⟩ := d_le f
  refine ⟨4 * D * |C|, fun K _ p δ _ io z x e sd pt => ?_⟩
  obtain ⟨cl, p', _, j, y₀, J, y, cc, γ, odd, m₀, f₀, gd, hy, s₁, s₂, fr⟩ := sd
  let nd : Option (Fin J) → Φ.T := (·.elim ⟨z, cl.1⟩ fun i => ⟨y i, (hy i).1.1⟩)
  have ncl : ∀ i, Φ.Class l K (nd i) (i.elim e cc) := fun i => i.rec cl fun i => (hy i).1
  refine ⟨insert ⟨y₀, m₀⟩ (Set.range nd), p', inferInstance, ∅, {j ∘ Φ.y y₀}, ⟨(Set.finite_range _).insert _, Set.insert_nonempty _ _, ?_⟩, Set.finite_empty,
    Set.finite_singleton _, fun k => ⟨8, 2 * k * (8 * δ + 8), fun B => ?_⟩⟩
  · rintro _ (rfl | ⟨i, rfl⟩); exacts [f₀, (ncl i).2.1]
  obtain ⟨w, hP⟩ := hP n B
  obtain ⟨w', hQ⟩ := hQ n B
  refine ⟨card (Option (Fin J) × Fin w ⊕ Fin w') + 1, fun A dg 𝒮 𝒮₁ => ?_⟩
  filter_upwards [hS k A dg 𝒮 𝒮₁, hP k A dg 𝒮 𝒮₁, hM k A dg 𝒮 𝒮₁, hT k A dg 𝒮 𝒮₁, hC k A dg 𝒮 𝒮₁, hQ k A dg 𝒮 𝒮₁, hL k A dg 𝒮 𝒮₁] with C' hS hP hM hT hC hQ hL
  intro Ax _ _ c W π e₀ N u₀ e₁ e₂ e₃ e₄ e₅ eB la eZ de dj ig ei ⟨C₁, ev⟩
  have nu := (ev.and (c.κ_le.and ((c.τ_κ 6 2).and ((c.τ_top.eventually_gt_atTop n).and c.κ_pos)))).mono fun j a => num (s := c.sc 1 j) a.1.2.1 a.1.2.2.1
    ((Nat.pow_le_pow_right a.2.2.2.2 (by have := c.E_pos; omega)).trans a.2.1) a.2.2.1 (Nat.div_le_self _ _) a.2.2.2.1
  haveI : Nonempty c.V := ⟨.inr (W 0)⟩
  have a₁ : Nok N 8 := ⟨dj, ev.mono fun _ a => ⟨a.2.2.2.1, a.2.2.2.2.1⟩⟩
  have a₂ : Sid e₀ c.Q₀ := ev.mono fun _ a v => (a.2.2.2.2.2.1 v).trans (by cases v <;> rfl)
  have a₃ := (ev.and nu).mono fun _ a => And.intro a.1.2.2.2.2.2.2.1 a.2.2.2.2.1
  replace hS := hS _ _ _ Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅ N e₀ de a₁ a₂ a₃
  replace hP := hP _ _ _ Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅ N e₀ de a₁ a₂ a₃ rfl eB
  replace hM := hM _ _ _ Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅ N e₀ de a₁ a₂ a₃
  replace hT := hT _ _ _ Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅ N e₀ de a₁ a₂ a₃
  replace hC := hC _ _ _ Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅ N e₀ de a₁ a₂ a₃
  replace hQ := hQ _ _ _ Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅ N e₀ de a₁ a₂ a₃ rfl eB
  replace hL := hL _ _ _ Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅ N e₀ de a₁ a₂ a₃
  choose s sz se using fun i => hS (nd i) (eZ ▸ .inr ⟨i, rfl⟩) _ (ncl i)
  let E := (equivFin _).toEmbedding.trans (Fin.castSuccEmb.trans W)
  let Ei : Option (Fin J) → Fin w ↪ Ax := fun i => ((Function.Embedding.sectR i _).trans .inl).trans E
  have zy : ∀ i, ((s (some i)).z : Fin n → ℂ) = y i := fun i => congrArg Subtype.val (sz (some i))
  have zz : ((s none).z : Fin n → ℂ) = z := congrArg Subtype.val (sz none)
  have ez : (s none).e = e := se none
  have ey : ∀ i, (s (some i)).e = cc i := fun i => se (some i)
  have dv : ∀ t : ℕ → ℕ, ∀ᶠ j in c.UU, t j * c.τ j / c.τ j * c.κ j ^ 2 = t j * c.κ j ^ 2 := fun t => c.τ_pos.mono fun j a => by rw [Nat.mul_div_cancel _ a]
  choose r ri rb using fun i : Fin J => hP (s (some i)) (Ei (some i)) c.Q₀ (c.Q₀ * c.τ) p' j ((((hV _ _ _ l Φ K f c.std.2.2.1 inferInstance c.std.2.2.2.1).2 p' j ⟨y₀, m₀⟩ gd).2 _
    (zy i ▸ (hy i).2.1) (zy i ▸ (hy i).2.2.1)).1) (nu.mono fun _ a => a.1)
  let S : Sp₀ c :=
    { p := p', odd := odd, j := j, y₀ := ⟨y₀, m₀⟩, J := J, s := fun i => s (some i), γ := γ, pt := ⟨eZ ▸ .inl rfl, gd, fun i => zy i ▸ (hy i).2⟩
      span := by simp only [zy, ey]; exact ⟨s₁, s₂⟩
      tame := ev.mono fun _ a => a.2.2.2.2.2.2.2.2.2.2
      W := fun i => Set.range (Ei (some i))
      dj := fun i i' q => Set.disjoint_left.2 fun _ ⟨_, t⟩ ⟨_, t'⟩ => q (Option.some.inj (congrArg Prod.fst (Sum.inl.inj (E.injective (t.trans t'.symm)))))
      r := fun i => up (r i) le_rfl (dv c.Q₀)
      int := fun i => ⟨ri i, rb i⟩ }
  obtain ⟨r₀, i₀, b₀⟩ := hP (s none) (Ei none) (π.r * c.τ) (π.r * c.τ ^ 2) p io (zz ▸ pt.1) (nu.mono fun _ a => a.2.1)
  have sb : Set.range (Ei none) ⊆ Set.range W := fun _ ⟨_, q⟩ => ⟨_, q⟩
  let r₁ := up (h' := π.r * c.τ * c.κ ^ 2) r₀ sb ((dv (π.r * c.τ)).mono fun j a => by simpa only [Pi.mul_apply, Pi.pow_apply, sq (c.τ j), mul_assoc] using a)
  obtain ⟨N', u, n₁, n₂, co, fx, mv⟩ := hC S (s none) C u₀ (π.r * c.τ) hM (hT _ _ (by
    convert fr using 1 <;> funext i <;> cases i
    exacts [zz, zy _, ez, ey _])) ig la (nu.mono fun _ a => a.2.2.1)
  have nn : ∀ᶠ j in c.UU, N' j = (N' / c.μ' * c.μ') j := by
    filter_upwards [n₁, n₂, c.ν_eq, ev, (c.τ_Q C₁).lt, c.num, (c.τ_Q 2).lt, c.τ_pos] with j a b d q t v t' t0
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow c.std.1).1 b
    obtain ⟨i', -, hi'⟩ := (Nat.dvd_prime_pow c.std.1).1 d.2.2.2
    have : c.μ' j ≤ N' j := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul (q.2.2.2.2.2.2.2.2.1.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul ((Nat.div_le_self _ _).trans v.2.2.1.2) t.le) _)) t'.le).trans (le_trans (by
        rw [← sq, ← pow_mul, ← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by have := c.lam_ge; omega)) ((v.2.2.2.2.2 ()).1.trans a.2.2))) (pow_pos t0 2)
    refine (Nat.div_mul_cancel ?_).symm
    rw [hi, hi'] at this ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right c.std.1.one_lt).1 this)
  have pw : IsPowerInCellRange (c := c) (N' / c.μ' * c.μ') := (nn.and n₂).mono fun _ a => a.1 ▸ a.2
  replace co := cor_congr nn co
  have := hL p io x π (s none) _ r₁ u₀ _ u √(4 * D * |C| * (δ + 1) ^ 1 + ε * k) (zz ▸ pt) ei (by
      rw [show π.io = io.comp (algebraMap K ℂ) from RingHom.ext ei]; exact i₀) (b₀.mono fun _ a u q => a u fun z => q (sb z))
    (ev.mono fun _ a => ⟨zz ▸ a.1, a.2.1, a.2.2.1⟩) pw co (fun i => mv_le (co.src _ _ _ _ _ r₁ _ i _ (.of_forall fun _ => dvd_rfl) fun x => mv _ _ _ (fun j => _) r₁ x
      (nu.mono fun _ a => ⟨a.2.1.1, a.2.2.2.2.1, le_rfl, a.2.2.2.2.2⟩)) ?_)
    (hQ S (Function.Embedding.inr.trans E) u₀ _ u (fun _ _ ⟨_, q⟩ => Sum.inl_ne_inr (E.injective q)) ig pw co
      ⟨fx.1, fun i x _ => mv_le (co.src _ _ _ _ _ _ 0 x _ (.of_forall fun _ => dvd_rfl) fun x => fx.2 i x x.zero_le) (mul_zero _).le⟩ ⟨C₁, ev.mono fun _ a => ⟨a.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.1⟩⟩)
  · rwa [zz, ez] at this
  · have d : (c.d₀ : ℝ) ≤ D := Nat.cast_le.2 (hD K _ c.std.2.2.1 c.bas)
    refine Real.le_sqrt_of_sq_le ?_
    have : √(c.d₀ * (C * (δ + 1))) ^ 2 ≤ D * (|C| * (δ + 1)) := (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity)).trans (by gcongr))) 2).trans_eq (Real.sq_sqrt (by positivity))
    have : 0 ≤ ε * k := by positivity
    nlinarith

end TranscendenceDegreeOne.E
