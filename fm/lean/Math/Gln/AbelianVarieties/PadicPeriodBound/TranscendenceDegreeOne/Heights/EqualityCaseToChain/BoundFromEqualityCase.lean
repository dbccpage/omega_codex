import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.CountGenusZero
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsInReading
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.DegreeExists
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.JetSystems

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm)
open HadamardCones (IsometryFamily)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
open FJ
theorem fJoin : TieToChainAssemblyStatement := by
  intro En R S a ties K₀ n g l _ Φ fam
  obtain ⟨Cg, pt⟩ := En.cx.2.2.1
  obtain ⟨M, hM⟩ : ∃ M, M = 288 * (Cg + 1) := ⟨_, rfl⟩
  obtain ⟨C, tie⟩ := ties K₀ n g l Φ fam (1 / (8 * M)) (by rw [hM]; positivity)
  refine ⟨128 * (8 * M * ⌈C⌉₊ + 1), fun K _ p δ _ io z x e U ρ γ ee hz fl dr hS px₁ ga li mem => ?_⟩
  have px : Φ.Point io K z x := ⟨px₁.1, px₁.2.1, px₁.2.2.1, px₁.2.2.2.trans_ne one_ne_zero⟩
  rcases g.eq_zero_or_pos with rfl | g0
  · exact (zero fam U hz li mem).trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨k, hk⟩ : ∃ k, k = (8 * M * ⌈C⌉₊ + 1) * (δ + 1) ^ a := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have kl : K₀ ≤ K := le_sup_left.trans fl
  have vx := R.b.2.2.2.2.2.2.1
  obtain ⟨⟨i, tr⟩, x1, ⟨k₀, f₀, iok, xk⟩, φ₀, hφ, kx, hX⟩ := vx K₀ n g l Φ K fam kl inferInstance ee p io z x hz fl px
  obtain ⟨Z, p', _, P, P', hZ, fP, fP', tie⟩ := tie K p δ io z x e hS px
  obtain ⟨E₀, lam, tie⟩ := tie k
  obtain ⟨E, hE⟩ : ∃ E, E = (E₀ + 70) * (E₀ + 1) := ⟨_, rfl⟩
  have E1 : E₀ + 70 ≤ E := hE ▸ Nat.le_mul_of_pos_right _ E₀.succ_pos
  obtain ⟨d, hd⟩ : ∃ d, d = 8 * E * 4 * (Cg + 1) := ⟨_, rfl⟩
  have d1 : 8 * E * 4 ≤ d := hd ▸ Nat.le_mul_of_pos_right _ Cg.succ_pos
  obtain ⟨m, tie⟩ := tie (72 * d)
  obtain ⟨m', cut⟩ := R.b.2.2.2.2.2.1 En.sec.1 En.sec.2.1 En.sec.2.2.1 En.bar.2.2.2.2.1 vx K₀ n g l Φ K fam kl inferInstance ee p k δ E (5 * d) io z x e i U hz fl px₁ tr dr mem
  obtain ⟨A, ⟨dg⟩⟩ := HeightLimitLattices.base
  obtain ⟨𝒮⟩ := JetModuleSystems.U.jetSystems_holds A (2 * k)
  obtain ⟨𝒮₁⟩ := JetModuleSystems.U.jetSystems_holds A 1
  obtain ⟨C', ⟨tie, pt, hul, C4⟩, bar, ws, brg, loc⟩ := (((tie A dg 𝒮 𝒮₁).and ((pt k A dg 𝒮 𝒮₁).and ((En.hul k A dg 𝒮 𝒮₁).and (eventually_ge_atTop 4)))).and
    ((En.bar.1 k A dg 𝒮 𝒮₁).and ((En.bar.2.1 k A dg 𝒮 𝒮₁).and ((En.bar.2.2.1 k A dg 𝒮 𝒮₁).and (En.cx.2.2.2 k A dg 𝒮 𝒮₁))))).exists
  obtain ⟨𝒰, Q, κ, s, r, hU, κt, r0, sc, pr⟩ := R.b.2.2.2.2.2.2.2 K p (x i) d (x1 i) tr (by omega)
  have κr : ∀ᶠ j in (𝒰 : Filter ℕ), (∀ u ≤ 5 * d, κ j ^ u ≤ r j) ∧ r j ≤ Q j := (sc.and (κt.eventually_gt_atTop 0)).mono fun j h =>
    ⟨fun u b => (Nat.pow_le_pow_right h.2 b).trans h.1.2.2.2.1, (Nat.le_self_pow (by omega) _).trans h.1.2.2.2.2.2.1⟩
  obtain ⟨c, ⟨e₁, e₂, e₃, e₄, rfl, eB, eh, el⟩, ⟨rfl, rfl, eQ, rfl, eμ, eZ⟩, dgr, μl, tm⟩ := En.cx.1 K₀ n g l Φ K fam kl inferInstance ee A dg k δ C' E (72 * d) 2 (lam + (4 * k + 2)) 𝒮 𝒮₁
    (Fin m ⊕ Fin m') 𝒰 Q (κ · ^ (8 * E)) κ (fun j => col l k (lam + (4 * k + 2)) (Q j) (κ j ^ (8 * E) / κ j ^ (4 * E) * ⌊Real.log (Q j)⌋₊ ^ (3 * C'))) Z p p' (insert x P) P'
    g0 k0 ⟨by omega, by omega, le_rfl, by omega⟩ hZ (fP.insert x) fP' hU
    (tendsto_atTop_mono' _ (κr.mono fun j h => by simpa using (h.1 1 (by omega)).trans h.2) κt)
    ((κr.and sc).mono fun j h => ⟨⟨le_rfl, (h.1.1 _ (by omega)).trans h.1.2⟩, h.2.2.2.2.2.2.2.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)),
      col_le ((r0 j).trans_le h.1.2)⟩) pr
  have h4 : 2 * c.h ≤ C' := by omega
  have q : ∀ j, c.Q₀ j = c.κ j ^ (8 * c.E) := congrFun eQ
  have : Nonempty c.V := ⟨Sum.inl i⟩
  obtain ⟨h, s2, hs⟩ := En.cx.2.1 k _ _ A _ c.toRc c.V dgr (by omega)
  obtain ⟨nms, hu, xi, prd, ol, st⟩ := hul _ _ _ c.toRc e₁ e₂ e₃ e₄ c.V h
  obtain ⟨sd, t, he, up⟩ := sides (.of_forall q) h
  choose φ hφ' using fun j => hX _ (c.X j)
  obtain ⟨π, πi, rfl, rfl, rfl, gen, ko⟩ := (pt _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p (io.comp (algebraMap K ℂ)) r φ₀ k₀ x r0 f₀ (fun y => iok y y.2) xk
    (fun f => ⟨(hφ f).1, (hφ f).2.2⟩) (.of_forall fun j φ a b => (tm j).2.1 φ a (b ▸ Set.mem_insert _ _))).2 φ
    (.of_forall fun j => RingHom.ext fun f => (hφ' j _).trans (hφ f).2.1.symm)
  obtain ⟨N, NK, dj⟩ := (nms.new ((Uz δ).σ g δ) (Base (c := c))).1 (c.κ · ^ (E₀ + 70)) (c.κ_pos.mono fun j z =>
    ⟨Nat.le_self_pow (by omega) _, Nat.pow_le_pow_right z E1⟩)
  have μe : ∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j ∧ c.μ' j ≤ (c.sc 4 j * c.τ j ^ (3 * c.C + 1)) ^ (2 * k) := (eventually_pow_column_bounds.and c.num).mono fun j h => by
    have := h.1 _ rfl
    rwa [eμ, ← el, ← e₄, show (fun j => _) j = l ^ col l k c.lam (c.Q j) (c.sc 4 j * c.a₀ j) from by rw [Rc.sc, Rc.a₀, q, h.2.1]]
  have ov : π.Over io z x := ⟨hz, fl, px, fun t => by rw [πi]; rfl, .of_forall hφ'⟩
  obtain ⟨T⟩ := tie _ c .inl π sd N (hy h sd t N.G) e₁ e₂ e₃ e₄ h4 eB (by omega) eZ dgr dj
    ((hu.ex false (fun _ => 2 * k) N.G (fun _ => le_rfl) (TE.gd_G nms N)).2 sd t up ((he.and c.Q₀_le).mono fun j h u => le_trans (by
      rw [h.1]; cases u; exacts [le_rfl, Nat.div_le_self _ _]) h.2)) ov.2.2.2.1 ⟨3 * c.C + 1, by
    filter_upwards [sc, κr, he, μe, μl, c.ν_eq, c.κ_pos] with j sc κr he μe μl ν z
    refine ⟨hφ' j, sc.2.2.2.2.2.1, ?_, ?_, ?_, he, ⟨ν.2.2.1, μl⟩, μe.1, μe.2, fun φ a b => (tm j).2.1 φ a (Set.mem_insert_of_mem _ b), (tm j).2.2⟩
    · rw [q, ← pow_mul]; exact κr.1 _ (by omega)
    · rw [NK]; exact Nat.pow_le_pow_right z (by omega)
    · rw [NK, ← pow_mul]; exact Nat.pow_le_pow_right z (hE ▸ Nat.mul_le_mul_left _ E₀.le_succ)⟩
  have Q4 : ∀ i, ∀ᶠ j in c.UU, c.τ j ^ i ≤ c.Q₀ j ^ 2 ∧ c.τ j ^ i ≤ c.Q₀ j ^ 4 := fun i => (τ_le i).mono fun j h =>
    ⟨h.trans (Nat.le_self_pow (by omega) _), h.trans (Nat.le_self_pow (by omega) _)⟩
  have fre : π.Fre i (x i) (c.Q₀ ^ 4) := ⟨fun f => (hφ f).2.2.2 i, (congrArg (fun L : IntermediateField ℚ ℂ_[p] => Algebra.trdeg ℚ L) kx).trans_ne px.2.2.2, Cg, s, (s · ^ 4), gen, by
    filter_upwards [sc, κr, Q4 c.C] with j sc κr b
    exact ⟨sc.1, by rw [Pi.pow_apply, q, ← pow_mul, ← pow_mul, ← mul_assoc, ← hd]; exact sc.2.1, sc.2.2.1, κr.2, b.2⟩⟩
  have le : Le' (c := c) 4 1 (π.r ·) := ((τ_le 4).and κr).mono fun j h => by
    rw [Pi.one_apply, one_mul, ← Nat.cast_pow]; exact Nat.cast_le.2 <| (h.1.trans_eq (q j)).trans (h.2.1 _ (by omega))
  have bar := bar _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd i _ _ fre
  have hx : ∀ j, x i ∈ PadicFieldIntegerSubring (π.o.k j) := fun j => Subring.subset_closure ⟨ko j (xk i), x1 i⟩
  let β : Bse c p :=
    { π := π, h := h, e := sd, t := t, i := i, x := x i, b := 5 * d, N := N, W := _, lam := _, f := _, η := _, up := up, dj := dj
      T := { T with mem := ⟨⟨T.mem.1.1, boundedElements_mono (H := c.Q₀ ^ 2 * c.τ ^ 4) (H' := c.Q₀ ^ 4) 1 ((Q4 4).mono fun j h => 
        (Nat.mul_le_mul_left (c.Q₀ j ^ 2) h.1).trans_eq (by rw [Pi.pow_apply]; ring)) _ T.mem.1.2⟩, T.mem.2⟩ }
      fre := ⟨fre, hx⟩
      s2 := ⟨s2, e₄ ▸ h4⟩
      num := ⟨3 * c.C + 1, by
        filter_upwards [sc, he, μe, c.κ_pos, c.τ_pos] with j sc he μe z y
        exact ⟨q j, ⟨sc.2.2.2.1, sc.2.2.2.2.1, sc.2.2.2.2.2.1⟩, NK ▸ Nat.pow_le_pow_right z (by omega), he,
          (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (pow_pos y _)) _).trans μe.1, μe.2⟩⟩
      law := moduleSystemLawsStatement_holds _ _ _ _
      hul := ⟨nms, hu, xi, prd, ol, En.bar.2.2.2.1 k n p _ _ A K c.V c.toRc _ _ _ π.w h nms hu xi st⟩
      loc := ⟨loc _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd, trivial⟩
      bar := fun Λ y => have b := bar.2 Λ y (sm he y); ⟨b.1, b.2 hx, brg _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd le h Λ xi,
        R.a.1 _ _ _ _ _ _ _ _ _ _ c p π sd i Λ (ws _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd le) y b.1⟩ }
  obtain ⟨χ, hχ⟩ := cut A _ c β .inr rfl rfl rfl ov (fun u o => Sum.inl_ne_inr o.choose_spec) rfl
  obtain ⟨ϱ, hϱ, ⟨Tr⟩⟩ := R.b.2.2.2.2.1 vx _ _ _ _ _ _ _ _ _ _ c p β io z x e ρ γ ov ga li
  have w := loss (M := M) (y := (δ + 1) ^ a) (k := k) (by omega) (Nat.le_ceil C) (by positivity) (by rw [hk]; push_cast; rfl)
    (hs M (sc.mono fun j h => h.2.2.2.2.2.2.trans_eq (by rw [q, ← pow_mul, hd, hM]; congr 1; ring)))
  exact (le_trans hϱ (count En R β χ Tr (bar.1 ((congrArg (fun L : IntermediateField ℚ ℂ_[p] => Algebra.trdeg ℚ L) kx).trans px₁.2.2.2)) ⟨io, z, x, e, ov, rfl, rfl⟩ w.1 w.2)).trans_eq (by rw [hχ, hk]; ring)
theorem bse_exists (En : Eng) (R : Rows) (S : Sed) (a : ℕ) (ties : Ties S a) : ∀ K₀ n g l [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l → 0 < g → ∃ C : ℕ,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (p δ : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g δ ℤ) (m' : ℕ), MumfordTateTateForms.ee (1 / (16 * l)) ∈ K → z ∈ Φ.T → Φ.fld z ≤ K →
      S Φ l K z e → Φ.Point io K z x → ∃ (k : ℕ) (A : Arith) (m : ℕ) (c : Cx A Φ K l k δ (Fin m ⊕ Fin m')) (s : Bse c p),
        k = C * (δ + 1) ^ a ∧ s.π.Over io z x ∧ 0 < 2 * k * s.h.s2 ∧ 4 * s.η ^ 2 ≤ 2 * k * s.h.s2 := by
  intro K₀ n g l _ Φ fam g0
  obtain ⟨Cg, pt⟩ := En.cx.2.2.1
  obtain ⟨M, hM⟩ : ∃ M, M = 288 * (Cg + 1) := ⟨_, rfl⟩
  obtain ⟨C, tie⟩ := ties K₀ n g l Φ fam (1 / (8 * M)) (by rw [hM]; positivity)
  refine ⟨8 * M * ⌈C⌉₊ + 1, fun K _ p δ _ io z x e m' ee hz fl hS px => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (8 * M * ⌈C⌉₊ + 1) * (δ + 1) ^ a := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have kl : K₀ ≤ K := le_sup_left.trans fl
  have vx := R.b.2.2.2.2.2.2.1
  obtain ⟨⟨i, tr⟩, x1, ⟨k₀, f₀, iok, xk⟩, φ₀, hφ, kx, hX⟩ := vx K₀ n g l Φ K fam kl inferInstance ee p io z x hz fl px
  obtain ⟨Z, p', _, P, P', hZ, fP, fP', tie⟩ := tie K p δ io z x e hS px
  obtain ⟨E₀, lam, tie⟩ := tie k
  obtain ⟨E, hE⟩ : ∃ E, E = (E₀ + 70) * (E₀ + 1) := ⟨_, rfl⟩
  have E1 : E₀ + 70 ≤ E := hE ▸ Nat.le_mul_of_pos_right _ E₀.succ_pos
  obtain ⟨d, hd⟩ : ∃ d, d = 8 * E * 4 * (Cg + 1) := ⟨_, rfl⟩
  have d1 : 8 * E * 4 ≤ d := hd ▸ Nat.le_mul_of_pos_right _ Cg.succ_pos
  obtain ⟨m, tie⟩ := tie (72 * d)
  obtain ⟨A, ⟨dg⟩⟩ := HeightLimitLattices.base
  obtain ⟨𝒮⟩ := JetModuleSystems.U.jetSystems_holds A (2 * k)
  obtain ⟨𝒮₁⟩ := JetModuleSystems.U.jetSystems_holds A 1
  obtain ⟨C', ⟨tie, pt, hul, C4⟩, bar, ws, brg, loc⟩ := (((tie A dg 𝒮 𝒮₁).and ((pt k A dg 𝒮 𝒮₁).and ((En.hul k A dg 𝒮 𝒮₁).and (eventually_ge_atTop 4)))).and
    ((En.bar.1 k A dg 𝒮 𝒮₁).and ((En.bar.2.1 k A dg 𝒮 𝒮₁).and ((En.bar.2.2.1 k A dg 𝒮 𝒮₁).and (En.cx.2.2.2 k A dg 𝒮 𝒮₁))))).exists
  obtain ⟨𝒰, Q, κ, s, r, hU, κt, r0, sc, pr⟩ := R.b.2.2.2.2.2.2.2 K p (x i) d (x1 i) tr (by omega)
  have κr : ∀ᶠ j in (𝒰 : Filter ℕ), (∀ u ≤ 5 * d, κ j ^ u ≤ r j) ∧ r j ≤ Q j := (sc.and (κt.eventually_gt_atTop 0)).mono fun j h =>
    ⟨fun u b => (Nat.pow_le_pow_right h.2 b).trans h.1.2.2.2.1, (Nat.le_self_pow (by omega) _).trans h.1.2.2.2.2.2.1⟩
  obtain ⟨c, ⟨e₁, e₂, e₃, e₄, rfl, eB, eh, el⟩, ⟨rfl, rfl, eQ, rfl, eμ, eZ⟩, dgr, μl, tm⟩ := En.cx.1 K₀ n g l Φ K fam kl inferInstance ee A dg k δ C' E (72 * d) 2 (lam + (4 * k + 2)) 𝒮 𝒮₁
    (Fin m ⊕ Fin m') 𝒰 Q (κ · ^ (8 * E)) κ (fun j => col l k (lam + (4 * k + 2)) (Q j) (κ j ^ (8 * E) / κ j ^ (4 * E) * ⌊Real.log (Q j)⌋₊ ^ (3 * C'))) Z p p' (insert x P) P'
    g0 k0 ⟨by omega, by omega, le_rfl, by omega⟩ hZ (fP.insert x) fP' hU
    (tendsto_atTop_mono' _ (κr.mono fun j h => by simpa using (h.1 1 (by omega)).trans h.2) κt)
    ((κr.and sc).mono fun j h => ⟨⟨le_rfl, (h.1.1 _ (by omega)).trans h.1.2⟩, h.2.2.2.2.2.2.2.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)),
      col_le ((r0 j).trans_le h.1.2)⟩) pr
  have h4 : 2 * c.h ≤ C' := by omega
  have q : ∀ j, c.Q₀ j = c.κ j ^ (8 * c.E) := congrFun eQ
  have : Nonempty c.V := ⟨Sum.inl i⟩
  obtain ⟨h, s2, hs⟩ := En.cx.2.1 k _ _ A _ c.toRc c.V dgr (by omega)
  obtain ⟨nms, hu, xi, prd, ol, st⟩ := hul _ _ _ c.toRc e₁ e₂ e₃ e₄ c.V h
  obtain ⟨sd, t, he, up⟩ := sides (.of_forall q) h
  choose φ hφ' using fun j => hX _ (c.X j)
  obtain ⟨π, πi, rfl, rfl, rfl, gen, ko⟩ := (pt _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p (io.comp (algebraMap K ℂ)) r φ₀ k₀ x r0 f₀ (fun y => iok y y.2) xk
    (fun f => ⟨(hφ f).1, (hφ f).2.2⟩) (.of_forall fun j φ a b => (tm j).2.1 φ a (b ▸ Set.mem_insert _ _))).2 φ
    (.of_forall fun j => RingHom.ext fun f => (hφ' j _).trans (hφ f).2.1.symm)
  obtain ⟨N, NK, dj⟩ := (nms.new ((Uz δ).σ g δ) (Base (c := c))).1 (c.κ · ^ (E₀ + 70)) (c.κ_pos.mono fun j z =>
    ⟨Nat.le_self_pow (by omega) _, Nat.pow_le_pow_right z E1⟩)
  have μe : ∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j ∧ c.μ' j ≤ (c.sc 4 j * c.τ j ^ (3 * c.C + 1)) ^ (2 * k) := (eventually_pow_column_bounds.and c.num).mono fun j h => by
    have := h.1 _ rfl
    rwa [eμ, ← el, ← e₄, show (fun j => _) j = l ^ col l k c.lam (c.Q j) (c.sc 4 j * c.a₀ j) from by rw [Rc.sc, Rc.a₀, q, h.2.1]]
  have ov : π.Over io z x := ⟨hz, fl, px, fun t => by rw [πi]; rfl, .of_forall hφ'⟩
  obtain ⟨T⟩ := tie _ c .inl π sd N (hy h sd t N.G) e₁ e₂ e₃ e₄ h4 eB (by omega) eZ dgr dj
    ((hu.ex false (fun _ => 2 * k) N.G (fun _ => le_rfl) (TE.gd_G nms N)).2 sd t up ((he.and c.Q₀_le).mono fun j h u => le_trans (by
      rw [h.1]; cases u; exacts [le_rfl, Nat.div_le_self _ _]) h.2)) ov.2.2.2.1 ⟨3 * c.C + 1, by
    filter_upwards [sc, κr, he, μe, μl, c.ν_eq, c.κ_pos] with j sc κr he μe μl ν z
    refine ⟨hφ' j, sc.2.2.2.2.2.1, ?_, ?_, ?_, he, ⟨ν.2.2.1, μl⟩, μe.1, μe.2, fun φ a b => (tm j).2.1 φ a (Set.mem_insert_of_mem _ b), (tm j).2.2⟩
    · rw [q, ← pow_mul]; exact κr.1 _ (by omega)
    · rw [NK]; exact Nat.pow_le_pow_right z (by omega)
    · rw [NK, ← pow_mul]; exact Nat.pow_le_pow_right z (hE ▸ Nat.mul_le_mul_left _ E₀.le_succ)⟩
  have Q4 : ∀ i, ∀ᶠ j in c.UU, c.τ j ^ i ≤ c.Q₀ j ^ 2 ∧ c.τ j ^ i ≤ c.Q₀ j ^ 4 := fun i => (τ_le i).mono fun j h =>
    ⟨h.trans (Nat.le_self_pow (by omega) _), h.trans (Nat.le_self_pow (by omega) _)⟩
  have fre : π.Fre i (x i) (c.Q₀ ^ 4) := ⟨fun f => (hφ f).2.2.2 i, (congrArg (fun L : IntermediateField ℚ ℂ_[p] => Algebra.trdeg ℚ L) kx).trans_ne px.2.2.2, Cg, s, (s · ^ 4), gen, by
    filter_upwards [sc, κr, Q4 c.C] with j sc κr b
    exact ⟨sc.1, by rw [Pi.pow_apply, q, ← pow_mul, ← pow_mul, ← mul_assoc, ← hd]; exact sc.2.1, sc.2.2.1, κr.2, b.2⟩⟩
  have le : Le' (c := c) 4 1 (π.r ·) := ((τ_le 4).and κr).mono fun j h => by
    rw [Pi.one_apply, one_mul, ← Nat.cast_pow]; exact Nat.cast_le.2 <| (h.1.trans_eq (q j)).trans (h.2.1 _ (by omega))
  have bar := bar _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd i _ _ fre
  have hx : ∀ j, x i ∈ PadicFieldIntegerSubring (π.o.k j) := fun j => Subring.subset_closure ⟨ko j (xk i), x1 i⟩
  let β : Bse c p :=
    { π := π, h := h, e := sd, t := t, i := i, x := x i, b := 5 * d, N := N, W := _, lam := _, f := _, η := _, up := up, dj := dj
      T := { T with mem := ⟨⟨T.mem.1.1, boundedElements_mono (H := c.Q₀ ^ 2 * c.τ ^ 4) (H' := c.Q₀ ^ 4) 1 ((Q4 4).mono fun j h => 
        (Nat.mul_le_mul_left (c.Q₀ j ^ 2) h.1).trans_eq (by rw [Pi.pow_apply]; ring)) _ T.mem.1.2⟩, T.mem.2⟩ }
      fre := ⟨fre, hx⟩
      s2 := ⟨s2, e₄ ▸ h4⟩
      num := ⟨3 * c.C + 1, by
        filter_upwards [sc, he, μe, c.κ_pos, c.τ_pos] with j sc he μe z y
        exact ⟨q j, ⟨sc.2.2.2.1, sc.2.2.2.2.1, sc.2.2.2.2.2.1⟩, NK ▸ Nat.pow_le_pow_right z (by omega), he,
          (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (pow_pos y _)) _).trans μe.1, μe.2⟩⟩
      law := moduleSystemLawsStatement_holds _ _ _ _
      hul := ⟨nms, hu, xi, prd, ol, En.bar.2.2.2.1 k n p _ _ A K c.V c.toRc _ _ _ π.w h nms hu xi st⟩
      loc := ⟨loc _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd, trivial⟩
      bar := fun Λ y => have b := bar.2 Λ y (sm he y); ⟨b.1, b.2 hx, brg _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd le h Λ xi,
        R.a.1 _ _ _ _ _ _ _ _ _ _ c p π sd i Λ (ws _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd le) y b.1⟩ }
  have w := loss (M := M) (y := (δ + 1) ^ a) (k := k) (by omega) (Nat.le_ceil C) (by positivity) (by rw [hk]; push_cast; rfl)
    (hs M (sc.mono fun j h => h.2.2.2.2.2.2.trans_eq (by rw [q, ← pow_mul, hd, hM]; congr 1; ring)))
  exact ⟨k, A, m, c, β, hk, ov, w.1, w.2⟩

end TranscendenceDegreeOne.E
