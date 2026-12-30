import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Scales
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Assembly.LegendreFamily.LevelThree

set_option autoImplicit false

open Filter Topology Fintype NumberField

namespace MainClauses.AnabelianReciprocity.ProP.Bound

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.S TranscendenceDegreeOne TranscendenceDegreeOne.E MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Classical

structure Adapted {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g}
    {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
    [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {p : ℕ} [Fact p.Prime] (s : Bse c p)
    (io : ℂ →+* ℂ_[p]) (z : Fin n → ℂ) {x : Fin n → ℂ_[p]} (P : Approximation x) (e : TensorCoordinates₂ g δ ℤ)
    (a : ℕ) : Prop where
  liesOver : s.π.Over io z x
  window : Nonempty (WindowLaws₂ s.π.w)
  filter_eq : c.b.U = P.filter
  lam_eq : s.lam = fun j => tn fun t => (e t : c.Zn j)
  f_eq : s.f = tn fun t β => Φ.val io z x (MumfordTateTateForms.LG.ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor e t τ)) /
    (∏ i, (β i).factorial : ℕ)
  entropy_pos : 0 < k * s.h.s2
  error_le : 4 * s.η ^ 2 ≤ k * s.h.s2
  scales : ∀ᶠ j in c.UU, c.Q₀ j ^ a ≤ P.scale j ∧ P.scale j ≤ c.Q₀ j ^ (2 * a) ∧
    s.π.r j = c.Q₀ j ^ (2 * a * (P.exponent + a))

theorem exists_adapted : ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ K₀ n g l [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l →
    0 < g → ∀ (p : ℕ) [Fact p.Prime] (x : Fin n → ℂ_[p]) (P : Approximation x), ∀ i ∈ P.free,
    ∃ C : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (δ k : ℕ) (io : ℂ →+* ℂ_[p]) z
      (e : TensorCoordinates₂ g δ ℤ), MumfordTateTateForms.ee (1 / (16 * l)) ∈ K → Φ.PeriodBoundDef1 l K z e → Φ.Point io K z x → 0 < k →
      C * (δ + 1) ≤ k → ∃ E b : ℕ, ∀ (m' : ℕ) good, TranscendenceDegreeOne.E.All good →
        ∃ (A : Arith) (m : ℕ) (c : Cx A Φ K l k δ (Fin m ⊕ Fin m')) (s : Bse c p),
          Adapted s io z P e a ∧ good c ∧ c.E = E ∧ s.b = b ∧ s.i = i ∧ ∀ u, Sum.inr u ∉ s.W := by
  obtain ⟨Cg, generic⟩ := wg_of small_index_reduction freePointLengthStatement_holds lengths_of_values_general_point
  obtain ⟨_, pt⟩ := periodBound_input_holds.cx.2.2.1
  refine ⟨4 * (Cg + 1), fun a ha K₀ n g l _ Φ fam g0 p _ x P i hi => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * a * (P.exponent + a) := ⟨_, rfl⟩
  have R4 : 4 ≤ R := hR ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨M, hM⟩ : ∃ M, M = 12 * R := ⟨_, rfl⟩
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  obtain ⟨C, tie⟩ := Three.ties K₀ n g l Φ fam (1 / (16 * M)) (by positivity)
  refine ⟨16 * M * ⌈C⌉₊, fun K _ δ k io z e ee seeded px k0 hk => ?_⟩
  have hz := seeded.1.1
  have fl := seeded.1.2.1
  have kl : K₀ ≤ K := le_sup_left.trans fl
  obtain ⟨-, x1, ⟨k₀, f₀, iok, xk⟩, φ₀, hφ, kx, hX⟩ :=
    valuesAtPointStatement_holds K₀ n g l Φ K fam kl inferInstance ee p io z x hz fl px
  obtain ⟨Z, p', _, S, S', hZ, fS, fS', tie⟩ := tie K p δ io z x e (fun {_} => seeded) px
  obtain ⟨E₀, lam, tie⟩ := tie k
  obtain ⟨E, hE⟩ : ∃ E, E = (E₀ + 70) * (E₀ + 1) := ⟨_, rfl⟩
  have E1 : E₀ + 70 ≤ E := hE ▸ Nat.le_mul_of_pos_right _ E₀.succ_pos
  obtain ⟨b, hb⟩ : ∃ b, b = 8 * E * R := ⟨_, rfl⟩
  have b1 : 8 * E * 4 ≤ b := hb ▸ Nat.mul_le_mul_left _ R4
  refine ⟨E, b, fun m' good all => ?_⟩
  obtain ⟨m, tie⟩ := tie (12 * b)
  obtain ⟨A, ⟨dg⟩⟩ := HeightLimitLattices.base
  obtain ⟨𝒮⟩ := JetModuleSystems.U.jetSystems_holds A (2 * k)
  obtain ⟨𝒮₁⟩ := JetModuleSystems.U.jetSystems_holds A 1
  obtain ⟨C', tie, pt, hul, C4, bar, ws, brg, loc, all⟩ := ((tie A dg 𝒮 𝒮₁).and <|
    (pt k A dg 𝒮 𝒮₁).and <| (periodBound_input_holds.hul k A dg 𝒮 𝒮₁).and <| (eventually_ge_atTop 4).and <|
    (periodBound_input_holds.bar.1 k A dg 𝒮 𝒮₁).and <| (periodBound_input_holds.bar.2.1 k A dg 𝒮 𝒮₁).and <|
    (periodBound_input_holds.bar.2.2.1 k A dg 𝒮 𝒮₁).and <| (periodBound_input_holds.cx.2.2.2 k A dg 𝒮 𝒮₁).and (all k A dg 𝒮 𝒮₁)).exists
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰, 𝒰 = P.filter := ⟨_, rfl⟩
  have top : Tendsto P.scale 𝒰 atTop := h𝒰 ▸ P.tendsto_scale
  have free : ∀ᶠ j in (𝒰 : Filter ℕ), MumfordTateTateForms.LG.Free (x i) (P.scale j) (P.scale j ^ P.exponent) :=
    h𝒰 ▸ P.isFree.mono fun j h => h.free ⟨i, hi⟩
  obtain ⟨Q, κ, r, κt, r0, sc, primes⟩ := exists_parameters degreeOnePlacePrimes_holds K top (D := 8 * E * a)
    (b := b) (Nat.mul_pos (by omega) (by omega)) (by omega)
  have κr : ∀ᶠ j in (𝒰 : Filter ℕ), (∀ u ≤ b, κ j ^ u ≤ r j) ∧ r j ≤ Q j :=
    (sc.and (κt.eventually_gt_atTop 0)).mono fun j h =>
      ⟨fun u le => (Nat.pow_le_pow_right h.2 le).trans h.1.2.2.1.ge,
        (Nat.le_self_pow (by omega) _).trans h.1.2.2.2.1⟩
  obtain ⟨c, ⟨e₁, e₂, e₃, e₄, rfl, eB, eh, el⟩, ⟨rfl, rfl, eQ, rfl, eμ, eZ⟩, dgr, μl, tm⟩ :=
    periodBound_input_holds.cx.1 K₀ n g l Φ K fam kl inferInstance ee A dg k δ C' E (12 * b) 2 (lam + (4 * k + 2)) 𝒮 𝒮₁
      (Fin m ⊕ Fin m') 𝒰 Q (κ · ^ (8 * E)) κ
      (fun j => FJ.col l k (lam + (4 * k + 2)) (Q j)
        (κ j ^ (8 * E) / κ j ^ (4 * E) * ⌊Real.log (Q j)⌋₊ ^ (3 * C')))
      Z p p' (insert x S) S' g0 k0 ⟨by omega, by omega, le_rfl, by omega⟩ hZ (fS.insert x) fS'
      (h𝒰 ▸ P.le_atTop)
      (tendsto_atTop_mono' _ (κr.mono fun j h => by simpa using (h.1 1 (by omega)).trans h.2) κt)
      ((κr.and sc).mono fun j h => ⟨⟨le_rfl, (h.1.1 _ (by omega)).trans h.1.2⟩,
        h.2.2.2.2.2.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)),
        FJ.col_le ((r0 j).trans_le h.1.2)⟩) primes
  have h4 : 2 * c.h ≤ C' := by omega
  have q : ∀ j, c.Q₀ j = c.κ j ^ (8 * c.E) := congrFun eQ
  have : Nonempty c.V := ⟨Sum.inl i⟩
  obtain ⟨h, s2, hs⟩ := periodBound_input_holds.cx.2.1 k _ _ A _ c.toRc c.V dgr (by omega)
  obtain ⟨nms, hu, xi, prd, ol, st⟩ := hul _ _ _ c.toRc e₁ e₂ e₃ e₄ c.V h
  obtain ⟨sd, t, he, up⟩ := FJ.sides (.of_forall q) h
  choose φ hφ' using fun j => hX _ (c.X j)
  obtain ⟨π, πi, rfl, rfl, rfl, ⟨wf⟩, ko⟩ : ∃ π : c.Pt p, π.io = io.comp (algebraMap K ℂ) ∧
      π.r = r ∧ π.φ₀ = φ₀ ∧ π.φ = φ ∧ Nonempty (WindowLaws₂ π.w) ∧ ∀ j, k₀ ≤ π.o.k j := by
    obtain ⟨π, a₁, a₂, a₃, a₄, -, ko⟩ := (pt _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p
      (io.comp (algebraMap K ℂ)) r φ₀ k₀ x r0 f₀ (fun y => iok y y.2) xk
      (fun f => ⟨(hφ f).1, (hφ f).2.2⟩)
      (.of_forall fun j φ u v => (tm j).2.1 φ u (v ▸ Set.mem_insert _ _))).2 φ
      (.of_forall fun j => RingHom.ext fun f => (hφ' j _).trans (hφ f).2.1.symm)
    obtain ⟨w, wf⟩ := window_at_fixed_place _ _ _ K c.g.K c.g.m c.g.hK p π.io π.r π.o
    exact ⟨{ π with w := w }, a₁, a₂, a₃, a₄, wf, ko⟩
  have scales : ∀ᶠ j in c.UU, c.Q₀ j ^ a ≤ P.scale j ∧ P.scale j ≤ c.Q₀ j ^ (2 * a) ∧
      π.r j = c.Q₀ j ^ (2 * a * (P.exponent + a)) := sc.mono fun j u => by
    rw [q, ← pow_mul, ← pow_mul, ← pow_mul, ← hR, ← hb, mul_left_comm]
    exact ⟨u.1, u.2.1, u.2.2.1⟩
  obtain ⟨N, NK, dj⟩ := (nms.new ((Uz δ).σ g δ) (Cx.Base (c := c))).1 (c.κ · ^ (E₀ + 70))
    (c.κ_pos.mono fun j u => ⟨Nat.le_self_pow (by omega) _, Nat.pow_le_pow_right u E1⟩)
  have μe : ∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j ∧
      c.μ' j ≤ (c.sc 4 j * c.τ j ^ (3 * c.C + 1)) ^ (2 * k) :=
    (FJ.eventually_pow_column_bounds.and c.num).mono fun j h => by
      have := h.1 _ rfl
      rwa [eμ, ← el, ← e₄, show (fun j => _) j = l ^ FJ.col l k c.lam (c.Q j) (c.sc 4 j * c.a₀ j)
        from by rw [Rc.sc, Rc.a₀, q, h.2.1]]
  have ov : π.Over io z x := ⟨hz, fl, px, fun t => by rw [πi]; rfl, .of_forall hφ'⟩
  obtain ⟨T⟩ := tie _ c .inl π sd N (Cx.hy h sd t N.G) e₁ e₂ e₃ e₄ h4 eB (by omega) eZ dgr dj
    ((hu.ex false (fun _ => 2 * k) N.G (fun _ => le_rfl) (TE.gd_G nms N)).2 sd t up
      ((he.and c.Q₀_le).mono fun j h u => le_trans (by
        rw [h.1]; cases u; exacts [le_rfl, Nat.div_le_self _ _]) h.2))
    ov.2.2.2.1 ⟨3 * c.C + 1, by
      filter_upwards [sc, κr, he, μe, μl, c.ν_eq, c.κ_pos] with j sc κr he μe μl ν pos
      refine ⟨hφ' j, sc.2.2.2.1, ?_, ?_, ?_, he, ⟨ν.2.2.1, μl⟩, μe.1, μe.2,
        fun φ u v => (tm j).2.1 φ u (Set.mem_insert_of_mem _ v), (tm j).2.2⟩
      · rw [q, ← pow_mul]; exact κr.1 _ (by omega)
      · rw [NK]; exact Nat.pow_le_pow_right pos (by omega)
      · rw [NK, ← pow_mul]
        exact Nat.pow_le_pow_right pos (hE ▸ Nat.mul_le_mul_left _ E₀.le_succ)⟩
  have small : ∀ i, ∀ᶠ j in c.UU, c.τ j ^ i ≤ c.Q₀ j ^ 2 ∧ c.τ j ^ i ≤ c.Q₀ j ^ 4 := fun i =>
    (FJ.τ_le i).mono fun j h =>
      ⟨h.trans (Nat.le_self_pow (by omega) _), h.trans (Nat.le_self_pow (by omega) _)⟩
  have fre : π.Fre i (x i) (c.Q₀ ^ 4) := by
    refine ⟨fun f => (hφ f).2.2.2 i,
      (congrArg (fun L : IntermediateField ℚ ℂ_[p] => Algebra.trdeg ℚ L) kx).trans_ne px.2.2.2,
      Cg, P.scale, (P.scale · ^ P.exponent), generic _ _ _ K c.g.K c.g.m c.g.hK p _ _ _ π.w wf, ?_⟩
    filter_upwards [scales, free, κr, small c.C, c.κ_pos, top.eventually_ge_atTop 2]
      with j sc free κr small pos two
    refine ⟨free, le_trans ?_ sc.1, ?_, κr.2, small.2⟩
    · rw [Pi.pow_apply, ← pow_mul]
      exact Nat.pow_le_pow_right (q j ▸ pow_pos pos _) ha
    · have u : P.scale j ^ P.exponent ≤ P.scale j ^ (P.exponent + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have v : P.scale j ≤ P.scale j ^ (P.exponent + 1) := Nat.le_self_pow (by omega) _
      calc _ ≤ P.scale j * (2 * P.scale j ^ (P.exponent + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ P.scale j * (P.scale j * P.scale j ^ (P.exponent + 1)) := by gcongr
        _ = P.scale j ^ (P.exponent + 3) := by ring
        _ ≤ P.scale j ^ (P.exponent + a) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ _ := by rw [sc.2.2, pow_mul]; exact Nat.pow_le_pow_left sc.2.1 _
  have le : Cx.Le' (c := c) 4 1 (π.r ·) := ((FJ.τ_le 4).and κr).mono fun j h => by
    rw [Pi.one_apply, one_mul, ← Nat.cast_pow]
    exact Nat.cast_le.2 <| (h.1.trans_eq (q j)).trans (h.2.1 _ (by omega))
  have bar := bar _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd i _ _ fre
  have hx : ∀ j, x i ∈ TranscendenceDegreeOne.E.PadicFieldIntegerSubring (π.o.k j) := fun j => Subring.subset_closure ⟨ko j (xk i), x1 i⟩
  let s : Bse c p :=
    { π := π, h := h, e := sd, t := t, i := i, x := x i, b := b, N := N, W := _, lam := _, f := _
      η := _, up := up, dj := dj
      T := { T with
        mem := ⟨⟨T.mem.1.1, Rc.boundedElements_mono (H := c.Q₀ ^ 2 * c.τ ^ 4) (H' := c.Q₀ ^ 4) 1
          ((small 4).mono fun j h => (Nat.mul_le_mul_left (c.Q₀ j ^ 2) h.1).trans_eq
            (by rw [Pi.pow_apply]; ring)) _ T.mem.1.2⟩, T.mem.2⟩ }
      fre := ⟨fre, hx⟩
      s2 := ⟨s2, e₄ ▸ h4⟩
      num := ⟨3 * c.C + 1, by
        filter_upwards [sc, he, μe, c.κ_pos, c.τ_pos] with j sc he μe u v
        exact ⟨q j, ⟨sc.2.2.1.ge, sc.2.2.1.trans_le (Nat.pow_le_pow_right u b.le_succ), sc.2.2.2.1⟩,
          NK ▸ Nat.pow_le_pow_right u (by omega), he,
          (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (pow_pos v _)) _).trans μe.1, μe.2⟩⟩
      law := moduleSystemLawsStatement_holds _ _ _ _
      hul := ⟨nms, hu, xi, prd, ol,
        periodBound_input_holds.bar.2.2.2.1 k n p _ _ A K c.V c.toRc _ _ _ π.w h nms hu xi st⟩
      loc := ⟨loc _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd, trivial⟩
      bar := fun Λ y =>
        have u := bar.2 Λ y (FJ.sm he y)
        ⟨u.1, u.2 hx, brg _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd le h Λ xi,
          TranscendenceDegreeOne.E.twist_proposition _ _ _ _ _ _ _ _ _ _ c p π sd i Λ
            (ws _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4 p π sd le) y u.1⟩ }
  have error := error_le_entropy (C := C) (y := (δ + 1) ^ 1) (k := k) M0 (Nat.cast_pos.2 k0)
    (le_trans (by push_cast; rw [pow_one, ← mul_assoc]; gcongr; exact Nat.le_ceil C)
      (Nat.cast_le.2 hk))
    (hs M (sc.mono fun j h => h.2.2.2.2.trans_eq (by rw [q, ← pow_mul, hb, hM]; congr 1; ring)))
  exact ⟨A, m, c, s, ⟨ov, ⟨wf⟩, h𝒰, rfl, rfl, error.1, error.2, scales⟩,
    all _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ h4, rfl, rfl, rfl, fun u o => Sum.inl_ne_inr o.choose_spec⟩

end MainClauses.AnabelianReciprocity.ProP.Bound
