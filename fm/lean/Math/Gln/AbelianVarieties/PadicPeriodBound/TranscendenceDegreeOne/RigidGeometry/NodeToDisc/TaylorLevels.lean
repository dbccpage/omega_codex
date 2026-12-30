import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.NodeToDisc.Intertwiners

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
namespace Dd
variable {j N s : ℕ} {o₁ : Fin n → ℕ} {z : c.NodeClassWithJet} {W : Set Ax} {μ μ' h : ℕ → ℕ} {r : z.JetGridPresentation W μ μ' h} {Λ : π.Loc} {t : ∀ j, (c.X j).G} {io : ℂ →+* ℂ_[p]} {x : Fin n → ℂ_[p]}
variable (io z j) in
def φz : (c.X j).S →+* ℂ_[p] := (io.comp (Pi.evalRingHom (fun _ : Φ.T => ℂ) z.z)).comp (c.X j).S.subtype
theorem ser_tay (f : (c.X j).S) : (Φ.ser z.z (ext Φ f.1)).map io = (c.X j).residueDiscTaylorSeries (φz j z io) f := MvPowerSeries.ext fun β => by
  change _ = io (((∏ i, (β i).factorial : ℕ) : ℂ) * _) / _
  rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _))]; rfl
theorem integral_and_reduction_eq_self {S G : Type} [DecidableEq G] {o : Fin n → ℕ} {a a' : Ax → ℕ} (f : S → G) (q : ExponentBox₅ a) : π.o.PadicMatrixCondition j (GridBlockMatrix o o₁ a' _ f q) ∧ (GridBlockMatrix o o₁ a' _ f q).map (π.o.rd j) = GridBlockMatrix o o₁ a' _ f q :=
  ⟨fun y x => by rw [GridBlockMatrix, translationMatrix_zero₂]; split_ifs; exacts [one_mem _, zero_mem _, zero_mem _], by ext; simp [GridBlockMatrix, translationMatrix_zero₂, apply_ite (π.o.rd j)]⟩
variable (π j N o₁ r Λ t io) in
structure Tau (d : Fin n → ℂ_[p]) (φ : (c.X j).S →+* ℂ_[p]) (τ : (c.X j).S →+* LevelShiftRelatedSubring π j o₁ (r.o.e j) d) (ω : Ax → LevelShiftRelatedSubring π j o₁ (r.o.e j) d) : Prop where
  G : π.PointHomLaws φ
  hk : ∀ i, d i ∈ PadicFieldIntegerSubring (π.o.k j)
  sh : ∀ (σ : (c.X j).G) f, (c.X j).residueDiscTaylorSeries φ ((t j * σ).1 f) = (c.X j).residueDiscTaylorSeries (π.φ j) (σ.1 f)
  nr : ∀ f, ‖φ f - φz j z io f‖ < 1
  t1 : ∀ f, g1 (τ f) = (c.X j).tay c.st.fam (φz j z io) f
  t2 : ∀ f, g2 (τ f) = (c.X j).tay c.st.fam φ f
  w1 : ∀ u, g1 (ω u) = p ^ N * (r.w j u).map π.io
  w2 : ∀ u, g2 (ω u) = p ^ N * Λ.w j u
  sheet : Φ.OnEtaleSheet io z.z
theorem ex_tau (O : π.Ovr io z.z x t) (e : ∀ f, π.φ j f = Φ.val io z.z x (ext Φ ((t j).1 f))) (G : π.PointHomLaws (π.φ j))
    (hd : ∀ i, ‖x i - io (Φ.y z.z i)‖ ^ s ≤ ((p : ℝ) ^ π.r j)⁻¹ ∧ o₁ i + s ≤ r.o.e j i ∧ o₁ i ≤ Λ.o.e j i)
    (d0 : r.d j ≠ 0) (b : ∀ u, (r.d j : K) • r.w j u = (r.b j u).eval₂ (MvPowerSeries.C.comp (algebraMap _ K)) (fun i => .C (z.y i) + .X i) ∧
      π.io (r.d j) • Λ.w j u = (r.b j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (π.xs j) ∧ ∀ x, ‖(p : ℂ_[p]) ^ N * π.io ((r.b j u).coeff x)‖ ≤ ‖π.io (r.d j)‖) :
    ∃ d φ τ ω, Tau π j N o₁ r Λ t io d φ τ ω := by
  obtain ⟨⟨O₁, sheet⟩, O₂, O₃, -⟩ := O
  have fam := c.st.fam
  have G' := (G.sg (t j)⁻¹).1
  have sh : ∀ (σ : (c.X j).G) f, (c.X j).residueDiscTaylorSeries (Pt.sg (π.φ j) (t j)⁻¹) ((t j * σ).1 f) = (c.X j).residueDiscTaylorSeries (π.φ j) (σ.1 f) := fun σ f =>
    ((G.sg _).2 _).trans (congrArg _ ((t j).1.symm_apply_apply _))
  have e' : ∀ f, Pt.sg (π.φ j) (t j)⁻¹ f = evS (fun i => x i - io (Φ.y z.z i)) ((c.X j).residueDiscTaylorSeries (φz j z io) f) := fun f =>
    (e _).trans (by rw [← ser_tay]; exact congrArg (fun f : (c.X j).S => Φ.val io z.z x (ext Φ f)) ((t j).1.apply_symm_apply f))
  generalize Pt.sg (π.φ j) (t j)⁻¹ = φ at G' sh e'
  have iz : ∀ f, ‖φz j z io f‖ ≤ 1 := lift_int _ rfl fun f => O₁ _ f.2
  have i' : ∀ f, ‖φ f‖ ≤ 1 := fun f => (mem_admissible_iff.1 (G'.int f)).2
  have yz : ∀ i, φz j z io ((c.X j).y i) = π.io (z.y i) := fun i => (congrArg io (z.eq.1 i).symm).trans (O₃ _).symm
  have hk : ∀ i, x i - io (Φ.y z.z i) ∈ PadicFieldIntegerSubring (π.o.k j) := fun i => by
    have := e' ((c.X j).y i)
    rw [show (c.X j).residueDiscTaylorSeries _ _ = _ from (c.X j).tay_y fam _ i, evalSeries_C_add_X] at this
    rw [eq_sub_of_add_eq' this.symm]
    exact sub_mem (G'.int _) (mem_admissible_iff.2 ⟨yz i ▸ (π.o.fin j).2.2 _, iz _⟩)
  replace O₂ : ∀ i, ‖x i - io (Φ.y z.z i)‖ < 1 := O₂
  obtain ⟨d, hx⟩ : ∃ d, d = fun i => x i - io (Φ.y z.z i) := ⟨_, rfl⟩
  simp only [← hx, ← congrFun hx] at e' hk O₂ hd
  have rl : ∀ f, ((c.X j).tay fam (φz j z io) f, (c.X j).tay fam φ f) ∈ ShiftRelatedSeriesPairs o₁ (r.o.e j) d ((p : ℝ≥0) ^ π.r j)⁻¹ := fun f =>
    (shift_residueDiscTaylorSeries _ c.st iz O₂ e' f).rl ((c.X j).tay_int _ c.st iz f) ((c.X j).tay_int _ c.st i' f) fun i => ⟨(O₂ i).le, by simpa using (hd i).1, (hd i).2.1⟩
  have cw : ∀ u, ∃ y : LevelShiftRelatedSubring π j o₁ (r.o.e j) d, g1 y = p ^ N * (r.w j u).map π.io ∧ g2 y = p ^ N * Λ.w j u := fun u =>
    have := cen (j := j) (S := ShiftRelatedSeriesPairs o₁ (r.o.e j) d ((p : ℝ≥0) ^ π.r j)⁻¹ ⊓ (π.o.IntegralSeries₄ j n).comap (RingHom.snd _ _)) d0 (b u).1 (b u).2.1 (b u).2.2
      (fun _ h => ⟨const_pair_mem_shiftRelatedSeriesPairs (mem_admissible_iff.1 h).2, Pw.C_mem h⟩) fun i => by
        rw [← yz, ← (c.X j).tay_y fam, show π.xs j i = (c.X j).tay fam φ _ by rw [(c.X j).tay_y, G'.y, ← G.y]; rfl]; exact ⟨rl _, G'.tay _⟩
    ⟨⟨⟨_, this.1⟩, this.2⟩, rfl, rfl⟩
  choose ω w1 w2 using cw
  exact ⟨d, φ, ((((c.X j).tay fam _).prod ((c.X j).tay fam φ)).codRestrict _ rl).codRestrict _ G'.tay, ω, G', hk, sh, fun f => by
    rw [e', ← (c.X j).tay_const fam (φz j z io)]; exact ev_near O₂ ((c.X j).tay_int _ c.st iz f), fun _ => rfl, fun _ => rfl, w1, w2, sheet⟩
variable {d : Fin n → ℂ_[p]} {φ : (c.X j).S →+* ℂ_[p]} {τ : (c.X j).S →+* LevelShiftRelatedSubring π j o₁ (r.o.e j) d} {ω : Ax → LevelShiftRelatedSubring π j o₁ (r.o.e j) d}
variable (τ) in
def SheetTaylorPair (f : (c.X j).S) (σ : c.Gx.ι j) : LevelShiftRelatedSubring π j o₁ (r.o.e j) d := τ ((c.eG j σ).1 f)
variable (τ) in
def SheetTaylorPairMatrix : Matrix (c.Gx.ι j) (c.Gx.ι j) (LevelShiftRelatedSubring π j o₁ (r.o.e j) d) := (Matrix.of fun σ a => (c.eG j σ).1 ((c.fr j).b (c.eG j a))).map τ
abbrev mM {R I J L : Type} [CommRing R] [Fintype J] (s : Matrix I J R) (t : Matrix J L R) : Matrix I L R := s * t
theorem sc_comm {R S G : Type} [CommRing R] [CommRing S] [Fintype G] [DecidableEq G] {o} (ψ : S →+* Matrix (G × ExponentBox₅ o) (G × ExponentBox₅ o) R) {x w} (h : ψ x = vi o (scalar G w)) (B) (p N : ℕ) :
    vi (n := n) o B * ψ ((p : S) ^ N * x) = vi o (scalar G ((p : PS n R) ^ N * w)) * vi o B := by
  rw [map_mul ψ, h, map_pow, map_natCast, ← map_natCast ((vi o).comp (scalar G)), ← map_pow, RingHom.comp_apply, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg _ (scalar_commute _ (fun _ => .all _ _) _).eq.symm
theorem cm {R T G : Type} [CommRing R] [CommRing T] [Fintype G] [DecidableEq G] (f : T →+* PS n R) (o) (F F' : G → T) : dg o (f ∘ (F * F')) = dg o (f ∘ F) * dg o (f ∘ F') := by
  rw [← map_mul]; congr 1; funext _; exact map_mul f _ _
theorem inv_eq {R T G : Type} [CommRing R] [CommRing T] [Fintype G] [DecidableEq G] (f : T →+* PS n R) {o m d} {B C : Matrix G G T} {H H'} (a : B * C = diagonal (H * H'))
    {U : Matrix (ExponentBox₅ m) (ExponentBox₅ o) R} (hU : Tm o m d * U = 1) : mM (mM (vi o (B.map f)) (T1 G o m d)) (mM ((1 : Matrix G G R) ⊗ₖ U) (vi o (C.map f))) = dg o (f ∘ H) * dg o (f ∘ H') := by
  rw [mM, mM, mM, Matrix.mul_assoc, ← Matrix.mul_assoc (T1 _ _ _ _), ← mul_kronecker_mul, hU, mul_one, one_kronecker_one, one_mul, ← map_mul, ← Matrix.map_mul, a, diagonal_map (map_zero _), ← cm]; rfl
theorem cz {R T G : Type} [CommRing R] [CommRing T] [Fintype G] [DecidableEq G] (f : T →+* PS n R) (o) (D : G → ℤ) : dg o (f ∘ fun σ => (D σ : T)) = diagonal fun y => (D y.1 : R) := by
  rw [← blockDiagonalJet_intCast]; congr 1; funext _; exact map_intCast f _
theorem two {R S T G : Type} [CommRing R] [CommRing S] [CommRing T] [Fintype G] [DecidableEq G] {f : T →+* PS n R} {i : S →+* R} {o} {B} {X Y : Matrix (G × ExponentBox₅ o) (G × ExponentBox₅ o) S} {F F' : G → T}
    (a : B * X.map i = dg o (f ∘ F) * B) (b : B * Y.map i = dg o (f ∘ F') * B) : B * (X * Y).map i = dg o (f ∘ (F * F')) * B ∧ B * (X * Y).map i = dg o (f ∘ (F' * F)) * B := by
  rw [mul_comm F', and_self, Matrix.map_mul, ← mul_assoc, a, mul_assoc, b, cm, mul_assoc]
theorem cn {R T G : Type} [CommRing R] [CommRing T] [Fintype G] [DecidableEq G] (f : T →+* PS n R) (o) (M : ℕ) : dg (G := G) o (f ∘ fun _ => (M : T)) = M • 1 := by
  rw [nsmul_one, ← map_natCast (dg o)]; congr 1; funext _; exact map_natCast f _
variable (P : Tau π j N o₁ r Λ t io d φ τ ω)
include P
theorem Tau.S (f) : (Sh z.z r.o f).map io = dg _ (g1 ∘ SheetTaylorPair τ f) * vi _ ((SheetTaylorPairMatrix τ).map g1) := by
  rw [show dg _ _ = vi _ (diagonal _) from rfl, ← map_mul]; ext y x
  refine (congrFun₂ (jetMatrix_map₂ io _ _) _ _).trans (congrArg (jm _ · y.2 x.2) ?_)
  rw [sr, ser_tay, diagonal_mul, map_mul]; exact (map_mul ((c.X j).tay c.st.fam _) _ _).trans (by rw [← P.t1, ← P.t1]; rfl)
theorem Tau.S1 : (Sh z.z r.o 1).map io = vi _ ((SheetTaylorPairMatrix τ).map g1) := by rw [P.S, show g1 ∘ SheetTaylorPair τ 1 = 1 by funext _; simp [SheetTaylorPair], map_one, one_mul]
theorem Tau.uB : IsUnit (vi (r.o.e j) ((SheetTaylorPairMatrix τ).map g1)) := by
  obtain ⟨_, v⟩ := c.isUnit_branchMatrix_and_growth z.mem
  convert ((v j 0 _ le_rfl).1.map (MvPowerSeries.map io).mapMatrix).map (vi (r.o.e j)) using 2
  ext1 σ a; exact (P.t1 _).trans (ser_tay _).symm
theorem Tau.exC : ∃ C u, SheetTaylorPairMatrix τ * C = diagonal (SheetTaylorPair τ (c.fr j).h * u) ∧ ∀ σ, ‖constantCoeff (g1 (u σ))‖ = 1 ∧ ‖constantCoeff (g2 (u σ))‖ = 1 := by
  obtain ⟨C, u, a, un⟩ := Dd.exC (c.fr j) (c.eG j) (fun f => (mem_admissible_iff.1 (P.G.int f)).2) (P.sheet.imp_right fun s => by
    simpa only [sub_zero] using near_trans (c := 0) (P.nr ⟨_, (c.X j).le a_mem⟩) (by rwa [sub_zero]))
  refine ⟨C.map τ, τ ∘ u, by rw [SheetTaylorPairMatrix, ← Matrix.map_mul, a, diagonal_map (map_zero τ)]; congr 1; funext σ; exact map_mul _ _ _, fun σ => ?_⟩
  have := P.nr (u σ)
  rw [Function.comp, P.t1, P.t2, (c.X j).tay_const, (c.X j).tay_const, ← sub_sub_cancel (φ (u σ)) (φz _ _ _ _), sub_eq_add_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, un]; exact this.ne'), norm_neg, un, max_eq_left this.le]
  exact ⟨rfl, rfl⟩
variable (O₃ : ∀ y : K, π.io y = io y) (hd : ∀ i, o₁ i ≤ r.o.e j i ∧ o₁ i ≤ Λ.o.e j i)
    (J : ∀ q, (∀ f : (c.X j).S, Sh z.z r.o 1 * ((r.φ q).ψ j (c.em j f)).map (algebraMap K ℂ) = Sh z.z r.o f) ∧ ∀ u, (r.φ q).ψ j (c.cov.y j (.X (Sum.inr u))) =
      (1 : Matrix (c.Gx.ι j) (c.Gx.ι j) K) ⊗ₖ jm _ (r.w j u + ((q j u : ℕ) : PS n K)))
    (L : (∀ f : (c.X j).S, Λ.ψ j (c.em j f) = blockDiagonal fun q : Λ.B.ι j => jm (Λ.o.e j) (π.tay ((Λ.sh j q.1).1 f))) ∧ ∀ u,
      Λ.ψ j (c.cov.y j (.X (Sum.inr u))) = blockDiagonal fun q : Λ.B.ι j => jm (Λ.o.e j) (Λ.w j u + ((q.2 u : ℕ) : PS n ℂ_[p])))
include O₃ J
theorem Tau.J1 (q f) : vi _ ((SheetTaylorPairMatrix τ).map g1) * ((r.φ q).ψ j (c.embedIntoCoverHom j f)).map π.io = dg _ (g1 ∘ SheetTaylorPair τ f) * vi _ ((SheetTaylorPairMatrix τ).map g1) := by
  rw [← P.S, ← (J q).1 f, Matrix.map_mul, P.S1, c.em_eq]; exact congrArg _ (Matrix.ext fun _ _ => O₃ _)
omit O₃ in
theorem Tau.X1 (q u) : vi _ ((SheetTaylorPairMatrix τ).map g1) * π.io.mapMatrix ((r.φ q).ψ j (p ^ N * c.cov.y j (.X (Sum.inr u)))) = vi _ (scalar _ (g1 (ω u + Nat.cast (p ^ N * q j u)))) * vi _ ((SheetTaylorPairMatrix τ).map g1) := by
  have : π.io.mapMatrix ((r.φ q).ψ j (c.cov.y j (.X (Sum.inr u)))) = vi _ (scalar _ ((r.w j u).map π.io + ((q j u : ℕ) : PS n ℂ_[p]))) := by
    rw [(J q).2]; ext y x; refine .trans ?_ (blockDiagonalJet_apply _ _ _).symm
    have := congrFun₂ (jetMatrix_map₂ π.io _ (r.w j u + ((q j u : ℕ) : PS n K))) y.2 x.2
    rw [map_add, map_natCast] at this
    by_cases h : y.1 = x.1 <;> simp [one_apply, h, ← this]
  rw [map_add, P.w1, map_natCast, Nat.cast_mul, Nat.cast_pow p N, ← mul_add]
  exact sc_comm (π.io.mapMatrix.comp ((r.φ q).ψ j)) this _ _ _
include hd L
omit O₃ J in
theorem Tau.X2 (q u) : mM (LevelGridBlockMatrix j o₁ r Λ t ℂ_[p] q) (Λ.ψ j (p ^ N * c.cov.y j (.X (Sum.inr u)))) = mM (dg o₁ fun _ => g2 (ω u + Nat.cast (p ^ N * q u))) (LevelGridBlockMatrix j o₁ r Λ t ℂ_[p] q) := by
  refine .trans (congrArg _ ?_) (characterBlock_mul (fun i => (hd i).2) _ _ (F := fun x => (p ^ N : ℕ) • (Λ.w j u + ((x.2 u : ℕ) : PS n ℂ_[p]))) fun x h => by rw [map_add, P.w2, h, map_natCast]; simp [mul_add])
  rw [← Nat.cast_pow p N, ← nsmul_eq_mul, map_nsmul, L.2, ← blockDiagonal_smul]
  congr 1; funext x; exact (map_nsmul (jH (S := ℂ_[p]) _) _ _).symm
theorem Tau.gen (q) {e : c.V → ℕ} (x) (y : ExponentBox₅ e) (l : ∀ u, e (Sum.inr u) ≤ r.a.e j u) {γ} (k : γ = c.cov.fr j x * c.cov.y j (.monomial (mon y) 1)) {M : ℕ} (hM : M = p ^ (N * ∑ u, r.a.e j u)) :
    ∃ F : c.Gx.ι j → LevelShiftRelatedSubring π j o₁ (r.o.e j) d, vi _ ((SheetTaylorPairMatrix τ).map g1) * (M • (r.φ q).ψ j γ).map π.io = dg _ (g1 ∘ F) * vi _ ((SheetTaylorPairMatrix τ).map g1) ∧
      mM (LevelGridBlockMatrix j o₁ r Λ t ℂ_[p] (q j)) (M • Λ.ψ j γ) = mM (dg o₁ (g2 ∘ F)) (LevelGridBlockMatrix j o₁ r Λ t ℂ_[p] (q j)) := by
  let Jn : Subring (c.cov.S j × (c.Gx.ι j → LevelShiftRelatedSubring π j o₁ (r.o.e j) d)) := Itw (vi _ ((SheetTaylorPairMatrix τ).map g1)) (π.io.mapMatrix.comp (((r.φ q).ψ j).comp (.fst _ _))) ((dg _).comp ((g1.compLeft _).comp (.snd _ _))) ⊓
    Itw (LevelGridBlockMatrix j o₁ r Λ t _ (q j)) ((Λ.ψ j).comp (.fst _ _)) ((dg _).comp ((g2.compLeft _).comp (.snd _ _)))
  have m1 : ∀ f, c.embedIntoCoverHom j f ∈ Jn.map (.fst _ _) := fun f => ⟨(_, SheetTaylorPair τ f), ⟨P.J1 O₃ J q f, (congrArg _ (c.em_eq j f ▸ L.1 f)).trans
    (characterBlock_mul (fun i => (hd i).2) _ _ fun x _ => (P.sh _ _).symm.trans (((P.t2 _).trans (by rw [Equiv.apply_symm_apply]; rfl)).symm))⟩, rfl⟩
  have m2 : ∀ u, p ^ N * c.cov.y j (.X (Sum.inr u)) ∈ Jn.map (.fst _ _) := fun u => ⟨(_, fun _ => ω u + Nat.cast (p ^ N * q j u)), ⟨P.X1 J q u, P.X2 hd L _ u⟩, rfl⟩
  have m3 : M • γ ∈ Jn.map (.fst _ _) := by
    generalize Jn.map (.fst _ _) = S at m1 m2
    rw [hM, nsmul_eq_mul, Nat.cast_pow, k, c.gen_eq, ← Nat.sub_add_cancel (Nat.mul_le_mul_left N (Finset.sum_le_sum fun u _ => ((y (Sum.inr u)).2.le.trans (l u)))), pow_add, pow_mul, ← Finset.prod_pow_eq_pow_sum,
      mul_assoc, ← mul_assoc (∏ u, _), mul_left_comm (∏ u, _), ← Finset.prod_mul_distrib]
    exact mul_mem (pow_mem (natCast_mem _ _) _) (mul_mem (mul_mem (m1 _) (prod_mem fun u _ => mul_pow _ (c.cov.y j _) _ ▸ pow_mem (m2 u) _)) (prod_mem fun _ _ => pow_mem (m1 _) _))
  obtain ⟨⟨_, F⟩, f, rfl : _ = _⟩ := m3
  rw [← map_nsmul, ← map_nsmul]
  exact ⟨F, f⟩
omit O₃ J hd L P in
theorem fin_eq {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [Fintype J] {m} {F H H' : G → LevelShiftRelatedSubring π j o₁ m d} {M : ℕ} {E : Matrix (G × ExponentBox₅ o₁) I ℂ_[p]} {ψ : Matrix I I ℂ_[p]} {w : Matrix I Unit ℂ_[p]}
    {T T' : Matrix (G × ExponentBox₅ o₁) J (π.o.O j)} {U : Matrix J (G × ExponentBox₅ o₁) (π.o.O j)} (iE : π.o.PadicMatrixCondition j E) (i₁ : π.o.PadicMatrixCondition j w) (i₂ : π.o.PadicMatrixCondition j (mU ψ w)) (f : mM E (M • ψ) = mM (dg o₁ (g2 ∘ F)) E)
    (a : T' = dg o₁ (g3 ∘ (H * F)) * T) (inv : T * U = dg o₁ (g3 ∘ H) * dg o₁ (g3 ∘ H')) :
    T' * (U * E.map (π.o.rd j) * w.map (π.o.rd j) : Matrix J Unit _) = H3 o₁ (M : π.o.O j) (g3 ∘ H) (g3 ∘ H') * E.map (π.o.rd j) * (mU ψ w).map (π.o.rd j) := by
  have Q := diagonal_integral_and_reduction (fun _ : G => (M : LevelShiftRelatedSubring π j o₁ m d))
  rw [cn, cn] at Q
  have f3 := (Q.1.mul (iE.mul i₂).1).2
  rw [Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.mul_smul, show E * _ = _ from f, Matrix.mul_assoc, ((diagonal_integral_and_reduction F).1.mul (iE.mul i₁).1).2, Matrix.mul_assoc,
    (iE.mul i₁).2, (iE.mul i₂).2, Q.2, (diagonal_integral_and_reduction F).2, Matrix.smul_mul, Matrix.one_mul] at f3
  rw [a, H3, Nat.cast_smul_eq_nsmul, Matrix.mul_assoc (M • _), Matrix.smul_mul, ← Matrix.mul_smul, ← f3, ← Matrix.mul_assoc _ (dg _ (g3 ∘ F)),
    show dg o₁ (g3 ∘ H) * (dg o₁ (g3 ∘ H) * dg o₁ (g3 ∘ H')) * dg o₁ (g3 ∘ F) = dg o₁ (g3 ∘ (H * F)) * (dg o₁ (g3 ∘ H) * dg o₁ (g3 ∘ H')) by simp only [← cm]; rw [mul_right_comm H F], ← inv]
  simp only [Matrix.mul_assoc]
omit hd J L in
theorem Tau.D1 {θ : Matrix (N₀ j r) (N₀ j r) K} {D : c.Gx.ι j → ℤ} (k : Sh z.z r.o 1 * θ.map (algebraMap K ℂ) = (diagonal fun y : N₀ j r => (D y.1 : ℂ)) * Sh z.z r.o 1) :
    vi _ ((SheetTaylorPairMatrix τ).map g1) * θ.map π.io = dg _ (g1 ∘ fun σ => (D σ : LevelShiftRelatedSubring π j o₁ (r.o.e j) d)) * vi _ ((SheetTaylorPairMatrix τ).map g1) := by
  replace k := congrArg (Matrix.map · io) k
  rw [cz, ← P.S1, show θ.map π.io = (θ.map (algebraMap K ℂ)).map io from Matrix.ext fun _ _ => O₃ _]
  simpa only [Matrix.map_mul, diagonal_map (map_zero io), map_intCast] using k
omit O₃ hd J L in
theorem Tau.rk {u : c.Gx.ι j → LevelShiftRelatedSubring π j o₁ (r.o.e j) d} (v : ∀ σ, ‖constantCoeff (g2 (u σ))‖ = 1) :
    card (c.Gx.ι j × ExponentBox₅ o₁) * (1 - (c.C₀ * c.ν j ^ 2 : ℕ) / π.r j : ℝ) ≤ π.w.S.rk (dg o₁ (g3 ∘ SheetTaylorPair τ (c.fr j).h) * dg o₁ (g3 ∘ u)) := by
  rw [← cm]
  refine le_rank_diagonal (F := g2 ∘ (SheetTaylorPair τ _ * u)) (fun σ => ((SheetTaylorPair τ _ * u) σ).2) fun σ => ?_
  rw [Function.comp, Pi.mul_apply, map_mul, map_mul, norm_mul, v σ, mul_one, SheetTaylorPair, P.t2, (c.X j).tay_const]
  exact ⟨(P.G.tame.1 _).1, mul_ne_zero (P.G.tame.1 _).2 (norm_ne_zero_iff.1 ((v σ).trans_ne one_ne_zero))⟩
theorem Tau.lv : ∃ T U H H' A₀, IntertwinerLevel j (N * ∑ u, r.a.e j u) o₁ r Λ t T U H H' A₀ := by
  obtain ⟨C, u, a, v⟩ := P.exC
  obtain ⟨U, hU⟩ := exists_rightInverse_shiftMatrix (fun i => (hd i).1) (π.o.rd j ∘ d)
  have inv := inv_eq g3 a hU
  have A₀ := P.J1 O₃ J (fun j u => ⟨0, r.a.pos j u⟩) (c.fr j).h
  generalize (r.φ _).ψ j _ = B at A₀
  refine ⟨_, _, _, _, B, ⟨inv, P.rk fun σ => (v σ).2⟩, fun θ D k => ?_, fun q e x y γ l k => ?_⟩
  · have := keyO P.hk a v P.uB (two A₀ (P.D1 O₃ k)).1
    rw [cm, cz, Matrix.mul_assoc (dg _ _)] at this
    exact this
  · obtain ⟨F, f1, f2⟩ := P.gen O₃ hd J L q x y l k rfl
    rw [mul_smul_comm, ← smul_mul_assoc, ← Nat.cast_pow p (N * _), ← Nat.cast_pow p (N * _), Nat.cast_smul_eq_nsmul]
    have := keyO P.hk a v P.uB (two f1 A₀).2
    have Er := integral_and_reduction_eq_self (π := π) (j := j) (o₁ := o₁) (o := Λ.o.e j) (a' := Λ.a.e j) (fun x => (c.eG j).symm (t j * Λ.sh j x)) (q j)
    exact ⟨this.1, fun w i₁ i₂ => by rw [LevelGridBlockMatrix, ← Er.2]; exact fin_eq Er.1 i₁ i₂ f2 this.2 inv⟩
end Dd

end TranscendenceDegreeOne.E
