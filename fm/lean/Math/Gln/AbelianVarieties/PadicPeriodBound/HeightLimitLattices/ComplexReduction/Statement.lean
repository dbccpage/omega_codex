import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Defs

open Filter Topology Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype

structure TauLaws {A : Arith} (dg : Degree A) : Prop where
  int : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Word S →
    tauQ (intCastMatrix₂ ℚ t) S = A.tau t S ∧ 0 ≤ A.tau t S
  smul : ∀ {ι κ} [Fintype ι] [Fintype κ] (q : ℚ) (g : Matrix κ ι ℚ) (S : A.M.Sub ι), A.Word S → q ≠ 0 →
    tauQ (q • g) S = tauQ g S + lg (S.map g : A.M.Sub κ) * Real.log |(q : ℝ)|
  mul : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) (S : A.M.Sub ι),
    A.Word S → tauQ (s * t) S + tauQ t (kerQ (s * t) S) = tauQ s (S.map t : A.M.Sub κ) + tauQ t S
  mul_inj : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) (S : A.M.Sub ι),
    A.Word S → kerQ s (S.map t : A.M.Sub κ) = ⊥ → tauQ (s * t) S = tauQ s (S.map t : A.M.Sub κ) + tauQ t S
  congr : ∀ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℚ) (S : A.M.Sub ι), A.Word S →
    (S.map (t - t') : A.M.Sub κ) = ⊥ → tauQ t S = tauQ t' S
  zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : A.M.Sub ι), A.Word S →
    (S.map t : A.M.Sub κ) = ⊥ → tauQ t S = 0
  split : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq ι] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (S : A.M.Sub ι),
    A.Word S → s * t = 1 → tauQ (intCastMatrix₂ ℚ t) S = 0
  osum : ∀ {ι κ ι' κ'} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι'), A.Word S → A.Word S' →
    tauQ (fromBlocks t 0 0 t') (S.oplus S' : A.M.Sub (ι ⊕ ι')) = tauQ t S + tauQ t' S'
  act : ∀ {ι κ} [Fintype ι] [Fintype κ] g (t : Matrix κ ι ℚ) (S : A.M.Sub ι),
    tauQ t ((A.act.hom g).app ι S : A.M.Sub ι) = tauQ t S
  deg_bot : ∀ ι [Fintype ι], dg.deg (⊥ : A.M.Sub ι) = 0
  deg_pi : ∀ {ι J} [Fintype ι] [Fintype J] (S : J → A.M.Sub ι), (∀ j, A.Word (S j)) →
    dg.deg (PP.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, dg.deg (S j)
  deg_dsum : ∀ {ι} [Fintype ι] (U : ι → A.M.Sub Unit), (∀ j, A.Word (U j)) → dg.deg (HarderNarasimhan.directSumSub U) = ∑ j, dg.deg (U j)
  deg_step : ∀ U ∈ A.steps, -Real.log 2 ≤ dg.deg U

structure HtLaws₀ {A : Arith} (dg : Degree A) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  le_Ht : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℚ) (S : A.M.Sub ι) (Q : Form ι), A.Word S → Q.PosDef →
    Function.Injective u.mulVec → (∀ x, euc κ (re u *ᵥ x) ≤ Q x) →
    tauQ u S - dg.deg (S.map u : A.M.Sub κ) ≤ HeightForForm dg S Q + C * mu (card ι + card κ)
  Ht_le : ∀ {ι} [Fintype ι] (g : Matrix ι ι ℚ) (S : A.M.Sub ι) (Q : Form ι), A.Word S → Q.PosDef →
    (∀ x, Q x ≤ 4 * euc ι (re g *ᵥ x)) → HeightForForm dg S Q ≤ tauQ g S - dg.deg (S.map g : A.M.Sub ι) + C * mu (card ι)
  mono : ∀ {ι} [Fintype ι] (S : A.M.Sub ι) (Q Q' : Form ι) (h : ℝ), A.Word S → Q.PosDef → Q'.PosDef →
    (∀ x, Q x ≤ Real.exp (2 * h) * Q' x) → HeightForForm dg S Q ≤ HeightForForm dg S Q' + h * lg S
  scale : ∀ {ι} [Fintype ι] (S : A.M.Sub ι) (Q : Form ι) (h : ℝ), A.Word S → Q.PosDef →
    HeightForForm dg S (Real.exp (2 * h) • Q) = HeightForForm dg S Q + h * lg S
  change : ∀ {ι} [Fintype ι] (u : Matrix ι ι ℚ) (S : A.M.Sub ι) (Q : Form ι), A.Word S → Q.PosDef →
    Function.Injective u.mulVec → HeightForForm dg S (pull (re u) Q) = HeightForForm dg (S.map u : A.M.Sub ι) Q + tauQ u S
  osum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (Q : Form ι) (Q' : Form κ),
    A.Word S → A.Word S' → Q.PosDef → Q'.PosDef →
    |HeightForForm dg (S.oplus S' : A.M.Sub (ι ⊕ κ)) (orthogonalSumForm Q Q') - HeightForForm dg S Q - HeightForForm dg S' Q'| ≤ C * mu (card ι + card κ)
  bot : ∀ {ι} [Fintype ι] (Q : Form ι), Q.PosDef → HeightForForm dg (⊥ : A.M.Sub ι) Q = 0
  plain : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.Word S →
    -dg.deg S ≤ HeightForForm dg S (euc ι) ∧ HeightForForm dg S (euc ι) ≤ -dg.deg S + C * mu (card ι)
  act : ∀ {ι} [Fintype ι] g (S : A.M.Sub ι) (Q : Form ι), A.Word S →
    HeightForForm dg ((A.act.hom g).app ι S : A.M.Sub ι) Q = HeightForForm dg S Q

structure HtLaws {A : Arith} (dg : Degree A) (C : ℝ) : Prop extends HtLaws₀ dg C where
  gate : ∀ {ι κ} [Fintype ι] [Fintype κ] (θ : Matrix κ ι ℚ) (S : A.M.Sub ι) (Q : Form ι) (Q' : Form κ) (h : ℝ),
    A.Word S → Q.PosDef → Q'.PosDef → (∀ x, Q' (re θ *ᵥ x) ≤ Real.exp (2 * h) * Q x) →
    HeightForForm dg (S.map θ : A.M.Sub κ) Q' + HeightForForm dg (kerQ θ S) Q + tauQ θ S ≤
      HeightForForm dg S Q + h * lg (S.map θ : A.M.Sub κ) + C * mu (card ι + card κ)
  inj : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℚ) (S : A.M.Sub ι) (Q : Form κ), A.Word S → Q.PosDef →
    Function.Injective u.mulVec →
    |HeightForForm dg S (pull (re u) Q) - HeightForForm dg (S.map u : A.M.Sub κ) Q - tauQ u S| ≤ C * mu (card ι + card κ)
  submod : ∀ {ι} [Fintype ι] (S : A.M.Sub ι) (Q q q' : Form ι), A.Word S → Q.PosDef → (∀ x, 0 ≤ q x) →
    (∀ x, 0 ≤ q' x) → HeightForForm dg S (Q + q + q') + HeightForForm dg S Q ≤ HeightForForm dg S (Q + q) + HeightForForm dg S (Q + q') + C * mu (card ι)
  sup_inf : ∀ {ι} [Fintype ι] (S S' : A.M.Sub ι) (Q : Form ι), A.Word S → A.Word S' → Q.PosDef →
    HeightForForm dg (S ⊔ S') Q + HeightForForm dg (S ⊓ S') Q ≤ HeightForForm dg S Q + HeightForForm dg S' Q + C * mu (card ι)

open Scale Classical in
structure LimLaws {A : Arith} (dg : Degree A) (s : Scale) : Prop where
  mass : ∀ {k : s.Amb} (Λ : Lim dg k), Tendsto (fun j => (card (k.k j) : ℝ) / s.w j) s.U (𝓝 (mass Λ.W))
  cls_congr : ∀ {k : s.Amb} (Λ : Lim dg k) X Y, Adm X → (∀ᶠ j in (s.U : Filter ℕ), X j = Y j) → Λ.cls X = Λ.cls Y
  map_cls : ∀ {k k' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') t X, Tame t → Adm X →
    Λ.map Λ' t (Λ.cls X) = Λ'.cls fun j => (X j).map (t j)
  comap_cls : ∀ {k k' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') t Y, Tame t → Adm Y →
    Λ.comap Λ' t (Λ'.cls Y) = Λ.cls fun j => (Y j).comap (s.r j) (t j)
  gc : ∀ {k k' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') t, Tame t → GaloisConnection (Λ.map Λ' t) (Λ.comap Λ' t)
  rank : ∀ {k k' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') t x y, Tame t →
    val (Λ.map Λ' t x ⊔ y) + val (x ⊓ Λ.comap Λ' t y) = val x + val y
  map_one : ∀ {k : s.Amb} (Λ : Lim dg k) x, Λ.map Λ (fun _ => 1) x = x
  map_mul : ∀ {k k' k'' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') (Λ'' : Lim dg k'') t t' x, Tame t → Tame t' →
    Λ.map Λ'' (fun j => t' j * t j) x = Λ'.map Λ'' t' (Λ.map Λ' t x)
  map_add : ∀ {k k' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') t t' x, Tame t → Tame t' →
    Λ.map Λ' (fun j => t j + t' j) x ≤ Λ.map Λ' t x ⊔ Λ.map Λ' t' x
  map_smul : ∀ {k k' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') t (z : ℕ → ℝ) (C : ℝ) x, Tame t →
    (∀ᶠ j in (s.U : Filter ℕ), |z j| ≤ Real.exp (C * s.et j)) → Λ.map Λ' (fun j => z j • t j) x ≤ Λ.map Λ' t x
  map_zero : ∀ {k k' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') x, Λ.map Λ' (fun _ => 0) x = ⊥
  map_close : ∀ {k k' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') t t' x, Tame t → Close t t' →
    Λ.map Λ' t x = Λ.map Λ' t' x
  iso : ∀ {k k' : s.Amb} (Λ : Lim dg k) (Λ' : Lim dg k') (t : AmbientOperator k' k) (t' : AmbientOperator k k'), Tame t → Tame t' →
    Close (fun j => t' j * t j) (fun _ => 1) → Close (fun j => t j * t' j) (fun _ => 1) →
    ∃ e : Λ.W ≃o Λ'.W, (∀ x, e x = Λ.map Λ' t x) ∧ (∀ y, e.symm y = Λ'.map Λ t' y) ∧ ∀ x, val (e x) = val x
  ren : ∀ {k : s.Amb} (Λ : Lim dg k) (g : ℕ → GG Name), ∃ e : Λ.W ≃o Λ.W, (∀ x, e x = Λ.relabelLimit g x) ∧
    (∀ x, val (e x) = val x) ∧ ∀ X, Adm X → e (Λ.cls X) = Λ.cls fun j => (X j).ren (g j)
  off : ∀ {k : s.Amb} (Λ : Lim dg k) (X Y : Seq A k) (ρ : ℕ → Type) [∀ j, Fintype (ρ j)]
    (b : ∀ j, Matrix (ρ j) (X j).ι ℝ) (C c : ℝ), Adm X → Adm Y → 0 ≤ C →
    (∀ᶠ j in (s.U : Filter ℕ), Obj.MorOn (s.r j) (C * s.et j) (X j) (Y j) (b j)) →
    (∀ c' > c, ∀ᶠ j in (s.U : Filter ℕ), (card (ρ j) : ℝ) ≤ c' * s.w j) → ValLat.rel (Λ.cls X) (Λ.cls Y) ≤ c
  defect : ∀ {k : s.Amb} (Λ : Lim dg k) (X Y : Seq A k) (φ : ∀ j, Matrix (Y j).ι (X j).ι ℚ) (C c : ℝ),
    Adm X → Adm Y → 0 ≤ C → (∀ᶠ j in (s.U : Filter ℕ), (X j).S.map (φ j) = (Y j).S ∧
      ∀ x, Obj.Near (s.r j) (C * s.et j) (X j) (Y j) (φ j) x) →
    (∀ c' > c, ∀ᶠ j in (s.U : Filter ℕ), HeightForForm dg (X j).S (X j).Q - HeightForForm dg (Y j).S (Y j).Q -
      HeightForForm dg (kerQ (φ j) (X j).S) (X j).Q - tauQ (φ j) (X j).S ≤ c' * (s.r j * s.w j)) →
    val (Λ.cls Y) ≤ val (Λ.cls X) + c
  red : ∀ {k : s.Amb} (Λ : Lim dg k) (X : Seq A k) (L : ℕ → Type) [∀ j, RkLat (L j)] (N : Type) [RkLat N]
    (U : RkLat.IsUltra s.U L N) (e : ∀ j, LatticeHom (L j) (A.M.Sub (X j).ι)) (D : ∀ j, Sublattice (L j))
    (ε : ℕ → ℝ), Adm X → s.NormalizedTendsto ε 0 →
    (∀ᶠ j in (s.U : Filter ℕ), ValLat.cl (D j : Set (L j)) = Set.univ ∧ ∀ x ∈ D j, A.Word (e j x) ∧
      |((X j).on (e j x)).len dg (s.r j) - s.r j * s.w j * val x| ≤ ε j) →
    ∃ red : N →o Λ.W, (∀ x, val (red x) = val x) ∧
      (∀ x : ∀ j, L j, (∀ᶠ j in (s.U : Filter ℕ), x j ∈ D j) → red (U.cls x) = Λ.cls fun j => (X j).on (e j (x j))) ∧
      ∀ x y : ∀ j, L j, (∀ᶠ j in (s.U : Filter ℕ), x j ∈ D j ∧ y j ∈ D j) →
        (∀ c > 0, ∀ᶠ j in (s.U : Filter ℕ), HeightForForm dg (e j (x j)) (X j).Q + HeightForForm dg (e j (y j)) (X j).Q -
          HeightForForm dg (e j (x j ⊔ y j)) (X j).Q - HeightForForm dg (e j (x j ⊓ y j)) (X j).Q ≤ c * (s.r j * s.w j)) →
        red (U.cls x ⊔ U.cls y) = red (U.cls x) ⊔ red (U.cls y) ∧
        red (U.cls x ⊓ U.cls y) = red (U.cls x) ⊓ red (U.cls y)

open NumberField Classical in
structure ChartLaws (L : Type) [Field L] [NumberField L] : Prop where
  pos : ∀ G [Fintype G], (EmbeddingNormSqForm L G).PosDef
  le : ∀ G [Fintype G] {P} [Fintype P] (σ : P → L →+* ℂ), Places σ → ∀ x, 2 * euc _ (embM σ G *ᵥ x) ≤ EmbeddingNormSqForm L G x
  rat_one : ∀ G [Fintype G], ratM (1 : Matrix G G L) = 1
  rat_mul : ∀ {G G' G''} [Fintype G] [Fintype G'] [Fintype G''] (θ' : Matrix G'' G' L) (θ : Matrix G' G L),
    ratM (θ' * θ) = ratM θ' * ratM θ
  rat_add : ∀ {G G'} (θ θ' : Matrix G' G L), ratM (θ + θ') = ratM θ + ratM θ'
  rat_int : ∀ {G G'} (θ : Matrix G' G (𝓞 L)), ∃ t : Matrix _ _ ℤ, ratM (θ.map fun z => (z : L)) = intCastMatrix₂ ℚ t
  real_one : ∀ G P, realMatrixOfComplexFamily (fun _ : P => (1 : Matrix G G ℂ)) = 1
  real_mul : ∀ {G G' G'' P} [Fintype G] [Fintype G'] [Fintype G''] [Fintype P] (t' : P → Matrix G'' G' ℂ)
    (t : P → Matrix G' G ℂ), realMatrixOfComplexFamily (fun p => t' p * t p) = realMatrixOfComplexFamily t' * realMatrixOfComplexFamily t
  real_sub : ∀ {G G' P} (t t' : P → Matrix G' G ℂ), realMatrixOfComplexFamily (fun p => t p - t' p) = realMatrixOfComplexFamily t - realMatrixOfComplexFamily t'
  real_bd : ∀ {G G' P} [Fintype G] [Fintype G'] [Fintype P] (t : P → Matrix G' G ℂ) (h : ℝ),
    (∀ p v, ∑ g, ‖(t p *ᵥ v) g‖ ^ 2 ≤ Real.exp (2 * h) * ∑ g, ‖v g‖ ^ 2) → Bd h (realMatrixOfComplexFamily t)
  emb_rat : ∀ {G G' P} [Fintype G] [Fintype G'] [Fintype P] (σ : P → L →+* ℂ) (θ : Matrix G' G L),
    embM σ G' * re (ratM θ) = realMatrixOfComplexFamily (fun p => θ.map (σ p)) * embM σ G
  approx : ∀ {P} [Fintype P] (σ : P → L →+* ℂ), Places σ → ∀ (z : P → ℂ) (c ε : ℝ), 0 < ε → ∃ α : L,
    (∀ p, ‖σ p α - z p‖ < ε) ∧ ∀ τ : L →+* ℂ, (∀ p, InfinitePlace.mk τ ≠ InfinitePlace.mk (σ p)) → ‖τ α - c‖ < ε

open NumberField Classical in
structure FieldLaws {A : Arith} (dg : Degree A) (C : ℝ) (L : Type) [Field L] [NumberField L] : Prop where
  index : ∀ G [Fintype G] (S : A.M.Sub (G × B L)) (α : L), A.Word S → Stable S → α ≠ 0 →
    tauQ (ratM (diagonal fun _ : G => α)) S = lg S * Real.log |(Algebra.norm ℚ α : ℝ)| / card (B L)
  even : ∀ G [Fintype G] {P} [Fintype P] (σ : P → L →+* ℂ) (S : A.M.Sub (G × B L)) (r : ℝ), Places σ → 0 ≤ r →
    A.Word S → Stable S → |(redL σ S).len dg r - r * (2 * card P / card (B L)) * lg S| ≤ C * mu (card (G × B L))
  even_plain : ∀ κ [Fintype κ] (S : A.M.Sub κ) (r : ℝ), 0 ≤ r → A.Word S →
    |(Obj.plain S).len dg r - r * lg S| ≤ C * mu (card κ)
  lower : ∀ G [Fintype G] (S : A.M.Sub (G × B L)) (η : ℝ), Small L η → A.Word S →
    -(C * er η (card (G × B L))) ≤ HeightForForm dg S (EmbeddingNormSqForm L G)
  upper : ∀ G [Fintype G] (S : A.M.Sub G) (η : ℝ), Small L η → A.Word S →
    HeightForForm dg (ext L S) (EmbeddingNormSqForm L G) ≤ -(card (B L) * dg.deg S) + C * er η (card (G × B L))
  ext_stable : ∀ G [Fintype G] (S : A.M.Sub G), Stable (ext L S)
  ext_map : ∀ {G G'} [Fintype G] [Fintype G'] (u : Matrix G' G ℚ) (S : A.M.Sub G),
    (ext L S).map (ratM (u.map fun q => (q : L))) = ext L (S.map u : A.M.Sub G')
  stable_map : ∀ {G G'} [Fintype G] [Fintype G'] (θ : Matrix G' G L) (S : A.M.Sub (G × B L)) (S' : A.M.Sub (G' × B L)),
    (Stable S → Stable (A := A) (S.map (ratM θ))) ∧ (Stable S' → Stable (A := A) (S'.comap (ratM θ)))
  ext_fam : ∀ G [Fintype G] {P} [Fintype P] (σ : P → L →+* ℂ) (S : A.M.Sub G) (r : ℝ), Places σ →
    Obj.Mor r 1 (redL σ (ext L S)) (Obj.plain (fam fun _ => S))
  off : ∀ {G G' P ρ} [Fintype G] [Fintype G'] [Fintype P] [Fintype ρ] (σ : P → L →+* ℂ) (θ : Matrix G' G L)
    (S : A.M.Sub (G × B L)) (S' : A.M.Sub (G' × B L)) (t : Matrix (G' × (P × Bool)) (G × (P × Bool)) ℝ)
    (b : Matrix ρ (G × (P × Bool)) ℝ) (r h : ℝ), Places σ → 0 ≤ r → 0 ≤ h → Stable S' → S.map (ratM θ) ≤ S' →
    (∀ v, b *ᵥ v = 0 → euc _ ((t - realMatrixOfComplexFamily fun p => θ.map (σ p)) *ᵥ v) ≤ Real.exp (2 * (h - r)) * euc _ v) →
    Obj.MorOn r (h + 2) ((redL σ S).map t) (redL σ S') (b * embM σ G)
  off_fam : ∀ {G G' P ρ N : Type} [Fintype G] [Fintype G'] [Fintype P] [Fintype ρ] [Fintype N]
    (u : P → N → Matrix G' G ℚ) (c : P → N → ℂ) (S : P → A.M.Sub G) (S' : P → A.M.Sub G')
    (t : Matrix (G' × (P × Bool)) (G × (P × Bool)) ℝ) (b : Matrix ρ (G × (P × Bool)) ℝ) (r h : ℝ), 0 ≤ r → 0 ≤ h →
    (∀ p n, (S p).map (u p n) ≤ S' p) →
    (∀ v, b *ᵥ v = 0 → euc _ ((t - realMatrixOfComplexFamily fun p => ∑ n, c p n • (u p n).map fun q => (q : ℂ)) *ᵥ v) ≤
      Real.exp (2 * (h - r)) * euc _ v) →
    Obj.MorOn r (h + 2) ((Obj.plain (fam S)).map t) (Obj.plain (fam S')) b
  lat : ∀ G [Fintype G] (c : ℝ), 0 < c → ∃ (T : Type) (_ : RkLat T) (e : BoundedLatticeHom T (A.M.Sub (G × B L))),
    (∀ x, val x = c * lg (e x)) ∧ Set.range e = {S | Stable S} ∧ ValLat.cl {x | A.Word (e x)} = Set.univ

def FamLat : Prop := ∀ (L : Type) [RkLat L] (P : Type) [Fintype P] (c : ℝ), 0 < c →
  ∃ (T : Type) (_ : RkLat T) (e : T ≃o (P → L)) (f : (P → Fil L) ≃ Fil T),
    (∀ x, val x = c * ∑ p, val (e x p)) ∧ (∀ y a p, e ((f y).step a) p = (y p).step a) ∧
    (∀ y z, dist (f y) (f z) ^ 2 = c * ∑ p, dist (y p) (z p) ^ 2) ∧
    (∀ y z, f (fun p => HCone.box (y p) (z p)) = HCone.box (f y) (f z)) ∧
    ∀ D : Set L, ValLat.cl D = Set.univ → ValLat.cl {x | ∀ p, e x p ∈ D} = Set.univ

def MapBox : Prop := ∀ (N : Type) [RkLat N] (W : Type 1) [RkLat W] (f : N →o W) (hv : ∀ a, val (f a) = val a)
  (ht : f ⊤ = ⊤) (x y : Fil N), (∀ a b, f (x.step a ⊓ y.step b) = f (x.step a) ⊓ f (y.step b)) →
  dist (Fil.mapVal f hv ht x) (Fil.mapVal f hv ht y) = dist x y ∧
  Fil.mapVal f hv ht (HCone.box x y) = HCone.box (Fil.mapVal f hv ht x) (Fil.mapVal f hv ht y)

def Head : Prop := FamLat ∧ MapBox ∧ (∀ (L : Type) [Field L] [NumberField L], ChartLaws L) ∧
  ∀ (A : Arith) (dg : Degree A), TauLaws dg ∧
    (∃ C, HtLaws dg C ∧ ∀ (L : Type) [Field L] [NumberField L], FieldLaws dg C L) ∧
    ∀ s : Scale, (∀ k : s.Amb, Nonempty (Lim dg k)) ∧ LimLaws dg s

end HeightLimitLattices
