import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.CoverCarriers

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open MumfordTateTateForms.AS (Ser Aux CentreVariables cv hd)
open PeriodBoundJetGap (Fld)
local notation "ℤi" => GaussianInt
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
open MumfordTateTateForms.AW (VI)
namespace Cx
variable (c : Cx A T x)
abbrev Tau (M : ExponentialSizeIndexSets c.b) := ∀ j (R : Type) [CommRing R], BlockAffineMaps n (c.J j) R → Matrix (M.ι j) (M.ι j) R
variable {c}
def tq (v : Win c.F) : c.Tau (CoverAuxiliaryType v) := fun j _ _ h => affM v j fun _ => h
section
variable {M : ExponentialSizeIndexSets c.b} (τ : c.Tau M) (a : MonomialBoxLevel c.b c.V)
abbrev Tau.Y (j : ℕ) (Y : Matrix (Fin n) (Fin n) ℂ) := τ j ℂ (frm 1 Y)
def both (h : ∀ j, BlockAffineMaps n (c.J j) ℤ) (y : c.K.X M a) : c.K.X M a :=
  c.K.kk a (c.un' fun j => Aff.map (Int.castRingHom _) (h j)) (c.K.tm a (fun j => τ j _ (Aff.map (Int.castRingHom _) (h j))) y)
def Inv (w : c.K.S.X M) : Prop := ∀ γ, JoinedInLine x (γ • x) → both τ a (fun _ => frm 1 (Δ.ρ γ).1) (c.K.cn a w) = c.K.cn a w
def letterRowTranslation (i r : ℕ) (ξ : Fin 4 × ℕ) (u : Fin n → ℤ) (y : c.K.X M a) : c.K.X M a :=
  c.K.kk a (c.un' fun _ => trc i ξ (u ·)) (c.K.tm a (fun j => τ j _ (trc r ξ (u ·))) y)
def letterRowOperator (i r : ℕ) (ξ : Fin 4 × ℕ) (y : c.K.X M a) : c.K.X M a := c.K.seed a i ξ (c.K.tm a (fun j => τ j _ (trc r ξ fun p => c.K.ser j (Δ.f p))) y)
def Con (w : c.K.S.X M) : Prop := (∀ g : ∀ j, c.G j, c.K.kk a (fun j => c.fl j (g j)) (c.K.cn a w) = c.K.cn a w) ∧
  ∀ Y : ∀ j, GL (Fin n) (c.F.L j), c.K.S.op (fun j => τ j _ (frm 1 (Y j).1)) w = w
structure IsCarrierFor (K₀ : Set (c.K.S.X M)) : Prop where
  tame : ∀ S : Sight c.b c.F, Tendsto (fun j => a.n j / S.et j) c.UU (𝓝 0) →
    Sight.Tame (S := S) (fun j _ => c.rd a c.fl τ.Y j) ∧ Sight.Bd (S := S) fun j _ => c.rd a c.fl τ.Y j
  iso : ∀ w ∈ K₀, ∀ w' ∈ K₀, ∀ y y' (s : ℝ≥0), c.Car a τ.Y w y → c.Car a τ.Y w' y' → dist y y' = dist w w' ∧ nrm y = nrm w ∧
    c.Car a τ.Y (w ⊞₂ w') (y ⊞₂ y') ∧ c.Car a τ.Y (s • w) (s • y)
  closed : IsClosed {w ∈ K₀ | ∃ y, c.Car a τ.Y w y}
  con : ∀ w ∈ K₀, Con τ a w → c.Car a τ.Y w (c.K.cn a w)
  kk : ∀ w ∈ K₀, ∀ y (h : ∀ j, c.FirstLevelIndexType j), (∀ᶠ j in c.UU, Cen (h j).1) → c.Car a τ.Y w y → c.Car a τ.Y (c.K.S.ren (fun j => c.π j (h j)⁻¹) w) (c.K.kk a h y)
  tm : ∀ w ∈ K₀, ∀ y (h : ∀ j, BlockAffineMaps n (c.J j) ℤ), (∀ᶠ j in c.UU, Cen (h j) ∧ (h j).a.det ≠ 0 ∧ ∀ e e', |(h j).a e e'| ≤ c.Q j ^ (4 * k + 2)) → c.Car a τ.Y w y →
    c.Car a τ.Y (c.K.S.op (fun j => τ j _ (Aff.map (Int.castRingHom _) (h j))) w) (c.K.tm a (fun j => τ j _ (Aff.map (Int.castRingHom _) (h j))) y)
  ren : ∀ w y (g : ℕ → Ren), (∀ j h, Commute (c.π j h) (g j)) → c.Car a τ.Y w y → c.Car a τ.Y (c.K.S.ren g w) (c.K.S.ren g y)
  ex : ∀ w y, c.Car a (fun _ _ => 1) w y → ∀ w' ∈ K₀, c.K.cn a w' = c.K.ex a M (c.K.cn a w) → c.Car a τ.Y w' (c.K.ex a M y)
  up : ∀ w ∈ K₀, ∀ y a' (C : ℕ), Inv τ a w → c.Car a τ.Y w y → Fit a a' → Wide a' → (∀ᶠ j in c.UU, a'.s j none ≤ C * a.s j none) → c.Car a' τ.Y w (up _ a a' y)
  st : ∀ w ∈ K₀, ∀ y (Γ : ∀ j, Subgroup (c.FirstLevelIndexType j)), Inv τ a w → c.Car a τ.Y w y → (∀ j g, c.fl j g ∈ Subgroup.normalizer (Γ j)) →
    (∀ h : ∀ j, Γ j, c.K.kk a (fun j => h j) (c.K.cn a w) = c.K.cn a w) → c.K.St a (fun j h => h ∈ Γ j) y
  seed : ∀ i r ξ, Iso (letterRowOperator τ a i r ξ) ∧ Set.MapsTo (letterRowOperator τ a i r ξ) (c.HeightIndexedElementSet (a.s · none) _) (c.HeightIndexedElementSet (a.s · none) _) ∧
    ∀ w ∈ K₀, ∀ y, Inv τ a w → c.Car a τ.Y w y → (∀ u, letterRowTranslation τ a i r ξ u (c.K.cn a w) = c.K.cn a w) → letterRowOperator τ a i r ξ y = y
  des : ∀ i r (Ξ : Set (Fin 4 × ℕ)), ∀ P ∈ K₀, ∀ y, Con τ a P → c.K.St a (fun _ h => h = 1) y → (∀ ξ ∈ Ξ, letterRowOperator τ a i r ξ y = y) →
    ip y (c.K.cn a P) ≤ nrm y * nrm (prj {g | ∃ ξ ∈ Ξ, ∃ u, g = letterRowTranslation τ a i r ξ u} (c.K.cn a P))
  word : ∀ i r (Ξ : Set (Fin 4 × ℕ)) (μ : c.Mov a), ∀ P ∈ K₀, ∀ w ∈ K₀, Con τ a P → Inv τ a w →
    prj {g | ∃ ξ ∈ Ξ, ∃ u, g = letterRowTranslation τ a i r ξ u} (c.K.cn a P) = c.K.cn a w →
    ∃ y ∈ Hull ({g | ∃ ξ ∈ Ξ, g = letterRowOperator τ a i r ξ} ∪ Set.range (μ.g · c.K M)) (c.K.cn a P), c.Car a τ.Y w y
end
def Vw (v : Win c.F) (r : ℕ) (f : ℕ → Fin n → NameSampleSpace → ℤ) : c.K.S.X (CoverAuxiliaryType v) := run v 0 (2 * k) (c.row r) f
def wm (v : Win c.F) (s : Fin 4) (i r : ℕ) : c.K.S.X (CoverAuxiliaryType v) := c.K.cell₃ _ (c.μ s) 1 some i ⊞₂ Vw v r (c.neg i)
def Good (v : Win c.F) (a : MonomialBoxLevel c.b c.V) : Prop := Wide a ∧ ∀ᶠ j in c.UU, c.wt (pw v 1) j * c.D₁ j ≤ a.s j none
variable (c)
structure CarrierLaws : Prop where
  one : ∀ a, Wide a → IsCarrierFor (M := one c.b) (fun _ _ _ _ => 1) a (c.HeightIndexedElementSet 0 _)
  reg : ∀ v a, c.IsContextWindow v → Good v a → IsCarrierFor (tq v) a (c.HeightIndexedElementSet (fun j => c.wt (pw v 1) j * c.τ j ^ 2) _)
structure Cols : Prop where
  one : ∀ a s i I, Con (M := one c.b) (fun _ _ _ _ => 1) a (c.K.cell₃ _ 1 1 some i) ∧ Inv (M := one c.b) (fun _ _ _ _ => 1) a (c.K.cell₃ _ (c.μ s) 1 some i) ∧
    prj {g | ∃ ξ ∈ {s} ×ˢ Set.Ici I, ∃ u, g = letterRowTranslation (M := one c.b) (fun _ _ _ _ => 1) a i 0 ξ u} (c.K.DistinguishedAmbientElement a _ i) = c.K.cn a (c.K.cell₃ _ (c.μ s) 1 some i)
  reg : ∀ v a s i r I, c.IsContextWindow v → Con (tq v) a (c.K.cell₃ _ 1 1 some i) ∧ Con (tq v) a (Vw v r 0) ∧ Inv (tq v) a (wm v s i r) ∧
    prj {g | ∃ ξ ∈ {s} ×ˢ Set.Ici I, ∃ u, g = letterRowTranslation (tq v) a i r ξ u} (c.K.cn a (c.K.cell₃ _ 1 1 some i ⊞₂ Vw v r 0)) = c.K.cn a (wm v s i r)
structure HatLadderFrobenius : Prop where
  lad : ∀ a a' s i (C : ℕ), Wide a → Wide a' → Fit a a' → (∀ᶠ j in c.UU, a'.s j none ≤ c.τ j ^ C * a.s j none) → up _ a a' (c.hat a s i) = c.hat a' s i
  fro : ∀ a s, Wide a → (∃ C, ∀ᶠ j in c.UU, a.s j none ≤ C * c.D j) → ∀ᶠ v in c.most, ∀ r a' i, Wide a' → Times (pw v r) a a' →
    (c.pl v).Φ a (pw v r) a' (c.red v (c.hat a s i)) = c.red v (c.hat a' s i)
def Wit : Prop := ∃ b e C C' : ℕ, 2 * b + c.C ≤ e ∧ ∀ᶠ j in c.UU, T.SpanningWitnessAt b e C C' (c.Q j)
def TwoLevelCondition : Prop := ∀ v a a' i r i' r' y y' z, c.IsContextWindow v → Good v a → Wide a' → Times (pw v 1) a a' → i ≠ i' → r ≠ r' →
  c.Car a' (tq v).Y (wm v 1 i r) y → c.Car a (tq v).Y (wm v 2 i' r') y' → z = y ⊞₂ up _ a a' y' →
  c.K.sh a' i' i (c.K.tm a' (fun j => tq v j _ (blockShear₂ r' r (dm 0 1))) z) = z

def φ (p : ℕ) : PolynomialFractionsAmbient m n := if h : c.Cr < p ∧ p.Prime then (c.crys p h.1 h.2).φ c.C else 1
variable {c} (v : Win c.F)
def φK (j : ℕ) : ℕ → Matrix (Fin n) (Fin n) (c.K.L j)
  | 0 => 1
  | r + 1 => φK j r * (c.φ (v j).p.1).map fun P => MvPolynomial.aeval (c.K.xL j · ^ pw v r j) P /
      MvPolynomial.aeval (c.K.xL j · ^ pw v r j) Δ.s ^ (c.Cr * (v j).p.1 * c.C)
def twoLevelAuxElement (j : ℕ) (P : R m) : Wt v j ((c.pl v).L j) := MvPolynomial.aeval (fun i => WittVector.teichmuller _ ((c.pl v).xL j i)) P
def φW (j : ℕ) : Matrix (Fin n) (Fin n) (Wt v j ((c.pl v).L j)) :=
  (c.φ (v j).p.1).map fun P => twoLevelAuxElement v j P * Ring.inverse (twoLevelAuxElement v j Δ.s) ^ (c.Cr * (v j).p.1 * c.C)
def fW (j N : ℕ) (p : Fin n) : Wt v j ((c.pl v).L j) := ∑ r ∈ Finset.range N, twoLevelAuxElement v j (.rename some (Δ.f p r) * .X none ^ r) *
  Ring.inverse (twoLevelAuxElement v j (Δ.M * .rename some Δ.De)) ^ (Δ.c * (r + 1))
abbrev lo (i : ℕ) := c.aD (pw v (2 * k - 1)) i
abbrev l₀ := c.lv (fun j => pw v (2 * k - 1) j * c.D j) (fun j => pw v (2 * k - 1) j * (c.τ j * c.D j)) 1
abbrev hi := c.aD (pw v (2 * k)) 1
abbrev DeepCarrierSpace (a : MonomialBoxLevel c.b c.V) := (c.pl v).X (CoverAuxiliaryType v) a
def tb (a : MonomialBoxLevel c.b c.V) (h : ∀ j, BlockAffineMaps n (c.J j) (Wt v j ((c.pl v).L j))) : DeepCarrierSpace v a → DeepCarrierSpace v a := (c.pl v).tm a fun j => tauM v j (h j)
def dp₀ (w : c.K.S.X (CoverAuxiliaryType v)) : DeepCarrierSpace v (l₀ v) :=
  c.red v (c.K.tm (M := CoverAuxiliaryType v) (M' := CoverAuxiliaryType v) _ (fun j => gamM v j _ * affM v j fun r => frm 1 (φK v j r)) (c.car _ (tq v).Y w))
def dp (w : c.K.S.X (CoverAuxiliaryType v)) : DeepCarrierSpace v (lo v 1) := up _ _ _ (dp₀ v w)
def lf {i : ℕ} (y : c.K.X (one c.b) (c.aD 1 i)) : DeepCarrierSpace v (lo v i) := (c.pl v).Φ _ (pw v (2 * k - 1)) _ ((c.pl v).ex _ _ (c.red v y))
def aa (i r : ℕ) := dp v (Vw v r (c.neg i))
def aa₀ (i r : ℕ) := dp₀ v (Vw v r (c.neg i))
def hh (s : Fin 4) (i : ℕ) := lf v (c.hat (c.aD 1 1) s i)
def vb (s : Fin 4) (i r : ℕ) := hh v s i ⊞₂ aa v i r
def deepCarrierAuxTerm (i : ℕ) := dp v (prj {g | ∃ r r', g = c.K.S.op (ι := CoverAuxiliaryType v) (κ := CoverAuxiliaryType v) fun j => tq v j _ (swp r r')} (wm v 2 i 0 ⊞₂ Vw v 0 0))
def DeepCarrierElement (a : MonomialBoxLevel c.b c.V) (d : Fin n → ℕ) (r : ℕ) : DeepCarrierSpace v a := (c.pl v).cn a (nz v d (c.row r) 0)
abbrev Ph : DeepCarrierSpace v (lo v 1) → DeepCarrierSpace v (hi v) := (c.pl v).Φ _ (pw v 1) _
abbrev be : DeepCarrierSpace v (lo v 1) → DeepCarrierSpace v (hi v) := up _ _ _
def gen (i r : ℕ) : Set (DeepCarrierSpace v (lo v 1)) := {(c.pl v).DistinguishedAmbientElement _ _ i, aa v i r, deepCarrierAuxTerm v i} ∪ Set.range (hh v · i)
def Gen : Set (DeepCarrierSpace v (lo v 1)) := {y | ∃ (i r : ℕ) (h : ∀ j, c.FirstLevelIndexType j), ∃ y' ∈ gen v i r, (∀ᶠ j in c.UU, Cen (h j).1) ∧ y = (c.pl v).kk _ h y'}
def Row : Set (DeepCarrierSpace v (lo v 1)) := {y | ∃ (σ : Type) (_ : Fintype σ) (d : σ → ℕ) (ρ : ∀ j, σ → Le n (c.J j)), (∀ α, d α ≤ 2 * k) ∧
  (∀ᶠ j in c.UU, Function.Injective (ρ j)) ∧ y = (c.pl v).cn _ (nz v d (c.sg ρ) 0)}
def jb (p : ℕ → ℕ) (a : MonomialBoxLevel c.b c.V) : Mat (c.pl v).K (amb (CoverAuxiliaryType v) a) (amb (CoverAuxiliaryType v) a) := fun j =>
  jet v j (v j).k ⊗ₖ Matrix.of fun e' e : Box (a.s j) => ∏ y, (((e y : ℕ).choose (e' y % p j) * (e' y / p j) ^ (e y - e' y % p j) : ℕ) : (v j).k)
def nb (p : ℕ → ℕ) (a : MonomialBoxLevel c.b c.V) {σ : Type} [Fintype σ] (d : σ → ℕ) (V : ∀ j, (c.SecondLevelIndexType j → ℤ) → (Option c.V → ℕ) → σ → NameSampleSpace → ℤ) : DeepCarrierSpace v a :=
  (c.pl v).ind a (inv _ ((c.pl v).S.op (jb v p a)) ((c.pl v).S.par (ι := amb (CoverAuxiliaryType v) a) fun j y => zq v j d (V j (node v j y.1) fun u => y.2 u / p j)))
def New {σ : Type} [Fintype σ] (j : ℕ) (V : σ → NameSampleSpace → ℤ) : Prop := ∃ E : σ → NameSampleSpace → ZMod (pw v (2 * k) j), U.Hat (c.lg j) E V ∧
  JetTheory.Indep (fun ω α => E α ω) (fun ω => (fun s => c.ξ j s ω, fun e => c.Z j e ω)) ∧ ∀ h α, E α ∘ (c.π j h).1 = E α
def Pol (h : ∀ j, BlockAffineMaps n (c.J j) (Wt v j ((c.pl v).L j))) : Prop := ∀ᶠ j in c.UU, (h j).b = 0 ∧ IsUnit (h j).a ∧ ∀ e e',
  ∃ P : MvPolynomial (Option (Fin m) ⊕ c.V) ℤ_[(v j).p.1], P.totalDegree ≤ c.κ j ^ c.C ∧ ∀ g : ℤ_[(v j).p.1] →+* Wt v j ((c.pl v).L j), (h j).a e e' =
    P.eval₂ g fun y => WittVector.teichmuller _ (y.elim ((c.pl v).xL j) fun y => xv _ _ (some y))
structure Deep : Prop where
  red : ∀ s i r, dp v (wm v s i r) = vb v s i r
  nrm : ∀ s i r, nrm (aa v i r) ^ 2 = n * (2 * k) * (1 - c.δ) ∧ nrm (deepCarrierAuxTerm v i) = nrm (vb v 2 i r) ∧ ip (hh v s i) (aa v i r) = 0 ∧
    ip ((c.pl v).DistinguishedAmbientElement _ _ i) (aa v i r) = 0 ∧ nrm (deepCarrierAuxTerm v i) ^ 2 ≤ ip ((c.pl v).DistinguishedAmbientElement _ _ i) (deepCarrierAuxTerm v i) ∧
    aa v i r ⊞₂ (c.pl v).DistinguishedAmbientElement _ _ i = DeepCarrierElement v _ (fun _ => 2 * k) r ⊞₂ (c.pl v).DistinguishedAmbientElement _ _ i
  kk : ∀ i i' r (h : ∀ j, c.FirstLevelIndexType j), (∀ᶠ j in c.UU, Keeps (h j).1 i i') → (c.pl v).kk _ h (aa v i r) = aa v i' r ∧ (c.pl v).kk _ h (deepCarrierAuxTerm v i) = deepCarrierAuxTerm v i'
  swp : ∀ i r r', tb v _ (fun _ => swp r r') (aa v i r) = aa v i r'
  st : ∀ i r, (c.pl v).St _ (c.kp i) (aa₀ v i r) ∧ (c.pl v).St _ (c.kp i) (aa v i r) ∧ (c.pl v).St _ (c.kp i) (deepCarrierAuxTerm v i)
  ren : ∀ i r (g : ℕ → Ren), (∀ j, (∀ s, c.ξ j s ∘ (g j).1 = c.ξ j s) ∧ (∀ e, c.Z j e ∘ (g j).1 = c.Z j e)) →
    (c.pl v).S.ren g (aa v i r) = aa v i r ∧ (c.pl v).S.ren g (deepCarrierAuxTerm v i) = deepCarrierAuxTerm v i
  pas : ∀ i r a (o : c.CommutativeCoefficients (c.pl v).L) (h : ∀ j, BlockAffineMaps n (c.J j) (Wt v j (o.𝔞 j))), Fit (l₀ v) a → Wide a → (Fit (lo v 1) a → o.Fix (M := CoverAuxiliaryType v) a (fun j => tauM v j (h j)) (up _ _ a (deepCarrierAuxTerm v i))) ∧
    ((∀ᶠ j in c.UU, Keeps (h j) r r) → o.Fix (M := CoverAuxiliaryType v) a (fun j => tauM v j (h j)) (up _ _ a (aa₀ v i r)) ∧ o.Fix (M := CoverAuxiliaryType v) _ (fun j => tauM v j (h j)) (Ph v (aa v i r)))
  nil : ∀ i r ξ a (o : c.CommutativeCoefficients (c.pl v).L) N (u : ∀ j, Fin n → Wt v j (o.𝔞 j)), Fit (l₀ v) a → Wide a → o.Nil v a N → (∀ᶠ j in c.UU, ∀ p, u j p ∈ N j) →
    o.Fix (M := CoverAuxiliaryType v) a (fun j => tauM v j (trc r ξ (u j))) (up _ _ a (aa₀ v i r))
  seed : ∀ i r ξ a (e : ℕ), Fit (l₀ v) a → Wide a → (∀ᶠ j in c.UU, a.s j none ≤ e * (l₀ v).s j none) →
    (c.pl v).seed _ i ξ (tb v a (fun j => trc r ξ (fW v j (a.s j none))) (up _ _ _ (aa₀ v i r))) = up _ _ _ (aa₀ v i r)
  link : ∀ i r i' r' z, i ≠ i' → r ≠ r' → ip (Ph v (vb v 1 i r)) (be v (vb v 2 i' r')) ≤ 0 → z = Ph v (vb v 1 i r) ⊞₂ be v (vb v 2 i' r') →
    (c.pl v).sh _ i' i (tb v _ (fun j => blockShear₂ r' r (dm 0 (φW v j))) z) = z
  int : ∀ s s' i r i' r' (u : ℕ → ℤ) (C : ℕ) z, i ≠ i' → r ≠ r' → (∀ᶠ j in c.UU, |u j| * c.μ s j ≤ C * c.μ s' j ∧ |u j| ≤ c.Q j ^ (4 * k + 2)) →
    ip (vb v s i r) (vb v s' i' r') ≤ 0 → z = vb v s i r ⊞₂ vb v s' i' r' →
    (c.pl v).kk _ (c.un' fun j => blockShear₂ i' i (u j • dm 0 1)) (tb v _ (fun j => blockShear₂ r' r (u j • dm 0 1)) z) = z
  zv : ∀ i r, ip (vb v 2 i r) (DeepCarrierElement v _ (fun _ => 2 * k) r) ≤ 0 → vb v 2 i r ⊞₂ DeepCarrierElement v _ (fun _ => 2 * k) r = deepCarrierAuxTerm v i ⊞₂ DeepCarrierElement v _ (fun _ => 2 * k) r
  ar : ∀ i i', i ≠ i' → ip (deepCarrierAuxTerm v i) (deepCarrierAuxTerm v i') ≤ 0 → (c.pl v).sh _ i i' (deepCarrierAuxTerm v i ⊞₂ deepCarrierAuxTerm v i') = deepCarrierAuxTerm v i ⊞₂ deepCarrierAuxTerm v i'
  low : ∀ y ∈ Gen v, ∀ y' ∈ Gen v, 0 ≤ ip y y'
  cl : ∀ i r i' r', i ≠ i' → r ≠ r' → ∀ y ∈ ({(c.pl v).DistinguishedAmbientElement _ _ i, aa v i r} ∪ Set.range (hh v · i) : Set _), ∀ y' ∈ gen v i' r', 0 ≤ ip (Ph v y) (be v y')
  new : ∀ (σ : Type) [Fintype σ] (d : σ → ℕ) h (V : ∀ j, (c.SecondLevelIndexType j → ℤ) → (Option c.V → ℕ) → σ → NameSampleSpace → ℤ), ∀ e > 0, ∀ y ∈ Gen v ∪ Row v, (∀ α, d α ≤ 2 * k) → Pol v h → (∀ᶠ j in c.UU, ∀ u s, New v j (V j u s)) →
    0 ≤ ip (tb v _ h (up _ _ (lo v e) y)) (nb v (pw v (2 * k - 1)) _ d V)
  rows : ∀ (σ : Type) [Fintype σ] (d : σ → ℕ) (ρ : ∀ j, σ → Le n (c.J j)), ∀ y ∈ Gen v, (∀ α, d α ≤ 2 * k) → (∀ᶠ j in c.UU, Function.Injective (ρ j)) →
    0 ≤ ip y ((c.pl v).cn _ (nz v d (c.sg ρ) 0))
  ok : ∀ r r' (E : Fin n → Fin n → Prop), r ≠ r' →
    LaurentMatrixAdmissible (k := (c.pl v).K) (ι := CoverAuxiliaryType v) (κ := CoverAuxiliaryType v) (hi v) (fun j => tauM v j (blockShear₂ r' r (dm 0 (Matrix.of fun a b => if E a b then φW v j a b else 0))) : LaurentMatrixFamily c.V _ (CoverAuxiliaryType v) (CoverAuxiliaryType v))
def Onto (s : Fin 4) : Prop := ∀ i r, ∀ I > i, (c.pl v).off _ i I (vb v s i r) = 0
def OO (i : ℕ) : DeepCarrierSpace v (lo v 1) := prj {g | ∃ r r', g = tb v _ fun _ => swp r r'} (vb v 1 i 0 ⊞₂ DeepCarrierElement v _ (2 * k - Δ.h ·) 0)
end Cx

end JetModuleSystems.S
