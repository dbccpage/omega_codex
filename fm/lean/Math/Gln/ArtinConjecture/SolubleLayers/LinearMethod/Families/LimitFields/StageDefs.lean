import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Functions
noncomputable section
namespace ArtinSoluble.L.Fam
open Filter Ultra Topology
open Z (Form)
variable {p : ℕ} [Fact p.Prime] (B : Base p) {W : Basic} {L : LimitField p} [B.Over L.toSubgroup]
  (ν : Ch L) (S : Set (Place p)) [Fact (IsLevel L.toSubgroup S)]

structure Stage where
  K : IntermediateField ℚ Qb
  [nf : NumberField K]
  le_E : K.fixingSubgroup ≤ B.E
  le_E₀ : K.fixingSubgroup ≤ B.F₀.fixingSubgroup
  T : Set QPlace
  lev : IsLev p K.fixingSubgroup T
  g : B.PrimesAboveP L → GQ
  g_E₀ : ∀ v, g v ∈ B.F₀.fixingSubgroup
  g_sign : ∀ v, B.sign (ofAbsGaloisRat p (g v)) = B.sign v.emb
  grp : ∀ v s, decompositionEmbedding₂ B (g v) s ∈ K.fixingSubgroup ↔ B.dec v.emb s ∈ L.toSubgroup
  rep : ∀ x : GQ, ∃! v, ∃ s, ∃ h ∈ K.fixingSubgroup, x = toAbsoluteGalois p (B.dec₀ s) * g v * h
  N : Subgroup (Cl L.toSubgroup S)
  closed : IsClosed (N : Set (Cl L.toSubgroup S))
  ell_N : ∀ x ∈ N, (edge B L S).ℓ x = 1
  ρ : GQ → Cl L.toSubgroup S
  isChar : Z.IsChar K.fixingSubgroup T fun x => (ρ x : _ ⧸ N)
  ρ_loc : ∀ v s (h : B.dec v.emb s ∈ L.toSubgroup), (ρ (decompositionEmbedding₂ B (g v) s) : _ ⧸ N) = toCl _ S ⟨_, h⟩
  ν' : GQ → ℂ_[p]
  isChar' : Z.IsChar K.fixingSubgroup Set.univ ν'
  ν_loc : ∀ v s (h : B.dec v.emb s ∈ L.toSubgroup), ν' (decompositionEmbedding₂ B (g v) s) = ν ⟨_, h⟩
  ν_range : ∀ x ∈ K.fixingSubgroup, ∃ y, ν' x = ν y
  ν_inertia : ∃ e : ℕ, ∀ (v : QPlace), ∀ x ∈ K.fixingSubgroup, x ∈ v.I → ν' x ^ p ^ e = 1
  ν_unr : Z.UnrOut S ν → Z.IsChar K.fixingSubgroup T ν'
  q : Bool → QPlace
  φ : Bool → GQ
  φ_mem : ∀ t, φ t ∈ K.fixingSubgroup
  frob : ∀ t, (q t).IsFrob (φ t)
  q_ne : (q false).char ≠ (q true).char
  q_good : ∀ t (v : QPlace), v.char = (q t).char → v ∉ T ∧ ∀ x ∈ v.I, x ∈ K.fixingSubgroup ∧ ν' x = 1

attribute [instance] Stage.nf

variable {B ν S}

namespace Stage
variable (st : Stage B ν S)

abbrev G : Subgroup GQ := st.K.fixingSubgroup

def tw (χ : Chars (Cl L.toSubgroup S) ℂ_[p]) (x : GQ) : ℂ_[p] := st.ν' x * χ (st.ρ x)

variable (W) in
def Adm (s : Bool) (χ : Chars (Cl L.toSubgroup S) ℂ_[p]) : Prop :=
  (∀ x ∈ st.N, χ x = 1) ∧ ∃ k, HasWt B st.G (st.tw χ) k ∧ Crit B W s k

variable (W) in
def HasEnoughTwists : Prop := ∀ s, ∃ δ, ∀ (ξ : Chars (Cl L.toSubgroup S) ℂ_[p]), IsOfFinOrder ξ → (∀ x ∈ st.N, ξ x = 1) → st.Adm W s (δ * ξ)

def Big (bnd : Subgroup GQ → Set QPlace → ℕ) : Prop := ∀ t, bnd st.G st.T < (st.q t).char

def cen (π : Form) (v : B.PrimesAboveP L) : Chars v.Kˣ ℂ_[p] :=
  Classical.epsilon fun ϰ => ∃ ω, IsCC B π ω ∧ ∀ u, (ϰ u : ℂ_[p]) = ω (decompositionEmbedding₂ B (st.g v) (art v.K u))

def aux (π : Form) (χ : Chars (Cl L.toSubgroup S) ℂ_[p]) : ℂ_[p] :=
  ∏ t, (π.H B.ι (st.q t)).eval (((st.q t).char : ℂ_[p]) ^ t.toNat * st.tw χ (st.φ t))

variable (V : Values B W) (s : Bool)

def target (π : Form) (n : ℕ) (χ : Chars (Cl L.toSubgroup S) ℂ_[p]) : ℂ_[p] :=
  st.aux π χ * NormalizedLValue B (V.per s) (twist B π (st.tw χ)) st.T /
    ∏ v : B.PrimesAboveP L, V.u v.K s (st.cen π v) n (B.comp v.emb (Fam.tw ν χ))

def Takes (π : Form) {C : Coef p} (Θ : (edge B L S).𝔸 C.Br) (n : ℕ) (δ : Chars (Cl L.toSubgroup S) ℂ_[p]) : Prop :=
  ∀ z : Roots p ℂ_[p], st.Adm W s ((edge B L S).θ z n * δ) →
    (edge B L S).val C.Br.subtype Θ ((edge B L S).θ z n * δ) = st.target V s π n ((edge B L S).θ z n * δ)

end Stage

variable (W) in
structure Approx (st : ℕ → Stage B ν S) (S₀ : Set (Place p)) : Prop where
  field : Z.IsFieldSeq L.toSubgroup fun m => (st m).G
  level : Z.IsSetSeq S fun m => (st m).T
  small : ∀ U : OpenSubgroup (Cl L.toSubgroup S), ∀ᶠ m in NatHyperfilter, ∀ x ∈ (st m).N, x ∈ U
  rich : ∀ᶠ m in NatHyperfilter, (st m).HasEnoughTwists W
  lift : ∀ χ χ' k, IsLift B (tw ν χ) χ' k → ∀ᶠ m in NatHyperfilter, (∀ x ∈ (st m).N, χ x = 1) ∧ Set.EqOn ((st m).tw χ) (χ' m) (st m).G
  cen : ∀ π S₁ C, IsLim B W L π S₁ C → ∀ᶠ m in NatHyperfilter, ∀ v, (st m).cen (π m) v = B.comp v.emb (cen B L π)
  q_out : ∀ t, Place.ofSeq p (fun m => (st m).q t) ∉ S₀
  φ_lim : ∀ t, Tendsto (fun m => (st m).ρ ((st m).φ t)) NatHyperfilter (𝓝 (edge B L S).γ)

end ArtinSoluble.L.Fam
