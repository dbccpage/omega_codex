import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.DetectingPrimes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.SelmerCorank.GenericRank
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.SelmerCorank.Tangent
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.SelmerCorank.LevelChange
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {B k ι : Type} [CommRing B] [IsCNL B] [Field k] [CharP k p] [Algebra B k]
  [Fintype ι] [DecidableEq ι] {S T : D.K.Lev} {ρ : MatRep D.K.G ι k} {Z : Set D.K.G}

theorem far_versal (hρ : ρ.IsRep B S.set) (pro : ∀ g : D.K.G, ↑g ∈ EisensteinLadder.pKer S → ρ g = 1) (pl : Plain ρ) (lv : D.IsLevel A.set S) (hS : S.L1)
    (h0 : ∀ v : D.K.Prime, Wild v → localInv ρ.lin v.place = ⊥ ∧ localInv ρ.dual.lin v.place = ⊥)
    (reg : ∀ v : D.K.Prime, v.place ∈ A.set → (ρ (frob v) - 1).det ≠ 0) : ∀ᶠ T in far A, IsVersal B T ρ {g | ∃ v ∈ S.primes, g ∈ Dec v} := by
  have r {T} (t : D.IsLevel A.set T) (v) (m : v ∈ T.primes) (w : ¬ Wild v) := reg v ((t.mem _ (T.mem_primes.1 m)).resolve_left w)
  filter_upwards [Sh.RegularPoints.far_versal (Sh.RegularPoints.detects_far A) pro hρ pl D.f1 hS fun v m => (em (Wild v)).elim (h0 v) fun w => Spread.no_inv (r lv v m w),
    far_ge lv, far_isLevel] with T h l t
  exact h l fun v m => by rw [Finset.mem_sdiff] at m; exact r t.1 v m.1 fun w => m.2 (Wild.mem w _)

theorem versal_level (hρ : ρ.IsRep B S.set) (l : S.DeepLE T) (reg : ∀ v ∈ T.primes, v ∉ S.primes → (ρ (frob v) - 1).det ≠ 0) (h : IsVersal B S ρ Z) :
    IsVersal B T ρ Z := Spread.Up.versal ⟨hρ, reg⟩ l.le h

theorem versal_generic [IsDomain B] [CharP B p] {ρ : MatRep D.K.G ι B} (hρ : ρ.IsRep B S.set) (inj : Function.Injective (algebraMap B k))
    (h : IsVersal B S (ρ.base k) Z) : ∃ s ≠ 0, ∀ (k' : Type) [Field k'] [Algebra B k'], algebraMap B k' s ≠ 0 → IsVersal B S (ρ.base k') Z := by
  obtain ⟨σ, _, η, hη, sp⟩ := Spread.exists_span B S Z
  have := Classical.decEq σ
  obtain ⟨hθ, eθ⟩ := (Spread.add_val (B := B) S.σ_mem).thick hρ
  obtain ⟨_, M, X, t⟩ := Spread.exists_tangent hρ hη
  obtain ⟨_, M', X', t'⟩ := Spread.exists_tangent hθ hη
  obtain ⟨a, a0, m, N, d⟩ := Spread.doubles_generic M X
  obtain ⟨b, b0, n, N', d'⟩ := Spread.doubles_generic M' X'
  obtain ⟨c, c0, r, hr⟩ := Spread.rank_generic (N.fromRows N')
  have s0 := mul_ne_zero a0 (mul_ne_zero b0 c0)
  suffices key : ∀ (k : Type) [Field k] [Algebra B k], algebraMap B k (a * (b * c)) ≠ 0 → (IsVersal B S (ρ.base k) Z ↔ ∃ m', n = m + m' ∧ m ^ 2 + m' ^ 2 ≤ r) from
    ⟨_, s0, fun k' _ _ z => (key k' z).2 ((key k ((map_ne_zero_iff _ inj).2 s0)).1 h)⟩
  intro k _ _ z
  simp only [map_mul, mul_ne_zero_iff] at z
  specialize t k; specialize t' k; specialize d _ z.1; specialize d' _ z.2.1
  rw [eθ, show (fun g => algebraMap B k (D.K.σ g).val) = Gal.sigma D.K k from funext fun _ => map_natCast _ _] at t'
  have tr := Spread.transverse (Spread.comb η k) ((N.fromRows N').map (algebraMap B k))
    (Φ := fun ξ => selmerCorank B S (thick (ρ.base k) ξ) = 2 * m ∧ selmerCorank B S (thick (thick (ρ.base k) (Gal.sigma D.K k)) ξ) = 2 * n) fun c => by
      rw [t.2, t'.2, d.2, d'.2, Matrix.fromRows_map, Matrix.fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  rw [hr _ z.2.2] at tr
  rw [IsVersal, t.1, t'.1, d.1, d'.1]
  constructor
  · rintro ⟨_, m', V, rfl, rfl, l, e, o, H⟩
    exact ⟨m', rfl, (tr _).1 ⟨V, fun ξ x => (sp k ξ).2 ⟨l x, o ξ x⟩, e, fun ξ x y => H ξ x y.1 y.2⟩⟩
  · rintro ⟨m', rfl, le⟩
    obtain ⟨V, l, e, H⟩ := (tr _).2 le
    exact ⟨m, m', V, rfl, rfl, fun ξ x => ((sp k ξ).1 (l x)).1, e, fun ξ x => ((sp k ξ).1 (l x)).2, fun ξ x y z => H ξ x ⟨y, z⟩⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃
