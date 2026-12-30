import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.BaseField
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.HeckeSeries
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Distribution
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TrivialCharacter
noncomputable section
open scoped Classical
open NumberField Filter Topology
namespace ArtinAllFields.Zeta.ZetaKatzMeasure
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C ArtinSoluble.C.Zeta
open ArtinSoluble.Z.K (Witt CMTypeData Af)
variable {p : ℕ} [hp : Fact p.Prime] {E₀ : Type} [Field E₀] [NumberField E₀] {B : Base p} {star : Bool} {ι : E₀ →+* Qb} {X : CMTypeData E₀ p}

variable (B) in
structure Inputs : Prop where
  c01 : KatzTypeMainConjecture B
  bound : ∀ star (π : Form) S, π.G ≤ B.E → π.IsPadicAvatar B.ι 1 → C.IsLev p π.G S →
    ∀ f, IsFn π.G S f → ∀ r : ℝ, (∀ g ∈ π.G, ‖f g‖ ≤ r) → ‖B.katz star π S f‖ ≤ r
  val : ∀ star (π : Form) S, π.G ≤ B.E → π.IsPadicAvatar B.ι 1 → C.IsLev p π.G S →
    ∀ χ, Z.IsChar π.G S χ → (χ '' π.G).Finite → (Typ.katz B star).val₀ π.G S χ = B.katz star π S χ

theorem IsBase.katz_eq (b : IsBase B star ι X) (I : Inputs B) (k : IntermediateField ℚ Qb) [NumberField k] [Algebra E₀ k]
    (hι : ∀ a, (algebraMap E₀ k a : Qb) = ι a) (le : grp k ≤ B.E) {Y : Cx.Side p k} {κ : Y.KroneckerData (Witt p)} (std : Kron.IsStd X κ)
    {π : Form} (hπ : π.G = grp k) (av : π.IsPadicAvatar B.ι 1) : ∃ u : (Witt p)ˣ,
    ∀ T, Cx.IsLev p T → ∀ (A : Type) [CommGroup A] [Fintype A] (ρ : (Af k)ˣ →* A), Cx.IsClassFn T ρ → ∃ z : A → Witt p,
      (∀ c, IsVal T κ (fun x => if ρ x = c then 1 else 0) (z c)) ∧ ∀ S, pl k '' S = T → C.IsLev p (grp k) S → ∀ (f : A →* ℂ) χ, Z.IsChar (grp k) S χ →
        (χ '' grp k).Finite → (∀ v ∉ S, ∃ φ, Z.IsFrob (grp k) v φ ∧ χ φ = B.ι (f (ρ (Cx.unif (pl k v))))) →
          u.1.1 * B.katz star π S χ = ∑ c, B.ι (f c) * z c := by
  have good := Typ.good_katz B star
  obtain ⟨r, σ, -, en⟩ := good.exists_enum le k.fixingSubgroup_isOpen
  obtain ⟨χ, -, -, -, q, -, hP, -⟩ := id std
  have mem (i) := (b.mem _).2 (en.mem i)
  obtain ⟨St, hσ⟩ : ∃ S : MixedLevelCochains.Setup X r Y.P ∅, S.σ = emb k ∘ σ := by
    obtain ⟨r, e⟩ := Nat.exists_eq_add_one.2 (Module.finrank_pos (R := E₀) (M := k))
    obtain ⟨S⟩ := Kron.KroneckerKatzMeasure.exists_setup (V := Y.P) q (hP ▸ Kron.KroneckerKatzMeasure.mem_above_iff _) e
    exact ⟨{ S with σ := emb k ∘ σ, mem := fun i => emb_comp hι (σ i) ▸ mem i, bij := good.bijective k le en }, rfl⟩
  obtain ⟨u, D, hD, H⟩ := exists_masses κ std St
  refine ⟨u, fun T lev A _ _ ρ h => (H T lev A ρ h).imp fun z => And.imp_right ?_⟩
  replace hP := hP.trans (b.above_eq q.split hι)
  clear H std κ
  generalize Y.P = P at *
  subst hP
  rintro H S rfl hS f χ hχ fin fr
  obtain ⟨y, lim, e⟩ := H f
  obtain ⟨d, pos, pow⟩ := Dist.exists_pow hχ fin
  rw [← I.val star π S (hπ.trans_le le) av (hπ ▸ hS) χ (hπ ▸ hχ) (hπ ▸ fin), hπ, ← b.iota, ← e]
  refine congrArg _ (good.tendsto_valSeq k le en hS hχ (.of_finite k.fixingSubgroup_isOpen { hχ with unr := by simp } pos pow) (ray lev.1 h) f
    (by simpa only [ray, Cx.unif, ArtinAllFields.Cx.part_part, Set.inter_self] using fr) hD fun a m => (lim a m).congr fun j => ?_).limUnder_eq
  refine congrArg₂ (· / · ^ j.factorial) (by rw [b.iota, hσ]; rfl) (Fintype.prod_congr _ _ fun i => (congrArg X.Ω (Subtype.ext ?_)).trans (b.Ω _ (mem i)))
  exact (congrArg (fun s => (s i).comp (algebraMap E₀ k)) hσ).trans (emb_comp hι _)

theorem exists_isStd_kroneckerClass_eq {K : Type} [Field K] [NumberField K] [Algebra E₀ K] {Y : Cx.Side p K} {χ} {κ : Kron p (Cx.deg K) Y.P χ} (std : Kron.IsStd X κ) :
    ∃ κ' : Y.KroneckerData (Witt p), Kron.IsStd X κ' ∧ ∀ (J : Type) [Fintype J] [DecidableEq J] s U, κ'.c J s U = κ.c J s U := by
  obtain ⟨_, -, -, -, q, -, hP, e, -⟩ := id std
  obtain rfl := e.trans (eps_norm q hP)
  exact ⟨κ, std, fun _ _ _ _ _ => rfl⟩

end ArtinAllFields.Zeta.ZetaKatzMeasure
