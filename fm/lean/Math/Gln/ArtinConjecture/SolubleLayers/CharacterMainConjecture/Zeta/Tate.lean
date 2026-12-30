import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Form
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm

namespace ArtinSoluble.C
open Z Zeta Filter Topology
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {G : Subgroup GQ} {S I : Set QPlace} {χ ψ : GQ → ℂ_[p]} {k : GQ → ℤ}

theorem Typ.val_eq {π : Form} (h : π.IsPadicAvatar B.ι χ) : t.val π.G S I χ = π.Val B.ι t.Φ t.Ω S I := by
  obtain ⟨η, κ, e, v⟩ := h.exists_hecke
  have a : IsAlg B (grp π.K) χ _ := ⟨π, rfl, h, fun g => e.weights _⟩
  exact (TateFactors.val_eq a v).trans (TateFactors.Val_eq a v rfl h).symm

theorem Typ.val_congr (e : ∀ g ∈ G, χ g = ψ g) : t.val G S I χ = t.val G S I ψ := by
  have c {χ ψ} (e : ∀ g ∈ G, χ g = ψ g) {π : Form} (q : π.G = G) (a : π.IsPadicAvatar B.ι χ) : π.IsPadicAvatar B.ι ψ := by
    subst q
    exact ⟨a.rank, PadicHeckeCharacter.char_congr a.char e, a.frob.mono fun v h φ f => e φ f.1 ▸ h φ f⟩
  exact congrArg Classical.epsilon <| funext fun z => propext <| exists_congr fun π => and_congr_right fun q =>
    and_congr_left' ⟨c e q, c (fun g m => (e g m).symm) q⟩

theorem Typ.Good.isBracket (h : t.Good) {π : Form} (a : π.IsPadicAvatar B.ι χ) (c : π.Critical t.Φ) (hS : IsFinitePlaceSet π.G S)
    (hI : I ⊆ S) : π.IsBracket S I (π.bracket S I) := by
  obtain ⟨η, κ, e, v⟩ := a.exists_hecke
  obtain ⟨x, g⟩ := TateFactors.exists_gen h ⟨π, rfl, a, fun g => e.weights _⟩ (fun g => c g _ (by simp [Form.wt, e.weights])) v
  rw [e.isBracket_eq, e.bracket_eq]
  exact g.isEntireLGammaQuotient_bracket (finite_place_image π.K hS.finite) (Set.image_mono hI)

theorem Typ.Good.val_norm (h : t.Good) (a : IsAlg B G χ k) (c : t.Crit k) (hS : IsLev p G S) (hχ : Z.IsChar G S χ)
    (hI : I ⊆ S) {v : QPlace} (hv : v ∉ S) {φ : GQ} (hφ : Z.IsFrob G v φ) :
    t.val G (S ∪ primeOf G v) I χ = (1 - χ φ) * t.val G S I χ := by
  obtain ⟨F, _, rfl⟩ : ∃ (F : IntermediateField ℚ Qb) (_ : NumberField F), grp F = G := a.elim fun π e => ⟨π.K, inferInstance, e.1⟩
  obtain ⟨η, -, av, -⟩ := TateFactors.exists_hecke a
  obtain ⟨x, g⟩ := TateFactors.exists_gen h a c av
  have ne := mt (hS.above v) hv
  have u := (av.unr_iff ne).2 (hχ.unr v hv)
  have e : pl F '' primeOf (grp F) v = {pl F v} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨v, (place_eq_iff_exists_smul F).1 rfl, rfl⟩, Set.forall_mem_image.2 fun _ m => ((place_eq_iff_exists_smul F).2 m).symm⟩
  have n : pl F v ∉ pl F '' S := fun ⟨w, m, q⟩ => ((place_eq_iff_exists_smul F).1 q).elim fun g k => hv (k.2 ▸ hS.stable g k.1 w m)
  rw [TateFactors.val_eq a av, TateFactors.val_eq a av, Set.image_union, e, Set.union_singleton,
    g.bracket_insert_eq_eulerFactor_mul (finite_place_image F hS.finite) (Set.image_mono hI) n, TateFactors.eu, TateFactors.sa_eq, if_pos u, av.frob ne u hφ (SymplecticTransfer.norm_unif _)]
  simp; ring

theorem Typ.Good.tendsto_valSeq (h : t.Good) (F : IntermediateField ℚ Qb) [NumberField F] (le : grp F ≤ t.k) {d : ℕ}
    {σ : Fin d → GQ} (e : t.IsEnum (grp F) σ) (hS : IsLev p (grp F) S) (hχ : Z.IsChar (grp F) S χ) (a : IsAlg B (grp F) χ 0)
    {A : Type} [CommGroup A] [Finite A] (r : Ray (pl F '' S) A) (f : A →* ℂ)
    (fr : ∀ v ∉ S, ∃ φ, Z.IsFrob (grp F) v φ ∧ χ φ = B.ι (f (r.frob (pl F v)))) {R} (hR : IsClasses (pl F '' t.conn) R)
    {z : (Pl F →₀ ℤ) → ℂ_[p]} (hz : ∀ a ∈ R, Tendsto (heckeSeq F t σ (r.test _ f a)) atTop (𝓝 (z a))) :
    Tendsto (t.valSeq (grp F) S χ) atTop (𝓝 (∑ a ∈ R, z a)) := by
  exact TateFactors.tendsto_valSeq h le e hS hχ a r f fr hR hz

end ArtinSoluble.C
