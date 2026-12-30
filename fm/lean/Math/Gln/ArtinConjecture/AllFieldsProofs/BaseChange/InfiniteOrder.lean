import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
noncomputable section
namespace ArtinAllFields.BaseChange₃.JBaseChange
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {w : Place p}

theorem rich_of_subset_closure {K : Subgroup (𝔾 p)} (hK : IsOpen (K : Set (𝔾 p))) {𝒜 : Set (𝔾 p)}
    (h : (K ∩ epsKer p : Set (𝔾 p)) ⊆ closure (𝒜 ∩ epsKer p)) : Aux.Rich K 𝒜 := by
  refine Aux.Generates.of_dense fun g hg => ?_
  have hg' : g ∈ K ∧ g ∈ epsKer p := Subgroup.mem_inf.1 hg
  refine closure_mono ?_ (hK.inter_closure ⟨hg'.1, h hg'⟩)
  rintro x ⟨a, b, c⟩
  exact ⟨b, a, c⟩

theorem eventually_exists_not_isOfFinOrder (hw : w ∉ S) : HoldsAtLargerLevel S fun T _ => w ∉ T ∧ ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (T.toCl g) := by
  intro 𝒬 h𝒬
  obtain ⟨𝒜, X, hA, hd, hX, hQ⟩ := mem_fresh.1 h𝒬
  let S' : Set (Place p) := (S.add w).set ∪ primesOf F.G X
  have hS' : IsLevel F.G S' := by
    refine (S.add w).isLevel.union ⟨fun g hg v ⟨u, hu, a, ha, e⟩ => ⟨u, hu, g * a, mul_mem hg ha, by rw [mul_smul, e]⟩, hX.subset ?_⟩
    rintro _ ⟨_, ⟨u, hu, a, ha, rfl⟩, rfl⟩
    exact ⟨u, hu, by simp⟩
  have hc : TotallyComplex F.G := fun g h => E.complex g (F.le h)
  obtain ⟨Q, aux, deep, onto⟩ := Aux.exists_onto F.odd hc hS' (rich_of_subset_closure F.K.isOpen hd)
  obtain ⟨f, hI, hF⟩ := Place.exists_unramChar F.K w
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob F.K w
  have hwS : w ∈ S' := .inl (S.mem_add_self w)
  obtain ⟨χ, h1, h2, h3⟩ := onto.exists_char (fun _ : Unit => w) (fun _ => hwS) (fun _ _ _ _ _ => rfl) (fun _ => f)
  let T : F.Lev := ⟨S.set ∪ Q, S.isLevel.union aux.primeSet⟩
  have nw : w ∉ T := fun h => h.elim hw fun m => Set.disjoint_left.1 aux.disjoint hwS m
  have hη : (fun g : F.G => (χ g).toAdd) ∈ T.homs ℤ_[p] := by
    refine T.mem_homs_padic.2 ⟨fun a b => by simp, continuous_toAdd.comp χ.continuous, fun v hv g hg => ?_⟩
    by_cases hp : v ∈ w.prime F.G
    · obtain ⟨a, ha, rfl⟩ := hp
      have hx : a⁻¹ * g * a ∈ w.I := by
        simpa using Place.mem_I_smul.1 hg
      let x : F.G := ⟨a, ha⟩⁻¹ * g * ⟨a, ha⟩
      have e : χ x = 1 := (h1 () x (w.I_le_D hx)).trans (hI _ hx)
      have e' : χ x = χ g := by simp [x]
      rw [← e', e]; rfl
    · rw [h3 v (fun h => hv (.inr h)) (fun _ => hp) g hg]; rfl
  refine ⟨T, fun v hv => .inl hv, fun v hv hvS => ?_, nw, ?_⟩
  · have hvQ : v ∈ Q := hv.resolve_left hvS
    obtain ⟨q, hq, ⟨g, hg, e⟩, ovr, one, -, hopen⟩ := aux.frob v hvQ
    refine e ▸ hQ q.w (deep _ hq) one q.φ (hopen hA) ovr.isFrob g hg fun hx => ?_
    exact aux.avoid v hvQ 1 (by rw [one_smul]; exact .inr ⟨v, e ▸ hx, 1, one_mem _, one_smul _ _⟩)
  · refine ⟨⟨φ, hφ.mem⟩, hφ.mem_D, fun k => ?_⟩
    obtain ⟨c, hc'⟩ := T.mem_homs_iff.1 hη
    have := hc' ⟨φ, hφ.mem⟩
    rw [(h1 () ⟨φ, hφ.mem⟩ hφ.mem_D).trans (hF _ hφ), toAdd_ofAdd] at this
    obtain ⟨n, hn, e⟩ := (c.isOfFinOrder k).exists_pow_eq_one
    have := congrArg Multiplicative.toAdd e
    simp [← ‹(1 : ℤ_[p]) = _›] at this
    omega

end ArtinAllFields.BaseChange₃.JBaseChange
