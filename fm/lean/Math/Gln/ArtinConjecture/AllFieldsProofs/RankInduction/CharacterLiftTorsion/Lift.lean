import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.LocalLines
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharacterLiftTorsionFree
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble Filter

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

def LiesOverWildOrGivenPrime (X : Finset D.K.Prime) (w : Place p) : Prop := Wild (D.K.prime w) ∨ D.K.prime w ∈ X

open Classical in
def padicDivPrime (x : ℤ_[p]) : ℤ_[p] := if h : ∃ y, x = p * y then h.choose else 0

theorem padicDivPrime_eq_of_eq_mul {x y : ℤ_[p]} (h : x = p * y) : padicDivPrime x = y := by
  have e : ∃ y, x = p * y := ⟨y, h⟩
  rw [padicDivPrime, dif_pos e]
  have := e.choose_spec
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (this.symm.trans h)

theorem dvd_of_toZMod {x : ℤ_[p]} (h : PadicInt.toZMod x = 0) : ∃ y, x = p * y := by
  have : x ∈ RingHom.ker (PadicInt.toZMod (p := p)) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  obtain ⟨y, hy⟩ := this
  exact ⟨y, hy⟩

theorem liesOverWildOrGivenPrime_smul_iff {X : Finset D.K.Prime} {g : 𝔾 p} (hg : g ∈ D.K.G) {w : Place p} : LiesOverWildOrGivenPrime X (g • w) ↔ LiesOverWildOrGivenPrime X w := by
  simp only [LiesOverWildOrGivenPrime, D.K.prime_smul hg]

theorem of_pPlaces {X : Finset D.K.Prime} {w : Place p} (h : w ∈ pPlaces p) : LiesOverWildOrGivenPrime X w := by
  left
  show (D.K.prime w).place ∈ pPlaces p
  rw [← D.K.mover_smul w]
  exact (Place.Aux.char_smul _ _).trans h

theorem place_mem_level_of_wild_or_mem {X : Finset D.K.Prime} {T : D.K.Lev} (hX : ∀ v ∈ X, v.place ∈ T) {w : Place p} (h : LiesOverWildOrGivenPrime X w) : w ∈ T := by
  have hw : (D.K.prime w).place ∈ T := by
    rcases h with h | h
    · exact T.isLevel.pPlaces_subset h
    · exact hX _ h
  rw [← D.K.mover_smul w] at hw
  have := T.isLevel.stable _ (inv_mem (D.K.mover_mem w)) _ hw
  simpa [smul_smul] using this

theorem van_of_vanish_on_decomposition {A : Type} [CommRing A] {S : D.K.Lev} {X : Finset D.K.Prime} {η : D.K.G → A} (hη : η ∈ S.homs A)
    (h : ∀ v : D.K.Prime, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, η g = 0) {w : Place p} (hw : LiesOverWildOrGivenPrime X w) : BaseChange₃.Van η w := by
  refine (BaseChange₃.LocalLines.van_place hη w).1 fun g hg => h _ hw g ?_
  exact Subgroup.mem_subgroupOf.2 hg


theorem exists_locDiv {S : D.K.Lev} {ζ : D.K.G → ℤ_[p]} (hζ : ζ ∈ S.homs ℤ_[p]) (v : D.K.Prime)
    (hv : ∀ g : D.K.G, ↑g ∈ v.place.D → PadicInt.toZMod (ζ g) = 0) :
    ∃ G : v.H →* Multiplicative ℤ_[p], ∀ (x : 𝔾 p) (hx : x ∈ v.D),
      G (cl v.D Set.univ x) = Multiplicative.ofAdd (padicDivPrime (ζ ⟨x, hx.2⟩)) := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hζ
  let m : Cl v.D Set.univ →ₜ* S.LevelClassGroup := Cl.map inf_le_right (Set.subset_univ _)
  let b : v.H →* Multiplicative ℤ_[p] := f.comp m.toMonoidHom
  have hb : ∀ (x : 𝔾 p) (hx : x ∈ v.D), b (cl v.D Set.univ x) = Multiplicative.ofAdd (ζ ⟨x, hx.2⟩) := by
    intro x hx
    have e1 : cl v.D Set.univ x = toCl v.D Set.univ ⟨x, hx⟩ := dif_pos hx
    have e2 : m (toCl v.D Set.univ ⟨x, hx⟩) = toCl D.K.G S.set ⟨1 * x * 1⁻¹, by simpa using hx.2⟩ := rfl
    have e3 : (⟨1 * x * 1⁻¹, by simpa using hx.2⟩ : D.K.G) = ⟨x, hx.2⟩ := Subtype.ext (by simp)
    show f (m (cl v.D Set.univ x)) = _
    rw [e1, e2, e3, hf]
    rfl
  have dv : ∀ a : v.H, ∃ y, (b a).toAdd = p * y := by
    intro a
    obtain ⟨⟨x, hx⟩, rfl⟩ := toCl_surjective v.D Set.univ a
    have : cl v.D Set.univ x = toCl v.D Set.univ ⟨x, hx⟩ := dif_pos hx
    rw [← this, hb x hx]
    exact dvd_of_toZMod (hv ⟨x, hx.2⟩ hx.1)
  refine ⟨{ toFun := fun a => Multiplicative.ofAdd (padicDivPrime (b a).toAdd), map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · simp only [map_one, toAdd_one]
    have := padicDivPrime_eq_of_eq_mul (p := p) (x := 0) (y := 0) (by simp)
    rw [this]; rfl
  · intro a c
    obtain ⟨y, hy⟩ := dv a
    obtain ⟨z, hz⟩ := dv c
    simp only [map_mul, toAdd_mul]
    rw [hy, hz, padicDivPrime_eq_of_eq_mul (x := (p : ℤ_[p]) * y) (y := y) rfl, padicDivPrime_eq_of_eq_mul (x := (p : ℤ_[p]) * z) (y := z) rfl,
      padicDivPrime_eq_of_eq_mul (x := (p : ℤ_[p]) * y + (p : ℤ_[p]) * z) (y := y + z) (by ring)]
    rfl
  · intro x hx
    show Multiplicative.ofAdd (padicDivPrime (b (cl v.D Set.univ x)).toAdd) = _
    rw [hb x hx]
    rfl

theorem exists_globDiv {S : D.K.Lev} {X : Finset D.K.Prime} {ζ : D.K.G → ℤ_[p]} (hζ : ζ ∈ S.homs ℤ_[p])
    (hv : ∀ w, LiesOverWildOrGivenPrime X w → ∀ g : D.K.G, ↑g ∈ w.D → PadicInt.toZMod (ζ g) = 0) :
    ∃ G : S.H →* Multiplicative ℤ_[p], ∀ w ∈ S, LiesOverWildOrGivenPrime X w → ∀ g : D.K.G, ↑g ∈ w.D →
      (G (S.loc w g)).toAdd = padicDivPrime (ζ g) := by
  classical
  have ex (u : S.primes) : ∃ G : u.1.H →* Multiplicative ℤ_[p], LiesOverWildOrGivenPrime X u.1.place → ∀ (x : 𝔾 p) (hx : x ∈ u.1.D),
      G (cl u.1.D Set.univ x) = Multiplicative.ofAdd (padicDivPrime (ζ ⟨x, hx.2⟩)) := by
    by_cases h : LiesOverWildOrGivenPrime X u.1.place
    · obtain ⟨G, hG⟩ := exists_locDiv hζ u.1 (hv _ h)
      exact ⟨G, fun _ => hG⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose Gs hGs using ex
  refine ⟨∏ u : S.primes, (Gs u).comp (S.proj u).toMonoidHom, ?_⟩
  intro w hw ho g hg
  set u : D.K.Prime := D.K.prime w with hu_def
  have hu : u ∈ S.primes := S.prime_mem_primes.2 hw
  have hou : LiesOverWildOrGivenPrime X (⟨u, hu⟩ : S.primes).1.place := by
    show Wild (D.K.prime u.place) ∨ D.K.prime u.place ∈ X
    rw [D.K.prime_place]; exact ho
  set mv : 𝔾 p := D.K.mover w
  have hmv : mv ∈ D.K.G := D.K.mover_mem w
  have hx : mv * ↑g * mv⁻¹ ∈ u.D := by
    refine Subgroup.mem_inf.2 ⟨?_, D.K.G.mul_mem (D.K.G.mul_mem hmv g.2) (D.K.G.inv_mem hmv)⟩
    show mv * ↑g * mv⁻¹ ∈ u.place.D
    rw [hu_def, ← D.K.mover_smul w]
    exact Place.conj_mem_D_smul.2 hg
  have hloc : S.loc w g = S.incl u (cl u.D Set.univ (mv * ↑g * mv⁻¹)) := rfl
  rw [hloc, MonoidHom.finsetProd_apply, Finset.prod_eq_single (⟨u, hu⟩ : S.primes)]
  · change ((Gs ⟨u, hu⟩) (Pi.mulSingle (M := fun v : D.K.Prime => v.H) u (cl u.D Set.univ (mv * ↑g * mv⁻¹)) u)).toAdd = _
    rw [Pi.mulSingle_eq_same, hGs ⟨u, hu⟩ hou _ hx, toAdd_ofAdd]
    congr 1
    have : (⟨mv * ↑g * mv⁻¹, hx.2⟩ : D.K.G) = ⟨mv, hmv⟩ * g * ⟨mv, hmv⟩⁻¹ := Subtype.ext rfl
    rw [this]
    exact BaseChange₃.LocalLines.hom_conj hζ _ _
  · intro u' _ ne
    have : u'.1 ≠ u := fun e => ne (Subtype.ext e)
    change (Gs u') (Pi.mulSingle (M := fun v : D.K.Prime => v.H) u (cl u.D Set.univ (mv * ↑g * mv⁻¹)) u'.1) = 1
    rw [Pi.mulSingle_eq_of_ne this, map_one]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem eventually_lift (A : D.Cls) (X : Finset D.K.Prime) : ∀ᶠ S in far A, ∀ η ∈ S.homs (ZMod p),
    (∀ v : D.K.Prime, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, η g = 0) →
    ∃ ζ ∈ S.homs ℤ_[p], BaseChange₃.bar ζ = η ∧ ∀ v : D.K.Prime, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ζ g = 0 := by
  classical
  obtain ⟨O₀, hO₀, mO₀, rO₀⟩ := BaseChange₃.AuxiliaryPrimeTowers.exists_addAll (wildLev D.K) fun v : X => v.1.place
  have hXO : ∀ v ∈ X, v.place ∈ O₀ := fun v hv => mO₀ ⟨v, hv⟩
  have oldO : ∀ w ∈ O₀, LiesOverWildOrGivenPrime X w := by
    intro w hw
    by_cases hwl : w ∈ wildLev D.K
    · exact of_pPlaces hwl
    obtain ⟨i, g, hg, rfl⟩ := rO₀ w hw hwl
    right
    rw [D.K.prime_smul hg, D.K.prime_place]
    exact i.2
  have aux : ∀ a : O₀.homs (ZMod p), ∃ v : D.K.Prime, v.place ∈ A.set ∧ v ∉ O₀.primes ∧
      ((∃ g, D.K.ε g = 1 ∧ a.1 g ≠ 0) → a.1 (frob v) ≠ 0) := by
    intro a
    by_cases h : ∃ g, D.K.ε g = 1 ∧ a.1 g ≠ 0
    · obtain ⟨g, e, ne⟩ := h
      obtain ⟨v, m, n, H⟩ := StableLevel.exists_frob A O₀ e
      exact ⟨v, m, n, fun _ => by rw [H a]; exact ne⟩
    · obtain ⟨v, m, n, -⟩ := StableLevel.exists_frob A O₀ (g := 1) (map_one _)
      exact ⟨v, m, n, fun h' => (h h').elim⟩
  choose v hvA hvn hvf using aux
  have ev : ∀ᶠ S in far A, ∀ a, v a ∈ S.primes := Filter.eventually_all.2 fun a => StableLevel.far_mem (hvA a)
  filter_upwards [ev, far_isLevel (A := A)] with S hS hSl
  intro η hη hold
  let S' : D.K.Lev := S ⊔ O₀
  have hSS' : S ≤ S' := le_sup_left
  have hOS' : O₀ ≤ S' := le_sup_right
  have nold : ∀ w ∈ S', ¬ LiesOverWildOrGivenPrime X w → w ∈ S ∧ w.IsDeep D.K.G := by
    intro w hw ho
    rcases hw with hw | hw
    · refine ⟨hw, (hSl.2 w hw).resolve_left fun h => ho (of_pPlaces h)⟩
    · exact (ho (oldO w hw)).elim
  let V : Set (Place p) := {w | w ∈ S' ∧ ¬ LiesOverWildOrGivenPrime X w}
  have hV : IsStable D.K.G V := by
    intro g hg w hw
    exact ⟨S'.isLevel.stable g hg w hw.1, fun h => hw.2 ((liesOverWildOrGivenPrime_smul_iff hg).1 h)⟩
  have hd : ∀ w ∈ V, w ∈ S' ∧ w.IsDeep D.K.G := fun w hw => ⟨hw.1, (nold w hw.1 hw.2).2⟩
  have h1 : ∀ a ∈ S'.homs (ZMod p), (∀ w ∈ V, BaseChange₃.Van a w) → ∃ c : ZMod p, a = c • D.K.σ := by
    intro a ha hva
    have ha0 : a ∈ O₀.homs (ZMod p) := BaseChange₃.LocalLines.mem_of_van ha fun w hw hn =>
      ⟨0, zero_mem _, by simpa using hva w ⟨hw, fun o => hn (place_mem_level_of_wild_or_mem hXO o)⟩⟩
    by_contra hc
    have ex : ∃ g, D.K.ε g = 1 ∧ a g ≠ 0 := by
      by_contra h'
      exact hc (BaseChange₃.LocalLines.eq_smul_σ ha0 fun g e => by_contra fun ne => h' ⟨g, e, ne⟩)
    have hf := hvf ⟨a, ha0⟩ ex
    set u := v ⟨a, ha0⟩
    have huV : u.place ∈ V := by
      refine ⟨hSS' (S.mem_primes.1 (hS _)), fun o => hvn ⟨a, ha0⟩ (O₀.mem_primes.2 (place_mem_level_of_wild_or_mem hXO o))⟩
    exact hf (hva _ huV (frob u) (Subgroup.mem_subgroupOf.1 (frob_mem u)))
  have full : S'.Full := by
    refine ⟨⟨D.E.v, ⟨1, one_mem _, one_smul _ _⟩, D.f1 _ D.E.v_mem⟩, ⟨D.B.place (complexConjugation p), ⟨D.B.place_mem _, ?_⟩,
      D.f1 _ (D.B.place_mem _)⟩, ?_⟩
    · rw [D.place_mem_P]
      simpa using D.E.complex 1
    · intro a ha hdeep
      exact h1 a ha fun w hw => hdeep w hw.1 (hd w hw).2
  have hη' : η ∈ S'.homs (ZMod p) := S.homs_mono hSS' hη
  have vanη : ∀ w, LiesOverWildOrGivenPrime X w → BaseChange₃.Van η w := fun w hw => van_of_vanish_on_decomposition hη hold hw
  obtain ⟨ζ₀, hζ₀, hbar⟩ := BaseChange₃.exists_lift full hη' fun w hw hnd g hg _ =>
    vanη w (by_contra fun ho => hnd (nold w hw ho).2) g hg
  have dv : ∀ w, LiesOverWildOrGivenPrime X w → ∀ g : D.K.G, ↑g ∈ w.D → PadicInt.toZMod (ζ₀ g) = 0 := by
    intro w hw g hg
    have e : BaseChange₃.bar ζ₀ g = η g := congrFun hbar g
    exact e.trans (vanη w hw g hg)
  obtain ⟨G, hG⟩ := exists_globDiv hζ₀ dv
  obtain ⟨ζ₁, hζ₁, e₁⟩ := BaseChange₃.exists_hom hV hd h1 G
  have zero : ∀ w, LiesOverWildOrGivenPrime X w → ∀ g : D.K.G, ↑g ∈ w.D → (ζ₀ - (p : ℤ_[p]) • ζ₁) g = 0 := by
    intro w ho g hg
    have hw' : w ∈ S' := hOS' (place_mem_level_of_wild_or_mem hXO ho)
    have e2 : ζ₁ g = padicDivPrime (ζ₀ g) := (e₁ w hw' (fun h => h.2 ho) g hg).trans (hG w hw' ho g hg)
    obtain ⟨y, hy⟩ := dvd_of_toZMod (dv w ho g hg)
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e2, hy, padicDivPrime_eq_of_eq_mul rfl, sub_self]
  have hz' : ζ₀ - (p : ℤ_[p]) • ζ₁ ∈ S'.homs ℤ_[p] := (S'.homs ℤ_[p]).sub_mem hζ₀ ((S'.homs ℤ_[p]).smul_mem _ hζ₁)
  obtain ⟨za, zc, zu⟩ := S'.mem_homs_padic.1 hz'
  refine ⟨ζ₀ - (p : ℤ_[p]) • ζ₁, S.mem_homs_padic.2 ⟨za, zc, fun w hw g hg => ?_⟩, ?_, fun v hv g hg => ?_⟩
  · by_cases h : w ∈ S'
    · rcases h with h | h
      · exact (hw h).elim
      · exact zero w (oldO w h) g (w.I_le_D hg)
    · exact zu w h g hg
  · funext g
    show PadicInt.toZMod ((ζ₀ - (p : ℤ_[p]) • ζ₁) g) = η g
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_natCast, ZMod.natCast_self, zero_mul, sub_zero]
    exact congrFun hbar g
  · have ho : LiesOverWildOrGivenPrime X v.place := by
      show Wild (D.K.prime v.place) ∨ D.K.prime v.place ∈ X
      rw [D.K.prime_place]; exact hv
    exact zero _ ho g (Subgroup.mem_subgroupOf.1 hg)


end ArtinAllFieldsProofs.CharacterLiftTorsionFree
