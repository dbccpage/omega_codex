import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.SizeFromValuations
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.RelationUniqueness
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.DerivativeRelations

noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem exists_uniform_bound_of_finite_of_mono {J : Type} [Finite J] (P : ℕ → J → Prop) (mono : ∀ s s' j, s ≤ s' → P s j → P s' j) (h : ∀ j, ∃ s, P s j) :
    ∃ s, ∀ s' ≥ s, ∀ j, P s' j := by
  choose s hs using h
  obtain ⟨M, hM⟩ := (Set.finite_range s).bddAbove
  exact ⟨M, fun s' h j => mono _ _ _ ((hM ⟨j, rfl⟩).trans h) (hs j)⟩

theorem sz_fin {𝔉 : Families} (h : Std Φ K l) {J : Type} [Finite J] (c : J → BaseFunction Φ) (hc : ∀ j, c j ∈ RegK Φ K) :
    ∃ s, ∀ s' ≥ s, ∀ j N (X : Tow Φ K N) (f : X.S), f.1 = c j → X.HasIntegralSize s' f :=
  exists_uniform_bound_of_finite_of_mono _ (fun _ _ _ e H N X f hf => (X.isSz h).mono (H N X f hf) e) fun j => by
    obtain ⟨s, hs⟩ := sz_int h (f := c j) (isIntegral_algebraMap (x := (⟨c j, hc j⟩ : RegK Φ K)))
    exact ⟨s, fun N X ⟨f, hf⟩ e => by cases e; exact hs N X hf⟩

def Tow.tab {N : ℕ} (X : Tow Φ K N) {F : Type} [CommRing F] (φ : X.S →+* F) : Tab (g + g) Φ.ι g F := fun m i α => φ ⟨_, X.fibreDerivative_mem m i α⟩

theorem tow_rel (h : Std Φ K l) : ∃ C, ∀ N ≠ 0, ∀ X : Tow Φ K N, ∃ cf : TowerCoefficients Φ.ι g X.S, cf.All (fun f => X.HasIntegralSize C f ∧ f.1 ∈ RegK Φ K) ∧
    Rel cf N (X.tab (RingHom.id _)) := by
  obtain ⟨c, ⟨h1, h2, h3, h4, h5, h6⟩, hr⟩ := exists_thetaJet_relations h
  obtain ⟨s1, e1⟩ := sz_fin h _ h1
  obtain ⟨s2, e2⟩ := sz_fin h _ h2
  obtain ⟨s3, e3⟩ := sz_fin h (fun x : _ × _ => c.nu x.1 x.2) fun _ => h3 _ _
  obtain ⟨s4, e4⟩ := sz_fin h (fun x : _ × _ × _ => c.ad x.1 x.2.1 x.2.2) fun _ => h4 _ _ _
  obtain ⟨s5, e5⟩ := sz_fin h (fun x : _ × _ × _ × _ => c.wr x.1 x.2.1 x.2.2.1 x.2.2.2) fun _ => h5 _ _ _ _
  obtain ⟨s6, e6⟩ := sz_fin h (fun x : _ × _ × _ × _ => c.hs x.1 x.2.1 x.2.2.1 x.2.2.2) fun _ => h6 _ _ _ _
  refine ⟨s1 + s2 + s3 + s4 + s5 + s6, fun N hN X => ?_⟩
  obtain ⟨c', rfl⟩ := c.lift X.S ⟨fun _ => X.le (h1 _), fun _ => X.le (h2 _), fun _ _ => X.le (h3 _ _), fun _ _ _ => X.le (h4 _ _ _),
    fun _ _ _ _ => X.le (h5 _ _ _ _), fun _ _ _ _ => X.le (h6 _ _ _ _)⟩
  refine ⟨c', ⟨fun i => ⟨e1 _ (by omega) i _ _ _ rfl, h1 _⟩, fun i => ⟨e2 _ (by omega) i _ _ _ rfl, h2 _⟩,
    fun i p => ⟨e3 _ (by omega) (i, p) _ _ _ rfl, h3 _ _⟩, fun i j p => ⟨e4 _ (by omega) (i, j, p) _ _ _ rfl, h4 _ _ _⟩,
    fun k i j p => ⟨e5 _ (by omega) (k, i, j, p) _ _ _ rfl, h5 _ _ _ _⟩, fun k i j p => ⟨e6 _ (by omega) (k, i, j, p) _ _ _ rfl, h6 _ _ _ _⟩⟩, ?_⟩
  exact Rel.of_inj X.S.subtype Subtype.val_injective (hr N hN)

theorem tow_per (h : Φ.Fam l) {N : ℕ} (hN : N ≠ 0) (X : Tow Φ K N) {F : Type} [CommRing F] (φ : X.S →+* F) :
    Per N (φ ⟨_, X.rootOfUnity_mem₃⟩) (X.tab φ) := by
  obtain ⟨a, b⟩ := thetaJet_periodic h hN
  refine ⟨by rw [← map_pow, ← map_one φ]; exact congrArg φ (Subtype.ext a), fun m m' e => ?_⟩
  obtain ⟨k, hk⟩ := b m m' e
  exact ⟨k, fun i α => by rw [← map_pow, Tow.tab, Tow.tab, ← map_mul]; exact congrArg φ (Subtype.ext (hk i α))⟩

theorem ScaledAbsoluteValue.Val.mono {F ι : Type} [Field F] {n g : ℕ} {γ : ScaledAbsoluteValue F} {s s' : ℕ} {Z : Tab n ι g F} (h : γ.Val s Z) (e : s ≤ s') : γ.Val s' Z :=
  fun m => ⟨fun i => γ.isSz.mono ((h m).1 i) e, (h m).2.imp fun _ x => ⟨x.1, γ.isSz.mono x.2 e⟩⟩

theorem tow_val (h : Std Φ K l) : ∃ C, ∀ N ≠ 0, ∀ (X : Tow Φ K N) (F : Type) [Field F] [CharZero F] (φ : X.S →+* F) (γ : ScaledAbsoluteValue F),
    Resp X.HasIntegralSize φ γ → ∃ cf, Rel cf N (X.tab φ) ∧ ∀ s ≥ C, cf.All (γ.Bd s) ∧ γ.Val s (X.tab φ) := by
  obtain ⟨c, hc⟩ := tow_rel h
  obtain ⟨C, hC⟩ := exists_table_value_bound Φ.ι g c
  refine ⟨c + C, fun N hN X F _ _ φ γ hγ => ?_⟩
  obtain ⟨cf, ⟨h1, h2, h3, h4, h5, h6⟩, hr⟩ := hc N hN X
  have a : ∀ s ≥ c, (cf.map φ).All (γ.Bd s) := fun s e =>
    have k : ∀ {f}, X.HasIntegralSize c f → γ.Bd s (φ f) := fun x => γ.isSz.mono (hγ _ _ x) e
    ⟨fun _ => k (h1 _).1, fun _ => k (h2 _).1, fun _ _ => k (h3 _ _).1, fun _ _ _ => k (h4 _ _ _).1,
      fun _ _ _ _ => k (h5 _ _ _ _).1, fun _ _ _ _ => k (h6 _ _ _ _).1⟩
  exact ⟨cf.map φ, hr.map φ, fun s e => ⟨a s (by omega), (hC F γ _ N _ _ _ hN (a c le_rfl) (hr.map φ) (tow_per h.fam hN X φ)
    fun m => ((X.sep F φ).2.2 m).1).mono (by omega)⟩⟩

end MumfordTateTateForms.LG
