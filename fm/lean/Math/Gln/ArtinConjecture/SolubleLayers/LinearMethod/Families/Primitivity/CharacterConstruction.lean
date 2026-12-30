import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.TaylorCoefficients
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.AuxiliarySets
namespace ArtinSoluble.L.Fam.FamilyPrimitivity
open Lines C.Mix.ValuationRingPoints
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T U P 𝓛 : Set (Place p)}

abbrev Hom (K : LimitField p) := K.toSubgroup →ₜ* Multiplicative ℤ_[p]
abbrev Kills (a : Hom K) (H : Subgroup (𝔾 p)) : Prop := ∀ x : K.toSubgroup, ↑x ∈ H → a x = 1

theorem Kills.smul {a : Hom K} {w : Place p} {g} (hg : g ∈ K) (h : Kills a w.D) : Kills a (g • w).D := fun x m => by
  simpa using h (⟨g, hg⟩⁻¹ * x * ⟨g, hg⟩) (Place.mem_D_smul.1 m)

theorem exists_cut (o : ArtinSoluble.Aux.Onto K ℤ_[p] T U) (hP : IsPrimeSet K P) (le : P ⊆ T) (f : ∀ w : Place p, ↥(w.D ⊓ K) →ₜ* Multiplicative ℤ_[p]) :
    ∃ a : Hom K, (∀ w ∈ P, ∃ v : Place p, w ∈ v.prime K ∧ ∀ (x : K.toSubgroup) (h : ↑x ∈ v.D), a x = f v ⟨x, h, x.2⟩) ∧
      (∀ w ∈ T, w ∉ P → Kills a w.D) ∧ ∀ w ∉ T ∪ U, Kills a w.I := by
  obtain ⟨n, v, hv⟩ := hP.exists_reps
  obtain ⟨a, h1, h2, h3⟩ := o v (fun i => le (hv.mem i)) hv.inj fun _ => f _
  exact ⟨a, fun w m => (hv.surj w m).elim fun i k => ⟨v i, k, h1 i⟩, fun w m n => h2 w m fun i ⟨g, k, e⟩ => n (e ▸ hP.1 g k _ (hv.mem i)), h3⟩

variable (D : R.Setting p)

theorem toΓ_unr {w : Place p} (h : w ∉ pPlaces p) {g : D.K.toSubgroup} (m : ↑g ∈ w.I) : D.toΓ g = 1 := toTor_inertia h m

theorem toΓ_ramKer (T : Set (Place p)) (hT : IsLevel D.K T) (r : D.K.toSubgroup) (h : ↑r ∈ ramKer D.K T) : D.toΓ r = 1 := by
  obtain ⟨x, k, e⟩ := (ramKer_le_iff (L := D.toΓ.toMonoidHom.ker.map (Subgroup.subtype _)) hT.stable
    (D.K.isClosed.isClosedMap_subtype_val _ (isClosed_eq D.toΓ.continuous continuous_const))).2
    (fun w n g m => ⟨⟨g, m.2⟩, toΓ_unr D (fun k => n (hT.2 k)) m.1, rfl⟩) h
  exact Subtype.ext e ▸ k

theorem rich_ne_one₂ (a : Hom D.K) {g : D.K.toSubgroup} (e : eps p g = 1) (h : D.toΓ g ≠ 1) (k : a g ≠ 1) :
    ArtinSoluble.Aux.Rich D.K (Subtype.val '' {g : D.K.toSubgroup | a g ≠ 1 ∧ D.toΓ g ≠ 1}) := .of_mul fun x m => by
  have ev {M : Type} [CommGroup M] [IsMulTorsionFree M] (f : D.K.toSubgroup →* M) (h : f g ≠ 1) (x) : ∀ᶠ n : ℕ in .cofinite, f (x * g ^ n) ≠ 1 := by
    simp only [map_mul, map_pow]
    exact ((mul_right_injective (f x)).comp (injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree h))).tendsto_cofinite
      (Filter.eventually_cofinite_ne 1)
  have ev (x) := (ev a.toMonoidHom k x).and (ev D.toΓ.toMonoidHom h x)
  obtain ⟨n, h, k⟩ := ((ev 1).and (ev ⟨x, m.1⟩)).exists
  exact ⟨g ^ n, pow_mem (Subgroup.mem_inf.2 ⟨g.2, e⟩) n, ⟨_, h, by simp⟩, _, k, rfl⟩

variable {D}

theorem good_prime {q : Marked p} (h : q.IsDeep D.K) (np : q.w ∉ pPlaces p) (g : D.toΓ (inK _ q.φ) ≠ 1) {w} (m : w ∈ q.w.prime D.K) :
    D.Good w ∧ w.IsDeep D.K := by
  obtain ⟨x, k, rfl⟩ := m
  rw [inK_of_mem h.isFrob.mem] at g
  exact ⟨(D.good_smul (D.K_le_F k)).2 ⟨np, _, h.isFrob.mem_D, _, g⟩, h.deep.smul k⟩

theorem good_aux {𝒜} (hT : IsLevel D.K T) (h : ArtinSoluble.Aux.IsAux D.K T 𝒜 U) (g : ∀ x ∈ 𝒜, D.IsNontrivialInGamma x) {w} (m : w ∈ U) : D.Good w := by
  obtain ⟨q, m', ⟨x, k, rfl⟩, o, -, ⟨a, ha, hK, e⟩, -⟩ := h.frob w m
  have := toΓ_ramKer D T hT (⟨a, hK⟩⁻¹ * ⟨_, o.isFrob.mem⟩) e
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact (D.good_smul (D.K_le_F k)).2 ⟨fun k => Set.disjoint_left.1 h.disjoint (hT.2 k) m', _, o.isFrob.mem_D, o.isFrob.mem, this ▸ (g a ha).2⟩

variable (D S 𝓛 T) in
structure Start (l a : Hom D.K) : Prop where
  level : IsLevel D.K T
  le : S ⊆ T
  disj : Disjoint T 𝓛
  good : ∀ w ∈ T \ S, D.Good w ∧ w.IsDeep D.K
  tame : (T \ pPlaces p).Nonempty
  unr : ∀ w ∉ T, Kills a w.I
  eq : ∀ w ∈ pPlaces p, ∀ x : D.K.toSubgroup, ↑x ∈ w.D → a x = l x
  through : ∀ w (x : D.K.toSubgroup), w ∈ 𝓛 ∧ x.1 ∈ w.D ∨ w ∈ S \ pPlaces p ∧ x.1 ∈ w.I → a x = 1
  reg : ∀ w ∈ T \ pPlaces p, ¬ Kills a w.D
  rich : ∃ g : D.K.toSubgroup, eps p g = 1 ∧ D.toΓ g ≠ 1 ∧ a g ≠ 1
  line : ∃ g : D.K.toSubgroup, eps p g = 1 ∧ D.toΓ g ≠ 1 ∧ a g = 1

theorem exists_start (hp : p ≠ 2) (tc : TotallyComplex D.K.toSubgroup) (hS : IsLevel D.K S) (hL : IsPrimeSet D.K 𝓛) (dj : Disjoint S 𝓛) (l : Hom D.K) :
    ∃ T a, Start S T 𝓛 D l a := by
  have h0 := hS.union hL
  obtain ⟨t, ne⟩ := exists_ne (1 : D.Γ)
  obtain ⟨g, -, e, rfl⟩ := D.exists_toΓ_eq t
  have dc := C.isDeepCoset h0
  obtain ⟨q, -, new, -, -, r, hr, eφ⟩ := GenPos.exists_new (H := (epsKer p).subgroupOf D.K.toSubgroup)
    ⟨fun x m => dc.2 x (dc.1 x m), fun _ => id, dc.3⟩ h0 subset_rfl (γ := g) e
  have gφ : D.toΓ (inK _ q.φ) ≠ 1 := by rwa [eφ, map_mul, toΓ_ramKer D _ h0 r hr, mul_one]
  have εφ : eps p (inK D.K.toSubgroup q.φ) = 1 := by simp [eφ, e, dc.2 r (dc.1 r hr)]
  have np : q.w ∉ pPlaces p := fun h => new.not_mem 0 (h0.2 h)
  have mτ : ↑(inK D.K.toSubgroup q.τ) ∈ q.w.I := by rw [inK_of_mem (new.deep 0).isTau.1.2]; exact (new.deep 0).isTau.1.1
  have h1 := Bundle.level h0 fun _ : Fin 1 => q
  obtain ⟨U, aux, deep, o⟩ := ArtinSoluble.Aux.exists_onto hp tc h1 (R.Moduli.rich_isNontrivialInGamma (D := D))
  obtain ⟨a₁, e₁, k₁, u₁⟩ := exists_cut o (isLevel_pPlaces _).1 h1.2 fun w => l.comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩
  choose f fI fφ using fun w : Place p => w.exists_unramChar D.K
  obtain ⟨a₂, e₂, k₂, u₂⟩ := exists_cut o (hS.1.diff (isLevel_pPlaces _).stable) (fun _ h => .inl (.inl h.1)) f
  obtain ⟨_, H⟩ := exists_takes (.id _) continuous_id h0 new o 1 1
  obtain ⟨a₃, k₃, e₃⟩ := H.dir
  obtain ⟨a, ha⟩ : ∃ a : Hom D.K, ∀ x, a x = a₁ x * a₂ x * a₃ (toCl _ _ x) := ⟨a₁ * a₂ * a₃.comp (toCl _ _), fun _ => rfl⟩
  have mq : q.w ∈ S ∪ 𝓛 ∪ primes D.K fun _ : Fin 1 => q := .inr (Set.mem_iUnion.2 ⟨0, Place.mem_prime_self _ _⟩)
  have atq (x : D.K.toSubgroup) (m : ↑x ∈ q.w.D) : a x = a₃ (toCl _ _ x) := by
    rw [ha, k₁ _ mq np x m, k₂ _ mq (fun h => new.not_mem 0 (.inl h.1)) x m, one_mul, one_mul]
  have aτ := (atq _ (Place.I_le_D _ mτ)).trans (e₃ 0).1
  have aφ := (atq (inK _ q.φ) (by rw [inK_of_mem (new.deep 0).isFrob.mem]; exact (new.deep 0).isFrob.mem_D)).trans (e₃ 0).2
  have atL (w) (h : w ∈ 𝓛) : Kills a w.D := fun x m => by
    have n := Set.disjoint_right.1 dj h
    rw [ha, k₁ w (.inl (.inr h)) (fun k => n (hS.2 k)) x m, k₂ w (.inl (.inr h)) (n ·.1) x m, k₃ w (.inr h) x m, one_mul, one_mul]
  have atS (w) (h : w ∈ S \ pPlaces p) (x : D.K.toSubgroup) (m : ↑x ∈ w.D) : a x = a₂ x := by
    rw [ha, k₁ w (.inl (.inl h.1)) h.2 x m, k₃ w (.inl h.1) x m, one_mul, mul_one]
  have DI {w : Place p} (h : Kills a w.D) : Kills a w.I := fun x m => h x (Place.I_le_D _ m)
  have sub : {w : Place p | ¬ Kills a w.I} ⊆ S ∪ 𝓛 ∪ primes D.K (fun _ : Fin 1 => q) ∪ U := fun w h => by_contra fun n => h fun x m => by
    rw [ha, u₁ w n x m, u₂ w n x m, toCl_inertia n m]; simp
  refine ⟨S ∪ {w | ¬ Kills a w.I}, a, hS.union ⟨fun g k w h n => h (ArtinSoluble.Aux.unram_of_mem_prime a ⟨g⁻¹, inv_mem k, inv_smul_smul ..⟩ n),
    (h1.union aux.1).finite.subset (Set.image_mono sub)⟩, fun _ => .inl, dj.union_left (Set.disjoint_left.2 fun w h k => h (DI (atL w k))), fun w h => ?_,
    ⟨q.w, .inr fun h => by simpa [aτ] using h _ mτ, np⟩, fun w h => not_not.1 (h <| .inr ·), fun w h x m => ?_, ?_, fun w h k => ?_,
    ⟨_, εφ, gφ, by simp [aφ]⟩, inK _ q.φ / inK _ q.τ, by simp [εφ, Place.eps_eq_one_of_mem_I np mτ], ?_, by simp [aτ, aφ]⟩
  · have k := h.1.resolve_left h.2
    obtain ((m | m) | m) | m := sub k
    exacts [(h.2 m).elim, (k (DI (atL w m))).elim, (Set.mem_iUnion.1 m).elim fun _ => good_prime (new.deep 0) np gφ, ⟨good_aux h1 aux (fun _ => id) m, deep w m⟩]
  · rw [ha, k₂ w (h1.2 h) (·.2 h) x m, k₃ w (h0.2 h) x m, mul_one, mul_one]
    obtain ⟨v, ⟨g, k, rfl⟩, e⟩ := e₁ w h
    exact mul_inv_eq_one.1 (Kills.smul (a := a₁ * l⁻¹) k (fun x m => mul_inv_eq_one.2 (e x m)) x m)
  · rintro w x (⟨h, m⟩ | ⟨h, m⟩)
    · exact atL w h x m
    obtain ⟨v, k, e⟩ := e₂ w h
    exact (atS w h x (Place.I_le_D _ m)).trans (ArtinSoluble.Aux.unram_of_mem_prime a₂ k (fun x m => (e x (Place.I_le_D _ m)).trans (fI v _ m)) x m)
  · have h : w ∈ S \ pPlaces p := ⟨h.1.resolve_right (· (DI k)), h.2⟩
    obtain ⟨v, ⟨g, m, rfl⟩, e⟩ := e₂ w h
    obtain ⟨φ, fr⟩ := v.exists_isFrob D.K
    have := Kills.smul (inv_mem m) (fun x m => (atS _ h x m).symm.trans (k x m)) ⟨φ, fr.mem⟩ (by rw [inv_smul_smul]; exact fr.mem_D)
    rw [e _ fr.mem_D, fφ v _ fr] at this
    simp at this
  · rwa [map_div, toΓ_unr D np mτ, div_one]

end ArtinSoluble.L.Fam.FamilyPrimitivity
